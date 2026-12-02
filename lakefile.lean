/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 OR MIT license as described in the file LICENSE.
Authors: Adam Benenson
-/
import Lake
import Lake.Load.Manifest
import Lake.Util.Git
import Lake.Build.Run
open Lake DSL System

/-!
# Root Lake build facade

The Lean package lives under `lean/`. This root-level facade keeps repository
sentinels that invoke `lake build` from the repository root aligned with the
actual Lean package without duplicating dependency declarations.
-/

package legitimacy_root where

/-- Lake loads locked sources before it checks build traces. A probe must not
clone a missing dependency or change the checkout of a locked revision. -/
private def sourcesReady (dir : FilePath) (env : Lake.Env) : IO Bool := do
  let some manifest ← Manifest.load? (dir / defaultManifestFile) | return false
  let packages := dir / manifest.packagesDir?.getD defaultPackagesDir
  for entry in manifest.packages do
    match entry.src with
    | .git url rev .. =>
      let repo : GitRepo := ⟨packages / entry.dirName⟩
      let url := env.pkgUrlMap.getD entry.name url
      let localUrl := dir / url
      let url ← if ← localUrl.pathExists then pure (← IO.FS.realPath localUrl).toString else pure url
      unless (← repo.gitExists) && (← repo.getHeadRevision?) == some rev &&
          (← repo.getRemoteUrl?) == some url do return false
    | .path path copy =>
      let source := if copy then packages / entry.dirName else dir / path
      unless ← (source / entry.configFile).pathExists do return false
  return true

@[default_target]
target lean_subpackage pkg : Unit := do
  Job.async (caption := "lean subpackage build") do
    let dir := pkg.dir / "lean"
    if ← getNoBuild then
      unless ← sourcesReady dir (← getLakeEnv) do
        modify ({· with wantsRebuild := true})
        error "Lean subpackage dependencies must be materialized"
      let probe ← rawProc {
        cmd := "lake"
        args := #["--no-cache", "--no-build", "build"]
        cwd := dir
        env := #[("GIT_ALLOW_PROTOCOL", ""), ("GIT_OPTIONAL_LOCKS", "0")]
      }
      if probe.exitCode == noBuildCode then
        modify ({· with wantsRebuild := true})
      unless probe.exitCode == 0 do
        logOutput probe logInfo
        error "Lean subpackage is not up-to-date"
      return
    let noCache ← getNoCache
    unless noCache do
      let cache ← rawProc (quiet := true) {
        cmd := "python3"
        args := #["scripts/cache-lean-imports.py"]
        cwd := pkg.dir
      }
      if cache.exitCode != 0 then
        logWarning "Mathlib cache unavailable; Lake will build missing dependencies from source"
    proc {
      cmd := "lake"
      args := if noCache then #["--no-cache", "build"] else #["build"]
      cwd := dir
    }
