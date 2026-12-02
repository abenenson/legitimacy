#!/usr/bin/env python3
"""Retrieve the official mathlib artifacts used by the project, fixtures and domain packages."""

import os
import subprocess
from pathlib import Path


def main() -> None:
    # Accept the same Boolean strings as Lake's LAKE_NO_CACHE setting.
    if os.environ.get("LAKE_NO_CACHE", "").lower() in {"y", "yes", "t", "true", "on", "1"}:
        return
    lean = Path(__file__).resolve().parents[1] / "lean"
    # The cache expands each named mathlib module to its complete import closure.
    # Project sources outside the public facade include fixture exporters and audit scripts.
    imports = subprocess.check_output(
        ["rg", "--no-filename", "--no-line-number", "--only-matching", "--replace", "$1",
         "--glob", "*.lean", "--glob", "!**/.lake/**",
         r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Mathlib(?:\.\w+)*)\b",
         "Legitimacy.lean", "Legitimacy", "scripts", "vendor", "../audits/corpus"],
        cwd=lean, text=True,
    )
    modules = sorted(set(imports.splitlines()))
    if not modules:
        raise SystemExit("No mathlib imports found in the project")
    subprocess.run(["lake", "exe", "cache", "get", *modules], cwd=lean, check=True)


if __name__ == "__main__":
    main()
