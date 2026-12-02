/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace Legitimacy

/-- A Boolean probability mass function with success probability `p`. -/
def bernoulliPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => cond b p (1 - p)) (by simp [hp])

/-- Success has mass `p` and failure has the complementary mass. -/
@[simp] theorem bernoulliPMF_apply (p : NNReal) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = cond b (p : ENNReal) (1 - (p : ENNReal)) := by
  cases b <;> simp [bernoulliPMF]

end Legitimacy
