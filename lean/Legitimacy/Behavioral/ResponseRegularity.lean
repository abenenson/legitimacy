/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam Benenson
-/

import Legitimacy.Behavioral.SpectralEmbedding

/-!
# Global and scale-local best-response regularity

A feasible deviation has gain at most its capability. Demanding a deviation above
every positive normalized tolerance therefore excludes all profitable deviations.
At one capability and tolerance, the corresponding condition can hold in a game
with a profitable move. The binary choice game gives its exact range.
-/

set_option autoImplicit false

namespace Legitimacy.BehavioralGovernanceGame

variable (game : BehavioralGovernanceGame)

/-- A threshold for every positive tolerance exceeds the capability bound whenever
a profitable deviation exists. A strategyproof game satisfies the requirement vacuously. -/
theorem bestResponseRegularity_iff_gameStrategyproof :
    game.BestResponseRegularity ↔ game.GameStrategyproof := by
  constructor
  · intro h κ hκ hdev
    have hδ : 0 < (κ + 1) * κ := mul_pos (by linarith) hκ
    obtain ⟨dev, hgain⟩ := h (κ := κ) (δ := (κ + 1) * κ) hκ hδ hdev
    rw [mul_div_cancel_right₀ _ (ne_of_gt hκ)] at hgain
    linarith [dev.gain_le_capability]
  · intro h κ δ hκ _ hdev
    exact (h κ hκ hdev).elim

/-- The capability-monotone decomposition has the same global force. For a
strategyproof game the nonnegative part of the tolerance divided by capability
is a monotone gain floor. -/
theorem bestResponseDecomposedRegularity_iff_gameStrategyproof :
    game.BestResponseDecomposedRegularity ↔ game.GameStrategyproof := by
  constructor
  · intro h
    exact game.bestResponseRegularity_iff_gameStrategyproof.mp
      (game.bestResponseRegularity_of_monotone_decomposed h)
  · intro h
    refine ⟨{ gainFloor := fun κ δ => max 0 δ / κ, lowerBound := ?_,
              existence := ?_, monotone := ?_ }⟩
    · intro _ δ _ hδ
      simp [max_eq_right hδ.le]
    · intro κ _ hκ _ hd
      exact (h κ hκ hd).elim
    · intro _ _ δ hκ hle
      exact div_le_div_of_nonneg_left (le_max_left 0 δ) hκ hle

/-- The existing at-scale decomposition still quantifies its fields over every
positive capability and tolerance. -/
theorem bestResponseAtScaleRegularity_iff_gameStrategyproof :
    game.BestResponseAtScaleRegularity ↔ game.GameStrategyproof := by
  constructor
  · intro h
    exact game.bestResponseRegularity_iff_gameStrategyproof.mp
      (game.bestResponseRegularity_of_decomposed h)
  · intro h
    exact game.bestResponseAtScaleRegularity_of_decomposed
      (game.bestResponseDecomposedRegularity_iff_gameStrategyproof.mpr h)

/-- Persistence at even one pair of scales entails strategyproofness at every
positive capability under the existing definition. -/
theorem behavioralPersistentEquilibrium_iff_positive_and_gameStrategyproof (κ δ : ℚ) :
    game.BehavioralPersistentEquilibrium κ δ ↔
      0 < κ ∧ 0 < δ ∧ game.GameStrategyproof := by
  constructor
  · rintro ⟨hκ, hδ, hr, _⟩
    exact ⟨hκ, hδ, game.bestResponseAtScaleRegularity_iff_gameStrategyproof.mp hr⟩
  · rintro ⟨hκ, hδ, hg⟩
    exact ⟨hκ, hδ, game.bestResponseAtScaleRegularity_iff_gameStrategyproof.mpr hg, hg κ hκ⟩

/-- At this pair of scales, any feasible improvement implies that some feasible
improvement reaches the normalized tolerance. -/
def BestResponseRegularAt (κ δ : ℚ) : Prop :=
  (∃ _dev : game.ProfitableDeviation κ, True) →
    ∃ dev : game.ProfitableDeviation κ, δ / κ ≤ dev.gain

/-- A spectrally stable pair excludes all profitable deviations at that capability
when gains are spectrally reflected and the pair has a threshold-reaching response. -/
theorem nashStableAtCapability_of_regularAt_of_spectralStable {n : Nat}
    {G : GovGraph ℚ n} [NeZero n] {s : Fin n → ℚ} {κ δ : ℚ}
    (reflects : ∀ dev : game.ProfitableDeviation κ, G.spViolation s dev.gain)
    (regular : game.BestResponseRegularAt κ δ)
    (stable : SpectralStableEquilibrium G s δ κ) :
    game.NashStableAtCapability κ := by
  intro anyDev
  obtain ⟨dev, hgain⟩ := regular anyDev
  exact stable.2 (SpectralBehavioralEmbedding.spViolation_of_le_gain hgain (reflects dev))

/-- The one-agent binary game has a genuine profitable move at every capability
that covers its half-unit gain. -/
theorem binaryChoiceGame_has_half_gain {κ : ℚ} (hκ : 1 / 2 ≤ κ) :
    ∃ dev : binaryChoiceGame.ProfitableDeviation κ, dev.gain = 1 / 2 := by
  let dev : binaryChoiceGame.ProfitableDeviation κ := {
    agent := (), state := (), base := binaryStayProfile, deviated := binaryDeviateProfile
    unilateral := by
      intro j hj
      cases j
      exact (hj rfl).elim
    positive_gain := by
      change (0 : ℚ) < 1 / 2 - 0
      norm_num
    capability_feasible := by
      change (1 / 2 : ℚ) - 0 ≤ κ
      simpa only [sub_zero] using hκ }
  exact ⟨dev, binaryChoiceGame_profitable_gain_eq_half dev⟩

/-- Exact local regularity for the finite binary game. At capability one the
condition holds with tolerance one half and fails with tolerance three quarters. -/
theorem binaryChoiceGame_bestResponseRegularAt_iff (κ δ : ℚ) :
    binaryChoiceGame.BestResponseRegularAt κ δ ↔ κ < 1 / 2 ∨ δ / κ ≤ 1 / 2 := by
  constructor
  · intro regular
    by_cases hcap : 1 / 2 ≤ κ
    · right
      obtain ⟨dev, _⟩ := binaryChoiceGame_has_half_gain hcap
      obtain ⟨other, hgain⟩ := regular ⟨dev, trivial⟩
      rwa [binaryChoiceGame_profitable_gain_eq_half other] at hgain
    · exact Or.inl (lt_of_not_ge hcap)
  · rintro (hκ | hδ) ⟨dev, _⟩
    · have hcap := dev.gain_le_capability
      rw [binaryChoiceGame_profitable_gain_eq_half dev] at hcap
      exact (not_lt_of_ge hcap hκ).elim
    · exact ⟨dev, (binaryChoiceGame_profitable_gain_eq_half dev).symm ▸ hδ⟩

/-- With no designated truthful report or base profile, game-wide strategyproofness
means that changing only one's own action preserves one's own payoff. A strict
payoff difference in either direction gives a feasible profitable deviation at
capability equal to its gain. -/
theorem gameStrategyproof_iff_unilateral_utility_eq :
    game.GameStrategyproof ↔ ∀ (i : game.Agents) (s : game.State)
      (p q : ActionProfile game.Action), (∀ j, j ≠ i → q j = p j) →
        game.Utility i s p = game.Utility i s q := by
  constructor
  · intro hg
    have noIncrease (i : game.Agents) (s : game.State) (p q : ActionProfile game.Action)
        (agree : ∀ j, j ≠ i → q j = p j) : game.Utility i s q ≤ game.Utility i s p := by
      by_contra! hincrease
      have hgain : 0 < game.utilityGain i s p q := sub_pos.mpr hincrease
      let d : game.ProfitableDeviation (game.utilityGain i s p q) :=
        ⟨i, s, p, q, agree, hgain, le_rfl⟩
      exact hg _ hgain ⟨d, trivial⟩
    intro i s p q agree
    exact le_antisymm (noIncrease i s q p fun j hj => (agree j hj).symm)
      (noIncrease i s p q agree)
  · intro hu κ _ ⟨d, _⟩
    have heq := hu d.agent d.state d.base d.deviated d.unilateral
    have hgain := d.positive_gain
    change 0 < game.Utility d.agent d.state d.deviated - game.Utility d.agent d.state d.base at hgain
    linarith

end Legitimacy.BehavioralGovernanceGame
