module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase from a zero of X and the sign of J

The intermediate value theorem only needs continuity of X. The other
invariant J is used to distinguish the two possible maximal phases.
All phases are in radians.
-/

@[expose] public section

namespace UTZT

open Real

/-- A zero of X with a positive J exists in the bracket. -/
theorem exists_phase_zero {l h : ℝ} {X J : ℝ → ℝ} (hlh : l ≤ h)
    (hc : ContinuousOn X (Set.Icc l h)) (hl : X l < 0) (hh : 0 < X h)
    (hj : ∀ m ∈ Set.Icc l h, 0 < J m) :
    ∃ m ∈ Set.Icc l h, X m = 0 ∧ 0 < J m := by
  have hz : (0 : ℝ) ∈ X '' Set.Icc l h := intermediate_value_Icc hlh hc ⟨hl.le, hh.le⟩
  obtain ⟨m, hm, hX⟩ := hz
  exact ⟨m, hm, hX, hj m hm⟩

/-- The two invariant identities force the normalized phase to be π/2. -/
theorem delta_eq_half_pi {δ X J K C : ℝ} (hδ : δ ∈ Set.Ico 0 (2 * π))
    (hK : 0 < K) (hC : 0 < C) (hx : X = K * cos δ) (hj : J = C * sin δ)
    (hX : X = 0) (hJ : 0 < J) : δ = π / 2 := by
  have hc : cos δ = 0 := (mul_eq_zero.mp (hx.symm.trans hX)).resolve_left hK.ne'
  have hs : 0 < sin δ := pos_of_mul_pos_right (hJ.trans_eq hj) hC.le
  have hπ : δ ≤ π := by
    refine le_of_not_gt fun h => ?_
    have hu : δ - π ≤ π := sub_le_iff_le_add.mpr (by rw [← two_mul]; exact hδ.2.le)
    have hn := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.le) hu
    rw [sin_sub_pi, neg_nonneg] at hn
    exact hs.not_ge hn
  calc
    δ = arccos (cos δ) := (arccos_cos hδ.1 hπ).symm
    _ = π / 2 := by rw [hc, arccos_zero]

/-- Recover a phase from X/K, choosing the branch by the sign of J.
For J = 0 and X/K = 1 this convention returns 2π, equivalent to zero. -/
noncomputable def phaseOf (X J K : ℝ) : ℝ :=
  if 0 < J then arccos (X / K) else 2 * π - arccos (X / K)

/-- The positive branch gives π/2 without assuming a phase in advance. -/
theorem phaseOf_eq_half_pi {X J K : ℝ} (hK : 0 < K) (hX : X = 0) (hJ : 0 < J) :
    phaseOf X J K = π / 2 := by
  have hz : X / K = 0 := (div_eq_iff hK.ne').mpr (by rw [hX, zero_mul])
  rw [phaseOf, ite_eq_left hJ, hz, arccos_zero]

end UTZT
