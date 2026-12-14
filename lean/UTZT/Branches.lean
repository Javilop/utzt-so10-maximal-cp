module

public import UTZT.Linear

/-!
# Root branches of the matrix determinant

Only the seven real coefficients used by the characteristic determinant
enter the continuity argument. A narrow sign bracket can then be checked
at any one parameter value while retaining the identity of the branch.
-/

@[expose] public section

namespace UTZT

open Set

/-- Continuity of the seven real inputs to `detCubic`, in argument order. -/
def M.Regular (h : ℝ → M) (s : Set ℝ) : Prop :=
  ContinuousOn (fun t => (h t).a11.re) s ∧
  ContinuousOn (fun t => (h t).a22.re) s ∧
  ContinuousOn (fun t => (h t).a33.re) s ∧
  ContinuousOn (fun t =>
    2 * (Z.mul (Z.mul (h t).a12 (h t).a23) (Z.conj (h t).a13)).re) s ∧
  ContinuousOn (fun t => Z.sq (h t).a23) s ∧
  ContinuousOn (fun t => Z.sq (h t).a13) s ∧
  ContinuousOn (fun t => Z.sq (h t).a12) s

/-- The selected root stays continuous throughout its isolating interval. -/
theorem M.branch {h : ℝ → M} {s : Set ℝ} {l u : ℝ}
    (reg : M.Regular h s) (hlu : l ≤ u)
    (hsign : ∀ t ∈ s, (h t).det l * (h t).det u < 0)
    (hsec : ∀ t ∈ s, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, (h t).sec x y ≠ 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g s ∧ ∀ t ∈ s, g t ∈ Icc l u ∧ (h t).det (g t) = 0 := by
  obtain ⟨ha, hb, hc, hk, hp, hq, hr⟩ := reg
  exact exists_continuousOn_detCubic_root hlu ha hb hc hk hp hq hr hsign hsec

/-- A sign bracket inside a wider uniqueness interval encloses the same root. -/
theorem M.refineRoot {m : M} {x l u a b : ℝ}
    (hx : x ∈ Icc l u) (hroot : m.det x = 0)
    (hsec : ∀ v ∈ Icc l u, ∀ w ∈ Icc l u, m.sec v w ≠ 0)
    (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u)
    (hsign : m.det a * m.det b < 0) : x ∈ Icc a b := by
  have hc : ContinuousOn m.det (Icc a b) := by
    unfold M.det detCubic
    fun_prop
  have he : (0 : ℝ) ∈ m.det '' Icc a b := by
    rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab hc ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab hc ⟨ha.le, hb.le⟩
  obtain ⟨y, hy, hfy⟩ := he
  have hy' : y ∈ Icc l u := ⟨hla.trans hy.1, hy.2.trans hbu⟩
  have hxy : x = y := detCubic_root_unique
    (a := m.a11.re) (b := m.a22.re) (c := m.a33.re)
    (k := 2 * (Z.mul (Z.mul m.a12 m.a23) (Z.conj m.a13)).re)
    (p := Z.sq m.a23) (q := Z.sq m.a13) (r := Z.sq m.a12)
    hsec x hx y hy' hroot hfy
  rw [hxy]
  exact hy

end UTZT
