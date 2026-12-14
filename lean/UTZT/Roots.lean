module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring.Basic

/-!
# Continuous roots on isolating intervals

The parameter set need not be compact. Only the interval containing the root
is used as a compact space. The cubic below uses real coefficients, with the
three squared off-diagonal moduli ordered by the opposite diagonal entry.
-/

@[expose] public section

namespace UTZT

open Set

/-- A unique, sign-bracketed root varies continuously with the parameter. -/
theorem exists_continuousOn_root {s : Set ℝ} {a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hab : a ≤ b)
    (hc : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2) (s ×ˢ Icc a b))
    (hsign : ∀ t ∈ s, f t a * f t b < 0)
    (huniq : ∀ t ∈ s, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      f t x = 0 → f t y = 0 → x = y) :
    ∃ g : ℝ → ℝ, ContinuousOn g s ∧ ∀ t ∈ s, g t ∈ Icc a b ∧ f t (g t) = 0 := by
  classical
  have he (t : ℝ) (ht : t ∈ s) : ∃ x ∈ Icc a b, f t x = 0 := by
    have hslice : ContinuousOn (f t) (Icc a b) :=
      hc.comp (f := fun x : ℝ => (t, x)) (Continuous.prodMk_right t).continuousOn
        (fun _ hx => ⟨ht, hx⟩)
    change (0 : ℝ) ∈ f t '' Icc a b
    rcases mul_neg_iff.mp (hsign t ht) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab hslice ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab hslice ⟨ha.le, hb.le⟩
  let g : ℝ → ℝ := fun t => if ht : t ∈ s then (he t ht).choose else a
  have hg (t : ℝ) (ht : t ∈ s) : g t ∈ Icc a b ∧ f t (g t) = 0 := by
    simpa only [g, dite_eq_left ht] using (he t ht).choose_spec
  -- In the subspace product, the graph is precisely the closed zero set.
  let G : s → Icc a b := fun t => ⟨g t, (hg t t.property).1⟩
  have hG : Continuous G := by
    apply continuous_of_isClosed_graph
    have hgraph : Function.graph G = {z : s × Icc a b | f z.1 z.2 = 0} := by
      apply Set.ext
      intro z
      change G z.1 = z.2 ↔ f z.1 z.2 = 0
      constructor
      · intro hz
        rw [← hz]
        exact (hg z.1 z.1.property).2
      · intro hz
        exact Subtype.ext (huniq z.1 z.1.property _ (G z.1).property _ z.2.property
          (hg z.1 z.1.property).2 hz)
    rw [hgraph]
    have hres : Continuous (fun z : s × Icc a b => f z.1 z.2) :=
      hc.comp_continuous (f := fun z : s × Icc a b => ((z.1 : ℝ), (z.2 : ℝ)))
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        (fun z => ⟨z.1.property, z.2.property⟩)
    exact isClosed_eq hres continuous_const
  exact ⟨g, continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hG), hg⟩

/-- Real determinant form of the three-by-three characteristic polynomial. -/
noncomputable def detCubic (a b c k p q r x : ℝ) : ℝ :=
  (a - x) * (b - x) * (c - x) + k - (a - x) * p - (b - x) * q - (c - x) * r

/-- Polynomial divided difference, also defined when the arguments coincide. -/
noncomputable def detSecant (a b c p q r x y : ℝ) : ℝ :=
  p + q + r - (a * b + a * c + b * c) + (a + b + c) * (x + y) - (x^2 + x*y + y^2)

theorem detCubic_sub (a b c k p q r x y : ℝ) :
    detCubic a b c k p q r x - detCubic a b c k p q r y =
      (x - y) * detSecant a b c p q r x y := by
  unfold detCubic detSecant
  ring1

/-- Either a strictly positive or a strictly negative secant bound suffices. -/
theorem detCubic_root_unique {a b c k p q r l u : ℝ}
    (hsec : ∀ x ∈ Icc l u, ∀ y ∈ Icc l u, detSecant a b c p q r x y ≠ 0)
    (x : ℝ) (hx : x ∈ Icc l u) (y : ℝ) (hy : y ∈ Icc l u)
    (hfx : detCubic a b c k p q r x = 0) (hfy : detCubic a b c k p q r y = 0) :
    x = y := by
  have h := detCubic_sub a b c k p q r x y
  rw [hfx, hfy, sub_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (hsec x hx y hy))

section Families

variable {s : Set ℝ} {l u : ℝ} {a b c k p q r : ℝ → ℝ}

/-- Coefficient continuity suffices for joint continuity on the rectangle. -/
theorem continuousOn_detCubic
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (hk : ContinuousOn k s) (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hr : ContinuousOn r s) :
    ContinuousOn (fun z : ℝ × ℝ =>
      detCubic (a z.1) (b z.1) (c z.1) (k z.1) (p z.1) (q z.1) (r z.1) z.2)
      (s ×ˢ Icc l u) := by
  have hm : MapsTo Prod.fst (s ×ˢ Icc l u) s := fun _ hz => hz.1
  have ha' := (ha.comp continuousOn_fst hm).sub continuousOn_snd
  have hb' := (hb.comp continuousOn_fst hm).sub continuousOn_snd
  have hc' := (hc.comp continuousOn_fst hm).sub continuousOn_snd
  have hbase := ((ha'.mul hb').mul hc').add (hk.comp continuousOn_fst hm)
  have hfirst := hbase.sub (ha'.mul (hp.comp continuousOn_fst hm))
  have hsecond := hfirst.sub (hb'.mul (hq.comp continuousOn_fst hm))
  exact hsecond.sub (hc'.mul (hr.comp continuousOn_fst hm))

/-- The version for a direct proof of joint continuity of the determinant. -/
theorem exists_continuousOn_detCubic_root_of_joint
    (hlu : l ≤ u)
    (hjoint : ContinuousOn (fun z : ℝ × ℝ =>
      detCubic (a z.1) (b z.1) (c z.1) (k z.1) (p z.1) (q z.1) (r z.1) z.2)
      (s ×ˢ Icc l u))
    (hsign : ∀ t ∈ s,
      detCubic (a t) (b t) (c t) (k t) (p t) (q t) (r t) l *
      detCubic (a t) (b t) (c t) (k t) (p t) (q t) (r t) u < 0)
    (hsec : ∀ t ∈ s, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      detSecant (a t) (b t) (c t) (p t) (q t) (r t) x y ≠ 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g s ∧ ∀ t ∈ s, g t ∈ Icc l u ∧
      detCubic (a t) (b t) (c t) (k t) (p t) (q t) (r t) (g t) = 0 := by
  exact exists_continuousOn_root
    (f := fun t => detCubic (a t) (b t) (c t) (k t) (p t) (q t) (r t))
    hlu hjoint hsign (fun t ht => detCubic_root_unique (k := k t) (hsec t ht))

/-- An isolated root branch for a family of Hermitian cubics. -/
theorem exists_continuousOn_detCubic_root
    (hlu : l ≤ u)
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (hk : ContinuousOn k s) (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hr : ContinuousOn r s)
    (hsign : ∀ t ∈ s,
      detCubic (a t) (b t) (c t) (k t) (p t) (q t) (r t) l *
      detCubic (a t) (b t) (c t) (k t) (p t) (q t) (r t) u < 0)
    (hsec : ∀ t ∈ s, ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      detSecant (a t) (b t) (c t) (p t) (q t) (r t) x y ≠ 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g s ∧ ∀ t ∈ s, g t ∈ Icc l u ∧
      detCubic (a t) (b t) (c t) (k t) (p t) (q t) (r t) (g t) = 0 :=
  exists_continuousOn_detCubic_root_of_joint hlu
    (continuousOn_detCubic ha hb hc hk hp hq hr) hsign hsec

end Families

end UTZT
