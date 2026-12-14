module

public import UTZT.Leptons
public import UTZT.Branches

/-!
# Continuity of the two residuals

We keep the matrix operations separate. The charged residual varies with b.
For the phase crossing b is fixed, so the mass matrix is affine in m.
We only divide by varying expressions after checking the spectral gaps
and the bound on the electron probability.
-/

@[expose] public section

namespace UTZT

/-- Componentwise continuity for a complex entry. -/
structure Z.Cts (v : ℝ → Z) (s : Set ℝ) : Prop where
  re : ContinuousOn (fun m => (v m).re) s
  im : ContinuousOn (fun m => (v m).im) s

namespace Z.Cts

variable {s : Set ℝ} {u v : ℝ → Z}

theorem constant (z : Z) (s : Set ℝ) : Cts (fun _ => z) s :=
  ⟨continuousOn_const, continuousOn_const⟩

theorem plus (hu : Cts u s) (hv : Cts v s) : Cts (fun m => (u m).plus (v m)) s :=
  ⟨hu.re.add hv.re, hu.im.add hv.im⟩

theorem mul (hu : Cts u s) (hv : Cts v s) : Cts (fun m => (u m).mul (v m)) s :=
  ⟨(hu.re.mul hv.re).sub (hu.im.mul hv.im), (hu.re.mul hv.im).add (hu.im.mul hv.re)⟩

theorem scale (hu : Cts u s) {a : ℝ → ℝ} (ha : ContinuousOn a s) :
    Cts (fun m => (u m).scale (a m)) s :=
  ⟨hu.re.mul ha, hu.im.mul ha⟩

theorem conj (hu : Cts u s) : Cts (fun m => (u m).conj) s :=
  ⟨hu.re, hu.im.neg⟩

theorem sq (hu : Cts u s) : ContinuousOn (fun m => (u m).sq) s :=
  (hu.re.mul hu.re).add (hu.im.mul hu.im)

end Z.Cts

/-- Componentwise continuity for a matrix. -/
structure M.Cts (v : ℝ → M) (s : Set ℝ) : Prop where
  a11 : Z.Cts (fun m => (v m).a11) s
  a12 : Z.Cts (fun m => (v m).a12) s
  a13 : Z.Cts (fun m => (v m).a13) s
  a21 : Z.Cts (fun m => (v m).a21) s
  a22 : Z.Cts (fun m => (v m).a22) s
  a23 : Z.Cts (fun m => (v m).a23) s
  a31 : Z.Cts (fun m => (v m).a31) s
  a32 : Z.Cts (fun m => (v m).a32) s
  a33 : Z.Cts (fun m => (v m).a33) s

namespace M.Cts

variable {s : Set ℝ} {u v : ℝ → M}

theorem constant (v : M) (s : Set ℝ) : Cts (fun _ => v) s :=
  ⟨Z.Cts.constant v.a11 s, Z.Cts.constant v.a12 s, Z.Cts.constant v.a13 s,
   Z.Cts.constant v.a21 s, Z.Cts.constant v.a22 s, Z.Cts.constant v.a23 s,
   Z.Cts.constant v.a31 s, Z.Cts.constant v.a32 s, Z.Cts.constant v.a33 s⟩

theorem adj (hu : Cts u s) : Cts (fun m => (u m).adj) s :=
  ⟨hu.a11.conj, hu.a21.conj, hu.a31.conj,
   hu.a12.conj, hu.a22.conj, hu.a32.conj,
   hu.a13.conj, hu.a23.conj, hu.a33.conj⟩

theorem mul (hu : Cts u s) (hv : Cts v s) : Cts (fun m => (u m).mul (v m)) s :=
  ⟨((hu.a11.mul hv.a11).plus (hu.a12.mul hv.a21)).plus (hu.a13.mul hv.a31),
   ((hu.a11.mul hv.a12).plus (hu.a12.mul hv.a22)).plus (hu.a13.mul hv.a32),
   ((hu.a11.mul hv.a13).plus (hu.a12.mul hv.a23)).plus (hu.a13.mul hv.a33),
   ((hu.a21.mul hv.a11).plus (hu.a22.mul hv.a21)).plus (hu.a23.mul hv.a31),
   ((hu.a21.mul hv.a12).plus (hu.a22.mul hv.a22)).plus (hu.a23.mul hv.a32),
   ((hu.a21.mul hv.a13).plus (hu.a22.mul hv.a23)).plus (hu.a23.mul hv.a33),
   ((hu.a31.mul hv.a11).plus (hu.a32.mul hv.a21)).plus (hu.a33.mul hv.a31),
   ((hu.a31.mul hv.a12).plus (hu.a32.mul hv.a22)).plus (hu.a33.mul hv.a32),
   ((hu.a31.mul hv.a13).plus (hu.a32.mul hv.a23)).plus (hu.a33.mul hv.a33)⟩

theorem shift (hu : Cts u s) {a : ℝ → ℝ} (ha : ContinuousOn a s) :
    Cts (fun m => (u m).shift (a m)) s :=
  ⟨⟨hu.a11.re.sub ha, hu.a11.im⟩, hu.a12, hu.a13,
   hu.a21, ⟨hu.a22.re.sub ha, hu.a22.im⟩, hu.a23,
   hu.a31, hu.a32, ⟨hu.a33.re.sub ha, hu.a33.im⟩⟩

theorem proj (hu : Cts u s) {x y z : ℝ → ℝ}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) (hz : ContinuousOn z s)
    (hxy : ∀ m ∈ s, x m ≠ y m) (hxz : ∀ m ∈ s, x m ≠ z m) :
    Cts (fun m => (u m).proj (x m) (y m) (z m)) s := by
  have hw := (hu.shift hy).mul (hu.shift hz)
  have ht : ContinuousOn (fun m => 1 / ((x m - y m) * (x m - z m))) s :=
    continuousOn_const.div ((hx.sub hy).mul (hx.sub hz))
      (fun m hm => mul_ne_zero (sub_ne_zero.mpr (hxy m hm)) (sub_ne_zero.mpr (hxz m hm)))
  exact ⟨hw.a11.scale ht, hw.a12.scale ht, hw.a13.scale ht,
    hw.a21.scale ht, hw.a22.scale ht, hw.a23.scale ht,
    hw.a31.scale ht, hw.a32.scale ht, hw.a33.scale ht⟩

theorem regular (hu : Cts u s) : M.Regular u s :=
  ⟨hu.a11.re, hu.a22.re, hu.a33.re, ((hu.a12.mul hu.a23).mul hu.a13.conj).re.const_mul 2,
   hu.a23.sq, hu.a13.sq, hu.a12.sq⟩

end M.Cts

namespace A

private theorem V_cts (s : Set ℝ) : M.Cts V s := by
  have ha : ContinuousOn a s :=
    ((continuousOn_const (c := de1 + de2 + de3)).sub
      ((continuousOn_id' s).mul_const (dd1 + dd2 + dd3))).div_const (du1 + du2 + du3)
  have entry (u d : ℝ) : Z.Cts (fun b => Z.real (a b * u + b * d)) s :=
    ⟨(ha.mul_const u).add ((continuousOn_id' s).mul_const d), continuousOn_const⟩
  have h0 := Z.Cts.constant (Z.real 0) s
  have h12 := entry U.a12.re D.a12.re
  have h23 := entry U.a23.re D.a23.re
  exact ⟨h0, h12, h0, h12, entry U.a22.re D.a22.re, h23, h0, h23, entry U.a33.re D.a33.re⟩

private theorem norm_cts {s : Set ℝ} {v : ℝ → M} (h : M.Cts v s) :
    ContinuousOn (fun m => realNormSq (v m)) s := by
  have term {z : ℝ → Z} (hz : Z.Cts z s) :
      ContinuousOn (fun m => (z m).re * (z m).re) s := hz.re.mul hz.re
  have r1 := ((term h.a11).add (term h.a12)).add (term h.a13)
  have r2 := ((r1.add (term h.a21)).add (term h.a22)).add (term h.a23)
  exact ((r2.add (term h.a31)).add (term h.a32)).add (term h.a33)

/-- The charged residual is a polynomial in b with constant denominators. -/
theorem chargedResidual_continuousOn (s : Set ℝ) : ContinuousOn chargedResidual s := by
  have hv := V_cts s
  have hc : ContinuousOn ceSq s :=
    ((continuousOn_const (c := de1 * de1 + de2 * de2 + de3 * de3)).sub
      (norm_cts hv)).div_const (realNormSq W)
  have hw := (hc.mul_const W.a12.re).mul_const W.a12.re
  exact (hv.a33.re.mul ((hv.a12.re.mul hv.a12.re).add hw)).add_const (de1 * de2 * de3)

/-- For fixed b, only the real multiple of F varies in the mass matrix. -/
theorem mass_cts (b : ℝ) (s : Set ℝ) : M.Cts (mass b) s := by
  let l := M.mul (M.mul (N b) (Fi b)) (M.tr (N b))
  have entry (z : Z) (f : ℝ) :
      Z.Cts (fun m => Z.plus (Z.scale z (-mr)) (Z.real (m * f))) s := by
    have h : Z.Cts (fun m => Z.real (m * f)) s :=
      ⟨(continuousOn_id' s).mul_const f, continuousOn_const⟩
    exact (Z.Cts.constant (Z.scale z (-mr)) s).plus h
  exact ⟨entry l.a11 (F b).a11.re, entry l.a12 (F b).a12.re, entry l.a13 (F b).a13.re,
    entry l.a21 (F b).a21.re, entry l.a22 (F b).a22.re, entry l.a23 (F b).a23.re,
    entry l.a31 (F b).a31.re, entry l.a32 (F b).a32.re, entry l.a33 (F b).a33.re⟩

theorem C_cts (b : ℝ) (s : Set ℝ) : M.Cts (C b) s := by
  have hv := M.Cts.constant (M.columns (E b) de1 de2 de3) s
  have hm := mass_cts b s
  exact (hv.adj.mul (hm.mul hm.adj)).mul hv

/-- All seven coefficient functions used by the root-continuity argument. -/
theorem C_regular (b : ℝ) (s : Set ℝ) : M.Regular (fun m => C b m) s :=
  (C_cts b s).regular

private theorem phase_numerator {s : Set ℝ} {a b c d : ℝ → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (hd : ContinuousOn d s) (h : ∀ m ∈ s, c m < 1) :
    ContinuousOn (fun m => d m - (a m / (1 - c m)) * (1 - (b m / (1 - c m))) -
      (1 - (a m / (1 - c m))) * (b m / (1 - c m)) * c m) s := by
  have one : ContinuousOn (fun _ : ℝ => (1 : ℝ)) s := continuousOn_const
  have den := one.sub hc
  have nz (m : ℝ) (hm : m ∈ s) := (sub_pos.mpr (h m hm)).ne'
  have q := ha.div den nz
  have r := hb.div den nz
  exact (hd.sub (q.mul (one.sub r))).sub (((one.sub q).mul r).mul hc)

private theorem projected_numerator {u : ℝ → M} {s : Set ℝ} {x y z : ℝ → ℝ}
    (hc : M.Cts u s)
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) (hz : ContinuousOn z s)
    (hxy : ∀ m ∈ s, x m < y m) (hyz : ∀ m ∈ s, y m < z m)
    (hp : ∀ m ∈ s, ((u m).proj (z m) (x m) (y m)).a11.re < 1) :
    ContinuousOn (fun m =>
      let p := ((u m).proj (z m) (x m) (y m)).a11.re
      let q := ((u m).proj (y m) (x m) (z m)).a11.re / (1 - p)
      let r := ((u m).proj (z m) (x m) (y m)).a22.re / (1 - p)
      ((u m).proj (x m) (y m) (z m)).a22.re - q * (1 - r) - (1 - q) * r * p) s := by
  have hxz (m : ℝ) (hm : m ∈ s) := (hxy m hm).trans (hyz m hm)
  have h1 := hc.proj hx hy hz (fun m hm => (hxy m hm).ne) (fun m hm => (hxz m hm).ne)
  have h2 := hc.proj hy hx hz (fun m hm => (hxy m hm).ne') (fun m hm => (hyz m hm).ne)
  have h3 := hc.proj hz hx hy (fun m hm => (hxz m hm).ne') (fun m hm => (hyz m hm).ne')
  exact phase_numerator h2.a11.re h3.a22.re h3.a11.re h1.a22.re hp

/-- Simple ordered eigenvalues and a nonzero mixing denominator suffice for
continuity of the residual along the branch. -/
theorem X_continuousOn (b : ℝ) {s : Set ℝ} {x y z : ℝ → ℝ}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) (hz : ContinuousOn z s)
    (hxy : ∀ m ∈ s, x m < y m) (hyz : ∀ m ∈ s, y m < z m)
    (hp : ∀ m ∈ s, mix13 b m (x m) (y m) (z m) < 1) :
    ContinuousOn (fun m => X b m (x m) (y m) (z m)) s := by
  delta X
  delta mix12 mix23
  delta mix13 at hp ⊢
  with_reducible exact projected_numerator (C_cts b s) hx hy hz hxy hyz hp

end A
end UTZT
