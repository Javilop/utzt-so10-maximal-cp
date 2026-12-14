module

public import UTZT.Quarks
public import UTZT.Score
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Four quark observables at A

The inputs to the score are the three CKM mixing angles in order 12, 23,
13 and the CKM phase, all in degrees. The four residuals use the same
convention as `mix` and `ckm` in `src/certificate.py`.
-/

@[expose] public section

namespace UTZT.A
noncomputable section

def ckm13 : ℝ := ckm.a13.sq
def ckm12 : ℝ := ckm.a12.sq / (1 - ckm13)
def ckm23 : ℝ := ckm.a23.sq / (1 - ckm13)

def ckmJ : ℝ :=
  (((ckm.a11.mul ckm.a21.conj).mul ckm.a22).mul ckm.a12.conj).im

def ckmX : ℝ := ckm.a21.sq - ckm12 * (1 - ckm23) - (1 - ckm12) * ckm23 * ckm13
def ckmY : ℝ := 2 * ckmJ / (1 - ckm13)

def radians (d : ℝ) : ℝ := Real.pi * d / 180

def angleDiff (p d : ℝ) : ℝ :=
  Real.sin (radians d) * Real.sin (radians d) - p

def phaseDiff (d : ℝ) : ℝ :=
  Real.sin (radians d) * ckmX - Real.cos (radians d) * ckmY

/-- Strict endpoint tests for the four quark intervals used by `UTZT.narrow_bound`. -/
def CKMSigns : Prop :=
  0 < ckmX ∧ 0 < ckmY ∧
  angleDiff ckm12 13.0251179781 < 0 ∧ 0 < angleDiff ckm12 13.0251179782 ∧
  angleDiff ckm23 2.7815630301 < 0 ∧ 0 < angleDiff ckm23 2.7815630302 ∧
  angleDiff ckm13 0.2421924111 < 0 ∧ 0 < angleDiff ckm13 0.2421924112 ∧
  phaseDiff 67.0747557285 < 0 ∧ 0 < phaseDiff 67.0747557286

/-- Mixing equations together with the domain checks of the CKM calculation. -/
def CKMEq (x y z d : ℝ) : Prop :=
  angleDiff ckm12 x = 0 ∧ angleDiff ckm23 y = 0 ∧ angleDiff ckm13 z = 0 ∧
  phaseDiff d = 0 ∧ 0 < ckmX ∧ 0 < ckmY ∧
  ckm13 ∈ Set.Ioo (0 : ℝ) 1 ∧ ckm12 ∈ Set.Ioo (0 : ℝ) 1 ∧ ckm23 ∈ Set.Ioo (0 : ℝ) 1

private theorem radians_continuous : Continuous radians :=
  (continuous_const.mul continuous_id).div_const _

private theorem angle_root {p lo hi : ℝ} (ord : lo ≤ hi)
    (hl : angleDiff p lo < 0) (hh : 0 < angleDiff p hi) :
    ∃ d ∈ Set.Icc lo hi, angleDiff p d = 0 ∧ p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs := Real.continuous_sin.comp radians_continuous
  have hc : Continuous (angleDiff p) := (hs.mul hs).sub continuous_const
  have hz : (0 : ℝ) ∈ angleDiff p '' Set.Icc lo hi :=
    intermediate_value_Icc ord hc.continuousOn ⟨hl.le, hh.le⟩
  obtain ⟨d,hd,he⟩ := hz
  unfold angleDiff at hl hh
  rw [← sq] at hl hh
  exact ⟨d, hd, he, lt_of_le_of_lt (sq_nonneg _) (sub_neg.mp hl),
    lt_of_lt_of_le (sub_pos.mp hh) (Real.sin_sq_le_one _)⟩

private theorem phase_root {lo hi : ℝ} (ord : lo ≤ hi)
    (hl : phaseDiff lo < 0) (hh : 0 < phaseDiff hi) :
    ∃ d ∈ Set.Icc lo hi, phaseDiff d = 0 := by
  have hs := Real.continuous_sin.comp radians_continuous
  have hc := Real.continuous_cos.comp radians_continuous
  have h : Continuous phaseDiff :=
    (hs.mul continuous_const).sub (hc.mul continuous_const)
  exact intermediate_value_Icc ord h.continuousOn ⟨hl.le, hh.le⟩

/-- Existence in the four first-quadrant brackets follows by continuity. -/
theorem exists_ckm (h : CKMSigns) :
    ∃ x y z d : ℝ,
      x ∈ Set.Icc 13.0251179781 13.0251179782 ∧
      y ∈ Set.Icc 2.7815630301 2.7815630302 ∧
      z ∈ Set.Icc 0.2421924111 0.2421924112 ∧
      d ∈ Set.Icc 67.0747557285 67.0747557286 ∧ CKMEq x y z d := by
  obtain ⟨hX,hY,xl,xh,yl,yh,zl,zh,dl,dh⟩ := h
  obtain ⟨x,hx,ex,px⟩ := angle_root (by norm_num) xl xh
  obtain ⟨y,hy,ey,py⟩ := angle_root (by norm_num) yl yh
  obtain ⟨z,hz,ez,pz⟩ := angle_root (by norm_num) zl zh
  obtain ⟨d,hd,ed⟩ := phase_root (by norm_num) dl dh
  exact ⟨x,y,z,d,hx,hy,hz,hd,ex,ey,ez,ed,hX,hY,pz,px,py⟩

end
end UTZT.A
