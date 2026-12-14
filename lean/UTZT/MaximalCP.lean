module

public import UTZT.Crossing
public import UTZT.ChargedUnique

/-!
# An exact 90° crossing with a small nine-term score

The real-valued equations are those of the fixed-scale calculation at A.
Only the coefficient m_L varies from the tabulated point. The unknown b
is solved first, independently of m_L. The three ordered squared masses
solve the same characteristic equation at the same m_L.
-/
@[expose] public section

namespace UTZT.A
open Set

/-- At the zero, any normalized phase satisfying the two invariant
identities of Section 3 must be π/2. -/
theorem invariantPhase {p X J K : ℝ} (hp : p < 1) (hX : X = 0)
    (hJ : 0 < J) (hK : 0 < K) (δ : ℝ) (hd : δ ∈ Ico 0 (2 * Real.pi))
    (hx : X = K * Real.cos δ) (hj : J = (1 - p) * K / 2 * Real.sin δ) :
    δ = Real.pi / 2 :=
  delta_eq_half_pi hd hK (half_pos (mul_pos (sub_pos.mpr hp) hK)) hx hj hX hJ

/-- Existence for the explicit inputs in Quarks, without interval or
continuity hypotheses. The four quark angles are in degrees. The lepton
phase is in radians and the squared masses are in eV². -/
theorem maximalCP :
    ∃ b m x y z u v w d : ℝ,
      b ∈ Icc bLo bHi ∧ chargedResidual b = 0 ∧ RegularInputs b ∧
      b ∈ Icc (-1.388050) (-1.388040) ∧
      (∀ a ∈ Icc (-1.388050) (-1.388040), chargedResidual a = 0 → a = b) ∧
      m ∈ Icc 14.327052777456867342103144 14.327052777456867342103145 ∧
      0 < x ∧ x < y ∧ y < z ∧
      (C b m).det x = 0 ∧ (C b m).det y = 0 ∧ (C b m).det z = 0 ∧
      u ∈ Icc 13.0251179781 13.0251179782 ∧ v ∈ Icc 2.7815630301 2.7815630302 ∧
      w ∈ Icc 0.2421924111 0.2421924112 ∧ d ∈ Icc 67.0747557285 67.0747557286 ∧
      CKMEq u v w d ∧ LeptonBox b m x y z ∧
      X b m x y z = 0 ∧ 0 < J b m x y z ∧ 0 < K b m x y z ∧
      phaseOf (X b m x y z) (J b m x y z) (K b m x y z) = Real.pi / 2 ∧
      (∀ δ ∈ Ico 0 (2 * Real.pi),
        X b m x y z = K b m x y z * Real.cos δ →
        J b m x y z = (1 - mix13 b m x y z) * K b m x y z / 2 * Real.sin δ →
        δ = Real.pi / 2) ∧
      narrowScore u v w d (mix12 b m x y z) (mix23 b m x y z)
        (mix13 b m x y z) (y - x) (z - x) < 0.75863 := by
  obtain ⟨b,hb,eb⟩ := chargedRoot
  have hwid : b ∈ Icc (-1.388050) (-1.388040) := by enclose [hb]
  obtain ⟨m,hm,x,y,z,hs,hX,box⟩ := crossing hb
  obtain ⟨_,ex,_,ey,_,ez⟩ := hs
  obtain ⟨u,v,w,d,hu,hv,hw,hd,hq⟩ := exists_ckm quarkSigns
  have ⟨hx,hxy,hyz,hp,hJ,hK,h12,h23,h13,h21,h31⟩ := box
  exact ⟨b,m,x,y,z,u,v,w,d,hb,eb,regularInputs hb,hwid,
    fun _ ha ea => chargedUnique ha hwid ea eb,hm,hx,hxy,hyz,ex,ey,ez,hu,hv,hw,hd,hq,
    box,hX,hJ,hK,phaseOf_eq_half_pi hK hX hJ,
    invariantPhase hp hX hJ hK,
    narrow_bound hu hv hw hd h12 h23 h13 h21 h31⟩

#print axioms maximalCP

end UTZT.A
