module

public import UTZT.Checks
public import UTZT.Continuous
public import UTZT.Phase

/-!
The endpoint sign tests apply to the same three continuous roots as the
uniform score bound. The only parameter varied on this path is m_L.
-/
@[expose] public section

namespace UTZT.A
open Set

theorem chargedRoot : ∃ b ∈ Icc bLo bHi, chargedResidual b = 0 := by
  obtain ⟨hl,ha,hb⟩ := chargedSigns
  exact intermediate_value_Icc' hl (chargedResidual_continuousOn _) ⟨hb.le, ha.le⟩

theorem ordered : mLo ≤ mHi ∧ xLo ≤ xHi ∧ yLo ≤ yHi ∧ zLo ≤ zHi := by
  enclose []

def Spectral (b m x y z : ℝ) : Prop :=
  x ∈ Icc xLo xHi ∧ (C b m).det x = 0 ∧
  y ∈ Icc yLo yHi ∧ (C b m).det y = 0 ∧
  z ∈ Icc zLo zHi ∧ (C b m).det z = 0

theorem leftX {b x y z : ℝ} (hb : b ∈ Icc bLo bHi)
    (hs : Spectral b mLo x y z) : X b mLo x y z < 0 := by
  obtain ⟨hx,ex,hy,ey,hz,ez⟩ := hs
  have hm : mLo ∈ Icc mLo mHi := left_mem_Icc.mpr ordered.1
  obtain ⟨sx,sy,sz⟩ := leftBrackets hb
  apply leftSign hb
  · exact M.refineRoot hx ex (secX hb hm) (by enclose []) (by enclose []) (by enclose []) sx
  · exact M.refineRoot hy ey (secY hb hm) (by enclose []) (by enclose []) (by enclose []) sy
  · exact M.refineRoot hz ez (secZ hb hm) (by enclose []) (by enclose []) (by enclose []) sz

theorem rightX {b x y z : ℝ} (hb : b ∈ Icc bLo bHi)
    (hs : Spectral b mHi x y z) : 0 < X b mHi x y z := by
  obtain ⟨hx,ex,hy,ey,hz,ez⟩ := hs
  have hm : mHi ∈ Icc mLo mHi := right_mem_Icc.mpr ordered.1
  obtain ⟨sx,sy,sz⟩ := rightBrackets hb
  apply rightSign hb
  · exact M.refineRoot hx ex (secX hb hm) (by enclose []) (by enclose []) (by enclose []) sx
  · exact M.refineRoot hy ey (secY hb hm) (by enclose []) (by enclose []) (by enclose []) sy
  · exact M.refineRoot hz ez (secZ hb hm) (by enclose []) (by enclose []) (by enclose []) sz

theorem crossing {b : ℝ} (hb : b ∈ Icc bLo bHi) :
    ∃ m ∈ Icc mLo mHi, ∃ x y z : ℝ,
      Spectral b m x y z ∧ X b m x y z = 0 ∧ LeptonBox b m x y z := by
  obtain ⟨hm,hx,hy,hz⟩ := ordered
  have reg := C_regular b (Icc mLo mHi)
  obtain ⟨x,cx,ex⟩ := M.branch reg hx (fun _ h => (wide hb h).1) (fun _ h => secX hb h)
  obtain ⟨y,cy,ey⟩ := M.branch reg hy (fun _ h => (wide hb h).2.1) (fun _ h => secY hb h)
  obtain ⟨z,cz,ez⟩ := M.branch reg hz (fun _ h => (wide hb h).2.2) (fun _ h => secZ hb h)
  have spec (m : ℝ) (h : m ∈ Icc mLo mHi) : Spectral b m (x m) (y m) (z m) :=
    ⟨(ex m h).1, (ex m h).2, (ey m h).1, (ey m h).2, (ez m h).1, (ez m h).2⟩
  have box (m : ℝ) (h : m ∈ Icc mLo mHi) :=
    leptonBox hb h (ex m h).1 (ey m h).1 (ez m h).1
  have c := X_continuousOn b cx cy cz (fun m h => (box m h).2.1)
    (fun m h => (box m h).2.2.1) (fun m h => (box m h).2.2.2.1)
  have l := leftX hb (spec _ (left_mem_Icc.mpr hm))
  have r := rightX hb (spec _ (right_mem_Icc.mpr hm))
  obtain ⟨m,h,e,_⟩ := exists_phase_zero (J := fun m => J b m (x m) (y m) (z m))
    hm c l r (fun m h => (box m h).2.2.2.2.1)
  exact ⟨m,h,x m,y m,z m,spec m h,e,box m h⟩

end UTZT.A
