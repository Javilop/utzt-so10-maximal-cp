module

public import UTZT.Windows
public import UTZT.Enclose

/-!
The charged residual has a strictly negative divided difference on the
original interval of A. The expression for the divided difference never
divides by x - y, so the sign test also covers coincident arguments.
-/

@[expose] public section

namespace UTZT.A
noncomputable section

private def slopeA : ℝ := -(dd1 + dd2 + dd3) / (du1 + du2 + du3)

private def slopeV (u d : ℝ) : ℝ := slopeA * u + d

private theorem link_sub (x y u d : ℝ) :
    (a x * u + x * d) - (a y * u + y * d) = (x - y) * slopeV u d := by
  unfold a slopeV slopeA
  ring

private def slopeNorm (x y : ℝ) : ℝ :=
  2 * ((V x).a12.re + (V y).a12.re) * slopeV U.a12.re D.a12.re +
      ((V x).a22.re + (V y).a22.re) * slopeV U.a22.re D.a22.re +
  2 * ((V x).a23.re + (V y).a23.re) * slopeV U.a23.re D.a23.re +
      ((V x).a33.re + (V y).a33.re) * slopeV U.a33.re D.a33.re

private theorem texture_sub {c d e f g h i j t p q r s : ℝ}
    (hc : c - g = t * p) (hd : d - h = t * q)
    (he : e - i = t * r) (hf : f - j = t * s) :
    realNormSq (symmetricTexture c d e f) - realNormSq (symmetricTexture g h i j) =
      t * (2 * (c + g) * p + (d + h) * q + 2 * (e + i) * r + (f + j) * s) := by
  unfold realNormSq symmetricTexture Z.real
  rw [show t * (2 * (c + g) * p + (d + h) * q + 2 * (e + i) * r + (f + j) * s) =
      2 * (c + g) * (t * p) + (d + h) * (t * q) +
      2 * (e + i) * (t * r) + (f + j) * (t * s) by ring, ← hc, ← hd, ← he, ← hf]
  ring

private theorem norm_sub (x y : ℝ) :
    realNormSq (V x) - realNormSq (V y) = (x - y) * slopeNorm x y := by
  exact texture_sub (link_sub x y U.a12.re D.a12.re) (link_sub x y U.a22.re D.a22.re)
    (link_sub x y U.a23.re D.a23.re) (link_sub x y U.a33.re D.a33.re)

private def chargedSecant (x y : ℝ) : ℝ :=
  slopeV U.a33.re D.a33.re *
    ((V x).a12.re * (V x).a12.re + ceSq x * W.a12.re * W.a12.re) +
  (V y).a33.re * (((V x).a12.re + (V y).a12.re) * slopeV U.a12.re D.a12.re -
    slopeNorm x y / realNormSq W * W.a12.re * W.a12.re)

private theorem product_sub {u v c d n m t p q r : ℝ} (s w z k : ℝ)
    (hu : u - v = t * p) (hc : c - d = t * q) (hn : n - m = t * r) :
    u * (c * c + (s - n) / w * z * z) + k - (v * (d * d + (s - m) / w * z * z) + k) =
    t * (p * (c * c + (s - n) / w * z * z) + v * ((c + d) * q - r / w * z * z)) := by
  rw [show t * (p * (c * c + (s - n) / w * z * z) + v * ((c + d) * q - r / w * z * z)) =
      (t * p) * (c * c + (s - n) / w * z * z) +
        v * ((c + d) * (t * q) - (t * r) / w * z * z) by ring, ← hu, ← hc, ← hn]
  ring

private theorem residual_sub (x y : ℝ) :
    chargedResidual x - chargedResidual y = (x - y) * chargedSecant x y := by
  exact product_sub (de1 * de1 + de2 * de2 + de3 * de3) (realNormSq W) W.a12.re
    (de1 * de2 * de3) (link_sub x y U.a33.re D.a33.re)
    (link_sub x y U.a12.re D.a12.re) (norm_sub x y)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- At most one root on the original charged-lepton interval for A. -/
theorem chargedUnique {x y : ℝ} (hx : x ∈ Set.Icc (-1.388050) (-1.388040))
    (hy : y ∈ Set.Icc (-1.388050) (-1.388040))
    (fx : chargedResidual x = 0) (fy : chargedResidual y = 0) : x = y := by
  have hn : chargedSecant x y < 0 := by enclose [hx,hy]
  have h := residual_sub x y
  rw [fx, fy, sub_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hn.ne)

end
end UTZT.A
