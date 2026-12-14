module

public import UTZT.Linear
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Point A: quark matrices and charged-lepton equation

The real template has signed eigenvalues `(-u,v,w)` for the two quark
sectors at A. The 12 and 23 links use phase differences `alpha` and
`beta - alpha`, respectively. All inputs are exact decimals.
-/

@[expose] public section

namespace UTZT.A

noncomputable section

def ru : ℝ := 0.8428968086167279
def rd : ℝ := 0.830025548957919
def alpha : ℝ := 1.5430270561197417
def beta : ℝ := 1.4253981935021094
def t : ℝ := 53.68819832354155
def cnu : ℝ := 0.08441187545118534
def mr : ℝ := 0.5711755515191169

-- Signed Yukawa eigenvalues in generation order.
def du1 : ℝ := -0.00000254
def du2 : ℝ := 0.00137
def du3 : ℝ := 0.428
def dd1 : ℝ := -0.00000656
def dd2 : ℝ := 0.000124
def dd3 : ℝ := 0.0057
def de1 : ℝ := 0.00000270341
def de2 : ℝ := -0.000570705
def de3 : ℝ := 0.0097020

/-- Symmetric real matrix with zeros at 11, 13 and 31. -/
def symmetricTexture (c d f a : ℝ) : M :=
  ⟨Z.real 0, Z.real c, Z.real 0,
   Z.real c, Z.real d, Z.real f,
   Z.real 0, Z.real f, Z.real a⟩

/-- The inputs u, v and w are positive. The ratio is the 33 entry divided by w. -/
def template (u v w ratio : ℝ) : M :=
  let a := w * ratio
  let c := Real.sqrt (u * v * w / a)
  let f := Real.sqrt ((a + u) * (a - v) * (w - a) / a)
  symmetricTexture c (-u + v + w - a) f a

def phaseFactor (φ : ℝ) : Z := ⟨Real.cos φ, Real.sin φ⟩

/-- Normalize the complex number u - t d exp(iφ). -/
def linkPhase (u d φ : ℝ) : Z :=
  let z := ((phaseFactor φ).scale (-t * d)).plus (Z.real u)
  z.scale (1 / Real.sqrt z.sq)

structure QuarkParts where
  U : M
  D : M
  W : M

/-- Store the real parts U and D and the imaginary part W of the down matrix. -/
def quarks : QuarkParts :=
  let up := template (-du1) du2 du3 ru
  let down := template (-dd1) dd2 dd3 rd
  let z12 := linkPhase up.a12.re down.a12.re alpha
  let z23 := linkPhase up.a23.re down.a23.re (beta - alpha)
  let v12 := (z12.mul (phaseFactor alpha).conj).scale down.a12.re
  let v23 := (z23.mul (phaseFactor (beta - alpha)).conj).scale down.a23.re
  ⟨symmetricTexture (z12.re * up.a12.re) up.a22.re (z23.re * up.a23.re) up.a33.re,
   symmetricTexture v12.re down.a22.re v23.re down.a33.re,
   ⟨Z.real 0, Z.real v12.im, Z.real 0,
    Z.real (-v12.im), Z.real 0, Z.real v23.im,
    Z.real 0, Z.real (-v23.im), Z.real 0⟩⟩

def U : M := quarks.U
def D : M := quarks.D
def W : M := quarks.W

def a (b : ℝ) : ℝ := (de1 + de2 + de3 - b * (dd1 + dd2 + dd3)) / (du1 + du2 + du3)

/-- Real part of the charged-lepton Yukawa matrix at a trial b. -/
def charged (b : ℝ) : M :=
  symmetricTexture (a b * U.a12.re + b * D.a12.re) (a b * U.a22.re + b * D.a22.re)
    (a b * U.a23.re + b * D.a23.re) (a b * U.a33.re + b * D.a33.re)

def V (b : ℝ) : M := charged b

/-- Squared Frobenius norm of the real part. -/
def realNormSq (m : M) : ℝ :=
  m.a11.re * m.a11.re + m.a12.re * m.a12.re + m.a13.re * m.a13.re +
  m.a21.re * m.a21.re + m.a22.re * m.a22.re + m.a23.re * m.a23.re +
  m.a31.re * m.a31.re + m.a32.re * m.a32.re + m.a33.re * m.a33.re

def ceSq (b : ℝ) : ℝ :=
  (de1 * de1 + de2 * de2 + de3 * de3 - realNormSq (V b)) / realNormSq W

/-- Determinant equation after eliminating the square of the charged coefficient. -/
def chargedResidual (b : ℝ) : ℝ :=
  let v := V b
  v.a33.re * (v.a12.re * v.a12.re + ceSq b * W.a12.re * W.a12.re) + de1 * de2 * de3

/-- Point A uses the negative sign of the charged coefficient. -/
def ce (b : ℝ) : ℝ := -Real.sqrt (ceSq b)

/-- Form the matrix R + i h W, where R is real. -/
def withW (R : M) (h : ℝ) : M :=
  let entry (r w : Z) : Z := ⟨r.re, h * w.re⟩
  ⟨entry R.a11 W.a11, entry R.a12 W.a12, entry R.a13 W.a13,
   entry R.a21 W.a21, entry R.a22 W.a22, entry R.a23 W.a23,
   entry R.a31 W.a31, entry R.a32 W.a32, entry R.a33 W.a33⟩

def Yu : M := withW U t
def Yd : M := withW D 1
def Vu : M := Yu.columns du1 du2 du3
def Vd : M := Yd.columns dd1 dd2 dd3
def ckm : M := Vu.adj.mul Vd

end
end UTZT.A
