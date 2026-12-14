module

public import UTZT.Quarks

/-!
# Charged and neutral lepton matrices for A

These are the scalar formulas in `lepton_matrices` and `evaluate` of
`src/certificate.py`. The inputs b and m are the charged-sector root and
the coefficient m_L in eV. The final three arguments x, y and z are the
squared light masses in increasing order, in eV².
-/

@[expose] public section

namespace UTZT.A
noncomputable section

def r1 (b : ℝ) : ℝ := -(a b) / (b - 1)
def r2 (b : ℝ) : ℝ := 1 + 4 / (b - 1)

/-- The real symmetric texture F. -/
def F (b : ℝ) : M :=
  let c := Z.real ((U.a12.re - D.a12.re / r1 b) / (r2 b - 1))
  let d := Z.real ((U.a22.re - D.a22.re / r1 b) / (r2 b - 1))
  let e := Z.real ((U.a23.re - D.a23.re / r1 b) / (r2 b - 1))
  let f := Z.real ((U.a33.re - D.a33.re / r1 b) / (r2 b - 1))
  { a11 := Z.real 0, a12 := c, a13 := Z.real 0
    a21 := c, a22 := d, a23 := e
    a31 := Z.real 0, a32 := e, a33 := f }

/-- Charged-lepton Yukawa matrix, before taking its eigenvectors. -/
def E (b : ℝ) : M :=
  let v := V b
  let c : Z := ⟨v.a12.re, ce b * W.a12.re⟩
  let e : Z := ⟨v.a23.re, ce b * W.a23.re⟩
  { a11 := Z.real 0, a12 := c, a13 := Z.real 0
    a21 := Z.conj c, a22 := Z.real v.a22.re, a23 := e
    a31 := Z.real 0, a32 := Z.conj e, a33 := Z.real v.a33.re }

/-- Dirac neutrino Yukawa matrix. -/
def N (b : ℝ) : M :=
  let f := F b
  let c : Z := ⟨U.a12.re - 4 * r2 b * f.a12.re, cnu * W.a12.re / r1 b⟩
  let e : Z := ⟨U.a23.re - 4 * r2 b * f.a23.re, cnu * W.a23.re / r1 b⟩
  { a11 := Z.real 0, a12 := c, a13 := Z.real 0
    a21 := Z.conj c, a22 := Z.real (U.a22.re - 4 * r2 b * f.a22.re), a23 := e
    a31 := Z.real 0, a32 := Z.conj e, a33 := Z.real (U.a33.re - 4 * r2 b * f.a33.re) }

/-- Formula for the inverse of F when its 12 and 33 entries are nonzero. -/
def Fi (b : ℝ) : M :=
  let c := (F b).a12.re
  let d := (F b).a22.re
  let e := (F b).a23.re
  let f := (F b).a33.re
  { a11 := Z.real ((e * e / f - d) / (c * c)), a12 := Z.real (1 / c), a13 := Z.real (-e / (c * f))
    a21 := Z.real (1 / c), a22 := Z.real 0, a23 := Z.real 0
    a31 := Z.real (-e / (c * f)), a32 := Z.real 0, a33 := Z.real (1 / f) }

/-- The Majorana mass formula uses the ordinary transpose of N. -/
def mass (b m : ℝ) : M :=
  let f := F b
  let l := M.mul (M.mul (N b) (Fi b)) (M.tr (N b))
  { a11 := Z.plus (Z.scale l.a11 (-mr)) (Z.real (m * f.a11.re))
    a12 := Z.plus (Z.scale l.a12 (-mr)) (Z.real (m * f.a12.re))
    a13 := Z.plus (Z.scale l.a13 (-mr)) (Z.real (m * f.a13.re))
    a21 := Z.plus (Z.scale l.a21 (-mr)) (Z.real (m * f.a21.re))
    a22 := Z.plus (Z.scale l.a22 (-mr)) (Z.real (m * f.a22.re))
    a23 := Z.plus (Z.scale l.a23 (-mr)) (Z.real (m * f.a23.re))
    a31 := Z.plus (Z.scale l.a31 (-mr)) (Z.real (m * f.a31.re))
    a32 := Z.plus (Z.scale l.a32 (-mr)) (Z.real (m * f.a32.re))
    a33 := Z.plus (Z.scale l.a33 (-mr)) (Z.real (m * f.a33.re)) }

/-- Hermitian mass square in the charged-lepton eigenbasis. -/
def C (b m : ℝ) : M :=
  let v := M.columns (E b) de1 de2 de3
  let h := M.mul (mass b m) (M.adj (mass b m))
  M.mul (M.mul (M.adj v) h) v

/-- Electron probability in the third mass eigenstate. -/
def mix13 (b m x y z : ℝ) : ℝ :=
  (M.proj (C b m) z x y).a11.re

def mix12 (b m x y z : ℝ) : ℝ :=
  (M.proj (C b m) y x z).a11.re / (1 - mix13 b m x y z)

def mix23 (b m x y z : ℝ) : ℝ :=
  (M.proj (C b m) z x y).a22.re / (1 - mix13 b m x y z)

/-- The residual proportional to the cosine of the Dirac phase. -/
def X (b m x y z : ℝ) : ℝ :=
  let p := mix13 b m x y z
  let q := mix12 b m x y z
  let r := mix23 b m x y z
  (M.proj (C b m) x y z).a22.re - q * (1 - r) - (1 - q) * r * p

/-- Imaginary part of the electron-muon projector product. -/
def J (b m x y z : ℝ) : ℝ :=
  let c := C b m
  (Z.mul (M.proj c x y z).a12 (M.proj c y x z).a21).im

/-- Normalization for X = K cos δ. -/
def K (b m x y z : ℝ) : ℝ :=
  let p := mix13 b m x y z
  let q := mix12 b m x y z
  let r := mix23 b m x y z
  2 * Real.sqrt (p * q * (1 - q) * r * (1 - r))

end
end UTZT.A
