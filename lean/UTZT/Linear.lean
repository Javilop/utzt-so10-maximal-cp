module

public import UTZT.Roots
public import Mathlib.Analysis.Real.Sqrt

/-!
# Scalar formulas for the three-by-three calculation

The fields are in row-major order, with indices starting at one. Complex
arithmetic is expanded into operations on reals. The certificate checks
the denominators and the isolating intervals separately.
-/

@[expose] public section

namespace UTZT

structure Z where
  re : ℝ
  im : ℝ

noncomputable def Z.plus (z w : Z) : Z :=
  ⟨z.re + w.re, z.im + w.im⟩

noncomputable def Z.mul (z w : Z) : Z :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

noncomputable def Z.scale (z : Z) (c : ℝ) : Z :=
  ⟨z.re * c, z.im * c⟩

noncomputable def Z.conj (z : Z) : Z :=
  ⟨z.re, -z.im⟩

noncomputable def Z.sq (z : Z) : ℝ :=
  z.re * z.re + z.im * z.im

noncomputable def Z.real (x : ℝ) : Z :=
  ⟨x, 0⟩

structure M where
  a11 : Z
  a12 : Z
  a13 : Z
  a21 : Z
  a22 : Z
  a23 : Z
  a31 : Z
  a32 : Z
  a33 : Z

noncomputable def M.mul (m n : M) : M where
  a11 := Z.plus (Z.plus (Z.mul m.a11 n.a11) (Z.mul m.a12 n.a21)) (Z.mul m.a13 n.a31)
  a12 := Z.plus (Z.plus (Z.mul m.a11 n.a12) (Z.mul m.a12 n.a22)) (Z.mul m.a13 n.a32)
  a13 := Z.plus (Z.plus (Z.mul m.a11 n.a13) (Z.mul m.a12 n.a23)) (Z.mul m.a13 n.a33)
  a21 := Z.plus (Z.plus (Z.mul m.a21 n.a11) (Z.mul m.a22 n.a21)) (Z.mul m.a23 n.a31)
  a22 := Z.plus (Z.plus (Z.mul m.a21 n.a12) (Z.mul m.a22 n.a22)) (Z.mul m.a23 n.a32)
  a23 := Z.plus (Z.plus (Z.mul m.a21 n.a13) (Z.mul m.a22 n.a23)) (Z.mul m.a23 n.a33)
  a31 := Z.plus (Z.plus (Z.mul m.a31 n.a11) (Z.mul m.a32 n.a21)) (Z.mul m.a33 n.a31)
  a32 := Z.plus (Z.plus (Z.mul m.a31 n.a12) (Z.mul m.a32 n.a22)) (Z.mul m.a33 n.a32)
  a33 := Z.plus (Z.plus (Z.mul m.a31 n.a13) (Z.mul m.a32 n.a23)) (Z.mul m.a33 n.a33)

noncomputable def M.adj (m : M) : M where
  a11 := Z.conj m.a11
  a12 := Z.conj m.a21
  a13 := Z.conj m.a31
  a21 := Z.conj m.a12
  a22 := Z.conj m.a22
  a23 := Z.conj m.a32
  a31 := Z.conj m.a13
  a32 := Z.conj m.a23
  a33 := Z.conj m.a33

/-- Ordinary transpose, used in the Majorana mass formula. -/
noncomputable def M.tr (m : M) : M where
  a11 := m.a11
  a12 := m.a21
  a13 := m.a31
  a21 := m.a12
  a22 := m.a22
  a23 := m.a32
  a31 := m.a13
  a32 := m.a23
  a33 := m.a33

noncomputable def M.shift (m : M) (l : ℝ) : M where
  a11 := ⟨m.a11.re - l, m.a11.im⟩
  a12 := m.a12
  a13 := m.a13
  a21 := m.a21
  a22 := ⟨m.a22.re - l, m.a22.im⟩
  a23 := m.a23
  a31 := m.a31
  a32 := m.a32
  a33 := ⟨m.a33.re - l, m.a33.im⟩

/-- Characteristic determinant assuming a Hermitian input. -/
noncomputable def M.det (m : M) (x : ℝ) : ℝ :=
  detCubic m.a11.re m.a22.re m.a33.re
    (2 * (Z.mul (Z.mul m.a12 m.a23) (Z.conj m.a13)).re)
    (Z.sq m.a23) (Z.sq m.a13) (Z.sq m.a12) x

noncomputable def M.sec (m : M) (x y : ℝ) : ℝ :=
  detSecant m.a11.re m.a22.re m.a33.re
    (Z.sq m.a23) (Z.sq m.a13) (Z.sq m.a12) x y

/-- Projector for x when x, y and z are distinct eigenvalues. -/
noncomputable def M.proj (m : M) (x y z : ℝ) : M :=
  let w := M.mul (M.shift m y) (M.shift m z)
  let t := 1 / ((x - y) * (x - z))
  { a11 := Z.scale w.a11 t, a12 := Z.scale w.a12 t, a13 := Z.scale w.a13 t
    a21 := Z.scale w.a21 t, a22 := Z.scale w.a22 t, a23 := Z.scale w.a23 t
    a31 := Z.scale w.a31 t, a32 := Z.scale w.a32 t, a33 := Z.scale w.a33 t }

/-- Eigenvector columns for the charged texture. Before normalization the
middle component is one. The first and last rows solve for the other two. -/
noncomputable def M.columns (m : M) (l1 l2 l3 : ℝ) : M :=
  let u1 := Z.scale m.a12 (1 / l1)
  let v1 := Z.scale m.a32 (1 / (l1 - m.a33.re))
  let t1 := 1 / Real.sqrt (Z.sq u1 + 1 + Z.sq v1)
  let u2 := Z.scale m.a12 (1 / l2)
  let v2 := Z.scale m.a32 (1 / (l2 - m.a33.re))
  let t2 := 1 / Real.sqrt (Z.sq u2 + 1 + Z.sq v2)
  let u3 := Z.scale m.a12 (1 / l3)
  let v3 := Z.scale m.a32 (1 / (l3 - m.a33.re))
  let t3 := 1 / Real.sqrt (Z.sq u3 + 1 + Z.sq v3)
  { a11 := Z.scale u1 t1, a12 := Z.scale u2 t2, a13 := Z.scale u3 t3
    a21 := Z.real t1, a22 := Z.real t2, a23 := Z.real t3
    a31 := Z.scale v1 t1, a32 := Z.scale v2 t2, a33 := Z.scale v3 t3 }

end UTZT
