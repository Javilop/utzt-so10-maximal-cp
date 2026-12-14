# A Lean 4 proof of the 90° crossing at A

[Theorem and proof](UTZT/MaximalCP.lean) · [Input constants](UTZT/Quarks.lean) · [Interval checks](UTZT/Checks.lean) · [Paper, Section 3 and Table 2](../paper/UTZT.pdf)

**`UTZT.A.maximalCP`** is an existence theorem over the reals, with no numerical hypotheses. For the fixed-scale scalar equations at A, it gives a common choice of the charged root, the coefficient $m_L$, the three ordered squared masses and the four CKM angles for which

$$
 X=0,\qquad J>0,\qquad K>0,\qquad
 \delta=\pi/2,\qquad \chi^2_{\mathrm{narrow}}<0.75863.
$$

Only $m_L$ varies from the tabulated input point. The theorem locates it in the closed interval
$[14.327052777456867342103144, 14.327052777456867342103145]$ eV.
The exact statement concerns a zero inside this bracket. The rounded input $m_L^{(0)}$ in Table 1 gives the nearby numerical example.

## Check the proof

Install [Lean via elan](https://lean-lang.org/install/) and run these commands from the repository root. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and the mathlib revision. The first run needs network access and disk space for those dependencies.

```sh
cd lean
lake exe cache get Mathlib.Analysis.Complex.Trigonometric Mathlib.Analysis.Real.Pi.Bounds \
  Mathlib.Analysis.Real.Sqrt Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse \
  Mathlib.Topology.Maps.Proper.Basic Mathlib.Topology.Order.IntermediateValue \
  Mathlib.Topology.Algebra.Ring.Real Mathlib.Topology.Order.Compact Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks that the theorem has exactly the expected axiom report. It exits silently on success.

```text
'UTZT.A.maximalCP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For an additional kernel replay of each project module, run `lake env sh replay.sh` in the same directory. This uses a separate process per module. The replay uses the Lean kernel again and takes the imported dependencies as given.

## How to inspect the argument

1. [Quarks](UTZT/Quarks.lean), [Leptons](UTZT/Leptons.lean) and [Linear](UTZT/Linear.lean) spell out the inputs, the charged equation, the mass matrix and the scalar projector formulas. Compare them with [certificate.py](../src/certificate.py). The proof reads neither Python output nor stored JSON.
2. [Windows](UTZT/Windows.lean) proposes decimal brackets. [Checks](UTZT/Checks.lean) verifies inequalities from the input constants. [ChargedUnique](UTZT/ChargedUnique.lean) proves uniqueness of the charged root throughout the original interval by bounding a divided difference.
3. [Roots](UTZT/Roots.lean), [Branches](UTZT/Branches.lean) and [Continuous](UTZT/Continuous.lean) provide three continuous, separated roots of the characteristic cubic. [Crossing](UTZT/Crossing.lean) ties the tighter endpoint enclosures to those very roots. The opposite signs of $X$ then give an exact zero by the intermediate value theorem.
4. [CKM](UTZT/CKM.lean) brackets the four quark angles in degrees. [Score](UTZT/Score.lean) bounds the sum of nine squared pulls, taking the smaller uncertainty on each side. The bound holds throughout the certified box.
5. [Phase](UTZT/Phase.lean) recovers the angle from $X/K$ and the sign of $J$. [MaximalCP](UTZT/MaximalCP.lean) also proves that every phase in $[0,2\pi)$ satisfying the two invariant identities in Section 3 at this solution equals $\pi/2$.

### Arithmetic and scope

[Enclose](UTZT/Enclose.lean) generates proof terms. [Bounds](UTZT/Bounds.lean) and [Support](UTZT/Support.lean) justify each outward rounding with integer comparisons at scale $10^{90}$. [Trig](UTZT/Trig.lean) bounds the cosine and sine series directly through degrees 72 and 73 for $|x|\le 2$, with remainder at most $10^{-62}$. This differs from the quarter-angle calculation used by the Python certificate. The kernel checks the resulting terms.

The formal statement starts from the explicit scalar formulas. The correspondence of those formulas to the physical model still requires scrutiny. In particular, the derivations of the diagonalizing columns, spectral projectors and PMNS invariant identities are outside this proof. The result establishes existence for A. It makes no claim of uniqueness of the phase crossing or of a measured physical phase. The 270° case B, rank calculation, equal-observable pairs, scans and updated inputs are outside its scope.

This supplement accompanies [revision 10e](https://github.com/Javilop/utzt-so10-maximal-cp/tree/v10e). It leaves the manuscript and the Python certificates unchanged.
