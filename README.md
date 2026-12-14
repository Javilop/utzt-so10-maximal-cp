# Eight fit parameters and maximal leptonic CP phases in the SO(10) universal two-zero texture

**Javi Lopez** · [Manuscript](paper/UTZT.pdf) · [LaTeX source](paper/UTZT.tex) · [Citation](CITATION.cff) · [Repository](https://github.com/Javilop/utzt-so10-maximal-cp)

This repository tests the fixed-scale, normal-ordering fit of [Chen, Jiang and Zhou](https://doi.org/10.1103/3j92-vkm7) using their charged spectra and nine measurements. Appendix B separately tests what inverted ordering would require. The main certificates run offline. The separate comparison with [NuFIT 6.1](https://www.nu-fit.org/node/309) uses two public, externally supplied profile tables. The separate comparison with the authors' public implementation requires [their archive](https://github.com/YeLingZhou/UTZT_SO10/tree/5895de5e1a34de49df43df7e4ccbb7198ef87c29).

**Lean 4 supplement.** [The formal proof](lean/UTZT/MaximalCP.lean) establishes an exact 90° crossing and χ²_narrow < 0.75863 at the same solution for A, starting from the explicit scalar equations in Section 3. [Reproduce the proof and see its scope](lean/README.md). The [v10e manuscript and original calculations](https://github.com/Javilop/utzt-so10-maximal-cp/tree/v10e) are unchanged.

## From the paper to the calculations

The links in the last column lead to commands run from the project root. Start with the [minimal checks](#minimal-checks). The JSON files preserve the unrounded inputs or interval endpoints. All phases in the summary tables are in degrees.

| Paper | Result | Source and reference output | How to repeat |
|---|---|---|---|
| Sections 2–3, Tables 1–2 | A and B, charged roots, exact 90° and 270° | [Intervals](src/certificate.py) · [crossings](results/crossings.json) · [varying t](results/vary_t.json) | [Core](#minimal-checks) |
| Section 4, Table 3 | Rank eight at A and B | [Derivatives](src/rank_check.py) · [determinants](results/rank.json) · [separate check](results/independent_AB.json) | [Core](#minimal-checks) and [numerical](#numerical-checks) |
| Section 5, Table 4 and Figure 1 | Scores, widths, pulls | [Intervals](src/certificate.py) · [plot](src/pull_plot.py) · [values](results/pulls_figure.json) | [Numerical](#numerical-checks) |
| Section 5, Figure 2 | 42,270 rows and 4,992 distinct tuples below four | [Re-evaluation](src/public_check_v2.py) · [table checks](results/direct.json) · [plot](src/phase_plot.py) · [values](results/phase_figure.json) | [Released code](#optional-comparison-with-the-released-code) |
| Section 6, Figure 3 | Window minima and search limits | [Window plot](src/perfil_plot_v2.py) · [windows](results/profile_windows.json) · [summary](results/search.json) | [Numerical](#numerical-checks) and [optional search](#optional-search) |
| Section 6, Table 5 | 21 certified targets | [Certificate](src/profile_certificate.py) · [first four](results/targets_pilot.json) · [other 17](results/targets_rest.json) | [Core](#minimal-checks) |
| Section 7 | Eight central inputs, one local solution | [Equations](src/conditional_v2.py) · [intervals](results/conditional.json) · [check](results/independent_conditional.json) | [Eight inputs](#fitting-eight-central-values) |
| Section 8, Table 6 and Figure 4 | Identical fitted data in two quark classes | [Joint system](src/paired_decimal.py) · [proof](results/equal.json) · [plot](src/pair_plot.py) · [values](results/pair_figure.json) | [Two classes](#identical-data-and-distinct-predictions) and [plot](#numerical-checks) |
| Section 8, Table 7 | Identical fitted data within one quark class | [Joint system](src/same_class_certificate.py) · [proof](results/same_class.json) · [reconstruction](results/independent_same.json) | [One class](#holding-the-quark-class-fixed) |
| Section 9, Table 8 | NuFIT 6.1 profiles | [Reader](src/atmospheric.py) · [six solutions](results/atmospheric.json) · [second pair](results/atmospheric_same.json) | [Atmospheric tables](#atmospheric-projections) |
| Section 9 | Sensitivity to updated inputs | [Boundary](src/modern_boundary.py) · [table](results/boundary.json) · [continuations](src/modern_phases.py) · [vectors](results/modern.json) · [crossing](src/modern_crossing.py) · [intervals](results/modern_crossing.json) | [Updated inputs](#mass-bounds-and-charged-input-sensitivity) |
| Appendix A | Two quark representatives and bounds | [Analytical argument in the paper](paper/UTZT.pdf) · [source](paper/UTZT.tex) | No fit required |
| Appendix B, Figure 5 | Lepton bounds in both orderings and conditional inverted-ordering cut with quarks | [Inequalities](src/mass_bounds.py) · [bounds](results/mass_bounds.json) · [quark check](src/inverted_quarks.py) · [corollary](results/inverted_quarks.json) · [figure source](paper/UTZT.tex) | [Bounds](#mass-bounds-and-charged-input-sensitivity) |

The common rescaling interval in Section 8 follows from the quadratic inequality in the paper using the first pair. For the second pair, the vacuum probability difference follows from the Jarlskog intervals and the common mass splittings in [the proof](results/same_class.json). Use the equation in Section 8 with n = 0, 1. Neither calculation uses a statistical combination of NuFIT and the fit scores.

## Which inputs are fixed?

For the test of the reported bands we use the nine charged Yukawa couplings and four CKM inputs at 2 × 10¹⁶ GeV in [Chen et al., Eqs. (19)–(20)](https://arxiv.org/abs/2606.24571v3). Of these thirteen inputs only the four CKM measurements enter the score.

**Down-quark input.** Use `yd = 6.56e-6` as in Eq. (19) and [the authors' code, DBF](https://github.com/YeLingZhou/UTZT_SO10/blob/5895de5e1a34de49df43df7e4ccbb7198ef87c29/Code/so10_scan.py#L40). In [Babu, Bajc and Saad](https://doi.org/10.1007/JHEP02(2017)136), Table 1 lists 6.56 in the GUT column under a row label of 10⁻⁵. With their convention `m = v y` and `v = 174.104 GeV`, that reading gives 11.42 MeV. The value in Chen et al. gives 1.142 MeV, consistent with the 1.14 MeV input in Table 3 of Babu et al.

**Neutrino inputs.** The two mass splittings and sin²θ₁₂ in Eq. (21) agree with [JUNO, 207.2 days](https://arxiv.org/abs/2609.37895). The other two mixing probabilities in Eq. (22) use NuFIT 6.1 IC23 in normal ordering. The released code specifies its own centers and widths. The function `scores` in [certificate.py](src/certificate.py) implements the two printed-error conventions and the code convention explicitly.

The atmospheric check uses a separate projection from [NuFIT 6.1](https://www.nu-fit.org/node/309), with data through November 2025, including the first 59.1 days of JUNO. See the [release notes](https://www.nu-fit.org/sites/default/files/v61.release-notes.pdf), [methodology](https://arxiv.org/abs/2410.05380) and [analysis of the first JUNO data](https://arxiv.org/abs/2601.09791). The overlap of inputs precludes adding these profile scores to the nine-term statistic. All statements about the reported bands refer to the fixed inputs in the original problem.

## Mass bounds and charged input sensitivity

The two lepton bounds in Appendix B use the 11 and 13 zeros of a Hermitian charged matrix and a complex symmetric light matrix. See [the NuFIT 6.1 parameter table](https://www.nu-fit.org/node/309) for the separate inverted-ordering ranges. The check of constants uses outward rational endpoints. The row identities and inequalities are proved in the manuscript. Start with the [minimal checks](#minimal-checks) to verify the files and create `work/`. The following checks of the bounds and the archived 90° crossing use only the Python standard library.

```sh
python3 -B src/mass_bounds.py > work/mass_bounds.json
python3 -B src/inverted_quarks.py > work/inverted_quarks.json
python3 -B src/modern_crossing.py results/boundary.json results/modern.json > work/modern_crossing.json
```

[The quark calculation](src/inverted_quarks.py) checks the scalar inequalities by exact fractions. It uses the original charged inputs and the preceding lepton bound. Figure 5 is drawn in LaTeX from this inequality and the program ranges. For the conditional cut of 0.133 eV, see [Elbers et al., Eq. (27)](https://arxiv.org/pdf/2503.14744v3#page=14). The comparison assumes inverted ordering, the stated cosmological model and identification of the fixed-scale masses with observed masses. It leaves part of the wider parameter domain open.

The last command reads the printed high-scale values and two final input vectors as exact decimals. The interval calculation checks nine observables for each stored point. It then varies only the left-handed mass coefficient in the continuation from A. The check on B concerns the stored vector. Neither value bounds the fit from below. The hashes refer to the distributed JSON files. Keep them intact even if rerunning the numerical steps, since timing, rounding or optimizer behavior can change the bytes.

For the optional numerical calculation, use the NumPy and SciPy environment below. Set the thread limits before starting Python. The command taking a boundary file uses the archived table for a fixed comparison.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B src/modern_boundary.py > work/boundary.json
python3 -B src/modern_phases.py results/boundary.json > work/modern.json
```

[modern_boundary.py](src/modern_boundary.py) starts at 91.1879 GeV from the nine fixed Yukawa couplings, three gauge couplings and scalar quartic printed at its top. They come from [SMDR 1.3](https://www.niu.edu/spmartin/SMDR/), with the following [2026 input values](https://pdg.lbl.gov/2026/). To check the matching separately, set the corresponding SMDR_ fields in a copy of `benchmark_data/ReferenceModel.dat`, keeping all other defaults. Masses are in GeV. Use the reciprocal of 137.035999177 for alpha. Run `calc_fit -i input.dat -o output.dat -Q 91.1879 -e 1e-10` in the SMDR installation and read the output parameters with suffix `_in`.

| SMDR field | Input | SMDR field | Input |
|---|---:|---|---:|
| Mt_pole | 172.60 | Mh_pole | 125.13 |
| MZ_PDG | 91.1879 | mbmb | 4.186 |
| mcmc | 1.2729 | ms_2GeV | 0.0929 |
| md_2GeV | 0.00470 | mu_2GeV | 0.00216 |
| Mtau_pole | 1.77693 | Mmuon_pole | 0.1056583755 |
| Melectron_pole | 0.00051099895069 | GFermi | 1.1663785 × 10⁻⁵ |
| alphaS_5_MZ | 0.1180 | Delta_alpha_had_5_MZ_in | 0.02760 |

For the pole input we use the central direct top mass, taking Δm_MC = 0 in Eq. (10.37) of the [PDG 2026 Standard Model review](https://pdg.lbl.gov/2026/). We do not propagate the conversion uncertainty.

We take the three CKM sines and angle δ in radians from [UTfit, summer 2026](https://utfit.docs.cern.ch/Fit_Results/Summer26/Standard_Model_Fit/index.html), full-fit column. Only the two-loop table at 2 × 10¹⁶ GeV enters the sensitivity fit. The quartic runs at one loop. Low-scale spectra and gauge inputs stay fixed when shifting each CKM coordinate. The stored columns give the induced shifts in radians. The Euclidean length of each row sets a marginal width. This prescription ignores correlations and theory errors. No global likelihood or independent combination with NuFIT is inferred. The [two comparisons](results/boundary.json) use the low-scale CKM inputs of [Antusch, Hinze and Saad](https://arxiv.org/abs/2510.01312v2) and evolve them in both runs. The field `comparisons.ahs_log` compares our one-loop evolution at 10¹⁶ GeV with their Table 2. They describe two-loop running after Eq. (2.8). The field `comparisons.hz_log` compares our two-loop charged masses at 10¹² GeV with [Huang and Zhou](https://arxiv.org/abs/2009.04851v2), who neglected the running of quark mixing. Neither check supplies the inputs to the sensitivity fit.

The field `control` reports whether the internal tests passed. A fit with status `undetermined` provides no exclusion. A candidate is a starting point for the interval check. We used one continuation per sign choice from A and B. The score uses only the nine pulls and excludes the phase penalty.

## Additional checks

| Question | Calculation | Archived output |
|---|---|---|
| Can the leptonic phase reach exactly 90° or 270°? | [Phase certificates](src/certificate.py) | [Interval bounds](results/crossings.json) |
| What changes at seven fixed coordinates? | [Variation of t](src/control_independiente_del_ejemplo_A_UTZT.py) | [Two splittings](results/vary_t.json) |
| Do eight continuous directions affect observables? | [Jacobian determinants](src/rank_check.py) | [Intervals and matrices](results/rank.json) |
| Do the phase crossings reproduce by another method? | [Spectral projectors](src/control_independiente_A_B_mpmath.py) | [120 and 160 digits](results/independent_AB.json) |
| Can the released rows be re-evaluated? | [Direct checks](src/public_check_v2.py) | [Nine input vectors and two tables](results/direct.json) |
| Which targeted fits were found? | [Search](src/perfil_de_fase_y_mbb_v2.py) | [Recorded vectors](data/profile.jsonl) and [run summary](results/search.json) |
| Which windows pass after classifying the vectors by coordinates? | [Two search domains](src/perfil_plot_v2.py) | [Window scores and identifiers](results/profile_windows.json) |
| Can the targets themselves be reached? | [Phase and scale tests](src/profile_certificate.py) | [Four initial certificates](results/targets_pilot.json) and [17 further certificates](results/targets_rest.json) |
| Are selected vectors consistent with a separate reconstruction? | [Independent check](src/control_testigos_mpmath.py) | [21 reconstructed vectors](results/independent_profile.json) |

For the two-class pair the nine fitted observables agree exactly while the leptonic phases differ by over 60° and the effective masses differ by over 0.34 meV. The two solutions belong to different quark representatives and have the same spectral signs. The numerical fit preceding this calculation was used to choose seven decimal targets.

The two crossing brackets have width 10⁻²⁴ eV in the left-handed mass coefficient. At 90° the statistic with the smaller experimental widths stays below 0.75863. At 270° it stays between 4 and 4.21221. These are existence statements. The phase is absent from the objective. A preference inferred from oscillation data is a separate question.

## Minimal checks

Use a fresh checkout and run commands from its root on a POSIX system with Python 3.10 or later. The core certificates use the standard library. The programs use POSIX alarms. Run the checksum verification first. On systems with GNU coreutils, `sha256sum -c SHA256SUMS` is equivalent.

```sh
shasum -a 256 -c SHA256SUMS
mkdir work
python3 -B src/control_independiente_del_ejemplo_A_UTZT.py > work/vary_t.json
python3 -B src/certificate.py > work/crossings.json
python3 -B src/rank_check.py > work/rank.json
python3 -B src/profile_certificate.py data/profile.jsonl pilot > work/targets_pilot.json
python3 -B src/profile_certificate.py data/profile.jsonl rest > work/targets_rest.json
```

Open the results and check that `control` is true in each file. A process exit code alone is insufficient. The interval endpoints in the phase, rank and profile certificates are decimal strings rounded outwards. The earlier variation test reports floating-point summaries after checking the signs with integer intervals. Compare those strings directly. Elapsed times can differ. The phase is fixed by the sign change of X and the sign of J. The local rank follows from nonzero determinants throughout the brackets.

## Identical data and distinct predictions

The [pair certificate](src/paired_decimal.py) uses only the standard library and the [numerical starting vectors](results/near.json). It solves 21 equations in 21 variables. Use the archived starting file unchanged. Its SHA-256 digest is checked by the program.

```sh
python3 -B src/paired_decimal.py results/near.json > work/equal.json
```

Check `control`, the two entries of `results` and the proof fields in [the reference output](results/equal.json). For radius 10⁻³⁰ the upper bounds on the center correction and the contraction factor are below 2.01 × 10⁻⁶⁸ and 7.14 × 10⁻¹⁶, respectively. All nine observables are equal by the equations. The seven decimals under `fixed` were chosen from a numerical comparison. The field `qphase_origin` specifies the origin for the shift in the squared modulus of the cd element. The actual quark phase and the atmospheric mixing probability are solved for. The solutions have leptonic phases of 136.106° and 75.401° and effective masses of 1.189 and 0.845 meV.

For comparison, [a separate attempt](src/paired_fit.py) used seven printed central values. Its [record](results/paired_central_attempt.json) has `control: false`. Two Newton paths exceeded the step limit. The directory in the tracebacks has been replaced by `src/`. This attempt does not decide existence with seven central data.

```sh
python3 -B src/paired_fit.py data/profile.jsonl > work/paired_central_attempt.json
```

## Holding the quark class fixed

The [second certificate](src/same_class_certificate.py) shares the first four quark parameters, leaving 17 equations for 17 unknowns. It uses [the final numerical pair](results/same_start.json) from a run without phase targets. The seven exact targets were chosen after looking at that run. Use the archived JSON since changing the timing field changes its digest.

```sh
python3 -B src/same_class_certificate.py results/same_start.json > work/same_class.json
```

Check `control`, the shared intervals for `ru`, `rd`, `alpha`, `beta` and the two entries of `results`. In [the reference proof](results/same_class.json) the center correction is below 2.016 × 10⁻⁶⁹ and the contraction factor below 3.969 × 10⁻¹⁷ for radius 10⁻³⁰. The phases are 205.930° and 254.563°. All three scores lie strictly above four and below ten. This pair meets the original main cut only. The identifiers name two seeds from the profile. The certified parameters differ from those of the seeds.

The separate [120-digit reconstruction](src/contraste_misma_clase.py) uses mpmath 1.3.0 with the [numerical setup](#numerical-checks). Run the check directly from the repository root.

```sh
python3 -B src/contraste_misma_clase.py results/same_class.json \
  d9f9ffb836498045bef5881aa468680b52d7ad65332871f57ebca86f0eb4b9fe > work/independent_same.json
```

Check `todos_pasan`, `pareja_pasa` and the nine relative differences against the [reference values](results/independent_same.json). This second method verifies the two centers numerically. The contraction proves existence.

## Fitting eight central values

The [conditional test](src/conditional_v2.py) fixes the three quark mixing angles, the quark phase, the solar and atmospheric splittings and the two electron mixing angles. The predicted quantity among the nine is the atmospheric mixing probability. It uses the choices already made for the rank test. Both starting fits used all nine measurements.

```sh
python3 -B src/conditional_v2.py data/profile.jsonl > work/conditional.json
```

**One of two starting points was certified.** The [archived record](results/conditional.json) deliberately preserves `control: false`. Look for the entry `1-28-14` under `results`. Its certificate gives a contraction bound below 8.84 × 10⁻¹⁸ on a cube of radius 10⁻³⁰. For `1-14-4`, the Newton step exceeded the limit, even with continuation. That branch remains undetermined for these eight central inputs. The error trace uses relative paths in the distributed copy.

## Numerical checks

For numerical work the archived run used CPython 3.14.5, NumPy 2.5.3, SciPy 1.18.1 and Matplotlib 3.11.2. The five independent checks used mpmath 1.3.0 with CPython 3.12.14. All 32 programs were also run together in a fresh CPython 3.14.5 environment for revision 10e. The dependency list records direct requirements only. Keep the standard-library checks independent of this environment.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
mkdir -p work/mplconfig
export MPLCONFIGDIR="$PWD/work/mplconfig"
python3 -B src/control_independiente_A_B_mpmath.py data/testigos.json > work/AB.json
python3 -B src/control_testigos_mpmath.py data/profile.jsonl \
  88c387b832b74fd1ff74c8bc16431821b302500226efe8d8ec71499ed975b111 \
  1-8-5 2-19-0 1-25-3 1-28-14 1-44-3 1-50-0 1-53-5 2-54-0 1-90-8 1-92-8 1-93-8 \
  1-96-3 1-138-9 1-139-9 1-140-9 1-154-13 1-156-13 1-166-5 1-168-14 1-173-6 1-210-8 > work/check21.json
python3 -B src/control_condicional_mpmath.py results/conditional.json \
  949ff85f8244674bb3504e0e966d75aaab0dde7ae51ea692e626dea8be2780b1 \
  results/reseed.json > work/conditional_check.json
python3 -B src/control_par_mpmath.py results/equal.json \
  89271b97c3364ca376368e9ed6791dbeb7676680240be954df7a81b624b98124 > work/equal_check.json
python3 -B src/pair_plot.py results/equal.json work/pair.pdf > work/pair_figure.json
python3 -B src/pull_plot.py work/crossings.json work/pulls.pdf > work/pulls.json
python3 -B src/perfil_plot_v2.py data/profile.jsonl work/profiles.pdf > work/profile_windows.json
```

Check `terminado` in all four independent reports and `todos_pasan` in the last three. The first report reconstructs all charged roots on the selected sign branches. Check `resumen` as well. In each of A and B the `TeX` entry tests the two printed endpoints at both precisions. The `maximal.txt` entry tests a narrower bracket inside them. The second uses the stored vectors and recalculates both statistics, the nine fitted observables, the phase and the effective and lightest masses. The [third report](results/independent_conditional.json) checks the conditional root with eight fixed inputs and the mixed fit obtained from archived seeds. Its `todos_pasan` flag applies to the actual root and the mixed vector. The unresolved second starting point remains in `errores_de_Astra`. The [fourth report](results/independent_equal.json) reconstructs the pair from the two centers without the moment equations. Look for `pareja_pasa` and the differences under `diferencias_relativas_entre_ramas`.

The conditional and paired checks take the midpoints of the eight free coordinates and solve the charged constraints again. They compare the recomputed root and predictions with the stored endpoints without widening the intervals. These numerical checks use 120-digit arithmetic. The interval proofs establish existence. Each count of eight charged alternatives includes both signs of ζₑ and cₑ before applying the public |cₑ| cut.

## Optional comparison with the released code

The original code and tables belong to their authors. Obtain their [pinned ZIP](https://codeload.github.com/YeLingZhou/UTZT_SO10/zip/5895de5e1a34de49df43df7e4ccbb7198ef87c29) separately. With an existing ZIP, replace the first command below by `python3 -B src/prepare_inputs.py --archive path/to/archive.zip ../utzt-reference`. Use a new private destination outside the repository. The helper checks the SHA-256 digests of the three named members before writing them into a new directory. It does not import the downloaded module. Review the external module before running the direct evaluation or the optional fits. The public check, the profile search, `sign_limits.py`, `reseed.py`, `near_pair.py`, `near_same_class.py` and `same_class_free.py` load that module directly or through the mirrored input tree.

```sh
python3 -B src/prepare_inputs.py --download ../utzt-reference
python3 -B src/public_check_v2.py ../utzt-reference/upstream data/testigos.json > work/direct.json
python3 -B src/phase_plot.py ../utzt-reference/upstream work/phase_scan.pdf > work/phase.json
```

Expect 42,270 checked rows and 4,992 distinct prediction tuples with the stored score below four. Re-evaluation uses internal roots already present in the two tables. A filter in the public root search would discard many of those roots during regeneration.

## Optional search

The helper also creates an isolated directory tree under `../utzt-reference` with the relative input layout used by the unmodified optimizer. To repeat the full search, use a fresh output directory and keep the thread limits above.

```sh
python3 -B ../utzt-reference/Claude/nota_UTZT_20261214/perfil_de_fase_y_mbb_v2.py \
  --trabajos 6 --tope 3600 --salida work/run > work/search.json
```

The recorded run used 226 initial tasks and 197 continuation tasks. The 5,628 starts yielded 3,556 accepted records with 3,341 distinct input vectors, before the cut on the charged coefficient. The 5,275 stages that reached a stopping limit are counted separately from the starts. The file contains 3,590 records, including 34 final candidates outside an acceptance condition. The other attempts are counted in the summary. Parallel completion order, timings and local optima may vary. The archived records have a fixed SHA-256 digest so an independent reconstruction uses exactly the intended points. To compare runs independently of the order in which workers finish, sort the unchanged JSON lines as bytes. The two hashes below should agree on the reference system. A mismatch on another system calls for a comparison by `id` and numerical tolerance.

```sh
LC_ALL=C sort data/profile.jsonl | shasum -a 256
LC_ALL=C sort work/run/resultados.jsonl | shasum -a 256
```

### Reading a row

The [JSON Lines file](data/profile.jsonl) uses `fase` for degrees and `mbb` for meV. Each `id` identifies an attempt. `blanco` is the target and `distancia` the signed displacement from it. `dominio` is the starting search domain. Determine membership from the actual coordinates. The vector `p` follows the public order A_u, A_d, φ₁, φ₂, φ_d, cν, m_L, m_R, η_u, η_d, η_e, ξ_d. The three phase coordinates are in radians and the two mass coefficients are in eV. `testigo` stores the reconstruction inputs, with signs ordered as η_u, η_d, ξ_d, η_e, ζ_e. `chi` uses the public code inputs and `chi_articulo` uses the printed inputs with sided errors.

The search aims for a window of 0.1° or 0.0005 meV around each target. Each solution provides an upper bound on the minimum in that window. Neither interpolation nor a failed search establishes a boundary of the model. The printed and code-based statistics are always compared on the same vector.

## Optional fits from archived seeds

To repeat the mixed fit and the limited comparison with the type-I term alone and the other charged-lepton sign, first follow the reference preparation above. The five programs retain their original relative directory layout.

```sh
cp src/sign_limits.py src/reseed.py src/near_pair.py src/near_same_class.py src/same_class_free.py ../utzt-reference/Astra/UTZT_20261214/
cp data/semillas_quark.json data/extra0.jsonl data/extra1.jsonl data/extra2.jsonl ../utzt-reference/Astra/UTZT_20261214/referencia/
python3 -B ../utzt-reference/Astra/UTZT_20261214/sign_limits.py > work/sign_limits.json
python3 -B ../utzt-reference/Astra/UTZT_20261214/reseed.py > work/reseed.json
python3 -B ../utzt-reference/Astra/UTZT_20261214/near_pair.py "$PWD/data/profile.jsonl" > work/near.json
python3 -B ../utzt-reference/Astra/UTZT_20261214/near_same_class.py "$PWD/data/profile.jsonl" > work/same_guided.json
python3 -B ../utzt-reference/Astra/UTZT_20261214/same_class_free.py "$PWD/data/profile.jsonl" > work/same_start.json
```

The [pilot](results/sign_limits.json) recovered the two known solutions but a search with no nearby mixed seed performed poorly. In the [second test](results/reseed.json), the best archived seed for each case was supplied. The entry `results.control.best` gives the mixed solution at 141.29939° with a score of 4.68 × 10⁻⁵ using the program inputs. The field `p` contains the public input vector. The first three entries of `solution` give r₁, r₂ and cₑ. The searches for the alternative sign and the pure limits do not establish any exclusion.

The files [extra0](data/extra0.jsonl), [extra1](data/extra1.jsonl) and [extra2](data/extra2.jsonl) contain numerical starts for the reference mixed, near type-I and positive charged-sign cases, respectively. Their raw scores include charged constraints and can change on recomputing the roots. The original [quark seeds](data/semillas_quark.json) were found numerically, with two candidate solutions at the central CKM angles for each choice of signs.

The [joint numerical comparison](src/near_pair.py) starts at rows 1-28-14 and 1-14-4 of the archived profile. The four stages use weights 2, 30, 1000 and 100000 on the nine pull differences. The [archived result](results/near.json) records every stage. The first three stages stopped at the limit of 135 function evaluations each. The final stage terminated by the step-size criterion. A small numerical discrepancy alone cannot establish equality. Use the interval certificate above for that claim.

The same-class fits share four coordinates from seeds 1-44-3 and 1-52-0 and penalize only the five lepton pull differences. The [guided pilot](results/same_guided.json) includes preferences for 215° and 250° in the search objective, excluded from the reported scores. The [second run](results/same_start.json) drops both preferences. Two intermediate stages reached the evaluation limit. No global optimum is asserted.

## Atmospheric projections

Use the [NuFIT 6.1 release](https://www.nu-fit.org/node/309), normal ordering, November 2025 data. Download both files in their original compressed form to a separate directory, e.g. `../nufit61/`. The check needs [IC23 without SK atmospheric data](https://www.nu-fit.org/sites/default/files/v61.release-TBoff-NO.txt.xz) and [IC24 with SK atmospheric data](https://www.nu-fit.org/sites/default/files/v61.release-TByes-NO.txt.xz). The NuFIT tables are external and remain with their authors.

```sh
python3 -B src/atmospheric.py . ../nufit61 > work/atmospheric.json
python3 -B src/same_class_atmospheric.py results/same_class.json \
  d9f9ffb836498045bef5881aa468680b52d7ad65332871f57ebca86f0eb4b9fe \
  ../nufit61 > work/atmospheric_same.json
```

The [reader](src/atmospheric.py) checks the original compressed file digests and uses the pinned [crossings](results/crossings.json), [pair](results/equal.json) and [other certified targets](results/targets_rest.json). Use the archived JSON here since fresh runs can change runtime fields. For targets 1-44-3 and 1-50-0 the code recovers the angle and mass splitting on the original certified interval in mL, verifying the three scores and two invariants against the archived outputs.

For the second pair the [extended reader](src/same_class_atmospheric.py) uses the same interpolator and includes the extra planes at 0.485, 0.490 and 0.495. Compare both entries of [the output](results/atmospheric_same.json) under each table tag. The values in the paper are rounded for display.

The axes in [the first output](results/atmospheric.json) are 1000 sin²θ₂₃, 10⁶ Δm²₃₁/eV², and signed phase in degrees. Each has step 5 in these units. The release itself gives the second coordinate in 10⁻³ eV². The first table is tagged T23/DMA/DCP, and the phase table is tagged DCP. The two variants are indexed by `off` and `yes`. The two entries prefixed by `pair_` refer to the exact joint solution. Their identifiers record which seeds led to it.

Divide both integer bounds of `micro_interpolated` by one million to get the corresponding interval for the specified interpolant. The check uses exact rational weights within each cell, splitting the box at all intermediate nodes. The extrema occur at vertices of the resulting boxes. For comparison `micro_vertex` gives the spread of the tabulated values at all grid nodes used, without interpolation. The field `scaled_joint` also covers a common change of up to 0.95% in the two splittings. For the same-class pair the joint scores for 205.930° and 254.563° are 1.44 and 5.56 (IC23), or 1.23 and 4.69 (IC24). The node ranges do not overlap within either comparison. These bounds concern the tabulated decimal values under the stated interpolation. They give no error estimate on the underlying experimental profile. All NuFIT projections are separate from the nine-term fit statistic.

The quark bounds in the appendix refer to `STAGE1_DEFAULT_BOUNDS` on line 436 of the pinned `Code/so10_scan.py`. The `local_stage2_bounds` function on line 507 instead scales each component of the seed by one plus or minus a fraction. The proof does not address the coverage of those windows.

## Figures and manuscript

Figures 1–4 show [signed pulls](paper/pulls.pdf), [the released phase sample](paper/phase_scan.pdf), [target windows](paper/profiles.pdf) and [distinct predictions at identical fitted data](paper/pair.pdf). Figure 5 is drawn directly in [the manuscript source](paper/UTZT.tex). The archived figure files allow the manuscript to compile without regenerating the figures. The phase sample plot requires the pinned external archive if it is regenerated. Each plotting command allows 180 seconds. Use a fresh, writable `MPLCONFIGDIR` as shown above to build the font cache once for all four plots. If that variable is unset, each command uses a separate temporary directory.

The [source](paper/UTZT.tex) uses standard LaTeX packages. With the required packages cached, run `tectonic --untrusted --only-cached --outdir work paper/UTZT.tex` from the repository root. The program resolves the included PDFs relative to the source file.

## Provenance

The analysis began with numerical examples produced under the direction of Javi Lopez using AI assistance. The initial decimal inputs are preserved in [testigos.json](data/testigos.json). Independent implementations and their checks are included here. The paper describes the methods, qualifications and earlier work. The upstream implementation and tables are referenced separately.

## How to cite

Javi Lopez (2026). *Eight fit parameters and maximal leptonic CP phases in the SO(10) universal two-zero texture*. Manuscript, revision 10e.

When citing the calculations, please also identify the version or commit you used. See [CITATION.cff](CITATION.cff).

## Licensing

© 2026 Javi Lopez. The manuscript ([PDF](paper/UTZT.pdf) and [LaTeX source](paper/UTZT.tex)), original figures, data and results are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please credit Javi Lopez, link to the license and indicate any changes. See [LICENSE-DATA](LICENSE-DATA) for the scope of this license.

The original software in `src/` is under the [MIT License](LICENSE). Third-party works and external input tables retain their own terms. Please cite the upstream analysis and the NuFIT release when using their inputs.
