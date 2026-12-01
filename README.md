# Positively curved submersion metrics on S² × S²

**Leonardo F. Cavenaghi · Bogdan Georgiev · Llohann D. Sperança**

[![Exact certificate](https://github.com/leonardofcavenaghi/PW-conjecture/actions/workflows/certificate.yml/badge.svg)](https://github.com/leonardofcavenaghi/PW-conjecture/actions/workflows/certificate.yml)
[![Lean proof](https://github.com/leonardofcavenaghi/PW-conjecture/actions/workflows/lean.yml/badge.svg)](https://github.com/leonardofcavenaghi/PW-conjecture/actions/workflows/lean.yml)
![Lean v4.30.0-rc2](https://img.shields.io/badge/Lean-v4.30.0--rc2-1b5fb4)
![369 modules, no sorry](https://img.shields.io/badge/369_modules-no_sorry-1d7a3a)

This repository accompanies the paper *Positively curved submersion metrics on $S^2\times S^2$ through Cheeger deformations* (arXiv link to be added). It contains the complete Lean 4 formalization of the main theorem, the exact computer-algebra certificate of Appendix A, the outputs of both checks, the LaTeX source with a [compiled PDF](paper/main.pdf), and an **[interactive companion](https://leonardofcavenaghi.github.io/PW-conjecture/)** that illustrates the construction.

<p align="center">
  <img src="docs/assets/flat-torus.svg" width="880" alt="Two spheres, the factors of S2 x S2. A point of a flat torus moves on each along a great circle orthogonal to an axis b, at speeds in the ratio (1+t) to t; on the right, the torus as a square in angular coordinates, where the trajectory is a line of irrational slope t/(1+t).">
</p>

> **Theorem 1.2.** There exist a smooth Riemannian metric $\widetilde g$ on $S^2\times S^2$ with positive sectional curvature and a smooth Riemannian metric $\check g$ on $S^2$ such that
> $\mathrm{pr}_1\colon (S^2\times S^2,\widetilde g)\to(S^2,\check g)$, $(p_1,p_2)\mapsto p_1$, is a Riemannian submersion.
> In particular, the Petersen–Wilhelm conjecture ($\dim F<\dim B$ for Riemannian submersions with fibers and base of positive dimension from compact positively curved manifolds) is false.

The metric is a small perturbation, to third order, of a Cheeger deformation of the round product metric with respect to the diagonal $SO(3)$-action, with Cheeger parameter $t=1+\sqrt2/N$ for a suitable large integer $N$, in the spirit of Brendle and Hung. Every perturbation keeps $\mathrm{pr}_1$ a Riemannian submersion.

## Contents

| Path | What it is |
|---|---|
| [`lean/`](lean) | Lean 4 formalization: [`Petersen.lean`](lean/Petersen.lean) and [`Petersen/`](lean/Petersen) (369 modules), plus the single-file edition [`PetersenWilhelmFinal.lean`](lean/PetersenWilhelmFinal.lean), which imports only mathlib |
| [`lean/Petersen/Statement.lean`](lean/Petersen/Statement.lean) | **The formal statement** and every definition it uses (about 120 lines, mathlib only) |
| [`pw_exact_certificate.py`](pw_exact_certificate.py) | Exact rational-function computations of Appendix A (SymPy) |
| [`verification/`](verification) | Outputs of both checks, as obtained by the authors |
| [`paper/`](paper) | LaTeX source, bibliography, `main.bbl`, and the compiled paper [`main.pdf`](paper/main.pdf) |
| [`LICENSE`](LICENSE) | Apache License 2.0 |
| [`docs/`](docs) | The [interactive companion](https://leonardofcavenaghi.github.io/PW-conjecture/) |

The files `pw_exact_certificate.py`, `lean/` and `verification/` at the tag [`arxiv-v1`](https://github.com/leonardofcavenaghi/PW-conjecture/tree/arxiv-v1) are identical to the ancillary files of the arXiv version.

## Check the proof

| Check | What it establishes | You need | Time |
|---|---|---|---|
| [Read the statement](#1-read-the-formal-statement) | The formal theorem says what Theorem 1.2 says | A browser | 10 min |
| [Exact certificate](#2-run-the-exact-certificate) | The rational-function identities of Appendix A | Python ≥ 3.12 | ~30 s |
| [Lean, modular build](#3-build-the-lean-proof) | The whole proof | elan, git, network, ~10 GB disk (the authors used 30 GB RAM) | ~75 min on 14 cores |
| [Lean, single file](#4-optional-single-file-edition-and-kernel-re-check) | A second compilation that imports only mathlib | ≥ 32 GB RAM recommended | longer |
| [Kernel re-check](#4-optional-single-file-edition-and-kernel-re-check) | `leanchecker` re-verifies every compiled declaration | batches; one process needs > 22 GB RAM | optional |

**Nothing to install:** both checks also run on GitHub's servers. Open the [Actions tab](https://github.com/leonardofcavenaghi/PW-conjecture/actions) to see the latest runs and their full logs. The certificate runs on every change to it. The modular Lean build (about an hour on a standard runner, including the hygiene greps and the axiom check below) can be started by anyone with write access from *Actions → Lean proof → Run workflow*.

### 1. Read the formal statement

[`lean/Petersen/Statement.lean`](lean/Petersen/Statement.lean) imports only mathlib. The sectional curvature is computed from the coordinate expression of the metric in the charts of mathlib's atlas, using formula (2) of the paper. The submersion condition is the usual isometry condition on horizontal vectors.

```lean
def PositiveSectionalCurvature (g : TotalMetric) : Prop :=
  ∀ (p : Total) (X Y : E₄), LinearIndependent ℝ ![X, Y] → 0 < curvatureNumerator g p X Y

def ProjectionSubmersion (g : TotalMetric) (b : BaseMetric) : Prop :=
  ∀ p : Total, Function.Surjective (projDifferential p) ∧
    ∀ X Y, Horizontal g p X → Horizontal g p Y →
      g.inner p X Y = b.inner p.1 (projDifferential p X) (projDifferential p Y)

def ProposedMainTheorem : Prop :=
  ∃ (g : TotalMetric) (b : BaseMetric), PositiveSectionalCurvature g ∧ ProjectionSubmersion g b

-- lean/Petersen/MainTheorem.lean
theorem petersen_wilhelm : ProposedMainTheorem
```

Here `TotalMetric` and `BaseMetric` are smooth Riemannian metrics (`ContMDiffRiemannianMetric`) on $S^2\times S^2$ and $S^2$ with mathlib's smooth structures. `petersen_wilhelm_dimension_counterexample` adds that the fibers and the base both have dimension two. You need to trust the Lean kernel, the mathlib definitions used in `Statement.lean`, and that file itself.

### 2. Run the exact certificate

```sh
git clone https://github.com/leonardofcavenaghi/PW-conjecture.git    # or download the ZIP from GitHub
cd PW-conjecture
python3 -m venv venv
venv/bin/pip install -r requirements.txt    # sympy==1.14.0, numpy==2.5.5 (Python ≥ 3.12)
venv/bin/python pw_exact_certificate.py
```

The script works in $\mathbb Q(\tau)$, $\tau=\tan(\delta/2)$, with exact arithmetic. It recomputes the profiles $F_{aa}, F_{bb}$ of Lemma 7 from the metric and checks that they equal formulas (18)–(19), checks the cubic coefficient $1/144$ of Lemma 12 for both axes $w=e_x,e_y$, and evaluates the angular means (20) from the partial-fraction expansions of Appendix A.3 together with their positivity. The last line must be

```
All exact algebraic checks passed.
```

The full output is in [`verification/exact-certificate-output.txt`](verification/exact-certificate-output.txt).

### 3. Build the Lean proof

Install [elan](https://lean-lang.org/install/), the Lean toolchain manager. It reads `lean/lean-toolchain` and installs Lean v4.30.0-rc2 automatically.

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
cd PW-conjecture/lean
lake exe cache get      # fetches the pinned dependencies and compiled mathlib files
lake build              # checks all 369 modules (~75 min on a 14-core workstation)
```

Then print the axioms of the main theorem:

```sh
printf 'import Petersen\n#print axioms Petersen.petersen_wilhelm\n' > Check.lean
lake env lean Check.lean
```

Expected output, also recorded in [`verification/lean-axioms-modular.txt`](verification/lean-axioms-modular.txt):

```
'Petersen.petersen_wilhelm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These three are Lean's standard foundations. The sources contain no `sorry`, no added axioms, and no native code in proofs. To confirm, each of these prints nothing:

```sh
grep -rnw sorry Petersen PetersenWilhelmFinal.lean
grep -rnE '^\s*axiom\s' Petersen PetersenWilhelmFinal.lean
grep -rnE 'native_decide|implemented_by|@\[extern|ofReduceBool' Petersen PetersenWilhelmFinal.lean
```

### 4. Optional: single-file edition and kernel re-check

`PetersenWilhelmFinal.lean` contains the same development in one file that imports only mathlib. Compiling it is a second check of the proof that does not use the modular build, and it prints the axioms of the main results. It is memory-hungry (the authors observed a peak of about 24 GB of RAM plus swap).

```sh
cd PW-conjecture/lean
lake env lean -j 3 PetersenWilhelmFinal.lean
```

After `lake build`, all compiled declarations can be re-checked by Lean's kernel. Checking all modules in one process needs more than 22 GB of RAM, so run it in batches:

```sh
ls Petersen/*.lean | sed 's#/#.#; s#\.lean$##' | xargs -n 25 lake env leanchecker
```

**About the mathlib revision.** [`lake-manifest.json`](lean/lake-manifest.json) pins commit `ac673c3cdbe5c93697300f7a8e0b81ce3e3aad73` of [`leanprover-community/mathlib-at-ICERM26`](https://github.com/leanprover-community/mathlib-at-ICERM26). Apart from the directory `Mathlib/Analysis/BoxIntegral`, which is not imported, and two files outside the library (`.gitignore` and `Scratch.lean`), this revision coincides with upstream mathlib commit `09370b01332b8f070de8b0a92b000774cac59a74`.

## The construction at a glance

```mermaid
flowchart TD
  A["<b>Step 1.</b> Cheeger metric g_t on S²×S², diagonal SO(3)<br/>zero-curvature planes = tangent planes of the flat tori T_b<br/>curvature grows quadratically away from them<br/>(Prop. 3.1, Cor. 3.2, Lemma 3, Prop. 3.3)"]
  B["<b>Step 2.</b> Prescribe mixed terms, fiber metric and base metric<br/>pr₁ stays a Riemannian submersion; higher terms become nonlinear<br/>(Lemma 1, Formulas (12)–(14), Prop. 4.1)"]
  C["<b>Step 3.</b> Minimal curvature m(s) on transverse slices<br/>m′ = 0, m″ ≥ 0, and m‴ > 0 where m″ = 0 imply positivity<br/>(Prop. 5.1, Lemma 6, Thm. 5.2, Cor. 5.3)"]
  D["<b>Step 4.</b> Second variation: positive angular means of F_aa, F_bb<br/>c, d terms vanish to first order on the torus Σ<br/>degenerate operator solved for t = 1 + √2/N<br/>(Lemma 7, Prop. 6.2–6.5, Lemma 11)"]
  E["<b>Step 5.</b> Third variation: torus mean c d²/144 ≠ 0<br/>cubic correction makes m‴ constant on Σ<br/>(Lemma 12, Prop. 7.1, Prop. 7.2)"]
  F["<b>Theorem 1.2</b><br/>positive sectional curvature and pr₁ a Riemannian submersion"]
  A --> B --> C --> D --> E --> F
```

The [interactive companion](https://leonardofcavenaghi.github.io/PW-conjecture/) lets you move along the flat tori, explore the curvature on transverse slices, watch the angular profiles average out, and see why a rational Cheeger parameter fails.

## Paper ↔ Lean

Each main statement of the paper and its formal counterpart, from Appendix B. Links point to the tag `arxiv-v1`. Two entries formalize statements that the main theorem does not depend on: the module `ConvexSum` (Remark in Section 4.1) and the module `ConvexComparison` (the declarations `GaugeComparison.fixed_second_coefficient` and `GaugeComparison.affine_fixed_second` listed under Lemma 9) are outside the import closure of `MainTheorem.lean`; they are built and checked with the rest.

<details>
<summary><b>Show the correspondence table</b> (37 statements, 94 declarations and 43 modules)</summary>

| Paper | Lean declarations and modules |
|---|---|
| **Lemma 1**<br>Submersions from products: the Schur condition | [`submersion_of_schur`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Assembly.lean#L40), [`schur_of_submersion`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Assembly.lean#L81) |
| **Lemma 2**<br>pr₁ is a Riemannian submersion for g_t | [`Background.base_cometric`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Background.lean#L133), [`Background.lift_isometry`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Background.lean#L179), [`Background.horizontal_iff`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Background.lean#L185), [`Background.woodbury`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Background.lean#L232), [`SmoothBackground.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SmoothBackground.lean) |
| **Proposition 3.1**<br>Curvature of the Cheeger metric | [`BackgroundTime.intrinsic_eq_ambient_time`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/BackgroundTimeFormula.lean#L160), [`BackgroundTime.ambientNumerator`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/BackgroundTimeFormula.lean#L103), [`BackgroundTime.axis_inverse`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/BackgroundTimeMetric.lean#L28), [`BackgroundTime.intrinsic_bracketEnergy`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/BackgroundTimeBound.lean#L31) |
| **Corollary 3.2**<br>The planes of zero curvature | [`Background.bracketEnergy_zero_iff_angular`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ZeroPlanes.lean#L189), [`BackgroundTime.intrinsic_zero_iff_angular`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/BackgroundTimeBound.lean#L68) |
| **Lemma 3**<br>Energy on transverse slices | [`Background.LatitudeSlice.energy_formula`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudeSlice.lean#L34), [`Background.LatitudeSlice.energy_controls_normal`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudeSlice.lean#L72) |
| **Proposition 3.3**<br>Uniform Hessian lower bound | [`Background.LatitudeSlice.intrinsicTimeSlice_hessian_lower`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudeTimeHessian.lean#L90), [`Background.LatitudeSlice.intrinsicTimeSlice_uniform`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudeTimeHessian.lean#L111), [`Background.LatitudeSlice.timeSec_hessian_lower`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudeSectional.lean#L92) |
| **Lemma 4 and the subsequent remark**<br>Transverse slices cover the flat planes | [`Background.LatitudeSlice.flat_frame_representative_hemisphere`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudePlaneCoverage.lean#L102), [`Background.LatitudeSlice.intrinsic_nearby_slice`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudePlaneCoverage.lean#L63), [`CompactPlanes.small_slices_cover`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CompactSliceCoverage.lean#L148), [`CompactPlanes.positive_margin`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CompactPlanes.lean#L107), [`CompactPlanes.positive_persists`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CompactPlanes.lean#L119) |
| **Formulas (12)–(14)**<br>Taylor coefficients of the Schur completion | [`SchurTaylor.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SchurTaylor.lean), [`MetricTaylorCoefficient.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MetricTaylorCoefficient.lean) |
| **Remark in Section 4.1**<br>Convex sums are not submersions | [`Schur.upperBlock_lerp`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ConvexSum.lean#L23), [`Schur.upperBlock_lerp_eq_iff`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ConvexSum.lean#L44), [`Schur.upperBlock_lerp_common_lift`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ConvexSum.lean#L71) |
| **Lemma 5**<br>First variation on the flat tori | [`AngularVariation.vertical_entries`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/AngularVariation.lean#L22), [`AngularVariation.vertical_operator`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/AngularVariation.lean#L40), [`AngularVariation.relative_angle`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/AngularVariation.lean#L61), [`FirstVariation.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/FirstVariation.lean) |
| **Definition 1**<br>The prescribed data | [`Perturbation.base_lower`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Perturbation.lean#L115), [`Perturbation.first_horizontal`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Perturbation.lean#L143), [`Perturbation.third_horizontal`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Perturbation.lean#L152), [`Perturbation.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Perturbation.lean) |
| **Proposition 4.1**<br>The smooth family of metrics | [`MetricFamily.smooth_deformation`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SmoothDeformation.lean#L67) |
| **Proposition 4.2**<br>First variation vanishes on flat planes | [`MetricFamily.flat_numerator_first`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/FlatFirstVariation.lean#L48), [`MetricFamily.flat_sectional_first`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/FlatFirstVariation.lean#L87) |
| **Proposition 5.1**<br>Smooth minimum on slices | [`CompactPlanes.moving_sectional_minimum`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LatitudeSectionalMinimum.lean#L106), [`CompactPlanes.flagJet_eq`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PhysicalTorusJets.lean#L24), [`SectionalMinimumGerm.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SectionalMinimumGerm.lean) |
| **Lemma 6**<br>m⁽¹⁾ = 0 | [`CompactPlanes.SectionalMinimum.first_zero`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ReducedFirstVariation.lean#L14) |
| **Theorem 5.2**<br>Positivity criterion | [`CompactPlanes.positive_of_sectional_jets_hemisphere`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ReducedSectionalPositivity.lean#L66), [`CompactPlanes.flat_germs_of_slice_germs_hemisphere`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CompactSliceCoverage.lean#L186), [`local_positive_of_reduced_jets`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LocalJetPositivity.lean#L64) |
| **Corollary 5.3**<br>Either sign of the cubic term | [`CompactPlanes.positive_of_nonzero_cubic`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SignedSectionalPositivity.lean#L33) |
| **Proposition 5.4**<br>Fixed-base slices | [`MixedHalfTurn.tiltedQuadratic_actual`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TiltedPhysicalJets.lean#L46), [`AngularLatitudeMinimum.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/AngularLatitudeMinimum.lean), [`SliceComparison.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SliceComparison.lean), [`LocalTransverseJets.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LocalTransverseJets.lean), [`PhysicalPureCubic.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PhysicalPureCubic.lean) |
| **Parity in Section 6**<br>Reflection parity | [`Reflection.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Reflection.lean), [`ReflectionTensors.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ReflectionTensors.lean), [`PolarizedLinearMetric.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PolarizedLinearMetric.lean), [`DiagonalAxisEvenRestriction.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/DiagonalAxisEvenRestriction.lean) |
| **Proposition 6.1**<br>Angular profiles | [`DiagonalAxes.smooth_profiles_exist`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SmoothPhaseProfiles.lean#L59), [`DiagonalAxisRelative.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/DiagonalAxisRelative.lean), [`DiagonalAxisPolarization.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/DiagonalAxisPolarization.lean), [`SmoothPhaseProfiles.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SmoothPhaseProfiles.lean) |
| **Lemma 7**<br>Exact profiles at t = 1 and their means | [`Certificate.BackgroundJets.reducedA`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateMeans.lean#L21), [`Certificate.BackgroundJets.reducedB`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateMeans.lean#L25), [`Certificate.BackgroundJets.computed_means`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateMeans.lean#L35), [`Coefficients.angularMean_faa`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CoefficientIntegrals.lean#L114), [`Coefficients.angularMean_fbb`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CoefficientIntegrals.lean#L128), [`Coefficients.meanAA_pos`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Coefficients.lean#L41), [`Coefficients.meanBB_pos`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Coefficients.lean#L46), [`Coefficients.faa_partial_fractions`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Coefficients.lean#L23), [`Coefficients.fbb_partial_fractions`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Coefficients.lean#L30) |
| **Lemma 8**<br>F_ab has zero mean | [`Antipodal.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Antipodal.lean), [`AntipodalTensors.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/AntipodalTensors.lean), [`AntipodalMixedMean.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/AntipodalMixedMean.lean) |
| **The functions $f_{ij}$ of (21)** | [`RelativeCorrection.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/RelativeCorrection.lean), [`RelativeExtension.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/RelativeExtension.lean) |
| **Proposition 6.2**<br>The A, B law | [`DiagonalAxes.section_five`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SectionFive.lean#L65), [`SectionFiveMoving.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SectionFiveMoving.lean) |
| **Lemma 9**<br>Comparison with local rotations | [`GaugeComparison.reduced_quadratic`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/GaugeComparison.lean#L31), [`GaugeComparison.reduced_rotation`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/GaugeComparisonAngular.lean#L143), [`GaugeComparison.twoAxis_longitude`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/LongitudeRotation.lean#L52), [`GaugeComparison.fixed_second_coefficient`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ConvexComparison.lean#L28), [`GaugeComparison.affine_fixed_second`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/ConvexComparison.lean#L52), [`RotationPullback.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/RotationPullback.lean), [`RotationExpansion.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/RotationExpansion.lean), [`RotationGauge.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/RotationGauge.lean) |
| **Proposition 6.3**<br>The c, d terms | [`MixedHalfTurn.pure_cd_north`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PureCDTiltBound.lean#L95), [`MixedHalfTurn.pure_cd_tilt_bound`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PureCDTiltBound.lean#L113), [`GaugeComparison.pureC_flat_stationary`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PureCFlat.lean#L34), [`GaugeComparison.pureC_intrinsic_flat`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PureCFlat.lean#L64), [`GaugeComparison.pureD_longitude_zero`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PureDLongitude.lean#L48), [`MixedHalfTurn.physicalCD_north`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CDPhysicalContact.lean#L118), [`VerticalGaugeReduction.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/VerticalGaugeReduction.lean), [`CDMixedRemainder.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CDMixedRemainder.lean), [`MixedSchurCD.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedSchurCD.lean), [`CDTiltOmission.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CDTiltOmission.lean), [`UniformTiltTaylor.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/UniformTiltTaylor.lean) |
| **Section 6.5, normal derivatives $\Pi_A,\Pi_B$** | [`MixedHalfTurn.diagonal_north_zero`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/DiagonalNorthContact.lean#L14), [`MixedHalfTurn.physicalForcing`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TiltedForcingRealization.lean#L41), [`MixedHalfTurn.forcing_transverse_zero`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TiltedMixedZero.lean#L52), [`NorthQuadraticChannels.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/NorthQuadraticChannels.lean) |
| **Lemma 10**<br>Half-turn symmetry | [`MixedHalfTurn.forcing_mean_zero`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedTorusMean.lean#L59), [`MixedHalfTurn.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedHalfTurn.lean), [`MixedHalfTurnSchur.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedHalfTurnSchur.lean), [`MixedNormalForcing.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedNormalForcing.lean) |
| **Lemma 11**<br>Solving 𝒟φ = G for t = 1 + √2/N | [`Fourier.frequency_lower`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Fourier.lean#L74), [`Fourier.eigenvalue_estimate`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Fourier.lean#L127), [`Fourier.existsUnique_fourier_solution`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Fourier.lean#L158), [`TorusExtension.existsUnique_torus_solution`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusCorrection.lean#L89), [`MixedHalfTurn.forcing_correction`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedTorusMean.lean#L74), [`TorusExtension.extend_smooth`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusExtension.lean#L90), [`TorusExtension.restrict_extend`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusExtension.lean#L148), [`TorusExtension.normal_derivative_extend`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusExtension.lean#L153), [`TorusFourier.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusFourier.lean) |
| **Proposition 6.4**<br>Cancelling the mixed terms | [`MixedHalfTurn.physicalForcing_addMixed`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedForcingCancellation.lean#L52), [`MixedHalfTurn.cancel_physical_forcings`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MixedForcingCancellation.lean#L73), [`MixedHalfTurn.corrected_quadratic_contact`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CorrectedQuadraticContact.lean#L82) |
| **Proposition 6.5**<br>Lower bound for the second variation | [`CompactPlanes.diagonal_north_coercive`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/QuadraticAmplitudeCoercivity.lean#L87), [`CompactPlanes.small_quadratic_coercivity`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/QuadraticAmplitudeCoercivity.lean#L51), [`NorthernTiltBound.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/NorthernTiltBound.lean) |
| **Homogeneity in Section 7**<br>The cubic coefficient is a cubic polynomial | [`TorusCubicPolarization.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusCubicPolarization.lean) |
| **Lemma 12**<br>The torus mean c d²/144 | [`HorizontalAxis.minimizing_torus_cubic_mean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PureTorusCubic.lean#L24), [`Certificate.BackgroundJets.reducedAxis_coefficients`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateCubic.lean#L29), [`Coefficients.angularMean_quadratic_form`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CoefficientIntegrals.lean#L173), [`CompactPlanes.pureMixedMean_one`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusCubicParameter.lean#L13), [`actual_pure_cubic_mean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MainTheorem.lean#L18) |
| **Proposition 7.1**<br>Choice of N | [`CompactPlanes.torus_cubic_parameter`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/TorusCubicParameter.lean#L22), [`Fourier.parameter_near_one`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/Fourier.lean#L29) |
| **Proposition 7.2**<br>The cubic correction | [`CompactPlanes.equatorial_cubic_is_mean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/PhysicalCubicCorrection.lean#L41), [`MetricFamily.cubic_reduced_variation`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CubicReducedVariation.lean#L17), [`MetricFamily.cubic_quadratic_near`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CubicQuadraticGerm.lean#L12), [`CubicEquatorEqualization.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CubicEquatorEqualization.lean) |
| **Theorem 1.2**<br>Main theorem | [`main_of_quadratic_bound_and_cubic_mean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/FinalCurvatureCriterion.lean#L31), [`CompactPlanes.main_of_section_six_tilt_jets`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/SectionEightConclusion.lean#L46), [`petersen_wilhelm`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/MainTheorem.lean#L34) |
| **Appendix A**<br>Exact computations | [`CertificateChart.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateChart.lean), [`CertificateRiemannSeries.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateRiemannSeries.lean), [`CertificateMeans.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateMeans.lean), [`CertificateCubic.lean`](https://github.com/leonardofcavenaghi/PW-conjecture/blob/arxiv-v1/lean/Petersen/CertificateCubic.lean) |

</details>

## Citation

```bibtex
@misc{CavenaghiGeorgievSperanca2026,
  author       = {Cavenaghi, Leonardo F. and Georgiev, Bogdan and Speran{\c{c}}a, Llohann D.},
  title        = {Positively curved submersion metrics on {$S^2\times S^2$} through {C}heeger deformations},
  year         = {2026},
  note         = {preprint},
  howpublished = {Lean 4 formalization and code at \url{https://github.com/leonardofcavenaghi/PW-conjecture}}
}
```

Questions and issue reports are welcome through [GitHub issues](https://github.com/leonardofcavenaghi/PW-conjecture/issues).

## License

The formalization (`lean/`), the certificate script, the verification outputs and the companion site (`docs/`) are released under the [Apache License, Version 2.0](LICENSE). You may use, copy, modify and redistribute them, including to replicate or extend the proof, provided you keep the license and copyright notices. The paper in `paper/` is the authors' text, distributed through arXiv under the license chosen there.
