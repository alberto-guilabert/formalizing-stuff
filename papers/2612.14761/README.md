# Caldeira–Leggett formulation of linearized gravity

Pelayo V. Calzada and Pedro Bargueño, [arXiv:2612.14761v2](https://arxiv.org/abs/2612.14761v2), revised 14 December 2026. All equation numbers refer to [version 2](https://arxiv.org/pdf/2612.14761v2).

**Partial formalization.** The principal checked result is
[`Sector.reduction_and_dynamics`](../../FormalizingStuff/CaldeiraLeggettGravity/Reduction.lean).
It starts in a finite real sector with the general parity blocks of (87).
One choice of oscillator coordinates works for every phase point, preserves
the canonical one-form, gives the energy (105), and yields (111)–(112) for
every admissible Hamiltonian trajectory. The proof keeps the metric
coordinates fixed. It permits indefinite metric kinetic energy and zero
acceleration rows for the noncanonical components.

This is a conditional theorem. A complete derivation of the sector data
from the field theory (9) and an operator construction of the quantum theory
remain open. See [assumptions and missing proofs](Dependencies.md) for the
distinction between physical inputs, mathematical prerequisites, and
paper-specific gaps.

## Reading the proofs

The branch is `formalize/2612.14761v2`. Use `import FormalizingStuff` and
`open FormalizingStuff.CaldeiraLeggettGravity`. The following results are
in the [paper modules](../../FormalizingStuff/CaldeiraLeggettGravity).

| Equations | Checked results |
| --- | --- |
| (16), (21)–(23), (36)–(44), Appendix A | [Cell](../../FormalizingStuff/CaldeiraLeggettGravity/Cell.lean) and [Decay](../../FormalizingStuff/CaldeiraLeggettGravity/Decay.lean) prove centering, uniform Schwartz and average bounds, flux decay, exhaustion, integrated splitting of a jet product, finite assembly and the first-variation limit. |
| (46)–(52), (61)–(65), (89), Appendix B | [Symmetry](../../FormalizingStuff/CaldeiraLeggettGravity/Symmetry.lean) proves polarization, no mixing for orthogonal character projectors, commutation with time reversal and the averaged change of coordinates. [PointTransform](../../FormalizingStuff/CaldeiraLeggettGravity/PointTransform.lean) derives (B9) from the signed one-form law and checks (B12). |
| (54)–(57), footnote 9, (C4)–(C11) | [Fourier](../../FormalizingStuff/CaldeiraLeggettGravity/Fourier.lean) verifies real coordinates, paired products, localization at a continuity point, multi-index derivative symbols, and the Hessian and multiplier pullbacks. |
| (76)–(82), Table II, (113)–(114), (118)–(120) | [Vacuum](../../FormalizingStuff/CaldeiraLeggettGravity/Vacuum.lean) checks the trace split, Legendre transform and matched coefficients per real component. |
| (87), (90)–(100) | [Sector](../../FormalizingStuff/CaldeiraLeggettGravity/Sector.lean) and [Canonical](../../FormalizingStuff/CaldeiraLeggettGravity/Canonical.lean) derive parity restrictions, the canonical shift and positivity of both reduced bath blocks. |
| (26), (99)–(105), footnote 11 | [Stability](../../FormalizingStuff/CaldeiraLeggettGravity/Stability.lean) and [Polynomial](../../FormalizingStuff/CaldeiraLeggettGravity/Polynomial.lean) prove strict positivity almost everywhere from localized packet stability of a rational symbol, then `FourierStability.localized_reduction`. A polynomial kernel vector and a smooth cutoff replace the constant-rank argument. |
| (101)–(107) | [Modes](../../FormalizingStuff/CaldeiraLeggettGravity/Modes.lean) and [Hamiltonian](../../FormalizingStuff/CaldeiraLeggettGravity/Hamiltonian.lean) construct positive frequencies using a matrix square root and the spectral theorem, complete the squares and prove both formulas for the effective potential. |
| (108)–(109), Appendix D | [Homogeneous](../../FormalizingStuff/CaldeiraLeggettGravity/Homogeneous.lean) and [Stretch](../../FormalizingStuff/CaldeiraLeggettGravity/Stretch.lean) separate matching from the cancellation forced by spatial covariance. `Sector.vanish_of_covariance` differentiates the exact static equations. The path I + rU/2 is locally invertible and has the same tangent as the exponential path. |
| (110)–(112) | [Dynamics](../../FormalizingStuff/CaldeiraLeggettGravity/Dynamics.lean) differentiates (105) and derives the metric and oscillator equations. [Langevin](../../FormalizingStuff/CaldeiraLeggettGravity/Langevin.lean) evaluates the atomic spectral pairing, solves the driven oscillator by integration and sums the memory terms. |
| (115)–(120) | [Position](../../FormalizingStuff/CaldeiraLeggettGravity/Position.lean) verifies inverse transformation of a weak equation, convolution for Schwartz kernels and the vacuum operators on tempered distributions. The frequency conversion is k = 2πν. |
| (131)–(138) | [Dirac](../../FormalizingStuff/CaldeiraLeggettGravity/Dirac.lean) proves constraint cancellation, skew symmetry, the multiplier formula, constrained evolution and the ordered quadratic commutator. [Weyl](../../FormalizingStuff/CaldeiraLeggettGravity/Weyl.lean) differentiates the exchange relation on a common domain and treats the constraint character separately. |
| (139)–(143) | [QuantumGLE](../../FormalizingStuff/CaldeiraLeggettGravity/QuantumGLE.lean) proves bath elimination for real linear probes of operator equations. [Thermal](../../FormalizingStuff/CaldeiraLeggettGravity/Thermal.lean) derives the ordered finite force correlation from the four oscillator moments. |
| (147)–(149) | [Volume](../../FormalizingStuff/CaldeiraLeggettGravity/Volume.lean) proves strong convergence on a fixed vector and weak convergence of the measurement laws using Mathlib’s Lévy theorem. |

## Extension to thermal fluctuations

The [preprint](../critical-isotropic-fluctuations/preprint.pdf) studies the time
and volume limits of the isotropic equation (113) for a conditionally thermal
bath. It takes that scalar equation as an input. The
[Lean module](../../FormalizingStuff/CaldeiraLeggettGravity/Fluctuations.lean)
checks the deterministic covariance and comparison steps listed in Section 8
of the [manuscript](../critical-isotropic-fluctuations/preprint.tex).

## Verification

With the pinned Lean and Mathlib 4.36.0 toolchain, run the following from the repository root.

```sh
lake exe cache get
lake build
lake env sh papers/2612.14761/replay.sh
lake env lean papers/2612.14761/Audit.lean
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of the
imported gravity modules against `propext`, `Classical.choice` and
`Quot.sound`. Physical and analytic assumptions appear in theorem arguments
and structures. Neither replay nor the axiom audit checks that the hypotheses
accurately model the paper.
