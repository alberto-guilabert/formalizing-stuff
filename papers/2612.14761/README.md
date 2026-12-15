# Caldeira–Leggett formulation of linearized gravity

Pelayo V. Calzada and Pedro Bargueño, [arXiv:2612.14761v2](https://arxiv.org/abs/2612.14761v2), revised 14 December 2026. The [versioned PDF](https://arxiv.org/pdf/2612.14761v2) is the reference for all section and equation numbers below.

- Branch `formalize/caldeira-leggett-linearized-gravity`
- Lean namespace `FormalizingStuff.CaldeiraLeggettGravity`
- Status **Finite-sector reduction checked in Lean 4.36.0**

## Checked results

`Sector.canonical_reduction` starts from the quadratic Hamiltonian (92). For a
fixed sector it produces one choice of positive frequencies and bath coordinates
that works at every phase-space point. It proves the energy identity (105) and
preservation of the canonical one-form on arbitrary coordinate increments.
The full metric vector stays explicit. The matrix `D` selects its canonical part.

| Paper reference | Lean result |
| --- | --- |
| (90)–(92) | [`timeReversal_iff`](../../FormalizingStuff/CaldeiraLeggettGravity/Sector.lean) characterizes the vanishing mixed blocks in either parity convention. |
| (93)–(100) | [`Sector.energy_change` and `Sector.bath_posDef`](../../FormalizingStuff/CaldeiraLeggettGravity/Canonical.lean) remove momentum mixing and derive positive bath blocks from fixed-geometry stability. |
| (101)–(103) | [`BathModes.exists_of_posDef`](../../FormalizingStuff/CaldeiraLeggettGravity/Modes.lean) constructs the oscillator basis using a positive matrix square root and the spectral theorem. |
| (104)–(107) | [`Sector.canonical_reduction` and `Sector.effectiveV_eq`](../../FormalizingStuff/CaldeiraLeggettGravity/Hamiltonian.lean) give the completed squares and identify the effective potential with the original metric Hessian minus the static bath response. |

The reduction assumes symmetric kinetic and bath blocks, an invertible metric
kinetic block, and strict positivity of the energy for nonzero bath data at
fixed geometry. The metric kinetic block may be indefinite. The parity result
assumes a basis as in (90) and tests invariance on independent sector variables.
Deriving those hypotheses from the field theory, including the almost-everywhere
qualification for localized modes, remains open.

## Extension to thermal fluctuations

The [preprint](../critical-isotropic-fluctuations/preprint.pdf) studies the time
and volume limits of the isotropic equation (113) for a conditionally thermal
bath. It takes that scalar equation as an input. The
[Lean module](../../FormalizingStuff/CaldeiraLeggettGravity/Fluctuations.lean)
checks the deterministic covariance and comparison steps listed in Section 8
of the [manuscript](../critical-isotropic-fluctuations/preprint.tex).

## Remaining milestones

| Milestone | Paper reference | Planned scope |
| --- | --- | --- |
| Reduced classical dynamics | Sec. VII, Eqs. (110)–(112) | Derive the memory kernel and initial-data force for a finite bath. Track the regularity needed for the time integrals and distinguish an initial-data force from a stochastic model for the data. |
| Origin of the sectors | Secs. III–V and Apps. A–C | Connect the sector Hamiltonian to the ADM perturbation problem. Track spatial boundary estimates, the fiducial-cell limit, homogeneous and localized perturbations, and the scalar, vector and tensor Fourier sectors. |
| Further results | Sec. VI, Eqs. (108)–(109), App. D, and Sec. VIII | Track vacuum matching, the vanishing homogeneous effective potential, and reduced quantization with Dirac brackets as separate claims. |

## Verification

Run `lake exe cache get` followed by `lake build` from the project root.
The public entry point is `import FormalizingStuff`.
