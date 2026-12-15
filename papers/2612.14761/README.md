# Caldeira–Leggett formulation of linearized gravity

Pelayo V. Calzada and Pedro Bargueño, [arXiv:2612.14761v2](https://arxiv.org/abs/2612.14761v2), revised 14 December 2026. Equation numbers refer to [version 2](https://arxiv.org/pdf/2612.14761v2).

**Status: partial formalization.** The finite-sector Caldeira–Leggett reduction and reduced classical dynamics are kernel-checked under explicit hypotheses. The end-to-end derivation from the original field theory remains open.

## 1. Logical target

### Physical hypotheses ($\mathcal H_P$)

| ID | Original assumption | Source |
| --- | --- | --- |
| P1 | Locality | §III.A |
| P2 | Spacetime diffeomorphism invariance | §III.A |
| P3 | Time-reversal invariance | §III.A |
| P4 | Canonical ADM formulation | (9) |
| P5 | Finitely many unconstrained bosonic canonical pairs per spatial point | §III.A, §IX |
| P6 | Minkowski background solving the full field equations, homogeneous and invariant under rotations and time reversal | (13) |
| P7 | Environmental stationarity at fixed geometry | (24)–(25) |
| P8 | Strict environmental stability at fixed geometry for nonzero admissible homogeneous and localized variations | (26) |
| P9 | Invertibility of the corrected canonical metric kinetic matrix; positivity is not required | After (87) |

### Mathematical hypotheses ($\mathcal H_M$)

| ID | Original assumption or setup | Source |
| --- | --- | --- |
| M1 | Spacetime domain $I\times\mathbb R^3$, with $I$ a compact time interval | §III.A |
| M2 | Smooth constraint densities depending on spatial jets of finite order | §III.A |
| M3 | Smooth local spatial-divergence boundary terms | (11) |
| M4 | Temporal Dirichlet conditions | §III.A |
| M5 | Perturbative expansion through second order | (14)–(15) |
| M6 | Homogeneous/localized decomposition and uniform convergence of the projections | (16)–(17), note 3 |
| M7 | Smooth time dependence and spatial Schwartz regularity of localized first- and second-order perturbations and linear metric SVT components | (19)–(23) |
| M8 | Fiducial cells of volume $V$ containing a ball of radius $aV^{1/3}$ and with boundary area at most $bV^{2/3}$ | Note 1 |
| M9 | Linear action of commuting rotation and time-reversal representations, or the stated alternative group-action hypotheses | (33)–(35), Appendix B.2 |

The labels are a working classification, not a claim of independence, minimality or sufficiency. Fixed geometry includes zero metric velocity, not fixed gravitational momentum.

### Additional assumptions for specific results

| ID | Assumption or prescription | Source |
| --- | --- | --- |
| A1 | Caldeira–Leggett matching to vacuum coefficients | (108) |
| A2 | Choice of a regular irreducible reduced Weyl representation | §VIII.B |
| A3 | Initial thermal equilibrium of the reservoir | (141)–(142) |
| A4 | Fixed normalized state in the common representation and fixed observation time as volume increases | §VIII.D |

Let $\mathcal H=\mathcal H_P\land\mathcal H_M$. The **target implications** are:

$$
\begin{aligned}
\mathcal H &\implies R_{\mathrm{classical}},\\
\mathcal H\land A_1 &\implies R_{\mathrm{matching}},\\
\mathcal H\land A_2 &\implies R_{\mathrm{quantum}},\\
\mathcal H\land A_2\land A_3 &\implies R_{\mathrm{thermal}},\\
\mathcal H\land A_2\land A_4 &\implies R_{V\to\infty}.
\end{aligned}
$$

None of these end-to-end implications is fully established yet. Whether further hypotheses are necessary is part of the verification problem.

## 2. Current proof status

```mermaid
flowchart TD
    P["Original physical + mathematical hypotheses"]
    A["Quadratic ADM action (29–31)"]
    S["Spin / helicity sector Hamiltonians (87)"]
    B["Finite sector: parity, stability, nondegenerate kinetic block"]
    C["Caldeira–Leggett Hamiltonian (105–107)"]
    L["Classical Langevin equation (111–112)"]
    F["Continuum reconstruction (115–120)"]
    Q["Reduced quantization (131–140)"]
    T["Thermal correlations (143)"]
    V["Infinite-volume measurement limit (149)"]
    P -.->|Partial| A
    A -.->|Partial| S
    S -.->|Field-to-sector hypotheses not discharged| B
    B -->|Kernel-checked| C
    C -->|For admissible Hamiltonian trajectories| L
    L -.->|Conditional| F
    C -.->|Constraint inverse and representation required| Q
    Q -.->|Thermal moments and state required| T
    Q -.->|Fixed-state spectral-law hypotheses| V
    classDef checked stroke:#2da44e,stroke-width:2px;
    classDef partial stroke:#bf8700,stroke-width:2px,stroke-dasharray:5 3;
    class C,L checked;
    class A,S,B,F,Q,T,V partial;
```

Solid arrows: checked finite-sector implications under the indicated hypotheses. Dashed arrows: partial or conditional results with missing links to the original assumptions.

### Main checked implication

Let $B_1$ denote the finite real quadratic Hamiltonian (87) with symmetric Hessian blocks, $B_2$ the parity normal form (90) and off-shell invariance, $B_3$ fixed-geometry stability in sector variables, and $B_4$ the canonical Hamiltonian first-variation law and trajectory regularity in `MotionAt`.

$$
\begin{aligned}
P_9\land B_1\land B_2\land B_3 &\implies R_{\mathrm{CL}},\\
P_9\land B_1\land B_2\land B_3\land B_4 &\implies R_{\mathrm{GLE}}.
\end{aligned}
$$

These implications summarize [`Sector.reduction_and_dynamics`](../../FormalizingStuff/CaldeiraLeggettGravity/Reduction.lean). One oscillator transformation works for every phase point, preserves the canonical one-form, keeps metric coordinates fixed and gives (105) and (111)–(112). The result concerns existing admissible trajectories, not their existence or well-posedness.

The central remaining classical obligation is

$$
\mathcal H\overset{?}{\implies} B_1\land B_2\land B_3,
$$

with the inherited constraints and analytic conditions needed for the dynamics and continuum reconstruction.

### Other checked conditional results

| Input still required | Kernel-checked consequence |
| --- | --- |
| Rational Fourier symbol and localized packet stability | Strict environmental positivity almost everywhere |
| Covariant differentiable family of static solutions spanning the metric directions | Homogeneous effective potential vanishes (109) |
| Smeared Fourier equation and integrability | Inverse-transformed weak equation |
| Invertible second-class constraint bracket | Dirac identities and constrained evolution |
| Weyl exchange relations and differentiable common-domain orbits | Quantum commutators |
| Weak coupled operator equations | Finite-bath quantum Langevin equation |
| Oscillator moments | Ordered finite-bath force correlations |
| Strong Weyl continuity and spectral-law identification | Weak convergence of measurement laws |

See [Dependencies.md](Dependencies.md) for exact hypotheses, the missing ADM and continuum constructions, and interpretation issues in (60) and (137). Additional assumptions must be derived, justified or reported as necessary corrections; passing the kernel does not establish their physical adequacy.

## 3. Proof index

Use `import FormalizingStuff` and `open FormalizingStuff.CaldeiraLeggettGravity` on branch `formalize/2612.14761v2`.

| Equations | Checked content | Lean modules |
| --- | --- | --- |
| (16), (21)–(23), (36)–(44), App. A | Centering, Schwartz bounds, flux decay, exhaustion and integrated jet splitting | [Cell](../../FormalizingStuff/CaldeiraLeggettGravity/Cell.lean), [Decay](../../FormalizingStuff/CaldeiraLeggettGravity/Decay.lean) |
| (46)–(52), (61)–(65), (89), App. B | Polarization, projector orthogonality consequences, symmetry averaging and point transformations | [Symmetry](../../FormalizingStuff/CaldeiraLeggettGravity/Symmetry.lean), [PointTransform](../../FormalizingStuff/CaldeiraLeggettGravity/PointTransform.lean) |
| (54)–(57), note 9, (C4)–(C11) | Real Fourier coordinates, paired products, localization and derivative symbols | [Fourier](../../FormalizingStuff/CaldeiraLeggettGravity/Fourier.lean) |
| (76)–(82), Table II, (113)–(114), (118)–(120) | Trace split, Legendre transform and matched vacuum coefficients | [Vacuum](../../FormalizingStuff/CaldeiraLeggettGravity/Vacuum.lean) |
| (87), (90)–(100) | Parity restrictions, canonical shift and reduced bath positivity | [Sector](../../FormalizingStuff/CaldeiraLeggettGravity/Sector.lean), [Canonical](../../FormalizingStuff/CaldeiraLeggettGravity/Canonical.lean) |
| (26), (99)–(105), note 11 | Rational-symbol positivity from packet stability; localized reduction | [Stability](../../FormalizingStuff/CaldeiraLeggettGravity/Stability.lean), [Polynomial](../../FormalizingStuff/CaldeiraLeggettGravity/Polynomial.lean) |
| (101)–(107) | Positive frequencies, oscillator normalization and effective potential | [Modes](../../FormalizingStuff/CaldeiraLeggettGravity/Modes.lean), [Hamiltonian](../../FormalizingStuff/CaldeiraLeggettGravity/Hamiltonian.lean) |
| (108)–(109), App. D | Matching and homogeneous cancellation from static covariance | [Homogeneous](../../FormalizingStuff/CaldeiraLeggettGravity/Homogeneous.lean), [Stretch](../../FormalizingStuff/CaldeiraLeggettGravity/Stretch.lean) |
| (110)–(112) | Hamiltonian equations, oscillator elimination and memory terms | [Dynamics](../../FormalizingStuff/CaldeiraLeggettGravity/Dynamics.lean), [Langevin](../../FormalizingStuff/CaldeiraLeggettGravity/Langevin.lean), [Reduction](../../FormalizingStuff/CaldeiraLeggettGravity/Reduction.lean) |
| (115)–(120) | Weak Fourier inversion, Schwartz convolution and vacuum distributional operators | [Position](../../FormalizingStuff/CaldeiraLeggettGravity/Position.lean) |
| (131)–(138) | Dirac identities, quadratic commutators, Weyl generators and constraint characters | [Dirac](../../FormalizingStuff/CaldeiraLeggettGravity/Dirac.lean), [Weyl](../../FormalizingStuff/CaldeiraLeggettGravity/Weyl.lean) |
| (139)–(143) | Weak operator bath elimination and ordered force correlations | [QuantumGLE](../../FormalizingStuff/CaldeiraLeggettGravity/QuantumGLE.lean), [Thermal](../../FormalizingStuff/CaldeiraLeggettGravity/Thermal.lean) |
| (147)–(149) | Strong convergence on a fixed vector and Lévy weak convergence | [Volume](../../FormalizingStuff/CaldeiraLeggettGravity/Volume.lean) |

## 4. Verification

Recorded local verification at commit [`11930b9`](https://github.com/alberto-guilabert/formalizing-stuff/commit/11930b9):

| Check | Result |
| --- | --- |
| Lean 4.36.0 build | Passed (6,744 jobs) |
| Kernel replay | Passed |
| Transitive axiom audit | Passed (421 declarations) |
| `sorry` or custom axioms | None in audited declarations |
| New proof modules / theorem declarations | 19 / 92 |

Reproduce from the repository root with the pinned Lean and Mathlib toolchain:

```sh
lake exe cache get
lake build
lake env sh papers/2612.14761/replay.sh
lake env lean papers/2612.14761/Audit.lean
```

[Audit.lean](Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms of the audited gravity declarations. Kernel replay and axiom auditing check proofs, not whether the formal hypotheses faithfully capture every physical premise.

## 5. Separate extension: thermal fluctuations

The [preprint](../critical-isotropic-fluctuations/preprint.pdf) starts from the isotropic scalar equation (113) and studies its time and volume limits. [Fluctuations.lean](../../FormalizingStuff/CaldeiraLeggettGravity/Fluctuations.lean) checks the deterministic covariance and comparison steps listed in Section 8 of the [manuscript](../critical-isotropic-fluctuations/preprint.tex). This extension is outside the original paper's proof target.
