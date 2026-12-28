# Caldeira–Leggett formulation of linearized gravity

Pelayo V. Calzada and Pedro Bargueño, [arXiv:2612.14761v2](https://arxiv.org/abs/2612.14761v2), revised 14 December 2026. Equation numbers refer to [version 2](https://arxiv.org/pdf/2612.14761v2).

**Want to contribute? Copy and paste into Codex:**
> Continue the formalization at https://github.com/alberto-guilabert/formalizing-stuff (branch `formalize/2612.14761v2`). Follow the README and submit a PR.

**Partial formalization.** [`ADMField.homogeneous_of_fixed_cylinder`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFixedCylinder.lean) proves both homogeneous Langevin laws (111) and global linearized motion from every initial perturbation under explicit geometric and canonical hypotheses. It derives translation covariance from action invariance. A derivation from P1–P9 and M1–M9 alone still needs the physical compatibility checks in the [ledger](Dependencies.md#resume-here--homogeneous-reduction). The localized analytic and layout conditions are separate.

[Proof dependency map](#proof-dependency-map) · [Open obligations](Dependencies.md) · [Verification](#4-verification)

## Formalization progress

**Estimated roadmap progress: 60%**

`████████████░░░░░░░░` **60 / 100**

| Scope | Progress |
| --- | --- |
| Finite-sector core (canonical reduction and classical Langevin law, with explicit hypotheses) | `████████████████████` 2/2 checked |
| Overall formalization roadmap (weighted milestone score) | `████████████░░░░░░░░` 60% |
| End-to-end implications from the original hypotheses (Section 1) | `░░░░░░░░░░░░░░░░░░░░` 0/5 closed |

**15,381 lines of Lean 4 · 108 gravity source modules**. This count includes comments and blank lines and excludes the root import.

**Local verification** passed for all 6,924 build jobs. The transitive axiom audit covered 2,629 declarations in all 108 gravity modules. [Verification details](#4-verification).

<details>
<summary>How the progress estimate is calculated</summary>

This is a transparent **roadmap indicator, not a percentage of the paper proved** or an estimate of the remaining effort. Ten equally weighted milestones are scored as 0 (no checked substantive result), 0.5 (checked partial or conditional result with unresolved links within that milestone), or 1 (the explicitly scoped milestone is checked). The two finite-sector milestones are deliberately scoped to their stated hypotheses, not the full field theory.

| Milestone | Score | Scope or remaining gap |
| --- | ---: | --- |
| Local ADM and Hessian | 0.5 | Pointwise second variation and concrete regulated homogeneous action; general variations, surface-to-volume boundary identity and boundary limits remain open |
| Homogeneous reduction | 0.5 | Both spin laws and linearized motion are checked. The physical lift, fixed-cylinder action comparison and scope of (35) require justification |
| Localized reduction | 0.5 | Physical jet symbols and paired Parseval are checked. The regulated variation, branch limits and physical layouts remain open |
| Poisson-gauge auxiliary regularity | 0.5 | Both zero-mode copies and the longitudinal block identified; physical symbol constructed and two homogeneous P9 tests connected under explicit symmetry assumptions; full derivation from original premises open |
| Finite-sector canonical CL reduction | 1 | Checked under P9 and B1–B3 |
| Finite-sector classical GLE | 1 | Checked under P9 and B1–B4 for admissible trajectories |
| Vacuum matching and homogeneous cancellation | 0.5 | Conditional results; matching prescription and static covariance inputs |
| Continuum reconstruction | 0.5 | Weak reconstruction checked under integrability and smearing inputs |
| Reduced quantization and quantum GLE | 0.5 | Conditional finite-bath results; field constraints and representation open |
| Thermal correlations and measurement limit | 0.5 | Conditional moments and weak convergence; state and spectral inputs open |
| **Total** | **6/10** | **60% illustrative roadmap score** |

The end-to-end count remains 0/5 because none of the five target implications in Section 1 has yet been proved directly from its full original premise set. The latest work strengthens several partial milestones without completing one of them. The score therefore remains unchanged.

</details>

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
| P9 | Invertibility of the corrected canonical metric kinetic matrix, with no positivity requirement | After (87) |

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

Let $\mathcal H=\mathcal H_P\land\mathcal H_M$. The project aims to prove the following implications.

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

### Proof dependency map

[Homogeneous reduction](#homogeneous-reduction) · [Localized reduction](#localized-reduction) · [Quantum reduction](#quantum-reduction) · [Full technical map](ProofMap.md) · [Proof index](#3-proof-index)

**How to read the diagrams**

Green boxes show **conditional results verified in Lean**. Amber boxes labeled **Open** identify obligations for the physical model. Solid arrows show how the listed inputs support a checked result. Dashed arrows mark a step still to justify from the paper. The blue box gives the starting assumptions.

```mermaid
flowchart TD
    H["Paper assumptions<br/>P1–P9 and M1–M9"]
    H -.->|Regulated action tests| Hom["Homogeneous sectors<br/>Spin 0 and spin 2"]
    H -.->|Fourier and chart tests| Loc["Localized sectors<br/>Almost every wavevector"]
    Hom --> CL["Canonical Caldeira–Leggett form<br/>in each eligible sector"]
    Loc --> CL
    CL -.->|B4| GLE["Classical Langevin equation"]
    CL -.->|Static covariance| Vac["Homogeneous potential<br/>cancels"]
    CL -.->|A2| Model["Open · Construct the reduced<br/>quantum field model"]
    GLE -.->|Smeared equation| Continuum["Weak continuum<br/>reconstruction"]
    Model -.->|Operator equations| Weak["Finite-bath quantum<br/>Langevin equation"]

    classDef given fill:#eaf2ff,stroke:#406899,color:#16365c;
    classDef checked fill:#e9f7ee,stroke:#237844,color:#133d29,stroke-width:2px;
    classDef pending fill:#fff4d6,stroke:#946200,color:#573800,stroke-width:2px,stroke-dasharray:5 3;
    class H given;
    class Hom,Loc,CL,GLE,Vac,Continuum,Weak checked;
    class Model pending;
```

Each classical route supplies B1–B3 under its own tests. The [finite-sector theorem](#main-checked-implication) then gives the canonical form with P9. The homogeneous proof constructs linearized trajectories. Physical realization of the general field dynamics remains open. [Continuum reconstruction](../../FormalizingStuff/CaldeiraLeggettGravity/Position.lean) also requires integrability.

Vacuum matching is a [separate prescription (A1)](#additional-assumptions-for-specific-results). The [homogeneous cancellation proof](../../FormalizingStuff/CaldeiraLeggettGravity/Homogeneous.lean) uses static covariance. The [quantum diagram](#quantum-reduction) starts from the choice of representation (A2) and separates the thermal and measurement results under A3 and A4.

### Homogeneous reduction

[`ADMField.endpoint_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMDirichlet.lean) combines two results. One removes lapse and shift variations from the quadratic integrand. The other constructs canonical coordinates separately for spin 0 and spin 2.

```mermaid
flowchart TD
    BG["P6 · Field equations<br/>at the background"]
    BG --> Cov
    Orbit["Open · Compatible local lift<br/>and fixed-cylinder ADM identity"]
    Orbit --> Cov["Stationarity and covariance<br/>of the translated equations"]
    Cov --> Gen["Homogeneous flow and<br/>rigid generator at the background"]
    Gen --> Drop["Canonical stationarity and<br/>lapse and shift cancellation"]
    Sym["Open · Scope of (35) for<br/>rotations and reversal"]
    Tests["Open · Physical energy tests<br/>in (26) and (87)"]
    Sym --> Spins["Scalar and tensor projectors<br/>separate the residual fields"]
    Drop --> Bulk["Unrestricted quadratic split<br/>and projected time derivatives"]
    Spins --> Bulk
    Spins --> Charts["Even metric lifts and<br/>dual canonical bath coordinates"]
    Charts --> Sectors["Separate reductions at<br/>fixed lapse and shift"]
    Drop --> Sectors
    Tests --> K["Fixed-geometry branches and<br/>spin-block invertibility"]
    Sym --> K
    K --> Sectors
    Bulk --> Result["Both spin reductions for<br/>unrestricted variations"]
    Sectors --> Result
    Result --> Link["Dual and Gram coordinates<br/>recover the projected metric"]
    Drop --> Motion["Global linearized motion<br/>for every initial perturbation"]
    Motion --> Law
    Link --> Law["Equation (111) in both spins<br/>for every such solution"]

    classDef checked fill:#e9f7ee,stroke:#237844,color:#133d29,stroke-width:2px;
    classDef pending fill:#fff4d6,stroke:#946200,color:#573800,stroke-width:2px,stroke-dasharray:5 3;
    class Orbit,Sym,Tests pending;
    class K,Cov,Gen,Motion,Drop,Spins,Bulk,Charts,Sectors,Result,Link,Law checked;
```

**Open boundary issue.** The translation test fixes both temporal endpoints. The rotation and reversal argument uses affine histories with varying endpoint data. The [homogeneous checklist](Dependencies.md#resume-here--homogeneous-reduction) gives the exact tests. The earlier [joint reduction](../../FormalizingStuff/CaldeiraLeggettGravity/ADMReduction.lean) keeps all six metric coordinates and the entire bath together.

### From ambient motion to the homogeneous Langevin law

[`ADMField.HomogeneousLaws`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMHomogeneousTheorem.lean) collects the two projected laws, the generator identity, constraint values and derivatives, full criticality, fixed-geometry branch existence and stationarity, the bulk split, and linearized motion. [ADMAmbientFlow](../../FormalizingStuff/CaldeiraLeggettGravity/ADMAmbientFlow.lean) inverts the kinetic pairing on canonical covectors and exponentiates the resulting Hamiltonian matrix. It keeps lapse and shift perturbations constant. This proves existence in the homogeneous linearized system. Extension to families of nonlinear solutions remains a separate question.

[`ADMField.endpoint_langevin`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMEndpointLangevin.lean) applies [`endpoint_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMDirichlet.lean) directly. Varying one multiplier in its bulk decomposition gives the corresponding constraint derivative in (42). The original momentum columns have zero multipliers, so these four equations also give the static momentum test. The proof uses the affine symmetries already available at the endpoint.

[`ADMField.langevin_of_translation_covariance`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationLangevin.lean) reaches the same laws from the pointwise field equations at (13) and an explicit local action of translations. Composition with rigid translations preserves spatial homogeneity. A short displacement between two intervals of rigid motion detects the momentum row of (42), even when the canonical momenta and bath vary in between. The theorem also gives homogeneous criticality and the four background constraint values. The [ledger](Dependencies.md#resume-here--homogeneous-reduction) details the required covariance and locality laws.

[`ADM.homogeneous_from_canonical`](../../FormalizingStuff/CaldeiraLeggettGravity/SpinFrame.lean) and the concrete application share `homogeneous_from_canonical_of_tests`. [ADMConstantChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMConstantChart.lean) identifies the unsplit variables and the canonical jets. [CanonicalShear](../../FormalizingStuff/CaldeiraLeggettGravity/CanonicalShear.lean) handles the change of bath complement, and [HomogeneousADM](../../FormalizingStuff/CaldeiraLeggettGravity/HomogeneousADM.lean) removes pure multipliers from the variational law.

For either spin let $j$ be the Cartesian matrix of its metric columns and $D=j^\mathsf{T}j$. [ADMGramChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMGramChart.lean) proves $D$ invertible from the kinetic block. On every projected state $Py$ the two metric readouts satisfy

$$
h_{\mathrm{dual}} = D h_{\mathrm{chart}},\qquad j h_{\mathrm{chart}} = \mathrm{metric}(Py).
$$

[ProjectedDynamics](../../FormalizingStuff/CaldeiraLeggettGravity/ProjectedDynamics.lean) inverts $D$ and $D^\mathsf{T}$ on the two-form tests. Equation (111) holds in the actual exchanged chart of **every** endpoint realization and in the dual chart. Each chart has a fixed oscillator basis for all motions and observation times. The theorem does not identify the bath bases across charts.

[`ADMField.langevin_of_cell_tests`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCellTests.lean) derives the unit-cell tests from the volume-normalized hypotheses of [HomogeneousCells](../../FormalizingStuff/CaldeiraLeggettGravity/HomogeneousCells.lean). Full Dirichlet stationarity here includes independent multiplier variations and gives the background constraint values as well. This version still requires the translated-action comparison, admissible symmetry tests with variable endpoint data, a compatible field representation and the P8 and P9 inputs. The fixed-cylinder theorem also constructs the ambient linearized motions.

### Localized reduction

[`ADMField.localized`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMJetSymbol.lean) covers **every compatible chart at almost every wavevector**. The full momentum symbol, longitudinal auxiliary block and retained kinetic matrix have different roles.

```mermaid
flowchart TD
    Zero["Both Fourier copies match<br/>the homogeneous operator at zero"]
    Kinetic["Open · Regulated rotations<br/>and P9 spin tests"]
    Zero --> Cov["Common zero mode with<br/>rotation covariance"]
    Kinetic --> Cov
    Cov -->|Both spin tests| Full["Full momentum determinant<br/>is a nonzero polynomial"]
    Cov -->|Spin 2 test| Aux["Longitudinal auxiliary block<br/>invertible almost everywhere"]
    Layout["Open · Static symmetry and<br/>spin, metric and bath layouts"]
    Pairing["Schwartz jets and half-space<br/>Hessian pairing"] --> Analysis["Open · Variation, branch,<br/>cell limits and localized P8"]
    Layout --> Chart["Stationary elimination and<br/>retained kinetic test"]
    Aux --> Chart
    Full --> Chart
    Full --> Positive["Fixed-velocity positivity<br/>almost everywhere"]
    Analysis --> Positive
    Chart --> Result["Localized reduction for<br/>each compatible chart"]
    Positive --> Result

    classDef checked fill:#e9f7ee,stroke:#237844,color:#133d29,stroke-width:2px;
    classDef pending fill:#fff4d6,stroke:#946200,color:#573800,stroke-width:2px,stroke-dasharray:5 3;
    class Kinetic,Layout,Analysis pending;
    class Zero,Cov,Full,Aux,Chart,Positive,Result,Pairing checked;
```

**Open construction.** The theorem still needs [physical layouts and analytic identities](Dependencies.md#localized-sector). It does not construct a measurable family of charts. The [kinetic argument](Dependencies.md#kinetic-tests-shared-by-the-two-sectors) uses the common zero mode and rotational covariance to justify the auxiliary inverse. P9 alone would leave that step open.

### Quantum reduction

Lean checks the consequences of supplied constraint, operator and state data. The [field-theoretic obligations in §VIII](Dependencies.md#missing-links-specific-to-this-paper) include constructing those data for the physical system.

```mermaid
flowchart TD
    Constraints["Open · Remove gauge freedom<br/>and invert the constraint bracket"]
    Constraints --> Dirac["Dirac identities and<br/>constrained evolution"]
    Dirac -.-> Weyl["Open · Realize A2 on a<br/>common operator domain"]
    Weyl --> Commutators["Weyl generators and<br/>quantum commutators"]
    Commutators -.-> Dynamics["Open · Derive the weak<br/>coupled operator equations"]
    Dynamics --> GLE["Finite-bath quantum<br/>Langevin equation"]
    Weyl -.-> State["Open · A3 equilibrium state<br/>and oscillator moments"]
    State --> Force["Ordered thermal<br/>force correlations"]
    Weyl -.-> Spectral["Open · A4 fixed state and time,<br/>continuity and spectral laws"]
    Spectral --> Limit["Weak convergence of<br/>measurement laws"]

    classDef checked fill:#e9f7ee,stroke:#237844,color:#133d29,stroke-width:2px;
    classDef pending fill:#fff4d6,stroke:#946200,color:#573800,stroke-width:2px,stroke-dasharray:5 3;
    class Constraints,Weyl,Dynamics,State,Spectral pending;
    class Dirac,Commutators,GLE,Force,Limit checked;
```

**Independent state assumptions.** The [thermal calculation](../../FormalizingStuff/CaldeiraLeggettGravity/Thermal.lean) uses oscillator moments. The [volume limit](../../FormalizingStuff/CaldeiraLeggettGravity/Volume.lean) uses continuity and characteristic functions at fixed time, without assuming thermal equilibrium. [Quantum bath elimination](../../FormalizingStuff/CaldeiraLeggettGravity/QuantumGLE.lean) is checked for a finite bath in each probed equation.

### Concrete ADM fields and homogeneous spin charts (17 December 2026)

The following modules construct the physical field coordinates and identify which parts of the homogeneous reduction still require physical inputs.

| Module | New result | Remaining inputs or limitation |
| --- | --- | --- |
| [ADMFields](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFields.lean) | Explicit lapse/shift, metric, gravitational momentum and bath variables; canonical density `theta`; spatial jets; `jets_constant` | Instantiate the smooth constraint densities and identify the field model with the paper's general action |
| [ADMCell](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCell.lean) | `divergence_constant`, `action_constant`, `action_affine`, `action_reflected`, `normalized_second`, `rest_of_action` | Uses the volume-divergence representation of the boundary term. Stationarity along pure momentum variations and exact regulated action symmetry are inputs; conversion from a general surface integral remains open |
| [ADMMomentum](../../FormalizingStuff/CaldeiraLeggettGravity/ADMMomentum.lean) | `rotate_gravity`, `reverse_gravity` from the signed canonical pairing and metric law; `shear_theta` and `shear_gravity` | Requires the specified metric and lapse/shift laws, symmetry and invertibility/involution inputs. Does not assume that the full bath has already been unmixed |
| [ADMIdentification](../../FormalizingStuff/CaldeiraLeggettGravity/ADMIdentification.lean) | `insert_eq`, `rotations`, `test`, `full`: actual homogeneous jets, `RotationData` and transfer of both spin-block kinetic tests | Exact regulated affine rotation invariance and the homogeneous spin-zero and spin-two determinant tests remain explicit inputs |
| [ADMJetSymbol](../../FormalizingStuff/CaldeiraLeggettGravity/ADMJetSymbol.lean) | `eval_multi`, `symbol_zero`, `momentum_symbol`, `in_range`, `localized`: common physical polynomial momentum, bath and full-field insertions | The spatial Hessian formula is checked in `ADMFourier`. The remaining analytic conditions, P8, static symmetry and compatible `Layout.Tests` remain inputs |
| [ADMBath](../../FormalizingStuff/CaldeiraLeggettGravity/ADMBath.lean) | Canonical pairing, coverage at fixed multipliers, invariant bath and time parity | Exact regulated time symmetry and the metric law |
| [ADMReduction](../../FormalizingStuff/CaldeiraLeggettGravity/ADMReduction.lean) | P8 transfer under the momentum shift and joint homogeneous reduction | Regulated affine tests, background invariance, P6 variation, P8 and spin-block P9 |
| [ADMConstraints](../../FormalizingStuff/CaldeiraLeggettGravity/ADMConstraints.lean), [ADMTranslations](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslations.lean) | Cancellation of lapse and shift in the quadratic density | Static canonical equation and either the local generator identity or the regulated shift test |
| [ADMSpin](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSpin.lean) | Scalar and residual action split, trace and trace-free metric and momentum components | Integrable rotation representation, normalized Haar measure and affine symmetry |
| [TensorSpin](../../FormalizingStuff/CaldeiraLeggettGravity/TensorSpin.lean), [TensorProjector](../../FormalizingStuff/CaldeiraLeggettGravity/TensorProjector.lean) | Scalar action without injectivity, normalization and idempotence of the spin-two Haar projector | Compact group covering SO(3), continuous orbits and normalized invariant measure |
| [ADMProjectors](../../FormalizingStuff/CaldeiraLeggettGravity/ADMProjectors.lean), [ADMSectors](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSectors.lean) | Mutual annihilation, projected derivatives, metric and pure momentum laws, three-way bulk split and `spinFrames_P9` | Physical rotation action, exact affine invariance and measure hypotheses |
| [BathProjection](../../FormalizingStuff/CaldeiraLeggettGravity/BathProjection.lean), [ProjectedReduction](../../FormalizingStuff/CaldeiraLeggettGravity/ProjectedReduction.lean) | Even metric lifts, dual bath bases, exact chart image and one-form with the metric Gram matrix | Projector and time-reversal laws discharged in the application below |
| [ADMSpinReduction](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSpinReduction.lean) | `spin_reduction` constructs both `Realized` conclusions and applies the canonical reduction in each spin | Commuting linear symmetries, regulated tests, P6 momentum variation, P8 and P9 |
| [ADMUnrestricted](../../FormalizingStuff/CaldeiraLeggettGravity/ADMUnrestricted.lean), [ADMDirichlet](../../FormalizingStuff/CaldeiraLeggettGravity/ADMDirichlet.lean) | Fixed-endpoint first variations, removal of multiplier terms and both reductions for the unrestricted quadratic integrand | Stationarity on a pulse and normalized translated-action test, plus symmetry, P8 and P9 inputs |
| [ADMConstantChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMConstantChart.lean), [ADMGramChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMGramChart.lean) | Unsplit chart, Gram inverse, metric reconstruction and (111) for every realization | Linearized constraints, symmetry, stability and realized chart supplied by the endpoint application |
| [ADMEndpointLangevin](../../FormalizingStuff/CaldeiraLeggettGravity/ADMEndpointLangevin.lean), [ADMCellTests](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCellTests.lean) | Both projected equations and a sufficient set of normalized cell tests | Physical identification of the tests and existence of ambient solutions |
| [ADMFieldEquations](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFieldEquations.lean), [ADMTranslationOrbit](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationOrbit.lean), [ADMTranslationLangevin](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationLangevin.lean) | Restriction of the field equations, weak generator at (13), both projected laws and background constraints | Local translation action, metric and solution covariance, field equations at (13), affine symmetry tests, P8 and P9 |
| [ADMFirstVariation](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFirstVariation.lean), [ADMActionCovariance](../../FormalizingStuff/CaldeiraLeggettGravity/ADMActionCovariance.lean), [ADMFixedCylinder](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFixedCylinder.lean) | Stationarity equivalence, translation covariance and the fixed-cylinder theorem | Natural local spacetime action, geometric invariance and compatibility of the geometric and ADM actions |
| [ADMRotations](../../FormalizingStuff/CaldeiraLeggettGravity/ADMRotations.lean), [ADMPaperSymmetries](../../FormalizingStuff/CaldeiraLeggettGravity/ADMPaperSymmetries.lean), [ADMStabilityTests](../../FormalizingStuff/CaldeiraLeggettGravity/ADMStabilityTests.lean) | Normalized Haar measure on SO(3), symmetry tests, fixed-geometry branches, P7 and transfer of P8–P9 | Linear case of (33)–(35), stability and corrected kinetic coefficients |
| [ADMAmbientFlow](../../FormalizingStuff/CaldeiraLeggettGravity/ADMAmbientFlow.lean) | Global motion from every initial perturbation | The four rows of (42), proved upstream |

**Resume with the canonical lift.** The [dependency ledger](Dependencies.md) distinguishes the extra compatibility assumptions in `SliceAction` and `CylinderADM` from the proved transport of field equations and the weak generator identity.

### Detailed dependency table

| Starting data | Verified conclusion | Remaining derivation |
| --- | --- | --- |
| Smooth local ADM density, static background, unit lapse and zero shift | Pointwise second variation (30) and block extraction | General regulated field variations, boundary estimates and passage to the limit |
| Concrete ADM variables, volume-divergence flux and homogeneous histories | Exact volume scaling and vanishing homogeneous divergence; normalized second variation | Identify general boundary integrals with the divergence form and derive admissible variations from original premises |
| Exact regulated affine action symmetry, metric and multiplier transformation laws | Signed canonical pairing; pure gravitational momentum covariance and time-reversal odd parity | Establish these physical transformation and symmetry inputs from P1–P9 and M1–M9 |
| Continuous rotation action, commuting reversal, affine symmetry, fixed-endpoint and kinetic tests, and unshifted P8 | Unrestricted quadratic split, B1–B3 and the reduction in both retained spins | Derive the physical pullback, action identities and stationarity, stability and kinetic tests from the original premises |
| Common homogeneous and paired ADM Hessian, regulated rotational symmetry on momentum rays, and homogeneous P9 in matching coordinates | Nonzero full determinant polynomial and a.e. invertibility of the longitudinal block used by `Chart.auxiliaryK` | Connect the original corrected kinetic hypotheses to the explicit spin-block tests and physical symmetry laws |
| Compatible momentum projector, metric and bath layout tests and preceding determinant results | Trace and TT momentum coordinates, stationary frame, retained nondegeneracy and reversal | Establish the full jet representation, canonical bath embedding and signed one-form test |
| Real Schwartz fields, localized (26), analytic identities, physical polynomial symbols and static field symmetry | Positivity on the full fixed-velocity space and reduction for compatible charts almost everywhere | Differentiate through the cell limit, prove the Fourier identities and identify the gauge-fixed field embedding |
| Smooth projected Hamiltonian solution and canonical two-form | All fields of `MotionAt` and the Langevin equation | Construct the localized solutions and justify their projection from field evolution |

### Main checked implication

Let $B_1$ denote the finite real quadratic Hamiltonian (87) with symmetric Hessian blocks, $B_2$ the parity normal form (90) and off-shell invariance, $B_3$ fixed-geometry stability in sector variables, and $B_4$ the canonical Hamiltonian first-variation law and trajectory regularity in `MotionAt`.

$$
\begin{aligned}
P_9\land B_1\land B_2\land B_3 &\implies R_{\mathrm{CL}},\\
P_9\land B_1\land B_2\land B_3\land B_4 &\implies R_{\mathrm{GLE}}.
\end{aligned}
$$

[`Sector.reduction_and_dynamics`](../../FormalizingStuff/CaldeiraLeggettGravity/Reduction.lean) proves these two implications. The following results supply their inputs under more primitive, explicit conditions.

* [`Frame.homogeneous_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/HomogeneousReduction.lean) starts with a nonlinear density and a canonical chart before the parity exchange. It requires momentum frames covering the full homogeneous metric momentum space. It derives invertibility there from P9, solves the nonlinear velocity equation, transfers (26) through the rotation projector, and constructs a canonical parity chart.
* [`FourierStability.LocalModel.reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/LocalizedReduction.lean) starts with the localized volume limit and the analytic interface in [`LocalModel.Analysis`](../../FormalizingStuff/CaldeiraLeggettGravity/LocalizedVariation.lean). It uses one unprojected polynomial symbol and a static integral identity for real Schwartz fields. Almost everywhere, **every compatible chart** admits the reduction. This quantifier does not establish existence or measurable selection of the charts.
* [`FourierStability.LocalModel.physical_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/PhysicalFrame.lean) specializes the localized proof to `ADMJets`. It constructs momentum columns from a compatible projection, solves the auxiliary equations and proves the retained kinetic test. The input `Layout.Tests` concerns the raw spin representation, metric and bath embeddings, their symmetries and the signed canonical one-form. A single exceptional set works for all choices of sector dimensions at each wavevector. [`SpatialMomentum.LittleGroup.of_symbol`](../../FormalizingStuff/CaldeiraLeggettGravity/LittleGroup.lean) supplies the projection and its intertwining law from the rotation action at fixed wavevector and character idempotence.
* [`ADMField.localized`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMJetSymbol.lean) now instantiates the momentum, bath and full-field polynomial insertions in that physical reduction. It takes the two homogeneous spin-block tests, regulated rotation symmetry and the remaining analytic and layout conditions. This is a kernel-replayed and audited extension, not an unconditional field reduction.
* [`ADMField.reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMReduction.lean) applies `Frame.homogeneous_reduction` with the identity projector. `ADMField.covers` and `frame_pairing` verify the full canonical frame on the fixed-multiplier slice. `shifted_stability` transfers the regulated test on the original bath rays.
* [`ADMField.endpoint_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMDirichlet.lean) constructs the spin charts from the regulated tests. `BulkDecomposition` splits the quadratic integrand and commutes with the time derivative on differentiable histories. `Realized` specifies the pre-exchange chart image and pairing, with `Frame.Connected` for the exchanged frame.
* These sector reductions conclude [`Frame.Connected`](../../FormalizingStuff/CaldeiraLeggettGravity/HomogeneousReduction.lean). It contains the actual second derivative, transformation law, four parity zeros, symmetric blocks, fixed-geometry positivity, and one oscillator transformation for all phase points. The parity exchange has the endpoint term computed in [`Exchange.potential`](../../FormalizingStuff/CaldeiraLeggettGravity/Parity.lean). The subsequent transformation preserves the one-form exactly.
* [`Frame.Connected.dynamics`](../../FormalizingStuff/CaldeiraLeggettGravity/Transport.lean) constructs the Langevin law for existing projected solutions. `linearize` differentiates the Hamiltonian equation of a differentiable family in finite dimensions. `Solution.motion` uses the original linearized variational law and regularity of the projected trajectory to construct `MotionAt`, including integrability. The homogeneous linearized flow now supplies such trajectories.

The central remaining classical obligation is

$$
\mathcal H\overset{?}{\implies} B_1\land B_2\land B_3,
$$

with the inherited constraints and analytic conditions needed for dynamics and continuum reconstruction. The homogeneous proof still needs a physical justification of one translation route and admissible rotation and reversal tests. The fixed-endpoint argument for translations does not resolve the variable endpoint issue for those two symmetries. The localized milestone additionally requires the Schwartz-field Fourier and cell-limit interface and physical layout construction.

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

[Dependencies.md](Dependencies.md) tracks the exact inputs and open derivations, including the auxiliary metric momenta in Poisson gauge, the Fourier representative in (60) and the constraint labels in (137). Kernel checking does not establish the physical adequacy of the hypotheses.

## 3. Proof index

Use `import FormalizingStuff` and `open FormalizingStuff.CaldeiraLeggettGravity` on branch `formalize/2612.14761v2`. The root imports all gravity modules directly or transitively. See Section 4.

| Equations | Checked content | Lean modules |
| --- | --- | --- |
| (9), (25), (27)–(30) | Local constraint derivatives, stationary density and second variation | [ADM](../../FormalizingStuff/CaldeiraLeggettGravity/ADM.lean), [Variation](../../FormalizingStuff/CaldeiraLeggettGravity/Variation.lean) |
| (9)–(13), (16), (26), (35) | Concrete ADM variables, canonical density, homogeneous spatial jets and regulated action identities | [ADMFields](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFields.lean), [ADMCell](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCell.lean) |
| (35), (87), Appendix B, P9 | Pure momentum covariance and odd parity, canonical shear, concrete homogeneous kinetic identification | [ADMMomentum](../../FormalizingStuff/CaldeiraLeggettGravity/ADMMomentum.lean), [ADMIdentification](../../FormalizingStuff/CaldeiraLeggettGravity/ADMIdentification.lean) |
| (21)–(23), Appendix A | `spatialJet_average` for the homogeneous projection of every Cartesian Schwartz jet | [ADMSpatial](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSpatial.lean) |
| (54)–(60), Appendix C | Positive Jacobian, half-space coverage, paired matrix Parseval and `fixed_parseval` for the physical jet Hessian | [FourierMeasure](../../FormalizingStuff/CaldeiraLeggettGravity/FourierMeasure.lean), [PairedParseval](../../FormalizingStuff/CaldeiraLeggettGravity/PairedParseval.lean), [ADMFourier](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFourier.lean) |
| (54)–(57), (67)–(74), (87) | Concrete physical derivative symbols, range tests and localized reduction under remaining layout and analytic inputs | [ADMJetSymbol](../../FormalizingStuff/CaldeiraLeggettGravity/ADMJetSymbol.lean) |
| (24)–(26), (87)–(107), App. B | Canonical frame, parity, shifted stability and joint homogeneous reduction | [ADMBath](../../FormalizingStuff/CaldeiraLeggettGravity/ADMBath.lean), [ADMReduction](../../FormalizingStuff/CaldeiraLeggettGravity/ADMReduction.lean) |
| (41)–(42), (49)–(52) | Conditional multiplier elimination and scalar projection | [ADMConstraints](../../FormalizingStuff/CaldeiraLeggettGravity/ADMConstraints.lean), [ADMTranslations](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslations.lean), [ADMSpin](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSpin.lean) |
| (49)–(52), Appendix B | Tensor character projector, orthogonality, quadratic split and momentum frames | [TensorSpin](../../FormalizingStuff/CaldeiraLeggettGravity/TensorSpin.lean), [TensorProjector](../../FormalizingStuff/CaldeiraLeggettGravity/TensorProjector.lean), [ADMProjectors](../../FormalizingStuff/CaldeiraLeggettGravity/ADMProjectors.lean), [ADMSectors](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSectors.lean) |
| (87)–(107), Appendix B | Dual canonical coordinates, spin-adapted metric lifts and both spin reductions | [BathProjection](../../FormalizingStuff/CaldeiraLeggettGravity/BathProjection.lean), [ProjectedReduction](../../FormalizingStuff/CaldeiraLeggettGravity/ProjectedReduction.lean), [ADMSpinReduction](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSpinReduction.lean) |
| (9), (41)–(42), (52) | Fixed-endpoint action tests and unrestricted homogeneous reduction | [ADMUnrestricted](../../FormalizingStuff/CaldeiraLeggettGravity/ADMUnrestricted.lean), [ADMDirichlet](../../FormalizingStuff/CaldeiraLeggettGravity/ADMDirichlet.lean) |
| (9), (26), (35), (42), (111) | From homogeneous action tests to the projected law in both spin charts | [ADMConstantChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMConstantChart.lean), [ADMGramChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMGramChart.lean), [ADMEndpointLangevin](../../FormalizingStuff/CaldeiraLeggettGravity/ADMEndpointLangevin.lean), [ADMCellTests](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCellTests.lean) |
| (16), (21)–(23), (36)–(44), App. A | Centering, Schwartz bounds, flux decay, exhaustion and integrated jet splitting | [Cell](../../FormalizingStuff/CaldeiraLeggettGravity/Cell.lean), [Decay](../../FormalizingStuff/CaldeiraLeggettGravity/Decay.lean) |
| (46)–(52), (61)–(65), (89), App. B | Polarization, projector orthogonality consequences, symmetry averaging and point transformations | [Symmetry](../../FormalizingStuff/CaldeiraLeggettGravity/Symmetry.lean), [PointTransform](../../FormalizingStuff/CaldeiraLeggettGravity/PointTransform.lean) |
| (54)–(57), note 9, (C4)–(C11) | Real Fourier coordinates, paired products, localization and derivative symbols | [Fourier](../../FormalizingStuff/CaldeiraLeggettGravity/Fourier.lean) |
| (66)–(70), Table I | Trace, longitudinal and TT splitting, spin-2 scalar action and regularity of the eliminated momenta | [Longitudinal](../../FormalizingStuff/CaldeiraLeggettGravity/Longitudinal.lean), [SpinTwo](../../FormalizingStuff/CaldeiraLeggettGravity/SpinTwo.lean) |
| (9), (35), (87), P9 | Static cell action, kinetic covariance, Cartesian coordinates and transport of the two homogeneous P9 tests | [RegulatedAction](../../FormalizingStuff/CaldeiraLeggettGravity/RegulatedAction.lean), [KineticCovariance](../../FormalizingStuff/CaldeiraLeggettGravity/KineticCovariance.lean), [TensorCoordinates](../../FormalizingStuff/CaldeiraLeggettGravity/TensorCoordinates.lean), [HomogeneousKinetic](../../FormalizingStuff/CaldeiraLeggettGravity/HomogeneousKinetic.lean) |
| (54)–(57), (67), note 11 | Paired zero mode, full determinant and longitudinal pullback in the ADM Hessian | [ZeroFrequency](../../FormalizingStuff/CaldeiraLeggettGravity/ZeroFrequency.lean), [PairedADM](../../FormalizingStuff/CaldeiraLeggettGravity/PairedADM.lean) |
| (66)–(74), App. B | Little-group character projection and retained trace and TT momentum coordinates | [LittleGroup](../../FormalizingStuff/CaldeiraLeggettGravity/LittleGroup.lean), [RetainedMomentum](../../FormalizingStuff/CaldeiraLeggettGravity/RetainedMomentum.lean) |
| (87)–(100) | Symmetries of elimination, retained kinetic test and reduction for constructed stationary frames | [StationaryFrame](../../FormalizingStuff/CaldeiraLeggettGravity/StationaryFrame.lean), [StationaryChart](../../FormalizingStuff/CaldeiraLeggettGravity/StationaryChart.lean), [PhysicalFrame](../../FormalizingStuff/CaldeiraLeggettGravity/PhysicalFrame.lean) |
| (76)–(82), Table II, (113)–(114), (118)–(120) | Trace split, Legendre transform and matched vacuum coefficients | [Vacuum](../../FormalizingStuff/CaldeiraLeggettGravity/Vacuum.lean) |
| (26), (87)–(92), Appendix B | Constructed Hessian, signed one-form from affine histories, canonical exchange | [Hessian](../../FormalizingStuff/CaldeiraLeggettGravity/Hessian.lean), [ActionSymmetry](../../FormalizingStuff/CaldeiraLeggettGravity/ActionSymmetry.lean), [Parity](../../FormalizingStuff/CaldeiraLeggettGravity/Parity.lean) |
| (24)–(26), (98)–(100) | Nonlinear velocity equation and homogeneous transfer | [FixedGeometry](../../FormalizingStuff/CaldeiraLeggettGravity/FixedGeometry.lean), [SpinStability](../../FormalizingStuff/CaldeiraLeggettGravity/SpinStability.lean), [HomogeneousReduction](../../FormalizingStuff/CaldeiraLeggettGravity/HomogeneousReduction.lean) |
| (54)–(60), (88), note 11 | Real Schwartz realization, localization and polynomial momentum lift | [RealPackets](../../FormalizingStuff/CaldeiraLeggettGravity/RealPackets.lean), [StaticPackets](../../FormalizingStuff/CaldeiraLeggettGravity/StaticPackets.lean), [JetSymbol](../../FormalizingStuff/CaldeiraLeggettGravity/JetSymbol.lean), [Packets](../../FormalizingStuff/CaldeiraLeggettGravity/Packets.lean) |
| (26), (67)–(74), (87)–(100) | Auxiliary velocity equations, generic regularity and localized transfer | [Auxiliary](../../FormalizingStuff/CaldeiraLeggettGravity/Auxiliary.lean), [GaugeRegularity](../../FormalizingStuff/CaldeiraLeggettGravity/GaugeRegularity.lean), [LocalizedVariation](../../FormalizingStuff/CaldeiraLeggettGravity/LocalizedVariation.lean), [LocalizedReduction](../../FormalizingStuff/CaldeiraLeggettGravity/LocalizedReduction.lean) |
| (87), (90)–(100) | Parity restrictions, canonical shift and reduced bath positivity | [Sector](../../FormalizingStuff/CaldeiraLeggettGravity/Sector.lean), [Canonical](../../FormalizingStuff/CaldeiraLeggettGravity/Canonical.lean) |
| (26), (99)–(105), note 11 | Rational-symbol positivity and reduction from packet stability | [Stability](../../FormalizingStuff/CaldeiraLeggettGravity/Stability.lean), [Polynomial](../../FormalizingStuff/CaldeiraLeggettGravity/Polynomial.lean) |
| (101)–(107) | Positive frequencies, oscillator normalization and effective potential | [Modes](../../FormalizingStuff/CaldeiraLeggettGravity/Modes.lean), [Hamiltonian](../../FormalizingStuff/CaldeiraLeggettGravity/Hamiltonian.lean) |
| (108)–(109), App. D | Matching and homogeneous cancellation from static covariance | [Homogeneous](../../FormalizingStuff/CaldeiraLeggettGravity/Homogeneous.lean), [Stretch](../../FormalizingStuff/CaldeiraLeggettGravity/Stretch.lean) |
| (110)–(112) | Hamiltonian equations, oscillator elimination and memory terms | [Dynamics](../../FormalizingStuff/CaldeiraLeggettGravity/Dynamics.lean), [Langevin](../../FormalizingStuff/CaldeiraLeggettGravity/Langevin.lean), [Reduction](../../FormalizingStuff/CaldeiraLeggettGravity/Reduction.lean), [Transport](../../FormalizingStuff/CaldeiraLeggettGravity/Transport.lean) |
| (115)–(120) | Weak Fourier inversion, Schwartz convolution and vacuum distributional operators | [Position](../../FormalizingStuff/CaldeiraLeggettGravity/Position.lean) |
| (131)–(138) | Dirac identities, quadratic commutators, Weyl generators and constraint characters | [Dirac](../../FormalizingStuff/CaldeiraLeggettGravity/Dirac.lean), [Weyl](../../FormalizingStuff/CaldeiraLeggettGravity/Weyl.lean) |
| (139)–(143) | Weak operator bath elimination and ordered force correlations | [QuantumGLE](../../FormalizingStuff/CaldeiraLeggettGravity/QuantumGLE.lean), [Thermal](../../FormalizingStuff/CaldeiraLeggettGravity/Thermal.lean) |
| (147)–(149) | Strong convergence on a fixed vector and Lévy weak convergence | [Volume](../../FormalizingStuff/CaldeiraLeggettGravity/Volume.lean) |

## 4. Verification

Lean and Mathlib are pinned to 4.36.0. The fixed-cylinder build passed all 6,924 jobs. [Audit.lean](Audit.lean) checked 2,629 declarations in 108 gravity modules, both parameter comparisons and the direct inputs and conclusion of the new theorem. Kernel replay passed for all eleven changed gravity modules and the root import.

At `1a85037` the build passed all 6,876 jobs and the audit checked 2,215 declarations in 86 gravity modules. Kernel replay passed for the eight changed gravity modules and the updated root. [Audit.lean](Audit.lean) also checks that all 49 parameters, instance arguments and hypotheses of `endpoint_langevin` match `endpoint_reduction`.

At `af17433`, Lean compiled `ADMSpatial`, `FourierMeasure`, `PairedParseval`, `ADMFourier` and the updated root. All five passed `LeanChecker.replayFromImports`. The project audit passed for 1,930 declarations in 77 gravity modules. The gravity source scan found no placeholders or custom axioms. Earlier checkpoints are recorded below.

| Check | Previous snapshot `c67f8c1` | Earlier snapshot `8b342e0` |
| --- | --- | --- |
| Gravity source modules | 64 | 73 |
| Gravity source lines | 8,350 | 10,154 |
| Lake build | Passed (6,830 jobs) | Passed (6,848 jobs) |
| Kernel replay | Passed (66 modules) | Passed (75 modules across two stages) |
| Transitive axiom audit | Passed (1,629 declarations) | Passed (1,851 declarations) |
| Gravity source scan for `sorry`, `admit`, `axiom` | No matches | No matches |

The first replay covered `Basic`, 71 gravity modules and the root at `b88bff0`. After adding `ADMUnrestricted` and `ADMDirichlet`, the full build and audit passed again. Both additions and the updated root passed `LeanChecker.replayFromImports`. All other Lean sources were unchanged between the two runs.

Run the checks from the repository root with the pinned toolchain. If compiled dependencies are missing, obtain the cache first with `lake exe cache get`.

```sh
lake build && \
  lake env sh papers/2612.14761/replay.sh && \
  lake env lean papers/2612.14761/Audit.lean

git grep -nE '\b(sorry|admit|axiom)\b' -- FormalizingStuff/CaldeiraLeggettGravity/
```

[Audit.lean](Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms of the audited gravity declarations. The source scan returned no matches (Git grep exits with status 1 when no matches are found). Kernel replay and axiom auditing check proofs, not whether the formal hypotheses faithfully capture every physical premise.

The roadmap remains at 60% with all five end-to-end implications open. The joint and separate homogeneous reductions remain conditional on the physical tests listed above.

## 5. Separate extension on thermal fluctuations

The [preprint](../critical-isotropic-fluctuations/preprint.pdf) starts from the isotropic scalar equation (113) and studies its time and volume limits. [Fluctuations.lean](../../FormalizingStuff/CaldeiraLeggettGravity/Fluctuations.lean) checks the deterministic covariance and comparison steps listed in Section 8 of the [manuscript](../critical-isotropic-fluctuations/preprint.tex). This extension is outside the original paper's proof target.
