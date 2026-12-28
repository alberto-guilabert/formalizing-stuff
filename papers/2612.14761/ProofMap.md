# Full technical proof map

[Overview](README.md#proof-dependency-map) · [Homogeneous](README.md#homogeneous-reduction) · [Localized](README.md#localized-reduction) · [Quantum](README.md#quantum-reduction) · [Proof ledger](Dependencies.md)

This is the original dependency graph for [arXiv:2612.14761v2](https://arxiv.org/abs/2612.14761v2). It includes intermediate tests and the joint homogeneous reduction at fixed lapse and shift. The [proof index](README.md#3-proof-index) links the paper's equations to Lean files.

In this graph, amber also covers targets with [checked conditional results](README.md#other-checked-conditional-results) whose application to the field theory remains open.

```mermaid
flowchart TD
    H["Original hypotheses: H_P and H_M (P1–P9, M1–M9)"]
    A["Local ADM second variation (30) and Hessian blocks (87)"]
    J["Concrete ADM variables, spatial jets and canonical density"]
    C0["Regulated homogeneous action: volume and divergence identities"]
    SY["Physical inputs: exact affine action symmetry, metric law, multiplier law and background invariance"]
    M0["Pure metric momentum covariance and odd parity; shear preserves pure momentum"]
    P9T["Two homogeneous spin-block P9 tests"]
    RI["Concrete polynomial ADM jet symbols and RotationData"]
    BT["Canonical bath complement and its time-reversal involution"]
    HI["Even metric lifts and dual canonical bath charts on both spin ranges"]
    HS["Fixed-endpoint stationarity and normalized translation test"]
    GP["Local action on ADM histories and fixed-cylinder equivalence"]
    HT["Stationarity and covariance of the field equations at the background"]
    HGn["Homogeneous flow and weak generator on compact tests"]
    HM["Canonical background equation and lapse and shift cancellation"]
    HP["P6 momentum variation and P8 on unshifted bath rays"]
    HJ["Joint homogeneous canonical reduction at fixed lapse and shift"]
    HG["Continuous group action covering SO(3) with normalized invariant measure"]
    HA["Scalar and tensor projectors, residual decoupling and momentum frames"]
    HU["Unrestricted homogeneous integrand and projected time derivatives"]
    LI["Remaining localized inputs: field analysis, P8, static symmetry, metric and canonical bath layout tests"]
    Z["Both real copies at zero, SO(3) covariance and spin-2 injectivity"]
    FK["Full momentum determinant polynomial is nonzero"]
    AR["Longitudinal auxiliary block invertible a.e."]
    PI["Little-group action on jets and character idempotence"]
    PR["Projected trace and TT coordinates, span and independence"]
    SC["Stationary chart with retained kinetic test and reversal"]
    HC["Separate scalar and tensor reductions on the canonical slice"]
    LC["Localized reduction for all tested layouts, a.e."]
    B["B1–B3 in the supplied sector: quadratic Hamiltonian, parity and fixed-geometry stability"]
    C["Canonical Caldeira–Leggett Hamiltonian (105–107)"]
    D["B4: projected Hamiltonian solution and canonical two-form"]
    L["Classical generalized Langevin equation (111–112)"]
    M["Vacuum matching and homogeneous cancellation (108–109)"]
    F["Weak continuum reconstruction (115–120)"]
    Q["Reduced quantization and finite-bath quantum GLE (131–140)"]
    T["Thermal force correlations (143)"]
    V["Infinite-volume measurement limit (149)"]

    H -.->|Identify physical densities and general boundary limits| A
    H -.->|Instantiate the physical field model| J
    J --> C0
    H -.->|Justify exact regulated symmetry and field laws| SY
    C0 --> M0
    SY --> M0
    M0 --> RI
    J --> RI
    H -.->|Identify original corrected spin kinetic blocks| P9T
    SY -->|Signed one-form and involution inputs| BT
    M0 --> HA
    H -.->|Justify P2 pullback and P6 pulse| HS
    HS -->|trial_derivative and dirichlet_constraints| HM
    H -.->|Verify canonical lift and geometric density for P2 and P4| GP
    GP -->|cylinder_translation and field_translation with P6| HT
    HT -->|rigid_generator_of_covariance| HGn
    HGn -->|momentum_of_rigid_generator| HM
    C0 --> HM
    H -.->|Identify physical variations| HP
    H -.->|Instantiate rotations| HG
    HG --> HA
    SY -->|split_spins and spinFrames| HA
    BT -->|frame_pairing and covers| HJ
    RI --> HJ
    P9T --> HJ
    HP -->|shifted_stability| HJ
    HJ -->|ADMField.reduction| B
    HM --> HU
    HA -->|bulk_decomposition| HU
    HA -->|projected_lift and BathProjection| HI
    BT --> HI
    SY -->|Commuting reversal| HI
    A --> HI
    H -.->|Derive analytic interface and admissible variations| LI
    H -.->|Identify the action and characters| PI
    RI --> Z
    P9T -->|Spin-2 test| Z
    Z -->|With trace test| FK
    P9T -->|Trace test| FK
    Z -->|regular_of_covariance and chart_auxiliaryK| AR
    PI -->|LittleGroup.of_symbol| PR
    FK -->|Injective momentum insertion a.e.| PR
    PR -->|Layout.Tests.raw| SC
    AR -->|Stationary elimination| SC
    FK -->|Spin.retained| SC
    LI -->|Canonical tests and static invariance| SC
    HI -->|spin_reduction| HC
    P9T -->|spinFrames_P9| HC
    HP -->|lift_stability| HC
    HC --> HR["Both homogeneous CL charts with unrestricted bulk decomposition"]
    HM -->|P6 from canonical stationarity| HR
    HU -->|endpoint_reduction| HR
    HR -->|BulkDecomposition.first| HZ["Four linearized constraint derivatives vanish"]
    HR -->|Realizes.gram and metric_readout| HY["Gram and dual metric readouts"]
    HZ --> HL["Both homogeneous projected equations (111)"]
    HY -->|endpoint_langevin| HL
    HZ -->|ambient_exists| AM["Global homogeneous linearized motion"]
    AM -->|Projection modulo null directions| HL
    HL --> L
    SC --> LC
    RI -->|ADMField.localized| LC
    LI -->|Fixed-velocity positivity| LC
    HR --> B
    HC --> B
    LC --> B
    B -->|P9| C
    C -->|With B4| L
    H -.->|Derive localized solutions and constraints| D
    D -->|Frame.Connected.dynamics with CL reduction| L
    C -.->|A1 and static covariance| M
    L -.->|Smeared equation and integrability| F
    C -.->|A2, constraint inverse and operator domains| Q
    Q -.->|A3 and oscillator moments| T
    Q -.->|A4 and spectral-law hypotheses| V

    classDef checked stroke:#2da44e,stroke-width:2px;
    classDef pending stroke:#bf8700,stroke-width:2px,stroke-dasharray:5 3;
    class A,Z,FK,AR,PR,SC,HC,LC,B,C,L,J,C0,M0,RI,BT,HM,HJ,HA,HI,HU,HR,HZ,HY,HL,HT,HGn,AM checked;
    class H,SY,P9T,HS,HP,HG,GP,LI,PI,D,M,F,Q,T,V pending;
```

**Legend.** Green marks conditional results in the audited snapshot. Amber marks unresolved inputs or downstream links. Solid arrows show verified implications with the indicated inputs. Dashed arrows mark open derivations or additional premises. Read incoming prerequisites together. The spin-2 test enters the longitudinal proof through the common zero mode. The full determinant additionally uses the trace test. The retained kinetic matrix is tested after stationary elimination. Measurable selection of frames remains open.
