# Assumptions and outstanding proofs for arXiv:2612.14761v2

[Version 2](https://arxiv.org/pdf/2612.14761v2) is the reference. The
[proof index](README.md#3-proof-index) identifies what Lean checks. This ledger records
what would still be needed for a theorem beginning with (9). No physical
postulate is installed as a Lean axiom.

[Overview](README.md#proof-dependency-map) · [Homogeneous](README.md#homogeneous-reduction) · [Localized](README.md#localized-reduction) · [Quantum](README.md#quantum-reduction) · [Full technical map](ProofMap.md)

## Resume here — homogeneous reduction

**Current theorem.** [`ADMField.homogeneous_of_fixed_cylinder`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFixedCylinder.lean)
proves [`HomogeneousLaws`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMHomogeneousTheorem.lean)
for the linear representation in §IV.A. This includes the weak generator
at (13), both the values and the first variations of all four constraints,
fixed-geometry branches and stationarity, the unrestricted quadratic
split, linearized motion from every initial perturbation, and equation
(111) in both spin sectors for every such motion. The endpoint charts
continue to give the same metric in Gram and dual coordinates.

The statement is conditional on the physical interpretations below.
The paper describes a class of theories. It supplies neither an explicit
map from general bosonic fields to canonical histories nor a proof that
this map commutes with the required changes of coordinates.

**Input audit for the fixed-cylinder theorem**

| Paper | Formal input and derivation |
| --- | --- |
| P1, P4, P5, M1–M3 | A finite bath index, the ADM one-form and finite spatial jets of (9), twice continuously differentiable constraint densities, $a<b$, and a local flux in volume-divergence form. Only two derivatives are used. The divergence vanishes on spatial constants. |
| P2, P4, M4 | `GeometricInvariance` transports the action and its spacetime region together. `RigidDensity` specifies spatial covariance of the geometric density. `CylinderADM` identifies that integral with (9) on the **fixed unit cylinder** up to a common function of endpoint data. The local action on canonical histories is explicit in `SliceAction`. See the compatibility conditions below. |
| P3, P6, M9 | `FieldSymmetries` implements (33), the tensor laws and the commuting involution. The background is fixed and (35) is applied to smooth homogeneous histories. [ADMRotations](../../FormalizingStuff/CaldeiraLeggettGravity/ADMRotations.lean) proves compactness of the actual SO(3), normalizes its Haar measure and proves inversion invariance. [ADMPaperSymmetries](../../FormalizingStuff/CaldeiraLeggettGravity/ADMPaperSymmetries.lean) derives the affine tests and zero-multiplier preservation. |
| P6, P7 | `FieldEquations` expresses the pointwise bulk equations at (13). Their equivalence with smooth homogeneous fixed-endpoint stationarity is proved. Criticality implies P7 along every regular branch in every positive cell. |
| P8, P9 | [ADMStabilityTests](../../FormalizingStuff/CaldeiraLeggettGravity/ADMStabilityTests.lean) uses the regulated energy (12). `StableRays` needs (26) along one regular zero-velocity branch per nonzero environmental ray. `branch_independence` proves that every such branch has the same normalized second derivative. `CorrectedKinetic` reads each symmetric matrix in (87) on pure momentum rays, allowing a change of basis. Polarization transfers invertibility to the two spin blocks. `physical_branch` proves existence separately from P8 using P9 on the full momentum space. |
| M5–M8 | The theorem concerns the homogeneous linearized system. [ADMAmbientFlow](../../FormalizingStuff/CaldeiraLeggettGravity/ADMAmbientFlow.lean) inverts the canonical pairing after (42) and exponentiates the resulting operator, keeping the initial multipliers constant. Only cell volume is needed on this route. No asymptotics of localized remainders or construction of nonlinear solution families is used. |

**How the translation step works**

1. [ADMFirstVariation](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFirstVariation.lean)
   subtracts the total derivative of the kinetic pairing before taking
   the parameter derivative. The endpoint term is constant along the
   family. Compactly supported time tests and continuity recover the
   pointwise equations, including the multiplier constraints.
2. [ADMDiffeomorphism](../../FormalizingStuff/CaldeiraLeggettGravity/ADMDiffeomorphism.lean)
   restricts a foliation-preserving spacetime action to translations.
   Composition and the rigid spatial law preserve homogeneity. The
   inverse displacement cancels the transformation on arbitrary histories.
3. [ADMFixedCylinder](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFixedCylinder.lean)
   proves the geometric density spatially constant on these histories.
   Every translated slice of the cylinder has its original volume.
   Thus the ADM comparison is needed only on the fixed unit cylinder.
   Endpoint terms cancel and volume scaling gives relative invariance.
4. [ADMActionCovariance](../../FormalizingStuff/CaldeiraLeggettGravity/ADMActionCovariance.lean)
   pulls back each smooth variation by the inverse transformation.
   Stationarity transfers, so the translated field equations follow.
   The short-translation proof below now applies without assuming
   `TranslationCovariance` or the generator identity.
5. [ADMGeometricAction](../../FormalizingStuff/CaldeiraLeggettGravity/ADMGeometricAction.lean)
   gives a separate route when the comparison is known on moving
   cylinders with a lateral flux. The M8 area bound makes a uniformly
   bounded flux density negligible after division by volume.

**Verified endpoint.** [`ADMField.endpoint_langevin`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMEndpointLangevin.lean)
starts from exactly the hypotheses of [`ADMField.endpoint_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMDirichlet.lean).
It retains the bulk split, derives all four linearized constraints and gives
`SpinLangevin` for the scalar and tensor projectors. For each projector the
result includes existence of an endpoint chart and equation (111) in every
such exchanged chart for every existing `AmbientMotion`. The full implication
from the field hypotheses remains open.

**Field-equation route.** [`ADMField.langevin_of_translation_covariance`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationLangevin.lean)
starts from the pointwise equations at (13) and an explicit local action
of translations preserving that solution's equations. It proves full
homogeneous criticality and the four background constraint values as well
as the split, the four first variations and both projected laws. The
rotation, reversal, P8, P9 and ambient-motion conditions are unchanged.

**What Lean now supplies**

* [TensorSpin](../../FormalizingStuff/CaldeiraLeggettGravity/TensorSpin.lean)
  and [TensorProjector](../../FormalizingStuff/CaldeiraLeggettGravity/TensorProjector.lean)
  use the five trace-free coordinates of the P9 test. Averaging rank-one
  maps gives intertwiners. The scalar-action lemma and a trace calculation
  fix the factor five in the real character. No invertibility of the
  averaged map or classification of bath representations is assumed.
* [ADMProjectors](../../FormalizingStuff/CaldeiraLeggettGravity/ADMProjectors.lean)
  and [ADMSectors](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSectors.lean)
  prove idempotence, mutual annihilation, the projected metric and pure
  momentum laws, and commutation with time derivatives. `split_spins`
  splits both terms of the quadratic integrand. The residual is killed by
  both projections and has zero metric variation. Its other spins need no
  individual classification. `spinFrames_P9` identifies the two determinants.
* [ProjectedReduction](../../FormalizingStuff/CaldeiraLeggettGravity/ProjectedReduction.lean)
  keeps the diagonal blocks of the even metric lift relative to a spin
  projection and its complement. [BathProjection](../../FormalizingStuff/CaldeiraLeggettGravity/BathProjection.lean)
  derives the transpose impulse projection from the one-form, takes a basis
  of the position range and constructs its dual. `lift_stability` transfers
  the unshifted P8 test via the linear correction to the momentum branch.
  [`spin_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSpinReduction.lean)
  applies `Frame.homogeneous_reduction` separately to both charts.
  [`ADMField.reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMReduction.lean)
  remains available for the whole fixed-multiplier system.
* [`unrestricted_reduction`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMUnrestricted.lean)
  combines this result with the static canonical equation and either the
  translation generator identity or the static unit-shift test. The newer
  `endpoint_reduction` derives the canonical equation and the generator
  identity at the homogeneous background using the two action tests below.
  It proves the split pointwise in variations and velocities, including
  the derivative identities for differentiable histories.
* [ADMConstantChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMConstantChart.lean)
  restricts the jets to constant fields. The canonical construction in
  [SpinFrame](../../FormalizingStuff/CaldeiraLeggettGravity/SpinFrame.lean)
  now also accepts the four constraint derivatives, affine symmetries and
  homogeneous stability. Its momentum rest equation follows because the
  momentum insertions have zero lapse and shift.
* [ADMGramChart](../../FormalizingStuff/CaldeiraLeggettGravity/ADMGramChart.lean)
  uses kinetic invertibility to prove the Gram matrix $D=j^\mathsf{T}j$
  invertible. Its metric readout satisfies $j h=\mathrm{metric}(Py)$ and
  $D h=h_{\mathrm{dual}}$. [ProjectedDynamics](../../FormalizingStuff/CaldeiraLeggettGravity/ProjectedDynamics.lean)
  proves the projected equation with this pairing and the realization's
  own exchanged frame. The proof covers projected canonical jets and
  removes the remaining pure multipliers as null directions.
* [ADMCellTests](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCellTests.lean)
  gives a sufficient alternative via `langevin_of_cell_tests`. It identifies
  the two regulated actions, restricts the normalized symmetry tests to
  affine paths, obtains the pulse test from full Dirichlet stationarity
  and transfers P8 from energies integrated over the cells. This stronger
  stationarity hypothesis also supplies the background constraint values.

**Translation checkpoint for (42)**

[`langevin_of_background`](../../FormalizingStuff/CaldeiraLeggettGravity/ADMEndpointLangevin.lean)
uses the canonical equations at (13) and either of two physical inputs.
Both routes give the same scalar and tensor laws as `endpoint_langevin`
without comparing the actions of nearby time-dependent histories.

* [ADMRigidGenerator](../../FormalizingStuff/CaldeiraLeggettGravity/ADMRigidGenerator.lean)
  formulates the generator claim cited in §IV.B, reference [48], at
  the background on compactly supported canonical tests.
  [ADMCharge](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCharge.lean)
  subtracts the background density inside the spatial integral, proves
  integrability and differentiates it on Schwartz variations. A normalized
  bump realizes any prescribed canonical integral. The resulting
  zero-order momentum row follows from the generator identity.
* [ADMTranslationGeometry](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationGeometry.lean)
  differentiates $(t,y)\mapsto(t,y+z(t)e_k)$ and pulls back the ADM metric.
  With nonnegative lapse and invertible spatial metric the shift increment
  is uniquely $+z'(t)e_k$. [ADMTranslatedBackground](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslatedBackground.lean)
  compares the canonical equations for the original solution and three
  translated backgrounds. This route assumes solution covariance on those
  histories, zero pulled-back gravitational momentum and unchanged
  environmental canonical values. The metric alone cannot fix those data.

**Deriving the weak generator at (13).** The following alternative to
assuming `RigidGenerator` uses a family of translations supported in
the interior of the time interval. It does not prescribe the gravitational
momentum or bath during the moving part of a translation.

1. [ADMFieldEquations](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFieldEquations.lean)
   defines the pointwise equations using the spatial Euler derivative of
   the complete Hamiltonian density, including the multipliers. On constant
   spatial slices all positive-order terms vanish. At the static solution,
   testing all directions also gives $H_i(\Psi_0)=0$ for every $i$.
2. [ADMTranslationOrbit](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationOrbit.lean)
   uses composition with rigid translations to show the image is spatially
   constant. Locality and rigid spatial pullback recover the original data
   wherever the displacement is locally constant. The spacetime metric
   pullback on the nonnegative lapse branch fixes the lapse and shift.
3. [ADMCanonicalFlow](../../FormalizingStuff/CaldeiraLeggettGravity/ADMCanonicalFlow.lean)
   pairs the canonical data with the antisymmetric part of the kinetic
   form. The paired state satisfies $m'=A(m)+z'(t)G_k(m)$ with continuous
   fields, $A(m_0)=0$, and $G_k(m_0)$ the momentum row tested against
   arbitrary directions.
4. [LocalControl](../../FormalizingStuff/CaldeiraLeggettGravity/LocalControl.lean)
   takes $z(t)=h\psi((t-c)/h)$, where the smooth bump is zero near zero
   and one near one. At $c$ and $c+h$ the canonical state is $m_0$, even
   though the displacements differ by $h$. If $R=\|G_k(m_0)\|>0$,
   [ShortLoop](../../FormalizingStuff/CaldeiraLeggettGravity/ShortLoop.lean)
   bounds the error relative to $m_0+h\psi(s)G_k(m_0)$ by $hRs/2$
   for $0\le s\le1$ and small $h>0$. At $s=1$ the error is $hR$,
   a contradiction. No regularity of the solutions as a function of $h$ is assumed.
5. [ADMLocalTranslations](../../FormalizingStuff/CaldeiraLeggettGravity/ADMLocalTranslations.lean)
   concludes the three momentum rows and the weak generator identity
   on compact tests. [ADMTranslationLangevin](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationLangevin.lean)
   applies `langevin_of_background` without comparing translated actions.

The new route trades the prescribed canonical lift on three moving
histories for solution covariance on **all smooth displacements in one
coordinate direction at a time with support inside the interval**.
The metric pullback alone gives no such covariance. This proves the
generator identity at the background only.

**Finite action comparison.** [ADMTranslationAction](../../FormalizingStuff/CaldeiraLeggettGravity/ADMTranslationAction.lean)
separates the two statements for the pulse $z(t)=((t-a)(b-t))^2$.

* `translated_first_variation` uses `RigidGenerator H x` only at the base
  point. The translated and original actions have equal derivatives at
  amplitude zero in every cell.
* `translated_action_eq` additionally requires $H_k(\Psi_0)=0$ for the
  chosen momentum component and the rigid generator identity throughout
  a neighbourhood of constant configurations. The former is a background
  constraint of (9), now supplied by `critical_of_field_equations` or by
  full stationarity in `langevin_of_cell_tests`. The latter is **extra
  local information**.
  `momentum_locally_constant` then fixes the momentum density along each
  canonical ray. Boundedness of $z'$ gives one amplitude neighbourhood
  for the whole time interval and every cell. The kinetic terms agree
  by `trial_theta`, and the shift contribution vanishes. Thus the finite
  actions agree exactly for the specified `translateHistory` and the
  volume-normalized difference in `pull` is identically zero there.

The finite result does not infer a neighbourhood identity from the
generator at a single point. Applying it to a physical theory requires
justifying that neighbourhood identity and the lift of the time-dependent
translation to the other canonical fields on the trial histories. Neither
is needed for the rigid-generator route to `langevin_of_background`.

**Checkpoint verification.** The full build passed 6,924 jobs. The audit
checked 2,629 declarations in 108 gravity modules, matched all 49 endpoint
parameters and all 47 shared background parameters, and checked that
the fixed-cylinder theorem has no direct inputs of the intermediate
translation results, spin blocks, projected laws or ambient motions.
Kernel replay passed for the eleven changed gravity modules and root.

**Compatibility conditions and remaining work**

1. The main open point in P2/P4 is the action of spacetime coordinate
   changes on the chosen ADM histories. `SliceAction` assumes composition,
   ordinary rigid translation of the fields, locality under equality
   of diffeomorphism germs, preservation of smooth families at the
   spatial origin, and the geometric metric law on constant states
   with nonnegative lapse. These laws need justification for the
   physical canonical variables. In particular P1 about the density
   alone does not establish locality of the canonical lift. The theorem
   uses a global action and smooth extensions in time. A formulation
   defined only on a local chart may need a corresponding restriction.
2. Identify the geometric action as the integral of a rigidly covariant
   density on these histories. Verify its P2 transformation law for
   changes fixing the time endpoints and the ADM identity on smooth
   homogeneous histories on the unit cylinder. The latter is an
   **off-shell** identification, up to temporal endpoint terms. An
   equivalence only on solutions does not supply this hypothesis.
   An alternative is the moving-region comparison with controlled lateral
   flux. Neither comparison is inferred from the metric alone.
3. For the linear M9 case, (35) is used across **varying endpoint data**
   for rotations and reversal. A symmetry only up to endpoint terms on
   one Dirichlet class still leaves a gap. The alternative nonlinear
   representation in Appendix B.2 is outside this theorem.
4. For a particular theory, identify the admissible fixed-geometry rays
   and the corrected matrices with the energy of (12) in the chosen
   canonical variables. Positivity and kinetic invertibility themselves
   are the physical hypotheses P8 and P9. The homogeneous linear flow
   does not establish nonlinear integrability of every perturbation or
   the general homogeneous/localized limit of (28)–(40).

## Physical and mathematical inputs

* **Model and background, (9)–(15), (24)–(26).** The physical model is local,
  diffeomorphism invariant and invariant under time reversal. It admits a
  canonical ADM action with finitely many unconstrained bosonic pairs per
  point, smooth finite-order constraint densities, spatial divergence terms
  and fixed temporal endpoints. The background is a static Minkowski
  solution invariant under the stated symmetries. The environment is
  stationary and strictly stable at fixed geometry. Fixed geometry fixes
  metric velocity, so the original canonical momentum can change.
* **Regularity, (16)–(23).** The intended perturbations and the indicated
  scalar, vector and tensor components are smooth in compact time with
  Schwartz localized parts, including the required higher variations.
  The cell family exhausts space, has volume V and the prescribed inner
  radius and area bounds. The proofs in `Cell` apply to individual components
  and continuous Schwartz families. For `integrated_split`, the product
  family must also be continuous in Schwartz space, and the error measurable.
  These are explicit analytic obligations for the field implementation.
* **Symmetry.** The homogeneous scalar and tensor projectors are derived
  under the group and continuity assumptions above. General real
  isotypic decomposition, helicity classification and orthonormal
  polarization frames remain inputs for the localized analysis.
  `no_mixing` requires the other component to have zero projection.
  The bilinear form may be degenerate.
* **Sector dynamics.** The finite theorem takes symmetric matrices,
  parity and stability. The upstream theorems below compute the matrices
  and discharge these conditions for the two constructed homogeneous frames
  and for localized frames constructed from the tests below. P9 permits an
  indefinite kinetic form. Vacuum matching (108) remains a prescription.
  The cancellation in (109) uses static covariance separately.
* **Dynamics of solutions.** `Solution.motion` constructs `MotionAt` from
  the linearized Hamiltonian variational equation in the ambient space,
  the canonical two-form in the chart, and time derivatives through
  second order for the metric and first order for the other coordinates.
  An open neighbourhood of the observation time is used. Endpoints without
  extensions would require one-sided derivatives.
* **Quantization.** `Dirac.Data` requires a second-class constraint family
  with an invertible bracket between the chosen spaces of constraint tests
  and loads. `exchange_generators` assumes the two Weyl lines preserve a
  common pre-Hilbert domain with differentiable orbits and a skew generator
  on that domain. `Volume` uses strong continuity on a fixed vector and
  the characteristic-function interpretation of the spectral measures.
  The volume limit holds for fixed states, times and observables.

## Which implications have been checked

The two routes below construct `Frame.Connected`. Neither route supplies
a formal model of all P and M hypotheses. Their inputs are proof
obligations for the ADM field theory.

### Homogeneous sector

1. `ADM` gives the four smooth constraint densities, multiplier
   projections and canonical jet map. `ADM.quadratic` derives the
   pointwise integrand (30) on straight variations. `Variation.along`
   retains the first derivative times acceleration for curved families.
   `ADM.stationarity` derives (25) for the volume-scaled homogeneous
   density at zero metric velocity from P7, the background equation and
   momentum invertibility.
2. `AffineSymmetry.signed` uses (35) restricted to affine canonical
   histories on an interval of positive length. Subtracting paths with
   the same velocity removes the term depending on time. This requires
   exact action invariance across different endpoint data. Invariance
   only modulo endpoint terms would not give the signed one-form law.
   `Frame.time_point` permits four unknown bath submatrices and
   derives the point involution once the bath subspace is preserved.
   `Exchange.exists_of_involution` uses an invariant inner product
   to implement (90) without assuming orthogonality of the coordinates.
3. `MomentumFrames.full` uses the character projections and P9 on
   each covering frame. `Variation.solve_velocity` applies the inverse
   function theorem on the **full** finite momentum space.
   `Variation.fixed_second` computes the constrained derivative from
   a critical tangent. `Frame.spin_stable` tests that tangent against
   all momentum directions by self-adjointness of the projection.
4. `Frame.homogeneous_reduction` combines these results. The concrete
   `endpoint_reduction` above supplies its two homogeneous frames. The
   interpretation of (26) tests the normalized energy of every local
   $C^1$ fixed-velocity branch through the background, using $H_V=V H$.
   Establish this identification for the regulated action and its
   admissible paths. The theorem constructs a branch, so the positivity
   condition cannot hold vacuously by lack of paths.

### Kinetic tests shared by the two sectors

1. `Regulator.action` integrates `ADM.bulk` over a cell and time
   interval. `Regulator.static_iff` evaluates the normalized action
   difference on constant histories. `Regulator.of_boundary` permits an
   exact symmetry of the action including a boundary term when the
   difference of boundary contributions divided by cell volume tends
   to zero. This covers the static test only.
2. `RotationData` restricts (35) to sufficiently small constant
   momentum perturbations of the fixed background. Its second input
   is the unmixed transformation of those rays as symmetric tensors.
   `RotationData.bilinear` differentiates and polarizes the test.
   `RotationData.covariance` uses trace duality to derive covariance
   of the momentum operator. This proof needs no symmetry on arbitrary
   positive-order jets. Establish the admissibility of these histories,
   including any endpoint restrictions, and the transformation law in
   the physical coordinates of Appendix B.
3. `cartesian` is an explicit trace-isometric encoding of symmetric
   matrices with the off-diagonal entries scaled by $\sqrt{2}$.
   `spinZero` inserts multiples of the identity and `spinTwo_range`
   identifies the five-dimensional trace-free parametrization.
   `kineticTest.of_frame` transports P9 from the kinetic block of
   a homogeneous `Frame` into these coordinates. Its hypotheses identify
   the homogeneous Hamiltonian as a volume multiple of the ADM density
   pulled back by a linear constant-field insertion and match the
   momentum columns up to a linear equivalence. Construct those maps
   for the paper's variables. In particular one must check that fixing
   the other canonical components in these frames gives the same
   momentum variation that enters the polynomial jet insertion.
4. `spinTwo_injective` uses only the trace-free P9 test.
   `RotationData.full` uses covariance and `scalar_action` to remove
   the mixed term, then applies the trace and trace-free tests to
   establish full homogeneous invertibility. This route does not need
   covering character frames for the kinetic calculation. The separate
   homogeneous stability argument still uses them.

### Localized sector

**Spatial identities checked at `af17433`.**
[ADMSpatial](../../FormalizingStuff/CaldeiraLeggettGravity/ADMSpatial.lean)
proves `spatialJet_average` for real Schwartz fields on Cartesian space with Lebesgue volume. The homogeneous projection differentiates the constant cell integral. For positive orders this projection and the whole-space integral vanish. The finite-cell integral of a derivative may be nonzero.

[FourierMeasure](../../FormalizingStuff/CaldeiraLeggettGravity/FourierMeasure.lean)
constructs the positive pushforward Jacobian. The open half-space $k_0>0$ and its reflection cover almost every wavevector because the omitted coordinate plane is null. Separation alone suffices for packet realization but does not guarantee this coverage.
[PairedParseval](../../FormalizingStuff/CaldeiraLeggettGravity/PairedParseval.lean)
proves the bilinear formula for any constant real matrix on finitely many Schwartz fields. The two real coordinates absorb the factor of two.

[ADMFourier](../../FormalizingStuff/CaldeiraLeggettGravity/ADMFourier.lean)
proves that `waveMap` sends frequency $ξ$ to $2πξ$ with Jacobian $(2π)^{-3}$. The theorem `jets_amplitude` identifies the full polynomial insertion. The theorem `fixed_parseval` identifies the spatial integral of the mixed Hessian at the constant jet with the half-space expression in `LocalModel.Analysis.pairing`, for the bath and gravitational momentum variations in `fixedFields`.

**Next step.** For the actual limiting first variation `δ`, prove that its derivative along $(rz,p(r))$ at zero equals that spatial Hessian integral for every differentiable momentum path through zero and every test pair. This needs control of differentiation and integration, including boundary terms. The spatial formula then gives the requested Fourier expression.

1. `LocalModel.P8` is the unscaled positive limit for the regulated
   energy along a supplied gravitational momentum branch. The separate
   `LocalModel.Analysis` interface asks for the differentiable branch,
   the limiting first variation, zero momentum derivative, the limit
   of the second derivatives along the branch and a mixed Hessian
   formula in paired Fourier coordinates. These must be proved for the
   actual field theory. No infinite-dimensional inverse function theorem
   is assumed to follow from P9.
2. `RealPacket.realize_spec` gives a right inverse on Schwartz
   amplitudes supported in an open domain disjoint from its reflection.
   The proof constructs the conjugate packet, proves the inverse is
   real and recovers the two coordinates with the factor $\sqrt{2}$.
   `StaticSymmetry.pointwise` obtains the paired pointwise identity
   from the integrated test on the entire space of real Schwartz fields.
3. `LocalModel.transfer` uses the velocity equation to replace the
   derivative of the true nonlinear branch by any compatible momentum
   test. For unprojected polynomial insertions $P,Z$ and local Hessian
   $G$, set $K=P^TGP$ and $R=P^TGZ$. The polynomial lift
   $W=(\det K) Z-P\,\mathrm{adj}(K)R$ satisfies $P^TGW=0$.
   `JetSymbol.packets` realizes both components with compact support.
   `JetSymbol.compare` proves that $W^TGW$ tests the fixed-velocity
   energy multiplied by $(\det K)^2$. The polynomial zero-set theorem
   then gives strict positivity for every nonzero environmental direction
   at almost every retained wavevector. This route bypasses the rational
   factorization input to the earlier `localized_reduction` theorem.
4. `LocalModel.reduction_all` applies this result simultaneously to
   every compatible `Chart`, including wave-dependent dimensions and
   metric pairings. `LocalModel.reduction` is its fixed-dimension
   specialization. `LocalModel.adm_reduction` constructs such charts
   from raw sectors in the common ADM jet model.
5. `LocalModel.physical_reduction` constructs the raw momentum frame
   as well. The remaining `Layout` contains the metric embedding and
   two bath amplitude maps. `Layout.Tests` asks for the spin action on
   the inserted momenta and bath, the inclusion of these amplitudes in
   the full symbol, the metric and momentum reversal laws, invariance
   of the discarded subspace, and the signed canonical bath one-form
   with an invariant bath subspace. `Frame.time_point_of_signed`
   derives the point involution from the four unrestricted bath
   blocks. Neither existence of these layouts nor measurable selection
   of polarizations or oscillators is asserted.

### Scope of the intermediate hypotheses

* `Spin.invariant` is a static identity along lines in the ambient
  coordinate space. For a density invariant only up to a divergence,
  prove the identity for the integrated form or choose an equivalent
  quadratic representative. A pointwise nonlinear identity on
  independent jets does not follow merely from an action identity.
* In the general `Chart` interface the retained test `Chart.kinetic`,
  the auxiliary test `Chart.auxiliaryK` and the full determinant
  polynomial are distinct. All three are derived for `ADMJets` under
  the stated hypotheses. See the longitudinal argument below.
* `LocalModel.P8` quantifies over the original real Schwartz
  environmental directions. The field model must show that they are
  admissible at fixed geometry. If the allowed domain is smaller, it
  is necessary to establish at least the admissibility of the constructed
  tests. The full amount of regularity in `Analysis` has not been deduced
  from M1–M9.
* `Solution.law` tests the ambient linearized equation against all
  variations. The homogeneous case follows from `AmbientMotion` by
  `projectSolutionWith` and the proved chart coverage. The localized
  projection and existence of localized ambient solutions remain open.

## Missing links specific to this paper

| Location | What remains to be proved or constructed |
| --- | --- |
| §§I–III, (1)–(31) | Instantiate the pointwise density with the fields and spatial derivatives, including the metric and environmental canonical potential. Identify the regulated bulk integral and boundary terms on admissible histories, derive the first-variation and boundary limits (28)–(31) including temporal endpoints, and justify the homogeneous volume scaling and localized differentiations. |
| §IV.B, Appendix A | Instantiate the finite monomial expansion with those densities. Apply `spatialJet_average` to the physical Schwartz families, prove that the averages commute with time derivatives and check the decay and area hypotheses for each boundary flux. Verify the physical lift and action comparison in the fixed-cylinder theorem. The convergence proof uses exhaustion, without the sharp tail rate in (A7). |
| §IV.A,C,D, Appendix B | Verify the scope of (35) and the linear field action. The SO(3) measure and affine tests follow. The two retained homogeneous charts now follow by projection. For localized fields construct the canonical bath subspace, prove the helicity character identities and verify the little-group action on the paired jet insertion. Treat (B13)–(B15) for the alternative group hypotheses. Use the checked paired Plancherel formula to derive the complete half-space action and the integrated static test. |
| §V, Appendix C | Supply the full Poisson-gauge map, the Einstein–Hilbert expansion through (79), the spin and TT bases and the derivative identifications in (C1)–(C11). Check which momentum variables are held fixed in each derivative. Construct the measure and direct integral in (73)–(74). |
| §VI.C, footnote 11 | `ADMField.localized` uses the concrete momentum, bath and full polynomial symbols. Use the checked Schwartz jet identities and identify the corrected homogeneous P9 tests. Construct the real-field branch and prove the limit and pairing statements of `LocalModel.Analysis`. Construct the canonical metric and bath layout and verify its symmetry and inclusion tests. Prove measurability of the oscillator bases for direct integration. |
| Appendix D | Supply the differentiable action of spatial linear maps on the complete background, covariance of the static field equations, their derivative blocks and the right inverse of the coordinate map on symmetric tensors. If external data are prescribed as in (D3), covariance may fail. The theorem does not infer cancellation in that setting. |
| §VII | Justify the change of variables in the full constrained action and construct the needed trajectories. Instantiate (111) in every sector, including the inherited scalar and vector constraints. Show that the pointwise Fourier identities induce the smeared equation used by `Position.reconstruct` and establish the required regularity of the frequency multipliers and spatial kernels. The ordinary convolution theorem is restricted to Schwartz kernels. The Laplacian calculation allows tempered distributions. |
| §VIII.A–B | Construct the smeared symplectic and Poisson spaces in (121)–(128), run the constraint algorithm (129)–(132), remove residual gauge freedom and prove the required inverse exists for a given environment. Construct a reduced Weyl representation and its domain. Supply the operator Hamiltonian, its evolution and the passage from the Dirac equations to the weak coupled system. `quadratic_commutator` treats finite polynomials and `weak_gle` eliminates a finite bath in each probed equation. |
| §VIII.C–D | Construct the conditional Gibbs or equilibrium state, prove the oscillator moments and handle the continuum and constrained correlations. Verify the Schrödinger identification and the volume-independent linear solution matrices in (144)–(147). Establish the spectral-law hypotheses for each metric and momentum component. The infinite-volume measurement limit from those hypotheses is checked. |

## Interpretation and regularity issues

**Poisson gauge and the omitted momenta.** Equation (67) removes metric
coordinates. Their conjugate momenta still impose zero-velocity equations
in (9). In particular the vector sector in Table I has no retained
canonical metric coordinate. Projecting the original momenta only onto
the retained ones would lose tests in this sector. The localized
`Chart` includes the auxiliary directions and identifies its embedding
with their stationary graph. Its environmental columns may contain a
gravitational momentum correction.

For an auxiliary block $A$ and source $b$, stationarity of
$u^TAu/2+u^Tb$ gives the correction $-b^TA^{-1}b/2$ when $A$ is
invertible. `Auxiliary.value` proves the correction for the full Hessian.
`Auxiliary.obstruction` shows how a kernel direction with nonzero
source prevents a stationary solution. These algebraic statements leave
open whether the obstruction occurs in any model of P1–P9.
P9 as stated after (87) concerns
the **retained** kinetic matrix. It does not by itself certify the
auxiliary inverse used in this construction.

The regularity argument uses the actual trace-free longitudinal
symbol

$$
L_k(v) = k v^T+ v k^T-\tfrac23(k\cdot v)I .
$$

`SpatialMomentum.split` constructs the decomposition into trace,
longitudinal and TT components at every nonzero wavevector.
`SpatialMomentum.orthogonal` proves that the longitudinal momenta pair
to zero with the retained velocities. The polynomial basis inserts
both real Fourier components. `SpatialMomentum.scalar_on_traceless` uses
explicit elements of SO(3) to show that a rotation-equivariant operator
acts by a scalar on trace-free symmetric tensors. `scalar_action` shows
that the scalar is nonzero if the restriction is injective, with no sign assumption.
`SpatialMomentum.regular_of_covariance` combines these facts with
`regular_on_ray` to deduce almost-everywhere invertibility of the
longitudinal kinetic block. The following chain connects this criterion
to the stationary frame.

* **Full symbol.** In `ADMJets` the undifferentiated momentum
  insertion is $A\otimes I_2$ and positive-order terms have the form
  $\sum_i k_i P_i(k)$. The paired Hessian is the local ADM Hessian
  tensored with $I_2$. `paired_entries` proves this for the sum of
  two copies of the nonlinear density, used only as a Hessian
  representative. `zero_kinetic` and `Coordinates.zero_on_pair`
  prove $K(0)=K_0\otimes I_2$ and its action on the two real
  tensors. `full_polynomial` now proves $\det K\ne 0$ as a
  polynomial from full homogeneous invertibility. No pointwise
  invertibility at every nonzero wavevector is claimed.
* **Auxiliary block.** Write $B(k)$ for the two-copy longitudinal
  insertion. `JetSymbol.auxiliary_block` identifies
  $B(k)^T K(k) B(k)$ with the Hessian on the actual jet directions
  $P(k) B(k)$. `chart_auxiliaryK` proves its invertibility almost
  everywhere from the homogeneous spin-2 test and rotation data.
  The longitudinal basis collapses at zero. The proof tests a
  limiting direction on a ray, without inverting that basis at zero.
* **Retained subspace.** `physical_perp` and `perp_physical`
  identify the orthogonal complement of the longitudinal image
  with the two real trace-plus-TT spaces at nonzero $k$.
  `LittleGroup.of_symbol` constructs a compatible momentum
  projector for rotations fixing $k$ using the jet action,
  character idempotence on inserted momenta and full regularity.
  `Projection.span` and `Projection.independent` prove that a basis
  of the projected complement spans modulo the discarded momenta
  and has independent classes. The tensor action here fixes $k$
  and acts identically on the two copies. Other group actions
  still require a separate verification.
* **Stationary block.** `Layout.Tests.raw` uses these coordinates
  and the injective full momentum insertion. `Raw.chart` applies
  `Auxiliary.eliminate` to all four families of columns, including
  the bath. `Spin.stationary` and `Auxiliary.time` show that
  projection and reversal respect the stationary graph, using
  time invariance only on compatible jets. `Spin.retained`
  proves nonsingularity of the smaller retained block. A null
  direction there pairs to zero with the auxiliary directions by
  stationarity and hence with every momentum by projected span.
  Full nonsingularity and quotient independence force it to vanish.

`ADMField.jets_constant` and `insert_eq` match the homogeneous fields.
`momentum_symbol`, `fixed_P`, `fixed_Z` and `eval_multi` construct the
polynomial insertions and evaluate their real derivative factors. The
Schwartz-field Fourier derivative and integral identities still need
to be connected with the correct Fourier normalization. Almost-everywhere inversion alone
does not give a Schwartz multiplier for the inverse or a differentiable
fixed-velocity branch.

**Why the branch condition remains open.** The following symbol example
is a mathematical check on the scope of the argument, outside the Lean
audit. On a paired momentum space let $J$ act on each real pair by
$(a,b)\mapsto(-b,a)$. Stack $I$ and the three first derivative
insertions $k_i J$ to obtain $P(k)$. With jet Hessian
$\operatorname{diag}(I,-I,-I,-I)$, the identity $J^T J=I$ gives

$$
P(k)^T G P(k)=(1-\lVert k\rVert_2^2)I .
$$

The homogeneous operator is the identity on both spins. The full and
longitudinal tests are invertible almost everywhere, since the latter
is $(1-\lVert k\rVert_2^2) B(k)^T B(k)$ and $B(k)$ has independent
columns for $k\ne 0$. Nevertheless the equation
$K(k)u(k)=e^{-\lVert k\rVert_2^2}v$ for a fixed nonzero real amplitude
$v$ has no continuous solution. Equality almost everywhere between
continuous functions would imply equality everywhere, which fails on
the unit sphere. Thus a proof of the branch for the physical sources
must use more than the zero-mode and generic determinant tests. The
example concerns unrestricted Schwartz sources and makes no claim
to satisfy the full paper hypotheses, including their constraints.

**Meaning of the coefficients in (C7).** Check whether the derivatives
in Appendix C are taken on the stationary graph. The distinction
affects a vector shift even in the scalar calculation
$H(u,V)=a u^2/2+d u V$ with $a\ne0$. Before eliminating $u$ the second
partial derivative in $V$ is zero. On the stationary graph
$u=-dV/a$ the same second derivative is $-d^2/a$. This illustration of
the general correction leaves open whether the coupled and vacuum terms
cancel in the theory of the paper. No such cancellation has been used
to obtain the conditional reduction.

**Real Fourier packets.** The test identity for real fields determines
the paired real density at opposite wavevectors. The localization lemma
works with that density. Establishing the complex equality (60) for an
unsymmetrized integrand would require a further argument or a specified
Hermitian representative.

**Constraint labels.** In (135) the Weyl operators for null labels
commute with every Weyl operator. On the unreduced label space, regularity
and the product law alone allow a nontrivial character. For the zero form
on the real line, multiplication by exp(it) on a complex line has generator
1. `Quantization.nontrivial_character` checks the scalar identities.
Representing the quotient by the constraint labels implements the strong
constraint in (137), as verified by `quotient_generator`. This is the
reduced-representation interpretation, and it needs to be specified when
constructing the representation.

## Reuse and reproducibility

The package manifest pins Mathlib. The proofs use its inverse function theorem, spectral theorem,
positive matrix square roots, polynomial algebra, smooth bumps, Fubini and
dominated convergence, Schwartz seminorms, distributional Fourier
multipliers, calculus of derivatives, interval integrals and Lévy
convergence. The [Physlib module index](https://github.com/leanprover-community/physlib/blob/master/Physlib.lean)
was consulted for oscillator and mechanics material. Git access to Physlib
failed at DNS resolution in this environment. No Physlib import or
compatibility claim is part of this build. The driven-oscillator identity
uses Mathlib's fundamental theorem of calculus directly.

The [separate fluctuations preprint](../critical-isotropic-fluctuations/preprint.pdf)
starts from the scalar model. Its results are independent of the missing
field-theory steps above and are outside the v2 proof target.
