# Assumptions and outstanding proofs for arXiv:2612.14761v2

[Version 2](https://arxiv.org/pdf/2612.14761v2) is the reference. The
[proof index](README.md) identifies what Lean checks. This ledger records
what would still be needed for a theorem beginning with (9). No physical
postulate is installed as a Lean axiom.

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
* **Symmetry.** Real isotypic decomposition and character orthogonality
  (B1)–(B3), the spin and helicity classification, and orthonormal
  polarization frames are standard representation-theoretic inputs.
  `no_mixing` takes the zero projection of the other component as an input.
  Integrability of the Haar averages and the stated invariance properties
  of the measure are required. The bilinear form may be degenerate.
* **Sector dynamics.** In a real sector, K denotes the corrected inverse
  mass and V the corrected metric Hessian before static elimination.
  Hessian blocks are symmetric, K is invertible and D projects onto the
  canonical coordinates. Symmetric representatives lose no quadratic
  energy. No positivity of K is required. The finite theorem assumes (90)
  and off-shell invariance for independent sector variables. The choice
  of matched coefficients (108) is a prescription. Cancellation (109)
  uses spatial covariance independently of that choice.
* **Dynamics of solutions.** `MotionAt` assumes the canonical variational
  equation, derivatives along the integration segment and integrability
  of the projected memory integrands. At the observation time it uses a
  neighbourhood for differentiating the velocity equation. Endpoints
  without extensions would need one-sided derivatives. The conclusion
  applies to existing trajectories, without asserting well-posedness.
* **Quantization.** `Dirac.Data` requires a second-class constraint family
  with an invertible bracket between the chosen spaces of constraint tests
  and loads. `exchange_generators` assumes the two Weyl lines preserve a
  common pre-Hilbert domain with differentiable orbits and a skew generator
  on that domain. `Volume` uses strong continuity on a fixed vector and
  the characteristic-function interpretation of the spectral measures.
  The volume limit holds for fixed states, times and observables.

## Missing links specific to this paper

| Location | What remains to be proved or constructed |
| --- | --- |
| §§I–III, (1)–(31) | The introductory CL model supplies context. The full nonlinear ADM field space, admissible variations, functional derivatives and regulated action have yet to be encoded. Derive stationarity (25), the on-shell first variation (28) and the quadratic densities (29)–(31) with boundary and temporal endpoint terms. |
| §IV.B, Appendix A | Instantiate the finite monomial expansion with those densities. Prove that the spatial jet integrals used in `JetAverage` vanish by integration by parts, that the averages commute with time derivatives and that each boundary flux satisfies the decay and area hypotheses. Derive (42) for the constraints from the background and translation generator. The convergence proof uses exhaustion, without the sharp tail rate in (A7). |
| §IV.A,C,D, Appendix B | Derive the signed one-form law from invariance for arbitrary paths. Integrate the shear (B11) into a field-level symplectic transformation. Instantiate the projectors on the relevant function spaces and justify the parity basis, the non-linear group extension and the elimination of internal directions (B13)–(B15). Prove the full-space Plancherel and half-space decomposition of the action, the test-packet identity and the passage from action invariance to independent Hamiltonian blocks. |
| §V, Appendix C | Supply the Poisson-gauge reduction, the Einstein–Hilbert expansion through (79), the complete spin and transverse-traceless bases and the identification of the entries in (C1)–(C11) with the field derivatives. The general Hessian and multiplier pullbacks apply once those derivatives and projections are specified. The construction of the sector measure and the direct integral (74) is open. |
| §VI.C, footnote 11 | Construct the unprojected rational symbol after eliminating metric momentum. Verify its cleared denominator, regular open set and injective block embeddings. Prove that the admissible real Schwartz variations of (26) include the inverse transforms of the required conjugate packet pairs, with the correct fixed-geometry energy. `StablePackets` is precisely the Fourier test assumption. The proof derives positivity off a null set without assuming pointwise stability everywhere. A measurable family of oscillator bases for direct integration is a separate issue. |
| Appendix D | Supply the differentiable action of spatial linear maps on the complete background, covariance of the static field equations, their derivative blocks and the right inverse of the coordinate map on symmetric tensors. If external data are prescribed as in (D3), covariance may fail. The theorem does not infer cancellation in that setting. |
| §VII | Justify the change of variables in the full constrained action and construct the needed trajectories. Instantiate (111) in every sector, including the inherited scalar and vector constraints. Show that the pointwise Fourier identities induce the smeared equation used by `Position.reconstruct` and establish the required regularity of the frequency multipliers and spatial kernels. The ordinary convolution theorem is restricted to Schwartz kernels. The Laplacian calculation allows tempered distributions. |
| §VIII.A–B | Construct the smeared symplectic and Poisson spaces in (121)–(128), run the constraint algorithm (129)–(132), remove residual gauge freedom and prove the required inverse exists for a given environment. Construct a reduced Weyl representation and its domain. Supply the operator Hamiltonian, its evolution and the passage from the Dirac equations to the weak coupled system. `quadratic_commutator` treats finite polynomials and `weak_gle` eliminates a finite bath in each probed equation. |
| §VIII.C–D | Construct the conditional Gibbs or equilibrium state, prove the oscillator moments and handle the continuum and constrained correlations. Verify the Schrödinger identification and the volume-independent linear solution matrices in (144)–(147). Establish the spectral-law hypotheses for each metric and momentum component. The infinite-volume measurement limit from those hypotheses is checked. |

## Two interpretation issues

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

The package manifest pins Mathlib. The proofs use its spectral theorem,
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
