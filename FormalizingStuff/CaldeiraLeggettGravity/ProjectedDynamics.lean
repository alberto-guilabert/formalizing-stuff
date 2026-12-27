module

public import FormalizingStuff.CaldeiraLeggettGravity.CanonicalShear

/-! # Projecting the ambient equations into the homogeneous Langevin law

Pass the real character integral through both the Hessian and the
canonical one-form. This keeps all ambient test directions in the
projected equation of motion. In a dual frame the two-form recovers
the coordinates, including after (B12) and (90). No differentiability
of a chosen family of inverse images is needed.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} {b : E} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}

namespace Spin
variable [CompleteSpace E] (S : Spin μ H b)

/-- Linearity uses integrability of the weighted orbits already present
in a spin. Idempotence is unnecessary for projecting a solution. -/
def linearProjection : E →ₗ[ℝ] E where
  toFun := S.proj
  map_add' x y := by
    unfold proj project
    simp only [map_add, smul_add]
    exact integral_add (S.integrable x) (S.integrable y)
  map_smul' c x := by
    change S.proj (c • x) = c • S.proj x
    unfold proj project
    rw [← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      change S.χ g • S.ρ g (c • x) = c • S.χ g • S.ρ g x
      rw [map_smul, smul_comm]

/-- Rotation invariance of the original affine action, with the same
time orientation for every group element. -/
def RotationAction (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ ∀ g,
    AffineSymmetry H θ (S.ρ g).toContinuousLinearMap.toLinearMap 1 t₀ t₁

variable [FiniteDimensional ℝ E] [MeasurableInv G] [IsInvInvariant μ]

/-- Self-adjointness here concerns the nonsymmetric potential. In
particular, it does not require the potential to be nondegenerate. -/
theorem potential_adjoint (hc : Continuous H) (rot : S.RotationAction θ) (x y : E) :
    θ (S.proj x) y = θ x (S.proj y) := by
  obtain ⟨t₀,t₁,times,act⟩ := rot
  let dual : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    (dual.comp θ).toContinuousLinearMap
  have inv (g : G) (a d : E) : B (S.ρ g a) d = B a (S.ρ g⁻¹ d) := by
    have e := (act g).signed times hc a ((S.ρ g).symm d)
    change 1 * θ (S.ρ g a) (S.ρ g ((S.ρ g).symm d)) = θ a ((S.ρ g).symm d) at e
    rw [one_mul, ContinuousLinearEquiv.apply_symm_apply, S.inverse] at e
    exact e
  exact project_adjoint μ (fun g z => S.ρ g z) S.χ B inv S.real_char S.integrable x y

/-- The full variational law implies its projection. In particular,
testing the projected trajectory does not discard multiplier tests. -/
theorem project_law (smooth : ContDiffAt ℝ 2 H b) (hc : Continuous H)
    (rot : S.RotationAction θ) {x v : E} (law : Linearized H b θ x v) :
    Linearized H b θ (S.proj x) (S.proj v) := by
  intro u
  rw [S.adjoint smooth, law (S.proj u), S.potential_adjoint hc rot u v,
    S.potential_adjoint hc rot v u]

end Spin

/-- Directions that may be left out when reconstructing a projected
phase point. Degeneracy of the canonical form alone does not suffice. -/
def NullDirection (H : E → ℝ) (b : E) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (z : E) : Prop :=
  ∀ u, hessian H b z u = 0 ∧ θ u z = θ z u

theorem Linearized.remove_null {x v z w : E}
    (law : Linearized H b θ (x + z) (v + w))
    (hz : NullDirection H b θ z) (hw : NullDirection H b θ w) :
    Linearized H b θ x v := by
  intro u
  have e := law u
  simp only [map_add, _root_.add_apply, LinearMap.add_apply,
    (hz u).1, add_zero, (hw u).2, add_sub_add_right_eq_sub] at e
  exact e

/-- Ambient solution on a neighbourhood of the observation time. For
the homogeneous finite-dimensional application we take two time
derivatives of the whole phase point, as allowed by M7. -/
structure AmbientMotion (H : E → ℝ) (b : E) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (t : ℝ) where
  domain : Set ℝ
  segment : Set.uIcc 0 t ⊆ domain
  interior : domain ∈ 𝓝 t
  x : ℝ → E
  v : ℝ → E
  acc : ℝ → E
  dx : ∀ r ∈ domain, HasDerivAt x (v r) r
  dv : ∀ r ∈ domain, HasDerivAt v (acc r) r
  law : ∀ r ∈ domain, Linearized H b θ (x r) (v r)

/-- Take a parameter derivative of the original Hamiltonian equation at
each time. The time derivatives of these tangents are regularity inputs,
so no interchange of mixed derivatives is implicit here. -/
def AmbientMotion.ofVariation [FiniteDimensional ℝ E] (smooth : ContDiffAt ℝ 2 H b)
    {t : ℝ} (I : Set ℝ) (segment : Set.uIcc 0 t ⊆ I) (interior : I ∈ 𝓝 t)
    (γ velocity : ℝ → ℝ → E) (x v acc : ℝ → E)
    (base : ∀ r ∈ I, γ r 0 = b)
    (hx : ∀ r ∈ I, HasDerivAt (γ r) (x r) 0)
    (hv : ∀ r ∈ I, HasDerivAt (velocity r) (v r) 0)
    (dx : ∀ r ∈ I, HasDerivAt x (v r) r)
    (dv : ∀ r ∈ I, HasDerivAt v (acc r) r)
    (law : ∀ r ∈ I, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u,
      fderiv ℝ H (γ r s) u = θ u (velocity r s) - θ (velocity r s) u) :
    AmbientMotion H b θ t where
  domain := I
  segment := segment
  interior := interior
  x := x
  v := v
  acc := acc
  dx := dx
  dv := dv
  law r hr := linearize smooth θ (base r hr) (hx r hr) (hv r hr) (law r hr)

namespace Frame
variable {M B : Type} [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]
    (F : Frame E M M B)

/-- A family of linear functionals recovering chart coordinates. -/
structure Readout (E M B : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  h : M → E →ₗ[ℝ] ℝ
  q : B → E →ₗ[ℝ] ℝ
  π : M → E →ₗ[ℝ] ℝ
  p : B → E →ₗ[ℝ] ℝ

def Readout.rebuild (R : Readout E M B) (F : Frame E M M B) (x : E) : E :=
  F.lift (fun i => R.h i x) (fun i => R.q i x) (fun i => R.π i x) (fun i => R.p i x)

/-- Use the alternating pairing so that exact differentials cancel
even when the chart has undergone the partial parity exchange. -/
def readout (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Readout E M B where
  h i := (θ - θ.flip) (F.lift 0 0 (Pi.single i 1) 0)
  q i := (θ - θ.flip) (F.lift 0 0 0 (Pi.single i 1))
  π i := (θ.flip - θ) (F.lift (Pi.single i 1) 0 0 0)
  p i := (θ.flip - θ) (F.lift 0 (Pi.single i 1) 0 0)

/-- Neither the graph nor the exchange changes the functional measuring
the metric. This equality holds even on the ambient space. -/
theorem readout_metric_unchanged (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (L : Matrix B M ℝ) (X : Exchange B) (i : M) :
    (((F.shear L).exchange X).readout θ).h i = (F.readout θ).h i := by
  have e : ((F.shear L).exchange X).lift 0 0 (Pi.single i 1) 0 =
      F.lift 0 0 (Pi.single i 1) 0 := by
    simp only [lift, map_zero, zero_add, add_zero]
    rfl
  exact congrArg (θ - θ.flip) e

theorem readout_metric (can : F.CanonicalPairing θ) (h q π p) (i : M) :
    (F.readout θ).h i (F.lift h q π p) = h i := by
  unfold CanonicalPairing at can
  simp [readout, LinearMap.sub_apply, LinearMap.flip_apply, can]

variable {D : Matrix M M ℝ}

/-- The two-form measures D h and Dᵀ π in a chart with pairing matrix D.
Invert the two maps independently. The exchanged bath stays canonical. -/
def pairedReadout (D : Matrix M M ℝ) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Readout E M B :=
  { F.readout θ with
    h := fun i => (LinearMap.proj i).comp
      (D⁻¹.mulVecLin.comp (LinearMap.pi (F.readout θ).h))
    π := fun i => (LinearMap.proj i).comp
      (Dᵀ⁻¹.mulVecLin.comp (LinearMap.pi (F.readout θ).π)) }

omit [Fintype B] in
theorem pairedReadout_one (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    F.pairedReadout 1 θ = F.readout θ := by
  have e (u : M → E →ₗ[ℝ] ℝ) :
      (fun i => (LinearMap.proj i).comp
        ((1 : Matrix M M ℝ).mulVecLin.comp (LinearMap.pi u))) = u := by
    funext i
    ext x
    simp
  simp only [pairedReadout, transpose_one, inv_one, e]

omit [Fintype B] in
theorem pairedReadout_h (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) :
    (fun i => (F.pairedReadout D θ).h i x) = D⁻¹ *ᵥ fun i => (F.readout θ).h i x := rfl

omit [Fintype B] in
theorem pairedReadout_rebuild (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) :
    (F.pairedReadout D θ).rebuild F x =
      F.lift (D⁻¹ *ᵥ fun i => (F.readout θ).h i x) (fun i => (F.readout θ).q i x)
        (Dᵀ⁻¹ *ᵥ fun i => (F.readout θ).π i x) (fun i => (F.readout θ).p i x) := rfl

theorem pairedReadout_lift (hd : IsUnit D.det) (can : F.Symplectic D θ) (h q π p) :
    (F.pairedReadout D θ).rebuild F (F.lift h q π p) = F.lift h q π p := by
  have hh : (fun i => (F.readout θ).h i (F.lift h q π p)) = D *ᵥ h := by
    funext i
    simpa [readout, LinearMap.sub_apply, LinearMap.flip_apply] using
      can h q π p 0 0 (Pi.single i 1) 0
  have hq : (fun i => (F.readout θ).q i (F.lift h q π p)) = q := by
    funext i
    simpa [readout, LinearMap.sub_apply, LinearMap.flip_apply] using
      can h q π p 0 0 0 (Pi.single i 1)
  have hπ : (fun i => (F.readout θ).π i (F.lift h q π p)) = Dᵀ *ᵥ π := by
    funext i
    have eq := can (Pi.single i 1) 0 0 0 h q π p
    rw [← dotProduct_transpose_mulVec] at eq
    simpa [readout, LinearMap.sub_apply, LinearMap.flip_apply] using eq
  have hp : (fun i => (F.readout θ).p i (F.lift h q π p)) = p := by
    funext i
    simpa [readout, LinearMap.sub_apply, LinearMap.flip_apply] using
      can 0 (Pi.single i 1) 0 0 h q π p
  have ht : IsUnit Dᵀ.det := by rw [det_transpose]; exact hd
  rw [pairedReadout_rebuild, hh, hq, hπ, hp, mulVec_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ hd, nonsing_inv_mul _ ht, one_mulVec, one_mulVec]

theorem readout_lift (can : F.Symplectic 1 θ) (h q π p) :
    (F.readout θ).rebuild F (F.lift h q π p) = F.lift h q π p := by
  rw [← F.pairedReadout_one]
  exact F.pairedReadout_lift (by simp) can h q π p

omit [Fintype B] in
theorem pairedReadout_null {z : E} (hz : NullDirection H b θ z) (x : E) :
    (F.pairedReadout D θ).rebuild F (x + z) = (F.pairedReadout D θ).rebuild F x := by
  have left (u : E) : (θ - θ.flip) u z = 0 := by
    change θ u z - θ z u = 0
    exact sub_eq_zero.mpr (hz u).2
  have right (u : E) : (θ.flip - θ) u z = 0 := by
    change θ z u - θ u z = 0
    exact sub_eq_zero.mpr (hz u).2.symm
  simp only [pairedReadout_rebuild, readout, map_add, left, right, add_zero]

omit [Fintype M] [Fintype B] in
theorem readout_null {z : E} (hz : NullDirection H b θ z) (x : E) :
    (F.readout θ).rebuild F (x + z) = (F.readout θ).rebuild F x := by
  have left (u : E) : (θ - θ.flip) u z = 0 := sub_eq_zero.mpr (hz u).2
  have right (u : E) : (θ.flip - θ) u z = 0 := sub_eq_zero.mpr (hz u).2.symm
  simp only [Readout.rebuild, readout, map_add, left, right, add_zero]

/-- Span of the character image modulo the common null directions. -/
def Covers [CompleteSpace E] (S : Spin μ H b) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, ∃ h q π p z, S.proj x = F.lift h q π p + z ∧ NullDirection H b θ z

omit [DecidableEq M] in
/-- Both transformations in Appendix B are onto their original frame. -/
theorem covers_exchange_shear [CompleteSpace E] {S : Spin μ H b} (cover : F.Covers S θ)
    (L : Matrix B M ℝ) (X : Exchange B) : ((F.shear L).exchange X).Covers S θ := by
  intro x
  obtain ⟨h,q,π,p,z,e,hz⟩ := cover x
  obtain ⟨⟨u,v⟩,uv⟩ := X.equivalence.surjective (q - L *ᵥ h, p)
  have hu : X.q u v = q - L *ᵥ h := congrArg Prod.fst uv
  have hv : X.p u v = p := congrArg Prod.snd uv
  refine ⟨h,u,π + Lᵀ *ᵥ p,v,z,?_,hz⟩
  rw [exchange_lift, shear_lift, hu, hv, sub_add_cancel, add_sub_cancel_right, e]

end Frame

namespace AmbientMotion
variable [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableInv G] [IsInvInvariant μ]
    {M B : Type} [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]
    {t : ℝ} (a : AmbientMotion H b θ t) (S : Spin μ H b)

omit [CompleteSpace E] [MeasurableInv G] [IsInvInvariant μ] in
theorem read_deriv (f : E →ₗ[ℝ] ℝ) {x : ℝ → E} {v : E} {r : ℝ}
    (dx : HasDerivAt x v r) :
    HasDerivAt (fun u => f (S.proj (x u))) (f (S.proj v)) r :=
  (f.comp S.linearProjection).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r dx

/-- Construct the trajectory in the final frame directly from the
unprojected motion. The chart range is only needed for reconstruction,
never to differentiate a choice of preimage. -/
def projectSolutionWith (F : Frame E M M B) (smooth : ContDiffAt ℝ 2 H b)
    (hc : Continuous H) (rot : S.RotationAction θ)
    (R : Frame.Readout E M B)
    (reconstruct : ∀ h q π p z, NullDirection H b θ z →
      R.rebuild F (F.lift h q π p + z) = F.lift h q π p)
    (cover : F.Covers S θ) : Solution F H b θ t where
  T := a.domain
  segment := a.segment
  interior := a.interior
  h r i := R.h i (S.proj (a.x r))
  v r i := R.h i (S.proj (a.v r))
  acc r i := R.h i (S.proj (a.acc r))
  π r i := R.π i (S.proj (a.x r))
  dπ r i := R.π i (S.proj (a.v r))
  q r i := R.q i (S.proj (a.x r))
  dq r i := R.q i (S.proj (a.v r))
  p r i := R.p i (S.proj (a.x r))
  dp r i := R.p i (S.proj (a.v r))
  law r hr := by
    change Linearized H b θ (R.rebuild F (S.proj (a.x r)))
      (R.rebuild F (S.proj (a.v r)))
    obtain ⟨h,q,π,p,z,ex,hz⟩ := cover (a.x r)
    obtain ⟨u,y,w,l,d,ev,hd⟩ := cover (a.v r)
    have projected := S.project_law smooth hc rot (a.law r hr)
    rw [ex, ev] at projected
    rw [ex, ev, reconstruct _ _ _ _ _ hz, reconstruct _ _ _ _ _ hd]
    exact projected.remove_null hz hd
  dh r hr i := read_deriv S (R.h i) (a.dx r hr)
  dv r hr i := read_deriv S (R.h i) (a.dv r hr)
  dm r hr i := read_deriv S (R.π i) (a.dx r hr)
  dx r hr i := read_deriv S (R.q i) (a.dx r hr)
  dy r hr i := read_deriv S (R.p i) (a.dx r hr)

def projectSolution (F : Frame E M M B) (smooth : ContDiffAt ℝ 2 H b)
    (hc : Continuous H) (rot : S.RotationAction θ)
    (can : F.Symplectic 1 θ) (cover : F.Covers S θ) : Solution F H b θ t :=
  a.projectSolutionWith S F smooth hc rot (F.readout θ)
    (fun _ _ _ _ _ hz => by rw [F.readout_null hz, F.readout_lift can]) cover

end AmbientMotion

namespace Frame
variable [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableInv G] [IsInvInvariant μ]
    {M B : Type} [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]
    {T : E →ₗ[ℝ] E} {ε : ℝ} {F : Frame E M M B}

/-- Equation (111) with the coordinates of the projected ambient motion.
The oscillator basis is independent of the trajectory and observation time. -/
def ProjectedLawWith (F : Frame E M M B) (S : Spin μ H b) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (D : Matrix M M ℝ) (R : Readout E M B) : Prop :=
  let s := F.even (hessian H b)
  ∃ m : BathModes s.EQ (s.reduced D).EP, ∀ (t : ℝ) (a : AmbientMotion H b θ t) (j : M),
    let h := fun r i => R.h i (S.proj (a.x r))
    let v := fun r i => R.h i (S.proj (a.v r))
    let acc := fun i => R.h i (S.proj (a.acc t))
    let q₀ := fun i => R.q i (S.proj (a.x 0))
    let p₀ := fun i => R.p i (S.proj (a.x 0))
    ((Dᵀ * s.K⁻¹ * D) *ᵥ acc + s.effectiveV *ᵥ h t) j +
      (∫ r in (0 : ℝ)..t, (damping (s.coupling D m) m.ω (t - r) *ᵥ v r) j) =
      initialForce (s.coupling D m) m.ω (h 0)
        (m.Wᵀ *ᵥ (q₀ - s.S D *ᵥ h 0)) (m.Uᵀ *ᵥ p₀) t j

/-- The canonical dual chart is the unit-pairing case. -/
def ProjectedLaw (F : Frame E M M B) (S : Spin μ H b) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  F.ProjectedLawWith S θ 1 (F.readout θ)

/-- Use the very same frame and pairing matrix as the sector reduction. -/
theorem Connected.projected_paired {D : Matrix M M ℝ} (result : F.Connected H b T ε D)
    (smooth : ContDiffAt ℝ 2 H b) (hc : Continuous H) (S : Spin μ H b)
    (rot : S.RotationAction θ) (hd : IsUnit D.det)
    (can : F.Symplectic D θ) (cover : F.Covers S θ) :
    F.ProjectedLawWith S θ D (F.pairedReadout D θ) := by
  obtain ⟨m,law⟩ := result.dynamics smooth can
  refine ⟨m, fun t a j => law t (a.projectSolutionWith S F smooth hc rot
    (F.pairedReadout D θ) ?_ cover) j⟩
  intro h q π p z hz
  rw [F.pairedReadout_null hz, F.pairedReadout_lift hd can]

theorem Connected.projected (result : F.Connected H b T ε 1)
    (smooth : ContDiffAt ℝ 2 H b) (hc : Continuous H) (S : Spin μ H b)
    (rot : S.RotationAction θ) (can : F.Symplectic 1 θ) (cover : F.Covers S θ) :
    F.ProjectedLaw S θ := by
  unfold ProjectedLaw
  rw [← F.pairedReadout_one]
  exact result.projected_paired smooth hc S rot (by simp) can cover

end Frame
end FormalizingStuff.CaldeiraLeggettGravity
