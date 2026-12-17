module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMSpin
public import FormalizingStuff.CaldeiraLeggettGravity.TensorProjector

/-! # Scalar and spin-two projections on homogeneous ADM histories -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability SpatialMomentum TensorProjection

variable {G B : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    [Fintype B] (ρ : G → State B ≃L[ℝ] State B)
    (mul : ∀ g h x, ρ g (ρ h x) = ρ (g * h) x)
    (orbit : ∀ x, Continuous fun g => ρ g x)
    (R : G →* Tensor) (rot : ∀ g, R g ∈ SO)
    (onto : ∀ r ∈ SO, ∃ g, R g = r)
    (geom : ∀ g x, metric (ρ g x) = rotateMetric (R g) (metric x))

def metricMap (B : Type) : State B →ₗ[ℝ] Metric where
  toFun := metric
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorRead (B : Type) : State B →ₗ[ℝ] Quintet :=
  components.comp (cartesian.write.comp (metricMap B))

omit [MeasurableSpace G] [MeasurableMul G] [TopologicalSpace G] [ContinuousInv G]
  [CompactSpace G] [OpensMeasurableSpace G] [Fintype B] in
include rot geom in
theorem tensorRead_rotate (g : G) (x : State B) :
    tensorRead B (ρ g x) = U R g (tensorRead B x) := by
  change components (cartesian.write (metric (ρ g x))) = _
  rw [geom, rotateMetric, cartesian.left _ (by simp [rotate, cartesian.sym, Matrix.mul_assoc]),
    components_rotate (rot g) (cartesian.sym _)]
  rfl

include orbit rot geom in
omit [MeasurableSpace G] [MeasurableMul G] [ContinuousInv G] [CompactSpace G]
  [OpensMeasurableSpace G] in
theorem tensor_continuous (v : Quintet) : Continuous fun g => U R g v := by
  let y := geometry B (cartesian.read (spinTwo v))
  have e : tensorRead B y = v := by
    change components (cartesian.write (cartesian.read (spinTwo v))) = v
    rw [cartesian.left _ ((spinTwo_range _).mp ⟨v,rfl⟩).1, read_spinTwo]
  have h := (tensorRead B).toContinuousLinearMap.continuous.comp (orbit y)
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    tensorRead_rotate ρ R rot geom, e] using h

omit [Group G] [MeasurableMul G] [ContinuousInv G] [IsMulLeftInvariant μ] in
include orbit in
theorem orbit_integrable (x : State B) : Integrable (fun g => ρ g x) μ :=
  (orbit x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def scalarMap : State B →L[ℝ] State B :=
  LinearMap.toContinuousLinearMap {
    toFun := scalarPart μ ρ
    map_add' := by
      intro x y
      simp only [scalarPart, map_add]
      exact integral_add (orbit_integrable μ ρ orbit x) (orbit_integrable μ ρ orbit y)
    map_smul' := by intros; simp only [scalarPart, map_smul, RingHom.id_apply, integral_smul] }

abbrev linearAction (g : G) : State B →ₗ[ℝ] State B := (ρ g).toLinearEquiv.toLinearMap

def tensorPart : State B →L[ℝ] State B :=
  part R μ (tensor_continuous ρ orbit R rot geom) (linearAction ρ) orbit

omit [MeasurableMul G] [IsMulLeftInvariant μ] in
theorem tensorPart_apply (x : State B) :
    tensorPart μ ρ orbit R rot geom x = project μ (fun g y => ρ g y) (weight R) x := rfl

include mul onto in
theorem tensor_twice (x : State B) :
    tensorPart μ ρ orbit R rot geom (tensorPart μ ρ orbit R rot geom x) =
      tensorPart μ ρ orbit R rot geom x :=
  idempotent R rot μ (tensor_continuous ρ orbit R rot geom) (linearAction ρ) orbit mul onto x

variable (cont : ∀ v, Continuous fun g => U R g v)

include rot onto cont in
omit [ContinuousInv G] in
theorem tensor_mean (v : Quintet) : (∫ g, U R g v ∂μ) = 0 := by
  let w := ∫ g, U R g v ∂μ
  have int : Integrable (fun g => U R g v) μ :=
    (cont v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fixed (g) : U R g w = w := by
    change (U R g).toContinuousLinearMap (∫ h, U R h v ∂μ) = _
    rw [← (U R g).toContinuousLinearMap.integral_comp_comm int]
    simpa only [LinearMap.coe_toContinuousLinearMap', act_mul R rot] using
      (integral_mul_left_eq_self (μ := μ) (fun h => U R h v) g)
  have e := invariant_matrix (spinTwo w) (by
    intro r hr
    obtain ⟨g,rfl⟩ := onto r hr
    rw [← tensorAction_write (rot g), show tensorAction (R g) w = w from fixed g])
  rw [((spinTwo_range _).mp ⟨w,rfl⟩).2, zero_div, zero_smul] at e
  simpa only [read_spinTwo, map_zero] using congrArg components e

include rot onto cont in
omit [ContinuousInv G] in
theorem weight_mean : (∫ g, weight R g ∂μ) = 0 := by
  let p := fun i => (ContinuousLinearMap.proj i : Quintet →L[ℝ] ℝ)
  let f := fun (i : Fin 5) (g : G) => U R g (Pi.single i 1)
  have int (i) : Integrable (f i) μ :=
    (cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have zero (i) : (∫ g, p i (f i g) ∂μ) = 0 := by
    rw [(p i).integral_comp_comm (int i)]
    unfold f
    rw [tensor_mean μ R rot onto cont, map_zero]
  have eq (g) : weight R g = 5 * ∑ i, p i (f i g) := by
    rw [← weight_inv R rot g, weight, inv_inv]; rfl
  simp_rw [eq]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (p i).integrable_comp (int i))]
  simp [zero]

include mul onto in
theorem tensor_scalar (x : State B) :
    tensorPart μ ρ orbit R rot geom (scalarMap μ ρ orbit x) = 0 := by
  rw [tensorPart_apply]
  change (∫ g, weight R g • ρ g (scalarPart μ ρ x) ∂μ) = 0
  simp_rw [scalar_fixed μ ρ mul (orbit_integrable μ ρ orbit)]
  rw [integral_smul_const, weight_mean μ R rot onto (tensor_continuous ρ orbit R rot geom),
    zero_smul]

include mul onto in
theorem scalar_tensor (x : State B) :
    scalarMap μ ρ orbit (tensorPart μ ρ orbit R rot geom x) = 0 := by
  let c := tensor_continuous ρ orbit R rot geom
  let L := fun i => entry R μ c (linearAction ρ) orbit i x
  have he (i v) : scalarMap μ ρ orbit (L i v) = 0 := by
    have eq (g) : ρ g (L i v) = (L i).toContinuousLinearMap (U R g v) :=
      (intertwines R rot μ c (linearAction ρ) orbit mul i x g v).symm
    change (∫ g, ρ g (L i v) ∂μ) = 0
    simp_rw [eq]
    have hi : Integrable (fun g => U R g v) μ :=
      (c v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [(L i).toContinuousLinearMap.integral_comp_comm hi, tensor_mean μ R rot onto c, map_zero]
  have e : tensorPart μ ρ orbit R rot geom x = (5 : ℝ) • ∑ i, L i (Pi.single i 1) :=
    expand R μ c (linearAction ρ) orbit x
  rw [e, map_smul, _root_.map_sum]
  simp [he]

include mul in
omit [ContinuousInv G] in
theorem scalar_twice (x : State B) :
    scalarMap μ ρ orbit (scalarMap μ ρ orbit x) = scalarMap μ ρ orbit x := by
  change (∫ g, ρ g (scalarPart μ ρ x) ∂μ) = scalarPart μ ρ x
  simp [scalar_fixed μ ρ mul (orbit_integrable μ ρ orbit)]

include mul onto in
/-- The non-scalar metric is entirely in the spin-two summand. -/
theorem tensor_metric (x : State B) :
    metric (tensorPart μ ρ orbit R rot geom x) = metric (x - scalarMap μ ρ orbit x) := by
  let c := tensor_continuous ρ orbit R rot geom
  let z := tensorPart μ ρ orbit R rot geom x
  have eq : tensorRead B z = tensorRead B x := by
    have e := natural R μ c (linearAction ρ) orbit (U R) (tensorRead B)
      (tensorRead_rotate ρ R rot geom) x
    rw [fixes_tensor R rot μ c onto] at e
    exact e
  have h (y : State B) : cartesian.write (metric (scalarMap μ ρ orbit y)) =
      ((cartesian.write (metric y)).trace / 3) • (1 : Tensor) :=
    (scalar_metric μ ρ mul (orbit_integrable μ ρ orbit) R rot onto geom y).1
  have val (y : State B) : cartesian.read (spinTwo (tensorRead B y)) =
      metric y - metric (scalarMap μ ρ orbit y) := by
    change cartesian.read (spinTwo (components (cartesian.write (metric y)))) = _
    rw [write_components _ (cartesian.sym _), ← h, map_sub, cartesian.right, cartesian.right]
  have e := val z
  rw [eq, val, show scalarMap μ ρ orbit z = 0 from scalar_tensor μ ρ mul orbit R rot onto geom x,
    show metric (0 : State B) = 0 from rfl, sub_zero] at e
  exact e.symm

include mul onto in
theorem tensor_momentum {d : ℕ} (D : Energy B d) (F : Flux B d) (s : Set Wave)
    {a b : ℝ} (ab : a < b) (hs : volume.real s ≠ 0)
    (l : ∀ g x, lapseShift x = 0 → lapseShift (ρ g x) = 0)
    (inv : ∀ g y v, action D F s a b (fun t _ => ρ g (y + t • v)) =
      action D F s a b (fun t _ => y + t • v)) (u : Metric) :
    tensorPart μ ρ orbit R rot geom (gravity B u) =
      gravity B u - scalarMap μ ρ orbit (gravity B u) := by
  let L := (gravity B).comp (cartesian.read.comp spinTwo)
  have he (g v) : L (U R g v) = linearAction ρ g (L v) := by
    have sym := rotation_affine D F s a b (ρ g).toLinearEquiv.toLinearMap hs (inv g)
    have h := rotate_gravity ab sym (ρ g).surjective (rot g) (l g) (geom g)
      (cartesian.read (spinTwo v))
    rw [rotateMetric, cartesian.left _ ((spinTwo_range _).mp ⟨v,rfl⟩).1,
      ← tensorAction_write (rot g)] at h
    exact h.symm
  obtain ⟨v,hv⟩ := (scalar_momentum μ ρ mul (orbit_integrable μ ρ orbit) R rot onto geom
    D F s ab hs l inv u).2
  have e : tensorPart μ ρ orbit R rot geom (gravity B u - scalarMap μ ρ orbit (gravity B u)) =
      gravity B u - scalarMap μ ρ orbit (gravity B u) := by
    rw [show gravity B u - scalarMap μ ρ orbit (gravity B u) = L v from hv]
    exact fixes R rot μ (tensor_continuous ρ orbit R rot geom) (linearAction ρ) onto L he v
  rwa [map_sub, tensor_scalar μ ρ mul orbit R rot onto geom, sub_zero] at e

omit [MeasurableMul G] [IsMulLeftInvariant μ] in
/-- All three components commute with the time derivative at every
differentiability point. The residual may contain arbitrary other spins. -/
theorem project_history (y : ℝ → State B) {t : ℝ} (dy : DifferentiableAt ℝ y t) :
    let S := scalarMap μ ρ orbit
    let P := tensorPart μ ρ orbit R rot geom
    HasDerivAt (fun r => S (y r)) (S (deriv y t)) t ∧
    HasDerivAt (fun r => P (y r)) (P (deriv y t)) t ∧
    HasDerivAt (fun r => y r - S (y r) - P (y r))
      (deriv y t - S (deriv y t) - P (deriv y t)) t := by
  intro S P
  have h (A : State B →L[ℝ] State B) : HasDerivAt (fun r => A (y r)) (A (deriv y t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t dy.hasDerivAt
  exact ⟨h S, h P, (dy.hasDerivAt.sub (h S)).sub (h P)⟩

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
