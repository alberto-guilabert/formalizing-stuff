module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMGramChart
public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslatedBackground
public import FormalizingStuff.CaldeiraLeggettGravity.ADMRigidGenerator
import Mathlib.Tactic.Linarith

/-! # The homogeneous Langevin equations from the endpoint action tests -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum TensorProjection

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i))

local notation "D₀" => density H smooth
local notation "A" => constantADM H smooth

/-- Recover (42) from the unrestricted quadratic split. Changing just
one multiplier leaves every term of the split unchanged. In the Hessian
of (9) the difference is twice the corresponding constraint derivative. -/
theorem BulkDecomposition.first {x : State B} {S P : State B →L[ℝ] State B}
    (bulk : BulkDecomposition D₀ x S P) (y : State B) (k : Fin 4) :
    (A).first x y k = 0 := by
  let v := withL (Pi.single k 1) y
  have eq : theta B v 0 - hessian (A).energy x v v / 2 =
      theta B (strip y) 0 - hessian (A).energy x (strip y) (strip y) / 2 :=
    (bulk.2.1 v 0).trans (bulk.2.1 (strip y) 0).symm
  have e (i) : (A).multiplier i v = if i = k then 1 else 0 := by
    rw [constant_multiplier]
    exact Pi.single_apply _ _ _
  have z (i) : (A).multiplier i (strip y) = 0 := by rw [constant_multiplier]; rfl
  have j : (A).jet v = (A).jet y := rfl
  rw [map_zero, map_zero, (A).hessian_eq, (A).hessian_eq, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at eq
  simp only [ADM.first, ADM.second, e, z, j, constant_strip, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at eq
  unfold ADM.first
  linarith only [eq]

variable (F : Flux B d) (q p : B → ℝ)
local notation "x₀" => background q p

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G → State B ≃L[ℝ] State B)
    (mul : ∀ g h x, ρ g (ρ h x) = ρ (g * h) x)
    (orbit : ∀ x, Continuous fun g => ρ g x)
    (R : G →* Tensor) (rot : ∀ g, R g ∈ SO)
    (onto : ∀ r ∈ SO, ∃ g, R g = r)
    (geom : ∀ g x, metric (ρ g x) = rotateMetric (R g) (metric x))

variable [MeasurableInv G] [IsInvInvariant μ] [DecidableEq B]

include mul onto in
omit [DecidableEq B] in
/-- The passage from the bulk split and the two realized frames to the
projected laws does not depend on how (42) was obtained. -/
private theorem langevin_of_reduction
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (bg : ∀ g, ρ g x₀ = x₀)
    (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g y v, action D₀ F (cell 1) a b (fun t _ => ρ g (y + t • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (T : State B →ₗ[ℝ] State B) (tx : T x₀ = x₀) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (rev : ∀ y v, action D₀ F (cell 1) a b (fun t _ => T (y + (a + b - t) • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (p8 : ∀ u v : B → ℝ, u ≠ 0 ∨ v ≠ 0 → ∀ π,
      Fixed (homogeneous D₀) x₀ (gravity B).toContinuousLinearMap (state 0 0 0 u v) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D₀ F (cell V) (fun _ => x₀ + r • state 0 0 0 u v + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p0 : IsUnit (spinBlock D₀ x₀ spinZero).det) (p2 : IsUnit (spinBlock D₀ x₀ spinTwo).det)
    (reduction : BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
      Realized (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
      Realized (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom)
        (cartesian.read.comp spinTwo)) :
    BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
    (∀ y k, (D₀).first (constantJet d x₀) (constantJet d y) k = 0) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom)
      (cartesian.read.comp spinTwo) := by
  obtain ⟨bulk,scalar,tensor⟩ := reduction
  have zero := BulkDecomposition.first H smooth bulk
  have hs : volume.real (cell 1) ≠ 0 := by rw [vol 1 one_pos]; exact one_ne_zero
  let Z := spinFrames μ ρ mul orbit R rot onto geom D₀ F (cell 1) ab hs x₀ bg inv l
  have stable := lift_stability D₀ x₀ (geometry B) F cell vol p8
  have p9 : Z.P9 :=
    (spinFrames_P9 μ ρ mul orbit R rot onto geom D₀ F (cell 1) ab hs x₀ bg inv l).mpr ⟨p0,p2⟩
  have sym := time_affine D₀ F (cell 1) a b T hs rev
  have affine (g) := rotation_affine D₀ F (cell 1) a b (ρ g).toLinearEquiv.toLinearMap hs (inv g)
  have z0 : (Z.spin false).proj = ⇑(scalarMap μ ρ orbit) := by
    funext y
    change (∫ g, (1 : ℝ) • ρ g y ∂μ) = ∫ g, ρ g y ∂μ
    simp
  have twice : ∀ y, (Z.spin false).proj ((Z.spin false).proj y) = (Z.spin false).proj y := by
    rw [z0]
    exact scalar_twice μ ρ mul orbit
  refine ⟨bulk,zero,?_,?_⟩
  · rw [← z0] at scalar ⊢
    exact spin_langevin H smooth Z false (cartesian.read.comp spinZero) rfl scalar zero stable p9
      twice l tl tm comm ⟨a,b,ab,affine⟩ ab sym tx sq
  · exact spin_langevin H smooth Z true (cartesian.read.comp spinTwo) rfl tensor zero stable p9
      (tensor_twice μ ρ mul orbit R rot onto geom) l tl tm comm ⟨a,b,ab,affine⟩ ab sym tx sq

include mul onto in
/-- Under exactly the regulated hypotheses of `endpoint_reduction`, both
retained spins satisfy (111) along every existing ambient motion. In each
spin the canonical and Gram charts recover the same metric. The motion
itself and the physical justification of the tests remain separate. -/
theorem endpoint_langevin
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (bg : ∀ g, ρ g x₀ = x₀)
    (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g y v, action D₀ F (cell 1) a b (fun t _ => ρ g (y + t • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (T : State B →ₗ[ℝ] State B) (tx : T x₀ = x₀) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (rev : ∀ y v, action D₀ F (cell 1) a b (fun t _ => T (y + (a + b - t) • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (stationary : ∀ y, deriv (fun r => action D₀ F (cell 1) a b
      (fun t _ => trial x₀ y 0 (pulse a b) 0 r t)) 0 = 0)
    (pull : ∀ (k : Fin 3) y, ∀ᶠ r : ℝ in 𝓝 0,
      let path := fun t (_ : Wave) => trial x₀ y k (speed a b) 0 r t
      Tendsto (fun V => V⁻¹ * (action D₀ F (cell V) a b
        (translateHistory k (fun t => pulse a b t ^ 2) path) -
        action D₀ F (cell V) a b path)) atTop (𝓝 0))
    (p8 : ∀ u v : B → ℝ, u ≠ 0 ∨ v ≠ 0 → ∀ π,
      Fixed (homogeneous D₀) x₀ (gravity B).toContinuousLinearMap (state 0 0 0 u v) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D₀ F (cell V) (fun _ => x₀ + r • state 0 0 0 u v + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p0 : IsUnit (spinBlock D₀ x₀ spinZero).det) (p2 : IsUnit (spinBlock D₀ x₀ spinTwo).det) :
    BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
    (∀ y k, (D₀).first (constantJet d x₀) (constantJet d y) k = 0) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom)
      (cartesian.read.comp spinTwo) := by
  apply langevin_of_reduction H smooth F q p μ ρ mul orbit R rot onto geom
    cell vol ab bg l inv T tx sq tl tm comm rev p8 p0 p2
  exact endpoint_reduction H smooth F q p μ ρ mul orbit R rot onto geom
    cell vol ab bg l inv T tx sq tl tm comm rev stationary pull p8 p0 p2

include mul onto in
/-- A background-only route to the two laws. P6 is used through the
canonical equation at (13). For the shift rows one may use the rigid
generator cited at (42) on compact tests, or covariance of the background
solution under three endpoint-fixing translations with the stated lift.
The rotation and reversal tests still allow variable endpoint data. -/
theorem langevin_of_background
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (bg : ∀ g, ρ g x₀ = x₀)
    (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g y v, action D₀ F (cell 1) a b (fun t _ => ρ g (y + t • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (T : State B →ₗ[ℝ] State B) (tx : T x₀ = x₀) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (rev : ∀ y v, action D₀ F (cell 1) a b (fun t _ => T (y + (a + b - t) • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (sol : CanonicalSolution H smooth a b (fun _ => x₀))
    (translations : RigidGenerator H x₀ ∨ TranslatedBackground q p H smooth a b)
    (p8 : ∀ u v : B → ℝ, u ≠ 0 ∨ v ≠ 0 → ∀ π,
      Fixed (homogeneous D₀) x₀ (gravity B).toContinuousLinearMap (state 0 0 0 u v) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D₀ F (cell V) (fun _ => x₀ + r • state 0 0 0 u v + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p0 : IsUnit (spinBlock D₀ x₀ spinZero).det) (p2 : IsUnit (spinBlock D₀ x₀ spinTwo).det) :
    BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
    (∀ y k, (D₀).first (constantJet d x₀) (constantJet d y) k = 0) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom)
      (cartesian.read.comp spinTwo) := by
  apply langevin_of_reduction H smooth F q p μ ρ mul orbit R rot onto geom
    cell vol ab bg l inv T tx sq tl tm comm rev p8 p0 p2
  apply unrestricted_reduction μ ρ mul orbit R rot onto geom H smooth q p F cell vol ab
    bg l inv T tx sq tl tm comm rev (static_of_solution q p H smooth ab sol) _ p8 p0 p2
  left
  intro k u
  have row : euler (H k.succ) (fun _ => x₀) 0 u = 0 := by
    rcases translations with gen | cov
    · exact momentum_of_rigid_generator x₀ H smooth gen k u
    · exact momentum_of_translated_background q p H smooth ab sol cov k u
  simp [translation, row]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
