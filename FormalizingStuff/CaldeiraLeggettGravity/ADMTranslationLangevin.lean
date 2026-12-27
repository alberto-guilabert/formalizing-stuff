module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslationOrbit

/-! # The homogeneous Langevin laws from a local action of translations -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum TensorProjection

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i))

local notation "D₀" => density H smooth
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
/-- From the pointwise field equations at (13) and local translation
covariance, derive the background constraint values, the four rows of
(42), and both instances of (111) along existing ambient motions.
The remaining symmetry, stability and kinetic tests are unchanged. -/
theorem langevin_of_translation_covariance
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
    (p6 : FieldEquations H smooth a b (fun _ _ => x₀))
    (L : TranslationLift x₀) (cov : TranslationCovariance q p H smooth L a b)
    (p8 : ∀ u v : B → ℝ, u ≠ 0 ∨ v ≠ 0 → ∀ π,
      Fixed (homogeneous D₀) x₀ (gravity B).toContinuousLinearMap (state 0 0 0 u v) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D₀ F (cell V) (fun _ => x₀ + r • state 0 0 0 u v + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p0 : IsUnit (spinBlock D₀ x₀ spinZero).det) (p2 : IsUnit (spinBlock D₀ x₀ spinTwo).det) :
    (∀ u, fderiv ℝ (homogeneous D₀) x₀ u = 0) ∧
    (∀ i, H i (canonicalJet (constantJet d x₀)) = 0) ∧
    BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
    (∀ y k, (D₀).first (constantJet d x₀) (constantJet d y) k = 0) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom)
      (cartesian.read.comp spinTwo) := by
  obtain ⟨critical, constraints⟩ := critical_of_field_equations H smooth ab p6
  refine ⟨critical, constraints, ?_⟩
  exact langevin_of_background H smooth F q p μ ρ mul orbit R rot onto geom
    cell vol ab bg l inv T tx sq tl tm comm rev (canonical_of_field_equations H smooth p6)
    (.inl (rigid_generator_of_covariance q p H smooth ab L p6 cov)) p8 p0 p2

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
