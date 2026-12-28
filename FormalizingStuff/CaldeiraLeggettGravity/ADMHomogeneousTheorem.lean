module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMPaperSymmetries
public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslationLangevin

/-! # The homogeneous theorem for the linear field action of §IV.A

The inputs are the finite-jet ADM model, the background and its
symmetries, the physical energy tests and an explicit compatibility
condition on the spacetime action. All intermediate canonical, projection,
translation and motion inputs are discharged below.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum TensorProjection

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i)) (F : Flux B d) (cell : ℝ → Set Wave)
    (q p : B → ℝ) (R : FieldSymmetries B)

local notation "D₀" => density H smooth
local notation "x₀" => background q p
local notation "E" => homogeneous D₀

/-- Conclusions in the original coordinates and in both normalized
spin frames. The motion is a solution of the homogeneous linearized
system. Integrability into a nonlinear family is a separate question. -/
structure HomogeneousLaws : Prop where
  critical : ∀ u, fderiv ℝ E x₀ u = 0
  constraints : ∀ i, H i (canonicalJet (constantJet d x₀)) = 0
  generator : RigidGenerator H x₀
  first : ∀ y k, (D₀).first (constantJet d x₀) (constantJet d y) k = 0
  branch : ∀ z, ∃ π, RestBranch D₀ F cell x₀ z π
  stationary : ∀ z π, RestBranch D₀ F cell x₀ z π → ∀ V > 0,
    deriv (rayEnergy D₀ F cell x₀ z π V) 0 = 0
  split : BulkDecomposition D₀ x₀ R.scalar R.tensor
  motion : ∀ y t, ∃ M : AmbientMotion E x₀ (theta B) t, M.domain = Set.univ ∧ M.x 0 = y
  scalar : SpinLangevin rotationMeasure E x₀ R.T R.scalar (cartesian.read.comp spinZero)
  tensor : SpinLangevin rotationMeasure E x₀ R.T R.tensor (cartesian.read.comp spinTwo)

variable {a b : ℝ} (ab : a < b) (vol : ∀ V > 0, volume.real (cell V) = V)
    (bg : ∀ g, R.ρ g (background q p) = (background q p)) (tx : R.T (background q p) = (background q p))
    (sym : R.Invariance (density H smooth) F (cell 1) a b)
    (p6 : FieldEquations H smooth a b (fun _ _ => (background q p)))
    (p8 : StableRays (density H smooth) F cell (background q p))
    (k0 : CorrectedKinetic (density H smooth) F cell (background q p) spinZero)
    (k2 : CorrectedKinetic (density H smooth) F cell (background q p) spinTwo)
    (P : SliceAction B)

include ab vol bg tx sym p6 p8 k0 k2

/-- From invariance of relative actions. This form also applies when
the only available comparison is an asymptotic one. -/
theorem homogeneous_of_relative_action (inv : RelativeInvariance D₀ F a b cell P) :
    HomogeneousLaws H smooth F cell q p R := by
  classical
  have cov := translation_covariance_of_action P cell vol F H smooth ab inv q p
  have gen := rigid_generator_of_covariance q p H smooth ab (P.lift x₀) p6 cov
  obtain ⟨crit,values,bulk,rows,scalar,tensor⟩ :=
    langevin_of_translation_covariance H smooth F q p rotationMeasure R.ρ R.compose R.orbit
      rotationMatrix rotation_mem rotation_onto R.rotateSpace cell vol ab bg R.rotation_zero
      (R.rotate_affine D₀ F _ sym) R.T tx R.square R.reversal_zero R.reverseSpace R.commute
      (R.reverse_affine D₀ F _ sym) p6 (P.lift x₀) cov
      (stable_all_branches D₀ F cell vol x₀ p8)
      (spinBlock_of_corrected D₀ F cell vol x₀ spinZero k0)
      (spinBlock_of_corrected D₀ F cell vol x₀ spinTwo k2)
  exact ⟨crit, values, gen, rows, physical_branch D₀ F cell vol x₀ R ab bg sym crit k0 k2,
    ray_stationarity D₀ F cell vol x₀ crit, bulk, ambient_exists H smooth x₀ rows, scalar, tensor⟩

/-- Geometric invariance of the action on transformed regions suffices
when (9) is its exact representative there. -/
theorem homogeneous_of_exact_action
    (p2 : GeometricInvariance P (regionAction D₀ F a b) a b cell) :
    HomogeneousLaws H smooth F cell q p R :=
  homogeneous_of_relative_action H smooth F cell q p R ab vol bg tx sym p6 p8 k0 k2 P
    (relative_of_exact_action P _ D₀ F a b cell p2 (fun _ _ => rfl))

/-- The version allowing an endpoint functional and a bounded lateral
flux. The existence of a compatible local action on ADM histories and
the moving-region comparison are explicit hypotheses. -/
theorem homogeneous_of_geometric_action (S : GeometricAction B)
    (p2 : GeometricInvariance P S a b cell)
    {W : Type} [MeasurableSpace W] (surface : ℝ → Measure W)
    [∀ V, IsFiniteMeasure (surface V)] (area : BoundarySize surface)
    (p4 : ADMComparison P S D₀ F a b cell surface) :
    HomogeneousLaws H smooth F cell q p R :=
  homogeneous_of_relative_action H smooth F cell q p R ab vol bg tx sym p6 p8 k0 k2 P
    (relative_of_geometric_action P S D₀ F a b cell surface p2 p4 area)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
