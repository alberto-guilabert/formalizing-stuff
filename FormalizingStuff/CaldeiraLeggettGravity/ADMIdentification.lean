module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMMomentum

/-! # Homogeneous columns of the physical momentum symbol

The unprojected insertion is the actual jet of a pure gravitational
momentum. Both homogeneous P9 tests use that insertion. The known
metric action and (35) give the tensor transformation on momentum rays.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability SpatialMomentum Variation

variable {B : Type} [Fintype B] {d : ℕ}

def insert (B : Type) [Fintype B] (d : ℕ) : Metric →ₗ[ℝ] Jets B d :=
  (constantJet d).toLinearMap.comp (gravity B)

theorem insert_eq (u : Metric) (y : Wave) :
    insert B d u = jets d (fun _ => gravity B u) y := (jets_constant _ _).symm

def valueMap (B : Type) (d : ℕ) : Jets B d →ₗ[ℝ] State B where
  toFun := value
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def jetTheta (B : Type) [Fintype B] (d : ℕ) : Jets B d →ₗ[ℝ] Jets B d →ₗ[ℝ] ℝ where
  toFun x := (theta B (value x)).comp (valueMap B d)
  map_add' := by
    intro x y
    ext z
    change theta B (value x + value y) (value z) = _
    rw [map_add]; rfl
  map_smul' := by
    intro t x
    ext z
    change theta B (t • value x) (value z) = _
    rw [map_smul]; rfl

variable (D : Energy B d) (x : State B)

/-- The cell family is indexed by volume as in (16). Only the unit
cell is needed to obtain the density identity on homogeneous histories. -/
def rotations (F : Flux B d) (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (ρ : Tensor → State B ≃ₗ[ℝ] State B)
    (bg : ∀ R ∈ SO, ρ R x = x)
    (l : ∀ R ∈ SO, ∀ y, lapseShift y = 0 → lapseShift (ρ R y) = 0)
    (geom : ∀ R ∈ SO, ∀ y, metric (ρ R y) = rotateMetric R (metric y))
    (inv : ∀ R ∈ SO, ∀ y v, action D F (cell 1) a b (fun t _ => ρ R (y + t • v)) =
      action D F (cell 1) a b (fun t _ => y + t • v)) :
    RotationData cartesian D (constantJet d x) (insert B d) := by
  let g : Regulator (Jets B d) :=
    { θ := jetTheta B d, start := a, stop := b, time := ab, cell := cell
      finite := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
        exact (vol V hV).symm ▸ hV.ne' }
  have sym (R) (hr : R ∈ SO) : AffineSymmetry (homogeneous D) (theta B)
      (ρ R).toLinearMap 1 a b :=
    rotation_affine D F (cell 1) a b _ (by rw [vol 1 one_pos]; exact one_ne_zero) (inv R hr)
  have ray (t : ℝ) (u : Metric) :
      constantJet d x + t • insert B d u = constantJet d (x + t • gravity B u) := by
    rw [map_add, map_smul]; rfl
  refine { regulator := g
           act := fun R Z => constantJet d (ρ R (value Z))
           action := ?_
           momentum := ?_ }
  · intro R hr X _
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [ray, value_constant]
    exact (g.static_iff D _ _).mpr ((sym R hr).static ab _)
  · intro R hr X sx
    apply Eventually.of_forall
    intro t
    have h : ρ R (gravity B (cartesian.read X)) = gravity B (cartesian.read (rotate R X)) := by
      have hv := rotate_gravity ab (sym R hr) (ρ R).surjective hr (l R hr) (geom R hr)
        (cartesian.read X)
      rw [rotateMetric, cartesian.left X sx] at hv
      exact hv
    rw [ray, ray, value_constant, map_add, map_smul, bg R hr, h]

variable {U : Type} [Fintype U] [DecidableEq U]

/-- P9 is read on the momentum submatrix of (87). It is independent
of the metric and bath columns used to complete the sector. -/
def spinBlock (L : (U → ℝ) →ₗ[ℝ] Tensor) :=
  Frame.block (hessian (homogeneous D) x) ((gravity B).comp (cartesian.read.comp L))
    ((gravity B).comp (cartesian.read.comp L))

theorem test (L : (U → ℝ) →ₗ[ℝ] Tensor) (p9 : IsUnit (spinBlock D x L).det) :
    kineticTest cartesian D (constantJet d x) (insert B d) L := by
  unfold kineticTest
  have he : hessian (homogeneous D) x = hessian (fun y => 1 * D.energy (constantJet d y)) x :=
    by simp only [one_mul]; rfl
  have eq : spinBlock D x L = Frame.block (hessian D.energy (constantJet d x))
      ((insert B d).comp (cartesian.read.comp L)) ((insert B d).comp (cartesian.read.comp L)) := by
    rw [spinBlock, he]
    ext i j
    rw [Frame.block, Frame.block, of_apply, of_apply, homogeneous_pullback, one_mul]
    rfl
  rw [eq] at p9
  exact p9

theorem full (rot : RotationData cartesian D (constantJet d x) (insert B d))
    (p0 : IsUnit (spinBlock D x spinZero).det)
    (p2 : IsUnit (spinBlock D x spinTwo).det) :
    IsUnit (Frame.block (hessian (homogeneous D) x) (gravity B) (gravity B)).det := by
  have he : hessian (homogeneous D) x = hessian (fun y => 1 * D.energy (constantJet d y)) x :=
    by simp only [one_mul]; rfl
  have eq : Frame.block (hessian (homogeneous D) x) (gravity B) (gravity B) =
      kinetic D (constantJet d x) (insert B d) := by
    rw [he]
    ext i j
    rw [kinetic, Frame.block, Frame.block, of_apply, of_apply, homogeneous_pullback, one_mul]
    rfl
  rw [eq]
  exact rot.full (test D x _ p0) (test D x _ p2)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
