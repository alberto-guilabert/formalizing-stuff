module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMRotations
public import FormalizingStuff.CaldeiraLeggettGravity.ADMAmbientFlow

/-! # The linear representation in (33) and the regulated symmetry (35)

Use the tensor transformations of the lapse, shift and metric only.
No momentum or bath parity is specified. The action equality ranges over
smooth homogeneous histories with arbitrary endpoint data.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum TensorProjection

/-- Linear case of M9. The rotation and reversal operators commute. -/
structure FieldSymmetries (B : Type) [Fintype B] where
  ρ : Rotation →* (State B ≃L[ℝ] State B)
  orbit : ∀ x, Continuous (fun g => ρ g x)
  T : State B →ₗ[ℝ] State B
  square : ∀ y, T (T y) = y
  commute : ∀ g y, T (ρ g y) = ρ g (T y)
  rotateLapse : ∀ g y, lapseShift (ρ g y) 0 = lapseShift y 0
  rotateShift : ∀ g y, shift (ρ g y) = rotationMatrix g *ᵥ shift y
  rotateSpace : ∀ g y, metric (ρ g y) = rotateMetric (rotationMatrix g) (metric y)
  reverseLapse : ∀ y, lapseShift (T y) 0 = lapseShift y 0
  reverseShift : ∀ y, shift (T y) = -shift y
  reverseSpace : ∀ y, metric (T y) = metric y

variable {B : Type} [Fintype B] {d : ℕ}

namespace FieldSymmetries

variable (R : FieldSymmetries B)

theorem compose (g h : Rotation) (x : State B) : R.ρ g (R.ρ h x) = R.ρ (g * h) x := by
  rw [map_mul]
  rfl

theorem rotation_zero (g : Rotation) (y : State B) (h : lapseShift y = 0) :
    lapseShift (R.ρ g y) = 0 := by
  have hs : shift y = 0 := funext fun i => congrFun h i.succ
  funext i
  cases i using Fin.cases with
  | zero => rw [R.rotateLapse, h]
  | succ i => exact congrFun (by rw [R.rotateShift, hs, mulVec_zero] : shift (R.ρ g y) = 0) i

theorem reversal_zero (y : State B) (h : lapseShift y = 0) :
    lapseShift (R.T y) = 0 := by
  have hs : shift y = 0 := funext fun i => congrFun h i.succ
  funext i
  cases i using Fin.cases with
  | zero => rw [R.reverseLapse, h]
  | succ i => exact congrFun (by rw [R.reverseShift, hs, neg_zero] : shift (R.T y) = 0) i

variable (D : Energy B d) (F : Flux B d) (s : Set Wave) {a b : ℝ}

/-- (35) for the product action on spatially constant histories.
The spatial argument in (33) drops out on these fields. -/
def Invariance (a b : ℝ) : Prop :=
  ∀ (g : Rotation) (reverse : Bool) (y : ℝ → State B), ContDiff ℝ ∞ y →
    action D F s a b (fun t _ =>
      R.ρ g (if reverse then R.T (y (a + b - t)) else y t)) =
      action D F s a b (fun t _ => y t)

theorem rotate_affine (h : R.Invariance D F s a b) (g : Rotation) (y v : State B) :
    action D F s a b (fun t _ => R.ρ g (y + t • v)) =
      action D F s a b (fun t _ => y + t • v) :=
  h g false (fun t => y + t • v) (by fun_prop)

theorem reverse_affine (h : R.Invariance D F s a b) (y v : State B) :
    action D F s a b (fun t _ => R.T (y + (a + b - t) • v)) =
      action D F s a b (fun t _ => y + t • v) := by
  have eq := h 1 true (fun t => y + t • v) (by fun_prop)
  rw [map_one] at eq
  exact eq

def scalar := scalarMap rotationMeasure R.ρ R.orbit

def tensor := tensorPart rotationMeasure R.ρ R.orbit rotationMatrix rotation_mem R.rotateSpace

end FieldSymmetries

variable (D : Energy B d) (F : Flux B d) (cell : ℝ → Set Wave)
    (vol : ∀ V > 0, volume.real (cell V) = V) (x : State B)

include vol in
/-- P7 on every homogeneous fixed-geometry branch follows from full
static criticality. The first derivative vanishes in each positive cell. -/
theorem ray_stationarity (rest : ∀ u, fderiv ℝ (homogeneous D) x u = 0)
    (z : B ⊕ B → ℝ) (π : ℝ → Metric) (hp : RestBranch D F cell x z π)
    (V : ℝ) (hV : 0 < V) : deriv (rayEnergy D F cell x z π V) 0 = 0 := by
  have fix := (restBranch_iff D F cell vol x z π).mp hp
  have first := (fixed_first (homogeneous_smooth D).contDiffAt fix).eq_of_nhds
  change deriv (fun r : ℝ => homogeneous D (x + r • bath z + gravity B (π r))) 0 =
    fderiv ℝ (homogeneous D) (x + (0 : ℝ) • bath z + gravity B (π 0)) (bath z) at first
  simp only [hp.1, zero_smul, add_zero, map_zero, rest] at first
  unfold rayEnergy cellEnergy
  simp only [hamiltonian_constant, vol V hV, deriv_const_mul_field]
  exact (congrArg (V * ·) first).trans (mul_zero V)

include vol in
/-- The two corrected momentum matrices give local zero-velocity
branches in the full six-dimensional momentum space, prior to P8. -/
theorem physical_branch (R : FieldSymmetries B) {a b : ℝ} (ab : a < b)
    (bg : ∀ g, R.ρ g x = x) (sym : R.Invariance D F (cell 1) a b)
    (rest : ∀ u, fderiv ℝ (homogeneous D) x u = 0)
    (scalar : CorrectedKinetic D F cell x spinZero)
    (tensor : CorrectedKinetic D F cell x spinTwo) (z : B ⊕ B → ℝ) :
    ∃ π, RestBranch D F cell x z π := by
  have hs : volume.real (cell 1) ≠ 0 := by rw [vol 1 one_pos]; exact one_ne_zero
  have p9 := (spinFrames_P9 rotationMeasure R.ρ R.compose R.orbit rotationMatrix rotation_mem
    rotation_onto R.rotateSpace D F (cell 1) ab hs x bg (R.rotate_affine D F _ sym)
      R.rotation_zero).mpr
    ⟨spinBlock_of_corrected D F cell vol x spinZero scalar,
      spinBlock_of_corrected D F cell vol x spinTwo tensor⟩
  have sm := (homogeneous_smooth D).contDiffAt (x := x)
  obtain ⟨π,hπ⟩ := solve_velocity sm (gravity B) (fun u => rest _) (MomentumFrames.full _ sm p9)
    (bath z)
  exact ⟨π,(restBranch_iff D F cell vol x z π).mpr hπ⟩

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
