module

public import FormalizingStuff.CaldeiraLeggettGravity.SpinTwo
import Mathlib.Tactic.Linarith

/-! # Homogeneous gravitational kinetic operator

The coordinate map is an isometry for the trace pairing. It concerns the
space of symmetric tensors only and does not constrain the kinetic Hessian.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
open Variation

structure Coordinates (C : Type) [Fintype C] where
  read : Tensor →ₗ[ℝ] (C → ℝ)
  write : (C → ℝ) →ₗ[ℝ] Tensor
  sym : ∀ v, (write v)ᵀ = write v
  left : ∀ A, Aᵀ = A → write (read A) = A
  right : ∀ v, read (write v) = v
  ortho : ∀ u v, (write u * write v).trace = u ⬝ᵥ v

variable {C : Type} [Fintype C] (e : Coordinates C)

namespace Coordinates

def operator (K : Matrix C C ℝ) : Tensor →ₗ[ℝ] Tensor :=
  e.write.comp (K.mulVecLin.comp e.read)

theorem pairing (K : Matrix C C ℝ) (X Y : Tensor) (sx : Xᵀ = X) :
    (X * e.operator K Y).trace = e.read X ⬝ᵥ K *ᵥ e.read Y := by
  simpa only [e.left X sx] using! e.ortho (e.read X) (K *ᵥ e.read Y)

include e in
theorem separate (X Y : Tensor) (sx : Xᵀ = X) (sy : Yᵀ = Y)
    (h : ∀ V : Tensor, Vᵀ = V → (V * X).trace = (V * Y).trace) : X = Y := by
  have he (v) : v ⬝ᵥ e.read X = v ⬝ᵥ e.read Y := by
    rw [← e.ortho, ← e.ortho, e.left X sx, e.left Y sy]
    exact h _ (e.sym v)
  have hz : (e.read X - e.read Y) ⬝ᵥ (e.read X - e.read Y) = 0 := by
    rw [dotProduct_sub, he, sub_self]
  have eq := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)
  rw [← e.left X sx, ← e.left Y sy, eq]

theorem injective [DecidableEq C] {K : Matrix C C ℝ} (hk : IsUnit K.det)
    (X : Tensor) (sx : Xᵀ = X) (hz : e.operator K X = 0) : X = 0 := by
  have he : K *ᵥ e.read X = 0 := by
    rw [← e.right (K *ᵥ e.read X), show e.write (K *ᵥ e.read X) = 0 from hz, map_zero]
  have hu := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det K).mpr hk)
  have hr : e.read X = 0 := hu (he.trans (mulVec_zero K).symm)
  rw [← e.left X sx, hr, map_zero]

end Coordinates

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [DecidableEq C]
    (D : ADM E J) (b : E) (A : (C → ℝ) →ₗ[ℝ] E)

/-- Corrected kinetic block in homogeneous momentum coordinates. -/
def kinetic := Frame.block (hessian D.energy b) A A

/-- Rotation of a homogeneous configuration, before differentiating the
action. The last field is the tensor transformation of the momentum
in the unmixed chart of Appendix B. -/
structure RotationData (e : Coordinates C) (D : ADM E J) (b : E) (A : (C → ℝ) →ₗ[ℝ] E) where
  θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  start : ℝ
  stop : ℝ
  time : start < stop
  act : Tensor → E →ₗ[ℝ] E
  action : ∀ R ∈ SO, AffineSymmetry D.energy θ (act R) 1 start stop
  background : ∀ R ∈ SO, act R b = b
  momentum : ∀ R ∈ SO, ∀ X : Tensor, Xᵀ = X → act R (A (e.read X)) = A (e.read (rotate R X))

namespace RotationData
variable {e D b A} (r : RotationData e D b A)
include r

omit [DecidableEq C] in
theorem bilinear (R : Tensor) (hR : R ∈ SO) (x y : E) :
    hessian D.energy b (r.act R x) (r.act R y) = hessian D.energy b x y := by
  have hc := D.smooth.contDiffAt (x := b)
  let B := hessian D.energy b
  have inv (v : E) : B (r.act R v) (r.act R v) = B v v := by
    apply Variation.invariance hc
    apply Eventually.of_forall
    intro t
    simpa only [map_add, map_smul, r.background R hR] using
      (r.action R hR).static r.time (b + t • v)
  have add := inv (x + y)
  simp only [map_add, add_apply] at add
  have sym : ∀ a c, B a c = B c a := Variation.symmetric hc
  rw [sym (r.act R y) (r.act R x), sym y x, inv x, inv y] at add
  change B _ _ = B _ _
  linarith only [add]

/-- Covariance follows from the density-level action test. In particular
the kinetic operator is not supplied with an equivariance certificate. -/
theorem covariance (R : Tensor) (hR : R ∈ SO) (X : Tensor) (sx : Xᵀ = X) :
    e.operator (kinetic D b A) (rotate R X) = rotate R (e.operator (kinetic D b A) X) := by
  let K := kinetic D b A
  have hrot : R * Rᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).mp ((mem_specialOrthogonalGroup_iff.mp hR).1)
  have hs (X : Tensor) : (e.operator K X)ᵀ = e.operator K X := e.sym _
  apply e.separate _ _ (hs _) (by
    rw [rotate, transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc])
  intro V sv
  let W := Rᵀ * V * R
  have sw : Wᵀ = W := by simp [W, sv, Matrix.mul_assoc]
  have hw : rotate R W = V := by
    unfold rotate W
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hrot, Matrix.one_mul, Matrix.mul_assoc,
      hrot, Matrix.mul_one]
  have hb := r.bilinear R hR (A (e.read W)) (A (e.read X))
  rw [r.momentum R hR W sw, r.momentum R hR X sx, hw] at hb
  have ht : (V * rotate R (e.operator K X)).trace = (W * e.operator K X).trace := by
    simp only [rotate, W, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ Rᵀ]
    simp only [Matrix.mul_assoc]
  rw [ht, e.pairing _ _ _ sv, e.pairing _ _ _ sw]
  unfold K kinetic
  rw [Frame.pairing, Frame.pairing]
  exact hb

end RotationData

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]
    {μ : MeasureTheory.Measure G} [MeasureTheory.Measure.IsInvInvariant μ]
    [CompleteSpace E]

/-- P9 is used on a covering homogeneous decomposition. The trace
and spin-2 blocks both enter the proof of the full determinant. -/
theorem spin_injective {D : ADM E J} {b : E} {A : (C → ℝ) →ₗ[ℝ] E}
    (frames : MomentumFrames μ D.energy b A) (p9 : frames.P9)
    (X : Tensor) (sx : Xᵀ = X) (_ : X.trace = 0) (h : e.operator (kinetic D b A) X = 0) :
    X = 0 := e.injective (frames.full D.smooth.contDiffAt p9) X sx h

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
