module

public import FormalizingStuff.CaldeiraLeggettGravity.KineticCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concrete homogeneous momentum coordinates

Use one orthonormal basis for the six real momentum coordinates and
separate, possibly unnormalized, bases for the two homogeneous P9 tests.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
open Variation

def pack : Tensor →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun X := ![X 0 0, X 1 1, X 2 2, Real.sqrt 2 * X 0 1, Real.sqrt 2 * X 0 2, Real.sqrt 2 * X 1 2]
  map_add' := by intro X Y; ext i; fin_cases i <;> simp [mul_add]
  map_smul' := by intro a X; ext i; fin_cases i <;> simp [mul_left_comm]

def unpack : (Fin 6 → ℝ) →ₗ[ℝ] Tensor where
  toFun v := !![v 0, v 3 / Real.sqrt 2, v 4 / Real.sqrt 2;
                v 3 / Real.sqrt 2, v 1, v 5 / Real.sqrt 2;
                v 4 / Real.sqrt 2, v 5 / Real.sqrt 2, v 2]
  map_add' := by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_div]
  map_smul' := by
    intro a x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_div_assoc]

/-- Diagonal entries followed by the upper triangle scaled by √2. -/
def cartesian : Coordinates (Fin 6) where
  read := pack
  write := unpack
  sym := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  left := by
    intro X sx
    have h (i j) : X i j = X j i := congrArg (fun A : Tensor => A j i) sx
    have nz : Real.sqrt 2 ≠ 0 := by positivity
    ext i j
    specialize h i j
    fin_cases i <;> fin_cases j <;> simp [unpack, pack, nz, mul_div_cancel_left₀] at h ⊢ <;>
      exact h.symm
  right := by
    intro v
    have nz : Real.sqrt 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp [pack, unpack, mul_div_cancel₀, nz]
  ortho := by
    intro u v
    have rt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp [unpack, Matrix.trace, dotProduct, Fin.sum_univ_succ,
      div_mul_div_comm, rt]
    ring

/-- Independent trace and trace-free insertions before taking derivatives. -/
def spinZero : (Fin 1 → ℝ) →ₗ[ℝ] Tensor where
  toFun v := v 0 • (1 : Tensor)
  map_add' := by intro x y; simp [add_smul]
  map_smul' := by intro a x; simp [mul_smul]

def spinTwo : (Fin 5 → ℝ) →ₗ[ℝ] Tensor where
  toFun v := !![v 0, v 2, v 3; v 2, v 1, v 4; v 3, v 4, -v 0 - v 1]
  map_add' := by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  map_smul' := by
    intro a x
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

theorem spinTwo_range (X : Tensor) :
    (∃ v, spinTwo v = X) ↔ Xᵀ = X ∧ X.trace = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · simp [spinTwo, trace, Fin.sum_univ_succ]
  · rintro ⟨sx,tr⟩
    refine ⟨![X 0 0, X 1 1, X 0 1, X 0 2, X 1 2], ?_⟩
    have h (i j) : X i j = X j i := congrArg (fun A : Tensor => A j i) sx
    simp [trace, Fin.sum_univ_succ] at tr
    ext i j
    specialize h i j
    fin_cases i <;> fin_cases j <;> simp [spinTwo] at h ⊢ <;> linarith

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
