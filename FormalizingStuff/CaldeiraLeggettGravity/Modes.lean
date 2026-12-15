module

public import FormalizingStuff.CaldeiraLeggettGravity.Canonical
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Normal modes for the stable bath

Calzada and Bargueño, arXiv:2612.14761v2, §VI.C. In this file EP is the
momentum block *after* the shear (97). U maps x to Y and W maps p to P.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped MatrixOrder

namespace FormalizingStuff.CaldeiraLeggettGravity

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Equations (101)–(103) in matrix form. -/
structure BathModes (EQ EP : Matrix B B ℝ) where
  U : Matrix B B ℝ
  W : Matrix B B ℝ
  ω : B → ℝ
  positive : ∀ i, 0 < ω i
  dual : Wᵀ * U = 1
  potential : Uᵀ * EQ * U = diagonal (fun i => ω i ^ 2)
  kinetic : Wᵀ * EP * W = 1

namespace BathModes

variable {EQ EP : Matrix B B ℝ}

/-- Construct (102) from the positive square root of EP and the orthogonal
eigenbasis of the weighted coordinate block in (101). -/
theorem exists_of_posDef (hq : EQ.PosDef) (hp : EP.PosDef) : Nonempty (BathModes EQ EP) := by
  let A := CFC.sqrt EP
  have hA : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg EP).posSemidef.isHermitian.eq
  have square : A * A = EP := CFC.sqrt_mul_sqrt_self EP hp.posSemidef.nonneg
  have unitA : IsUnit A := (CFC.isUnit_sqrt_iff EP hp.posSemidef.nonneg).mpr hp.isUnit
  have invA : A⁻¹ * A = 1 := A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp unitA)
  have weighted : (Aᵀ * EQ * A).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hq.conjTranspose_mul_mul_same (B := A) (mulVec_injective_iff_isUnit.mpr unitA)
  let O : Matrix B B ℝ := weighted.1.eigenvectorUnitary
  have orth : Oᵀ * O = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self weighted.1.eigenvectorUnitary
  have diag : Oᵀ * (Aᵀ * EQ * A) * O = diagonal weighted.1.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      weighted.1.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨⟨A * O, A⁻¹ * O, fun i => Real.sqrt (weighted.1.eigenvalues i),
    fun i => Real.sqrt_pos.2 (weighted.eigenvalues_pos i), ?_, ?_, ?_⟩⟩
  · rw [transpose_mul, transpose_nonsing_inv, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc A⁻¹ A, invA, Matrix.one_mul, orth]
  · have sqω : (fun i => Real.sqrt (weighted.1.eigenvalues i) ^ 2) =
        weighted.1.eigenvalues := funext fun i => Real.sq_sqrt (weighted.eigenvalues_pos i).le
    rw [transpose_mul, sqω]
    simpa only [Matrix.mul_assoc] using diag
  · have normalize : A⁻¹ * EP * A⁻¹ = 1 := by
      calc
        _ = A⁻¹ * (A * A) * A⁻¹ := by rw [square]
        _ = 1 := by
          rw [← Matrix.mul_assoc, invA, Matrix.one_mul,
            A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp unitA)]
    rw [transpose_mul, transpose_nonsing_inv, hA, ← Matrix.mul_assoc,
      Matrix.mul_assoc Oᵀ A⁻¹, Matrix.mul_assoc Oᵀ _ A⁻¹, normalize, Matrix.mul_one, orth]

variable (m : BathModes EQ EP)

/-- Every bath coordinate has an oscillator representative. -/
theorem right_dual : m.U * m.Wᵀ = 1 := mul_eq_one_comm.mp m.dual

theorem right_dual_transpose : m.W * m.Uᵀ = 1 := by
  simpa using congrArg Matrix.transpose m.right_dual

/-- The bath change of coordinates preserves the canonical one-form. -/
theorem oneForm (p dx : B → ℝ) : (m.W *ᵥ p) ⬝ᵥ m.U *ᵥ dx = p ⬝ᵥ dx := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec, m.dual, one_mulVec]

omit [DecidableEq B] in
private theorem pullback (A E : Matrix B B ℝ) (x : B → ℝ) :
    (A *ᵥ x) ⬝ᵥ E *ᵥ A *ᵥ x = x ⬝ᵥ (Aᵀ * E * A) *ᵥ x := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

/-- Equation (103), including all finite bath modes. -/
theorem energy (x p : B → ℝ) :
    ((m.U *ᵥ x) ⬝ᵥ EQ *ᵥ m.U *ᵥ x) / 2 + ((m.W *ᵥ p) ⬝ᵥ EP *ᵥ m.W *ᵥ p) / 2 =
      (∑ i, (p i ^ 2 + m.ω i ^ 2 * x i ^ 2)) / 2 := by
  rw [pullback, pullback, m.potential, m.kinetic, one_mulVec, ← add_div]
  congr 1
  simp only [dotProduct, mulVec_diagonal, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Inverse squared frequencies used in the static response (107). -/
def invSquares : Matrix B B ℝ := diagonal fun i => (m.ω i ^ 2)⁻¹

/-- The static bath response is independent of the normal-mode basis. -/
theorem response : m.U * m.invSquares * m.Uᵀ = EQ⁻¹ := by
  have cancel : m.invSquares * diagonal (fun i => m.ω i ^ 2) = 1 := by
    rw [invSquares, diagonal_mul_diagonal]
    have hz (i : B) : m.ω i ^ 2 ≠ 0 := pow_ne_zero _ (m.positive i).ne'
    simp [hz]
  have left : (m.U * m.invSquares * m.Uᵀ * EQ) * m.U = m.U := by
    calc
      _ = m.U * (m.invSquares * (m.Uᵀ * EQ * m.U)) := by simp only [Matrix.mul_assoc]
      _ = m.U := by rw [m.potential, cancel, Matrix.mul_one]
  symm
  apply Matrix.inv_eq_left_inv
  have h := congrArg (fun A => A * m.Wᵀ) left
  simpa only [Matrix.mul_assoc, m.right_dual, Matrix.mul_one] using h

end BathModes
end FormalizingStuff.CaldeiraLeggettGravity
