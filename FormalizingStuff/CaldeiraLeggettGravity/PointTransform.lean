module

public import FormalizingStuff.CaldeiraLeggettGravity.Canonical
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Symmetry of the canonical one-form, Appendix B.2 -/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity

variable {I J N : Type} [Fintype I] [Fintype J] [Fintype N]

private theorem pairing_ext (A B : Matrix I J ℝ)
    (h : ∀ x y, x ⬝ᵥ A *ᵥ y = x ⬝ᵥ B *ᵥ y) : A = B := by
  classical
  ext i j
  simpa [mulVec, dotProduct_single_one] using h (Pi.single i 1) (Pi.single j 1)

private theorem pairing_trans (A : Matrix I J ℝ) (B : Matrix I N ℝ)
    (x : J → ℝ) (y : N → ℝ) :
    x ⬝ᵥ (Aᵀ * B) *ᵥ y = (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

/-- No mixing with lapse and shift is possible. Assume only the signed
one-form identity of (B8) on values and increments. -/
theorem point_transform [DecidableEq I] (a b c d : Matrix I I ℝ) (e f : Matrix I N ℝ)
    (ε : ℝ) (sign : ε = 1 ∨ ε = -1)
    (pres : ∀ q p l dq dp dl,
      (c *ᵥ q + d *ᵥ p + f *ᵥ l) ⬝ᵥ (a *ᵥ dq + b *ᵥ dp + e *ᵥ dl) = ε * (p ⬝ᵥ dq)) :
    IsUnit a ∧ d = ε • a⁻¹ᵀ ∧ b = 0 ∧ e = 0 ∧ c = 0 ∧ f = 0 := by
  have da : dᵀ * a = ε • (1 : Matrix I I ℝ) := by
    apply pairing_ext
    intro p dq
    rw [pairing_trans]
    simpa [smul_mulVec] using pres 0 p 0 dq 0 0
  have db : dᵀ * b = 0 := by
    apply pairing_ext
    intro p dp
    rw [pairing_trans]
    simpa using pres 0 p 0 0 dp 0
  have de : dᵀ * e = 0 := by
    apply pairing_ext
    intro p dl
    rw [pairing_trans]
    simpa using pres 0 p 0 0 0 dl
  have ca : cᵀ * a = 0 := by
    apply pairing_ext
    intro q dq
    rw [pairing_trans]
    simpa using pres q 0 0 dq 0 0
  have fa : fᵀ * a = 0 := by
    apply pairing_ext
    intro l dq
    rw [pairing_trans]
    simpa using pres 0 0 l dq 0 0
  have left : (ε • dᵀ) * a = 1 := by
    rw [Matrix.smul_mul, da]
    rcases sign with rfl | rfl <;> simp
  have right : a * (ε • dᵀ) = 1 := mul_eq_one_comm.mp left
  refine ⟨⟨⟨a, ε • dᵀ, right, left⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.inv_eq_left_inv left, transpose_smul, transpose_transpose]
    rcases sign with rfl | rfl <;> simp
  · rw [← one_mul b, ← right, Matrix.mul_assoc, Matrix.smul_mul, db, smul_zero, Matrix.mul_zero]
  · rw [← Matrix.one_mul e, ← right, Matrix.mul_assoc, Matrix.smul_mul, de, smul_zero, Matrix.mul_zero]
  · apply transpose_injective
    rw [← Matrix.mul_one cᵀ, ← right, ← Matrix.mul_assoc, ca, Matrix.zero_mul, transpose_zero]
  · apply transpose_injective
    rw [← Matrix.mul_one fᵀ, ← right, ← Matrix.mul_assoc, fa, Matrix.zero_mul, transpose_zero]

/-- The canonical shift (B12) leaves the one-form fixed. -/
theorem graph_oneForm (L : Matrix J I ℝ) (π dh : I → ℝ) (p dq : J → ℝ) :
    (π + Lᵀ *ᵥ p) ⬝ᵥ dh + p ⬝ᵥ (dq - L *ᵥ dh) = π ⬝ᵥ dh + p ⬝ᵥ dq := by
  rw [add_dotProduct, dotProduct_sub, dotProduct_comm (Lᵀ *ᵥ p), dotProduct_transpose_mulVec]
  abel

/-- The parity-changing exchange used before (90) is symplectic.
Its one-form differs by the exact differential −d(qp). -/
theorem parity_exchange (q p dq dp ε : ℝ) :
    (-ε * p, -(ε * q)) = (-ε * p, -(-ε) * (-q)) ∧
    (-q) * dp = p * dq - (p * dq + q * dp) := by
  refine ⟨Prod.ext ?_ ?_, ?_⟩ <;> simp

end FormalizingStuff.CaldeiraLeggettGravity
