module

public import FormalizingStuff.CaldeiraLeggettGravity.Dynamics
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Vacuum coefficients, Table II, §§V.B and VII
We start with the ADM supermetric at the flat background and the
Poisson-gauge Einstein–Hilbert Lagrangians in (79). -/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.Vacuum

/-- The spatial identity u has square norm 3. The columns of T are the
five orthonormal traceless tensors in (66), in flattened coordinates. -/
theorem trace_split {I : Type} [Fintype I] (u : I → ℝ) (T : Matrix I (Fin 5) ℝ)
    (norm : u ⬝ᵥ u = 3) (tracefree : Tᵀ *ᵥ u = 0) (gram : Tᵀ * T = 1)
    (a b : ℝ) (v w : Fin 5 → ℝ) :
    (a • u + T *ᵥ v) ⬝ᵥ (b • u + T *ᵥ w) = 3 * a * b + v ⬝ᵥ w := by
  have h (z : Fin 5 → ℝ) : u ⬝ᵥ T *ᵥ z = 0 := by
    rw [← dotProduct_transpose_mulVec T z u, tracefree, dotProduct_zero]
  have hw : (T *ᵥ v) ⬝ᵥ T *ᵥ w = v ⬝ᵥ w := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec T v (T *ᵥ w), mulVec_mulVec,
      gram, one_mulVec]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, norm, h, hw, dotProduct_comm (T *ᵥ v) u]
  ring

/-- Conjugate normalization and homogeneous ADM kinetic energy (76)–(77). -/
theorem homogeneous {I : Type} [Fintype I] (u : I → ℝ) (T : Matrix I (Fin 5) ℝ)
    (norm : u ⬝ᵥ u = 3) (tracefree : Tᵀ *ᵥ u = 0) (gram : Tᵀ * T = 1)
    (κ p dφ : ℝ) (v ds : Fin 5 → ℝ) :
    let π := (p / 3) • u + T *ᵥ v
    π ⬝ᵥ (dφ • u + T *ᵥ ds) = p * dφ + v ⬝ᵥ ds ∧
    2 * κ * (π ⬝ᵥ π - (u ⬝ᵥ π) ^ 2 / 2) = -(κ / 3) * p ^ 2 + 2 * κ * ∑ d, v d ^ 2 := by
  have ht : u ⬝ᵥ T *ᵥ v = 0 := by
    rw [← dotProduct_transpose_mulVec T v u, tracefree, dotProduct_zero]
  dsimp only
  constructor
  · rw [trace_split u T norm tracefree gram]
    ring
  · rw [trace_split u T norm tracefree gram, dotProduct_add, dotProduct_smul,
      smul_eq_mul, norm, ht]
    simp only [dotProduct, sq]
    ring

def scalarL (κ k φ α v : ℝ) := (2 * (-3 * v ^ 2 + k ^ 2 * φ ^ 2 - 2 * k ^ 2 * α * φ)) / (2 * κ)
def tensorL (κ k h v : ℝ) := ((v ^ 2 - k ^ 2 * h ^ 2) / 4) / (2 * κ)
def vectorL (κ k V : ℝ) := (k ^ 2 / 2 * V ^ 2) / (2 * κ)

/-- Momenta and Legendre transforms per real component in (80)–(81).
There is no velocity in vectorL, so its Hamiltonian is −vectorL. -/
theorem legendre (κ k φ α v h w V : ℝ) (hk : κ ≠ 0) :
    let p := -6 / κ * v
    let q := 1 / (4 * κ) * w
    HasDerivAt (scalarL κ k φ α) p v ∧ HasDerivAt (tensorL κ k h) q w ∧
    p * v - scalarL κ k φ α v =
      -(κ / 12) * p ^ 2 - k ^ 2 / κ * φ ^ 2 + 2 * k ^ 2 / κ * α * φ ∧
    q * w - tensorL κ k h w = 2 * κ * q ^ 2 + k ^ 2 / (8 * κ) * h ^ 2 ∧
    -vectorL κ k V = -(k ^ 2 / (4 * κ)) * V ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert ((((((hasDerivAt_id' v).pow 2).const_mul (-3 : ℝ)).add_const
      (k ^ 2 * φ ^ 2)).sub_const (2 * k ^ 2 * α * φ)).const_mul 2).div_const (2 * κ) using 1
    · rfl
    simp
    ring
  · convert ((((hasDerivAt_id' w).pow 2).sub_const (k ^ 2 * h ^ 2)).div_const 4).div_const
      (2 * κ) using 1
    · rfl
    simp
    ring
  · unfold scalarL
    field_simp
    ring
  · unfold tensorL
    field_simp
    ring
  · unfold vectorL
    ring

/-- Mass extension by zero gives the second, noncanonical equation
without introducing an acceleration for the lapse. Substitute Δ = −k²
in (118). The component order here is (ϕ, α). -/
theorem scalar_symbol (κ k φ α acc dummy : ℝ) (hk : κ ≠ 0) :
    let D : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![-κ / 6]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![-2*k^2/κ, 2*k^2/κ; 2*k^2/κ, 0]
    (Dᵀ * K⁻¹ * D) *ᵥ ![acc, dummy] + V *ᵥ ![φ, α] =
      ![-6 / κ * acc + 2 / κ * (-k^2) * (φ - α), -2 / κ * (-k^2) * φ] := by
  have hi : (!![-κ / 6] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![-6 / κ] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
    field_simp
  dsimp only
  rw [hi]
  funext i
  fin_cases i <;> simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Coefficients of (113), (114), (119), (120), componentwise after
matching (108). The vector row is algebraic and the tensor has ω² = k². -/
theorem matched (κ k acc h : ℝ) (hk : κ ≠ 0) :
    (-2 * κ / 3)⁻¹ * acc = -3 / (2 * κ) * acc ∧
    (4 * κ)⁻¹ * acc = 1 / (4 * κ) * acc ∧
    -(k ^ 2 / (2 * κ)) * h = 1 / (2 * κ) * (-k ^ 2) * h ∧
    (4 * κ)⁻¹ * acc + k ^ 2 / (4 * κ) * h = 1 / (4 * κ) * (acc - (-k ^ 2) * h) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  ring

end FormalizingStuff.CaldeiraLeggettGravity.Vacuum
