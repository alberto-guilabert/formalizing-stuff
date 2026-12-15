module

public import FormalizingStuff.CaldeiraLeggettGravity.Stability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Real Fourier coordinates, §§IV.D and V.C and Appendix C -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace FormalizingStuff.CaldeiraLeggettGravity.RealFourier

abbrev Pair := Fin 2 → ℝ
abbrev Block := Matrix (Fin 2) (Fin 2) ℝ

def coords (z : ℂ) : Pair := ![Real.sqrt 2 * z.re, Real.sqrt 2 * z.im]
def symb (z : ℂ) : Block := !![z.re, -z.im; z.im, z.re]

theorem multiply (a z : ℂ) : symb a *ᵥ coords z = coords (a * z) := by
  funext i
  fin_cases i <;> simp [coords, symb, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Real pairing after combining the conjugate modes. -/
theorem pairing (z w : ℂ) : coords z ⬝ᵥ coords w = 2 * (conj z * w).re := by
  simp [coords, dotProduct, Fin.sum_univ_two]
  linear_combination (z.re * w.re + z.im * w.im) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem symb_mul (a b : ℂ) : symb a * symb b = symb (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symb, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem symb_pow (a : ℂ) (n : ℕ) : symb a ^ n = symb (a ^ n) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symb]
  | succ n ih => rw [pow_succ, pow_succ, ih, symb_mul]

def spatial (k : ℝ) : Block := k • !![(0 : ℝ), -1; 1, 0]

theorem spatial_eq (k : ℝ) : spatial k = symb (Complex.I * k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatial, symb]

/-- The multiindex derivative (C4)–(C5), starting with the complex Fourier
derivative rule. This includes K = 0. -/
theorem derivative (k : Fin 3 → ℝ) (K : Fin 3 → ℕ) (z : ℂ) :
    (spatial (k 0) ^ K 0 * spatial (k 1) ^ K 1 * spatial (k 2) ^ K 2) *ᵥ coords z =
      coords (((Complex.I * k 0) ^ K 0 * (Complex.I * k 1) ^ K 1 *
        (Complex.I * k 2) ^ K 2) * z) := by
  simp only [spatial_eq, symb_pow, symb_mul, multiply]

variable {J : Type*} [Fintype J]

/-- All Hessian blocks (C6)–(C11) come from this pullback, with K,L jet
indices and x,y the selected field or polarization components. -/
theorem hessian_block (D : J → Block) (H : J → J → ℝ) (x y : Pair) :
    x ⬝ᵥ (∑ K, ∑ L, H K L • ((D K)ᵀ * D L)) *ᵥ y =
      ∑ K, ∑ L, H K L * ((D K *ᵥ x) ⬝ᵥ (D L *ᵥ y)) := by
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ =>
    congrArg (H K L * ·) (dotProduct_comm _ _)

/-- Lapse and shift insert an undifferentiated multiplier, so only one
jet and a first derivative of the constraint density enter. -/
theorem multiplier_block (D : J → Block) (H : J → ℝ) (x y : Pair) :
    x ⬝ᵥ (∑ K, H K • D K) *ᵥ y = ∑ K, H K * (x ⬝ᵥ D K *ᵥ y) := by
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Localization step of footnote 9 on the real paired block. At a fixed
amplitude, f is the difference of the two quadratic densities. Only
continuity at the tested wavevector is used. -/
theorem localize {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [HasContDiffBump X] [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (k : X) (Ω : Set X) (hk : Ω ∈ 𝓝 k) (f : X → ℝ) (hc : ContinuousAt f k)
    (test : ∀ b : ContDiffBump k, Metric.closedBall k b.rOut ⊆ Ω →
      Integrable (fun y => (b y)^2 * f y) μ ∧ (∫ y, (b y)^2 * f y ∂μ) = 0) :
    f k = 0 := by
  by_contra h
  have hpos := (continuousAt_const (y := f k)).mul hc
  have hn : ∀ᶠ y in 𝓝 k, 0 < f k * f y := hpos.eventually (lt_mem_nhds (mul_self_pos.mpr h))
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hk hn)
  let b : ContDiffBump k := ⟨r / 2, r, by linarith, by linarith⟩
  obtain ⟨hi, hz⟩ := test b (fun _ hy => (hs hy).1)
  have pos : 0 < ∫ y, f k * ((b y)^2 * f y) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg _ (hi.const_mul (f k))).mpr
    · apply μ.measure_pos_of_mem_nhds
      filter_upwards [b.eventuallyEq_one, hn] with y hy hfy
      change b y = 1 at hy
      change f k * ((b y)^2 * f y) ≠ 0
      simpa [hy] using hfy.ne'
    · intro y
      change 0 ≤ f k * ((b y)^2 * f y)
      by_cases hy : b y = 0
      · simp [hy]
      have hm : y ∈ Function.support b := hy
      rw [b.support_eq] at hm
      rw [mul_left_comm]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (hs (Metric.ball_subset_closedBall hm)).2)
  rw [integral_const_mul, hz, mul_zero] at pos
  exact lt_irrefl _ pos

end FormalizingStuff.CaldeiraLeggettGravity.RealFourier
