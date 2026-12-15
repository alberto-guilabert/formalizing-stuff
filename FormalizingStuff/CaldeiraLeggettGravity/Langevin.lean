module

public import FormalizingStuff.CaldeiraLeggettGravity.Hamiltonian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite-mode reservoir elimination, equations (110)–(112)

All trajectory hypotheses are local to the interval of integration. A real
weak matrix element of a linear operator equation obeys the same identity.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Real
namespace FormalizingStuff.CaldeiraLeggettGravity

/-- Duhamel identity in displaced coordinates. Only the projected metric
velocity divided by ω² and multiplied by the propagator must be integrable. -/
theorem oscillator_elimination {ω t : ℝ} (hω : ω ≠ 0)
    (a v x p : ℝ → ℝ)
    (ha : ∀ u ∈ Set.uIcc 0 t, HasDerivAt a (v u) u)
    (hx : ∀ u ∈ Set.uIcc 0 t, HasDerivAt x (p u) u)
    (hp : ∀ u ∈ Set.uIcc 0 t, HasDerivAt p (a u - ω ^ 2 * x u) u)
    (hi : IntervalIntegrable (fun u => cos (ω * (t - u)) / ω ^ 2 * v u) volume 0 t) :
    x t - a t / ω ^ 2 + (∫ u in (0 : ℝ)..t, cos (ω * (t - u)) / ω ^ 2 * v u) =
      cos (ω * t) * (x 0 - a 0 / ω ^ 2) + sin (ω * t) / ω * p 0 := by
  let F := fun u => cos (ω * (t - u)) * (x u - a u / ω ^ 2) +
    sin (ω * (t - u)) / ω * p u
  have hd (u) (hu : u ∈ Set.uIcc 0 t) :
      HasDerivAt F (-(cos (ω * (t - u)) / ω ^ 2 * v u)) u := by
    have d := ((hasDerivAt_id' u).const_sub t).const_mul ω
    convert (d.cos.fun_mul ((hx u hu).fun_sub ((ha u hu).div_const (ω ^ 2)))).fun_add
      ((d.sin.div_const ω).fun_mul (hp u hu)) using 1
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.neg
  simp only [F, intervalIntegral.integral_neg, sub_self, mul_zero, cos_zero, one_mul,
    sin_zero, zero_div, zero_mul, add_zero, sub_zero] at he
  linarith only [he]

variable {M B : Type} [Fintype B]

/-- Integrate a test function against one entry of the atomic measure J in (110). -/
def spectralPair (c : Matrix M B ℝ) (ω : B → ℝ) (i k : M) (f : ℝ → ℝ) : ℝ :=
  π / 2 * ∑ j, c i j * c k j / ω j * f (ω j)

def damping (c : Matrix M B ℝ) (ω : B → ℝ) (τ : ℝ) : Matrix M M ℝ :=
  Matrix.of fun i k => ∑ j, c i j * (cos (ω j * τ) / ω j ^ 2 * c k j)

theorem damping_spectral (c : Matrix M B ℝ) (ω : B → ℝ) (τ : ℝ) (i k : M) :
    damping c ω τ i k = 2 / π * spectralPair c ω i k (fun w => cos (w * τ) / w) := by
  unfold spectralPair damping
  rw [← mul_assoc, show 2 / π * (π / 2) = 1 by field_simp, one_mul, of_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv]
  ring

variable [Fintype M]

theorem damping_apply (c : Matrix M B ℝ) (ω : B → ℝ) (τ : ℝ) (v : M → ℝ) (i : M) :
    (damping c ω τ *ᵥ v) i =
      ∑ j, c i j * (cos (ω j * τ) / ω j ^ 2 * (cᵀ *ᵥ v) j) := by
  simp only [damping, mulVec, dotProduct, of_apply, transpose_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def initialForce (c : Matrix M B ℝ) (ω : B → ℝ) (h₀ : M → ℝ)
    (x₀ p₀ : B → ℝ) (t : ℝ) (i : M) : ℝ :=
  ∑ j, c i j * (cos (ω j * t) * (x₀ j - (cᵀ *ᵥ h₀) j / ω j ^ 2) +
    sin (ω j * t) / ω j * p₀ j)

/-- The bath variables disappear from the metric equation except at time zero.
The input balance is the metric equation of motion at t, with the bath still
present. In particular no inverse of the extended mass matrix is required. -/
theorem metric_gle (c : Matrix M B ℝ) (ω : B → ℝ) (hω : ∀ j, ω j ≠ 0)
    (mass V : Matrix M M ℝ) (h v : ℝ → M → ℝ) (acc : M → ℝ) (x p : ℝ → B → ℝ)
    (t : ℝ)
    (dh : ∀ u ∈ Set.uIcc 0 t, ∀ i, HasDerivAt (fun s => h s i) (v u i) u)
    (dx : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun s => x s j) (p u j) u)
    (dp : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun s => p s j)
      ((cᵀ *ᵥ h u) j - ω j ^ 2 * x u j) u)
    (hint : ∀ j, IntervalIntegrable
      (fun s => cos (ω j * (t - s)) / ω j ^ 2 * (cᵀ *ᵥ v s) j) volume 0 t)
    (balance : mass *ᵥ acc + V *ᵥ h t =
      c *ᵥ (fun j => x t j - (cᵀ *ᵥ h t) j / ω j ^ 2)) (i : M) :
    (mass *ᵥ acc + V *ᵥ h t) i + (∫ s in (0 : ℝ)..t, (damping c ω (t - s) *ᵥ v s) i) =
      initialForce c ω (h 0) (x 0) (p 0) t i := by
  let f := fun j s => cos (ω j * (t - s)) / ω j ^ 2 * (cᵀ *ᵥ v s) j
  have hsum := intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j s => c i j * f j s) (fun j _ => (hint j).const_mul (c i j))
  simp_rw [damping_apply, balance]
  unfold f at hsum
  rw [hsum, mulVec_apply, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have da (u) (hu : u ∈ Set.uIcc 0 t) :
      HasDerivAt (fun s => (cᵀ *ᵥ h s) j) ((cᵀ *ᵥ v u) j) u := by
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun k s => c k j * h s k) (A' := fun k => c k j * v u k)
      (fun k _ => (dh u hu k).const_mul (c k j))
  rw [show c.row i j = c i j from rfl, intervalIntegral.integral_const_mul, ← mul_add]
  exact congrArg (c i j * ·) (oscillator_elimination (hω j)
    (fun s => (cᵀ *ᵥ h s) j) (fun s => (cᵀ *ᵥ v s) j) (fun s => x s j)
    (fun s => p s j) da (fun u hu => dx u hu j) (fun u hu => dp u hu j) (hint j))

end FormalizingStuff.CaldeiraLeggettGravity
