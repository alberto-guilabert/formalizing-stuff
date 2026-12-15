module

public import FormalizingStuff.CaldeiraLeggettGravity.Langevin
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Thermal force moments in an unconstrained finite sector, §VIII.C

X is the displaced initial position, Y is initial momentum divided by
frequency. The real bilinear form is the ordered complex second moment,
so its antisymmetric part is retained. No trace-class assertion is made.
-/

@[expose] public section
noncomputable section
open Real
namespace FormalizingStuff.CaldeiraLeggettGravity.Thermal

variable {R B : Type*} [AddCommGroup R] [Module ℝ R] [Fintype B]

def mode (X Y : B → R) (ω : B → ℝ) (t : ℝ) (j : B) :=
  cos (ω j * t) • X j + sin (ω j * t) • Y j

def force (X Y : B → R) (ω c : B → ℝ) (t : ℝ) :=
  ∑ j, c j • mode X Y ω t j

theorem mean_zero (X Y : B → R) (ω c : B → ℝ) (t : ℝ)
    (mean : R →ₗ[ℝ] ℂ) (hx : ∀ j, mean (X j) = 0) (hy : ∀ j, mean (Y j) = 0) :
    mean (force X Y ω c t) = 0 := by
  simp [force, mode, map_sum, hx, hy]

/-- In (143), w j = ℏ δν / (2 ω j) and θ j = coth (βℏω j / 2).
The four input moments are those of independent canonical thermal
oscillators. No independence between the two force times is assumed. -/
theorem ordered_correlation [DecidableEq B] (X Y : B → R) (ω c d w θ : B → ℝ)
    (M : R →ₗ[ℝ] R →ₗ[ℝ] ℂ)
    (xx : ∀ i j, M (X i) (X j) = if i = j then (w i : ℂ) * θ i else 0)
    (yy : ∀ i j, M (Y i) (Y j) = if i = j then (w i : ℂ) * θ i else 0)
    (xy : ∀ i j, M (X i) (Y j) = if i = j then (w i : ℂ) * Complex.I else 0)
    (yx : ∀ i j, M (Y i) (X j) = if i = j then -(w i : ℂ) * Complex.I else 0)
    (t s : ℝ) :
    M (force X Y ω c t) (force X Y ω d s) =
      ∑ j, (c j : ℂ) * d j * w j *
        (θ j * (cos (ω j * (t - s)) : ℂ) - Complex.I * sin (ω j * (t - s))) := by
  unfold force
  rw [map_sum M, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [mode, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, xx, yy, xy, yx,
      ite_true, Complex.real_smul, mul_sub (ω i), Real.cos_sub, Real.sin_sub,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  · intro j _ hji
    simp [mode, xx, yy, xy, yx, Ne.symm hji]

/-- The volume factor in (126) factors out of the entire finite covariance. -/
theorem volume_factor (V : ℝ) (a : B → ℂ) :
    (∑ j, (V : ℂ)⁻¹ * a j) = (V : ℂ)⁻¹ * ∑ j, a j :=
  (Finset.mul_sum _ _ _).symm

end FormalizingStuff.CaldeiraLeggettGravity.Thermal
