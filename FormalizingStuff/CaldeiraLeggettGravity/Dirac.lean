module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! # Smeared linear constraints and quadratic quantization, §VIII

E consists of differentials of observables, U of multiplier test functions,
and L of admissible constraint loads. A load is represented faithfully
by its pairings with U. Neither a Lebesgue density for the inverse kernel
nor a choice of basis for continuous sectors is necessary.
-/

@[expose] public section
noncomputable section

namespace FormalizingStuff.CaldeiraLeggettGravity
namespace Dirac

variable {E U L : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup L] [Module ℝ L]

/-- The Poisson form on differentials, a linear constraint family and an
admissible space of smeared loads on which (132) holds in both directions. -/
structure Data (E U L : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup L] [Module ℝ L] where
  P : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  skew : ∀ x y, P x y = -P y x
  χ : U →ₗ[ℝ] E
  test : L →ₗ[ℝ] U →ₗ[ℝ] ℝ
  separates : Function.Injective test
  load : E →ₗ[ℝ] L
  bracket_load : ∀ y u, test (load y) u = P (χ u) y
  D : U ≃ₗ[ℝ] L
  kernel : ∀ v u, test (D v) u = P (χ u) (χ v)

namespace Data
variable (d : Data E U L)

/-- Formula (133) in smeared form. -/
def bracket (x y : E) : ℝ := d.P x y - d.P x (d.χ (d.D.symm (d.load y)))

theorem load_constraint (v : U) : d.load (d.χ v) = d.D v := by
  apply d.separates
  ext u
  rw [d.bracket_load, d.kernel]

theorem constraint_left (u : U) (y : E) : d.bracket (d.χ u) y = 0 := by
  rw [bracket, ← d.bracket_load, ← d.kernel, d.D.apply_symm_apply, sub_self]

theorem constraint_right (x : E) (u : U) : d.bracket x (d.χ u) = 0 := by
  rw [bracket, d.load_constraint, d.D.symm_apply_apply, sub_self]

theorem skew_bracket (x y : E) : d.bracket x y = -d.bracket y x := by
  have hc (u : U) (a : E) : d.P (d.χ u) a = d.P (d.χ u) (d.χ (d.D.symm (d.load a))) :=
    sub_eq_zero.mp (d.constraint_left u a)
  rw [bracket, bracket, d.skew y x, d.skew x (d.χ _), d.skew y (d.χ _),
    hc _ x, hc _ y, d.skew (d.χ (d.D.symm (d.load x))) (d.χ _)]
  abel

/-- Preservation of every constraint fixes the total multiplier and gives
the reduced evolution (134) at a point on the constraint surface. -/
theorem evolution (H : E) (u : U) (pres : ∀ v, d.P (d.χ v) (H + d.χ u) = 0) :
    u = -d.D.symm (d.load H) ∧ ∀ x, d.P x (H + d.χ u) = d.bracket x H := by
  have h0 : d.load (H + d.χ u) = 0 := by
    apply d.separates
    ext v
    rw [d.bracket_load, pres, map_zero, LinearMap.zero_apply]
  rw [map_add, d.load_constraint] at h0
  have hu : u = -d.D.symm (d.load H) := by
    apply d.D.injective
    rw [map_neg, d.D.apply_symm_apply]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0)
  refine ⟨hu, fun x => ?_⟩
  rw [hu, map_neg, map_add, map_neg, bracket, sub_eq_add_neg]

end Data
end Dirac

namespace Quantization

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The common invariant domain can be modeled by an endomorphism algebra.
A constant commutator differentiates an ordered product exactly. -/
theorem comm_product (z x y : R) (a b : ℂ)
    (hx : z * x - x * z = a • (1 : R)) (hy : z * y - y * z = b • (1 : R)) :
    z * (x * y) - x * y * z = a • y + b • x := by
  calc
    _ = (z * x - x * z) * y + x * (z * y - y * z) := by noncomm_ring
    _ = _ := by rw [hx, hy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- Equation (138) for any finite ordered quadratic polynomial. The
coefficients include any factor 1/2. Multiplying through by iℏ avoids
division. The two summands on the right are the classical Leibniz rule. -/
theorem quadratic_commutator {I : Type*} [Fintype I] (z : I → R)
    (K J : I → I → ℂ) (ℏ : ℝ)
    (ccr : ∀ i j, z i * z j - z j * z i = (Complex.I * ℏ * J i j) • (1 : R))
    (i : I) :
    z i * (∑ j, ∑ k, K j k • (z j * z k)) - (∑ j, ∑ k, K j k • (z j * z k)) * z i =
      (Complex.I * ℏ) • ∑ j, ∑ k, K j k • (J i j • z k + J i k • z j) := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub,
    comm_product _ _ _ _ _ (ccr i j) (ccr i k), smul_comm (Complex.I * ℏ) (K j k),
    smul_add (Complex.I * ℏ), smul_smul, smul_smul]

end Quantization
end FormalizingStuff.CaldeiraLeggettGravity
