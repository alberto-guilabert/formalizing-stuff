module

public import FormalizingStuff.CaldeiraLeggettGravity.Langevin

/-! # The weak operator equation (139) and force (140)

R can be an algebra of operators on a common invariant domain, regarded
as a real vector space. Probes may be either real or imaginary parts of
matrix elements. There is no Bochner integral of unbounded operators here.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Real
namespace FormalizingStuff.CaldeiraLeggettGravity.Quantization

variable {M B R : Type} [Fintype M] [Fintype B] [AddCommGroup R] [Module ℝ R]

def act (A : Matrix M B ℝ) (x : B → R) (i : M) : R := ∑ j, A i j • x j

omit [Fintype M] in
theorem probe_act (L : R →ₗ[ℝ] ℝ) (A : Matrix M B ℝ) (x : B → R) (i : M) :
    L (act A x i) = (A *ᵥ (L ∘ x)) i := by
  simp [act, mulVec, dotProduct, map_sum]

def operatorForce (c : Matrix M B ℝ) (ω : B → ℝ) (h₀ : M → R)
    (x₀ p₀ : B → R) (t : ℝ) (i : M) : R :=
  ∑ j, c i j • (cos (ω j * t) • (x₀ j - (ω j ^ 2)⁻¹ • act cᵀ h₀ j) +
    (sin (ω j * t) / ω j) • p₀ j)

theorem probe_force (L : R →ₗ[ℝ] ℝ) (c : Matrix M B ℝ) (ω : B → ℝ) (h₀ : M → R)
    (x₀ p₀ : B → R) (t : ℝ) (i : M) :
    L (operatorForce c ω h₀ x₀ p₀ t i) =
      initialForce c ω (L ∘ h₀) (L ∘ x₀) (L ∘ p₀) t i := by
  simp only [operatorForce, initialForce, map_sum, map_add, map_smul, map_sub,
    probe_act, smul_eq_mul, Function.comp_apply, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm ((ω j ^ 2)⁻¹)]

/-- Bath elimination tested on a matrix element. Weak differentiation of
the input trajectories and integrability of the projected velocity suffice. -/
theorem weak_gle (L : R →ₗ[ℝ] ℝ) (c : Matrix M B ℝ) (ω : B → ℝ) (hω : ∀ j, ω j ≠ 0)
    (mass V : Matrix M M ℝ) (h v : ℝ → M → R) (acc : M → R) (x p : ℝ → B → R) (t : ℝ)
    (dh : ∀ u ∈ Set.uIcc 0 t, ∀ i, HasDerivAt (fun r => L (h r i)) (L (v u i)) u)
    (dx : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun r => L (x r j)) (L (p u j)) u)
    (dp : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun r => L (p r j))
      (L (act cᵀ (h u) j - ω j ^ 2 • x u j)) u)
    (hint : ∀ j, IntervalIntegrable (fun r => cos (ω j * (t - r)) / ω j ^ 2 *
      L (act cᵀ (v r) j)) volume 0 t)
    (balance : ∀ i, act mass acc i + act V (h t) i =
      act c (fun j => x t j - (ω j ^ 2)⁻¹ • act cᵀ (h t) j) i) (i : M) :
    L (act mass acc i + act V (h t) i) +
      (∫ r in (0 : ℝ)..t, L (act (damping c ω (t - r)) (v r) i)) =
      L (operatorForce c ω (h 0) (x 0) (p 0) t i) := by
  simp only [map_add, probe_act, probe_force]
  refine metric_gle c ω hω mass V (fun r => L ∘ h r) (fun r => L ∘ v r)
    (L ∘ acc) (fun r => L ∘ x r) (fun r => L ∘ p r) t dh dx ?_ ?_ ?_ i
  · intro u hu j
    simpa only [map_sub, map_smul, probe_act, smul_eq_mul, Function.comp_apply] using dp u hu j
  · simpa only [probe_act] using hint
  · funext k
    have hk := congrArg L (balance k)
    simp only [map_add, probe_act] at hk
    rw [Pi.add_apply, hk]
    congr 1
    funext j
    simp only [Function.comp_apply, map_sub, map_smul, probe_act, smul_eq_mul,
      div_eq_mul_inv, mul_comm ((ω j ^ 2)⁻¹)]

end FormalizingStuff.CaldeiraLeggettGravity.Quantization
