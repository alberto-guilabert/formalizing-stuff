module

public import FormalizingStuff.CaldeiraLeggettGravity.Dirac
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The constraint character in (135)–(137)

Vanishing commutators give central Weyl operators. A representation on
the reduced quotient also makes their character trivial. These are distinct
steps when the unreduced test labels have a radical.
-/

@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace FormalizingStuff.CaldeiraLeggettGravity.Quantization

/-- For a Weyl multiplier, a null direction commutes with every operator. -/
theorem central {E R : Type*} [AddCommGroup E] [Ring R] [Algebra ℂ R]
    (W : E → R) (B : E → E → ℝ) (ℏ : ℝ)
    (weyl : ∀ x y, W x * W y =
      Complex.exp (-Complex.I * ℏ / 2 * B x y) • W (x + y))
    (c : E) (left : ∀ y, B c y = 0) (right : ∀ y, B y c = 0) (y : E) :
    W c * W y = W y * W c := by
  rw [weyl, weyl, left, right, add_comm]

/-- A scalar regular Weyl character for the zero form. The self-adjoint
generator at zero is 1 even though the whole line is null. -/
def character (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem nontrivial_character :
    Continuous character ∧ character 0 = 1 ∧
    (∀ t s, character t * character s = character (t + s)) ∧
    (∀ t, conj (character t) = character (-t)) ∧
    (∀ t, ‖character t‖ = 1) ∧ -Complex.I * deriv character 0 = 1 := by
  refine ⟨by unfold character; fun_prop, by simp [character], ?_, ?_, ?_, ?_⟩
  · intro t s
    rw [character, character, character, Complex.ofReal_add, add_mul, Complex.exp_add]
  · intro t
    simp [character, ← Complex.exp_conj]
  · intro t
    simp [character, Complex.norm_exp]
  · have hd : HasDerivAt character Complex.I 0 := by
      simpa [character] using!
        (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_id' 0)).mul_const Complex.I).cexp)
    rw [hd.deriv, neg_mul, Complex.I_mul_I, neg_neg]

/-- The actual reduced representation factors through a linear quotient
that kills constraint labels. Its generators vanish on those labels
by (136), tested on an arbitrary vector. -/
theorem quotient_generator {E F H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (q : E →ₗ[ℝ] F) (Wψ : F → H) (c : E) (hc : q c = 0) :
    -Complex.I • deriv (fun t : ℝ => Wψ (q (t • c))) 0 = 0 := by
  simp [map_smul, hc]

private theorem complex_line (a : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * a) a 0 := by
  simpa using! ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_id' 0)).mul_const a)

/-- Differentiating the Weyl exchange relation twice. H is the common
invariant pre-Hilbert domain. A and B are the skew generators i times
the two observables. Only U and V need to be continuous linear maps.
Moving B to a test vector avoids differentiating through an unbounded
operator. For (135), a = −iℏ B_D(f,g). -/
theorem exchange_generators {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V : ℝ → H →L[ℂ] H) (A B : H →ₗ[ℂ] H) (a : ℂ)
    (u0 : ∀ ψ, U 0 ψ = ψ) (v0 : ∀ ψ, V 0 ψ = ψ)
    (du : ∀ ψ, HasDerivAt (fun t => U t ψ) (A ψ) 0)
    (dv : ∀ ψ, HasDerivAt (fun t => V t ψ) (B ψ) 0)
    (skew : ∀ x y, inner ℂ x (B y) = inner ℂ (-B x) y)
    (exchange : ∀ t s ψ, U t (V s ψ) =
      Complex.exp ((s : ℂ) * ((t : ℂ) * a)) • V s (U t ψ))
    (ψ : H) : A (B ψ) - B (A ψ) = a • ψ := by
  have first (t : ℝ) : U t (B ψ) = ((t : ℂ) * a) • U t ψ + B (U t ψ) := by
    have dl := ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (dv ψ)
    have dr := (complex_line ((t : ℂ) * a)).cexp.smul (dv (U t ψ))
    have he := dl.unique (dr.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => exchange t s ψ))
    simpa only [ContinuousLinearMap.coe_restrictScalars', v0, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul, one_smul, add_comm] using he
  apply ext_inner_left ℂ
  intro z
  have h (x y : H) : HasDerivAt (fun t => inner ℂ x (U t y)) (inner ℂ x (A y)) 0 := by
    simpa only [inner_zero_left, add_zero] using
      (hasDerivAt_const (0 : ℝ) x).inner ℂ (du y)
  have rhs := ((complex_line a).fun_mul (h z ψ)).fun_add (h (-B z) ψ)
  have he := (h z (B ψ)).unique (rhs.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun t => by dsimp only; rw [first t, inner_add_right, inner_smul_right, skew])))
  simp only [u0, Complex.ofReal_zero, zero_mul, add_zero] at he
  rw [inner_sub_right, he, skew, inner_smul_right, add_sub_cancel_right]

/-- Exchange form of the Weyl product law restricted to two lines.
Here a is the full antisymmetric exponent coefficient. -/
theorem exchange_of_products {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U V : ℝ → H →L[ℂ] H) (W : ℝ → ℝ → H → H) (a : ℂ)
    (uv : ∀ t s ψ, U t (V s ψ) =
      Complex.exp ((s : ℂ) * t * a / 2) • W t s ψ)
    (vu : ∀ t s ψ, V s (U t ψ) =
      Complex.exp (-((s : ℂ) * t * a / 2)) • W t s ψ) (t s : ℝ) (ψ : H) :
    U t (V s ψ) = Complex.exp ((s : ℂ) * ((t : ℂ) * a)) • V s (U t ψ) := by
  rw [uv, vu, smul_smul, ← Complex.exp_add]
  congr 2
  ring

/-- Return from the skew generators to the observables in (137). -/
theorem observable_commutator {H : Type*} [AddCommGroup H] [Module ℂ H]
    (X Y : H →ₗ[ℂ] H) (ℏ b : ℝ) (ψ : H)
    (generators : Complex.I • X (Complex.I • Y ψ) -
        Complex.I • Y (Complex.I • X ψ) = (-Complex.I * ℏ * b) • ψ) :
    X (Y ψ) - Y (X ψ) = (Complex.I * ℏ * b) • ψ := by
  rw [map_smul, map_smul, smul_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_one_smul, neg_sub_neg, ← neg_sub, neg_mul, neg_mul, neg_smul] at generators
  exact neg_injective generators

end FormalizingStuff.CaldeiraLeggettGravity.Quantization
