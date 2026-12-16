module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMIdentification
public import FormalizingStuff.CaldeiraLeggettGravity.PhysicalFrame
import Mathlib.Tactic.FinCases

/-! # Finite spatial derivatives in the two real Fourier coordinates

The same multi-index labels the pointwise jets and the polynomial
insertions. Differentiate each field component before applying the
local Hessian. Zero-order entries are fixed by the constant field map.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability JetSymbol RealFourier

variable {d : ℕ} {B I : Type}

def firstSymbol (i : Fin 3) : Matrix (Fin 2) (Fin 2) Poly :=
  (MvPolynomial.X i : Poly) • !![(0 : Poly), -1; 1, 0]

def multiSymbol (a : Order d) :=
  firstSymbol 0 ^ (a 0).val * firstSymbol 1 ^ (a 1).val * firstSymbol 2 ^ (a 2).val

theorem eval_first (k : Wave) (i : Fin 3) :
    (firstSymbol i).map (ev k) = RealFourier.spatial (k i) := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [firstSymbol, ev, RealFourier.spatial]

theorem eval_multi (k : Wave) (a : Order d) (z : ℂ) :
    (multiSymbol a).map (ev k) *ᵥ coords z =
      coords (((Complex.I * k 0) ^ (a 0).val * (Complex.I * k 1) ^ (a 1).val *
        (Complex.I * k 2) ^ (a 2).val) * z) := by
  rw [multiSymbol, Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, Matrix.map_pow,
    Matrix.map_pow, eval_first, eval_first, eval_first]
  exact RealFourier.derivative k (fun i => (a i).val) z

theorem zero_multi (a : Order d) :
    (multiSymbol a).map (ev 0) = if a = 0 then 1 else 0 := by
  rw [multiSymbol, Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, Matrix.map_pow,
    Matrix.map_pow, eval_first, eval_first, eval_first]
  by_cases ha : a = 0
  · subst a
    simp
  rw [ite_eq_right ha]
  have hn : (a 0).val ≠ 0 ∨ (a 1).val ≠ 0 ∨ (a 2).val ≠ 0 := by
    by_contra! h
    apply ha
    funext i
    apply Fin.ext
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  simp only [Pi.zero_apply, RealFourier.spatial, zero_smul]
  rcases hn with h | h | h <;> rw [zero_pow h] <;> simp

variable [DecidableEq I]

def symbol (d : ℕ) (A : (I → ℝ) →ₗ[ℝ] State B) :
    Matrix (JetIndex B d × Fin 2) (I × Fin 2) Poly :=
  Matrix.of fun j i => MvPolynomial.C (coordinates A j.1.1 i.1) *
    multiSymbol j.1.2 j.2 i.2

theorem symbol_apply [Fintype I] (A : (I → ℝ) →ₗ[ℝ] State B) (k : Wave)
    (v : Paired I) (j : Field B) (a : Order d) (r : Fin 2) :
    (symbol d A |>.map (ev k) |>.mulVec v) ((j,a),r) =
      ((multiSymbol a).map (ev k) *ᵥ (fun s => A (fun i => v (i,s)) j)) r := by
  have he (s) : A (fun i => v (i,s)) = ∑ i, v (i,s) • A (Pi.single i 1) := by
    simp_rw [← map_smul, ← map_sum]
    congr 1
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [symbol, coordinates, mulVec, dotProduct, Matrix.map_apply, of_apply, map_mul,
    ev, MvPolynomial.eval_C, Fintype.sum_prod_type, he, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

theorem symbol_zero [Fintype B] (A : (I → ℝ) →ₗ[ℝ] State B) :
    (symbol d A).map (ev 0) = copies (coordinates ((constantJet d).toLinearMap.comp A)) := by
  ext ⟨⟨j,a⟩,r⟩ ⟨i,s⟩
  have h := congrArg (fun M : RealFourier.Block => M r s) (zero_multi a)
  simp only [symbol, Matrix.map_apply, of_apply, map_mul, copies, coordinates,
    ev, MvPolynomial.eval_C] at h ⊢
  rw [h]
  change _ = (if a = 0 then A (Pi.single i 1) j else 0) * _
  split <;> simp

/-- Factoring one wavevector coordinate from the positive-order terms
works even for a mixed partial derivative. -/
theorem factor (p : Poly) :
    ∃ q : Fin 3 → Poly, p = MvPolynomial.C (ev 0 p) + ∑ i, MvPolynomial.X i * q i := by
  induction p using MvPolynomial.induction_on with
  | C x => exact ⟨0, by simp [ev]⟩
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp
    obtain ⟨s,hs⟩ := hr
    refine ⟨q + s, ?_⟩
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm (MvPolynomial.C _)]
    exact congrArg₂ (· + ·) hq hs
  | mul_X p i _ =>
    refine ⟨Pi.single i p, ?_⟩
    simp [ev, Pi.single_apply, mul_comm]

variable [Fintype B]

def derivatives (B : Type) [Fintype B] (d : ℕ) : DerivativePart (JetIndex B d) (Fin 6) :=
  fun i => Matrix.of fun j u => (factor (symbol d (gravity B) j u)).choose i

theorem momentum_symbol :
    jetMatrix (coordinates (insert B d)) (derivatives B d) = symbol d (gravity B) := by
  have h : (symbol d (gravity B)).map (ev 0) = copies (coordinates (insert B d)) :=
    symbol_zero _
  apply Matrix.ext
  intro j u
  rw [jetMatrix, of_apply, ← h, Matrix.map_apply]
  exact (factor _).choose_spec.symm

variable [DecidableEq B]

/-- The two insertions for the localized fixed-geometry problem, with
the background, zero order and positive orders taken from the same jets. -/
def fixedSymbol (D : Energy B d) (x : State B) :=
  ADMJets D (constantJet d x) (insert B d) (derivatives B d) (symbol d bath)

theorem fixed_P (D : Energy B d) (x : State B) :
    (fixedSymbol D x).P = symbol d (gravity B) := momentum_symbol

theorem fixed_Z (D : Energy B d) (x : State B) :
    (fixedSymbol D x).Z = symbol d bath := rfl

open SpatialMomentum MeasureTheory MeasureTheory.Measure

def allFields (B : Type) [DecidableEq B] (d : ℕ) :=
  symbol d (LinearMap.id : State B →ₗ[ℝ] State B)

/-- Range tests for the metric, bath and momentum are automatic for
an amplitude insertion composed with spatial differentiation. -/
theorem in_range [Fintype I] (A : (I → ℝ) →ₗ[ℝ] State B) (k : Wave) (v : Paired I) :
    (symbol d A).map (ev k) *ᵥ v ∈ jetRange (allFields B d) k := by
  refine ⟨fun p => A (fun i => v (i,p.2)) p.1, ?_⟩
  funext ⟨⟨j,a⟩,r⟩
  rw [mulVecLin_apply, allFields, symbol_apply, symbol_apply]
  rfl

theorem localized {X G : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [MeasurableSpace G] [MeasurableInv G]
    {L : X ≃L[ℝ] Wave} {Ω : Set Wave}
    (D : Energy B d) (F : Flux B d) (x : State B)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (ρ : Tensor → State B ≃ₗ[ℝ] State B)
    (bg : ∀ R ∈ SO, ρ R x = x)
    (l : ∀ R ∈ SO, ∀ y, lapseShift y = 0 → lapseShift (ρ R y) = 0)
    (geom : ∀ R ∈ SO, ∀ y, metric (ρ R y) = rotateMetric R (metric y))
    (inv : ∀ R ∈ SO, ∀ y v, action D F (cell 1) a b (fun t _ => ρ R (y + t • v)) =
      action D F (cell 1) a b (fun t _ => y + t • v))
    (p0 : IsUnit (spinBlock D x spinZero).det) (p2 : IsUnit (spinBlock D x spinTwo).det)
    (model : LocalModel X (B ⊕ B) (Fin 6)) (analysis : model.Analysis L Ω (fixedSymbol D x))
    (stable : model.P8) (hΩ : IsOpen Ω) (sep : ∀ k ∈ Ω, -k ∉ Ω)
    (μ : Measure G) [IsInvInvariant μ]
    (T : Paired (JetIndex B d) →ₗ[ℝ] Paired (JetIndex B d))
    (symm : StaticSymmetry (allFields B d) (fixedSymbol D x).H T L Ω) :
    ∀ᵐ k ∂volume.restrict Ω, ∀ {M N : Type} [Fintype M] [Fintype N]
      [DecidableEq M] [DecidableEq N] (s : Projection cartesian k)
      (w : Layout (JetIndex B d × Fin 2) ((B ⊕ B) × Fin 2) M N) (W : Matrix s.Index M ℝ) (ε : ℝ),
      w.Tests μ (fixedSymbol D x) s (jetRange (allFields B d) k)
        (pairedEnergy D) (doubled (constantJet d x)) T ε →
      ∃ Y : Exchange N, ((Raw.corrected (fixedSymbol D x) k (basis cartesian.paired)
        (w.frame (fixedSymbol D x) s) (pairedEnergy D) (doubled (constantJet d x))).exchange Y).Connected
          (pairedEnergy D) (doubled (constantJet d x)) T ε W :=
  LocalModel.physical_reduction D (constantJet d x) (insert B d) (derivatives B d) (symbol d bath)
    cartesian (rotations D x F cell vol ab ρ bg l geom inv) (test D x _ p0) (test D x _ p2)
    model analysis stable hΩ sep μ (allFields B d) T symm

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
