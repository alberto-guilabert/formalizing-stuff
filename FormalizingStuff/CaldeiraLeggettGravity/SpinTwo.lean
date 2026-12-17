module

public import FormalizingStuff.CaldeiraLeggettGravity.Longitudinal
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The homogeneous kinetic operator on traceless tensors

Use a small set of actual spatial rotations to obtain the scalar action.
This supplies the spin-2 input to generic regularity of the longitudinal
momentum equations without positivity or a classification theorem.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum

private def d : Tensor := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
private def f : Tensor := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
private def flipX : Tensor := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
private def flipY : Tensor := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
private def swap : Tensor := !![0, 1, 0; 1, 0, 0; 0, 0, -1]
private def turn : Tensor := !![3/5, -4/5, 0; 4/5, 3/5, 0; 0, 0, 1]
private def cyc : Tensor := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

def rotate (R X : Tensor) := R * X * Rᵀ
def SO := specialOrthogonalGroup (Fin 3) ℝ

private theorem rotations : flipX ∈ SO ∧ flipY ∈ SO ∧ swap ∈ SO ∧ turn ∈ SO ∧ cyc ∈ SO := by
  simp only [SO, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals first
    | (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        norm_num [flipX, flipY, swap, turn, cyc, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply])
    | norm_num [flipX, flipY, swap, turn, cyc, Matrix.det_fin_three]

private theorem orbit :
    rotate flipX d = d ∧ rotate flipY d = d ∧ rotate swap d = -d ∧
    rotate turn d = (-7/25 : ℝ) • d + (24/25 : ℝ) • f := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotate, Matrix.mul_apply, Fin.sum_univ_succ, flipX, flipY, swap, turn, d, f]

private theorem diag (A : Tensor) (x : rotate flipX A = A) (y : rotate flipY A = A)
    (s : rotate swap A = -A) : A = A 0 0 • d := by
  have hx (i j) := congrArg (fun B : Tensor => B i j) x
  have hy (i j) := congrArg (fun B : Tensor => B i j) y
  have hs (i j) := congrArg (fun B : Tensor => B i j) s
  apply Matrix.ext
  intro i j
  specialize hx i j
  specialize hy i j
  specialize hs i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotate, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
      Matrix.smul_apply, Matrix.neg_apply] at hx hy hs ⊢ <;>
    norm_num [flipX, flipY, swap, d] at hx hy hs ⊢ <;>
    linarith

private theorem span (A : Tensor) (sym : Aᵀ = A) (tr : A.trace = 0) :
    A = A 0 0 • d + (-A 2 2) • rotate cyc d + A 0 1 • f +
      A 1 2 • rotate cyc f + A 0 2 • rotate cyc (rotate cyc f) := by
  have h (i j) : A i j = A j i := congrArg (fun B : Tensor => B j i) sym
  simp [trace, Fin.sum_univ_succ] at tr
  apply Matrix.ext
  intro i j
  specialize h i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotate, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
      Matrix.smul_apply, Matrix.add_apply] <;>
    norm_num [d, f, cyc] at h ⊢ <;> linarith

/-- Every equivariant endomorphism acts by a scalar on the trace-free
symmetric tensors. The scalar may vanish, as for a missing spin copy. -/
theorem scalar_on_traceless (K : Tensor →ₗ[ℝ] Tensor)
    (cov : ∀ R ∈ SO, ∀ A, Aᵀ = A → K (rotate R A) = rotate R (K A)) :
    ∃ c : ℝ, ∀ A : Tensor, Aᵀ = A → A.trace = 0 → K A = c • A := by
  obtain ⟨rx,ry,rs,rt,rc⟩ := rotations
  obtain ⟨x,y,s,t⟩ := orbit
  have ds : dᵀ = d := by ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have fs : fᵀ = f := by ext i j; fin_cases i <;> fin_cases j <;> simp [f]
  let c := K d 0 0
  have kd : K d = c • d := by
    apply diag
    · rw [← cov _ rx _ ds, x]
    · rw [← cov _ ry _ ds, y]
    · rw [← cov _ rs _ ds, s, map_neg]
  have lift (a : Tensor) (sa : aᵀ = a) (ka : K a = c • a) (R : Tensor) (r : R ∈ SO) :
      K (rotate R a) = c • rotate R a := by
    rw [cov R r _ sa, ka, rotate, Matrix.mul_smul, Matrix.smul_mul, rotate]
  have kf : K f = c • f := by
    have e := lift d ds kd turn rt
    rw [t, map_add, map_smul, map_smul, kd, smul_add, smul_comm c, smul_comm c] at e
    exact smul_right_injective _ (by norm_num : (24/25 : ℝ) ≠ 0) (add_left_cancel e)
  have kdf := lift d ds kd cyc rc
  have kff := lift f fs kf cyc rc
  have kff' := lift _ (by simp [rotate, fs, Matrix.mul_assoc] : (rotate cyc f)ᵀ = rotate cyc f)
    kff cyc rc
  refine ⟨c,fun A sym tr => ?_⟩
  rw [span A sym tr]
  simp only [map_add, map_smul, kd, kdf, kf, kff, kff', smul_add]
  simp only [smul_comm c]

/-- The correction to the homogeneous kinetic form can have either sign.
Rotational covariance and injectivity on spin 2 force its action there
to be a nonzero scalar. -/
theorem scalar_action (K : Tensor →ₗ[ℝ] Tensor)
    (cov : ∀ R ∈ SO, ∀ A, Aᵀ = A → K (rotate R A) = rotate R (K A))
    (inj : ∀ A : Tensor, Aᵀ = A → A.trace = 0 → K A = 0 → A = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ A : Tensor, Aᵀ = A → A.trace = 0 → K A = c • A := by
  obtain ⟨c,act⟩ := scalar_on_traceless K cov
  refine ⟨c, ?_, act⟩
  have ds : dᵀ = d := by ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have dt : d.trace = 0 := by norm_num [d, trace, Fin.sum_univ_succ]
  intro e
  have h := inj d ds dt (by rw [act d ds dt, e, zero_smul])
  simpa [d] using congrArg (fun A : Tensor => A 0 0) h

/-- Combine the spin-2 calculation with the polynomial longitudinal basis.
The zero mode must be identified with the homogeneous operator, acting on
both real Fourier copies in the same orthonormal coordinates. -/
theorem regular_of_covariance {C : Type} [Fintype C]
    (encode : (Fin 2 → Tensor) →ₗ[ℝ] (C → ℝ)) (K : Matrix C C Poly)
    (faithful : ∀ x y : Fin 2 → Tensor, (∀ r, (x r)ᵀ = x r) →
      (∀ r, (y r)ᵀ = y r) → encode x = encode y → x = y)
    (K₀ : Tensor →ₗ[ℝ] Tensor)
    (zero : ∀ x : Fin 2 → Tensor, (∀ r, (x r)ᵀ = x r) →
      K.map (JetSymbol.ev 0) *ᵥ encode x = encode (fun r => K₀ (x r)))
    (cov : ∀ R ∈ SO, ∀ A, Aᵀ = A → K₀ (rotate R A) = rotate R (K₀ A))
    (inj : ∀ A : Tensor, Aᵀ = A → A.trace = 0 → K₀ A = 0 → A = 0) :
    ∀ᵐ k : Wave, IsUnit (((basis encode).map (JetSymbol.ev k))ᵀ * K.map (JetSymbol.ev k) *
      (basis encode).map (JetSymbol.ev k)).det := by
  obtain ⟨c,hc,h⟩ := scalar_action K₀ cov inj
  apply regular encode K faithful hc
  intro x sym tr
  rw [zero x sym, ← map_smul]
  exact congrArg encode (funext fun r => h _ (sym r) (tr r))

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
