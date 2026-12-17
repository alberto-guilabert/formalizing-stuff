module

public import FormalizingStuff.CaldeiraLeggettGravity.TensorCoordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The real spin-two representation in the homogeneous P9 coordinates -/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum

abbrev Quintet := Fin 5 → ℝ

/-- Subtract the scalar part before reading the five independent components. -/
def components : Tensor →ₗ[ℝ] Quintet where
  toFun X := ![X 0 0 - X.trace / 3, X 1 1 - X.trace / 3, X 0 1, X 0 2, X 1 2]
  map_add' := by
    intro X Y
    ext i
    fin_cases i <;> simp [trace_add] <;> ring
  map_smul' := by
    intro a X
    ext i
    fin_cases i <;> simp [trace_smul] <;> ring

theorem read_spinTwo (v : Quintet) : components (spinTwo v) = v := by
  have ht := ((spinTwo_range _).mp ⟨v,rfl⟩).2
  ext i
  fin_cases i <;> simp [components, ht] <;> rfl

theorem write_components (X : Tensor) (sym : Xᵀ = X) :
    spinTwo (components X) = X - (X.trace / 3) • (1 : Tensor) := by
  have tr : (X - (X.trace / 3) • (1 : Tensor)).trace = 0 := by
    simp [trace_sub, trace_smul, trace_one]
  obtain ⟨v,hv⟩ := (spinTwo_range _).mpr ⟨by simp [sym],tr⟩
  have h : components (1 : Tensor) = 0 := by
    ext i
    fin_cases i <;> norm_num [components, trace_one, Matrix.one_apply]
  have e := congrArg components hv
  rw [read_spinTwo, map_sub, map_smul, h, smul_zero, sub_zero] at e
  rw [← e,hv]

def tensorAction (R : Tensor) : Quintet →ₗ[ℝ] Quintet where
  toFun v := components (rotate R (spinTwo v))
  map_add' := by intros; simp [rotate, Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; simp [rotate]

theorem tensorAction_write {R : Tensor} (r : R ∈ SO) (v : Quintet) :
    spinTwo (tensorAction R v) = rotate R (spinTwo v) := by
  obtain ⟨sym,tr⟩ := (spinTwo_range _).mp ⟨v,rfl⟩
  have orth := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp r).1
  change spinTwo (components _) = _
  rw [write_components _ (by simp [rotate, sym, Matrix.mul_assoc])]
  have t : (rotate R (spinTwo v)).trace = 0 := by
    rw [rotate, Matrix.trace_mul_comm _ Rᵀ, ← Matrix.mul_assoc, orth, Matrix.one_mul, tr]
  rw [t, zero_div, zero_smul, sub_zero]

theorem components_rotate {R : Tensor} (r : R ∈ SO) {X : Tensor} (s : Xᵀ = X) :
    components (rotate R X) = tensorAction R (components X) := by
  have orth := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp r).1
  have orth' := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp r).1
  have t : (rotate R X).trace = X.trace := by
    rw [rotate, Matrix.trace_mul_comm _ Rᵀ, ← Matrix.mul_assoc, orth', Matrix.one_mul]
  apply (Function.LeftInverse.injective (f := spinTwo) read_spinTwo)
  rw [tensorAction_write r, write_components _ s,
    write_components _ (by simp [rotate, s, Matrix.mul_assoc]), t]
  simp [rotate, Matrix.mul_sub, Matrix.sub_mul, orth]

theorem tensorAction_one (v : Quintet) : tensorAction 1 v = v := by
  simp [tensorAction, rotate, read_spinTwo]

theorem tensorAction_mul (R : Tensor) {S : Tensor} (s : S ∈ SO) (v : Quintet) :
    tensorAction R (tensorAction S v) = tensorAction (R * S) v := by
  change components (rotate R (spinTwo (tensorAction S v))) = components _
  rw [tensorAction_write s]
  simp [rotate, Matrix.mul_assoc]

theorem tensor_schur (L : Quintet →ₗ[ℝ] Quintet)
    (comm : ∀ R ∈ SO, ∀ v, L (tensorAction R v) = tensorAction R (L v)) :
    ∃ c : ℝ, ∀ v, L v = c • v := by
  let K := spinTwo.comp (L.comp components)
  have cov (R) (r : R ∈ SO) (X : Tensor) (s : Xᵀ = X) :
      K (rotate R X) = rotate R (K X) := by
    simp only [K, LinearMap.comp_apply, components_rotate r s, comm R r, tensorAction_write r]
  obtain ⟨c,act⟩ := scalar_on_traceless K cov
  refine ⟨c,fun v => ?_⟩
  obtain ⟨s,t⟩ := (spinTwo_range _).mp ⟨v,rfl⟩
  simpa only [K, LinearMap.comp_apply, read_spinTwo, map_smul] using
    congrArg components (act _ s t)

/-- The diagonal sum is taken in the original five coordinates. -/
def tensorTrace (R : Tensor) : ℝ := ∑ i, tensorAction R (Pi.single i 1) i

set_option maxHeartbeats 800000 in
theorem tensorTrace_transpose (R : Tensor) : tensorTrace Rᵀ = tensorTrace R := by
  norm_num [tensorTrace, Fin.sum_univ_succ, tensorAction, components, rotate, spinTwo,
    Matrix.mul_apply, trace, Pi.single_apply]
  ring

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
