module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMCellTests

/-! # The spatial Euler equations of (9) on homogeneous histories

We take the pointwise field equations as input. Restriction to spatially
constant solutions is a theorem. The Euler operator acts on the entire
density so that spatial derivatives also act on the multipliers.
-/

@[expose] public section
noncomputable section
open Set
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

abbrev History (B : Type) := ℝ → Wave → State B

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i))

local notation "D₀" => density H smooth

/-- Pair the spatial Euler derivative of the full Hamiltonian density
with a field direction, including lapse and shift. -/
def bulkEuler (f : Wave → State B) (r : Wave) (u : State B) : ℝ :=
  ∑ α : Order d, (-1 : ℝ) ^ (∑ i, (α i).val) *
    spatial α (fun s => fderiv ℝ (D₀).energy (jets d f s)
      (fun j => if j.2 = α then u j.1 else 0)) r

theorem bulkEuler_constant (x u : State B) (r : Wave) :
    bulkEuler H smooth (fun _ => x) r u = fderiv ℝ (homogeneous D₀) x u := by
  have chain := (((D₀).smooth.differentiable (by norm_num)) (constantJet d x)).hasFDerivAt.comp
    x (constantJet d).hasFDerivAt
  change _ = fderiv ℝ ((D₀).energy ∘ constantJet d) x u
  rw [chain.fderiv]
  simp only [bulkEuler, jets_constant, spatial_constant, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' _ 0]
  simp only [Finset.mem_univ, ite_true, Pi.zero_apply, Fin.val_zero, Finset.sum_const_zero,
    pow_zero, one_mul]
  rfl

/-- Pointwise bulk equations in the sign convention of the canonical
one-form. Testing the four pure multipliers includes the constraints.
Only the canonical part of the history has a time derivative here. -/
def FieldEquations (a b : ℝ) (Y : History B) : Prop :=
  ∀ t ∈ Ioo a b, ∀ r : Wave, ∃ v, HasDerivAt (fun s => strip (Y s r)) v t ∧
    ∀ u, bulkEuler H smooth (Y t) r u = theta B u v - theta B v u

variable {a b : ℝ}

/-- Spatially homogeneous solutions satisfy the canonical equations used
by the background proof, with no choice of boundary conditions in space. -/
theorem canonical_of_field_equations {y : ℝ → State B}
    (eq : FieldEquations H smooth a b (fun t _ => y t)) : CanonicalSolution H smooth a b y := by
  intro t ht
  obtain ⟨v,hv,law⟩ := eq t ht 0
  refine ⟨v,hv,fun u => ?_⟩
  rw [← bulkEuler_constant H smooth _ _ (0 : Wave), law]
  rfl

/-- The static field equations give both full criticality and the four
background constraint values, distinct from their first variations. -/
theorem critical_of_field_equations (ab : a < b) {x : State B}
    (eq : FieldEquations H smooth a b (fun _ _ => x)) :
    (∀ u, fderiv ℝ (homogeneous D₀) x u = 0) ∧
    (∀ i, H i (canonicalJet (constantJet d x)) = 0) := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr ab
  obtain ⟨v,hv,law⟩ := eq t ht 0
  have ev := hv.unique (hasDerivAt_const t (strip x))
  have rest (u) : fderiv ℝ (homogeneous D₀) x u = 0 := by
    simpa [bulkEuler_constant, ev] using law u
  exact ⟨rest, (constantADM H smooth).background_constraints (b := x) rest
    (independent_multipliers H smooth)⟩

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
