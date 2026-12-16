module

public import FormalizingStuff.CaldeiraLeggettGravity.PairedADM
import Mathlib.Tactic.FinCases

/-! # The ADM variables and their spatial jets, (9)–(13)

The configuration and momentum of the spatial metric are read in the
same Cartesian trace-isometric coordinates. A rectangular multi-index
up to d in each direction contains all derivatives of total order ≤ d.
A constraint can ignore all unused entries.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability SpatialMomentum Variation

abbrev Metric := Fin 6 → ℝ
abbrev Canon (B : Type) := Fin 6 ⊕ Fin 6 ⊕ B ⊕ B
abbrev Field (B : Type) := Fin 4 ⊕ Canon B
abbrev State (B : Type) := Field B → ℝ
abbrev Order (d : ℕ) := Fin 3 → Fin (d + 1)
abbrev JetIndex (B : Type) (d : ℕ) := Field B × Order d
abbrev Jets (B : Type) (d : ℕ) := JetIndex B d → ℝ
abbrev CanonJets (B : Type) (d : ℕ) := Canon B × Order d → ℝ

variable {B : Type} {d : ℕ}

def state (l : Fin 4 → ℝ) (h π : Metric) (q p : B → ℝ) : State B :=
  Sum.elim l (Sum.elim h (Sum.elim π (Sum.elim q p)))

def lapseShift (x : State B) (i : Fin 4) := x (.inl i)
def metric (x : State B) (i : Fin 6) := x (.inr (.inl i))
def momentum (x : State B) (i : Fin 6) := x (.inr (.inr (.inl i)))
def position (x : State B) (i : B) := x (.inr (.inr (.inr (.inl i))))
def impulse (x : State B) (i : B) := x (.inr (.inr (.inr (.inr i))))

theorem state_ext {x y : State B} (l : lapseShift x = lapseShift y) (m : metric x = metric y)
    (v : momentum x = momentum y) (q : position x = position y) (p : impulse x = impulse y) :
    x = y := by
  funext i
  rcases i with i | i | i | i | i
  · exact congrFun l i
  · exact congrFun m i
  · exact congrFun v i
  · exact congrFun q i
  · exact congrFun p i

def background (q p : B → ℝ) := state (Pi.single 0 1) (cartesian.read 1) 0 q p

def gravity (B : Type) : Metric →ₗ[ℝ] State B where
  toFun u := state 0 0 u 0 0
  map_add' := by intro u v; funext i; rcases i with i | i | i | i | i <;> simp [state]
  map_smul' := by intro a u; funext i; rcases i with i | i | i | i | i <;> simp [state]

def geometry (B : Type) : Metric →ₗ[ℝ] State B where
  toFun u := state 0 u 0 0 0
  map_add' := by intro u v; funext i; rcases i with i | i | i | i | i <;> simp [state]
  map_smul' := by intro a u; funext i; rcases i with i | i | i | i | i <;> simp [state]

def bath : (B ⊕ B → ℝ) →ₗ[ℝ] State B where
  toFun u := Sum.elim 0 (Sum.elim 0 (Sum.elim 0 u))
  map_add' := by intro u v; funext i; rcases i with i | i | i | i <;> simp
  map_smul' := by intro a u; funext i; rcases i with i | i | i | i <;> simp

variable [Fintype B]

/-- The canonical density. The four multipliers have no velocities here. -/
def theta (B : Type) [Fintype B] : State B →ₗ[ℝ] State B →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => momentum x ⬝ᵥ metric y + impulse x ⬝ᵥ position y
      map_add' := by
        intro y z
        change _ ⬝ᵥ (metric y + metric z) + _ ⬝ᵥ (position y + position z) = _
        rw [dotProduct_add, dotProduct_add, add_add_add_comm]
      map_smul' := by
        intro a y
        change _ ⬝ᵥ (a • metric y) + _ ⬝ᵥ (a • position y) = _
        rw [dotProduct_smul, dotProduct_smul, ← smul_add]; rfl }
  map_add' := by
    intro x y
    ext z
    change (momentum x + momentum y) ⬝ᵥ metric z + (impulse x + impulse y) ⬝ᵥ position z =
      _ + _
    rw [add_dotProduct, add_dotProduct, add_add_add_comm]
    rfl
  map_smul' := by
    intro a x
    ext z
    change (a • momentum x) ⬝ᵥ metric z + (a • impulse x) ⬝ᵥ position z = _
    rw [smul_dotProduct, smul_dotProduct, ← smul_add]
    rfl

theorem theta_apply (x y : State B) :
    theta B x y = momentum x ⬝ᵥ metric y + impulse x ⬝ᵥ position y := rfl

theorem theta_gravity (u : Metric) (x : State B) :
    theta B (gravity B u) x = u ⬝ᵥ metric x := by
  change u ⬝ᵥ metric x + (0 : B → ℝ) ⬝ᵥ position x = _
  rw [zero_dotProduct, add_zero]

theorem gravity_theta (u : Metric) (x : State B) : theta B x (gravity B u) = 0 := by
  change momentum x ⬝ᵥ 0 + impulse x ⬝ᵥ 0 = 0
  rw [dotProduct_zero, dotProduct_zero, add_zero]

/-- Actual spatial partial derivatives in the three Cartesian directions. -/
def partialAt (i : Fin 3) (f : Wave → ℝ) : Wave → ℝ :=
  fun y => fderiv ℝ f y (Pi.single i 1)

def spatial (a : Order d) (f : Wave → ℝ) :=
  (partialAt 0)^[a 0] ((partialAt 1)^[a 1] ((partialAt 2)^[a 2] f))

def jets (d : ℕ) (x : Wave → State B) (y : Wave) : Jets B d :=
  fun ia => spatial ia.2 (fun z => x z ia.1) y

theorem iter_constant (i : Fin 3) (n : ℕ) (c : ℝ) :
    (partialAt i)^[n] (fun _ => c) = fun _ => if n = 0 then c else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; ext; simp [partialAt]

theorem spatial_constant (a : Order d) (c : ℝ) :
    spatial a (fun _ => c) = fun _ => if a = 0 then c else 0 := by
  rw [spatial, iter_constant, iter_constant, iter_constant]
  have h : a = 0 ↔ (a 0).val = 0 ∧ (a 1).val = 0 ∧ (a 2).val = 0 := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      apply Fin.ext
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  simp only [h, ite_and]

def constantJet (d : ℕ) : State B →L[ℝ] Jets B d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ia => if ia.2 = 0 then x ia.1 else 0
      map_add' := by intro x y; funext ia; by_cases h : ia.2 = 0 <;> simp [h]
      map_smul' := by intro a x; funext ia; by_cases h : ia.2 = 0 <;> simp [h] }

def value (x : Jets B d) : State B := fun i => x (i,0)

theorem jets_constant (x : State B) (y : Wave) :
    jets d (fun _ => x) y = constantJet d x := by
  funext ia
  rw [jets, spatial_constant]
  rfl

theorem value_constant (x : State B) : value (constantJet d x) = x := by
  funext i
  change (if (0 : Order d) = 0 then x i else 0) = x i
  simp

/-- Zeroth-order multiplier projection and all canonical derivatives of (9). -/
def density (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i)) :
    ADM (Jets B d) (CanonJets B d) where
  jet := LinearMap.toContinuousLinearMap
    { toFun := fun x ia => x (.inr ia.1,ia.2)
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  multiplier i := ContinuousLinearMap.proj (.inl i,0)
  constraint := H
  regular := smooth

theorem flat (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i))
    (q p : B → ℝ) (i) :
    (density H smooth).multiplier i (constantJet d (background q p)) =
      if i = 0 then 1 else 0 := by
  change lapseShift (value (constantJet d (background q p))) i = _
  rw [value_constant]
  simp [background, lapseShift, state, Pi.single_apply]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
