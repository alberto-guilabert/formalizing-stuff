module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMReduction

/-! # The multiplier rows at zero spatial frequency, (41)–(42)

Evaluate the finite-order Euler derivative on a constant configuration.
The generator input is local. There is no integral of a spatially
constant density over all of space.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability Variation

variable {B : Type} [Fintype B] {d : ℕ}

def strip (u : State B) : State B := Sum.elim 0 (fun i => u (.inr i))

omit [Fintype B] in
theorem strip_zero (u : State B) : lapseShift (strip u) = 0 := rfl

theorem strip_theta (u v : State B) : theta B (strip u) (strip v) = theta B u v := rfl

def canonicalJet (z : Jets B d) : CanonJets B d := fun i => z (.inr i.1, i.2)

def direction (a : Order d) (u : State B) : CanonJets B d :=
  fun i => if i.2 = a then u (.inr i.1) else 0

/-- Pair the local spatial Euler derivative with an undifferentiated
canonical test direction. -/
def euler (H : CanonJets B d → ℝ) (f : Wave → State B) (y : Wave) (u : State B) :=
  ∑ a : Order d, (-1 : ℝ) ^ (∑ i, (a i).val) *
    spatial a (fun z => fderiv ℝ H (canonicalJet (jets d f z)) (direction a u)) y

theorem euler_constant (H : CanonJets B d → ℝ) (x u : State B) (y : Wave) :
    euler H (fun _ => x) y u =
      fderiv ℝ H (canonicalJet (constantJet d x)) (canonicalJet (constantJet d u)) := by
  have he : direction (0 : Order d) u = canonicalJet (constantJet d u) := rfl
  simp only [euler, jets_constant, spatial_constant, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' _ 0]
  simp [he]

def translation (i : Fin 3) (f : Wave → State B) (y : Wave) :=
  deriv (fun t : ℝ => f (y + t • Pi.single i 1)) 0

variable (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i))
    (q p : B → ℝ)

/-- The lapse uses the canonical background equation. The shift uses
the Hamiltonian generator law for constant spatial translations. This
law is the field-theoretic input cited at (42), not derived here. -/
theorem first_constraints
    (static : ∀ u, euler (H 0) (fun _ => background q p) 0 u = 0)
    (generator : ∀ (i : Fin 3) u,
      let v := translation i (fun _ => background q p) 0
      euler (H i.succ) (fun _ => background q p) 0 u = theta B u v - theta B v u)
    (u : State B) (i : Fin 4) :
    (density H smooth).first (constantJet d (background q p)) (constantJet d u) i = 0 := by
  change fderiv ℝ (H i) (canonicalJet (constantJet d (background q p)))
      (canonicalJet (constantJet d u)) = 0
  rw [← euler_constant _ _ _ (0 : Wave)]
  cases i using Fin.cases with
  | zero => exact static u
  | succ i => simpa [translation] using generator i u

/-- Equality on arbitrary velocities and perturbations, before any
canonical change of variables or choice of spin. -/
theorem drop_multipliers
    (static : ∀ u, euler (H 0) (fun _ => background q p) 0 u = 0)
    (generator : ∀ (i : Fin 3) u,
      let v := translation i (fun _ => background q p) 0
      euler (H i.succ) (fun _ => background q p) 0 u = theta B u v - theta B v u)
    (u v : State B) :
    let G := hessian (homogeneous (density H smooth)) (background q p)
    theta B u v - G u u / 2 = theta B (strip u) (strip v) - G (strip u) (strip u) / 2 := by
  let D := density H smooth
  let x := background q p
  have diag (w : State B) : hessian (homogeneous D) x w w / 2 =
      D.second (constantJet d x) (constantJet d w) 0 / 2 := by
    have hh : homogeneous D = fun y => 1 * D.energy (constantJet d y) := by
      funext y; exact (one_mul _).symm
    rw [hh, SpatialMomentum.homogeneous_pullback, one_mul, D.minkowski _ _ (flat H smooth q p)]
    have hz : ∀ i, D.first (constantJet d x) (constantJet d w) i = 0 :=
      first_constraints H smooth q p static generator w
    rw [add_eq_left]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hz i)
  dsimp only
  rw [strip_theta, diag, diag]
  rfl

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
