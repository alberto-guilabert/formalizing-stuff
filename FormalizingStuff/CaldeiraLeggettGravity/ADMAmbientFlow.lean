module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMStabilityTests
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Global homogeneous linear dynamics

Once (42) holds, the Hessian annihilates the four multiplier directions.
Invert the canonical pairing on its range and exponentiate the resulting
constant linear operator. This keeps the initial multiplier values constant.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology NormedSpace
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation

variable {B : Type} [Fintype B] [DecidableEq B] {d : ℕ}

def readPairLinear (B : Type) [Fintype B] [DecidableEq B] :
    CanonicalDual B →L[ℝ] State B :=
  LinearMap.toContinuousLinearMap {
    toFun := readPair
    map_add' := by
      intro m n
      funext i
      rcases i with i|i|i|i|i <;> simp [readPair, state, add_comm]
    map_smul' := by
      intro c m
      funext i
      rcases i with i|i|i|i|i <;> simp [readPair, state] }

theorem pair_read (m : CanonicalDual B) (u : State B) :
    canonicalPair B (readPairLinear B m) u = m (strip u) := by
  let Q := fun i : B => state (0 : Fin 4 → ℝ) 0 0 (Pi.single i 1) (0 : B → ℝ)
  let P := fun i : B => state (0 : Fin 4 → ℝ) 0 0 (0 : B → ℝ) (Pi.single i 1)
  have ex : strip u =
      (∑ i, metric u i • geometry B (Pi.single i 1)) +
      (∑ i, momentum u i • gravity B (Pi.single i 1)) +
      (∑ i, position u i • Q i) + (∑ i, impulse u i • P i) := by
    funext j
    rcases j with j|j|j|j|j <;>
      simp [strip, state, geometry, gravity, Q, P, Finset.sum_apply, Pi.single_apply,
        metric, momentum, position, impulse]
  rw [ex]
  change momentum u ⬝ᵥ (fun i => m (gravity B (Pi.single i 1))) +
    impulse u ⬝ᵥ (fun i => m (P i)) -
    ((fun i => -m (geometry B (Pi.single i 1))) ⬝ᵥ metric u +
      (fun i => -m (Q i)) ⬝ᵥ position u) = _
  rw [dotProduct_comm _ (metric u), dotProduct_comm _ (position u)]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct, mul_neg,
    Finset.sum_neg_distrib]
  abel

variable (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i)) (x : State B)
local notation "A" => constantADM H smooth
local notation "E" => homogeneous (density H smooth)

/-- The finite-dimensional Hamiltonian matrix acting on the full state. -/
def linearFlow : State B →L[ℝ] State B :=
  (readPairLinear B).comp (hessian E x)

theorem flow_law (zero : ∀ y i, (A).first x y i = 0) (y : State B) :
    Linearized E x (theta B) y (linearFlow H smooth x y) := by
  intro u
  have null : (A).jet (u - strip u) = 0 := by rw [map_sub, constant_strip, sub_self]
  have vert (z : State B) (hz : (A).jet z = 0) (v : State B) : theta B v z = theta B z v := by
    have hz' : strip z = 0 := by
      funext i
      rcases i with i|i
      · rfl
      · exact (constant_value H smooth z i).symm.trans (congrFun hz (i,0))
    rw [← strip_theta v z, ← strip_theta z v, hz']
    simp
  have eq := ((A).null_of_jet_zero zero vert null y).1
  rw [constant_energy, Variation.symmetric (homogeneous_smooth _).contDiffAt, map_sub] at eq
  exact (sub_eq_zero.mp eq).trans (pair_read (hessian E x y) u).symm

/-- For every initial perturbation there is a trajectory on the entire
real line satisfying the full linearized variational equation. -/
theorem ambient_exists (zero : ∀ y i, (A).first x y i = 0) (y : State B) (t : ℝ) :
    ∃ M : AmbientMotion E x (theta B) t, M.domain = Set.univ ∧ M.x 0 = y := by
  let L := linearFlow H smooth x
  let X := fun s : ℝ => exp (s • L) y
  have vel (s) : HasDerivAt X (L (X s)) s := by
    have h := (hasDerivAt_exp_smul_const' L s).clm_apply (hasDerivAt_const s y)
    simpa only [X, map_zero, add_zero] using! h
  let M : AmbientMotion E x (theta B) t := {
    domain := Set.univ
    segment := Set.subset_univ _
    interior := univ_mem
    x := X
    v := fun s => L (X s)
    acc := fun s => L (L (X s))
    dx := fun s _ => vel s
    dv := fun s _ => L.hasFDerivAt.comp_hasDerivAt s (vel s)
    law := fun s _ => flow_law H smooth x zero (X s) }
  refine ⟨M, rfl, ?_⟩
  change exp ((0 : ℝ) • L) y = y
  rw [zero_smul, exp_zero]
  rfl

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
