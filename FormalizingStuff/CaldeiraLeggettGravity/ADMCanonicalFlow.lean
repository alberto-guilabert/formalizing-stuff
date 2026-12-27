module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslatedBackground

/-! # The homogeneous canonical equations with a prescribed shift

Use the antisymmetric part of the kinetic pairing as coordinates. This
removes the multipliers before taking any time derivative. For a shift in
one direction the resulting system has a drift and one control field,
both continuous by the regularity of the constraint densities.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField

variable {B : Type} [Fintype B] {d : ℕ}

abbrev CanonicalDual (B : Type) [Fintype B] := State B →L[ℝ] ℝ

def canonicalPair (B : Type) [Fintype B] : State B →L[ℝ] CanonicalDual B :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp ((theta B).flip - theta B)).toContinuousLinearMap

theorem canonicalPair_apply (v u : State B) :
    canonicalPair B v u = theta B u v - theta B v u := rfl

theorem canonicalPair_strip (x : State B) : canonicalPair B (strip x) = canonicalPair B x := by
  ext u
  rfl

variable [DecidableEq B]

/-- Recover precisely the canonical entries by testing against coordinate vectors. -/
def readPair (m : CanonicalDual B) : State B :=
  state 0 (fun i => m (gravity B (Pi.single i 1))) (fun i => -m (geometry B (Pi.single i 1)))
    (fun i => m (state 0 0 0 0 (Pi.single i 1))) (fun i => -m (state 0 0 0 (Pi.single i 1) 0))

theorem continuous_readPair : Continuous (readPair (B := B)) := by
  apply continuous_pi
  intro i
  rcases i with i | i | i | i | i <;>
    simp only [readPair, state, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem readPair_canonicalPair (x : State B) : readPair (canonicalPair B x) = strip x := by
  funext i
  rcases i with i | i | i | i | i
  · rfl
  · change canonicalPair B x (gravity B (Pi.single i 1)) = metric x i
    rw [canonicalPair_apply, theta_gravity, gravity_theta,
      sub_zero, single_one_dotProduct]
  · change -((0 : Metric) ⬝ᵥ metric x + (0 : B → ℝ) ⬝ᵥ position x -
      (momentum x ⬝ᵥ Pi.single i 1 + impulse x ⬝ᵥ 0)) = momentum x i
    simp
  · change (0 : Metric) ⬝ᵥ metric x + Pi.single i 1 ⬝ᵥ position x -
      (momentum x ⬝ᵥ 0 + impulse x ⬝ᵥ 0) = position x i
    simp
  · change -((0 : Metric) ⬝ᵥ metric x + (0 : B → ℝ) ⬝ᵥ position x -
      (momentum x ⬝ᵥ 0 + impulse x ⬝ᵥ Pi.single i 1)) = impulse x i
    simp

variable (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i))

/-- The Hamiltonian field of a single constraint in the paired coordinates. -/
def constraintFlow (i : Fin 4) (m : CanonicalDual B) : CanonicalDual B :=
  let J := (constantADM H smooth).jet
  (fderiv ℝ (H i) (J (readPair m))).comp J

theorem continuous_constraintFlow (i : Fin 4) : Continuous (constraintFlow H smooth i) := by
  let J := (constantADM H smooth).jet
  exact ((smooth i).continuous_fderiv (by norm_num) |>.comp
    (J.continuous.comp continuous_readPair)).clm_comp continuous_const

theorem constraintFlow_apply (i : Fin 4) (x u : State B) :
    constraintFlow H smooth i (canonicalPair B x) u = euler (H i) (fun _ => x) 0 u := by
  unfold constraintFlow
  rw [readPair_canonicalPair, euler_constant]
  rfl

/-- No assumption about the canonical components of the moving solution
is used. The lapse is one and the shift speed is prescribed at this time. -/
theorem paired_derivative {a b t r : ℝ} {y : ℝ → State B} (k : Fin 3)
    (sol : CanonicalSolution H smooth a b y) (ht : t ∈ Set.Ioo a b)
    (shift : lapseShift (y t) = unitL + r • Pi.single k.succ 1) :
    HasDerivAt (fun s => canonicalPair B (y s))
      (constraintFlow H smooth 0 (canonicalPair B (y t)) +
        r • constraintFlow H smooth k.succ (canonicalPair B (y t))) t := by
  obtain ⟨v,hv,law⟩ := sol t ht
  have eq : withL (unitL + r • Pi.single k.succ 1) (y t) = y t := by
    rw [← shift]
    funext i
    rcases i with i | i <;> rfl
  have flow : canonicalPair B v = constraintFlow H smooth 0 (canonicalPair B (y t)) +
      r • constraintFlow H smooth k.succ (canonicalPair B (y t)) := by
    apply ContinuousLinearMap.ext
    intro u
    have e := canonical_at H smooth (y t) u (unitL + r • Pi.single k.succ 1)
    rw [eq, law, add_dotProduct, smul_dotProduct, unitL, single_one_dotProduct,
      single_one_dotProduct] at e
    rw [add_apply, smul_apply, constraintFlow_apply, constraintFlow_apply, canonicalPair_apply]
    exact e
  rw [← flow]
  simpa only [Function.comp_def, canonicalPair_strip] using
    ((canonicalPair B).hasFDerivAt.comp_hasDerivAt t hv)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
