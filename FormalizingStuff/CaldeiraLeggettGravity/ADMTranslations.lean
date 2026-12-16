module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMConstraints

/-! # Testing homogeneous shifts by the regulated action

An alternative to invoking a local translation-generator identity.
On the standard spatial pullback where a constant-velocity translation
preserves homogeneous canonical fields and adds a constant shift, test
the action on static histories near the background. The passage from
general covariance to this particular off-shell action on canonical
variables is separate.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability Variation

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i))

def withL (n : Fin 4 → ℝ) (x : State B) : State B :=
  Sum.elim n (fun i => x (.inr i))

theorem withL_energy (n : Fin 4 → ℝ) (x : State B) :
    homogeneous (density H smooth) (withL n x) =
      n ⬝ᵥ fun i => H i (canonicalJet (constantJet d x)) := rfl

def unitL : Fin 4 → ℝ := Pi.single 0 1

include smooth in
theorem canonical_derivative (i : Fin 4) (x u : State B) :
    deriv (fun r : ℝ => H i (canonicalJet (constantJet d (x + r • u)))) 0 =
      euler (H i) (fun _ => x) 0 u := by
  let J := (density H smooth).jet.comp (constantJet d)
  let f := fun r : ℝ => x + r • u
  have hf : HasDerivAt f u 0 := by
    simpa [f] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x)
  have hd := (((smooth i).differentiable (by norm_num)) (J x)).hasFDerivAt
  have he := hd.comp_hasDerivAt_of_eq 0 (J.hasFDerivAt.comp_hasDerivAt 0 hf) (by simp [f])
  rw [euler_constant]
  exact he.deriv

theorem lapse_from_background (q p : B → ℝ)
    (rest : ∀ u, fderiv ℝ (homogeneous (density H smooth)) (background q p) (strip u) = 0)
    (u : State B) : euler (H 0) (fun _ => background q p) 0 u = 0 := by
  let x := background q p
  let D := density H smooth
  have h (r : ℝ) : x + r • strip u = withL unitL (x + r • u) := by
    funext i
    rcases i with i | i
    · simp [x, background, state, strip, withL, unitL]
    · rfl
  have he : (fun r : ℝ => homogeneous D (x + r • strip u)) =
      fun r : ℝ => H 0 (canonicalJet (constantJet d (x + r • u))) := by
    funext r
    rw [h, withL_energy, unitL, single_one_dotProduct]
  have hf : HasDerivAt (fun r : ℝ => x + r • strip u) (strip u) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (strip u)).const_add x)
  have hd := ((homogeneous_smooth D).differentiable (by norm_num) x).hasFDerivAt
  rw [← canonical_derivative H smooth, ← he]
  exact (hd.comp_hasDerivAt_of_eq 0 hf (by simp)).deriv.trans (rest u)

/-- For a constant homogeneous configuration the spatial divergence
vanishes. The action difference for a constant shift therefore isolates
one momentum constraint. No first variation of that constraint is an input. -/
theorem shift_from_action (F : Flux B d) (s : Set Wave) {a b : ℝ}
    (ab : a < b) (hs : volume.real s ≠ 0) (x : State B) (i : Fin 3) (u : State B)
    (pullback : ∀ᶠ r : ℝ in 𝓝 0,
      action (density H smooth) F s a b
        (fun _ _ => withL (unitL + Pi.single i.succ 1) (x + r • u)) =
      action (density H smooth) F s a b (fun _ _ => withL unitL (x + r • u))) :
    euler (H i.succ) (fun _ => x) 0 u = 0 := by
  have h : (fun r : ℝ => H i.succ (canonicalJet (constantJet d (x + r • u)))) =ᶠ[𝓝 0]
      (fun _ => 0) := by
    filter_upwards [pullback] with r hr
    rw [static_action, static_action] at hr
    have he := neg_injective (mul_left_cancel₀ (sub_ne_zero.mpr ab.ne') (mul_left_cancel₀ hs hr))
    rw [withL_energy, withL_energy, add_dotProduct, single_one_dotProduct] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  rw [← canonical_derivative H smooth, h.deriv_eq]
  simp

theorem eliminate (q p : B → ℝ) (F : Flux B d) (s : Set Wave) {a b : ℝ}
    (ab : a < b) (hs : volume.real s ≠ 0)
    (rest : ∀ u, fderiv ℝ (homogeneous (density H smooth)) (background q p) (strip u) = 0)
    (pullback : ∀ (i : Fin 3) (u : State B), ∀ᶠ r : ℝ in 𝓝 0,
      action (density H smooth) F s a b
        (fun _ _ => withL (unitL + Pi.single i.succ 1) (background q p + r • u)) =
      action (density H smooth) F s a b (fun _ _ => withL unitL (background q p + r • u)))
    (u v : State B) :
    let G := hessian (homogeneous (density H smooth)) (background q p)
    theta B u v - G u u / 2 = theta B (strip u) (strip v) - G (strip u) (strip u) / 2 := by
  apply drop_multipliers H smooth q p (lapse_from_background H smooth q p rest)
  intro i w
  simpa [translation] using shift_from_action H smooth F s ab hs _ i w (pullback i w)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
