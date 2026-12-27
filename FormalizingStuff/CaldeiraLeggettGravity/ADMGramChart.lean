module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMConstantChart

/-! # The Gram coordinates of an endpoint chart

Each realization uses its own parity exchange and oscillator basis.
The momentum tests determine the metric in these same coordinates.
Coverage is required only modulo the null directions of the ADM jet.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation

variable {B C : Type} [Fintype B] [Fintype C] [DecidableEq C]
    {j : (C → ℝ) →ₗ[ℝ] Metric} {x : State B} {T : State B →ₗ[ℝ] State B}
    {n : ℕ} {F : Frame (State B) C C (Fin n)} {X : Exchange (Fin n)}

def spinGram (j : (C → ℝ) →ₗ[ℝ] Metric) := (LinearMap.toMatrix' j)ᵀ * LinearMap.toMatrix' j

/-- Nonsingularity of the kinetic block prevents dependent metric columns. -/
theorem Realizes.gram {E : State B → ℝ} {P : State B → State B}
    (r : Realizes E x T P j F X) : IsUnit (spinGram j).det := by
  obtain ⟨_,mom,_,_,result⟩ := r
  obtain ⟨_,_,_,⟨_,_,_,_,hk⟩,_⟩ := result
  have inj := ADM.momentum_injective (hessian E x) (F.exchange X).momentum hk
  change Function.Injective F.momentum at inj
  rw [mom] at inj
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro u v e
  have hz : (spinGram j) *ᵥ (u - v) = 0 := by rw [mulVec_sub, e, sub_self]
  have zero : j (u - v) = 0 := by
    apply dotProduct_self_eq_zero.mp
    have test := congrArg (fun w => (u - v) ⬝ᵥ w) hz
    dsimp only [spinGram] at test
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec,
      dotProduct_zero] at test
    exact test
  apply inj
  rw [map_sub] at zero
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sub_eq_zero.mp zero]

theorem momentum_readout (mom : F.momentum = (gravity B).comp j) (y : State B) :
    (fun i => (F.readout (theta B)).h i y) = (LinearMap.toMatrix' j)ᵀ *ᵥ metric y := by
  funext i
  have e : F.lift 0 0 (Pi.single i 1) 0 = gravity B (j (Pi.single i 1)) := by
    simp [Frame.lift, mom]
  change theta B (F.lift 0 0 (Pi.single i 1) 0) y -
    theta B y (F.lift 0 0 (Pi.single i 1) 0) = _
  rw [e, theta_gravity, gravity_theta, sub_zero]
  have a := dotProduct_transpose_mulVec (LinearMap.toMatrix' j) (Pi.single i 1) (metric y)
  rw [single_dotProduct, one_mul, LinearMap.toMatrix'_mulVec, dotProduct_comm] at a
  exact a.symm

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]
    {μ : Measure G} [IsInvInvariant μ] {d : ℕ}
    (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i))

local notation "A" => constantADM H smooth

/-- The fixed slice covers projected canonical jets. Exchange is onto
on the bath even when some of its canonical pairs are interchanged. -/
theorem Realizes.covers {S : Spin μ (A).energy x}
    (r : Realizes (A).energy x T S.proj j F X)
    (zero : ∀ y i, (A).first x y i = 0)
    (idem : ∀ y, S.proj (S.proj y) = S.proj y)
    (slice : ∀ g y, lapseShift y = 0 → lapseShift (S.ρ g y) = 0)
    (rotation : S.RotationAction (theta B)) : (F.exchange X).Covers S (theta B) := by
  let P := S.linearProjection
  have c := constant_chart H smooth
  have adj : ∀ y z, theta B (P y) z = theta B y (P z) :=
    S.potential_adjoint (A).smooth.continuous rotation
  have pres (y : State B) (hy : ∀ i, (A).multiplier i y = 0) (k) :
      (A).multiplier k (P y) = 0 := by
    simp only [constant_multiplier] at hy
    have e (g) : (A).multiplier k (S.ρ g y) = 0 := by
      rw [constant_multiplier, slice g y (funext hy)]
      rfl
    change (A).multiplier k (S.proj y) = 0
    unfold Spin.proj project
    rw [← ((A).multiplier k).integral_comp_comm (S.integrable y)]
    simp only [map_smul, e, smul_zero, integral_zero]
  apply (A).cover_of_jets _ _ zero
    (fun z hz u => (c.vertical z hz u).2.trans (c.vertical z hz u).1.symm)
  intro y
  obtain ⟨a,b,ab⟩ := c.projected_split (P := P) idem pres adj y
  have l : lapseShift ((a : State B) + (b : State B)) = 0 := by
    funext k
    rw [← constant_multiplier H smooth, map_add, a.property.2.1, b.property.2.1, add_zero]
    rfl
  have fix : P ((a : State B) + (b : State B)) = (a : State B) + (b : State B) := by
    rw [map_add, a.property.1, b.property.1]
  obtain ⟨h,q,π,p,e⟩ := (r.2.2.1 _).mpr ⟨l,fix⟩
  obtain ⟨⟨u,v⟩,uv⟩ := X.equivalence.surjective (q,p)
  have hu : X.q u v = q := congrArg Prod.fst uv
  have hv : X.p u v = p := congrArg Prod.snd uv
  refine ⟨h,u,π,v,?_⟩
  rw [Frame.exchange_lift, hu, hv, e]
  exact ab

/-- The readout reconstructs the Cartesian metric, including on states
with nonzero projected lapse or shift. No orthonormality is assumed. -/
theorem Realizes.metric_readout {S : Spin μ (A).energy x}
    (r : Realizes (A).energy x T S.proj j F X)
    (idem : ∀ y, S.proj (S.proj y) = S.proj y)
    (rotation : S.RotationAction (theta B))
    (span : ∀ u, ∃ v, S.proj (gravity B u) = gravity B (j v)) (y : State B) :
    j (fun i => ((F.exchange X).pairedReadout (spinGram j) (theta B)).h i (S.proj y)) =
      metric (S.proj y) := by
  let h := (spinGram j)⁻¹ *ᵥ (LinearMap.toMatrix' j)ᵀ *ᵥ metric (S.proj y)
  have mom : (F.exchange X).momentum = (gravity B).comp j := r.2.1
  rw [Frame.pairedReadout_h, momentum_readout mom]
  have adj := S.potential_adjoint (A).smooth.continuous rotation
  have fixed : S.proj (F.metric h) = F.metric h :=
    ((r.2.2.1 _).mp ⟨h,0,0,0,by simp [Frame.lift]⟩).2
  have eq : (LinearMap.toMatrix' j)ᵀ *ᵥ j h =
      (LinearMap.toMatrix' j)ᵀ *ᵥ metric (S.proj y) := by
    rw [← LinearMap.toMatrix'_mulVec j h, mulVec_mulVec]
    change spinGram j *ᵥ h = _
    unfold h
    rw [mulVec_mulVec, mul_nonsing_inv _ r.gram, one_mulVec]
  change j h = _
  apply dotProduct_eq
  intro u
  obtain ⟨v,hv⟩ := span u
  rw [dotProduct_comm _ u, dotProduct_comm _ u, ← r.1 h, ← theta_gravity, ← theta_gravity,
    ← fixed, ← adj, ← idem y, ← adj (gravity B u), hv, theta_gravity, theta_gravity, r.1]
  have test := congrArg (fun w => v ⬝ᵥ w) eq
  rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec,
    dotProduct_comm _ (j v), dotProduct_comm _ (j v)] at test
  exact test

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
