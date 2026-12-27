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

/-- The canonical construction and every realization of the endpoint
chart measure the same projected metric. Their metric coordinates differ
by the Gram matrix. Each uses its own fixed oscillator basis in (111). -/
def SpinLangevin (μ : Measure G) (E : State B → ℝ) (x : State B)
    (T : State B →ₗ[ℝ] State B) (P : State B → State B)
    (j : (C → ℝ) →ₗ[ℝ] Metric) : Prop :=
  let D := spinGram j
  Realized E x T P j ∧ IsUnit D.det ∧
  ∃ (S : Spin μ E x) (m : ℕ) (Y : Frame (State B) C C (Fin m)),
    S.proj = P ∧ Y.momentum = (gravity B).comp j ∧
    Y.Connected E x T 1 1 ∧ Y.Symplectic 1 (theta B) ∧ Y.ProjectedLaw S (theta B) ∧
    ∀ (n : ℕ) (F : Frame (State B) C C (Fin n)) (X : Exchange (Fin n)),
      Realizes E x T P j F X →
      let Z := F.exchange X
      let read := Z.pairedReadout D (theta B)
      Z.Symplectic D (theta B) ∧ Z.ProjectedLawWith S (theta B) D read ∧
      ∀ y, let h := fun i => read.h i (P y)
           j h = metric (P y) ∧ (fun i => (Y.readout (theta B)).h i (P y)) = D *ᵥ h

attribute [local instance] MomentumFrames.finite MomentumFrames.dec

/-- Apply the canonical proof to the constant-field chart and identify
its result with the original exchanged coordinates. No solution of a
projected equation or normalization of the spin basis is supplied. -/
theorem spin_langevin (R : MomentumFrames μ (A).energy x (gravity B)) (i : R.I)
    (j : (R.C i → ℝ) →ₗ[ℝ] Metric) (col : R.J i = (gravity B).comp j)
    (realized : Realized (A).energy x T (R.spin i).proj j)
    (zero : ∀ y k, (A).first x y k = 0)
    (p8 : HomogeneousStability (A).energy x (gravity B) (liftSpace (geometry B)))
    (p9 : R.P9)
    (idem : ∀ y, (R.spin i).proj ((R.spin i).proj y) = (R.spin i).proj y)
    (slice : ∀ g y, lapseShift y = 0 → lapseShift ((R.spin i).ρ g y) = 0)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T ((R.spin i).ρ g y) = (R.spin i).ρ g (T y))
    (rotation : (R.spin i).RotationAction (theta B))
    {a b : ℝ} (ab : a < b) (symm : AffineSymmetry (A).energy (theta B) T (-1) a b)
    (tx : T x = x) (sq : ∀ y, T (T y) = y) :
    SpinLangevin μ (A).energy x T (R.spin i).proj j := by
  have preserve (f : State B → State B) (hf : ∀ y, lapseShift y = 0 → lapseShift (f y) = 0)
      (y : State B) (hy : ∀ k, (A).multiplier k y = 0) (k) :
      (A).multiplier k (f y) = 0 := by
    simp only [constant_multiplier] at hy ⊢
    exact congrFun (hf y (funext hy)) k
  have dual (v y) : theta B (R.J i v) y = v ⬝ᵥ dualMetric j B d ((A).jet y) := by
    rw [col]
    exact dualMetric_pair H smooth j v y
  obtain ⟨m,Y,mom,result,form,read,law⟩ :=
    ADM.homogeneous_from_canonical_of_tests (constant_chart H smooth) R i zero p8 p9 idem
      (fun g => preserve _ (slice g)) (preserve _ tl) comm (dualMetric j B d) dual
      (dualMetric_even H smooth j T tm) rotation ab symm tx sq (Or.inl rfl)
  have hd : IsUnit (spinGram j).det := by
    obtain ⟨_,_,_,r⟩ := realized
    exact r.gram
  refine ⟨realized,hd,R.spin i,m,Y,rfl,mom.trans col,result,form,law,?_⟩
  intro n F X r
  have can := F.exchange_symplectic (spinGram j) (theta B) X r.2.2.2.1
  have cover := Realizes.covers H smooth (S := R.spin i) r zero idem slice rotation
  have connected : (F.exchange X).Connected (A).energy x T 1 (spinGram j) := r.2.2.2.2
  refine ⟨can,connected.projected_paired (A).smooth.contDiffAt (A).smooth.continuous
    (R.spin i) rotation hd can cover,?_⟩
  intro y
  have span (u) : ∃ v, (R.spin i).proj (gravity B u) = gravity B (j v) := by
    obtain ⟨v,hv⟩ := R.span i u
    rw [col] at hv
    exact ⟨v,hv⟩
  have recover := Realizes.metric_readout H smooth (S := R.spin i) r idem rotation span y
  refine ⟨recover,?_⟩
  rw [funext (read y), dualMetric_apply, ← recover, spinGram, ← mulVec_mulVec,
    LinearMap.toMatrix'_mulVec]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
