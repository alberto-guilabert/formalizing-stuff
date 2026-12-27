module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMSectors
public import FormalizingStuff.CaldeiraLeggettGravity.BathProjection

/-! # Constructing the homogeneous canonical frame on a spin range -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability

variable {B : Type} [Fintype B] (P : State B →ₗ[ℝ] State B)
    (M : Metric →ₗ[ℝ] Metric)
    (idem : ∀ y, P (P y) = P y)
    (adj : ∀ y z, theta B (P y) z = theta B y (P z))
    (slice : ∀ y, lapseShift y = 0 → lapseShift (P y) = 0)
    (pm : ∀ y, metric (P y) = M (metric y))
    (T : State B →ₗ[ℝ] State B)
    (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ y, T (P y) = P (T y))

include idem adj slice pm sq tl tm comm in
/-- Keep the diagonal blocks of the even metric section with respect to
the state and metric projections. Both sections are needed to transport
the full fixed-velocity test, even when only one spin is retained. -/
theorem projected_lift (law : ∀ y z, (-1 : ℝ) * theta B (T y) (T z) = theta B y z) :
    ∃ L : Metric →ₗ[ℝ] State B, (∀ h, metric (L h) = h) ∧
      (∀ h, lapseShift (L h) = 0) ∧ (∀ h y, theta B (L h) y = 0) ∧
      (∀ h, T (L h) = L h) ∧ ∀ h, P (L h) = L (M h) := by
  let E := evenMetric T
  let L := P.comp (E.comp M) + (LinearMap.id - P).comp (E.comp (LinearMap.id - M))
  have form (h) : L h = P (E (M h)) + (E (h - M h) - P (E (h - M h))) := rfl
  have mi (h) : M (M h) = M h := by
    have e := congrArg metric (idem (geometry B h))
    rw [pm, pm] at e
    exact e
  have v (h) : metric (E h) = h := even_value T tm h
  have sl (h) : lapseShift (E h) = 0 := by
    change (2 : ℝ)⁻¹ • ((0 : Fin 4 → ℝ) + lapseShift (T (geometry B h))) = 0
    rw [tl _ rfl, add_zero, smul_zero]
  have zero (h y) : theta B (E h) y = 0 := by
    have hz (x) : theta B (geometry B h) x = 0 := by
      change (0 : Metric) ⬝ᵥ metric x + (0 : B → ℝ) ⬝ᵥ position x = 0
      rw [zero_dotProduct, zero_dotProduct, zero_add]
    have ht := law (geometry B h) (T y)
    rw [sq, hz, neg_one_mul, neg_eq_zero] at ht
    simp only [E, evenMetric, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      map_smul, map_add, hz, ht, add_zero, smul_zero]
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change metric (P (E (M h))) + (metric (E (h - M h)) - metric (P (E (h - M h)))) = h
    rw [pm, pm, v, v, mi, map_sub, mi, sub_self, sub_zero, add_sub_cancel]
  · intro h
    change lapseShift (P (E (M h))) + (lapseShift (E (h - M h)) -
      lapseShift (P (E (h - M h)))) = 0
    rw [slice _ (sl _), sl, slice _ (sl _), sub_zero, add_zero]
  · intro h y
    simp only [form, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      adj, zero, sub_zero, add_zero]
  · intro h
    have e (k) : T (E k) = E k := even_fixed T sq k
    simp only [form, map_add, map_sub, comm, e]
  · intro h
    rw [form, form, map_add, map_sub, idem, idem, sub_self, add_zero, mi, sub_self,
      map_zero, map_zero, sub_zero, add_zero]

/-- The pre-exchange chart has exactly the desired image and canonical
one-form. The exchanged frame satisfies the joint CL conclusion. -/
def Realizes {C : Type} [Fintype C] [DecidableEq C] (H : State B → ℝ) (x : State B)
    (T : State B →ₗ[ℝ] State B) (proj : State B → State B)
    (j : (C → ℝ) →ₗ[ℝ] Metric)
    {n : ℕ} (F : Frame (State B) C C (Fin n)) (X : Exchange (Fin n)) : Prop :=
  let D := (LinearMap.toMatrix' j)ᵀ * LinearMap.toMatrix' j
  (∀ h, metric (F.metric h) = j h) ∧ F.momentum = (gravity B).comp j ∧
    (∀ y, (∃ h q π p, F.lift h q π p = y) ↔ lapseShift y = 0 ∧ proj y = y) ∧
    (∀ h q π p u v w z, theta B (F.lift h q π p) (F.lift u v w z) =
      π ⬝ᵥ D *ᵥ u + p ⬝ᵥ v) ∧ (F.exchange X).Connected H x T 1 D

def Realized {C : Type} [Fintype C] [DecidableEq C] (H : State B → ℝ) (x : State B)
    (T : State B →ₗ[ℝ] State B) (proj : State B → State B)
    (j : (C → ℝ) →ₗ[ℝ] Metric) : Prop :=
  ∃ (n : ℕ) (F : Frame (State B) C C (Fin n)) (X : Exchange (Fin n)),
    Realizes H x T proj j F X

attribute [local instance] MomentumFrames.finite MomentumFrames.dec

variable [DecidableEq B] {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]
    {μ : Measure G} [IsInvInvariant μ] {d : ℕ}

include idem adj slice pm sq tl tm comm in
theorem reduction_of_projection (D : Energy B d) (x : State B)
    (R : MomentumFrames μ (homogeneous D) x (gravity B)) (i : R.I)
    (j : (R.C i → ℝ) →ₗ[ℝ] Metric)
    (proj : ∀ y, (R.spin i).proj y = P y) (col : R.J i = (gravity B).comp j)
    (pg : ∀ u, P (gravity B u) = gravity B (M u))
    (F : Flux B d) (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (tx : T x = x)
    (sym : AffineSymmetry (homogeneous D) (theta B) T (-1) a b)
    (rest : ∀ u, fderiv ℝ (homogeneous D) x (gravity B u) = 0)
    (p8 : ∀ q p : B → ℝ, q ≠ 0 ∨ p ≠ 0 → ∀ π,
      Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (state 0 0 0 q p) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D F (cell V) (fun _ => x + r • state 0 0 0 q p + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p9 : R.P9) :
    Realized (homogeneous D) x T (R.spin i).proj j := by
  have law := sym.signed ab (homogeneous_smooth D).continuous
  obtain ⟨L,val,sl,zero,even,ml⟩ :=
    projected_lift P M idem adj slice pm T sq tl tm comm law
  have lift (h) : ∃ k, P (L h) = L k := ⟨_, ml h⟩
  have fixed (y) (e : metric y = 0) : metric (P y) = 0 := by rw [pm, e, map_zero]
  let W := BathProjection.frame L P j
  have inside (q p) : P (W.bath q p) = W.bath q p :=
    BathProjection.inside L P val slice fixed lift adj idem j q p
  have mj (v) : M (j v) = j v := by
    have e := R.inside i v
    rw [proj, col, LinearMap.comp_apply, pg] at e
    have h := congrArg momentum e
    exact h
  have span (u) : ∃ v, M u = j v := by
    obtain ⟨v,hv⟩ := R.span i u
    rw [proj, col, LinearMap.comp_apply, pg] at hv
    have h := congrArg momentum hv
    exact ⟨v,h⟩
  have canon := BathProjection.canonical L P val slice fixed lift adj idem j
  obtain ⟨A,B',C,D',blocks⟩ :=
    BathProjection.reversal L P val slice fixed lift adj idem j T tm tl even law comm
  have kept (q p π) : (R.spin i).proj (W.bath q p + W.momentum π) =
      W.bath q p + W.momentum π := by
    rw [proj, map_add, inside, show W.momentum π = gravity B (j π) from rfl, pg, mj]
  have hm (h) : T (W.metric h) = W.metric ((1 : ℝ) • h) := by
    rw [one_smul]
    exact even _
  have hp (π) : T (W.momentum π) = W.momentum ((-1 : ℝ) • π) := by
    rw [neg_one_smul, map_neg]
    change T (gravity B (j π)) = -(gravity B (j π))
    rw [reverse_gravity ab sym sq tl tm, map_neg]
  obtain ⟨X,hX⟩ := Frame.homogeneous_reduction R i W
    ((LinearMap.toMatrix' j)ᵀ * LinearMap.toMatrix' j)
    (homogeneous_smooth D).contDiffAt (homogeneous_smooth D).continuous rest
    (lift_stability D x L F cell vol p8) p9 col.symm
    (fun q p => ⟨(BathProjection.insert L P q, BathProjection.dual L P p),rfl⟩)
    kept ab sym tx sq (Or.inl rfl) hm hp canon A B' C D' blocks
  refine ⟨_, W, X, fun h => val (j h), rfl, ?_,
    BathProjection.pairing L P val slice fixed lift adj idem j zero, hX⟩
  intro y
  rw [proj]
  constructor
  · rintro ⟨h,q,π,p,rfl⟩
    have e : W.lift h q π p = L (j h) + gravity B (j π) + W.bath q p := by
      change W.lift h q π p = W.metric h + W.momentum π + W.bath q p
      simp only [Frame.lift, Frame.bath]
      abel
    rw [e]
    constructor
    · have hq : lapseShift (W.bath q p) = 0 := by
        unfold W
        rw [BathProjection.bath_eq, lift_bath]; rfl
      change lapseShift (L (j h)) + 0 + lapseShift (W.bath q p) = 0
      rw [sl, hq, add_zero, add_zero]
    · rw [map_add, map_add, ml, pg, mj, mj, inside]
  · rintro ⟨hl,hy⟩
    apply BathProjection.covers L P val slice fixed lift adj j sl _ _ y hl hy
    · intro h
      obtain ⟨v,hv⟩ := span h
      exact ⟨v, by rw [ml, hv]⟩
    · intro u
      obtain ⟨v,hv⟩ := span u
      exact ⟨v, by rw [pg, hv]⟩

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
