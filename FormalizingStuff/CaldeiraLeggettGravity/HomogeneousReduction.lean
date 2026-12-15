module

public import FormalizingStuff.CaldeiraLeggettGravity.ActionSymmetry

/-! # Composing the homogeneous field-density argument with (105)–(112)

The representation data are supplied in the original coordinates, before
the parity exchange. In particular, no off-shell identity of quadratic
forms and no stability of an individual spin block are premises.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype U] [DecidableEq U] {H : E → ℝ} {b : E}

/-- The homogeneous part of (26) when the total energy is V times the
density and the only free gravitational data are the momenta. -/
def HomogeneousStability (H : E → ℝ) (b : E) (A : (U → ℝ) →ₗ[ℝ] E)
    (env : Submodule ℝ E) : Prop :=
  ∀ z ∈ env, z ≠ 0 → ∀ π, Fixed H b A.toContinuousLinearMap z π →
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun V : ℝ =>
      V⁻¹ * deriv (deriv (fun r : ℝ => V * H (b + r • z + A (π r)))) 0) atTop (𝓝 L)

omit [DecidableEq U] in
theorem HomogeneousStability.positive {A : (U → ℝ) →ₗ[ℝ] E} {env : Submodule ℝ E}
    (stable : HomogeneousStability H b A env) (z : E) (hz : z ∈ env) (hn : z ≠ 0) :
    FixedPositive H b A.toContinuousLinearMap z := by
  intro π fix
  obtain ⟨L, hL, ht⟩ := stable z hz hn π fix
  let f := fun r : ℝ => H (b + r • z + A (π r))
  suffices L = deriv (deriv f) 0 by exact this ▸ hL
  apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with V hv
  change V⁻¹ * deriv (deriv (fun r => V * f r)) 0 = _
  rw [show deriv (fun r => V * f r) = fun r => V * deriv f r from
    funext fun _ => deriv_const_mul_field V, deriv_const_mul_field, inv_mul_cancel_left₀ hv]

variable [CompleteSpace E] {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]
    {μ : Measure G} [IsInvInvariant μ]

/-- A finite set of momentum frames covering the original gravitational
momenta. The index type can have different dimensions in each spin. -/
structure MomentumFrames (μ : Measure G) (H : E → ℝ) (b : E) (A : (U → ℝ) →ₗ[ℝ] E) where
  I : Type
  C : I → Type
  finite : ∀ i, Fintype (C i)
  dec : ∀ i, DecidableEq (C i)
  spin : I → Spin μ H b
  J : ∀ i, (C i → ℝ) →ₗ[ℝ] E
  all : ∀ u, (∀ i, (spin i).proj (A u) = 0) → u = 0
  inside : ∀ i v, (spin i).proj (J i v) = J i v
  span : ∀ i u, ∃ v, (spin i).proj (A u) = J i v
  includeπ : ∀ i v, ∃ u, A u = J i v

namespace MomentumFrames
variable {A : (U → ℝ) →ₗ[ℝ] E} (R : MomentumFrames μ H b A)

def P9 : Prop :=
  ∀ i, letI := R.finite i
       letI := R.dec i
       IsUnit (Frame.block (hessian H b) (R.J i) (R.J i)).det

/-- Sectorwise invertibility suffices for the implicit function theorem
in the original unsplit gravitational momentum space. -/
theorem full (smooth : ContDiffAt ℝ 2 H b) (hk : R.P9) :
    IsUnit (Frame.block (hessian H b) A A).det := by
  let K := Frame.block (hessian H b) A A
  suffices ∀ u, K *ᵥ u = 0 → u = 0 by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v he
    exact sub_eq_zero.mp (this (u - v) (by rw [mulVec_sub, he, sub_self]))
  intro u hu
  apply R.all u
  intro i
  let _ := R.finite i
  let _ := R.dec i
  obtain ⟨w,hw⟩ := R.span i u
  let L := Frame.block (hessian H b) (R.J i) (R.J i)
  have he : L *ᵥ w = 0 := by
    funext j
    obtain ⟨v,hv⟩ := R.includeπ i (Pi.single j 1)
    have eq : (Pi.single j 1) ⬝ᵥ L *ᵥ w = v ⬝ᵥ K *ᵥ u := by
      unfold L K
      rw [Frame.pairing, Frame.pairing, ← hw, ← (R.spin i).adjoint smooth, R.inside, hv]
    rw [single_one_dotProduct, hu, dotProduct_zero] at eq
    exact eq
  have hz := congrArg (fun x => L⁻¹ *ᵥ x) he
  have hL : IsUnit L.det := hk i
  rw [mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec, mulVec_zero] at hz
  rw [hw, hz, map_zero]

end MomentumFrames


namespace Frame

variable {B M C : Type} [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
    [Fintype C] [DecidableEq C]

/-- Joint conclusion for the original nonlinear energy in one real frame.
The one-form in the original bath differs by the differential in
`Exchange.potential` before the one-form identity below. -/
def Connected (F : Frame E M C B) (H : E → ℝ) (b : E) (T : E →ₗ[ℝ] E)
    (ε : ℝ) (D : Matrix C M ℝ) : Prop :=
  let s := F.even (hessian H b)
  let o := F.odd (hessian H b)
  (∀ h q π p, deriv (deriv (fun r : ℝ => H (b + r • F.lift h q π p))) 0 / 2 =
    s.energy h q π p + o.energy h q π p) ∧
  (∀ h q π p, T (F.lift h q π p) = F.lift (ε • h) (ε • q) (-ε • π) (-ε • p)) ∧
  (o.hP = 0 ∧ o.πQ = 0 ∧ o.QP = 0 ∧ o.hπ = 0) ∧
  (s.Kᵀ = s.K ∧ s.Vᵀ = s.V ∧ s.EQᵀ = s.EQ ∧ s.EPᵀ = s.EP ∧ IsUnit s.K.det) ∧
  s.Stable ∧
  ∃ m : BathModes s.EQ (s.reduced D).EP,
    (∀ h Q π P, s.energy h Q π P + o.energy h Q π P =
      s.clEnergy D m h (π + s.T *ᵥ P) (m.Wᵀ *ᵥ (Q - s.S D *ᵥ h)) (m.Uᵀ *ᵥ P)) ∧
    (∀ π P dh dQ, π ⬝ᵥ D *ᵥ dh + P ⬝ᵥ dQ =
      (π + s.T *ᵥ P) ⬝ᵥ D *ᵥ dh +
        (m.Uᵀ *ᵥ P) ⬝ᵥ m.Wᵀ *ᵥ (dQ - s.S D *ᵥ dh)) ∧
    (∀ (t : ℝ) (z : MotionAt s D m t) (j : M),
      ((Dᵀ * s.K⁻¹ * D) *ᵥ z.acc + s.effectiveV *ᵥ z.h t) j +
        (∫ r in (0 : ℝ)..t, (damping (s.coupling D m) m.ω (t - r) *ᵥ z.v r) j) =
        initialForce (s.coupling D m) m.ω (z.h 0) (z.x 0) (z.p 0) t j)

attribute [local instance] MomentumFrames.finite MomentumFrames.dec

/-- Homogeneous spin reduction. The incoming frame is before the parity
exchange. The group and coordinate hypotheses concern the linear action
on fields. No sector energy, parity basis, Schur complement or solution
of the nonlinear velocity constraint is supplied. -/
theorem homogeneous_reduction {A : (U → ℝ) →ₗ[ℝ] E} (R : MomentumFrames μ H b A)
    (i : R.I) (F : Frame E M (R.C i) B) (D : Matrix (R.C i) M ℝ)
    (smooth : ContDiffAt ℝ 2 H b) (hc : Continuous H)
    (rest : ∀ u, fderiv ℝ H b (A u) = 0)
    {env : Submodule ℝ E} (p8 : HomogeneousStability H b A env) (p9 : R.P9)
    (mom : F.momentum = R.J i)
    (bathEnv : ∀ q p, F.bath q p ∈ env)
    (inside : ∀ q p π, (R.spin i).proj (F.bath q p + F.momentum π) = F.bath q p + F.momentum π)
    {T : E →ₗ[ℝ] E} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {t₀ t₁ : ℝ}
    (times : t₀ < t₁) (symm : AffineSymmetry H θ T (-1) t₀ t₁)
    (bg : T b = b) (sq : ∀ x, T (T x) = x)
    {ε : ℝ} (sign : ε = 1 ∨ ε = -1)
    (hm : ∀ h, T (F.metric h) = F.metric (ε • h))
    (hπ : ∀ π, T (F.momentum π) = F.momentum (-ε • π))
    (canonical : ∀ q p u v, θ (F.bath q p) (F.bath u v) = p ⬝ᵥ u)
    (a l n d : Matrix B B ℝ)
    (blocks : ∀ q p, T (F.bath q p) = F.bath (a *ᵥ q + l *ᵥ p) (n *ᵥ q + d *ᵥ p)) :
    ∃ X : Exchange B, (F.exchange X).Connected H b T ε D := by
  obtain ⟨ha,act⟩ := F.time_point symm times hc sq canonical a l n d blocks
  obtain ⟨X,hX⟩ := Exchange.exists_of_involution a ha sign
  let Y := F.exchange X
  let s := Y.even (hessian H b)
  let o := Y.odd (hessian H b)
  have rev (h q π p) : T (Y.lift h q π p) = Y.lift (ε • h) (ε • q) (-ε • π) (-ε • p) := by
    obtain ⟨hq,hp⟩ := X.intertwine hX q p
    unfold Y
    rw [exchange_lift, F.time_lift a hm hπ act, hq, hp, exchange_lift]
  have inv (h q π p) : ∀ᶠ r in 𝓝 (0 : ℝ),
      H (b + r • Y.lift (ε • h) (ε • q) (-ε • π) (-ε • p)) =
      H (b + r • Y.lift h q π p) := by
    apply Eventually.of_forall
    intro r
    simpa only [map_add, map_smul, bg, rev] using symm.static times (b + r • Y.lift h q π p)
  have parity := Y.parity smooth ε inv
  have zeros := (timeReversal_iff s o sign).mp parity
  have ym : Y.momentum = R.J i := mom
  have hk : IsUnit s.K.det := by
    change IsUnit (block (hessian H b) Y.momentum Y.momentum).det
    rw [ym]
    exact p9 i
  have hs : s.Stable := by
    apply Y.spin_stable (R.spin i) A smooth rest (R.full smooth p9) hk zeros
    · intro q p π
      unfold Y
      rw [exchange_bath]
      exact inside _ _ _
    · rw [ym]
      exact R.span i
    · rw [ym]
      exact R.includeπ i
    · exact F.exchange_injective X (F.bath_injective canonical)
    · rintro _ ⟨⟨q,p⟩, rfl⟩ hn
      apply p8.positive _ _ hn
      change (F.exchange X).bath q p ∈ env
      rw [exchange_bath]
      exact bathEnv _ _
  have hK : s.Kᵀ = s.K := symmetric_block _ (symmetric smooth) _
  have hV : s.Vᵀ = s.V := symmetric_block _ (symmetric smooth) _
  have hQ : s.EQᵀ = s.EQ := symmetric_block _ (symmetric smooth) _
  have hP : s.EPᵀ = s.EP := symmetric_block _ (symmetric smooth) _
  exact ⟨X, fun h q π p => (Y.second_energy smooth h q π p).symm,
    rev, zeros, ⟨hK, hV, hQ, hP, hk⟩, hs,
    s.reduction_and_dynamics o D ε sign parity hK hk hV hQ hP hs⟩

end Frame

end FormalizingStuff.CaldeiraLeggettGravity
