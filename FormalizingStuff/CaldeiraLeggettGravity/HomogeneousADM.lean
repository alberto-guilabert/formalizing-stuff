module

public import FormalizingStuff.CaldeiraLeggettGravity.ADM
public import FormalizingStuff.CaldeiraLeggettGravity.HomogeneousCells
public import FormalizingStuff.CaldeiraLeggettGravity.ProjectedDynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Homogeneous constraint derivatives and the projected ADM equation

For (42), use the static background equation with the four independent
multiplier variations. The momentum constraints generate translations,
whose orbits at the homogeneous background are constant. Consequently
pure multipliers can be dropped from the projected trajectory without
dropping any test from the variational law. The final theorem combines
this step with Appendix B and the reduction to (105)–(112).
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

namespace ADM
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (D : ADM E J)
    {b : E} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- The first variation of the static density in an arbitrary direction,
before substituting the background constraints. -/
theorem first_energy (b u : E) :
    fderiv ℝ D.energy b u = ∑ i, (D.multiplier i u * D.constraint i (D.jet b) +
      D.multiplier i b * D.first b u i) := by
  have line : HasDerivAt (fun r : ℝ => b + r • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add b
  have hd : HasDerivAt (fun r : ℝ => D.energy (b + r • u)) (fderiv ℝ D.energy b u) 0 :=
    ((D.smooth.differentiable (by norm_num)) b).hasFDerivAt.comp_hasDerivAt_of_eq 0 line
      (by simp)
  simpa only [zero_smul, add_zero] using hd.unique (D.linear b u 0)

/-- Pure lapse and shift variations force the four background constraints. -/
theorem background_constraints (rest : ∀ u, fderiv ℝ D.energy b u = 0)
    (multipliers : ∀ i : Fin 4, ∃ u, D.jet u = 0 ∧
      ∀ j, D.multiplier j u = if j = i then 1 else 0) (i : Fin 4) :
    D.constraint i (D.jet b) = 0 := by
  obtain ⟨u,hj,hm⟩ := multipliers i
  have h := rest u
  rw [D.first_energy] at h
  simp [first, hj, hm, ite_mul] at h
  exact h

/-- Homogeneous linearized constraints (42). The generator law is
needed only at the background. The zero index is handled by the unit
lapse and the static equation, independently of translations. -/
theorem homogeneous_first (flat : ∀ i, D.multiplier i b = if i = 0 then 1 else 0)
    (rest : ∀ u, fderiv ℝ D.energy b u = 0)
    (multipliers : ∀ i : Fin 4, ∃ u, D.jet u = 0 ∧
      ∀ j, D.multiplier j u = if j = i then 1 else 0)
    (τ : Fin 4 → ℝ → E → E)
    (homogeneous : ∀ i, i ≠ 0 → ∀ᶠ r in 𝓝 (0 : ℝ), τ i r b = b)
    (generates : ∀ i, i ≠ 0 → ∀ u, D.first b u i =
      θ u (deriv (fun r => τ i r b) 0) - θ (deriv (fun r => τ i r b) 0) u)
    (u : E) (i : Fin 4) : D.first b u i = 0 := by
  by_cases hi : i = 0
  · subst i
    have h := rest u
    rw [D.first_energy] at h
    simpa [D.background_constraints rest multipliers, flat, ite_mul] using h
  · have hd : HasDerivAt (fun r => τ i r b) 0 0 :=
      (hasDerivAt_const (0 : ℝ) b).congr_of_eventuallyEq (homogeneous i hi)
    rw [generates i hi, hd.deriv]
    simp

/-- Once all four first variations vanish, directions with zero
canonical jet are in the kernel of the full Hessian. The extra condition
on the two-form is automatic for a canonical potential using only jets. -/
theorem null_of_jet_zero (zero : ∀ x i, D.first b x i = 0)
    (vertical : ∀ z, D.jet z = 0 → ∀ u, θ u z = θ z u)
    {z : E} (hz : D.jet z = 0) : NullDirection D.energy b θ z := by
  have diag (v : E) : hessian D.energy b (z + v) (z + v) = hessian D.energy b v v := by
    rw [D.hessian_eq, D.hessian_eq]
    simp only [zero, mul_zero, zero_add, second, map_add, hz]
  have zz : hessian D.energy b z z = 0 := by simpa using diag 0
  intro u
  refine ⟨?_, vertical z hz u⟩
  have e := diag u
  simp only [map_add, _root_.add_apply, zz, symmetric D.smooth.contDiffAt u z] at e
  linarith only [e]

variable [CompleteSpace E] {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}

/-- Only the canonical jets of a projected phase point must be spanned.
In particular, no extra oscillator pair is assigned to a multiplier. -/
theorem cover_of_jets {M B : Type} (F : Frame E M M B) (S : Spin μ D.energy b)
    (zero : ∀ x i, D.first b x i = 0)
    (vertical : ∀ z, D.jet z = 0 → ∀ u, θ u z = θ z u)
    (span : ∀ x, ∃ h q π p, D.jet (S.proj x) = D.jet (F.lift h q π p)) :
    F.Covers S θ := by
  intro x
  obtain ⟨h,q,π,p,e⟩ := span x
  refine ⟨h,q,π,p,S.proj x - F.lift h q π p,?_,D.null_of_jet_zero zero vertical ?_⟩
  · rw [add_comm, sub_add_cancel]
  · rw [map_sub, e, sub_self]

variable [FiniteDimensional ℝ E]

/-- Commutation with rotations keeps a transformed insertion in the
character image. Agreement of jets determines the canonical variables,
and vanishing multipliers give equality in the full ambient space. -/
theorem metric_action_of_spin {M B : Type} {T : E →ₗ[ℝ] E} {ε : ℝ}
    (F : Frame E M M B) (S : Spin μ D.energy b)
    (inside : ∀ h q π p, S.proj (F.lift h q π p) = F.lift h q π p)
    (span : ∀ x, ∃ h q π p, D.jet (S.proj x) = D.jet (F.lift h q π p))
    (separate : ∀ x, D.jet x = 0 → (∀ j, D.multiplier j x = 0) → x = 0)
    (slice : ∀ h q π p j, D.multiplier j (F.lift h q π p) = 0)
    (pres : ∀ x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j (T x) = 0)
    (comm : ∀ g x, T (S.ρ g x) = S.ρ g (T x))
    (metric : J →ₗ[ℝ] M → ℝ)
    (read : ∀ h q π p, metric (D.jet (F.lift h q π p)) = h)
    (parity : ∀ x, metric (D.jet (T x)) = ε • metric (D.jet x)) :
    F.MetricAction T ε := by
  intro h q π p
  let x := F.lift h q π p
  have eq : T (S.proj x) = S.proj (T x) :=
    project_commutes μ (fun g v => S.ρ g v) S.χ T.toContinuousLinearMap comm x (S.integrable x)
  have px : S.proj x = x := inside h q π p
  rw [px] at eq
  obtain ⟨u,y,w,z,e⟩ := span (T x)
  rw [← eq] at e
  have hu : u = ε • h := by
    rw [← read u y w z, ← e, parity]
    exact congrArg (fun a => ε • a) (read h q π p)
  refine ⟨y,w,z,?_⟩
  change T x = F.lift (ε • h) y w z
  rw [← hu]
  apply sub_eq_zero.mp
  apply separate
  · rw [map_sub, e, sub_self]
  · intro j
    rw [map_sub, pres x (slice h q π p), slice, sub_self]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The metric in the final GLE is exactly the original projected
metric jet. This identification is independent of the bath coordinates. -/
theorem projected_metric {M B : Type} [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (F : Frame E M M B) (S : Spin μ D.energy b)
    (span : ∀ x, ∃ h q π p, D.jet (S.proj x) = D.jet (F.lift h q π p))
    (vertical : ∀ z, D.jet z = 0 → ∀ u, θ u z = θ z u)
    (can : F.CanonicalPairing θ)
    (metric : J →ₗ[ℝ] M → ℝ)
    (read : ∀ h q π p, metric (D.jet (F.lift h q π p)) = h)
    (L : Matrix B M ℝ) (X : Exchange B) (x : E) (i : M) :
    (((F.shear L).exchange X).readout θ).h i (S.proj x) = metric (D.jet (S.proj x)) i := by
  obtain ⟨h,q,π,p,e⟩ := span x
  have hj : D.jet (S.proj x - F.lift h q π p) = 0 := by rw [map_sub, e, sub_self]
  have d : (F.readout θ).h i (S.proj x - F.lift h q π p) = 0 := by
    let a := F.lift 0 0 (Pi.single i 1) 0
    change θ a (S.proj x - F.lift h q π p) - θ (S.proj x - F.lift h q π p) a = 0
    exact sub_eq_zero.mpr (vertical _ hj a)
  rw [map_sub, F.readout_metric can] at d
  rw [F.readout_metric_unchanged, e, read]
  exact sub_eq_zero.mp d

variable [MeasurableInv G] [IsInvInvariant μ]
    {U B : Type} [Fintype U] [DecidableEq U] [Fintype B] [DecidableEq B]
    {A : (U → ℝ) →ₗ[ℝ] E} {env : Submodule ℝ E}
    {T : E →ₗ[ℝ] E} {ε t₀ t₁ : ℝ}

attribute [local instance] MomentumFrames.finite MomentumFrames.dec

/-- The raw chart only needs the four linearized constraints, rest in
the gravitational momentum directions, stability and affine symmetries.
This also covers tests that hold the multipliers fixed. -/
theorem homogeneous_langevin_of_tests
    (R : MomentumFrames μ D.energy b A) (i : R.I)
    (F : Frame E (R.C i) (R.C i) B)
    (zero : ∀ x j, D.first b x j = 0)
    (rest : ∀ u, fderiv ℝ D.energy b (A u) = 0)
    (p8 : HomogeneousStability D.energy b A env) (p9 : R.P9)
    (mom : F.momentum = R.J i) (bathEnv : ∀ q p, F.bath q p ∈ env ⊔ LinearMap.range A)
    (inside : ∀ h q π p, (R.spin i).proj (F.lift h q π p) = F.lift h q π p)
    (span : ∀ x, ∃ h q π p, D.jet ((R.spin i).proj x) = D.jet (F.lift h q π p))
    (vertical : ∀ z, D.jet z = 0 → ∀ u, θ u z = θ z u)
    (separate : ∀ x, D.jet x = 0 → (∀ j, D.multiplier j x = 0) → x = 0)
    (slice : ∀ h q π p j, D.multiplier j (F.lift h q π p) = 0)
    (pres : ∀ x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j (T x) = 0)
    (comm : ∀ g x, T ((R.spin i).ρ g x) = (R.spin i).ρ g (T x))
    (metric : J →ₗ[ℝ] R.C i → ℝ)
    (read : ∀ h q π p, metric (D.jet (F.lift h q π p)) = h)
    (parity : ∀ x, metric (D.jet (T x)) = ε • metric (D.jet x))
    (rotation : (R.spin i).RotationAction θ)
    (times : t₀ < t₁) (symm : AffineSymmetry D.energy θ T (-1) t₀ t₁)
    (bg : T b = b) (sq : ∀ x, T (T x) = x) (sign : ε = 1 ∨ ε = -1)
    (can : F.CanonicalPairing θ) :
    ∃ (L : Matrix B (R.C i) ℝ) (X : Exchange B),
      ((F.shear L).exchange X).Connected D.energy b T ε 1 ∧
      ((F.shear L).exchange X).Symplectic 1 θ ∧
      (∀ x j, (((F.shear L).exchange X).readout θ).h j ((R.spin i).proj x) =
        metric (D.jet ((R.spin i).proj x)) j) ∧
      ((F.shear L).exchange X).ProjectedLaw (R.spin i) θ := by
  have cover := D.cover_of_jets F (R.spin i) zero vertical span
  have act := D.metric_action_of_spin F (R.spin i) inside span separate slice pres comm
    metric read parity
  have withinSpin (q p π) : (R.spin i).proj (F.bath q p + F.momentum π) =
      F.bath q p + F.momentum π := by
    have e : F.bath q p + F.momentum π = F.lift 0 q π p := by
      rw [Frame.bath, Frame.lift, map_zero, zero_add, add_right_comm]
    rw [e, inside]
  obtain ⟨L,X,result,form⟩ := Frame.reduction_of_metric_action R i F
    D.smooth.contDiffAt D.smooth.continuous rest p8 p9
    mom bathEnv withinSpin times symm bg sq sign can act
  exact ⟨L,X,result,form,D.projected_metric F (R.spin i) span vertical can metric read L X,
    result.projected D.smooth.contDiffAt D.smooth.continuous
      (R.spin i) rotation form (F.covers_exchange_shear cover L X)⟩

/-- Homogeneous ADM implication for one spin in a raw dual frame.
Neither an invariant bath nor a projected equation of motion is supplied.
The conclusion applies to every existing twice differentiable ambient
solution, using the same frame and oscillator basis at every time. -/
theorem homogeneous_langevin {Ω : Type} [MeasurableSpace Ω] (C : CellFamily Ω)
    (R : MomentumFrames μ D.energy b A) (i : R.I)
    (F : Frame E (R.C i) (R.C i) B)
    (flat : ∀ j, D.multiplier j b = if j = 0 then 1 else 0)
    (rest : C.DirichletStationary D.energy θ b t₀ t₁)
    (multipliers : ∀ j : Fin 4, ∃ u, D.jet u = 0 ∧
      ∀ k, D.multiplier k u = if k = j then 1 else 0)
    (τ : Fin 4 → ℝ → E → E)
    (homogeneous : ∀ j, j ≠ 0 → ∀ᶠ r in 𝓝 (0 : ℝ), τ j r b = b)
    (generates : ∀ j, j ≠ 0 → ∀ u, D.first b u j =
      θ u (deriv (fun r => τ j r b) 0) - θ (deriv (fun r => τ j r b) 0) u)
    (p8 : C.Stable D.energy b A env) (p9 : R.P9)
    (mom : F.momentum = R.J i) (bathEnv : ∀ q p, F.bath q p ∈ env ⊔ LinearMap.range A)
    (inside : ∀ h q π p, (R.spin i).proj (F.lift h q π p) = F.lift h q π p)
    (span : ∀ x, ∃ h q π p, D.jet ((R.spin i).proj x) = D.jet (F.lift h q π p))
    (vertical : ∀ z, D.jet z = 0 → ∀ u, θ u z = θ z u)
    (separate : ∀ x, D.jet x = 0 → (∀ j, D.multiplier j x = 0) → x = 0)
    (slice : ∀ h q π p j, D.multiplier j (F.lift h q π p) = 0)
    (pres : ∀ x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j (T x) = 0)
    (comm : ∀ g x, T ((R.spin i).ρ g x) = (R.spin i).ρ g (T x))
    (metric : J →ₗ[ℝ] R.C i → ℝ)
    (read : ∀ h q π p, metric (D.jet (F.lift h q π p)) = h)
    (parity : ∀ x, metric (D.jet (T x)) = ε • metric (D.jet x))
    (rot : ∀ g, C.Invariant D.energy θ
      ((R.spin i).ρ g).toContinuousLinearMap.toLinearMap 1 t₀ t₁)
    (times : t₀ < t₁) (symm : C.Invariant D.energy θ T (-1) t₀ t₁)
    (bg : T b = b) (sq : ∀ x, T (T x) = x) (sign : ε = 1 ∨ ε = -1)
    (can : F.CanonicalPairing θ) :
    (∀ x j, D.first b x j = 0) ∧
    ∃ (L : Matrix B (R.C i) ℝ) (X : Exchange B),
      ((F.shear L).exchange X).Connected D.energy b T ε 1 ∧
      ((F.shear L).exchange X).Symplectic 1 θ ∧
      (∀ x j, (((F.shear L).exchange X).readout θ).h j ((R.spin i).proj x) =
        metric (D.jet ((R.spin i).proj x)) j) ∧
      ((F.shear L).exchange X).ProjectedLaw (R.spin i) θ := by
  have static := C.stationary_of_action D.smooth times rest
  have zero := D.homogeneous_first flat static multipliers τ homogeneous generates
  have rotation : (R.spin i).RotationAction θ :=
    ⟨t₀,t₁,times,fun g => C.affine (Or.inl rfl) (rot g)⟩
  have stable := C.stability (D.smooth.differentiable (by norm_num)) p8
  exact ⟨zero, D.homogeneous_langevin_of_tests R i F zero (fun u => static (A u))
    stable p9 mom bathEnv inside span vertical separate slice pres comm metric read parity
    rotation times (C.affine (Or.inr rfl) symm) bg sq sign can⟩

end ADM
end FormalizingStuff.CaldeiraLeggettGravity
