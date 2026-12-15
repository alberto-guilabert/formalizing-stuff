module

public import FormalizingStuff.CaldeiraLeggettGravity.HomogeneousReduction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Transport of the original variational equation

The admissibility conditions here are on the original canonical trajectory,
before (94) and (102). The Hamiltonian equation is tested in the original
field space. The exact differential from a parity exchange cancels.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

variable {E M C B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hamilton's linearized equation on the original field space, allowing
a degenerate two-form (multiplier or constraint directions). -/
def Linearized (H : E → ℝ) (b : E) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x v : E) : Prop :=
  ∀ u, hessian H b x u = θ u v - θ v u

theorem linearize [FiniteDimensional ℝ E] {H : E → ℝ} {b x v : E}
    (smooth : ContDiffAt ℝ 2 H b) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    {γ velocity : ℝ → E} (base : γ 0 = b)
    (hx : HasDerivAt γ x 0) (hv : HasDerivAt velocity v 0)
    (law : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u,
      fderiv ℝ H (γ r) u = θ u (velocity r) - θ (velocity r) u) :
    Linearized H b θ x v := by
  intro u
  have d := (derivative_covector smooth base hx).clm_apply (hasDerivAt_const (0 : ℝ) u)
  rw [map_zero, add_zero] at d
  have h := ((θ u).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hv).fun_sub
    ((θ.flip u).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hv)
  exact d.unique (h.congr_of_eventuallyEq (law.mono fun _ h' => h' u))

variable [Fintype M] [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B]

namespace Frame
variable (F : Frame E M C B) (D : Matrix C M ℝ) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- Identification of the canonical two-form, in either chart. -/
def Symplectic : Prop :=
  ∀ h q π p u y w z,
    θ (F.lift u y w z) (F.lift h q π p) - θ (F.lift h q π p) (F.lift u y w z) =
      w ⬝ᵥ D *ᵥ h - π ⬝ᵥ D *ᵥ u + (z ⬝ᵥ q - y ⬝ᵥ p)

omit [DecidableEq C] in
theorem exchange_symplectic (X : Exchange B)
    (can : ∀ h q π p u y w z, θ (F.lift h q π p) (F.lift u y w z) =
      π ⬝ᵥ D *ᵥ u + p ⬝ᵥ y) : (F.exchange X).Symplectic D θ := by
  intro h q π p u y w z
  rw [exchange_lift, exchange_lift, can, can, X.potential, X.potential, dotProduct_comm y p]
  ring

omit [Fintype M] [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B] in
private theorem lift_line (h q π p u y w z) (r : ℝ) :
    F.lift (h + r • u) (q + r • y) (π + r • w) (p + r • z) =
      F.lift h q π p + r • F.lift u y w z := by
  simp only [lift, map_add, map_smul, smul_add]
  abel

omit [DecidableEq C] [DecidableEq B] in
theorem variation {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b)
    (can : F.Symplectic D θ) {h v q dq π dπ p dp}
    (law : Linearized H b θ (F.lift h q π p) (F.lift v dq dπ dp))
    (u y w z) :
    HasDerivAt (fun r : ℝ =>
      let X := F.lift (h + r • u) (q + r • y) (π + r • w) (p + r • z)
      hessian H b X X / 2)
      (w ⬝ᵥ D *ᵥ v - dπ ⬝ᵥ D *ᵥ u + (z ⬝ᵥ dq - y ⬝ᵥ dp)) 0 := by
  let X := F.lift h q π p
  let Y := F.lift u y w z
  have hd : HasDerivAt (fun r : ℝ => X + r • Y) Y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add X
  have d := (((hessian H b).hasFDerivAt.comp_hasDerivAt 0 hd).clm_apply hd).div_const 2
  simp only [Function.comp_def, zero_smul, add_zero, symmetric smooth Y X, add_self_div_two] at d
  rw [show hessian H b X Y = _ from law Y, can] at d
  simp only [F.lift_line]
  exact d

end Frame

namespace Sector
variable (s : Sector M C B) (D : Matrix C M ℝ)
    (m : BathModes s.EQ (s.reduced D).EP)

/-- Pullback of a variational law. This works for an arbitrary function
E₀ once its energy equality and one-form identity have been proved. -/
theorem transport {E₀ : (M → ℝ) → (B → ℝ) → (C → ℝ) → (B → ℝ) → ℝ}
    (energy : ∀ h q π p, E₀ h q π p =
      s.clEnergy D m h (π + s.T *ᵥ p) (m.Wᵀ *ᵥ (q - s.S D *ᵥ h)) (m.Uᵀ *ᵥ p))
    (form : ∀ π p u y, π ⬝ᵥ D *ᵥ u + p ⬝ᵥ y =
      (π + s.T *ᵥ p) ⬝ᵥ D *ᵥ u + (m.Uᵀ *ᵥ p) ⬝ᵥ m.Wᵀ *ᵥ (y - s.S D *ᵥ u))
    {h v q dq π dπ p dp}
    (law : ∀ u y w z, HasDerivAt
      (fun r : ℝ => E₀ (h + r • u) (q + r • y) (π + r • w) (p + r • z))
      (w ⬝ᵥ D *ᵥ v - dπ ⬝ᵥ D *ᵥ u + (z ⬝ᵥ dq - y ⬝ᵥ dp)) 0) :
    s.HamiltonAt D m h v (π + s.T *ᵥ p) (dπ + s.T *ᵥ dp)
      (m.Wᵀ *ᵥ (q - s.S D *ᵥ h)) (m.Wᵀ *ᵥ (dq - s.S D *ᵥ v))
      (m.Uᵀ *ᵥ p) (m.Uᵀ *ᵥ dp) := by
  intro u w y z
  let Y := m.U *ᵥ y + s.S D *ᵥ u
  let Z := m.W *ᵥ z
  let W := w - s.T *ᵥ Z
  have hy : m.Wᵀ *ᵥ (Y - s.S D *ᵥ u) = y := by
    rw [show Y = _ from rfl, add_sub_cancel_right, mulVec_mulVec, m.dual, one_mulVec]
  have hz : m.Uᵀ *ᵥ Z = z := by
    have ht : m.Uᵀ * m.W = 1 := by simpa using congrArg transpose m.dual
    rw [show Z = _ from rfl, mulVec_mulVec, ht, one_mulVec]
  have hw : W + s.T *ᵥ Z = w := sub_add_cancel _ _
  have dl := law u Y W Z
  have f1 := form W Z v dq
  have f2 := form dπ dp u Y
  rw [hw, hz] at f1
  rw [hy, dotProduct_comm dp Y, dotProduct_comm (m.Uᵀ *ᵥ dp)] at f2
  convert dl using 1
  · funext r
    rw [energy, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul, hz]
    rw [show π + r • W + (s.T *ᵥ p + r • s.T *ᵥ Z) =
          π + s.T *ᵥ p + r • w by rw [← hw, smul_add]; abel,
        show q + r • Y - (s.S D *ᵥ h + r • s.S D *ᵥ u) =
          q - s.S D *ᵥ h + r • (Y - s.S D *ᵥ u) by rw [smul_sub]; abel,
        mulVec_add, mulVec_smul, hy]
  · linarith only [f1, f2]

end Sector

/-- An existing trajectory in a chosen sector. The equation is tested on
the original fields. In an isolated sector one only needs tests in the
frame range. The smoothness assumptions below are weaker than M7. -/
structure Solution (F : Frame E M C B) (H : E → ℝ) (b : E)
    (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (t : ℝ) where
  T : Set ℝ
  segment : Set.uIcc 0 t ⊆ T
  interior : T ∈ 𝓝 t
  h : ℝ → M → ℝ
  v : ℝ → M → ℝ
  acc : ℝ → M → ℝ
  π : ℝ → C → ℝ
  dπ : ℝ → C → ℝ
  q : ℝ → B → ℝ
  dq : ℝ → B → ℝ
  p : ℝ → B → ℝ
  dp : ℝ → B → ℝ
  law : ∀ r ∈ T, Linearized H b θ (F.lift (h r) (q r) (π r) (p r))
    (F.lift (v r) (dq r) (dπ r) (dp r))
  dh : ∀ r ∈ T, ∀ i, HasDerivAt (fun u => h u i) (v r i) r
  dv : ∀ r ∈ T, ∀ i, HasDerivAt (fun u => v u i) (acc r i) r
  dm : ∀ r ∈ T, ∀ i, HasDerivAt (fun u => π u i) (dπ r i) r
  dx : ∀ r ∈ T, ∀ i, HasDerivAt (fun u => q u i) (dq r i) r
  dy : ∀ r ∈ T, ∀ i, HasDerivAt (fun u => p u i) (dp r i) r

namespace Solution
variable {F : Frame E M C B} {H : E → ℝ} {b : E} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {t : ℝ} (a : Solution F H b θ t) (s : Sector M C B) (D : Matrix C M ℝ)
    (m : BathModes s.EQ (s.reduced D).EP)

/-- Construct every field of MotionAt, including integrability of the
actual memory kernel, from the first variation in the original frame. -/
def motion (smooth : ContDiffAt ℝ 2 H b) (can : F.Symplectic D θ)
    (energy : ∀ h q π p, hessian H b (F.lift h q π p) (F.lift h q π p) / 2 =
      s.clEnergy D m h (π + s.T *ᵥ p) (m.Wᵀ *ᵥ (q - s.S D *ᵥ h)) (m.Uᵀ *ᵥ p))
    (form : ∀ π p u y, π ⬝ᵥ D *ᵥ u + p ⬝ᵥ y =
      (π + s.T *ᵥ p) ⬝ᵥ D *ᵥ u + (m.Uᵀ *ᵥ p) ⬝ᵥ m.Wᵀ *ᵥ (y - s.S D *ᵥ u)) :
    MotionAt s D m t where
  T := a.T
  segment := a.segment
  interior := a.interior
  h := a.h
  v := a.v
  acc := a.acc t
  π r := a.π r + s.T *ᵥ a.p r
  dπ r := a.dπ r + s.T *ᵥ a.dp r
  x r := m.Wᵀ *ᵥ (a.q r - s.S D *ᵥ a.h r)
  dx r := m.Wᵀ *ᵥ (a.dq r - s.S D *ᵥ a.v r)
  p r := m.Uᵀ *ᵥ a.p r
  dp r := m.Uᵀ *ᵥ a.dp r
  law r hr := s.transport D m energy form (F.variation D θ smooth can (a.law r hr))
  metric r hr := a.dh r (a.segment hr)
  acceleration := mulVec_deriv D a.v (a.acc t) t (a.dv t (mem_of_mem_nhds a.interior))
  momentum i := by
    have ht := mem_of_mem_nhds a.interior
    exact (a.dm t ht i).fun_add (mulVec_deriv s.T a.p (a.dp t) t (a.dy t ht) i)
  bathPosition r hr := by
    have ht := a.segment hr
    apply mulVec_deriv
    exact fun i => (a.dx r ht i).fun_sub (mulVec_deriv (s.S D) a.h (a.v r) r (a.dh r ht) i)
  bathMomentum r hr := mulVec_deriv m.Uᵀ a.p (a.dp r) r (a.dy r (a.segment hr))
  integrable j := by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    have hc := (mulVec_deriv (s.coupling D m)ᵀ a.v (a.acc r) r
      (a.dv r (a.segment hr)) j).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.mul (by fun_prop) hc

end Solution

namespace Frame
variable [DecidableEq M] {F : Frame E M C B} {H : E → ℝ} {b : E} {T : E →ₗ[ℝ] E}
    {ε : ℝ} {D : Matrix C M ℝ} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- Original projected Hamiltonian solutions satisfy the Langevin law
with one and the same choice of oscillator basis. -/
theorem Connected.dynamics (result : F.Connected H b T ε D)
    (smooth : ContDiffAt ℝ 2 H b) (can : F.Symplectic D θ) :
    let s := F.even (hessian H b)
    ∃ m : BathModes s.EQ (s.reduced D).EP,
    ∀ (t : ℝ) (a : Solution F H b θ t) (j : M),
      ((Dᵀ * s.K⁻¹ * D) *ᵥ a.acc t + s.effectiveV *ᵥ a.h t) j +
        (∫ r in (0 : ℝ)..t, (damping (s.coupling D m) m.ω (t - r) *ᵥ a.v r) j) =
        initialForce (s.coupling D m) m.ω (a.h 0)
          (m.Wᵀ *ᵥ (a.q 0 - s.S D *ᵥ a.h 0)) (m.Uᵀ *ᵥ a.p 0) t j := by
  intro s
  obtain ⟨_, _, _, _, _, m, energy, form, gle⟩ := result
  refine ⟨m, fun t a j => gle t (a.motion s D m smooth can ?_ form) j⟩
  intro h q π p
  rw [← energy, F.quadratic _ (symmetric smooth)]

end Frame

end FormalizingStuff.CaldeiraLeggettGravity
