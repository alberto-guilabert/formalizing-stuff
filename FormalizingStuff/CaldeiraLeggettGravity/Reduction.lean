module

public import FormalizingStuff.CaldeiraLeggettGravity.Dynamics

/-! # Finite real sector, from (87) through (112) -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity

variable {M C B : Type} [Fintype M] [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B]

/-- Data about a trajectory needed at the observation time. The only
dynamical assumption is Hamilton's first-variation law for the energy.
The derivative of v is needed just in the canonical directions. -/
structure MotionAt (s : Sector M C B) (D : Matrix C M ℝ)
    (m : BathModes s.EQ (s.reduced D).EP) (t : ℝ) where
  T : Set ℝ
  segment : Set.uIcc 0 t ⊆ T
  interior : T ∈ 𝓝 t
  h : ℝ → M → ℝ
  v : ℝ → M → ℝ
  acc : M → ℝ
  π : ℝ → C → ℝ
  dπ : ℝ → C → ℝ
  x : ℝ → B → ℝ
  dx : ℝ → B → ℝ
  p : ℝ → B → ℝ
  dp : ℝ → B → ℝ
  law : ∀ u ∈ T, s.HamiltonAt D m (h u) (v u) (π u) (dπ u) (x u) (dx u) (p u) (dp u)
  metric : ∀ u ∈ Set.uIcc 0 t, ∀ i, HasDerivAt (fun r => h r i) (v u i) u
  acceleration : ∀ i, HasDerivAt (fun r => (D *ᵥ v r) i) ((D *ᵥ acc) i) t
  momentum : ∀ i, HasDerivAt (fun r => π r i) (dπ t i) t
  bathPosition : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun r => x r j) (dx u j) u
  bathMomentum : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun r => p r j) (dp u j) u
  integrable : ∀ j, IntervalIntegrable
    (fun r => Real.cos (m.ω j * (t - r)) / m.ω j ^ 2 *
      ((s.coupling D m)ᵀ *ᵥ v r) j) volume 0 t

/-- Common reduction for every phase point and every admissible trajectory
in a real parity block. Neither positivity of K nor vacuum matching is used. -/
theorem Sector.reduction_and_dynamics (s : Sector M C B) (o : OddBlocks M C B)
    (D : Matrix C M ℝ) (ε : ℝ) (hsign : ε = 1 ∨ ε = -1)
    (parity : ∀ h Q π P, s.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) +
      o.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) =
      s.energy h Q π P + o.energy h Q π P)
    (hK : s.Kᵀ = s.K) (hk : IsUnit s.K.det) (hV : s.Vᵀ = s.V)
    (hQ : s.EQᵀ = s.EQ) (hP : s.EPᵀ = s.EP) (stable : s.Stable) :
    ∃ m : BathModes s.EQ (s.reduced D).EP,
      (∀ h Q π P, s.energy h Q π P + o.energy h Q π P =
        s.clEnergy D m h (π + s.T *ᵥ P) (m.Wᵀ *ᵥ (Q - s.S D *ᵥ h)) (m.Uᵀ *ᵥ P)) ∧
      (∀ π P dh dQ, π ⬝ᵥ D *ᵥ dh + P ⬝ᵥ dQ =
        (π + s.T *ᵥ P) ⬝ᵥ D *ᵥ dh +
          (m.Uᵀ *ᵥ P) ⬝ᵥ m.Wᵀ *ᵥ (dQ - s.S D *ᵥ dh)) ∧
      (∀ (t : ℝ) (z : MotionAt s D m t) (i : M),
        ((Dᵀ * s.K⁻¹ * D) *ᵥ z.acc + s.effectiveV *ᵥ z.h t) i +
          (∫ r in (0 : ℝ)..t, (damping (s.coupling D m) m.ω (t - r) *ᵥ z.v r) i) =
          initialForce (s.coupling D m) m.ω (z.h 0) (z.x 0) (z.p 0) t i) := by
  obtain ⟨hp, pq, qp, hπ⟩ := (timeReversal_iff s o hsign).mp parity
  obtain ⟨m, energy, form⟩ := s.canonical_reduction D hK hk hQ hP stable
  refine ⟨m, ?_, form, ?_⟩
  · intro h Q π P
    simp [OddBlocks.energy, hp, pq, qp, hπ, energy]
  · intro t z i
    exact s.langevin D m hK hk hV hQ t z.T z.segment z.interior z.h z.v z.π z.dπ
      z.x z.dx z.p z.dp z.acc z.law z.metric z.acceleration z.momentum z.bathPosition
      z.bathMomentum z.integrable i

end FormalizingStuff.CaldeiraLeggettGravity
