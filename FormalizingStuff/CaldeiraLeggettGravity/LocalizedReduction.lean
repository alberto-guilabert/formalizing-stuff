module

public import FormalizingStuff.CaldeiraLeggettGravity.StaticPackets
public import FormalizingStuff.CaldeiraLeggettGravity.Auxiliary
public import FormalizingStuff.CaldeiraLeggettGravity.Transport
import Mathlib.Tactic.Abel

/-! # Restricting the full localized velocity equation to a real sector

The physical chart is supplied before the parity exchange. It is allowed
to vary with k. No smoothness of those charts is needed for positivity.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open Variation JetSymbol

variable {J C I M N B : Type} [Fintype J] [DecidableEq J]
    [Fintype I] [Fintype C] [Fintype M] [Fintype N] [Fintype B]
    [DecidableEq M] [DecidableEq N] [DecidableEq B]
    {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G}
    [IsInvInvariant μ]

/-- A chart in the original paired jet space. The inclusions concern
the linear representation and the location of the raw variables. -/
structure Chart (μ : Measure G) (S : JetSymbol J C I) (k : Wave)
    (F : Frame (J → ℝ) M N B) (H : (J → ℝ) → ℝ) (b : J → ℝ)
    (T : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (ε : ℝ) where
  spin : Spin μ H b
  smooth : ContDiffAt ℝ 2 H b
  entries : S.H = Frame.block (hessian H b) LinearMap.id LinearMap.id
  kinetic : IsUnit (F.even (hessian H b)).K.det
  inside : ∀ q p π, spin.proj (F.bath q p + F.momentum π) = F.bath q p + F.momentum π
  U : Type
  finite : Fintype U
  dec : DecidableEq U
  aux : (U → ℝ) →ₗ[ℝ] (J → ℝ)
  auxiliaryK : letI := finite
               letI := dec
               IsUnit (Frame.block (hessian H b) aux aux).det
  raw : Frame (J → ℝ) M N B
  slice : letI := finite
          letI := dec
          ∀ h q π p, F.lift h q π p =
            Auxiliary.eliminate (hessian H b) aux (raw.lift h q π p)
  span : ∀ u, ∃ v w, spin.proj (S.P.map (ev k) *ᵥ u) = F.momentum v + aux w
  momentum : ∀ v, ∃ u, S.P.map (ev k) *ᵥ u = F.momentum v
  env : ∀ q p, ∃ z u, S.jet k z u = F.bath q p ∧ (z = 0 → q = 0 ∧ p = 0)
  A : Matrix B B ℝ
  involution : A * A = 1
  sign : ε = 1 ∨ ε = -1
  metric : ∀ h, T (F.metric h) = F.metric (ε • h)
  πtime : ∀ π, T (F.momentum π) = F.momentum (-ε • π)
  bath : ∀ q p, T (F.bath q p) = F.bath (A *ᵥ q) (-(Aᵀ *ᵥ p))

theorem Chart.connect {S : JetSymbol J C I} {k : Wave} {F : Frame (J → ℝ) M N B}
    {H : (J → ℝ) → ℝ} {b : J → ℝ} {T : (J → ℝ) →ₗ[ℝ] (J → ℝ)} {ε : ℝ}
    (c : Chart μ S k F H b T ε)
    (invariant : ∀ h q π p, let x := F.lift h q π p
                            hessian H b (T x) (T x) = hessian H b x x)
    (positive : ∀ z, z ≠ 0 → ∀ w, S.fixed k (S.jet k z w) →
      0 < S.jet k z w ⬝ᵥ S.H *ᵥ S.jet k z w)
    (D : Matrix N M ℝ) : ∃ X : Exchange B, (F.exchange X).Connected H b T ε D := by
  let _ := c.finite
  let _ := c.dec
  obtain ⟨X,hX⟩ := Exchange.exists_of_involution c.A c.involution c.sign
  let Y := F.exchange X
  let s := Y.even (hessian H b)
  let o := Y.odd (hessian H b)
  have rev (h q π p) : T (Y.lift h q π p) = Y.lift (ε • h) (ε • q) (-ε • π) (-ε • p) := by
    obtain ⟨hq,hp⟩ := X.intertwine hX q p
    unfold Y
    rw [Frame.exchange_lift, F.time_lift c.A c.metric c.πtime c.bath, hq, hp, Frame.exchange_lift]
  have parity : ∀ h q π p,
      s.energy (ε • h) (ε • q) (-ε • π) (-ε • p) + o.energy (ε • h) (ε • q) (-ε • π) (-ε • p)
        = s.energy h q π p + o.energy h q π p := by
    intro h q π p
    unfold s o
    rw [Y.quadratic _ (symmetric c.smooth), Y.quadratic _ (symmetric c.smooth), ← rev]
    unfold Y
    rw [Frame.exchange_lift, invariant]
  have zeros := (timeReversal_iff s o c.sign).mp parity
  have hk : IsUnit s.K.det := c.kinetic
  have pair (x y) : x ⬝ᵥ S.H *ᵥ y = hessian H b x y := by
    rw [c.entries, Frame.pairing]
    rfl
  have hs : s.Stable := by
    intro q p hn
    let π := -(s.T *ᵥ p)
    obtain ⟨z,r,hz,inj⟩ := c.env (X.q q p) (X.p q p)
    obtain ⟨w,hw⟩ := c.momentum π
    have nz : z ≠ 0 := by
      intro he
      obtain ⟨eq,ep⟩ := inj he
      have zero : q = 0 ∧ p = 0 := by simpa [eq,ep,eq_comm] using X.recover q p
      exact hn.elim (· zero.1) (· zero.2)
    have jetEq : S.jet k z (r + w) = Y.bath q p + Y.momentum π := by
      unfold Y
      rw [jet, mulVec_add, ← add_assoc, ← jet, hz, hw, Frame.exchange_bath]
      rfl
    have e : S.jet k z (r + w) = Y.lift 0 q π p := by
      rw [jetEq, Frame.bath, Frame.lift, map_zero, zero_add]
      abel
    have projected : c.spin.proj (S.jet k z (r + w)) = S.jet k z (r + w) := by
      rw [jetEq]
      unfold Y
      rw [Frame.exchange_bath]
      exact c.inside _ _ _
    have crit : S.fixed k (S.jet k z (r + w)) := by
      classical
      funext j
      obtain ⟨v,u,hv⟩ := c.span (Pi.single j 1)
      have haux : hessian H b (c.aux u) (S.jet k z (r + w)) = 0 := by
        rw [e]
        unfold Y
        rw [Frame.exchange_lift, c.slice, Auxiliary.stationary _ _ c.auxiliaryK]
      rw [← single_one_dotProduct j ((S.P.map (ev k))ᵀ *ᵥ S.H *ᵥ S.jet k z (r + w)),
          dotProduct_transpose_mulVec, dotProduct_comm,
          pair, ← projected, ← c.spin.adjoint c.smooth, hv, map_add, add_apply, haux, add_zero,
          symmetric c.smooth, jetEq]
      exact Y.critical c.smooth hk zeros.2.1 q p v
    have he := positive z nz (r + w) crit
    rw [pair, e] at he
    have eq := Y.quadratic _ (symmetric c.smooth) 0 q π p
    change s.energy 0 q π p + o.energy 0 q π p = _ at eq
    simp only [OddBlocks.energy, zeros.1, zeros.2.1, zeros.2.2.1, zeros.2.2.2,
      zero_mulVec, dotProduct_zero, add_zero] at eq
    exact eq.symm ▸ half_pos he
  have hK : s.Kᵀ = s.K := Frame.symmetric_block _ (symmetric c.smooth) _
  have hV : s.Vᵀ = s.V := Frame.symmetric_block _ (symmetric c.smooth) _
  have hQ : s.EQᵀ = s.EQ := Frame.symmetric_block _ (symmetric c.smooth) _
  have hP : s.EPᵀ = s.EP := Frame.symmetric_block _ (symmetric c.smooth) _
  exact ⟨X, fun h q π p => (Y.second_energy c.smooth h q π p).symm, rev, zeros,
    ⟨hK, hV, hQ, hP, hk⟩, hs, s.reduction_and_dynamics o D ε c.sign parity hK hk hV hQ hP hs⟩

/-- Simultaneously for all compatible charts at almost every retained k.
The quantifiers do not assert a measurable basis selection. -/
theorem LocalModel.reduction_all {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [DecidableEq C] [DecidableEq I] {L : X ≃L[ℝ] Wave} {Ω : Set Wave}
    {S : JetSymbol J (C × Fin 2) (I × Fin 2)}
    (model : LocalModel X I C) (a : model.Analysis L Ω S) (stable : model.P8)
    (hΩ : IsOpen Ω) (sep : ∀ k ∈ Ω, -k ∉ Ω) (p9 : S.K.det ≠ 0) (μ : Measure G)
    [IsInvInvariant μ] {W : Type} [Fintype W]
    (full : Matrix J (W × Fin 2) Poly) (T : (J → ℝ) →ₗ[ℝ] (J → ℝ))
    (symm : StaticSymmetry full S.H T L Ω) :
    ∀ᵐ k ∂volume.restrict Ω, ∀ {M N B : Type} [Fintype M] [Fintype N] [Fintype B]
      [DecidableEq M] [DecidableEq N] [DecidableEq B] (D : Matrix N M ℝ)
      (F : Frame (J → ℝ) M N B) H b ε,
      Chart μ S k F H b T ε →
      (∀ h q π p, ∃ w, full.map (ev k) *ᵥ w = F.lift h q π p) →
      ∃ Y : Exchange B, (F.exchange Y).Connected H b T ε D := by
  filter_upwards [model.positive a stable hΩ sep p9, ae_restrict_mem hΩ.measurableSet]
    with k hk hmem
  intro M N B _ _ _ _ _ _ D F H b ε chart span
  apply chart.connect _ hk D
  intro h q π p
  obtain ⟨w,hw⟩ := span h q π p
  have he := symm.pointwise full S.H T hΩ sep k hmem w
  simp only [defect, hw, chart.entries, Frame.pairing, LinearMap.id_apply] at he
  exact sub_eq_zero.mp he

theorem LocalModel.reduction {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [DecidableEq C] [DecidableEq I] {L : X ≃L[ℝ] Wave} {Ω : Set Wave}
    {S : JetSymbol J (C × Fin 2) (I × Fin 2)}
    (model : LocalModel X I C) (a : model.Analysis L Ω S) (stable : model.P8)
    (hΩ : IsOpen Ω) (sep : ∀ k ∈ Ω, -k ∉ Ω) (p9 : S.K.det ≠ 0) (μ : Measure G)
    [IsInvInvariant μ] (D : Matrix N M ℝ) {W : Type} [Fintype W]
    (full : Matrix J (W × Fin 2) Poly) (T : (J → ℝ) →ₗ[ℝ] (J → ℝ))
    (symm : StaticSymmetry full S.H T L Ω) :
    ∀ᵐ k ∂volume.restrict Ω, ∀ (F : Frame (J → ℝ) M N B) H b ε,
      Chart μ S k F H b T ε →
      (∀ h q π p, ∃ w, full.map (ev k) *ᵥ w = F.lift h q π p) →
      ∃ Y : Exchange B, (F.exchange Y).Connected H b T ε D := by
  filter_upwards [model.reduction_all a stable hΩ sep p9 μ full T symm] with k hk
  exact hk D

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
