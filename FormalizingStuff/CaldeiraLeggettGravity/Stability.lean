module

public import FormalizingStuff.CaldeiraLeggettGravity.Hamiltonian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # Localized strict positivity, §VI.C, footnote 11

A is a domain of polynomial symbols and ev evaluates them. A common
denominator is cleared before taking the determinant. A polynomial kernel
vector takes the place of a local smooth eigenvector selection.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
namespace FourierStability

variable {X I A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [HasContDiffBump X] [MeasurableSpace X] [Fintype I] [CommRing A]

/-- The part of (26) needed here. Test the Fourier quadratic form just on
polynomial vectors times compactly supported smooth cutoffs. The packet is
nonzero at the center, and its closed support stays in the regular set. -/
def StablePackets (μ : Measure X) (Ω : Set X) (E : X → Matrix I I ℝ)
    (ev : X → A →+* ℝ) : Prop :=
  ∀ k ∈ Ω, ∀ v : I → A, (ev k) ∘ v ≠ 0 →
    ∀ b : ContDiffBump k, Metric.closedBall k b.rOut ⊆ Ω →
      0 < ∫ y, (b y)^2 * (((ev y) ∘ v) ⬝ᵥ E y *ᵥ ((ev y) ∘ v)) ∂μ

/-- A negative direction surviving near k would contradict stability of
one smooth packet. This statement is pointwise on the regular set. -/
theorem packet_positive {μ : Measure X} {Ω : Set X} {E : X → Matrix I I ℝ}
    {ev : X → A →+* ℝ} (hΩ : IsOpen Ω) (stable : StablePackets μ Ω E ev)
    {k : X} (hk : k ∈ Ω) (v : I → A) (hv : ev k ∘ v ≠ 0)
    (h : ∀ᶠ y in 𝓝 k, (ev y ∘ v) ⬝ᵥ E y *ᵥ (ev y ∘ v) ≤ 0) : False := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hΩ.mem_nhds hk) h)
  let b : ContDiffBump k := ⟨r / 2, r, by linarith, by linarith⟩
  apply (stable k hk v hv b (fun _ hy => (hs hy).1)).not_ge
  apply integral_nonpos
  intro y
  by_cases hy : y ∈ Metric.closedBall k r
  · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hs hy).2
  · have hz : b y = 0 := by
      by_contra hne
      have hm : y ∈ Function.support b := hne
      rw [b.support_eq] at hm
      exact hy (Metric.ball_subset_closedBall hm)
    simp [hz]

/-- Strict positivity almost everywhere. The inputs about the symbol are
rationality on Ω, continuity there, and the zero-set theorem for nonzero
polynomials. No invertibility of the numerator is assumed. -/
theorem posDef_ae [DecidableEq I] [IsDomain A] (μ : Measure X) (Ω : Set X)
    (hΩ : IsOpen Ω) (full : ∀ᵐ k ∂μ, k ∈ Ω)
    (E : X → Matrix I I ℝ) (sym : ∀ k ∈ Ω, (E k).IsHermitian)
    (cont : ∀ k ∈ Ω, ∀ v, ContinuousAt (fun y => v ⬝ᵥ E y *ᵥ v) k)
    (ev : X → A →+* ℝ) (const : ℝ → A) (he : ∀ k c, ev k (const c) = c)
    (zeros : ∀ p : A, p ≠ 0 → ∀ᵐ k ∂μ, ev k p ≠ 0)
    (N : Matrix I I A) (d : X → ℝ) (hd : ∀ k ∈ Ω, d k ≠ 0)
    (rational : ∀ k ∈ Ω, N.map (ev k) = d k • E k)
    (stable : StablePackets μ Ω E ev) : ∀ᵐ k ∂μ, (E k).PosDef := by
  by_cases hdet : N.det = 0
  · obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    filter_upwards [full, zeros (v i) hi] with k hk hki
    exfalso
    apply packet_positive hΩ stable hk v (fun hh => hki (congrFun hh i))
    filter_upwards [hΩ.mem_nhds hk] with y hy
    have hker : d y • (E y *ᵥ (ev y ∘ v)) = 0 := by
      rw [← smul_mulVec, ← rational y hy]
      funext j
      rw [← RingHom.map_mulVec, hNv, Pi.zero_apply, map_zero, Pi.zero_apply]
    rw [(smul_eq_zero.mp hker).resolve_left (hd y hy), dotProduct_zero]
  filter_upwards [full, zeros N.det hdet] with k hk hn
  have psd : (E k).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (sym k hk)
    intro v
    simp only [star_trivial]
    by_cases hv : v = 0
    · simp [hv]
    by_contra! hneg
    have hc (y : X) : ev y ∘ (const ∘ v) = v := funext fun j => he y (v j)
    apply packet_positive hΩ stable hk (const ∘ v) (by rw [hc]; exact hv)
    filter_upwards [(cont k hk v).eventually (gt_mem_nhds hneg)] with y hy
    rw [hc]
    exact le_of_lt hy
  apply psd.posDef_iff_det_ne_zero.mpr
  intro hz
  apply hn
  rw [RingHom.map_det]
  change (N.map (ev k)).det = 0
  rw [rational k hk, det_smul, hz, mul_zero]

end FourierStability
end FormalizingStuff.CaldeiraLeggettGravity
