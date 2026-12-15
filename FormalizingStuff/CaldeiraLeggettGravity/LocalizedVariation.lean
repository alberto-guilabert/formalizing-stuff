module

public import FormalizingStuff.CaldeiraLeggettGravity.RealPackets

/-! # Localized transfer of the fixed-geometry test

This separates the analytic obligations (a differentiable branch,
differentiation in the volume limit and the paired Hessian formula)
from stability. The constrained momentum derivative is arbitrary. It
drops out against the explicitly constructed test momentum.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open RealPacket

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {I C J : Type} [Fintype I] [Fintype C] [Fintype J] [DecidableEq C]
    {L : X ≃L[ℝ] Wave} {Ω : Set Wave}
    {S : JetSymbol J (C × Fin 2) (I × Fin 2)}

abbrev Fields (X I : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := I → 𝓢(X, ℝ)

/-- The unprojected finite-cell Hamiltonian in perturbation variables.
The other fields are held at their Minkowski values. -/
structure LocalModel (X I C : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  H : ℝ → Fields X I → Fields X C → ℝ
  δ : Fields X I → Fields X C → (Fields X I × Fields X C) →ₗ[ℝ] ℝ
  π : Fields X I → ℝ → Fields X C
  dπ : Fields X I → ℝ → Fields X C

namespace LocalModel
variable (M : LocalModel X I C)

def fixedEnergy (V : ℝ) (z : Fields X I) (t : ℝ) := M.H V (t • z) (M.π z t)

/-- The localized limit in (26), without volume normalization. -/
def P8 : Prop := ∀ z, z ≠ 0 → ∃ a : ℝ, 0 < a ∧
    Tendsto (fun V => deriv (deriv (M.fixedEnergy V z)) 0) atTop (𝓝 a)

/-- Analytic interface for the original, unsplit fields. Every pairing
is tested before imposing the velocity constraint. jac accounts for
the change of wavevector units. -/
structure Analysis (L : X ≃L[ℝ] Wave) (Ω : Set Wave)
    (S : JetSymbol J (C × Fin 2) (I × Fin 2)) where
  jac : ℝ
  positive : 0 < jac
  base : ∀ z, M.π z 0 = 0
  tangent : ∀ z, ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (M.π z) (M.dπ z r) r
  first : ∀ z p u w, Tendsto (fun V => deriv
    (fun r : ℝ => M.H V (z + r • u) (p + r • w)) 0) atTop (𝓝 (M.δ z p (u,w)))
  velocity : ∀ z, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w, M.δ (r • z) (M.π z r) (0,w) = 0
  limit : ∀ z, Tendsto (fun V => deriv (deriv (M.fixedEnergy V z)) 0) atTop
    (𝓝 (deriv (fun r : ℝ => M.δ (r • z) (M.π z r) (z,M.dπ z r)) 0))
  pairing : ∀ (z : Fields X I) (p : ℝ → Fields X C) (v : Fields X C),
    p 0 = 0 → HasDerivAt p v 0 → ∀ (u : Fields X I) (w : Fields X C),
    HasDerivAt (fun r : ℝ => M.δ (r • z) (p r) (u,w))
      (jac * ∫ k in Ω,
        S.jet k (amplitude L z k) (amplitude L v k) ⬝ᵥ
          S.H *ᵥ S.jet k (amplitude L u k) (amplitude L w k)) 0

omit [Fintype I] [Fintype C] [Fintype J] [DecidableEq C] in
private theorem nonzero (L : X ≃L[ℝ] Wave) {z : Fields X I} {k : Wave}
    (hn : amplitude L z k ≠ 0) : z ≠ 0 := by
  rintro rfl
  apply hn
  funext ⟨i,j⟩
  fin_cases j <;> simp [amplitude, embed, RealFourier.coords]

omit [DecidableEq C] in
/-- For a momentum-compatible test, replace the derivative of the
nonlinear lift by the test momentum. No inversion on Schwartz space. -/
theorem transfer (h : M.Analysis L Ω S) (p8 : M.P8) (meas : MeasurableSet Ω)
    (z : Fields X I) (p : Fields X C) (hn : z ≠ 0)
    (crit : ∀ k ∈ Ω, S.fixed k (S.jet k (amplitude L z k) (amplitude L p k))) :
    0 < ∫ k in Ω, S.jet k (amplitude L z k) (amplitude L p k) ⬝ᵥ
      S.H *ᵥ S.jet k (amplitude L z k) (amplitude L p k) := by
  obtain ⟨a,ha,ht⟩ := p8 z hn
  have eq : (fun r : ℝ => M.δ (r • z) (M.π z r) (z,M.dπ z r)) =ᶠ[𝓝 0]
      fun r => M.δ (r • z) (M.π z r) (z,p) := by
    filter_upwards [h.velocity z] with r hr
    apply sub_eq_zero.mp
    rw [← map_sub, Prod.mk_sub_mk, sub_self, hr]
  have he := tendsto_nhds_unique ht (h.limit z)
  rw [eq.deriv_eq, (h.pairing z _ _ (h.base z) (h.tangent z).self_of_nhds z p).deriv] at he
  rw [he] at ha
  apply lt_of_lt_of_eq (pos_of_mul_pos_right ha h.positive.le)
  apply setIntegral_congr_fun meas
  intro k hk
  let y := S.jet k (amplitude L z k) (amplitude L p k)
  have zero (u : C × Fin 2 → ℝ) :
      S.P.map (JetSymbol.ev k) *ᵥ u ⬝ᵥ S.H *ᵥ y = 0 := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, show
      (S.P.map (JetSymbol.ev k))ᵀ *ᵥ S.H *ᵥ y = 0 from crit k hk, dotProduct_zero]
  have ind (u : C × Fin 2 → ℝ) :
      S.jet k (amplitude L z k) u ⬝ᵥ S.H *ᵥ y =
      S.Z.map (JetSymbol.ev k) *ᵥ amplitude L z k ⬝ᵥ S.H *ᵥ y := by
    rw [JetSymbol.jet, add_dotProduct, zero, add_zero]
  exact (ind _).trans (ind _).symm

omit [DecidableEq C] in
theorem schwartz (h : M.Analysis L Ω S) (p8 : M.P8) (meas : MeasurableSet Ω)
    (separated : ∀ k ∈ Ω, -k ∉ Ω) : S.SchwartzStable Ω := by
  intro z p hz hp hn crit
  obtain ⟨k,hk,hn⟩ := hn
  have nz := nonzero L (k := k) (z := realize L z) (by
    rw [realize_spec L separated z hz k hk]
    exact hn)
  have hc (y) (hy : y ∈ Ω) : S.fixed y (S.jet y (amplitude L (realize L z) y)
      (amplitude L (realize L p) y)) := by
    rw [realize_spec L separated z hz y hy, realize_spec L separated p hp y hy]
    exact crit y
  refine lt_of_lt_of_eq (M.transfer h p8 meas _ _ nz hc) (setIntegral_congr_fun meas ?_)
  intro y hy
  dsimp only
  rw [realize_spec L separated z hz y hy, realize_spec L separated p hp y hy]

theorem positive [DecidableEq I] (h : M.Analysis L Ω S) (p8 : M.P8)
    (openΩ : IsOpen Ω) (separated : ∀ k ∈ Ω, -k ∉ Ω) (p9 : S.K.det ≠ 0) :
    ∀ᵐ k ∂volume.restrict Ω, ∀ z, z ≠ 0 → ∀ p,
      S.fixed k (S.jet k z p) → 0 < S.jet k z p ⬝ᵥ S.H *ᵥ S.jet k z p :=
  S.positive openΩ p9 (M.schwartz h p8 openΩ.measurableSet separated)

end LocalModel
end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
