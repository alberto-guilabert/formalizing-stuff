module

public import FormalizingStuff.CaldeiraLeggettGravity.LocalizedVariation
import Mathlib.Tactic.Ring

/-! # Localizing a static symmetry of the paired field action -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped SchwartzMap
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open JetSymbol RealPacket

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J W : Type} [Fintype J] [Fintype W]
    (D : Matrix J (W × Fin 2) Poly) (H : Matrix J J ℝ) (T : (J → ℝ) →ₗ[ℝ] (J → ℝ))

def defect (k : Wave) (w : W × Fin 2 → ℝ) :=
  let x := D.map (ev k) *ᵥ w
  T x ⬝ᵥ H *ᵥ T x - x ⬝ᵥ H *ᵥ x

/-- The static part of (88) after the paired Fourier transform, before
restricting to any wavevector or any spin. -/
def StaticSymmetry (L : X ≃L[ℝ] Wave) (Ω : Set Wave) : Prop :=
  ∀ f : Fields X W,
    IntegrableOn (fun k => defect D H T k (amplitude L f k)) Ω ∧
    (∫ k in Ω, defect D H T k (amplitude L f k)) = 0

theorem StaticSymmetry.pointwise {L : X ≃L[ℝ] Wave} {Ω : Set Wave}
    (symm : StaticSymmetry D H T L Ω) (hΩ : IsOpen Ω) (sep : ∀ k ∈ Ω, -k ∉ Ω)
    (k : Wave) (hk : k ∈ Ω) (w : W × Fin 2 → ℝ) :
    defect D H T k w = 0 := by
  let f := fun y => defect D H T y w
  have hd : Continuous (fun y => D.map (ev y) *ᵥ w) := by
    apply continuous_pi
    intro i
    simp only [mulVec, dotProduct, Matrix.map_apply]
    exact continuous_finsetSum _ fun j _ =>
      (MvPolynomial.continuous_eval (D i j)).mul continuous_const
  have quad : Continuous (fun x : J → ℝ => x ⬝ᵥ H *ᵥ x) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hc : Continuous f := (quad.comp (T.continuous_of_finiteDimensional.comp hd)).sub
    (quad.comp hd)
  apply RealFourier.localize volume k Ω (hΩ.mem_nhds hk) f hc.continuousAt
  intro b hb
  let z := fun i => packet b (MvPolynomial.C (w i))
  have hz (i) : tsupport (z i) ⊆ Ω := (JetSymbol.support b _).trans hb
  let g := fun y => defect D H T y (amplitude L (realize L z) y)
  have he : Ω.indicator g = fun y => (b y)^2 * f y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [Set.indicator_of_mem hy]
      unfold g
      rw [realize_spec L sep z hz y hy]
      have hw : atWave z y = b y • w := by
        funext i
        change b y * MvPolynomial.eval y (MvPolynomial.C (w i)) = b y * w i
        rw [MvPolynomial.eval_C]
      rw [hw]
      simp only [f, defect, mulVec_smul, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    · have hby : b y = 0 := image_eq_zero_of_notMem_tsupport (fun he =>
        hy (hb (by rw [← b.tsupport_eq]; exact he)))
      simp [hy, hby]
  obtain ⟨ig,zg⟩ := symm (realize L z)
  change IntegrableOn g Ω at ig
  change (∫ y in Ω, g y) = 0 at zg
  rw [← he]
  exact ⟨ig.integrable_indicator hΩ.measurableSet, (integral_indicator hΩ.measurableSet).trans zg⟩

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
