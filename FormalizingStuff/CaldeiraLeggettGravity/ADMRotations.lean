module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMSectors
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.Linarith

/-! # The actual rotation group and its normalized measure in (49) -/

@[expose] public section
noncomputable section
open Matrix Set MeasureTheory MeasureTheory.Measure TopologicalSpace
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability SpatialMomentum

abbrev Rotation := ↥(specialOrthogonalGroup (Fin 3) ℝ)

theorem rotation_compact : IsCompact (SO : Set Tensor) := by
  have closed : IsClosed (SO : Set Tensor) := by
    have eq : (SO : Set Tensor) = {r : Tensor | rᵀ * r = 1} ∩ {r : Tensor | r.det = 1} := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_ofPred, SO, SetLike.mem_coe,
        mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    rw [eq]
    exact (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset closed
  intro r hr i j
  have ortho := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hr).1
  have unit : ∑ k, r k j * r k j = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq] using
      congrArg (fun m : Tensor => m j j) ortho
  have le : r i j * r i j ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun k => r k j * r k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)) unit.le
  exact ⟨by nlinarith, by nlinarith⟩

scoped instance : CompactSpace Rotation := isCompact_iff_compactSpace.mp rotation_compact

scoped instance : SecondCountableTopology Rotation := by
  let : SecondCountableTopology Tensor :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  exact inferInstanceAs (SecondCountableTopology {r : Fin 3 → Fin 3 → ℝ // (r : Tensor) ∈ SO})

scoped instance : IsTopologicalGroup Rotation where
  continuous_mul := (continuous_subtype_val.comp continuous_fst |>.mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := continuous_subtype_val.matrix_conjTranspose.subtype_mk _

scoped instance : MeasurableSpace Rotation := borel _
scoped instance : BorelSpace Rotation := ⟨rfl⟩

def rotationSpace : PositiveCompacts Rotation :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

abbrev rotationMeasure : Measure Rotation := haarMeasure rotationSpace

scoped instance : IsProbabilityMeasure rotationMeasure :=
  ⟨haarMeasure_self (K₀ := rotationSpace)⟩

/-- Average the indicator of x⁻¹y in either order. This derives inversion
invariance without assuming commutativity of rotations. -/
theorem probability_inv {G : Type} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G)
    [IsMulLeftInvariant μ] [IsProbabilityMeasure μ] : IsInvInvariant μ := by
  constructor
  ext s hs
  let f : G → ENNReal := s.indicator 1
  have mf : Measurable f := measurable_const.indicator hs
  have h := lintegral_lintegral_swap (μ := μ) (ν := μ)
    (f := fun x y => f (x⁻¹ * y)) (mf.comp (measurable_fst.inv.mul measurable_snd)).aemeasurable
  have left (x : G) : (∫⁻ y, f (x⁻¹ * y) ∂μ) = μ s :=
    (lintegral_mul_left_eq_self f _).trans (lintegral_indicator_one hs)
  have right (y : G) : (∫⁻ x, f (x⁻¹ * y) ∂μ) = μ.inv s := by
    have eq : (fun x => f (x⁻¹ * y)) = fun x => f ((y⁻¹ * x)⁻¹) := by funext x; simp
    rw [eq, lintegral_mul_left_eq_self (fun z => f z⁻¹)]
    change (∫⁻ x, f (Inv.inv x) ∂μ) = (Measure.map Inv.inv μ) s
    rw [← lintegral_map mf measurable_inv]
    exact lintegral_indicator_one hs
  simp_rw [left, right, lintegral_const, measure_univ, mul_one] at h
  exact h.symm

scoped instance : IsInvInvariant rotationMeasure := probability_inv _

def rotationMatrix : Rotation →* Tensor := SO.subtype

theorem rotation_mem (g : Rotation) : rotationMatrix g ∈ SO := g.property
theorem rotation_onto (r : Tensor) (h : r ∈ SO) : ∃ g, rotationMatrix g = r := ⟨⟨r,h⟩,rfl⟩

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
