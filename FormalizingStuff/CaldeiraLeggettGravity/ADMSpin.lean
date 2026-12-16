module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMConstraints
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Homogeneous scalar projection

Haar averaging splits off the scalar part of all fields simultaneously.
The metric in the remaining summand is trace free. Other environmental
spins may still be present there.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum

/-- The only spatial tensors fixed by every rotation are multiples
of the identity. Two half-turns and a cyclic permutation suffice. -/
theorem invariant_matrix (A : Tensor) (fixed : ∀ R ∈ SO, rotate R A = A) :
    A = (A.trace / 3) • (1 : Tensor) := by
  let X : Tensor := !![1,0,0; 0,-1,0; 0,0,-1]
  let Y : Tensor := !![-1,0,0; 0,1,0; 0,0,-1]
  let C : Tensor := !![0,0,1; 1,0,0; 0,1,0]
  have h : X ∈ SO ∧ Y ∈ SO ∧ C ∈ SO := by
    simp only [SO, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    all_goals first
      | (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          norm_num [X,Y,C, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply])
      | norm_num [X,Y,C, Matrix.det_fin_three]
  have eq (R : Tensor) (hr : R ∈ SO) (i j) := congrArg (fun M : Tensor => M i j) (fixed R hr)
  have c := eq C h.2.2 0 0
  have d := eq C h.2.2 1 1
  norm_num [C, rotate, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_three] at c d
  apply Matrix.ext
  intro i j
  have x := eq X h.1 i j
  have y := eq Y h.2.1 i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X,Y,rotate,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_three,trace,Matrix.one_apply] at x y ⊢ <;>
    linarith

variable {G B : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    [Fintype B] (ρ : G → State B ≃L[ℝ] State B)

def scalarPart (x : State B) := ∫ g, ρ g x ∂μ

variable (mul : ∀ g h x, ρ g (ρ h x) = ρ (g * h) x)
    (integ : ∀ x, Integrable (fun g => ρ g x) μ)
include mul integ

omit [IsProbabilityMeasure μ] in
theorem scalar_fixed (x : State B) (g : G) :
    ρ g (scalarPart μ ρ x) = scalarPart μ ρ x := by
  change (ρ g).toContinuousLinearMap (∫ h, ρ h x ∂μ) = _
  rw [← (ρ g).toContinuousLinearMap.integral_comp_comm (integ x)]
  simpa only [ContinuousLinearEquiv.coe_coe, mul, scalarPart] using
    (integral_mul_left_eq_self (μ := μ) (fun h => ρ h x) g)

theorem scalar_cross (Q : State B →ₗ[ℝ] State B →ₗ[ℝ] ℝ)
    (inv : ∀ g x y, Q (ρ g x) (ρ g y) = Q x y) (x y : State B) :
    Q (scalarPart μ ρ x) y = Q (scalarPart μ ρ x) (scalarPart μ ρ y) := by
  let L := (Q (scalarPart μ ρ x)).toContinuousLinearMap
  have he (g) : L (ρ g y) = L y := by
    have h := inv g (scalarPart μ ρ x) y
    rw [scalar_fixed μ ρ mul integ] at h
    exact h
  change L y = L (∫ g, ρ g y ∂μ)
  rw [← L.integral_comp_comm (integ y)]
  simp [he]

theorem scalar_split (Q : State B →ₗ[ℝ] State B →ₗ[ℝ] ℝ)
    (inv : ∀ g x y, Q (ρ g x) (ρ g y) = Q x y) (x y : State B) :
    Q x y = Q (scalarPart μ ρ x) (scalarPart μ ρ y) +
      Q (x - scalarPart μ ρ x) (y - scalarPart μ ρ y) := by
  have hl := scalar_cross μ ρ mul integ Q inv x y
  have hr : Q x (scalarPart μ ρ y) = Q (scalarPart μ ρ x) (scalarPart μ ρ y) :=
    scalar_cross μ ρ mul integ Q.flip (fun g a b => inv g b a) y x
  simp only [map_sub, LinearMap.sub_apply, hl, hr]
  ring

variable (R : G → Tensor) (rot : ∀ g, R g ∈ SO)
    (onto : ∀ r ∈ SO, ∃ g, R g = r)
    (geom : ∀ g x, metric (ρ g x) = rotateMetric (R g) (metric x))
include rot onto geom

theorem scalar_metric (x : State B) :
    let A := cartesian.write (metric x)
    cartesian.write (metric (scalarPart μ ρ x)) = (A.trace / 3) • (1 : Tensor) ∧
      (cartesian.write (metric (x - scalarPart μ ρ x))).trace = 0 := by
  let f : State B →ₗ[ℝ] ℝ :=
    { toFun := fun y => (cartesian.write (metric y)).trace
      map_add' := by
        intro y z
        change (cartesian.write (metric y + metric z)).trace = _
        rw [map_add, trace_add]
      map_smul' := by
        intro t y
        change (cartesian.write (t • metric y)).trace = _
        rw [map_smul, trace_smul]; rfl }
  have act (g) (y) : cartesian.write (metric (ρ g y)) =
      rotate (R g) (cartesian.write (metric y)) := by
    rw [geom, rotateMetric, cartesian.left]
    simp [rotate, cartesian.sym, Matrix.mul_assoc]
  have ht (g) : f.toContinuousLinearMap (ρ g x) = f x := by
    have orth := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp (rot g)).1
    change (cartesian.write (metric (ρ g x))).trace = _
    rw [act, rotate, Matrix.trace_mul_comm _ (R g)ᵀ, ← Matrix.mul_assoc, orth, Matrix.one_mul]
    rfl
  have tr : (cartesian.write (metric (scalarPart μ ρ x))).trace =
      (cartesian.write (metric x)).trace := by
    change f.toContinuousLinearMap (∫ g, ρ g x ∂μ) = f x
    rw [← f.toContinuousLinearMap.integral_comp_comm (integ x)]
    simp [ht]
  constructor
  · rw [← tr]
    apply invariant_matrix
    intro r hr
    obtain ⟨g,rfl⟩ := onto r hr
    rw [← act, scalar_fixed μ ρ mul integ]
  · change (cartesian.write (metric x - metric (scalarPart μ ρ x))).trace = 0
    rw [map_sub, trace_sub, tr, sub_self]

omit rot onto geom in
/-- Both pieces of (41) split with the same projector. The first
identity uses the signed one-form law and the second uses the Hessian
of the original homogeneous energy. -/
theorem split_bulk {d : ℕ} (D : Energy B d) (F : Flux B d) (s : Set Wave)
    {a b : ℝ} (ab : a < b) (hs : volume.real s ≠ 0)
    (x : State B) (bg : ∀ g, ρ g x = x)
    (inv : ∀ g y v, action D F s a b (fun t _ => ρ g (y + t • v)) =
      action D F s a b (fun t _ => y + t • v)) (u v : State B) :
    let L := fun y w => theta B y w - hessian (homogeneous D) x y y / 2
    L u v = L (scalarPart μ ρ u) (scalarPart μ ρ v) +
      L (u - scalarPart μ ρ u) (v - scalarPart μ ρ v) := by
  have sym (g) := rotation_affine D F s a b (ρ g).toLinearEquiv.toLinearMap hs (inv g)
  have ht (g) (y w : State B) : theta B (ρ g y) (ρ g w) = theta B y w := by
    have law := (sym g).signed ab (homogeneous_smooth D).continuous y w
    rw [one_mul] at law
    exact law
  let H := hessian (homogeneous D) x
  let Q : State B →ₗ[ℝ] State B →ₗ[ℝ] ℝ :=
    { toFun := fun y => (H y).toLinearMap
      map_add' := by intro y w; ext z; simp
      map_smul' := by intro c y; ext z; simp }
  have hc := (homogeneous_smooth D).contDiffAt (x := x)
  have diag (g) (y : State B) : H (ρ g y) (ρ g y) = H y y := by
    apply Variation.invariance hc
    apply Filter.Eventually.of_forall
    intro r
    have e : homogeneous D (ρ g (x + r • y)) = homogeneous D (x + r • y) :=
      (sym g).static ab _
    rwa [map_add, map_smul, bg] at e
  have hq (g) (y w : State B) : Q (ρ g y) (ρ g w) = Q y w := by
    have h := polarize_invariance H (Variation.symmetric hc) (ρ g) (diag g) y (ρ g w)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  have eq := scalar_split μ ρ mul integ Q hq u u
  change H u u = H (scalarPart μ ρ u) (scalarPart μ ρ u) +
    H (u - scalarPart μ ρ u) (u - scalarPart μ ρ u) at eq
  unfold H at eq
  dsimp only
  rw [scalar_split μ ρ mul integ (theta B) ht u v, eq]
  ring

/-- The same Haar projector acts on the pure momentum columns. Its
image there is precisely the column parametrized by spinZero. The
complement is parametrized by spinTwo, even before choosing bath axes. -/
theorem scalar_momentum {d : ℕ} (D : Energy B d) (F : Flux B d) (s : Set Wave)
    {a b : ℝ} (ab : a < b) (hs : volume.real s ≠ 0)
    (l : ∀ g x, lapseShift x = 0 → lapseShift (ρ g x) = 0)
    (inv : ∀ g y v, action D F s a b (fun t _ => ρ g (y + t • v)) =
      action D F s a b (fun t _ => y + t • v)) (u : Metric) :
    let z := scalarPart μ ρ (gravity B u)
    z = gravity B (cartesian.read (spinZero (fun _ => (cartesian.write u).trace / 3))) ∧
      ∃ v, gravity B u - z = gravity B (cartesian.read (spinTwo v)) := by
  let m : State B →ₗ[ℝ] Metric :=
    { toFun := metric, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let P := ((gravity B).comp m).toContinuousLinearMap
  have he (g) : P (ρ g (geometry B u)) = ρ g (gravity B u) := by
    have sym := rotation_affine D F s a b (ρ g).toLinearEquiv.toLinearMap hs (inv g)
    have e := rotate_gravity ab sym (ρ g).surjective (rot g) (l g) (geom g) u
    change gravity B (metric (ρ g (geometry B u))) = _
    rw [geom]
    exact e.symm
  let y := scalarPart μ ρ (geometry B u)
  have hy : scalarPart μ ρ (gravity B u) = gravity B (metric y) := by
    change _ = P (∫ g, ρ g (geometry B u) ∂μ)
    rw [← P.integral_comp_comm (integ _)]
    simp only [he, scalarPart]
  obtain ⟨h,tr⟩ := scalar_metric μ ρ mul integ R rot onto geom (geometry B u)
  change cartesian.write (metric y) = spinZero (fun _ => (cartesian.write u).trace / 3) at h
  change (cartesian.write (u - metric y)).trace = 0 at tr
  dsimp only
  rw [hy]
  constructor
  · rw [← h, cartesian.right]
  · obtain ⟨v,hv⟩ := (spinTwo_range _).mpr ⟨cartesian.sym _, tr⟩
    exact ⟨v, by rw [hv, cartesian.right, map_sub]⟩

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
