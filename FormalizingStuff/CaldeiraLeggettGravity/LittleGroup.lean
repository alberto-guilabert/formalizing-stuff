module

public import FormalizingStuff.CaldeiraLeggettGravity.PhysicalFrame

/-! # Momentum projection for rotations fixing k

Work on both real Fourier components. Transfer integrability through the
injective momentum symbol, then use orthogonality and the transformation
of the longitudinal tensor to descend the jet character integral.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
open JetSymbol

variable {C : Type} [Fintype C] (e : Coordinates C) {k : Wave}

theorem rotate_longitudinal {R : Tensor} (hr : R ∈ SO) (fix : R *ᵥ k = k) (v : Wave) :
    rotate R (longitudinal k v) = longitudinal k (R *ᵥ v) := by
  have orth := (mem_specialOrthogonalGroup_iff.mp hr).1
  have h := (mem_orthogonalGroup_iff _ _).mp orth
  have ht := (mem_orthogonalGroup_iff' _ _).mp orth
  have back : Rᵀ *ᵥ k = k := by rw [← fix, mulVec_mulVec, ht, one_mulVec, fix]
  have dot : k ⬝ᵥ R *ᵥ v = k ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, back]
  simp only [rotate, longitudinal, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, fix, h, dot]

def actPair (R : Tensor) (x : Paired C) : Paired C :=
  e.paired (fun r => rotate R (e.write (fun i => x (i,r))))

theorem actPair_adjoint (R : Tensor) (x y : Paired C) :
    actPair e R x ⬝ᵥ y = x ⬝ᵥ actPair e Rᵀ y := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i r => x (i,r) * actPair e Rᵀ y (i,r))]
  apply Finset.sum_congr rfl
  intro r _
  let v := fun i => x (i,r)
  let w := fun i => y (i,r)
  change e.read (rotate R (e.write v)) ⬝ᵥ w = v ⬝ᵥ e.read (rotate Rᵀ (e.write w))
  have hs (A : Tensor) (u : C → ℝ) : (rotate A (e.write u))ᵀ = rotate A (e.write u) := by
    simp [rotate, e.sym, Matrix.mul_assoc]
  rw [← e.ortho, ← e.ortho, e.left _ (hs _ _), e.left _ (hs _ _), rotate, rotate,
    transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm R]
  simp only [Matrix.mul_assoc]

theorem actPair_discarded {R : Tensor} (hr : R ∈ SO) (fix : R *ᵥ k = k)
    (u : LongIndex → ℝ) :
    actPair e R (discarded e k *ᵥ u) =
      discarded e k *ᵥ (fun p => (R *ᵥ fun i => u (i,p.2)) p.1) := by
  rw [discarded, eval_basis, eval_basis, actPair]
  apply congrArg e.paired
  funext r
  change rotate R (e.write (e.read (longitudinal k (fun i => u (i,r))))) = _
  rw [e.left _ (symmetric _ _), rotate_longitudinal hr fix]
  rfl

variable {G J I : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
    [Fintype J] {H : (J → ℝ) → ℝ} {b : J → ℝ}

/-- Pointwise tensor transformation and the usual character idempotence
test on the jet representation. No projected momentum map is supplied. -/
structure LittleGroup (e : Coordinates C) (k : Wave) (spin : Spin μ H b)
    (P : Paired C →ₗ[ℝ] (J → ℝ)) where
  R : G → Tensor
  rotation : ∀ g, R g ∈ SO
  fixes : ∀ g, R g *ᵥ k = k
  inverse : ∀ g, R g⁻¹ = (R g)ᵀ
  action : ∀ g x, spin.ρ g (P x) = P (actPair e (R g) x)
  idem : ∀ x, spin.proj (spin.proj (P x)) = spin.proj (P x)

namespace LittleGroup
variable {e} {spin : Spin μ H b} {P : Paired C →ₗ[ℝ] (J → ℝ)}
    (r : LittleGroup e k spin P)

theorem integrable (inj : Function.Injective P) (x : Paired C) :
    Integrable (fun g => spin.χ g • actPair e (r.R g) x) μ := by
  obtain ⟨Q,hQ⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have inv (y) : Q.toContinuousLinearMap (P y) = y := LinearMap.congr_fun hQ y
  simpa only [r.action, map_smul, inv] using
    Q.toContinuousLinearMap.integrable_comp (spin.integrable (P x))

def average (inj : Function.Injective P) : Paired C →ₗ[ℝ] Paired C where
  toFun x := ∫ g, spin.χ g • actPair e (r.R g) x ∂μ
  map_add' := by
    intro x y
    have add (g) : actPair e (r.R g) (x + y) = actPair e (r.R g) x + actPair e (r.R g) y := by
      unfold actPair
      rw [← map_add]
      apply congrArg e.paired
      funext i
      simp only [Pi.add_apply, rotate, ← Pi.add_def, map_add, Matrix.add_mul, Matrix.mul_add]
    simp only [add, smul_add]
    exact integral_add (r.integrable inj x) (r.integrable inj y)
  map_smul' := by
    intro a x
    have scale (g) : actPair e (r.R g) (a • x) = a • actPair e (r.R g) x := by
      unfold actPair
      rw [← map_smul]
      apply congrArg e.paired
      funext i
      simp only [Pi.smul_apply, rotate, ← Pi.smul_def, map_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [scale, smul_comm (spin.χ _) a, RingHom.id_apply]
    exact integral_smul a (fun g => spin.χ g • actPair e (r.R g) x)

theorem intertwine (inj : Function.Injective P) (x) :
    spin.proj (P x) = P (r.average inj x) := by
  change _ = P.toContinuousLinearMap (∫ g, spin.χ g • actPair e (r.R g) x ∂μ)
  rw [← P.toContinuousLinearMap.integral_comp_comm (r.integrable inj x)]
  simp only [Spin.proj, project, r.action, map_smul]
  rfl

private def dot : Paired C →L[ℝ] Paired C →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (dotProductBilin ℝ ℝ (A := ℝ) (m := C × Fin 2))).toContinuousLinearMap

theorem adjoint [MeasurableInv G] [IsInvInvariant μ] (inj : Function.Injective P)
    (x y : Paired C) : r.average inj x ⬝ᵥ y = x ⬝ᵥ r.average inj y := by
  apply project_adjoint μ (fun g => actPair e (r.R g)) spin.χ dot _ spin.real_char
    (r.integrable inj) x y
  intro g u v
  rw [r.inverse]
  exact actPair_adjoint e _ u v

theorem preserves (hk : k ≠ 0) (inj : Function.Injective P) (u : LongIndex → ℝ) :
    ∃ v, r.average inj (discarded e k *ᵥ u) = discarded e k *ᵥ v := by
  let B := (discarded e k).mulVecLin
  have hi : Function.Injective B := by
    intro x y he
    change discarded e k *ᵥ x = discarded e k *ᵥ y at he
    rw [discarded, eval_basis, eval_basis] at he
    exact pair_injective hk (e.faithful _ _ (fun _ => symmetric _ _) (fun _ => symmetric _ _) he)
  obtain ⟨Q,hQ⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let F := (B.comp Q).toContinuousLinearMap
  have fix (v) : F (discarded e k *ᵥ v) = discarded e k *ᵥ v :=
    congrArg B (LinearMap.congr_fun hQ v)
  let f := fun g => spin.χ g • actPair e (r.R g) (discarded e k *ᵥ u)
  have hf (g) : F (f g) = f g := by
    unfold f
    rw [map_smul, actPair_discarded e (r.rotation g) (r.fixes g), fix]
  refine ⟨Q (r.average inj (B u)), ?_⟩
  change (∫ g, f g ∂μ) = F (∫ g, f g ∂μ)
  rw [← F.integral_comp_comm (show Integrable f μ from r.integrable inj _)]
  simp only [hf]

/-- Construct the coefficient projection used by the retained frame.
The character test is imposed on the ambient jet representation alone. -/
def projection [MeasurableInv G] [IsInvInvariant μ] (hk : k ≠ 0) (inj : Function.Injective P) :
    Projection e k where
  π := r.average inj
  idem x := by
    apply inj
    rw [← r.intertwine inj, ← r.intertwine inj, r.idem]
  adj := r.adjoint inj
  preserves := r.preserves hk inj

theorem of_symbol [MeasurableInv G] [IsInvInvariant μ] [DecidableEq C]
    (S : JetSymbol J (C × Fin 2) I) (hk : k ≠ 0) (full : ev k S.K.det ≠ 0)
    (rot : LittleGroup e k spin (S.P.map (ev k)).mulVecLin) :
    ∃ s : Projection e k, ∀ u, spin.proj (S.P.map (ev k) *ᵥ u) =
      S.P.map (ev k) *ᵥ s.π u :=
  ⟨rot.projection hk (S.injective_P k full), rot.intertwine (S.injective_P k full)⟩

end LittleGroup
end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
