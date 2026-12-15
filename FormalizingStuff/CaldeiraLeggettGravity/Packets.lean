module

public import FormalizingStuff.CaldeiraLeggettGravity.JetSymbol
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Momentum-compatible Schwartz packets, §VI.C

Construct both components of the test, so no inverse kinetic multiplier
on the whole Schwartz space and no differentiable eigenbasis is needed.
-/

@[expose] public section
noncomputable section
open Matrix Filter MeasureTheory
open scoped SchwartzMap ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.JetSymbol

variable {I C J : Type} [Fintype I] [Fintype C] [Fintype J] [DecidableEq C]
    (S : JetSymbol J C I)

theorem smooth_eval (p : Poly) : ContDiff ℝ ∞ (fun k : Wave => ev k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [ev] using (contDiff_const (𝕜 := ℝ) (n := ∞) (c := a) (E := Wave))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa [ev] using hp.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i)

def packet {k : Wave} (b : ContDiffBump k) (p : Poly) : 𝓢(Wave, ℝ) :=
  (b.hasCompactSupport.mul_right (f' := fun y => ev y p)).toSchwartzMap
    (b.contDiff.mul (smooth_eval p))

theorem support {k : Wave} (b : ContDiffBump k) (p : Poly) :
    tsupport (packet b p) ⊆ Metric.closedBall k b.rOut := by
  rw [← b.tsupport_eq]
  exact tsupport_mul_subset_left (f := ⇑b) (g := fun y => ev y p)

/-- The actual jet variation before eliminating gravitational momenta. -/
def jet (k : Wave) (z : I → ℝ) (p : C → ℝ) :=
  S.Z.map (ev k) *ᵥ z + S.P.map (ev k) *ᵥ p

def atWave {N : Type} (z : N → 𝓢(Wave, ℝ)) (k : Wave) := fun i => z i k

def fixed (k : Wave) (x : J → ℝ) := (S.P.map (ev k))ᵀ *ᵥ S.H *ᵥ x = 0

/-- The Fourier-space test remaining to be obtained from (26) and the
field transform. It refers only to the original jet Hessian, the
linearized velocity constraint and independent smooth amplitudes. -/
def SchwartzStable (Ω : Set Wave) : Prop :=
  ∀ (z : I → 𝓢(Wave, ℝ)) (p : C → 𝓢(Wave, ℝ)),
    (∀ i, tsupport (z i) ⊆ Ω) → (∀ i, tsupport (p i) ⊆ Ω) →
    (∃ k ∈ Ω, atWave z k ≠ 0) →
    (∀ k, S.fixed k (S.jet k (atWave z k) (atWave p k))) →
    0 < ∫ k in Ω, (S.jet k (atWave z k) (atWave p k)) ⬝ᵥ
      S.H *ᵥ (S.jet k (atWave z k) (atWave p k))

theorem packets {Ω : Set Wave} (h : S.SchwartzStable Ω) :
    StablePackets (volume.restrict Ω) (S.regular Ω) (fun k => S.weighted.map (ev k)) ev := by
  intro k hk v hv b hb
  let z := fun i => packet b (S.K.det * v i)
  let p := fun i => packet b ((S.shift *ᵥ v) i)
  have hz (y : Wave) : atWave z y = b y • (ev y S.K.det • (ev y ∘ v)) := by
    funext i
    change b y * ev y (S.K.det * v i) = b y * (ev y S.K.det * ev y (v i))
    rw [map_mul]
  have hp (y : Wave) : atWave p y = b y • (S.shift.map (ev y) *ᵥ (ev y ∘ v)) := by
    funext i
    change b y * ev y ((S.shift *ᵥ v) i) = _
    rw [RingHom.map_mulVec]
    rfl
  have hjet (y : Wave) :
      S.jet y (atWave z y) (atWave p y) = b y • (S.W.map (ev y) *ᵥ (ev y ∘ v)) := by
    rw [jet, hz, hp, mulVec_smul, mulVec_smul _ (b y), ← smul_add, S.lift]
  have nz : atWave z k ≠ 0 := by
    rw [hz, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul]
    exact smul_ne_zero hk.2 hv
  have crit (y : Wave) : S.fixed y (S.jet y (atWave z y) (atWave p y)) := by
    rw [hjet, fixed, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
      S.eval_critical, zero_mulVec, smul_zero]
  have sub (p : Poly) : tsupport (packet b p) ⊆ Ω :=
    (support b p).trans (hb.trans Set.inter_subset_left)
  have test := h z p (fun _ => sub _) (fun _ => sub _) ⟨k, hk.1, nz⟩ crit
  refine lt_of_lt_of_eq test (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [hjet, mulVec_smul, smul_dotProduct, dotProduct_smul, S.weighted_energy]
  simp only [smul_eq_mul]
  ring

/-- Independence of the critical value from the choice of lift.
The weighted matrix measures det(K)² times the unweighted energy. -/
theorem compare (k : Wave) (z : I → ℝ) (p : C → ℝ) (hc : S.fixed k (S.jet k z p)) :
    z ⬝ᵥ S.weighted.map (ev k) *ᵥ z =
    (ev k S.K.det)^2 * (S.jet k z p ⬝ᵥ S.H *ᵥ S.jet k z p) := by
  let x := S.W.map (ev k) *ᵥ z
  let y := S.jet k z p
  let d := ev k S.K.det
  let A := S.P.map (ev k)
  have diff : x = d • y + A *ᵥ (S.shift.map (ev k) *ᵥ z - d • p) := by
    unfold x y d A jet
    rw [← S.lift, mulVec_smul, mulVec_sub, mulVec_smul, smul_add]
    abel
  have orth (w : C → ℝ) (a : J → ℝ) (ha : S.fixed k a) :
      (A *ᵥ w) ⬝ᵥ S.H *ᵥ a = 0 := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, show Aᵀ *ᵥ S.H *ᵥ a = 0 from ha,
      dotProduct_zero]
  have hx : S.fixed k x := by
    unfold fixed x
    rw [mulVec_mulVec, mulVec_mulVec, S.eval_critical, zero_mulVec]
  have step (a) (ha : S.fixed k a) : x ⬝ᵥ S.H *ᵥ a = d * (y ⬝ᵥ S.H *ᵥ a) := by
    rw [diff, add_dotProduct, orth _ _ ha, add_zero, smul_dotProduct, smul_eq_mul]
  rw [S.weighted_energy]
  change x ⬝ᵥ S.H *ᵥ x = d ^ 2 * (y ⬝ᵥ S.H *ᵥ y)
  rw [step x hx, symmetric_pairing S.sym y x, step y hc]
  ring

/-- Positivity on all independent environmental directions, simultaneously
for every fixed-velocity lift outside a single null set. -/
theorem positive [DecidableEq I] {Ω : Set Wave} (hΩ : IsOpen Ω) (p9 : S.K.det ≠ 0)
    (h : S.SchwartzStable Ω) :
    ∀ᵐ k ∂volume.restrict Ω, ∀ z : I → ℝ, z ≠ 0 → ∀ p,
      S.fixed k (S.jet k z p) → 0 < S.jet k z p ⬝ᵥ S.H *ᵥ S.jet k z p := by
  filter_upwards [(S.symbol hΩ p9 (S.packets h)).positive] with k hk
  intro z hz p hp
  have he := hk.dotProduct_mulVec_pos hz
  rw [star_trivial, S.compare k z p hp] at he
  exact pos_of_mul_pos_right he (sq_nonneg _)

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.JetSymbol
