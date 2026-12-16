module

public import FormalizingStuff.CaldeiraLeggettGravity.ADM
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Regulated action on static histories

Only the bulk action on a constant history is evaluated here. A separate
estimate permits subextensive symmetry defects from boundary terms.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
namespace FormalizingStuff.CaldeiraLeggettGravity

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

structure Regulator (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  start : ℝ
  stop : ℝ
  time : start < stop
  cell : ℝ → Set (Fin 3 → ℝ)
  finite : ∀ᶠ V in atTop, volume.real (cell V) ≠ 0

namespace Regulator
variable (g : Regulator E) (D : ADM E J)

/-- The fields and their time derivatives are supplied in jet coordinates. -/
def action (V : ℝ) (x dx : ℝ → (Fin 3 → ℝ) → E) :=
  ∫ t in g.start..g.stop, ∫ y in g.cell V, D.bulk g.θ (x t y) (dx t y)

def constant (V : ℝ) (x : E) := g.action D V (fun _ _ => x) (fun _ _ => 0)

theorem static (V : ℝ) (x : E) :
    g.constant D V x = (g.stop - g.start) * (volume.real (g.cell V) * -D.energy x) := by
  simp only [constant, action, ADM.bulk, map_zero, zero_sub, setIntegral_const,
    intervalIntegral.integral_const, smul_eq_mul]

/-- The normalized action difference in the limit of the regulator.
The two histories may have different boundary contributions. -/
def equalDensity (x y : E) : Prop :=
  Tendsto (fun V => (g.constant D V x - g.constant D V y) / volume.real (g.cell V))
    atTop (𝓝 0)

theorem of_boundary (x y : E) (B : ℝ → E → ℝ)
    (action_eq : ∀ᶠ V in atTop, g.constant D V x + B V x = g.constant D V y + B V y)
    (boundary : Tendsto (fun V => (B V y - B V x) / volume.real (g.cell V)) atTop (𝓝 0)) :
    g.equalDensity D x y := by
  apply boundary.congr'
  filter_upwards [action_eq] with V h
  exact congrArg (· / volume.real (g.cell V)) (by linarith only [h])

theorem static_iff (x y : E) : g.equalDensity D x y ↔ D.energy x = D.energy y := by
  have eq : (fun V => (g.constant D V x - g.constant D V y) / volume.real (g.cell V)) =ᶠ[atTop]
      fun _ => (g.stop - g.start) * (D.energy y - D.energy x) := by
    filter_upwards [g.finite] with V hv
    rw [g.static, g.static, div_eq_iff hv]
    ring
  constructor
  · intro h
    have hz : (g.stop - g.start) * (D.energy y - D.energy x) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds (Tendsto.congr' eq h)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr g.time.ne'))).symm
  · intro he
    apply Tendsto.congr' eq.symm
    simp only [he, sub_self, mul_zero]
    exact tendsto_const_nhds

end Regulator
end FormalizingStuff.CaldeiraLeggettGravity
