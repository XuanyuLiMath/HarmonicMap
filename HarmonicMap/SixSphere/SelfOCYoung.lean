module

public import HarmonicMap.SixSphere.SelfOCScalar
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two complementary odd couplings

III.5D.3 of `main.tex`. On the complements of the radial projections
combine the lowering multipliers before using the derivative gaps.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem pay (X Y : E) {r w a b : ℝ} (hr : 0 ≤ r) (hw : 0 < w)
    (hx : ‖X‖ ≤ a * b) :
    -(a ^ 2 / w * (r ^ 2 * b ^ 2)) - w * ‖Y‖ ^ 2 ≤ 2 * r * ⟪X, Y⟫ := by
  have hi : -(a * b * ‖Y‖) ≤ ⟪X, Y⟫ :=
    (abs_le.mp ((abs_real_inner_le_norm X Y).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * r))
  field_simp
  linarith only [sq_nonneg (r * a * b - w * ‖Y‖)]

/-- Price for the two pairings off the normalized odd projection. -/
theorem self_oc_young (F Y : 𝔽) (Z : E) {p r : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) (M : 𝔽) (N : E)
    (hm : ‖M‖ ≤ 3.56 * p * ‖F‖) (hn : ‖N‖ ≤ 7.114 * p * ‖F‖) :
    let s := r ^ 2
    let T := Real.sqrt 5 / 12 * r * (60.3075 - 6.477 * s - 0.2805 * s ^ 2)
    0 - (3.26 + 5.76 * p ^ 2 - 2.86 / 7) * (s * ‖F‖ ^ 2) -
      (32.41 + 6.38 * s) * ‖Y‖ ^ 2 - (31.01 + 6.38 * s) * ‖Z‖ ^ 2 ≤
      2 * r * (⟪M, Y⟫ + ⟪N, Z⟫ - T * ⟪F, Y⟫) := by
  intro s T
  have ht : 0 ≤ T := (self_oc_scalar_multiplier hr hr').1
  have hx : ‖M - T • F‖ ≤ (T + 3.56 * p) * ‖F‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht]
    linarith only [hm]
  have hy := pay _ Y hr (by positivity : 0 < 32.41 + 6.38 * r ^ 2) hx
  have hz := pay _ Z hr (by positivity : 0 < 31.01 + 6.38 * r ^ 2) hn
  have hc := mul_le_mul_of_nonneg_right (self_oc_scalar hp hr hr')
    (show 0 ≤ r ^ 2 * ‖F‖ ^ 2 by positivity)
  rw [inner_sub_left, real_inner_smul_left] at hy
  change (2.86 / 7 + (T + 3.56 * p) ^ 2 / (32.41 + 6.38 * s) +
      (7.114 * p) ^ 2 / (31.01 + 6.38 * s)) * (s * ‖F‖ ^ 2) ≤ _ at hc
  unfold s at hc ⊢
  linarith only [hy, hz, hc]

end HarmonicMap
