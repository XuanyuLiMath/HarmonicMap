module

public import HarmonicMap.SixSphere.SelfOCMatrix
public import HarmonicMap.SixSphere.SelfOCOddB
public import HarmonicMap.SixSphere.SelfOCOddV
public import HarmonicMap.SixSphere.SelfHTSkewMode
public import HarmonicMap.SixSphere.SelfHTVectors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two angular factors for the odd pair

III.5D.2 of `main.tex`. Use the degree-thirteen comparison on the
undifferentiated part and the skew-product bound on the other part.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The undifferentiated matrix bound and the derivative bound before (OC1). -/
theorem self_oc_odd (b v : 𝔽) {r z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 2)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 3) (R : Fin 6 → 𝓛) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let mB := 51.8925 * r - 4.7175 * r ^ 3
    let mV := (-298.03125) * r + 27.09375 * r ^ 3
    let hB := (-104.5) + 305.5 * r ^ 2 - 90 * (r ^ 2) ^ 2
    let hV := (-88) + 208 * r ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let H := hB • b + hV • v
    let Dd := (13 + 6 * (1 - r ^ 2)) • b + (16 : ℝ) • v
    |selfModeInteraction J (M - H) (M + H) B D| ≤
      Real.sqrt (3280 * σ) * Real.sqrt (∑ l, ‖B l‖ ^ 2) * Real.sqrt (∑ l, ‖D l‖ ^ 2) ∧
    |2 * z * selfModeInteraction 0 (-Dd) Dd R D| ≤
      2 * Real.sqrt (31.7 * σ * (1 - r ^ 2)) *
        Real.sqrt (∑ l, ‖R l‖ ^ 2) * Real.sqrt (∑ l, ‖D l‖ ^ 2) := by
  intro σ mB mV hB hV J M H Dd
  constructor
  · have hσ : (34300 / 12 + 66000 / 160) * σ ≤ 3280 * σ :=
      mul_le_mul_of_nonneg_right (by norm_num) (by unfold σ; positivity)
    have hm := self_oc_matrix b v false r hb hD (by norm_num : (0 : ℝ) ≤ 34300)
      (by norm_num : (0 : ℝ) ≤ 66000) (self_oc_odd_b hr hr') (self_oc_odd_v hr hr') hσ
    simpa only [Bool.false_eq_true, ite_false, zero_mul, sub_zero, add_zero] using hm
  · have hd : (|z| * ‖Dd‖) ^ 2 ≤ 31.7 * σ * (1 - r ^ 2) := by
      rw [mul_pow, sq_abs, mul_comm (z ^ 2), ← hz]
      exact mul_le_mul_of_nonneg_right (self_ht_vectors b v hr hr').2.1 (sq_nonneg _)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (self_ht_skew_mode Dd R D) (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_assoc (2 : ℝ) |z| ‖Dd‖]
    gcongr
    exact Real.le_sqrt_of_sq_le hd

end HarmonicMap
