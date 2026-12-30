module

public import HarmonicMap.SixSphere.SelfHTFourMatrix
public import HarmonicMap.SixSphere.SelfHTFourPay
public import HarmonicMap.SixSphere.SelfHTSkewMode
public import HarmonicMap.SixSphere.SelfHTLowerMass
public import HarmonicMap.SixSphere.SelfHTVectors
public import HarmonicMap.SixSphere.SelfHTPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupling degrees three and four at a latitude

III.5B.3 of `main.tex`. The skew pairing uses the residual derivative of
the cubic. The zero-order form uses the same cubic with the discount on
its normalized lowering part.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem ht_four_skew (d : 𝔽) (z : ℝ) (b c : Fin 6 → 𝓛) :
    |2 * z * selfModeInteraction 0 (-d) d b c| ≤
      2 * (|z| * ‖d‖) * Real.sqrt (∑ l, ‖b l‖ ^ 2) * Real.sqrt (∑ l, ‖c l‖ ^ 2) := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (self_ht_skew_mode d b c) (by positivity)).trans_eq (by ring)

/-- The (HT4) charges on the cubic and the potential from (HT) on the quartic
control the operator on this pair of degrees, separately for each parity. -/
theorem self_ht_four (b v : 𝔽) (odd : Bool) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 3)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 4) (R : Fin 6 → 𝓛) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let x := 1 - r ^ 2
    let k := 1 + 0.10 * x
    let mB := 63.75 * r * k * 0.74
    let mV := 63.75 * r * k * (-4.25)
    let hB := 14 * (8 + 1.5 * x) - (11 + 77.5 * x + 54 * x ^ 2) +
      (if odd then 0 else 2 * (13 + 6 * x))
    let hV : ℝ := 14 * 8 - (8 + 112 * x) + (if odd then 0 else 2 * 16)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let H := hB • b + hV • v
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (B k))
    let K := 114.3 - 171.5 * r + 143 * r ^ 2
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
    let c : ℝ := if odd then 15 else 19
    |selfModeInteraction J (M - H) (M + H) B D| +
      |2 * z * selfModeInteraction 0 (-Dd) Dd R D| ≤
      2.5 * (∑ l, ‖R l‖ ^ 2) + σ * K / (K + 4.5 * σ / r ^ 2) *
        (c * ((∑ l, ‖B l‖ ^ 2) - 0.375 * ‖L‖ ^ 2)) +
        (K + 7.68 * σ / r ^ 2) * (∑ l, ‖D l‖ ^ 2) := by
  intro σ x k mB mV h₁ h₂ J M H L K Dd c
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hd : (|z| * ‖Dd‖) ^ 2 ≤ 31.7 * σ * (1 - r ^ 2) := by
    rw [mul_pow, sq_abs, mul_comm (z ^ 2), ← hz]
    exact mul_le_mul_of_nonneg_right (self_ht_vectors b v hr.le hr').2.1 (sq_nonneg _)
  have hk : 0 < K := lt_trans (by norm_num : (0 : ℝ) < 62)
    (self_ht_potential (i := 4) le_rfl hr.le hr').1
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  have hp := self_ht_four_pay (sq_pos_of_pos hr) (pow_le_one₀ hr.le hr') hσ hk
    (by positivity) hc hd
    (Real.sqrt ((∑ l, ‖B l‖ ^ 2) - 0.375 * ‖L‖ ^ 2))
    (Real.sqrt (∑ l, ‖D l‖ ^ 2)) (Real.sqrt (∑ l, ‖R l‖ ^ 2))
  have hu : 4 * (c * K) = (if odd then 60 else 76) * K := by
    unfold c
    cases odd <;> norm_num <;> ring
  rw [hu, Real.sq_sqrt (sum_nonneg fun l _ => sq_nonneg ‖R l‖),
    Real.sq_sqrt (self_ht_lower_mass hb).2,
    Real.sq_sqrt (sum_nonneg fun l _ => sq_nonneg ‖D l‖)] at hp
  exact (add_le_add (self_ht_four_matrix b v σ le_rfl odd hr.le hr' hb hD)
    (ht_four_skew Dd z R D)).trans hp

end HarmonicMap
