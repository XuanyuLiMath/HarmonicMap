module

public import HarmonicMap.SixSphere.SelfZMean
import HarmonicMap.SixSphere.MeanCoupling
import HarmonicMap.SixSphere.EvenSums

/-!
# Projected mean for the improved least-axis estimate

III.1.21, `main.tex` lines 9301–9308. With vanishing weighted trace,
(PM) charges the centered even mass. Keep the squared coefficient
until using the bounds on the correction and first harmonic masses.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_thirteen_mean_error {s t E Q T J : ℝ} (hs : 0.932 < s) (ht : 0 < t)
    (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hT : T ≤ 0.008)
    (hj : J ^ 2 ≤ t * E * (t * Q) * (T / 7)) :
    t * (-1.442 * √(E * Q)) ≤ 0.425 * (2 * 1.55 * (0 - 31.25 * √s * J)) / s := by
  have hs0 : 0 < s := lt_trans (by norm_num) hs
  let K : ℝ := 62.5 * 1.55 * 0.425
  have hk : K ^ 2 * (T / 7) ≤ 1.442 ^ 2 * s := by
    unfold K
    linarith only [hT, hs]
  have herr : K * √s * J ≤ 1.442 * s * t * √(E * Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow K, Real.sq_sqrt hs0.le, mul_pow (1.442 * s * t),
      Real.sq_sqrt (mul_nonneg hE hQ)]
    linear_combination K ^ 2 * s * hj + s * t ^ 2 * E * Q * hk
  rw [le_div_iff₀ hs0]
  unfold K at herr
  linear_combination herr

/-- The stress contribution to the mixed mean term at correction mass at most .008. -/
theorem self_g_thirteen_mean_gain {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (U : TestCoeffs) (hS : ∑ i, x i * U.p i = 0) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.008) :
    let D := sixHarmonics u x
    let v := sphereAverage u
    let p := 13.5 - 4 * D.t
    let W := corrMap u e U
    let S := ∑ i, x i * U.p i
    let R := 13.5 * (1 + 14 / 9) / 7
    let MZ := 2 * 1.55 * (37.5 * R * D.s * S * D.B / p -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    D.t * (-1.442 * √(D.eStar * (D.q 2 + D.U))) ≤ 0.425 * MZ / D.s := by
  intro D v p W S R MZ
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hb : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
  have hmass : (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) = D.t * (D.q 2 + D.U) := by
    have hU := (reducedScalar_relations hu x hs0 ht).2.1
    change _ = (linkEnergy u - 6) * ((sixHarmonics u x).q 2 + (sixHarmonics u x).U)
    rw [mul_add, sixHarmonics_q (by norm_num), mul_div_cancel₀ _ (sub_pos.mpr ht).ne', hU,
      (evenPart_mean hu).2]
    ring
  have hQ : 0 ≤ D.q 2 + D.U := by
    apply (mul_nonneg_iff_of_pos_left ht0).mp
    rw [← hmass]
    exact integral_nonneg fun _ => sq_nonneg _
  have hj := self_z_mean hu hF hs0 U
  dsimp only at hj
  rw [hmass, show ‖sphereAverage u‖ ^ 2 = D.t * D.eStar from hb, hS, mul_zero, zero_mul,
    zero_div, sub_zero] at hj
  unfold MZ S
  rw [hS, mul_zero, zero_mul, zero_div]
  exact g_thirteen_mean_error hs ht0 he hQ hT hj

end HarmonicMap
