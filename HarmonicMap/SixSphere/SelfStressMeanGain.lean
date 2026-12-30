module

public import HarmonicMap.SixSphere.SelfZMean
import HarmonicMap.SixSphere.MeanCoupling
import HarmonicMap.SixSphere.EvenSums

/-!
# The diagonal mean terms in the two stress trials

III.1.16, `main.tex` lines 8330–8341. The weighted trace vanishes.
Apply (PM) to the centered even mass and keep the two coefficients
of the mixed mean term separate.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem stress_mean_error {s t E Q T J β M b : ℝ} (hs : 0.932 < s) (ht : 0 < t)
    (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hc : (β = 0.425 ∧ M = 0.0076 ∧ b = 1.406) ∨ (β = 0.48 ∧ M = 0.0037 ∧ b = 1.108))
    (hT : T ≤ M) (hj : J ^ 2 ≤ t * E * (t * Q) * (T / 7)) :
    t * (-b * √(E * Q)) ≤ β * (2 * 1.55 * (0 - 31.25 * √s * J)) / s := by
  have hs0 : 0 < s := by linarith only [hs]
  let K := 62.5 * 1.55 * β
  have hrow : 0 ≤ b ∧ K ^ 2 * (T / 7) ≤ b ^ 2 * s := by
    unfold K
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      exact ⟨by norm_num, by linarith only [hT, hs]⟩
  obtain ⟨hb, hk⟩ := hrow
  have herr : K * √s * J ≤ b * s * t * √(E * Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow K, Real.sq_sqrt hs0.le, mul_pow (b * s * t),
      Real.sq_sqrt (mul_nonneg hE hQ)]
    linear_combination K ^ 2 * s * hj + s * t ^ 2 * E * Q * hk
  rw [le_div_iff₀ hs0]
  unfold K at herr
  linear_combination herr

/-- The contribution of the stress adjustment to (MR) when the weighted trace is zero. -/
theorem self_stress_mean_gain {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (U : TestCoeffs) (hS : ∑ i, x i * U.p i = 0) {β M b : ℝ}
    (hc : (β = 0.425 ∧ M = 0.0076 ∧ b = 1.406) ∨ (β = 0.48 ∧ M = 0.0037 ∧ b = 1.108))
    (hT : ∑ i, x i * U.p i ^ 2 ≤ M) :
    let D := sixHarmonics u x
    let v := sphereAverage u
    let p := 13.5 - 4 * D.t
    let W := corrMap u e U
    let S := ∑ i, x i * U.p i
    let R := 13.5 * (1 + 14 / 9) / 7
    let MZ := 2 * 1.55 * (37.5 * R * D.s * S * D.B / p -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    D.t * (-b * √(D.eStar * (D.q 2 + D.U))) ≤ β * MZ / D.s := by
  intro D v p W S R MZ
  have hs0 : 0 < firstHarmonicMass u := by linarith only [hs]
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
  rw [hmass, show ‖sphereAverage u‖ ^ 2 = D.t * D.eStar from hb] at hj
  rw [hS, mul_zero, zero_mul, zero_div, sub_zero] at hj
  unfold MZ S
  rw [hS, mul_zero, zero_mul, zero_div]
  exact stress_mean_error hs ht0 he hQ hc hT hj

end HarmonicMap
