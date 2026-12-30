module

public import HarmonicMap.SixSphere.SelfG13JW
public import HarmonicMap.SixSphere.SelfG13Even
public import HarmonicMap.SixSphere.SelfStressWeighted
public import HarmonicMap.SixSphere.SelfZParity
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.EvenSums

/-!
# Exterior products for (G13)

III.1.21, `main.tex` lines 9281–9295 and 9340–9380. Combine the
even increment with the odd gain from pairs involving the last axis.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The exterior product bound for the trial in (J8). -/
theorem self_g_thirteen_wedge {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hx : ∀ i, 0.10 ≤ x i ∧ x i ≤ 1.754) (hl' : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let U := sevenTest 0.030 x
    let W := corrMap u e U
    let V := normalizedHarmonic u
    let D := sixHarmonics u x
    let P := fun M : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖M ξ‖ ^ 2 - ⟪u ξ, M ξ⟫ ^ 2) ∂μ
    let O := 0.308 * (1 - spreadGain x) * (D.s * spread x)
      + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1
    let N := ∑' i : ℕ, D.N (2 * i + 2)
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let n := 0.03 * (1 / y + 1 / ℓ)
    D.s * (((1 - ℓ) ^ 2 / 6) * (4 * y * ℓ / (y + ℓ) ^ 2) *
        (0.090 + 0.419 * n + 1.72 * n ^ 2))
      + 0.425 * (31.25 * 0.60 ^ 2 * evenWedgeMass u / D.s)
      + 0.2008125 * (2 * weightedPair u 0 + D.t * (4 / 11 * (1 - D.θ) * D.q 2 -
        (x 0 - 1) * D.U + 2 * N)) - 0.201 * (D.t * (D.eStar + D.q 2 + D.U))
      - 0.754 * evenContractionMass u ≤
      0.425 * (31.25 * 0.60 ^ 2 * wedgeMass u / D.s +
        26.25 * (P ((0.60 : ℝ) • V + W) - P ((0.60 : ℝ) • V))) + O := by
  intro U W V D P O N ℓ y n
  let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
    ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) = D.t * (D.eStar + D.q 2 + D.U) := by
    have hb : D.t * D.eStar = ‖sphereAverage u‖ ^ 2 := mul_div_cancel₀ _ ht0.ne'
    have hq : D.t * D.q 2 = degreeMass u 2 := by
      have h : D.q 2 = degreeMass u 2 / D.t := sixHarmonics_q (by decide : 2 ≠ 1)
      rw [h, mul_div_cancel₀ _ ht0.ne']
    have hU : D.t * D.U = (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - ‖sphereAverage u‖ ^ 2 -
        degreeMass u 2 := (reducedScalar_relations hu x hs ht).2.1
    rw [mul_add, mul_add, hb, hq, hU]
    ring
  have ho : D.s * (((1 - ℓ) ^ 2 / 6) * (4 * y * ℓ / (y + ℓ) ^ 2) *
      (0.090 + 0.419 * n + 1.72 * n ^ 2)) ≤ 26.25 * 0.425 * oddReserve u e U + O := by
    unfold O
    rw [← add_sub_assoc, ← add_assoc (26.25 * 0.425 * oddReserve u e U)]
    exact self_g_thirteen_jw hu hF hs (hx _).1 hl' hv
  have hw : 0.2008125 * (∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ) -
      0.201 * (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - 0.754 * evenContractionMass u ≤
        26.25 * 0.425 * (Pe ((0.60 : ℝ) • V + W) - Pe ((0.60 : ℝ) • V)) :=
    self_g_thirteen_even hu hF hs hx
  have hp : 31.25 * 0.60 ^ 2 * evenWedgeMass u / D.s +
      26.25 * (Pe ((0.60 : ℝ) • V + W) - Pe ((0.60 : ℝ) • V) + oddReserve u e U) ≤
      31.25 * 0.60 ^ 2 * wedgeMass u / D.s +
        26.25 * (P ((0.60 : ℝ) • V + W) - P ((0.60 : ℝ) • V)) :=
    self_z_parity hu hs e U
  have hW : 2 * weightedPair u 0 + D.t * (4 / 11 * (1 - D.θ) * D.q 2 -
        (x 0 - 1) * D.U + 2 * N) ≤
      ∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ :=
    self_stress_weighted hu hF hs ht
  rw [he] at hw
  linarith only [ho, hw, hp, hW]

end HarmonicMap
