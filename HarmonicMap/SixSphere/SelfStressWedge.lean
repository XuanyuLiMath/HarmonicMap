module

public import HarmonicMap.SixSphere.SelfStressOdd
public import HarmonicMap.SixSphere.SelfStressEven
public import HarmonicMap.SixSphere.SelfStressWeighted
public import HarmonicMap.SixSphere.SelfZParity
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.EvenSums

/-!
# Exterior products for the full stress variation

III.1.16, `main.tex` lines 8263–8285 and 8431–8457. Separate
the even and odd products and keep the degree-zero pairing with
the sign needed to reduce the mean coefficient.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- Contribution of the exterior product at both full stress trials. -/
theorem self_stress_wedge {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {β τ l xM dM ε c' cD cP C₀ g₁ g₂ : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ xM = 1.89 ∧ dM = 0.25 ∧ ε = 0.015 ∧
         c' = 0.240975 ∧ cD = 0.522 ∧ cP = 0.161 ∧ C₀ = 0.080 ∧ g₁ = 0.01452 ∧
         g₂ = 0.821) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ xM = 1.693 ∧ dM = 0.08 ∧ ε = 0.020 ∧
         c' = 0.3024 ∧ cD = 0.182 ∧ cP = 0.303 ∧ C₀ = 0.113 ∧ g₁ = 0.0324 ∧ g₂ = 0.954))
    (hd : spread x ≤ dM) (hx : ∀ i, l ≤ x i ∧ x i ≤ xM) :
    let U := sevenTest τ x
    let W := corrMap u e U
    let V := normalizedHarmonic u
    let D := sixHarmonics u x
    let P := fun M : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖M ξ‖ ^ 2 - ⟪u ξ, M ξ⟫ ^ 2) ∂μ
    let O := 0.308 * (1 - spreadGain x) * (D.s * spread x)
      + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1
    let N := ∑' i : ℕ, D.N (2 * i + 2)
    D.s * (C₀ * (spread x * pairRatio x) + g₁ * spread x + g₂ * correctionMass τ x)
      + β * (31.25 * 0.60 ^ 2 * evenWedgeMass u / D.s)
      + c' * (2 * weightedPair u 0 + D.t * (4 / 11 * (1 - D.θ) * D.q 2 -
        (x 0 - 1) * D.U + 2 * N)) - cP * (D.t * (D.eStar + D.q 2 + D.U))
      - cD * evenContractionMass u ≤
      β * (31.25 * 0.60 ^ 2 * wedgeMass u / D.s +
        26.25 * (P ((0.60 : ℝ) • V + W) - P ((0.60 : ℝ) • V))) + O := by
  intro U W V D P O N
  let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
    ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  obtain ⟨hβ, hl, hc⟩ : 0 ≤ β ∧ 0 < l ∧ 0 ≤ c' := by
    rcases hrow with ⟨rfl, -, rfl, -, -, -, rfl, -⟩ | ⟨rfl, -, rfl, -, -, -, rfl, -⟩ <;>
      norm_num
  have he : (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) = D.t * (D.eStar + D.q 2 + D.U) := by
    have hb : D.t * D.eStar = ‖sphereAverage u‖ ^ 2 := mul_div_cancel₀ _ ht0.ne'
    have hq : D.t * D.q 2 = degreeMass u 2 := by
      have h : D.q 2 = degreeMass u 2 / D.t := sixHarmonics_q (by decide : 2 ≠ 1)
      rw [h, mul_div_cancel₀ _ ht0.ne']
    have hU : D.t * D.U = (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - ‖sphereAverage u‖ ^ 2 -
        degreeMass u 2 := (reducedScalar_relations hu x hs ht).2.1
    rw [mul_add, mul_add, hb, hq, hU]
    ring
  have ho : D.s * (C₀ * (spread x * pairRatio x) + g₁ * spread x + g₂ * correctionMass τ x)
      ≤ 26.25 * β * oddReserve u e U + O := by
    unfold O
    rw [← add_sub_assoc, ← add_assoc (26.25 * β * oddReserve u e U)]
    refine self_stress_odd hu hF hs (τ := τ) ?_
    rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, -, -, -, -, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, -, -, -, -, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hd, hx⟩
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, hd, hx⟩
  have hw : c' * (∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ) -
      cP * (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - cD * evenContractionMass u ≤
        26.25 * β * (Pe ((0.60 : ℝ) • V + W) - Pe ((0.60 : ℝ) • V)) := by
    refine self_stress_even hu hF hs (fun i => hl.trans_le (hx i).1) (ε := ε) (τ := τ) ?_
    rcases hrow with ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, -⟩ |
      ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, -⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx⟩
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx⟩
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
  linarith only [ho, hw, mul_le_mul_of_nonneg_left hp hβ, mul_le_mul_of_nonneg_left hW hc]

end HarmonicMap
