module

public import HarmonicMap.SixSphere.SelfCollection
public import HarmonicMap.SixSphere.SelfG13Projection
import HarmonicMap.SixSphere.EvenSums
public import HarmonicMap.SixSphere.SelfMeanAbsorption

/-!
# Mean absorption in the sharpened stress comparison

III.1.21, `main.tex` lines 9263–9423. Reserve 2.82 for the variance.
The mixed diagonal estimate uses the remaining 3.28.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The remaining cost after the two applications of Young's inequality.
Both sides are in units of `t` times the scalar comparison. -/
theorem self_g_thirteen_absorbed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs' : 0.932 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.50)
    (U : TestCoeffs) (hp : ∀ i, -0.015 ≤ U.p i) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.008)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 0.265 * spread x * (sixHarmonics u x).U)
    (hd : spread x ≤ 0.194) (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.078)
    (H : ℝ) :
    let γ : ℝ := 0
    let a : ℝ := 0.60
    let b : ℝ := 0.40
    let k : ℝ := 14 / 9
    let c : ℝ := 1.55
    let Df : ℝ := 61.5
    let L := 0.425 * a ^ 2
    let J := 18 * 0.425 * (a * (4.5 - 7.1 * a))
    let D' := 0.90 * ((110 * L + 5 * J) / 7)
    let G := 0.36 + 0.425 * (0.756 - 7 * 0.030)
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let B := ‖v‖ ^ 2
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂(sphereMeasure 𝔼)
    let p := 13.5 - 4 * t
    let d₀ := 13.5 * s / p
    let MR := 2 * c * (37.5 * d₀ * B - 31.25 * a * √s * j)
      - c ^ 2 * (6.25 * (B + 5 * Y - 225 * B ^ 2 / p))
    let w := (1 - s) / s
    let z := t / s
    let eStar := B / t
    let g := t / (1 - 8 * t / 27)
    let Lc := 62.5 * 0.425 * a * c
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L - 6 * G
      + 6.25 * 0.425 * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * eStar * (1 + 8 * g / 27))
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let W' := 52.5 * L + 16 * G + 5.4 - 2 * 0.2008125
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    let S := (∑' i : ℕ, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
      + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
         - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
      + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * ((110 * L + 5 * J) / 7 - D')) * D.θ
    let T := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let Z := corrMap u e U
    let z₁ := (firstHarmonic fun ξ => (⟪Z ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let y := (T • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)) +
      ((73.5 : ℝ) • Z.adjoint v + (3.5 + 15.75 * k) • z₁)
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W')
    lengthVariance x rφ ≤ 0.0136 * spread x →
    (mc - 11.8 * (t * D.R₀) - 2.82) * B - t * (0.119 * (D.q 2 + D.U) +
      (0.0078 * D.R₀ + 0.17 * D.q 2 + 0.30 * D.U)) + QC * (t * D.q 2) -
        G * 0.265 * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd)
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + 0.425 * (MR / s) + 0.425 * (‖y‖ ^ 2 / (7 * Df))
      - 0.754 * evenContractionMass u + 2 * 0.2008125 * weightedPair u 0 := by
  intro γ a b k c Df L J D' G s t V v B Y j p d₀ MR w z eStar g Lc mc D Q W' A tail S QC
    T K Z z₁ y rφ hV
  have hs : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs'
  obtain ⟨hd', hW, hβ, hG, hL, hJ, hD, hκ, hσ, hcost⟩ :
      spread x ≤ 1.51 ∧ 0 < W' ∧ (0 : ℝ) ≤ 0.425 ∧ 0 ≤ G ∧ 0 ≤ L ∧ 2.5 * L ≤ J ∧
      D' ≤ (110 * L + 5 * J) / 7 ∧ (0 : ℝ) < 11.8 ∧ (0 : ℝ) < 2.82 ∧
      W' ^ 2 * (0.0136 * spread x) / (4 * 2.82) ≤ 0.119 := by
    unfold W' G D' L J a
    norm_num
    constructor <;> linarith only [hd]
  let E₁ := Lc ^ 2 * D.vStar / (32 * 11.8)
  let Fv := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
  let I := angularDefect u x + 18 * cubicTail u
  let P' := evenContractionMass u - firstHarmonicMass (evenContraction u)
  have hm : Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
      + W' * weightedPair u 0 ≤
      11.8 * (t * D.R₀) * B + E₁ * (0.078 * I) + 2.82 * B
        + W' ^ 2 * (0.0136 * spread x) / (4 * 2.82) * (t * (D.q 2 + D.U)) :=
    self_mean_absorption hu hharm hF hs ht hd' (Lc := Lc) (G := G) hC hW
      hκ hσ hV
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have ht0 : 0 < t := sub_pos.mpr ht
  have hv := mul_le_mul_of_nonneg_right hcost (mul_nonneg ht0.le (add_nonneg (hq 2) hU))
  have hz : E₁ * (0.078 * I) - t * (0.0078 * D.R₀ + 0.17 * D.q 2 + 0.30 * D.U) ≤
      G * I - 26.25 * L * evenContractionMass u - J * P'
        + 0.425 * (‖y‖ ^ 2 / (7 * Df)) - (31.25 * 0.425 * c ^ 2 + 35 * L) * Fv
        - D' * loweredMass u 2 - 0.754 * evenContractionMass u :=
    self_g_thirteen_projection hu hharm hF hs' ht hd' hZ hC U hp hT
  let W := 52.5 * L + 16 * G + 135 / 11 * Q
  have hc : mc * B - (Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
        + W * weightedPair u 0)
      + (G * I - 26.25 * L * evenContractionMass u - J * P'
        - (31.25 * 0.425 * c ^ 2 + 35 * L) * Fv - D' * loweredMass u 2)
      + QC * (t * D.q 2) - G * 0.265 * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd)
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + 0.425 * (MR / s) :=
    self_even_collection hu hharm hF hs ht ht' hβ hG hL hJ hD hem a c H γ
  have heq : W' = W - 2 * 0.2008125 := by unfold W' W Q γ; ring
  rw [heq] at hm hv
  linear_combination hc + hm + hv + hz

end HarmonicMap
