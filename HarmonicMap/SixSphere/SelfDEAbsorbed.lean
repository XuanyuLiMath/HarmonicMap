module

public import HarmonicMap.SixSphere.SelfG18Collection
public import HarmonicMap.SixSphere.SelfReserve
public import HarmonicMap.SixSphere.SelfMeanAbsorption

/-!
# Absorbing the mean costs with the full diagonal gain

III.3A.1, `main.tex` lines 11807–11885. Follow the absorption in
`SelfAbsorbed` with the stronger (EM2) inequality and carry its
off-diagonal contribution through the two estimates.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The remaining cost after the two applications of Young's inequality.
Both sides are in units of `t` times the scalar comparison. -/
theorem self_de_absorbed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    {β L G J D' b₄ : ℝ} (hβ : 0 ≤ β) (hG : 0 ≤ G) (hL : 0 ≤ L) (hJ : 2.5 * L ≤ J)
    (hD : D' ≤ (110 * L + 5 * J) / 7)
    (Voff : ℝ)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * ((sixHarmonics u x).θ * ((linkEnergy u - 6) * (sixHarmonics u x).q 2) -
        (linkEnergy u - 6) * Voff)
        + b₄ * spread x * ((linkEnergy u - 6) * (sixHarmonics u x).U))
    (hd : spread x ≤ 1.51) {C κ σ : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x C)
    (hκ : 0 < κ) (hσ : 0 < σ) (a c H γ Df Vφ : ℝ) :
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
    let Lc := 62.5 * β * a * c
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * eStar * (1 + 8 * g / 27))
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let W := 52.5 * L + 16 * G + 135 / 11 * Q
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
    let T := 70 * a - 15.75 * (1 - a) + 37.5 * c
    let K := 3.5 * a + 15.75 * (1 - a)
    let y := T • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let Af := β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D'
    let DF := 26.25 * L + D' - β * K ^ 2 / Df + (β * T * K / Df + D') ^ 2 / Af
    let DH := 26.25 * L + J
    let E₁ := Lc ^ 2 * D.vStar / (32 * κ)
    let D₀ := G / C - E₁
    let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - D.vStar) +
      0.015 * max (DF - max D₀ DH) 0 * D.Z₀ * D.vStar * (1 - D.vStar))
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
    0 < Af → DH ≤ DF → 0 ≤ D₀ → 0 < W → lengthVariance x rφ ≤ Vφ →
    (mc - κ * (t * D.R₀) - σ) * B - W ^ 2 * Vφ / (4 * σ) * (t * (D.q 2 + D.U))
      - t * RC + QC * (t * D.q 2) - G * b₄ * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd) + t * (1.2 * G * Voff)
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + β * (MR / s) + β * (‖y‖ ^ 2 / (7 * Df)) := by
  intro s t V v B Y j p d₀ MR w z eStar g Lc mc D Q W A tail S QC T K y Af DF DH E₁ D₀ RC rφ
    hA hDF paid hW hV
  let F := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
  let I := angularDefect u x + 18 * cubicTail u
  let P' := evenContractionMass u - firstHarmonicMass (evenContraction u)
  have hm : Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
      + W * weightedPair u 0 ≤ κ * (t * D.R₀) * B + E₁ * (C * I) + σ * B
        + W ^ 2 * Vφ / (4 * σ) * (t * (D.q 2 + D.U)) :=
    self_mean_absorption hu hharm hF hs ht hd (Lc := Lc) (G := G) hC hW hκ hσ hV
  have hp : E₁ * (C * I) - t * RC ≤ G * I - 26.25 * L * evenContractionMass u - J * P'
      + β * (‖y‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * F - D' * loweredMass u 2 :=
    self_projection_reserve hu hharm hF hs ht hd (β := β) (T := T) (K := K)
      (Df := Df) (c := c) (L := L) (J := J) (Dm := D') (G := G) (Lc := Lc) (κ := κ)
      hC hA hDF paid
  have hc : mc * B - (Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
        + W * weightedPair u 0)
      + (G * I - 26.25 * L * evenContractionMass u - J * P'
        - (31.25 * β * c ^ 2 + 35 * L) * F - D' * loweredMass u 2)
      + QC * (t * D.q 2) - G * b₄ * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd) + 1.2 * G * (t * Voff)
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + β * (MR / s) :=
    self_g_eighteen_collection hu hharm hF hs ht ht' hβ hG hL hJ hD (t * Voff) hem a c H γ
  linear_combination hc + hm + hp

end HarmonicMap
