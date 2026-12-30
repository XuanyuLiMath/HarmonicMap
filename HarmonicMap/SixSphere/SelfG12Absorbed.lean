module

public import HarmonicMap.SixSphere.SelfCollection
public import HarmonicMap.SixSphere.SelfG12Projection
import HarmonicMap.SixSphere.EvenSums
public import HarmonicMap.SixSphere.SelfG12MeanAbsorption

/-!
# Combining the mean, first projection and even-degree estimates

III.1.20, `main.tex` lines 9085–9149. Keep the additional degree-zero
pair from the six-axis multiplier and the rotation term on the left.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The remaining cost after the two applications of Young's inequality.
Both sides are in units of `t` times the scalar comparison. -/
theorem self_g_twelve_absorbed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs' : 0.932 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.50)
    (hl : x (Fin.last 6) ≤ 0.16) (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {b' : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b' i h = -b' h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b' i h ^ 2 ≤ 1)
    (U : TestCoeffs) (hp : ∀ i, -0.0077 ≤ U.p i) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.00083)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 0.265 * spread x * (sixHarmonics u x).U)
    (hd : spread x ≤ 0.25) (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.080)
    (H : ℝ) :
    let β : ℝ := 0.4
    let c' : ℝ := 0.092169
    let γ : ℝ := 0
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let k : ℝ := 251 / 171
    let c : ℝ := 1.58
    let Df : ℝ := 61.5
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L + 5 * J) / 7)
    let G := (0.672741 : ℝ)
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
    let W' := 52.5 * L + 16 * G + 5.4 - 2 * c'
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
    let y₆ := (7 - x (Fin.last 6)) / 6
    let r₆ := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y₆
    let ζ := fun ξ : 𝔼 => ∑ i, (-r₆ i) * ⟪ξ, e i⟫ ^ 2
    let Q₀ := ∫ ξ, ζ ξ * ⟪harmonicPart u 0 ξ, harmonicPart u 2 ξ⟫ ∂(sphereMeasure 𝔼)
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N₀ := Real.sqrt 63 * ∑ i, ∑ h, b' i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i)), P 2 h⟫
    lengthVariance x rφ ≤ 0.0136 * spread x →
    (mc - 8.5 * (t * D.R₀) - 7) * B - t * (0.29 * (D.q 2 + D.U) +
      (0.0035 * D.R₀ + 0.115 * D.q 2 + 0.335 * D.U)) + QC * (t * D.q 2) -
        G * 0.265 * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd) + ((135 * 0.4 / 11) * Q₀ + 1.353 * (7 / 9) * |N₀| +
        t * (0.446 * √(D.eStar * (D.q 2 + D.U)) + 0.071 * √(D.eStar * D.q 2)))
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + β * (MR / s) + β * (‖y‖ ^ 2 / (7 * Df))
      - 0.081 * evenContractionMass u + 2 * c' * weightedPair u 0 := by
  intro β c' γ a b k c Df L J D' G s t V v B Y j p d₀ MR w z eStar g Lc mc D Q W' A tail S QC
    T K Z z₁ y rφ y₆ r₆ ζ Q₀ P N₀ hV
  have hs : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs'
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hW : 0 < W' := by norm_num [W', G, L, β, a, c']
  have hw : W' ^ 2 ≤ 22.81 ^ 2 := by norm_num [W', G, L, β, a, c']
  have hβ : 0 ≤ β := by norm_num [β]
  have hG : 0 ≤ G := by norm_num [G]
  have hL : 0 ≤ L := by norm_num [L, β, a]
  have hJ : 2.5 * L ≤ J := by norm_num [J, L, β, a]
  have hD : D' ≤ (110 * L + 5 * J) / 7 := (one_mul _).le
  let E₁ := Lc ^ 2 * D.vStar / (32 * 8.5)
  let Fv := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
  let I := angularDefect u x + 18 * cubicTail u
  let P' := evenContractionMass u - firstHarmonicMass (evenContraction u)
  have hm : Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
      + W' * weightedPair u 0 + (135 * 0.4 / 11) * Q₀ + 1.353 * (7 / 9) * |N₀| +
        t * (0.446 * √(D.eStar * (D.q 2 + D.U)) + 0.071 * √(D.eStar * D.q 2)) ≤
      8.5 * (t * D.R₀) * B + E₁ * (0.080 * I) + 7 * B + 0.29 * (t * (D.q 2 + D.U)) :=
    self_g_twelve_mean_absorption hu hharm hF hs ht hd hl hv f hb hb' (Lc := Lc)
      (G := G) hC hW hw hV
  have hz : E₁ * (0.080 * I) - t * (0.0035 * D.R₀ + 0.115 * D.q 2 + 0.335 * D.U) ≤
      G * I - 26.25 * L * evenContractionMass u - J * P'
        + β * (‖y‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * Fv - D' * loweredMass u 2
        - 0.081 * evenContractionMass u :=
    self_g_twelve_projection hu hharm hF hs' ht hd' hZ hC U hp hT
  let W := 52.5 * L + 16 * G + 135 / 11 * Q
  have hc : mc * B - (Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
        + W * weightedPair u 0)
      + (G * I - 26.25 * L * evenContractionMass u - J * P'
        - (31.25 * β * c ^ 2 + 35 * L) * Fv - D' * loweredMass u 2)
      + QC * (t * D.q 2) - G * 0.265 * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd)
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + β * (MR / s) :=
    self_even_collection hu hharm hF hs ht ht' hβ hG hL hJ hD hem a c H γ
  have heq : W' = W - 2 * c' := by unfold W' W Q γ; ring
  rw [heq] at hm
  linear_combination hc + hm + hz

end HarmonicMap
