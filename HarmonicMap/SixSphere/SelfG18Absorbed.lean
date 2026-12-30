module

public import HarmonicMap.SixSphere.SelfG18Collection
public import HarmonicMap.SixSphere.SelfG15Projection
import HarmonicMap.SixSphere.EvenSums
public import HarmonicMap.SixSphere.SelfG18MeanAbsorption

/-!
# The two mixed quadratic contributions in (G18)

III.1.26, `main.tex` lines 10158–10190 and 10214–10239. Keep
the mixed mass saving from the mean estimate and the weighted
contribution from (EM2) in the projected comparison.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The absorbed comparison retaining both mixed contributions.
Both sides are in units of `t` times the scalar comparison. -/
theorem self_g_eighteen_absorbed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs' : 0.938 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.448)
    (hl : x (Fin.last 6) ≤ 0.10) (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {b' : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b' i h = -b' h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b' i h ^ 2 ≤ 1)
    (hb₇ : ∀ i, b' i (Fin.last 6) = 0)
    {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ}
    (he : ∀ ξ : 𝔼, ∀ i, ⟪A ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : Lp ℝ 2 μ, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => g (A ξ))
    (hT : ∀ φ, T ((sphericalHarmonic 6 2).starProjection φ) =
      (sphericalHarmonic 6 2).starProjection (T φ))
    (U : TestCoeffs) (hp : ∀ i, -0.0051 ≤ U.p i) (hU : ∑ i, x i * U.p i ^ 2 ≤ 0.000643)
    (Vmix : ℝ)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * ((sixHarmonics u x).θ * ((linkEnergy u - 6) * (sixHarmonics u x).q 2) - Vmix)
        + 0.265 * spread x * ((linkEnergy u - 6) * (sixHarmonics u x).U))
    (hd : spread x ≤ 0.226) (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.080)
    (H : ℝ) :
    let β : ℝ := 0.4
    let c' : ℝ := 0.061047
    let γ : ℝ := 0
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let k : ℝ := 251 / 171
    let c : ℝ := 1.82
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
    let Adj := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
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
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let Z := corrMap u e U
    let z₁ := (firstHarmonic fun ξ => (⟪Z ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let y := (Tf • V.adjoint v + K • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)) +
      ((73.5 : ℝ) • Z.adjoint v + (3.5 + 15.75 * k) • z₁)
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W')
    let y₆ := (7 - x (Fin.last 6)) / 6
    let r₆ := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y₆
    let ζ := fun ξ : 𝔼 => ∑ i, (-r₆ i) * ⟪ξ, e i⟫ ^ 2
    let Q₀ := ∫ ξ, ζ ξ * ⟪harmonicPart u 0 ξ, harmonicPart u 2 ξ⟫ ∂(sphereMeasure 𝔼)
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let M := ∑ i, ‖(2 : ℝ)⁻¹ • (P 2 i - T (P 2 i))‖ ^ 2
    let N₀ := Real.sqrt 63 * ∑ i, ∑ h, b' i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 0 i)), P 2 h⟫
    lengthVariance x rφ ≤ 0.0136 * spread x →
    (mc - 9 * (t * D.R₀) - 5.4) * B - t * (0.256 * (D.q 2 + D.U) +
      (0.0076 * D.R₀ + 0.051 * D.q 2 + 0.095 * D.U)) + QC * (t * D.q 2) -
        G * 0.265 * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, Adj (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd) + ((135 * 0.30 / 11) * Q₀ + 0.893 * (7 / 9) * |N₀| +
        t * (0.451 * √(D.eStar * (D.q 2 + D.U)) + 0.062 * √(D.eStar * D.q 2)))
      + 0.200 * M + 1.2 * G * Vmix
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + β * (MR / s) + β * (‖y‖ ^ 2 / (7 * Df))
      - 0.164 * evenContractionMass u + 2 * c' * weightedPair u 0 := by
  intro β c' γ a b k c Df L J D' G s t V v B Y j p d₀ MR w z eStar g Lc mc D Q W' Adj tail S QC
    Tf K Z z₁ y rφ y₆ r₆ ζ Q₀ P M N₀ hV
  have hs : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs'
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hW : 0 < W' := by norm_num [W', G, L, β, a, c']
  have hw : W' ^ 2 ≤ 22.87 ^ 2 := by norm_num [W', G, L, β, a, c']
  have hβ : 0 ≤ β := by norm_num [β]
  have hG : 0 ≤ G := by norm_num [G]
  have hL : 0 ≤ L := by norm_num [L, β, a]
  have hJ : 2.5 * L ≤ J := by norm_num [J, L, β, a]
  have hD : D' ≤ (110 * L + 5 * J) / 7 := (one_mul _).le
  let E₁ := Lc ^ 2 * D.vStar / (32 * 9)
  let Fv := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
  let I := angularDefect u x + 18 * cubicTail u
  let P' := evenContractionMass u - firstHarmonicMass (evenContraction u)
  have hm : Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
      + W' * weightedPair u 0 + (135 * 0.30 / 11) * Q₀ + 0.893 * (7 / 9) * |N₀| +
        t * (0.451 * √(D.eStar * (D.q 2 + D.U)) + 0.062 * √(D.eStar * D.q 2)) ≤
      9 * (t * D.R₀) * B + E₁ * (0.080 * I) + 5.4 * B +
        0.256 * (t * (D.q 2 + D.U)) - 0.200 * M :=
    self_g_eighteen_mean_absorption hu hharm hF hs ht hd hl hv f hb hb' hb₇ he ha hT
      (Lc := Lc) (G := G) hC hW hw hV
  have hz : E₁ * (0.080 * I) - t * (0.0076 * D.R₀ + 0.051 * D.q 2 + 0.095 * D.U) ≤
      G * I - 26.25 * L * evenContractionMass u - J * P'
        + β * (‖y‖ ^ 2 / (7 * Df)) - (31.25 * β * c ^ 2 + 35 * L) * Fv - D' * loweredMass u 2
        - 0.164 * evenContractionMass u :=
    self_g_fifteen_projection hu hharm hF hs' ht hd' hZ hC U hp hU
  let W := 52.5 * L + 16 * G + 135 / 11 * Q
  have hc : mc * B - (Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪v, weightedEvenMean u⟫
        + W * weightedPair u 0)
      + (G * I - 26.25 * L * evenContractionMass u - J * P'
        - (31.25 * β * c ^ 2 + 35 * L) * Fv - D' * loweredMass u 2)
      + QC * (t * D.q 2) - G * 0.265 * spread x * (t * D.U)
      + t * (∑' i, tail (2 * i + 4)) + t * (∑' i, Adj (2 * i + 2) * D.N (2 * i + 2))
      + H * (t * D.rOdd) + 1.2 * G * Vmix
    ≤ G * (t * D.deltaPhi) + H * (t * (1 - 18 * (D.w / D.z))) + t * S
      + L * ((31.25 * evenWedgeMass u + 0.8 * currentDefect u) / s)
      + J * (wedgeDefect u / (18 * s)) + β * (MR / s) :=
    self_g_eighteen_collection hu hharm hF hs ht ht' hβ hG hL hJ hD Vmix hem a c H γ
  have heq : W' = W - 2 * c' := by unfold W' W Q γ; ring
  rw [heq] at hm
  linear_combination hc + hm + hz

end HarmonicMap
