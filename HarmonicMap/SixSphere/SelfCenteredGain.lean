module

public import HarmonicMap.SixSphere.SelfCenteredZB
public import HarmonicMap.SixSphere.SelfCenteredJW
public import HarmonicMap.SixSphere.SelfZParity
public import HarmonicMap.SixSphere.SelfCenteredMeanGain
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame

/-!
# Gain from the signed centered variation

III.1.14, `main.tex` lines 7983–8035. Use the pair estimate at the
uniform ratio bound .62. The mean allocation 3.48 leaves 3.22 for the
length variance estimate.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

/-- Centered trial gain in units of t times the scalar comparison. -/
theorem self_centered_gain (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hX : x 0 ≤ 1.89) (U : TestCoeffs) (ha : U.a = 0.58)
    (hp : ∀ i, -0.026 ≤ U.p i) (hp' : ∀ i, U.p i ≤ 0.10)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp₆ : ∀ i : Fin 6, U.p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : U.p (Fin.last 6) = 0)
    (hP : ∑ i, max (x i * U.p i) 0 ≤ 0.065)
    (hm : τ * ((7 - x (Fin.last 6)) / 6 - x 5) ≤ 0.045)
    (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.00475) (hd : spread x ≤ 0.30) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    let vs := spread x - (1 - l) ^ 2 / 6
    let r := fun i : Fin 6 => x i.castSucc - y
    let Lpos := ∑ i, max (r i) 0
    let B := ∑ i, max (r i) 0 ^ 2
    let D := sixHarmonics u x
    let k : ℝ := 391 / 261
    let R := 13.5 * (1 + k) / 7
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let d₀ := 13.5 * D.s / (13.5 - 4 * D.t)
    let L := fun i => x i * U.p i
    let N := fun i => x i * U.p i ^ 2
    let S := ∑ i, L i
    let T := ∑ i, N i
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let W := corrMap u e U
    let V := normalizedHarmonic u
    let P := fun M : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖M ξ‖ ^ 2 - ⟪u ξ, M ξ⟫ ^ 2) ∂μ
    let I := (4.5 * k - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ)
    let ZA := 2 * (R * d₀ * S - ∑ i, L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
      (∑ i, N i * (5.5 + 5 * Y i + H * G i)) - I + R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)
    let v := sphereAverage u
    let MZ := 2 * 1.6 * (37.5 * R * D.s * S * D.B / (13.5 - 4 * D.t) -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    let O := 0.308 * (1 - spreadGain x) * (D.s * spread x)
      + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1
    D.s * (0.055 * (spread x * pairRatio x) +
        (8.30 * τ - 11.42 * τ ^ 2 + 0.015 * 0.62) * vs - 1.69 * T +
        0.308 * τ * (B + (y - 1) * Lpos)) -
      D.t * (τ * (0.585 * Lpos + 0.13 * (y - x 5)) + 1.58 * T +
        (0.461 + 0.116 * D.θ) * D.q 2 + 4.03 * D.eStar + 1.859 * D.U) +
      0.4 * (31.25 * U.a ^ 2 * evenWedgeMass u / D.s) - 0.924 * evenContractionMass u ≤
      0.4 * (31.25 * U.a ^ 2 * wedgeMass u / D.s + MZ / D.s + ZA +
        26.25 * (P (U.a • V + W) - P (U.a • V))) + O := by
  intro l y vs r Lpos B D k R ρ H d₀ L N S T Y G W V P I ZA v MZ O
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs0 ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  have hS : S = 0 := (self_centered_moments hF.antitone hsum h₆ hl hτ hp₆ hp₇ D.s).1
  let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
    ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
  have hze : D.s * (0.055 * (spread x * pairRatio x) +
      (0.015 * 0.62 + 0.32 * τ) * vs + 0.80 * T) ≤ 26.25 * 0.4 * oddReserve u e U + O := by
    unfold O
    rw [← add_sub_assoc, ← add_assoc (26.25 * 0.4 * oddReserve u e U)]
    exact self_centered_jw hu hF hs0 hd U ha hX hp hp' h₆ hl hτ hp₆ hp₇
  have hpar : 31.25 * U.a ^ 2 * evenWedgeMass u / D.s +
      26.25 * (Pe (U.a • V + W) - Pe (U.a • V) + oddReserve u e U) ≤
      31.25 * U.a ^ 2 * wedgeMass u / D.s + 26.25 * (P (U.a • V + W) - P (U.a • V)) :=
    self_z_parity hu hs0 e U
  have hmean : D.t * (-(1.08 * √(D.eStar * (D.q 2 + D.U)))) ≤ 0.4 * MZ / D.s :=
    self_centered_mean_gain hu hF hs ht U hS hT
  have hb : D.s * ((7.98 * τ - 11.42 * τ ^ 2) * vs - 2.489 * T +
        0.308 * τ * (B + (y - 1) * Lpos)) -
      D.t * (τ * (0.585 * Lpos + 0.13 * (y - x 5)) + 1.58 * T +
        (0.242 + 0.116 * D.θ) * D.q 2 + 0.55 * D.eStar +
        0.651 * √(D.eStar * D.q 2) + 1.64 * D.U) -
      0.924 * evenContractionMass u ≤ 0.4 * (ZA + 26.25 * (Pe (U.a • V + W) - Pe (U.a • V))) :=
    self_centered_zb hu hharm hF hs.le ht hA hX U ha hp hp' h₆ hl hτ hp₆ hp₇ hP hm hT
  have hsD : 0 < D.s := hs0
  rw [mul_div_assoc] at hmean
  linarith only [hze, hpar, hmean, hb, mul_nonneg hsD.le hT0,
    mul_le_mul_of_nonneg_left (self_centered_mixed he (hq 2) hU) ht0.le]

end HarmonicMap
