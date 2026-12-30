module

public import HarmonicMap.SixSphere.SelfZB
public import HarmonicMap.SixSphere.SelfZParity
public import HarmonicMap.SixSphere.SelfZMeanGain
public import HarmonicMap.SixSphere.SelfZE
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame

/-!
# The diagonal gain in the third comparison

III.1.13, `main.tex` lines 7598–7844. Combine (ZB), the new mean
pairing, the even and odd parts of the exterior product, and (ZE).
Allocate 3.59 of the mean coefficient to these mixed terms, leaving
3.36 for the original variance estimate.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

private theorem z_mixed_payment {E q U : ℝ} (he : 0 ≤ E) (hq : 0 ≤ q) (hU : 0 ≤ U) :
    0.41 * √(E * q) + 1.311 * √(E * (q + U)) ≤ 3.59 * E + 0.207 * (q + U) := by
  have h : √(E * q) ≤ √(E * (q + U)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU) he)
  rw [Real.sqrt_mul he, Real.sqrt_mul he] at h ⊢
  linarith only [h, Real.sq_sqrt he, Real.sq_sqrt (add_nonneg hq hU),
    sq_nonneg (7.18 * √E - 1.721 * √(q + U)), add_nonneg hq hU]

private theorem z_pair_payment {L N x : Fin 7 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hL : ∀ i, 0 ≤ L i) (hN : ∀ i, 0 ≤ N i)
    (hs : ∀ i, 1 < x i → L i = 0) (A C S : ℝ) :
    let T := ∑ i, N i
    let P := ∑ i, L i * (1 - x i) / (1 + x i)
    let Z := ∑ i, (1.14 * (1 - x i) * L i - (2.489 + A * x i) * N i)
    let Z' := ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) * L i - (1.731 + A * x i) * N i)
    C * S ^ 2 + Z' ≤ (C + 0.11) * S ^ 2 + Z + 0.309 * (4 / 7 * P) +
      1.329 * (4 / 7 * (T - S ^ 2 / 7)) := by
  intro T P Z Z'
  have h : Z' ≤ Z + 0.309 * (4 / 7 * P) + 1.329 * (4 / 7 * T) := by
    unfold Z' Z P T
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ L i * (1 - x i) / (1 + x i) := by
      refine div_nonneg ?_ (add_nonneg zero_le_one (hx i))
      rcases le_or_gt (x i) 1 with hl | hl
      · exact mul_nonneg (hL i) (sub_nonneg.mpr hl)
      · rw [hs i hl, zero_mul]
    simp only [div_eq_mul_inv] at h0 ⊢
    linarith only [h0, hN i]
  linarith only [h, sq_nonneg S]

/-- The two correction terms of (J3) with the remaining charges to the mean
and even estimates. No small-mass limit is needed for a zero trial. -/
theorem self_z_gain (hu : IsSmoothLink 6 6 u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0.932 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hw : (sixHarmonics u x).w ≤ (sixHarmonics u x).z * (1 / 8 + 1.75 * (sixHarmonics u x).eStar))
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (U : TestCoeffs) (ha : U.a = 0.58)
    (hp : ∀ i, 0 ≤ U.p i) (hp' : ∀ i, U.p i ≤ 0.22) (hp0 : ∀ i, 1 < x i → U.p i = 0)
    (hS : ∑ i, x i * U.p i ≤ 0.05) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.007)
    (hd : spread x ≤ 0.30) (hmono : ∀ i j, x j ≤ x i → U.p i ≤ U.p j)
    {A B C : ℝ}
    (hc : (A = 1.631 ∧ B = 1.435 ∧ C = 0.476) ∨ (A = 1.731 ∧ B = 1.13 ∧ C = 0.575 ∧
      ∃ i, ∀ j, j ≠ i → U.p j = 0)) :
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
    let Z := ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) * L i - (1.731 + A * x i) * N i)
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
    D.s * (C * S ^ 2 + Z + 0.073 * (spread x * pairRatio x)) +
      D.t * ((0.293 + 0.255 * min 0.44 (D.t / 0.932)) * S - (B + 0.139) * T -
        0.427 * D.q 2 - 0.877 * D.U - 3.766 * D.eStar) +
      0.4 * (31.25 * U.a ^ 2 * evenWedgeMass u / D.s) - 1.065 * evenContractionMass u ≤
      0.4 * (31.25 * U.a ^ 2 * wedgeMass u / D.s + MZ / D.s + ZA +
        26.25 * (P (U.a • V + W) - P (U.a • V))) + O := by
  intro D k R ρ H d₀ L N S T Y G Z W V P I ZA v MZ O
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs0 ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hx := (frame_facts hF hs0).1
  have hL (i : Fin 7) : 0 ≤ L i := mul_nonneg (hx i) (hp i)
  have hN (i : Fin 7) : 0 ≤ N i := mul_nonneg (hx i) (sq_nonneg _)
  have h0 (i : Fin 7) (hi : 1 < x i) : L i = 0 := by simp [L, hp0 i hi]
  let M := ∑ i, L i * (1 - x i) / (1 + x i)
  let Z₀ := ∑ i, (1.14 * (1 - x i) * L i - (2.489 + A * x i) * N i)
  let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
    ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
  have hpair : C * S ^ 2 + Z ≤ (C + 0.11) * S ^ 2 + Z₀ + 0.309 * (4 / 7 * M) +
      1.329 * (4 / 7 * (T - S ^ 2 / 7)) := z_pair_payment hx hL hN h0 A C S
  have hze : D.s * (0.073 * (spread x * pairRatio x) + 0.309 * (4 / 7 * M)
      + 1.329 * (4 / 7 * (T - S ^ 2 / 7))) ≤ 26.25 * 0.4 * oddReserve u e U + O := by
    unfold O
    rw [← add_sub_assoc, ← add_assoc (26.25 * 0.4 * oddReserve u e U)]
    exact self_ze hu hF hs0 hd U ha hp hp' hmono
  have hpar : 31.25 * U.a ^ 2 * evenWedgeMass u / D.s +
      26.25 * (Pe (U.a • V + W) - Pe (U.a • V) + oddReserve u e U) ≤
      31.25 * U.a ^ 2 * wedgeMass u / D.s + 26.25 * (P (U.a • V + W) - P (U.a • V)) :=
    self_z_parity hu hs0 e U
  have hm : D.t * (11.4 * S * D.eStar - 1.311 * √(D.eStar * (D.q 2 + D.U))) ≤
      0.4 * MZ / D.s := self_z_mean_gain hu hF hs ht ht' U (Finset.sum_nonneg fun i _ => hL i) hT
  have hc' : (A = 1.631 ∧ B = 1.435 ∧ C + 0.11 = 0.586) ∨
      (A = 1.731 ∧ B = 1.13 ∧ C + 0.11 = 0.685 ∧ ∃ i, ∀ j, j ≠ i → U.p j = 0) := by
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, h⟩
    · exact Or.inl ⟨rfl, rfl, by norm_num⟩
    · exact Or.inr ⟨rfl, rfl, by norm_num, h⟩
  have hb : D.s * ((C + 0.11) * S ^ 2 + Z₀) +
      D.t * ((0.293 + 0.255 * min 0.44 (D.t / 0.932)) * S - (B + 0.139) * T -
      0.22 * D.q 2 -
      11.4 * S * D.eStar - (0.176 * D.eStar + 0.41 * √(D.eStar * D.q 2) + 0.67 * D.U)) -
      1.065 * evenContractionMass u ≤ 0.4 * (ZA + 26.25 * (Pe (U.a • V + W) - Pe (U.a • V))) :=
    self_zb hu hharm hF hs0 ht ht' he' hw hA U ha hp hp' hp0 hS hT hc'
  have hsD : 0 < D.s := hs0
  rw [mul_div_assoc] at hm
  linarith only [hze, hpar, hm, hb, mul_le_mul_of_nonneg_left hpair hsD.le,
    mul_le_mul_of_nonneg_left (z_mixed_payment he (hq 2) hU) ht0.le]

end HarmonicMap
