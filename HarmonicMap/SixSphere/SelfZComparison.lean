module

public import HarmonicMap.SixSphere.SelfZAbsorbed
public import HarmonicMap.SixSphere.SelfZAdjusted
public import HarmonicMap.SixSphere.SelfZGain
public import HarmonicMap.SixSphere.SelfZScalar
import HarmonicMap.SixSphere.EvenSums

/-!
# The scalar comparison with positive diagonal corrections

III.1.13, `main.tex` lines 7545–7848. Use the same singular axes in
the stability calculation, the current bound and the exterior products.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The corrected scalar comparison, before estimating the adjacent
degrees and substituting the bounds on the mean and free term. -/
theorem self_z_comparison {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0.932 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (hz : (sixHarmonics u x).z < 2.323) (hZ : (sixHarmonics u x).Z₀ ≤ 0.50)
    (hlin : IsLinearBound u 6 61.5)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 0.265 * spread x * (sixHarmonics u x).U)
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.08353)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hw : (sixHarmonics u x).w ≤ (sixHarmonics u x).z * (1 / 8 + 1.75 * (sixHarmonics u x).eStar))
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (U : TestCoeffs) (ha : U.a = 0.58) (hb : U.b = 1 - U.a) (hk : U.kZ = 391 / 261)
    (hp : ∀ i, 0 ≤ U.p i) (hp' : ∀ i, U.p i ≤ 0.22) (hp0 : ∀ i, 1 < x i → U.p i = 0)
    (hS : ∑ i, x i * U.p i ≤ 0.05) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.007)
    (hd : spread x ≤ 0.30) (hmono : ∀ i j, x j ≤ x i → U.p i ≤ U.p j)
    {A' B' C' : ℝ}
    (hc : (A' = 1.631 ∧ B' = 1.435 ∧ C' = 0.476) ∨ (A' = 1.731 ∧ B' = 1.13 ∧ C' = 0.575 ∧
      ∃ i, ∀ j, j ≠ i → U.p j = 0)) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
    let a : ℝ := 0.58
    let c : ℝ := 1.6
    let D := sixHarmonics u x
    let r := (1 - D.s) / D.t
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let g := D.t / (1 - 8 * D.t / 27)
    let F₀ := 4 / (1 - 13 * D.z / 54) - L / 18 - 3.5 * b₂
      - 0.8 * a ^ 2 * (1 + 2 * D.z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + D.z / 18)
    let B := (L + 0.8 * a ^ 2 * D.z + 4.8 * a ^ 2 * D.z * (r + 1 / 18) + T * spread x
      + 4 * g / (1 - 13 * D.z / 54)) / 18
    let Θ := (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)
    let J := 7 / 11 + 14 / 99 * Θ
    let Q := 0.44 + 2 * γ
    let A₀ := 0.36 + 3 * γ / 11
    let H := β * B + A₀ * spread x / 18
    let G := A₀ + β * T
    let L₀ := β * a ^ 2
    let JStar := 18 * β * h₀
    let Lc := 62.5 * β * a * c
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * D.w + 50 / 3 * c ^ 2 * D.z * D.eStar * (1 + 8 * g / 27))
    let W := 52.5 * L₀ + 16 * G + 135 / 11 * Q
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L₀ - 2 * JStar
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + JStar + L₀ * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + JStar + L₀ * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L₀ * (contractionCost u j / D.t)
    let D' := 0.72 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight D.s x / √D.s) / (2 * W)
    let S₁ := ∑ i, x i * U.p i
    let T₁ := ∑ i, x i * U.p i ^ 2
    let Z₁ := ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) * (x i * U.p i) -
      (1.731 + A' * x i) * (x i * U.p i ^ 2))
    lengthVariance x rφ ≤ 0.0152 * spread x →
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd
      + ((mc - 8.5 * (D.t * D.R₀) - 7.126) * D.eStar - 0.005 * D.R₀ +
          (QC - 0.75) * D.q 2 - (G * 0.265 * spread x + 1.31) * D.U +
          (∑' i, tail (2 * i + 4)) + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))) +
        (C' * S₁ ^ 2 + Z₁ + 0.073 * (spread x * pairRatio x)) / D.z +
        ((0.293 + 0.255 * min 0.44 (D.t / 0.932)) * S₁ - (B' + 0.139) * T₁) ≤
      0.66 + 14 / 11 * γ := by
  intro β γ a c D r h₀ b₂ T L g F₀ F₁ B Θ J Q A₀ H G L₀ JStar Lc mc W A tail D' QC
    rφ S₁ T₁ Z₁ hV
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hB : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
  let b := 1 - a
  let V := normalizedHarmonic u
  let v := sphereAverage u
  let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ
  let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂μ
  let p := 13.5 - 4 * D.t
  let d₀ := 13.5 * D.s / p
  let MR := 2 * c * (37.5 * d₀ * D.B - 31.25 * a * √D.s * j)
    - c ^ 2 * (6.25 * (D.B + 5 * Y - 225 * D.B ^ 2 / p))
  let w := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
    (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
  let k : ℝ := 391 / 261
  let R := 13.5 * (1 + k) / 7
  let Z := corrMap u e U
  let z₁ := (firstHarmonic fun ξ => (⟪Z ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
  let w' := w + ((73.5 : ℝ) • Z.adjoint v + (3.5 + 15.75 * k) • z₁)
  let MZ := 2 * c * (37.5 * R * D.s * S₁ * D.B / p -
    31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, Z ξ⟫ ∂μ)
  let Yᵢ := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
  let Gᵢ := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
  let Bᵢ := fun i => a * (5.5 + 5 * Yᵢ i) + 2.25 * b * k * Gᵢ i
  let Qᵢ := fun i => 5.5 + 5 * Yᵢ i + 2.25 * k ^ 2 * Gᵢ i
  let I := (4.5 * k - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => Z ζ) Z ξ ∂μ)
  let ZA := 2 * (R * d₀ * S₁ - ∑ i, x i * U.p i * Bᵢ i) -
    (∑ i, x i * U.p i ^ 2 * Qᵢ i) - I + R ^ 2 * D.s * S₁ ^ 2 / p
  let P := fun A : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖A ξ‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2) ∂μ
  let S := (∑' i : ℕ, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
    + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
       - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
    + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
  let O := 0.308 * (1 - spreadGain x) * (D.s * spread x)
    + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1
  let Z₀ := 11.7 * (6 / 13 * D.q 3 - D.M 3) - (0.44 * (9 * weightedPair u 1 / D.t)
    - 0.308 * (1 - spreadGain x) * D.m)
  have ho : O = D.t * Z₀ := by
    have hm : D.m = D.s * spread x / D.t := by
      change spread x / (D.t / D.s) = _
      rw [div_div_eq_mul_div, mul_comm]
    have hq : D.q 3 = degreeMass u 3 / D.t := by simp [D, sixHarmonics, sixScalars]
    have hM : D.M 3 = weightedMass u 3 / D.t := by simp [D, sixHarmonics, sixScalars]
    unfold O Z₀
    rw [hm, hq, hM]
    field_simp
    ring
  have h42 : (0.42 : ℝ) = 1 - 0.58 := by norm_num
  have hgain := self_z_gain hu.toIsSmoothLink hu.harmonic hF hs ht ht' he' hw hA U ha
    hp hp' hp0 hS hT hd hmono hc
  rw [ha, h42] at hgain
  have hc₀ : 2.25 * (U.a * U.kZ + U.b) = 5 * U.a := by rw [hb, ha, hk]; norm_num
  have hgc := self_z_adjusted_gc hu hF hs0 ht ht' hz (by norm_num : (0 : ℝ) < 61.5)
    hlin c hA U hb hc₀ (by norm_num : (0 : ℝ) < 0.4) (by norm_num : (0 : ℝ) ≤ 0.02)
  rw [TestCoeffs.ρ, hb, ha, hk] at hgc
  have habs := self_z_absorbed hu.toIsSmoothLink hu.harmonic hF hs.le ht ht' hZ U hp hT hem hd hC H
  rw [h42] at habs
  exact self_z_scalar (s := D.s) (H := H) (G := G) (δ := D.deltaPhi)
    (re := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4))
    (a := a) (h₀ := h₀) (P := wedgeMass u) (Pₑ := evenWedgeMass u) (K := currentDefect u)
    (I := wedgeDefect u) (MR := MR) (F := ‖w'‖ ^ 2) (S := S)
    (MZ := MZ) (ZA := ZA) (ZP := P (a • V + Z) - P (a • V)) (W := evenContractionMass u)
    (m := mc - 8.5 * (D.t * D.R₀)) (b := G * 0.265 * spread x)
    (Y := C' * S₁ ^ 2 + Z₁ + 0.073 * (spread x * pairRatio x))
    (N := (0.293 + 0.255 * min 0.44 (D.t / 0.932)) * S₁ - (B' + 0.139) * T₁)
    ht0 hs0 hB (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).1 ho hgain hgc (habs hV)

end HarmonicMap
