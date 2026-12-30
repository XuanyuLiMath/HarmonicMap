module

public import HarmonicMap.SixSphere.SelfG13Absorbed
public import HarmonicMap.SixSphere.SelfG13Mixed
public import HarmonicMap.SixSphere.SelfG13Wedge
public import HarmonicMap.SixSphere.SelfStressScalar
public import HarmonicMap.SixSphere.SelfZAdjusted
import HarmonicMap.SixSphere.EvenSums

/-!
# The sharpened full stress comparison

III.1.21, `main.tex` lines 9263–9423. Combine the mean, diagonal and
exterior estimates with the incident-pair gain on the same trial.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- Combined inequality before estimating the remaining even and odd degrees. -/
theorem self_g_thirteen_comparison {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0.932 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (hz : (sixHarmonics u x).z < 2.323) (hZ : (sixHarmonics u x).Z₀ ≤ 0.50)
    (hlin : IsLinearBound u 6 61.5)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 0.265 * spread x * (sixHarmonics u x).U)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hl' : x (Fin.last 6) ≤ 0.16) (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.078)
    (hd : spread x ≤ 0.194) (hx : ∀ i, 0.10 ≤ x i ∧ x i ≤ 1.754)
    (hp : ∀ i, -0.015 ≤ (sevenTest 0.030 x).p i) (hT : correctionMass 0.030 x ≤ 0.008) :
    let γ : ℝ := 0
    let a : ℝ := 0.60
    let c : ℝ := 1.55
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
    let H := 0.425 * B + A₀ * spread x / 18
    let G := 0.36 + 0.425 * (0.756 - 7 * 0.030)
    let L₀ := 0.425 * a ^ 2
    let JStar := 18 * 0.425 * h₀
    let Lc := 62.5 * 0.425 * a * c
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * 0.425 * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * D.w + 50 / 3 * c ^ 2 * D.z * D.eStar * (1 + 8 * g / 27))
    let W := 52.5 * L₀ + 16 * G + 5.4 - 2 * 0.2008125
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L₀ - 2 * JStar
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + JStar + L₀ * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + JStar + L₀ * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L₀ * (contractionCost u j / D.t)
    let D' := 0.90 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight D.s x / √D.s) / (2 * W)
    let T₁ := correctionMass 0.030 x
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let n := 0.03 * (1 / y + 1 / ℓ)
    let gain := ((1 - ℓ) ^ 2 / 6) * (4 * y * ℓ / (y + ℓ) ^ 2) *
      (0.090 + 0.419 * n + 1.72 * n ^ 2)
    lengthVariance x rφ ≤ 0.0136 * spread x →
    0.425 * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - 0.425 * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd
      + ((mc - 11.8 * (D.t * D.R₀) - (2.82 + 3.497 + 0.201)) * D.eStar - 0.0078 * D.R₀ +
          (QC + 0.2008125 * (4 / 11) * (1 - D.θ) - (0.119 + 0.17 + 0.286 + 0.201)) * D.q 2 -
          (G * 0.265 * spread x + (0.119 + 0.30 + 0.346 + 0.201 + 0.2008125 * (x 0 - 1))) * D.U +
          (∑' i, tail (2 * i + 4)) + ((∑' i, A (2 * i + 2) * D.N (2 * i + 2))
            + 2 * 0.2008125 * ∑' i : ℕ, D.N (2 * i + 2))) +
        ((13 * 0.425 * 0.030 * spread x - (2.669 * T₁ + 0.01157 * spread x)) +
          gain) / D.z +
        7 * 0.425 * 0.030 - (0.004 + 1.803 * T₁) ≤ 0.66 + 14 / 11 * γ := by
  intro γ a c D r h₀ b₂ T L g F₀ F₁ B Θ J Q A₀ H G L₀ JStar Lc mc W A tail D' QC
    rφ T₁ ℓ y n gain hV
  let U := sevenTest 0.030 x
  let S₁ := ∑ i, x i * U.p i
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hB : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
  let b : ℝ := 0.40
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
  let k : ℝ := 14 / 9
  let R := 13.5 * (1 + k) / 7
  let Z := corrMap u e U
  let z₁ := (firstHarmonic fun ξ => (⟪Z ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
  let w' := w + ((73.5 : ℝ) • Z.adjoint v + (3.5 + 15.75 * k) • z₁)
  let MZ := 2 * c * (37.5 * R * D.s * S₁ * D.B / p -
    31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, Z ξ⟫ ∂μ)
  let Yᵢ := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
  let Gᵢ := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
  let Bᵢ := fun i => a * (5.5 + 5 * Yᵢ i) + 1.4 * Gᵢ i
  let Qᵢ := fun i => 5.5 + 5 * Yᵢ i + 49 / 9 * Gᵢ i
  let I := 2 * (∫ ξ, currentPairing (d := 6) u (fun ζ => Z ζ) Z ξ ∂μ)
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
  have hβ : (0 : ℝ) < 0.425 := by norm_num
  have hmix := self_g_thirteen_mixed hu.toIsSmoothLink hu.harmonic hF hs ht hA
    (fun i => (hx i).1) hT
  have hwedge := self_g_thirteen_wedge hu.toIsSmoothLink hF hs0 ht hx hl' hv
  have hb : U.b = 1 - U.a := by norm_num [U, sevenTest]
  have hc : 2.25 * (U.a * U.kZ + U.b) = 5 * U.a := by norm_num [U, sevenTest]
  have hgc := self_z_adjusted_gc hu hF hs0 ht ht' hz (by norm_num : (0 : ℝ) < 61.5)
    hlin c hA U hb hc hβ (le_refl (0 : ℝ))
  rw [show U.ρ = 1.4 by norm_num [TestCoeffs.ρ, U, sevenTest],
    show 2.25 * U.kZ ^ 2 = 49 / 9 by norm_num [U, sevenTest],
    show 4.5 * U.kZ - 5 = 2 by norm_num [U, sevenTest]] at hgc
  have habs := self_g_thirteen_absorbed hu.toIsSmoothLink hu.harmonic hF hs.le ht ht' hZ
    U hp hT hem hd hC H
  have hG : A₀ + 0.425 * T = G + 7 * 0.425 * 0.030 := by
    unfold A₀ T G b₂ h₀ a γ
    ring
  exact self_stress_scalar (s := D.s) (H := H) (G := G) (δ := D.deltaPhi)
    (re := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4))
    (a := a) (h₀ := h₀) (P := wedgeMass u) (Pₑ := evenWedgeMass u) (K := currentDefect u)
    (I := wedgeDefect u) (MR := MR) (F := ‖w'‖ ^ 2) (S := S)
    (MZ := MZ) (ZA := ZA) (ZP := P (a • V + Z) - P (a • V)) (W := evenContractionMass u)
    (m := mc - 11.8 * (D.t * D.R₀)) (b := G * 0.265 * spread x)
    (Y := 13 * 0.425 * 0.030 * spread x - (2.669 * T₁ + 0.01157 * spread x))
    (Y' := gain)
    (L := 0.004 + 1.803 * T₁) (N₀ := weightedPair u 0)
    ht0 hs0 hB (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).1 ho hG
    hmix hwedge hgc (habs hV)

end HarmonicMap
