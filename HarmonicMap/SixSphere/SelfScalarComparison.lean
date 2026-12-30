module

public import HarmonicMap.SixSphere.SelfAdjusted
public import HarmonicMap.SixSphere.SelfAbsorbed
public import HarmonicMap.SixSphere.SelfJWScaled

/-!
# The scalar comparison on a smooth self-link

III.1.7, through (AC). Divide the absorbed comparison by the excess
energy and insert it in the adjusted stability inequality. Keep the
higher diagonal sum exact so that (HC) can be applied with row-specific
weights. The loss from (EM2) on these degrees remains outside the sum.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem self_comparison_scalar
    {t s Df main H re q E odd ro G δ β a P Pₑ Y Z h₀ I MR F S R m v U RC qc b T A B r : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hDf : 0 < Df)
    (hB : B = t * E) (hr : r = ro - 24 * E - 10 * q + re)
    (hY : Y ≤ Z + β * a ^ 2 * (P - Pₑ) / (s * t))
    (hgc : main + H * (re - 10 * q - 24 * E) + odd * ro + G * δ +
       β * ((a ^ 2 * P + h₀ * I) / (s * t) + (MR / (s * t) + F / (7 * Df * t))) + S ≤ R - Z)
    (ha : m * B - v * (t * (q + U)) - t * RC + qc * (t * q) - b * (t * U)
        + t * T + t * A + H * (t * ro)
      ≤ G * (t * δ) + H * (t * r) + t * S + β * a ^ 2 * (Pₑ / s)
        + 18 * β * h₀ * (I / (18 * s)) + β * (MR / s) + β * (F / (7 * Df))) :
    main + odd * ro + (m * E - v * (q + U) - RC + qc * q - b * U + T + A) ≤ R - Y := by
  have hw : β * a ^ 2 * (Pₑ / s) + 18 * β * h₀ * (I / (18 * s)) + β * (MR / s)
      + β * (F / (7 * Df)) + t * (β * a ^ 2 * (P - Pₑ) / (s * t)) =
      t * (β * ((a ^ 2 * P + h₀ * I) / (s * t) + (MR / (s * t) + F / (7 * Df * t)))) := by
    field_simp
    ring
  rw [hB, hr] at ha
  apply le_of_mul_le_mul_left _ ht
  linear_combination t * hgc + ha + hw + t * hY

/-- Scalar comparison with the (JW0) gain from III.1.11, for use in (J1) and (J2). -/
theorem self_scalar_comparison_jw {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    {Df : ℝ} (hDf : 0 < Df) (hlin : IsLinearBound u 6 Df)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) {b₄ : ℝ}
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + b₄ * spread x * (sixHarmonics u x).U)
    (hd : spread x ≤ 1.51) {C κ σ : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x C)
    (hκ : 0 < κ) (hσ : 0 < σ) (a c D' Vφ : ℝ) :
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
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let Tf := 70 * a - 15.75 * (1 - a) + 37.5 * c
    let K := 3.5 * a + 15.75 * (1 - a)
    let Af := β * (Tf ^ 2 / Df - 31.25 * c ^ 2) - 35 * L₀ - D'
    let DF := 26.25 * L₀ + D' - β * K ^ 2 / Df + (β * Tf * K / Df + D') ^ 2 / Af
    let DH := 26.25 * L₀ + JStar
    let E₁ := Lc ^ 2 * D.vStar / (32 * κ)
    let D₀ := G / C - E₁
    let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - D.vStar) +
      0.015 * max (DF - max D₀ DH) 0 * D.Z₀ * D.vStar * (1 - D.vStar))
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight D.s x / √D.s) / (2 * W)
    let v := 175 * β * a ^ 2 / 66
    let Y := 0.308 * (3 - 2 * spreadGain x) ^ 2 / 3 * ((1 + 2 * v) / (9 + 6 * v)) *
      (D.m * pairRatio x)
    0 ≤ G → 2.5 * L₀ ≤ JStar → D' ≤ (110 * L₀ + 5 * JStar) / 7 →
    0 < Af → DH ≤ DF → 0 ≤ D₀ → 0 < W → lengthVariance x rφ ≤ Vφ →
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd
      + ((mc - κ * (D.t * D.R₀) - σ) * D.eStar - W ^ 2 * Vφ / (4 * σ) * (D.q 2 + D.U)
         - RC + QC * D.q 2 - G * b₄ * spread x * D.U + (∑' i, tail (2 * i + 4))
         + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))) ≤ 0.66 + 14 / 11 * γ - Y := by
  intro D r h₀ b₂ T L g F₀ F₁ B Θ J Q A₀ H G L₀ JStar Lc mc W A tail QC Tf K Af DF DH
    E₁ D₀ RC rφ v₀ Y₀ hG hJ hD hA hDF paid hW hV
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
  let S := (∑' i : ℕ, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
    + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
       - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
    + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
  exact self_comparison_scalar (s := D.s) (H := H) (G := G) (δ := D.deltaPhi)
    (re := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4))
    (β := β) (a := a) (h₀ := h₀) (P := 31.25 * wedgeMass u + 0.8 * currentDefect u)
    (Pₑ := 31.25 * evenWedgeMass u + 0.8 * currentDefect u)
    (I := wedgeDefect u) (MR := MR) (F := ‖w‖ ^ 2) (S := S)
    ht0 hs hDf hB (even_degree_identity (x := x) hu.toIsSmoothLink hs ht).1
    (self_jw_scaled hu.toIsSmoothLink hF hs ht hβ.le a).2
    (self_adjusted_gc_reserve hu hF hs ht ht' hz hDf hlin a c hβ hγ)
    (self_absorbed_cost hu.toIsSmoothLink hu.harmonic hF hs ht ht' hβ.le hG
      (show 0 ≤ L₀ from mul_nonneg hβ.le (sq_nonneg _)) hJ hD hem hd hC hκ hσ
      a c H γ Df Vφ hA hDF paid hW hV)

/-- The mean coefficient, projection reserve and even degrees after
the two Young estimates. The parameters allow the choices in both rows
of III.1.8 and a reduced payment for the degree-two lowering term. -/
theorem self_scalar_comparison {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    {Df : ℝ} (hDf : 0 < Df) (hlin : IsLinearBound u 6 Df)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) {b₄ : ℝ}
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + b₄ * spread x * (sixHarmonics u x).U)
    (hd : spread x ≤ 1.51) {C κ σ : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x C)
    (hκ : 0 < κ) (hσ : 0 < σ) (a c D' Vφ : ℝ) :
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
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let Tf := 70 * a - 15.75 * (1 - a) + 37.5 * c
    let K := 3.5 * a + 15.75 * (1 - a)
    let Af := β * (Tf ^ 2 / Df - 31.25 * c ^ 2) - 35 * L₀ - D'
    let DF := 26.25 * L₀ + D' - β * K ^ 2 / Df + (β * Tf * K / Df + D') ^ 2 / Af
    let DH := 26.25 * L₀ + JStar
    let E₁ := Lc ^ 2 * D.vStar / (32 * κ)
    let D₀ := G / C - E₁
    let RC := D.R₀ * (max (DH - D₀) 0 / (18 * D.s) * (1 - D.vStar) +
      0.015 * max (DF - max D₀ DH) 0 * D.Z₀ * D.vStar * (1 - D.vStar))
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight D.s x / √D.s) / (2 * W)
    0 ≤ G → 2.5 * L₀ ≤ JStar → D' ≤ (110 * L₀ + 5 * JStar) / 7 →
    0 < Af → DH ≤ DF → 0 ≤ D₀ → 0 < W → lengthVariance x rφ ≤ Vφ →
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd
      + ((mc - κ * (D.t * D.R₀) - σ) * D.eStar - W ^ 2 * Vφ / (4 * σ) * (D.q 2 + D.U)
         - RC + QC * D.q 2 - G * b₄ * spread x * D.U + (∑' i, tail (2 * i + 4))
         + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))) ≤ 0.66 + 14 / 11 * γ := by
  intro D r h₀ b₂ T L g F₀ F₁ B Θ J Q A₀ H G L₀ JStar Lc mc W A tail QC Tf K Af DF DH
    E₁ D₀ RC rφ hG hJ hD hA hDF paid hW hV
  have h := self_scalar_comparison_jw hu hF hs ht ht' hz hDf hlin hβ hγ hem hd hC hκ hσ
    a c D' Vφ hG hJ hD hA hDF paid hW hV
  exact h.trans (sub_le_self _ (self_jw_scaled hu.toIsSmoothLink hF hs ht hβ.le a).1)

end HarmonicMap
