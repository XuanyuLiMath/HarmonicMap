module

public import HarmonicMap.SixSphere.SelfG19Combined
public import HarmonicMap.SixSphere.SelfG19Adjusted
public import HarmonicMap.SixSphere.SelfG19Collect
public import HarmonicMap.SixSphere.SelfG15Diagonal
public import HarmonicMap.SixSphere.SelfG12Inverse
public import HarmonicMap.SixSphere.SelfG15MeanGain
public import HarmonicMap.SixSphere.SelfG15Trial
public import HarmonicMap.SixSphere.SelfG15Wedge
public import HarmonicMap.SixSphere.SelfG12Zero
import HarmonicMap.SixSphere.EvenSums

/-!
# The uncompleted mean comparison before summing the even series

III.1.27, `main.tex` lines 10253–10307. Use the improved first-six
ratio for the odd rotation term and retain the localized gain.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The comparison with the mixed mean retained, retaining the even rotation series. -/
theorem self_g_nineteen_comparison {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (hz' : (sixHarmonics u x).z ≤ 0.388)
    (ht' : linkEnergy u - 6 ≤ 0.44) (hz : (sixHarmonics u x).z < 2.323)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.448) (hlin : IsLinearBound u 6 61.5)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 0.265 * spread x * (sixHarmonics u x).U) :
    let β : ℝ := 0.4
    let c' : ℝ := 0.061047
    let a : ℝ := 0.57
    let c : ℝ := 1.82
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
    let Q : ℝ := 0.44
    let H := β * B + 0.36 * spread x / 18
    let G := (0.672741 : ℝ)
    let L₀ := β * a ^ 2
    let JStar := 18 * β * h₀
    let Lc := 62.5 * β * a * c
    let mc := -24 * H - 6 * 0.3 + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * D.w + 50 / 3 * c ^ 2 * D.z * D.eStar * (1 + 8 * g / 27))
    let W := 52.5 * L₀ + 16 * G + 5.4 - 2 * c'
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L₀ - 2 * JStar
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + JStar + L₀ * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + JStar + L₀ * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L₀ * (contractionCost u j / D.t)
    let D' := 1 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * 0.3 - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let rφ := (28 * G * lengthMean x + Lc * lengthWeight D.s x / √D.s) / (2 * W)
    let y := (7 - x (Fin.last 6)) / 6
    let r₆ := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r₆ i) * ⟪ξ, e i⟫ ^ 2
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let w₆ := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A₆ := ∑ i, ∑ h ∈ Ioi i, w₆ i h ^ 2
    let b₆ := fun i h => w₆ i h / Real.sqrt A₆
    let P₆ := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b₆ i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P₆ j i)), P₆ (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let K := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ((cDegree j - 22) * N j)
    let v₆ := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    lengthVariance x rφ ≤ 0.0136 * spread x →
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁) * D.m
      + (H - 0.5166) * D.rOdd
      + ((mc - 7.1 * (D.t * D.R₀) - 0.217) * D.eStar - 0.0177 * D.Z₀ * D.R₀ -
          2.35 * √(D.eStar * (D.q 2 + D.U)) +
          (QC + c' * (4 / 11) * (1 - D.θ) - 0.160) * D.q 2 -
          (G * 0.265 * spread x + (0.248 + c' * (x 0 - 1))) * D.U +
          (∑' i, tail (2 * i + 4)) + ((∑' i, A (2 * i + 2) * D.N (2 * i + 2))
            + 2 * c' * ∑' i : ℕ, D.N (2 * i + 2))) +
        0.30 * (∑' i, K (2 * i + 2)) - 0.893 * (Real.sqrt (v₆ / 0.059) * (∑' i, F (2 * i + 2))) +
        ((0.4226 + 0.0075 + 0.43 * (1 - 2.51 * v₆ - 0.8518)) * v₆ + 0.0772 * x (Fin.last 6)) / D.z -
        0.0675 * (1 - 2.51 * v₆) * v₆ - 0.0023 ≤ 0.66 := by
  intro β c' a c D r h₀ b₂ T L g F₀ F₁ B Q H G L₀ JStar Lc mc W A tail D' QC
    rφ y r₆ ζ M N w₆ A₆ b₆ P₆ N' F K v₆ hV
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hB : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
  have ht₁ : linkEnergy u - 6 < 1.8 := ht'.trans_lt (by norm_num)
  obtain ⟨hx, hx', hsum⟩ := frame_weights hF hs0
  obtain ⟨p₀, hp, hc, h₇, hS, hT, hT', hY, hX', hp'⟩ :=
    self_g_fifteen_trial hF.antitone hsum hX h₆ (hx _) hl hv'
  let U : TestCoeffs := ⟨6, 0.57, 0.43, 1.82, 1, 251 / 171, p₀⟩
  let S₁ := ∑ i, x i * U.p i
  let b : ℝ := 0.43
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
  let k : ℝ := 251 / 171
  let R := 13.5 * (1 + k) / 7
  let Z := corrMap u e U
  let z₁ := (firstHarmonic fun ξ => (⟪Z ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
  let w' := w + ((73.5 : ℝ) • Z.adjoint v + (3.5 + 15.75 * k) • z₁)
  let MZ := 2 * c * (37.5 * R * D.s * S₁ * D.B / p -
    31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, Z ξ⟫ ∂μ)
  let Yᵢ := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
  let Gᵢ := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
  let Bᵢ := fun i => a * (5.5 + 5 * Yᵢ i) + U.ρ * Gᵢ i
  let Qᵢ := fun i => 5.5 + 5 * Yᵢ i + 2.25 * U.kZ ^ 2 * Gᵢ i
  let I := (4.5 * U.kZ - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => Z ζ) Z ξ ∂μ)
  let ZA := 2 * (R * d₀ * S₁ - ∑ i, x i * U.p i * Bᵢ i) -
    (∑ i, x i * U.p i ^ 2 * Qᵢ i) - I + R ^ 2 * D.s * S₁ ^ 2 / p
  let P := fun A : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖A ξ‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2) ∂μ
  let S := (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
    + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
       - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
    + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
  have hC := self_g_twelve_inverse hsum (le_trans (by norm_num) hs.le)
    (fun i => ⟨hx i, (hx' i).trans (hX.trans (by norm_num))⟩) (hd.trans (by norm_num))
  have hu' := hu.toIsSmoothLink
  rw [show (110 : ℝ) * 0.4 = 110 * 0.40 by norm_num] at hc
  have hdiag := self_g_nineteen_diagonal_gain hu' hu.harmonic hF hs0 ht ht' hA hl hv'
    hp' hS h₇ hT hT' hv hY hX'
  have hS0 : 0 ≤ S₁ := (mul_nonneg (by norm_num) (hx _)).trans hS.ge
  have hmz := self_g_fifteen_mean_gain hu' hF hs ht ht₁ U hS0 hT'
  have hwedge := self_g_fifteen_wedge hu' hF hs0 ht U hp
  have hgc := self_g_nineteen_adjusted hu hF hs0 ht hα hA hA' hX h₆ hl hd hv hv' hz'
    ht₁ hz hlin p₀ hc
  dsimp only at hgc
  rw [show (2 : ℝ) * 0.40 = 2 * 0.4 by norm_num] at hgc
  obtain ⟨hw, hw₇, -⟩ := self_rotation_norm hsum hF.antitone (hx _)
    (hl.trans (by norm_num)) (le_trans (by norm_num) h₆) (hX.trans (by norm_num))
  obtain ⟨-, hb, -, hb', -⟩ := self_rotation_array w₆ hw hw₇
  have habs := self_g_nineteen_combined hu' hu.harmonic hF hs.le ht ht₁ hZ hl hv'
    f hb hb' U (fun i => (hp i).1) hT' hem hd hC H hV
  dsimp only at habs
  simp only [mul_zero, zero_div, add_zero] at habs
  have hG : 0.36 + 0.4 * T = G := by norm_num [G, T, b₂, h₀, a]
  have hK := self_g_twelve_zero hu' hu.harmonic hF hs0
  exact self_g_nineteen_collect (s := D.s) (H := H) (Z₀ := D.Z₀) (G := G) (δ := D.deltaPhi)
    (re := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4))
    (a := a) (h₀ := h₀) (P := wedgeMass u) (Pₑ := evenWedgeMass u) (K := currentDefect u)
    (I := wedgeDefect u) (MR := MR) (F := ‖w'‖ ^ 2) (S := S)
    (MZ := MZ) (ZA := ZA) (ZP := P (a • V + Z) - P (a • V)) (W := evenContractionMass u)
    (m := mc - 7.1 * (D.t * D.R₀)) (b := G * 0.265 * spread x)
    (N₀ := weightedPair u 0) (V₀ := |N' 0|)
    (V := Real.sqrt (v₆ / 0.059) * (∑' i, F (2 * i + 2)))
    (ρ := U.ρ) (Z := ∑ i : Fin 6, x i.castSucc * p₀ i.castSucc * Gᵢ i.castSucc)
    (Y₀ := ∑' i, K (2 * i)) (Y := ∑' i, K (2 * i + 2))
    ht0 hs0 hB (even_degree_identity (x := x) hu' hs0 ht).1 hG hK hdiag hmz hwedge hgc habs

end HarmonicMap
