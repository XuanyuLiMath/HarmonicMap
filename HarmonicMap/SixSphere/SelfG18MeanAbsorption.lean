module

public import HarmonicMap.SixSphere.SelfG18MeanBound
public import HarmonicMap.SixSphere.SelfG18MeanCost
public import HarmonicMap.SixSphere.SelfRotationMass
public import HarmonicMap.SixSphere.SelfMBMixed
public import HarmonicMap.SixSphere.SelfG12MeanSix
public import HarmonicMap.SixSphere.SelfG12OffPair
public import HarmonicMap.SixSphere.SelfMeanAbsorption

/-!
# Mean absorption with the mixed quadratic saving

III.1.26, `main.tex` lines 10173–10190. Use the reflection-even
mass in the leading mixed term and pay the remaining terms on
the whole mass. The harmonic-map pairing is unchanged.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The absorption step (MC) using the signed degree-zero pair and
the absolute degree-zero rotation term. -/
theorem self_g_eighteen_mean_absorption {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (hl : x (Fin.last 6) ≤ 0.10) (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1)
    (hb₇ : ∀ i, b i (Fin.last 6) = 0)
    {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ}
    (he : ∀ ξ : 𝔼, ∀ i, ⟪A ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : Lp ℝ 2 μ, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => g (A ξ))
    (hT : ∀ φ, T ((sphericalHarmonic 6 2).starProjection φ) =
      (sphericalHarmonic 6 2).starProjection (T φ))
    {Lc W G : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x 0.080)
    (hW : 0 < W) (hw : W ^ 2 ≤ 22.87 ^ 2)
    (hV : lengthVariance x ((28 * G * lengthMean x +
        Lc * lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u)) / (2 * W)) ≤
        0.0136 * spread x) :
    let D := sixHarmonics u x
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let B := ‖sphereAverage u‖ ^ 2
    let j := ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, normalizedHarmonic u ξ⟫ ∂μ
    let y := (7 - x (Fin.last 6)) / 6
    let r₆ := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r₆ i) * ⟪ξ, e i⟫ ^ 2
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let M := ∑ i, ‖(2 : ℝ)⁻¹ • (P 2 i - T (P 2 i))‖ ^ 2
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let Q := ∫ ξ, ζ ξ * ⟪harmonicPart u 0 ξ, harmonicPart u 2 ξ⟫ ∂μ
    Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪sphereAverage u, weightedEvenMean u⟫
      + W * weightedPair u 0 + (135 * 0.30 / 11) * Q + 0.893 * (7 / 9) * |N' 0| +
        t * (0.451 * √(D.eStar * (D.q 2 + D.U)) + 0.062 * √(D.eStar * D.q 2)) ≤
      9 * (t * D.R₀) * B + Lc ^ 2 * D.vStar / (32 * 9) *
        (0.080 * (angularDefect u x + 18 * cubicTail u)) + 5.4 * B +
        0.256 * (t * (D.q 2 + D.U)) - 0.200 * M := by
  intro D s t B j y r₆ ζ P M N' Q
  let r := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
  have ht0 : 0 < t := sub_pos.mpr ht
  have hB : 0 ≤ B := sq_nonneg _
  obtain ⟨hQ, h₁⟩ := self_mean_harmonic_pairing hu hharm hF hs ht (hd.trans (by norm_num)) hC
  obtain ⟨-, hU, hvv, -, -, htail, hR⟩ := reducedScalar_relations hu x hs ht
  have hP : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hPv : 8 * (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ)
      ≤ (linkEnergy u - 6) * (sixHarmonics u x).R₀ * (sixHarmonics u x).vStar := by
    rw [mul_assoc, hvv, (evenPart_mean hu).2]
    linarith only [htail]
  have hmass : (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) = t * (D.q 2 + D.U) := by
    dsimp only [t, D]
    rw [mul_add, sixHarmonics_q (by norm_num), mul_div_cancel₀ _ ht0.ne', hU,
      (evenPart_mean hu).2]
    ring
  have hr : (√s)⁻¹ ^ 2 = 1 / s := by rw [inv_pow, Real.sq_sqrt hs.le, one_div]
  have cq : Continuous fun ξ : sphere (0 : 𝔼) 1 => ζ ξ := by
    unfold ζ
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)
  obtain ⟨hζ, hpair⟩ := self_g_twelve_mean_six hu hF hs (hl.trans (by norm_num))
  have h₂ : (W * (2 * r * ⟪sphereAverage u, weightedEvenMean u⟫ + weightedPair u 0) +
      (135 * 0.30 / 11) * Q + 0.893 * (7 / 9) * |N' 0|) ^ 2 ≤
      1.83 ^ 2 * (B * ((∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) - M)) := by
    have hp := self_g_twelve_off_pair hu e f hb
    dsimp only at hp
    rw [show Q = _ from hpair, show N' 0 = _ from hp]
    refine self_g_eighteen_mean_bound hu hF hs f hb hb' hb₇ he ha hT cq ?_ ?_ hw
      (hV.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    · intro ξ _
      unfold ζ
      refine sum_congr rfl fun i _ => ?_
      rw [he]
      split_ifs <;> ring
    exact hζ.le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num)) (by norm_num))
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hb₀ : B = t * D.eStar := (mul_div_cancel₀ B ht0.ne').symm
  have hM : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  have hM' : M ≤ degreeMass u 2 := by
    rw [← self_rotation_mass hu f 2]
    refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have h := norm_sub_le (P 2 i) (T (P 2 i))
    rw [T.norm_map] at h
    change _ ≤ ‖P 2 i‖
    linarith only [h]
  have hq' : M / t ≤ D.q 2 := div_le_div_of_nonneg_right hM' ht0.le
  have hx : t * (D.q 2 - M / t + D.U) = (∫ ξ,
      ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) - M := by
    rw [hmass, mul_add, mul_sub, mul_div_cancel₀ _ ht0.ne']
    ring
  rw [← hx, hb₀] at h₂
  have hpay := self_g_eighteen_mean_cost ht0.le he (div_nonneg hM ht0.le) hq'
    (show 0 ≤ D.U from tsum_nonneg fun i => hq (2 * i + 4)) h₂
  rw [mul_div_cancel₀ _ ht0.ne', ← hb₀] at hpay
  have hk := self_mb_first (L := Lc) hB hP hs hr (by norm_num : (0 : ℝ) < 9)
    (mul_pos ht0 hR) hQ hPv h₁
  have hrφ : r * (2 * W) = 28 * G * lengthMean x + Lc * lengthWeight s x / √s :=
    div_mul_cancel₀ _ (by positivity)
  have hrs : (√s)⁻¹ * √s = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne'
  dsimp only [s, j, B] at hrφ hrs hk hpay ⊢
  simp only [div_eq_mul_inv] at hrφ hk ⊢
  generalize (√(firstHarmonicMass u))⁻¹ = z at *
  generalize ⟪sphereAverage u, weightedEvenMean u⟫ = y' at *
  linear_combination hk + hpay + (-y') * hrφ + Lc * ‖sphereAverage u‖ ^ 2 * hrs

end HarmonicMap
