module

public import HarmonicMap.SixSphere.Comparison

/-!
# Absorption of the mixed mean terms for a self-link

III.1.7, `main.tex` lines 6038–6063. Combine (PM) and (ID) with the
variance estimate at the chosen radius. We work in units of `t` times
(GC), with no diagonal correction.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- Apply (PM) to the direction of the mean throughout the enlarged range.
When the mean vanishes the pairing is zero. -/
theorem self_mean_harmonic_pairing (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    {C : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x C) :
    let s := firstHarmonicMass u
    let a := lengthWeight s x
    let v := sphereAverage u
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, normalizedHarmonic u ξ⟫ ∂μ
    let Q := C * (angularDefect u x + 18 * cubicTail u)
    0 ≤ Q ∧
      (j - √s * ‖v‖ ^ 2 - a * ⟪v, weightedEvenMean u⟫) ^ 2 ≤
        ‖v‖ ^ 2 * (∫ ξ, ‖evenPart u ξ - v‖ ^ 2 ∂μ) * (s * Q) := by
  intro s a v j Q
  obtain ⟨-, hID, hPM, -, -⟩ := angular_inverse_estimates_wide hu hharm hF hs ht hd
  obtain ⟨h₁, h₂⟩ := hID C hC
  refine ⟨le_trans (show 0 ≤ evenContractionMass u from
    integral_nonneg fun _ => sq_nonneg _) h₂, ?_⟩
  have hpair : ⟪v, ∫ ξ, ⟪normalizedHarmonic u ξ, u ξ⟫ • u ξ ∂μ⟫ = j := by
    have cu : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ :=
      continuous_sphere_restrict hu.contDiffOn.continuousOn
    have cV : Continuous fun ξ : sphere (0 : 𝔼) 1 => normalizedHarmonic u ξ :=
      (normalizedHarmonic u).continuous.comp continuous_subtype_val
    have cVu : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪normalizedHarmonic u ξ, u ξ⟫ : ℝ) :=
      cV.inner cu
    have hi : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
        (⟪normalizedHarmonic u ξ, u ξ⟫ : ℝ) • u ξ) μ :=
      integrable_sphere_of_continuous 6 _ (cVu.smul cu)
    rw [← integral_inner hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm v, real_inner_comm (normalizedHarmonic u _)]
    ring
  rw [← hpair]
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  have hm := hPM (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']) a
  have he : ⟪sphereAverage u, ‖v‖⁻¹ • v⟫ ^ 2 = ‖sphereAverage u‖ ^ 2 := by
    change ⟪v, ‖v‖⁻¹ • v⟫ ^ 2 = ‖v‖ ^ 2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [he, ← (evenPart_mean hu).2, real_inner_smul_left, mul_pow] at hm
  have hq : ∫ ξ, ‖a • normalizedHarmonic u ξ - weightedOdd u ξ‖ ^ 2 ∂μ ≤ s * Q := by
    simp only [norm_sub_rev (a • normalizedHarmonic u _), s, Q, ← mul_assoc]
    exact h₁
  have hP : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hm' := hm.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans hq) hP)
  have h := mul_le_mul_of_nonneg_left hm' (sq_nonneg ‖v‖)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul, ← mul_assoc,
    inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at h
  unfold v at h ⊢
  rw [real_inner_self_eq_norm_sq] at h
  exact h

/-- **III.1.7**, absorption of the three mean terms in the initial range.
The parameters `κ` and `σ` control the costs from (ID) and the variance, respectively. -/
theorem self_mean_absorption (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    {Lc W G κ σ C V : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x C)
    (hW : 0 < W) (hκ : 0 < κ) (hσ : 0 < σ)
    (hV : lengthVariance x ((28 * G * lengthMean x +
        Lc * lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u)) / (2 * W)) ≤ V) :
    let D := sixHarmonics u x
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let B := ‖sphereAverage u‖ ^ 2
    let j := ∫ ξ, ⟪u ξ, sphereAverage u⟫ * ⟪u ξ, normalizedHarmonic u ξ⟫ ∂μ
    Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪sphereAverage u, weightedEvenMean u⟫
      + W * weightedPair u 0 ≤
      κ * (t * D.R₀) * B + Lc ^ 2 * D.vStar / (32 * κ) *
        (C * (angularDefect u x + 18 * cubicTail u)) + σ * B +
        W ^ 2 * V / (4 * σ) * (t * (D.q 2 + D.U)) := by
  intro D s t B j
  let r := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
  have ht0 : 0 < t := sub_pos.mpr ht
  have hB : 0 ≤ B := sq_nonneg _
  have hV0 := (lengthVariance_nonneg x r).trans hV
  obtain ⟨hQ, h₁⟩ := self_mean_harmonic_pairing hu hharm hF hs ht hd hC
  have h₂ := sq_mean_pairing_le hu hF hs r
  rw [(weighted_degree_zero hu hF hs).2.1] at h₂
  obtain ⟨-, hU, hv, -, -, htail, hR⟩ := reducedScalar_relations hu x hs ht
  have hP : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hPv : 8 * (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ)
      ≤ (linkEnergy u - 6) * (sixHarmonics u x).R₀ * (sixHarmonics u x).vStar := by
    rw [mul_assoc, hv, (evenPart_mean hu).2]
    linarith only [htail]
  have hmass : (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) = t * (D.q 2 + D.U) := by
    dsimp only [t, D]
    rw [mul_add, sixHarmonics_q (by norm_num), mul_div_cancel₀ _ ht0.ne', hU,
      (evenPart_mean hu).2]
    ring
  have hr : (√s)⁻¹ ^ 2 = 1 / s := by rw [inv_pow, Real.sq_sqrt hs.le, one_div]
  have hcost : (W * √V + 0 * √(0 / (7 * s))) ^ 2 ≤ 4 * σ * (W ^ 2 * V / (4 * σ)) := by
    rw [zero_mul, add_zero, mul_pow, Real.sq_sqrt hV0, mul_div_cancel₀ _ (by positivity)]
  have key := mean_absorption (L := Lc) (Y := 0) (Tp := 0) (X₃ := 0)
    hB hP hs hr hκ hσ (mul_pos ht0 hR) hW.le le_rfl hQ hV0 le_rfl hPv h₁
    (h₂.trans (mul_le_mul_of_nonneg_right hV (mul_nonneg hB hP))) (by simp) hcost
  rw [hmass, zero_mul, add_zero] at key
  refine le_trans (le_of_eq ?_) key
  have hrφ : r * (2 * W) = 28 * G * lengthMean x + Lc * lengthWeight s x / √s :=
    div_mul_cancel₀ _ (by positivity)
  have hrs : (√s)⁻¹ * √s = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne'
  dsimp only [s, j, B] at hrφ hrs ⊢
  simp only [div_eq_mul_inv] at hrφ ⊢
  generalize (√(firstHarmonicMass u))⁻¹ = z at *
  generalize ⟪sphereAverage u, weightedEvenMean u⟫ = y at *
  linear_combination (-y) * hrφ + Lc * ‖sphereAverage u‖ ^ 2 * hrs

end HarmonicMap
