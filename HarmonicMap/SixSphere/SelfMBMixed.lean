module

public import HarmonicMap.SixSphere.SelfG15MeanBound
public import HarmonicMap.SixSphere.SelfG12MeanSix
public import HarmonicMap.SixSphere.SelfG12OffPair
public import HarmonicMap.SixSphere.SelfMeanAbsorption

/-!
# The uncompleted mixed term of (MB1)

III.1.25, `main.tex` lines 10039–10070. Use the first pairing
estimate from `CoreCollect.mean_absorption` with κ = 7.1. Keep the
remaining mean contribution in its square-root form.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The unshifted inverse moment cost at an arbitrary positive reserve. -/
theorem self_mb_first {B P₀ s r κ ρt v L CQ X₁ : ℝ} (hB : 0 ≤ B)
    (hP : 0 ≤ P₀) (hs : 0 < s) (hr : r ^ 2 = 1 / s) (hκ : 0 < κ)
    (hρ : 0 < ρt) (hCQ : 0 ≤ CQ)
    (hPv : 8 * P₀ ≤ ρt * v) (h1 : X₁ ^ 2 ≤ B * P₀ * (s * CQ)) :
    L * (r * X₁) ≤ κ * ρt * B + L ^ 2 * v / (32 * κ) * CQ := by
  have e1 : (L * (r * X₁)) ^ 2 ≤ (2 * κ * ρt * B) * (L ^ 2 * CQ * P₀ / (2 * κ * ρt)) := by
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg L) (sq_nonneg r))
    have h5 : L ^ 2 * r ^ 2 * (B * P₀ * (s * CQ)) = L ^ 2 * B * P₀ * CQ := by
      rw [hr]; field_simp
    have h6 : (2 * κ * ρt * B) * (L ^ 2 * CQ * P₀ / (2 * κ * ρt)) = L ^ 2 * B * P₀ * CQ := by
      field_simp
    rw [h6, ← h5]
    calc (L * (r * X₁)) ^ 2 = L ^ 2 * r ^ 2 * X₁ ^ 2 := by ring
      _ ≤ _ := h4
  have e2 := le_half_add_of_sq_le e1 (by positivity) (by positivity)
  have e3 : L ^ 2 * CQ * P₀ / (2 * κ * ρt) ≤ 2 * (L ^ 2 * v / (32 * κ) * CQ) := by
    rw [div_le_iff₀ (by positivity)]
    have h7 := mul_le_mul_of_nonneg_left hPv (mul_nonneg (sq_nonneg L) hCQ)
    have h8 : 2 * (L ^ 2 * v / (32 * κ) * CQ) * (2 * κ * ρt) = L ^ 2 * CQ * (ρt * v) / 8 := by
      field_simp
      ring
    rw [h8]
    linarith
  linarith

private theorem mb_mean_square {t e B q U P X : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (hB : B = t * e) (hP : P = t * (q + U))
    (hX : X ^ 2 ≤ 1.83 ^ 2 * (B * P)) :
    (X + t * (0.451 * √(e * (q + U)) + 0.062 * √(e * q))) ^ 2 ≤
      2.35 ^ 2 * (B * P) := by
  have h : B * P = (t * √(e * (q + U))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hB, hP]
    ring
  rw [h, ← mul_pow] at hX ⊢
  have hx := (sq_le_sq.mp hX).trans (abs_of_nonneg (by positivity)).le
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ 2.35 * (t * √(e * (q + U))))]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ t * (0.451 * √(e * (q + U)) + 0.062 * √(e * q)))]
  have hq' : e * q ≤ e * (q + U) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU) he
  linarith only [hx, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq') ht,
    mul_nonneg ht (Real.sqrt_nonneg (e * (q + U)))]

/-- The absorption step (MC) using the signed degree-zero pair and
the absolute degree-zero rotation term. -/
theorem self_mb_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (hl : x (Fin.last 6) ≤ 0.10) (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1)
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
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let Q := ∫ ξ, ζ ξ * ⟪harmonicPart u 0 ξ, harmonicPart u 2 ξ⟫ ∂μ
    Lc * (j / √s - B) + 28 * G * lengthMean x * ⟪sphereAverage u, weightedEvenMean u⟫
      + W * weightedPair u 0 + (135 * 0.30 / 11) * Q + 0.893 * (7 / 9) * |N' 0| +
        t * (0.451 * √(D.eStar * (D.q 2 + D.U)) + 0.062 * √(D.eStar * D.q 2)) ≤
      7.1 * (t * D.R₀) * B + Lc ^ 2 * D.vStar / (32 * 7.1) *
        (0.080 * (angularDefect u x + 18 * cubicTail u)) + t *
        (2.35 * √(D.eStar * (D.q 2 + D.U))) := by
  intro D s t B j y r₆ ζ P N' Q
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
      1.83 ^ 2 * (B * ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) := by
    have hp := self_g_twelve_off_pair hu e f hb
    dsimp only at hp
    rw [show Q = _ from hpair, show N' 0 = _ from hp]
    refine self_g_fifteen_mean_bound hu hF hs f hb hb' cq ?_ hw
      (hV.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    exact hζ.le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num)) (by norm_num))
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hb₀ : B = t * D.eStar := (mul_div_cancel₀ B ht0.ne').symm
  have h₂' := mb_mean_square ht0.le he (hq 2)
    (show 0 ≤ D.U from tsum_nonneg fun i => hq (2 * i + 4)) hb₀ hmass h₂
  have hk := self_mb_first (L := Lc) hB hP hs hr (by norm_num : (0 : ℝ) < 7.1)
    (mul_pos ht0 hR) hQ hPv h₁
  rw [hmass, hb₀] at h₂'
  have heq : 2.35 ^ 2 * (t * D.eStar * (t * (D.q 2 + D.U))) =
      (t * (2.35 * √(D.eStar * (D.q 2 + D.U)))) ^ 2 := by
    have hU' : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg he (add_nonneg (hq 2) hU'))]
    ring
  rw [heq] at h₂'
  refine le_trans (le_of_eq ?_) (add_le_add hk
    ((abs_le_of_sq_le_sq' h₂' (by positivity)).2))
  have hrφ : r * (2 * W) = 28 * G * lengthMean x + Lc * lengthWeight s x / √s :=
    div_mul_cancel₀ _ (by positivity)
  have hrs : (√s)⁻¹ * √s = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne'
  dsimp only [s, j, B] at hrφ hrs ⊢
  simp only [div_eq_mul_inv] at hrφ ⊢
  generalize (√(firstHarmonicMass u))⁻¹ = z at *
  generalize ⟪sphereAverage u, weightedEvenMean u⟫ = y' at *
  linear_combination (-y') * hrφ + Lc * ‖sphereAverage u‖ ^ 2 * hrs

end HarmonicMap
