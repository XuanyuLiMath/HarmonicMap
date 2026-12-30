module

public import HarmonicMap.SixSphere.SelfGapHeight
public import HarmonicMap.SixSphere.SelfGapMean
public import HarmonicMap.SixSphere.SelfGapAXSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two even gaps about the common center

III.2D.1, `main.tex` lines 11567–11586. Start with the minimizing centers
for the two weights, then replace both by the radius-weighted center.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- The first two inequalities of (AX6). -/
theorem self_gap_even_mean (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let M := (∫ t, r t * f t ∂ν) / (75 * Real.pi / 256)
    8 * 0.988 * (∫ t, (f t - M) ^ 2 ∂ν) ≤ (∫ t, D t ^ 2 ∂ν) ∧
      11.856 * (∫ t, s t * (f t - M) ^ 2 ∂ν) ≤ ∫ t, s t * D t ^ 2 ∂ν := by
  intro ν s r M
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  let c := ∫ t, f t ∂ν
  let d := (∫ t, s t * f t ∂ν) / (6 / 7)
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have hc : (∫ t, f t - c ∂ν) = 0 := by
    rw [integral_sub (self_pair_integrable a ha hf) (integrable_const c)]
    simp [c, ν]
  have hs : (∫ t, s t ∂ν) = 6 / 7 := by
    obtain ⟨_, h₁, h₂⟩ := self_gap_radius a ha
    refine Eq.trans ?_ h₁
    exact integral_congr_ae (h₂.mono fun t ht => ht.symm)
  have hm : (∫ t, s t * (f t - d) ∂ν) = 0 := by
    simp_rw [mul_sub]
    have hi : Integrable (fun t => s t * f t) ν := self_pair_integrable a ha (cs.mul hf)
    have hj : Integrable s ν := self_pair_integrable a ha cs
    rw [integral_sub hi (hj.mul_const d), integral_mul_const, hs]
    unfold d
    rw [mul_div_cancel₀ _ (by norm_num : (6 : ℝ) / 7 ≠ 0), sub_self]
  have hder (n : ℕ) : ContinuousOn
      (fun t => t ^ (2 * 0) * (1 - t ^ 2) ^ (n + 2) * D t ^ 2) (Icc (-1) 1) :=
    ((continuousOn_id.pow _).mul (cs.pow _)).mul (hD.pow 2)
  have h₁ := self_gap_height a ha 0 0 hf he (hder 0) (fun t ht _ => hd t ht) c
    (by simpa only [mul_zero, pow_zero, one_mul] using hc)
  have h₂ := self_gap_height a ha 0 1 hf he (hder 1) (fun t ht _ => hd t ht) d
    (by simpa only [mul_zero, pow_zero, pow_one, one_mul] using hm)
  norm_num only [mul_zero, pow_zero, pow_one, one_mul, Nat.cast_zero, Nat.cast_one] at h₁ h₂
  obtain ⟨hv, hw⟩ := self_gap_mean a ha hf c d
  unfold M r s ν
  constructor
  · linarith only [hv, h₁]
  · linarith only [hw, h₂]

/-- All of (AX6) with the same radius-weighted center. -/
theorem self_gap_even (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {B : ℝ} (hb : 6.3536 ≤ B) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let M := (∫ t, r t * f t ∂ν) / (75 * Real.pi / 256)
    8 * 0.988 * (∫ t, (f t - M) ^ 2 ∂ν) ≤ (∫ t, D t ^ 2 ∂ν) ∧
      11.856 * (∫ t, s t * (f t - M) ^ 2 ∂ν) ≤ (∫ t, s t * D t ^ 2 ∂ν) ∧
    (∫ t, (50.2 + 13.5 * s t) * (f t - M) ^ 2 ∂ν) ≤ (∫ t, (B + 1.14 * s t) * D t ^ 2 ∂ν) ∧
      63.7 * (∫ t, r t * (f t - M) ^ 2 ∂ν) ≤ ∫ t, (50.2 + 13.5 * s t) * (f t - M) ^ 2 ∂ν := by
  intro ν s r M
  obtain ⟨h₁, h₂⟩ := self_gap_even_mean a ha hf hD he hd
  exact ⟨h₁, h₂, self_gap_ax_six a ha (g := fun t => f t - M)
    (hf.sub continuousOn_const) hD hb h₁ h₂⟩

end HarmonicMap
