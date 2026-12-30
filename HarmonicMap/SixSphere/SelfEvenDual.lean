module

public import HarmonicMap.SixSphere.SelfEvenRadius
import HarmonicMap.Analysis.IntegralCauchySchwarz
import Mathlib.Tactic.Ring

/-!
# Dual estimate for a profile with two vanishing moments

III.2D.2, `main.tex` lines 11640–11654. Subtract any affine function of
squared height before pairing with the residual. Cauchy–Schwarz then
uses reciprocal radius on the test and radius on the residual.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Each affine correction gives an upper bound for the squared pairing.
Only the radius times the residual needs to be square integrable. -/
theorem self_even_dual (a : 𝔼) (ha : ‖a‖ = 1) {g h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) (c d : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    MemLp (fun t => r t * g t) 2 ν →
      (∫ t, g t ∂ν) = 0 → (∫ t, q t * g t ∂ν) = 0 →
      (∫ t, h t * g t ∂ν) ^ 2 ≤
        (∫ t, (h t - c - d * t ^ 2) ^ 2 / s t ∂ν) * (∫ t, s t * g t ^ 2 ∂ν) := by
  intro ν s r q hg h₀ hq
  let y := fun t => (r t)⁻¹
  let p := fun t => h t - c - d * t ^ 2
  have cp : ContinuousOn p (Icc (-1) 1) :=
    (hh.sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.pow 2))
  obtain ⟨_, hy, _, _, _, _, hs⟩ := self_even_radius a ha
  have hr : ∀ᵐ t ∂ν, r t ^ 2 = s t ∧ r t * y t = 1 := hs
  have ht : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [hr] with t htr
    exact abs_le.mp ((sq_le_one_iff_abs_le_one t).mp
      (sub_nonneg.mp (htr.1 ▸ sq_nonneg (r t) : 0 ≤ s t)))
  have ig : Integrable g ν := by
    refine (hg.integrable_mul hy).congr ?_
    filter_upwards [hr] with t htr
    change r t * g t * y t = g t
    rw [mul_right_comm, htr.2, one_mul]
  have itest {v : ℝ → ℝ} (hv : ContinuousOn v (Icc (-1) 1)) :
      Integrable (fun t => v t * g t) ν := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    exact ig.bdd_mul (self_pair_integrable a ha hv).aestronglyMeasurable
      (ht.mono fun t h => hC t h)
  have iq := itest (v := q) ((continuousOn_id.pow 2).sub continuousOn_const)
  have he : (∫ t, p t * g t ∂ν) = ∫ t, h t * g t ∂ν := by
    have e (t : ℝ) : p t * g t = h t * g t - (c + d / 7) * g t - d * (q t * g t) := by
      unfold p q
      ring
    simp_rw [e]
    rw [integral_sub (f := fun t => h t * g t - (c + d / 7) * g t)
      ((itest hh).sub (ig.const_mul _)) (iq.const_mul d),
      integral_sub (itest hh) (ig.const_mul _), integral_const_mul, integral_const_mul,
      h₀, hq, mul_zero, mul_zero, sub_zero, sub_zero]
  have hp : MemLp (fun t => p t * y t) 2 ν := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
    refine MemLp.of_le_mul (c := C) hy
      ((self_pair_integrable a ha cp).aestronglyMeasurable.mul hy.aestronglyMeasurable) ?_
    filter_upwards [ht] with t h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC t h) (norm_nonneg _)
  have hpair : (∫ t, p t * y t * (r t * g t) ∂ν) = ∫ t, p t * g t ∂ν := by
    apply integral_congr_ae
    filter_upwards [hr] with t htr
    rw [mul_assoc, ← mul_assoc (y t), mul_comm (y t), htr.2, one_mul]
  have hleft : (∫ t, (p t * y t) ^ 2 ∂ν) = ∫ t, p t ^ 2 / s t ∂ν := by
    apply integral_congr_ae
    filter_upwards [hr] with t htr
    unfold y
    rw [mul_pow, inv_pow, htr.1, div_eq_mul_inv]
  have hright : (∫ t, (r t * g t) ^ 2 ∂ν) = ∫ t, s t * g t ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hr] with t htr
    rw [mul_pow, htr.1]
  have hi : Integrable (fun t => p t * y t * (r t * g t)) ν := hp.integrable_mul hg
  have hcs := sq_integral_le_of_sq_le hi hp.integrable_sq hg.integrable_sq
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow _ _ 2).le)
  rw [hpair, he, hleft, hright] at hcs
  exact hcs

end HarmonicMap
