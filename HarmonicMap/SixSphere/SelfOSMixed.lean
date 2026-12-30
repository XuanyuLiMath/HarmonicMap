module

public import HarmonicMap.SixSphere.SelfOSWeighted
public import HarmonicMap.SixSphere.SelfOSInputs
public import HarmonicMap.SixSphere.SelfOSBernstein
public import HarmonicMap.SixSphere.SelfOSDecompose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed terms with the projected symmetric entry

III.5F.4 of `main.tex`. The potential and its two
geometric corrections are centered separately. All three
estimates use one remainder and the same height law.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The three contributions to the mixed coefficient in (5F.3). -/
theorem self_os_mixed (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let e := fun t => 2 * (t / r t)
    let V := fun t => selfOSPotential (r t)
    let x := fun t : ℝ => t ^ 2 / 4
    let b := ∫ t, e t * f t ∂ν
    let R := fun t => f t - b * e t
    let X := ∫ t, R t ^ 2 ∂ν
    let C := 5.64 - 6.70 * p
    let B := 4.52 - 2.23 * p ^ 2
    let Q := fun t => (V t + C * r t - B * x t) * f t ^ 2
    let m := 0.53 + 0.172 * |C| + 0.0585 * B
    Integrable Q ν ∧
      (∫ t, e t ^ 2 * V t ∂ν) * b ^ 2 + C * (15 * Real.pi / 64) * b ^ 2 -
        3 * B / 28 * b ^ 2 - (2.44 + 1.06 + 1.13) * X -
        2 * m * |b| * Real.sqrt X ≤ ∫ t, Q t ∂ν := by
  intro ν r e V x b R X C B Q m
  obtain ⟨he, hz, he₂, hez, hz₂, er, ex⟩ := self_os_center a ha
  obtain ⟨ir, ho, -⟩ := self_os_decompose he hz (self_gap_mem a ha hf) he₂ hez hz₂
  obtain ⟨iV, iR, iX, i₁, i₂, i₃, -, h₁, h₂, h₃⟩ := self_os_inputs a ha
  have he' (t) : f t = b * e t + R t := by unfold R; ring
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cx : Continuous x := by unfold x; fun_prop
  have cv : Continuous V := by
    have c : Continuous selfOSPotential := by
      unfold selfOSPotential selfOSU selfOSU' selfOSM selfOSPhi selfOSB selfOSNu selfOSCB selfOSCV
      fun_prop
    exact c.comp cr
  have iv : Integrable (fun t => V t * f t ^ 2) ν :=
    self_pair_integrable a ha (cv.continuousOn.mul (hf.pow 2))
  have iu : Integrable (fun t => r t * f t ^ 2) ν :=
    self_pair_integrable a ha (cr.continuousOn.mul (hf.pow 2))
  have ix : Integrable (fun t => x t * f t ^ 2) ν :=
    self_pair_integrable a ha (cx.continuousOn.mul (hf.pow 2))
  have hB : 0 ≤ B := by
    unfold B
    linarith only [pow_le_pow_left₀ hp hp' 2]
  have hV : ∀ᵐ t ∂ν, -2.44 ≤ 1 * V t := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [one_mul]
    exact (self_os_lower (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr
      (sub_le_self _ (sq_nonneg t)))).le
  have hR : ∀ᵐ t ∂ν, -1.06 ≤ C * r t := by
    filter_upwards with t
    have hC : -1.06 ≤ C := by unfold C; linarith only [hp']
    have hr : r t ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg t))
    linarith only [mul_le_mul_of_nonneg_right hC (show 0 ≤ r t from Real.sqrt_nonneg _), hr]
  have hX : ∀ᵐ t ∂ν, -1.13 ≤ -B * x t := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    unfold x
    have hB' : B ≤ 4.52 := by unfold B; linarith only [sq_nonneg p]
    linarith only [mul_nonneg hB ht.le, hB']
  have h₁' := self_os_weighted he ir cv.aestronglyMeasurable
    (by norm_num : (0 : ℝ) ≤ 0.53) i₁ h₁ iV iv ho he' hV
  have h₂' := self_os_weighted he ir cr.aestronglyMeasurable
    (by norm_num : (0 : ℝ) ≤ 0.172) i₂ h₂ iR iu ho he' hR
  have h₃' := self_os_weighted he ir cx.aestronglyMeasurable
    (by norm_num : (0 : ℝ) ≤ 0.0585) i₃ h₃ iX ix ho he' hX
  have ie : Integrable (fun t => V t * f t ^ 2 + C * (r t * f t ^ 2)) ν :=
    iv.add (iu.const_mul C)
  have hQ : Q = fun t => V t * f t ^ 2 + C * (r t * f t ^ 2) - B * (x t * f t ^ 2) := by
    funext t
    unfold Q
    ring
  rw [hQ]
  refine ⟨ie.sub (ix.const_mul B), ?_⟩
  rw [integral_sub ie (ix.const_mul _), integral_add iv (iu.const_mul _),
    integral_const_mul, integral_const_mul]
  simp only [abs_neg, abs_of_nonneg hB] at h₃'
  simp only [abs_one] at h₁'
  unfold m
  linarith only [h₁', h₂', h₃', congrArg (fun u => C * u * b ^ 2) er,
    congrArg (fun u => B * u * b ^ 2) ex]

end HarmonicMap
