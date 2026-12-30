module

public import HarmonicMap.SixSphere.SelfPairIntegral
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The degree-two pairing in (HB)

III.5D.1 of `main.tex`. For the pairing in (4G.1), place the height
factor on the odd field before completing the square.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem hb_pair_point {δ : ℝ} (hd : |δ| ≤ 2.13) (t : ℝ) (u v : 𝓛) :
    |2 * δ * t * ⟪u, v⟫| ≤ 10.81 * (t ^ 2 * ‖u‖ ^ 2) + 0.42 * ‖v‖ ^ 2 := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg _)).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sq_abs t]
  have h := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (abs_nonneg t) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
  linarith only [h, sq_nonneg (2.13 * |t| * ‖u‖ - 0.42 * ‖v‖), sq_nonneg (|t| * ‖u‖)]

/-- In angular degree two the mixed term costs 10.81 times the weighted odd mass
and 0.42 times the even mass. -/
theorem self_hb_pair (a : 𝔼) (ha : ‖a‖ = 1) {B X : ℝ → Fin 6 → 𝓛}
    (cb : ContinuousOn B (Icc (-1) 1)) (cx : ContinuousOn X (Icc (-1) 1))
    {δ : ℝ} (hd : |δ| ≤ 2.13) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun t => ∑ i, ⟪B t i, X t i⟫
    let U := fun t => t ^ 2 * ∑ i, ‖B t i‖ ^ 2
    let V := fun t => ∑ i, ‖X t i‖ ^ 2
    Integrable U ν ∧ Integrable V ν ∧ |∫ t, 2 * δ * t * J t ∂ν| ≤
      10.81 * (∫ t, U t ∂ν) + 0.42 * (∫ t, V t ∂ν) := by
  intro ν J U V
  have iU : Integrable U ν := self_pair_integrable a ha
    ((continuousOn_id.pow 2).mul (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_pi.mp cb i).norm.pow 2))
  have iV : Integrable V ν := self_pair_integrable a ha
    (continuousOn_finsetSum _ fun i _ => (continuousOn_pi.mp cx i).norm.pow 2)
  have cj : ContinuousOn J (Icc (-1) 1) := continuousOn_finsetSum _ fun i _ =>
    (continuousOn_pi.mp cb i).inner (continuousOn_pi.mp cx i)
  have iJ : Integrable (fun t => 2 * δ * t * J t) ν :=
    self_pair_integrable a ha ((continuousOn_const.mul continuousOn_id).mul cj)
  refine ⟨iU, iV, ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iU.const_mul _) (iV.const_mul _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono iJ.abs ((iU.const_mul _).add (iV.const_mul _)) fun t => ?_)
  change |2 * δ * t * J t| ≤ 10.81 * U t + 0.42 * V t
  simp only [J, U, V, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hb_pair_point hd t (B t i) (X t i))

end HarmonicMap
