module

public import HarmonicMap.SixSphere.SelfNZExpand
public import HarmonicMap.SixSphere.SelfNZFive
public import HarmonicMap.SixSphere.SelfNYShift
public import HarmonicMap.SixSphere.SelfNYK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The remaining cost outside the first symmetric square

III.7D.2 of `main.tex`. Use (FI23) on the
fifth mode and tail. Keep the first square in its exact
form for the joint estimate in (FI24).
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The fifth cost, tail and positive contribution in the symmetric row of (FL3). -/
theorem self_nz_cost (a : 𝔼) (ha : ‖a‖ = 1) {G : ℝ → 𝕄}
    (hG : ∀ i j, ContinuousOn (fun z => G z i j) (Icc (-1) 1))
    {S : 𝕄} (hs : Sᵀ = S) (hz : S.trace = 0) (hp : 52 * ‖S‖ / 6.85 ≤ 1)
    {t u : ℝ} (ht : 0.05 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 5 * t)
    {b v : 𝔽} (hg : 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2 ≤ t)
    {R₃ R₅ N₅ : 𝕄} (h₅ : selfNWRow selfNWFive S b v R₅ N₅) (C : 𝕄) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := selfNYZ t
    let p := 52 * ‖S‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    selfNUResult ν (fun z => G z + (2 * u) • S) R₃ R₅ (selfNUQuad 7.7 7.9 2.2 ‖b‖ ‖v‖) →
    -(∑ i, ∑ j, selfMPResult ν 0.885 Z t (S i j) (C i j) (fun z => G z i j)) ≤
      ‖selfNYFirst t u R₃ R₅ S C‖ ^ 2 / (4 * selfNYQ 0.885 Z t) + selfNYPrice p g t := by
  intro ν Z p g h
  have ht₀ : 0 < t := by linarith only [ht]
  have hψ : 0.02963 ≤ selfMPFive := self_mq_constant.2.1.1.le
  have hψ' : selfMPFive ≤ 0.02970 := self_mq_constant.2.1.2.le
  have hf := self_nz_five hs hz hp h₅ (by linarith only [hψ]) hψ' hu hu' hg
  have hr := self_ny_sym_tail a ha hG S ht₀.le hu hu' (b := b) (v := v) h
  have h₀ := self_ny_gain_r hψ (self_mq_tail a ha).2.1.le ht₀.le S
  have hD : 47.25 + 11.68 * t + 0.70 * t ^ 2 ≤ selfNYD 0.885 Z t := self_ny_den t
  have hz' : 43.28 * t ≤ Z + 38.72 * t := by
    unfold Z selfNYZ
    linarith only [sq_nonneg t]
  rw [self_nz_expand a ha hG t u S C h]
  unfold selfNYPrice
  rw [← add_sub_assoc, ← add_assoc]
  refine sub_le_sub (add_le_add (add_le_add le_rfl ?_) ?_) h₀
  · exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hf 2)
      (by positivity) (mul_le_mul_of_nonneg_left hD (by norm_num))
  · exact div_le_div₀ (sq_nonneg _) hr (by positivity)
      (mul_le_mul_of_nonneg_left hz' (by norm_num))

end HarmonicMap
