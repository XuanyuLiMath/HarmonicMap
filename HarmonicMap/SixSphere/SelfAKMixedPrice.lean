module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAKAverage
import HarmonicMap.SixSphere.SelfXOCauchy
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cost of the two mixed Frobenius pairings

III.5A.3 of `main.tex`. Bound each height integral by Cauchy–Schwarz
and then complete one square for the common remainder.
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_mixed_pair_sq (A B : 𝕄) :
    (A * Bᵀ).trace ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [self_ak_pair, self_ak_frobenius, self_ak_frobenius]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin 6 × Fin 6 => A p.1 p.2)
    (fun p => B p.1 p.2)
  simp only [Fintype.sum_prod_type] at hc
  exact hc

private theorem ak_mixed_pair (a : 𝔼) (ha : ‖a‖ = 1) (v : 𝕄)
    {f : ℝ → ℝ} {R : ℝ → 𝕄} (hf : ContinuousOn f (Icc (-1) 1))
    (hR : ContinuousOn R (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => f z * (v * (R z)ᵀ).trace
    Integrable F ρ ∧ |∫ z, F z ∂ρ| ≤
      Real.sqrt (∫ z, f z ^ 2 ∂ρ) * ‖v‖ * Real.sqrt (∫ z, ‖R z‖ ^ 2 ∂ρ) := by
  intro ρ F
  have hc : Continuous (fun p : 𝕄 × 𝕄 => (p.1 * p.2ᵀ).trace) :=
    (continuous_fst.matrix_mul continuous_snd.matrix_transpose).matrix_trace
  have cv : ContinuousOn (fun _ : ℝ => v) (Icc (-1) 1) := continuousOn_const
  have iF : Integrable F ρ :=
    self_pair_integrable a ha (hf.mul (hc.comp_continuousOn (cv.prodMk hR)))
  have ig : Integrable (fun z => f z ^ 2) ρ := self_pair_integrable a ha (hf.pow 2)
  have ir : Integrable (fun z => ‖R z‖ ^ 2) ρ := self_pair_integrable a ha (hR.norm.pow 2)
  have hs : (∫ z, F z ∂ρ) ^ 2 ≤
      (∫ z, f z ^ 2 ∂ρ) * ∫ z, ‖v‖ ^ 2 * ‖R z‖ ^ 2 ∂ρ := by
    refine self_xo_cauchy ig (ir.const_mul _) iF (ae_of_all _ fun z => ?_)
    refine ⟨sq_nonneg _, mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    unfold F
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (ak_mixed_pair_sq v (R z)) (sq_nonneg _)
  refine ⟨iF, ?_⟩
  have h₁ : 0 ≤ ∫ z, f z ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ z, ‖R z‖ ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  rw [integral_const_mul] at hs
  exact hs.trans_eq (by ring)

/-- The common remainder absorbs both mixed terms in (AK2). -/
theorem self_ak_mixed_price (a : 𝔼) (ha : ‖a‖ = 1) (v w : 𝕄)
    {f g : ℝ → ℝ} {R : ℝ → 𝕄} (hf : ContinuousOn f (Icc (-1) 1))
    (hg : ContinuousOn g (Icc (-1) 1)) (hR : ContinuousOn R (Icc (-1) 1))
    (hw : ‖w‖ ≤ (0.005 + 0.002 * 6.364 + 0.0025 * 54 * 0.021) * ‖v‖) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, f z ^ 2 ∂ρ) ≤ 5.6 → (∫ z, g z ^ 2 ∂ρ) ≤ 2.70 ^ 2 →
    let F := fun z => f z * (v * (R z)ᵀ).trace + g z * (w * (R z)ᵀ).trace
    Integrable F ρ ∧
      -(0.88 * ‖v‖ ^ 2 + 6.70 * (∫ z, ‖R z‖ ^ 2 ∂ρ)) ≤ 2 * (∫ z, F z ∂ρ) := by
  intro ρ h₁ h₂ F
  obtain ⟨if₁, bf⟩ := ak_mixed_pair a ha v hf hR
  obtain ⟨ig₁, bg⟩ := ak_mixed_pair a ha w hg hR
  refine ⟨if₁.add ig₁, ?_⟩
  unfold F
  rw [integral_add if₁ ig₁]
  let X := Real.sqrt (∫ z, ‖R z‖ ^ 2 ∂ρ)
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have hf' := (neg_le_abs _).trans (bf.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₁) (norm_nonneg v)) hx))
  have hg' : Real.sqrt (∫ z, g z ^ 2 ∂ρ) ≤ 2.7 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, h₂.trans (by norm_num)⟩
  have hgg := (neg_le_abs _).trans (bg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hg' hw (norm_nonneg _) (by norm_num)) hx))
  have hm := mul_le_mul_of_nonneg_right self_ak_average_mixed.1.le
    (mul_nonneg (norm_nonneg v) hx)
  have hc := self_ak_average_square ‖v‖ X
  have he : X ^ 2 = ∫ z, ‖R z‖ ^ 2 ∂ρ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [he] at hc
  linarith only [hf', hgg, hm, hc]

end HarmonicMap
