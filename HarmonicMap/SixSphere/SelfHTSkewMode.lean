module

public import HarmonicMap.SixSphere.SelfModeFormIntegral
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.SixSphere.SelfHTSymmetric
import HarmonicMap.SixSphere.SelfXOCauchy
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Positivity

/-!
# The skew derivative coupling in (HT4)

III.5B.3 of `main.tex`, lines 16829–16840. Realize the arrays by
angular fields, apply the skew bound pointwise, and use Cauchy
with the two squared angular norms.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- Realize six angular components as a vector field with the same total squared norm. -/
theorem self_ht_field (b : Fin 6 → 𝓛) :
    ∃ B : 𝔽 → 𝔽, (∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) ∧
      MemLp (fun η : 𝕋 => B η) 2 σ ∧
      (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) = ∑ k, ‖b k‖ ^ 2 := by
  let U : 𝕋 → 𝔽 := fun η => WithLp.toLp 2 (fun k => b k η)
  let B := Function.extend (Subtype.val : 𝕋 → 𝔽) U 0
  have he (η : 𝕋) : B η = U η := Subtype.val_injective.extend_apply U 0 η
  refine ⟨B, fun k => Filter.Eventually.of_forall (fun η => ?_), ?_, ?_⟩
  · exact congrArg (fun x : 𝔽 => x k) (he η).symm
  · simp_rw [he]
    exact memLp_piLp_iff.mpr fun k => Lp.memLp (b k)
  · simp_rw [he, EuclideanSpace.real_norm_sq_eq]
    change (∫ η : 𝕋, ∑ k, b k η ^ 2 ∂σ) = _
    rw [integral_finsetSum _ fun k _ => (Lp.memLp (b k)).integrable_sq]
    refine sum_congr rfl fun k _ => ?_
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl
      Filter.EventuallyEq.rfl]
    simp only [sq]

/-- The radial component of a square-integrable angular field is square-integrable. -/
theorem self_ht_contract_mem {B : 𝕋 → 𝔽} (hb : MemLp B 2 σ) :
    MemLp (fun η : 𝕋 => (⟪(η : 𝔽), B η⟫ : ℝ)) 2 σ := by
  refine hb.norm.mono' (continuous_subtype_val.aestronglyMeasurable.inner
    hb.aestronglyMeasurable) (ae_of_all _ fun η => ?_)
  exact (norm_inner_le_norm (𝕜 := ℝ) (η : 𝔽) (B η)).trans_eq
    (by rw [mem_sphere_zero_iff_norm.mp η.2, one_mul])

private theorem ht_skew_bound (d : 𝔽) {B C : 𝕋 → 𝔽}
    (hb : MemLp B 2 σ) (hc : MemLp C 2 σ) :
    |(∫ η : 𝕋, ⟪(η : 𝔽), C η⟫ * ⟪B η, d⟫ ∂σ) -
      (∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * ⟪C η, d⟫ ∂σ)| ≤
      ‖d‖ * Real.sqrt (∫ η, ‖B η‖ ^ 2 ∂σ) * Real.sqrt (∫ η, ‖C η‖ ^ 2 ∂σ) := by
  have i₁ : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), C η⟫ * ⟪B η, d⟫) σ :=
    (self_ht_contract_mem hc).integrable_mul (hb.inner_const (𝕜 := ℝ) d)
  have i₂ : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), B η⟫ * ⟪C η, d⟫) σ :=
    (self_ht_contract_mem hb).integrable_mul (hc.inner_const (𝕜 := ℝ) d)
  have h₁ : 0 ≤ ∫ η, ‖B η‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ η, ‖C η‖ ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, ← integral_sub i₁ i₂, mul_pow, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂,
    ← integral_const_mul (‖d‖ ^ 2)]
  refine self_xo_cauchy (hb.norm.integrable_sq.const_mul (‖d‖ ^ 2)) hc.norm.integrable_sq
    (i₁.sub' i₂) (ae_of_all _ fun η => ?_)
  refine ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), sq_nonneg _, ?_⟩
  have h := self_ht_skew (η : 𝔽) d (C η) (B η) (mem_sphere_zero_iff_norm.mp η.2)
  rw [real_inner_comm (B η) d, real_inner_comm (C η) d, mul_comm ⟪B η, d⟫,
    mul_right_comm ‖d‖] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, mul_pow] at hs
  exact hs

/-- The angular skew interaction has norm at most one per unit direction. -/
theorem self_ht_skew_mode (d : 𝔽) (b c : Fin 6 → 𝓛) :
    |selfModeInteraction 0 (-d) d b c| ≤
      ‖d‖ * Real.sqrt (∑ k, ‖b k‖ ^ 2) * Real.sqrt (∑ k, ‖c k‖ ^ 2) := by
  obtain ⟨B, hb, mB, eB⟩ := self_ht_field b
  obtain ⟨C, hc, mC, eC⟩ := self_ht_field c
  rw [self_mode_form_integral hb hc, ← eB, ← eC]
  simp only [inner_zero_right, zero_mul, integral_zero, zero_add, inner_neg_right, mul_neg,
    integral_neg, neg_add_eq_sub]
  exact ht_skew_bound d mB mC

end HarmonicMap
