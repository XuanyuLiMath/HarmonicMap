module

public import HarmonicMap.SixSphere.SelfNBMap
public import HarmonicMap.SixSphere.SelfLRTail

/-!
# Fixed cost under a family of column maps

III.7B.3 of `main.tex`. A single pointwise estimate controls
both signed low numerators, the fourth mode and the entire tail.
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

/-- Apply the bound on a column to the whole vector before taking its norm. -/
theorem self_nb_family {ι : Type*} [Fintype ι]
    (a : 𝔼) (ha : ‖a‖ = 1) (L : ι → 𝔽 →L[ℝ] 𝓛)
    {x : ℝ → 𝔽} (hx : ContinuousOn x (Icc (-1) 1))
    {A P Z D r C : ℝ} (hz : 0 ≤ Z) (hA : 0 ≤ A - P ^ 2 / Z)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (h : ∀ b, (∑ i, ‖L i b‖ ^ 2) ≤ C * ‖b‖ ^ 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∑ i, selfLRFixed ν A P Z D r (fun t => L i (x t))) ≤
      C * selfLRFixed ν A P Z D r x := by
  intro ν
  have h₁ (i : ι) (j : ℕ) :
      selfLLCoeff ν (fun t => L i (x t)) j = L i (selfLLCoeff ν x j) :=
    (self_nb_map a ha hx (L i)).1 j
  have h₂ (i : ι) (t : ℝ) :
      selfLRTail ν (fun u => L i (x u)) t = L i (selfLRTail ν x t) :=
    (self_nb_map a ha hx (L i)).2.1 t
  have h₃ (i : ι) : L i (selfLLCoeff ν x 0) - (P / Z) • L i (selfLLCoeff ν x 2) =
      L i (selfLLCoeff ν x 0 - (P / Z) • selfLLCoeff ν x 2) := by rw [map_sub, map_smul]
  simp only [selfLRFixed, selfLRLow, h₁, h₂, h₃, Finset.sum_add_distrib,
    ← Finset.sum_div, mul_add, ← mul_div_assoc]
  refine add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right (h _) hz)
    (div_le_div_of_nonneg_right (h _) hA)) (div_le_div_of_nonneg_right (h _) hD))
      (div_le_div_of_nonneg_right ?_ hr)
  have ht := self_lr_tail_continuous ν hx
  have hi (i : ι) : Integrable (fun t => ‖L i (selfLRTail ν x t)‖ ^ 2) ν :=
    self_pair_integrable a ha (((L i).continuous.comp_continuousOn ht).norm.pow 2)
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ fun i _ => hi i)
    ((self_pair_integrable a ha (ht.norm.pow 2)).const_mul C) fun t => h _

end HarmonicMap
