module

public import HarmonicMap.SixSphere.SelfLACoordinates
public import HarmonicMap.SixSphere.SelfLARaisePair
public import HarmonicMap.SixSphere.SelfLAProductSplit
public import HarmonicMap.SixSphere.SelfAKFirst
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The three polarized products (EV8)

III.6A.3 of `main.tex`. Use orthogonality to extract the tangential
inner products. The skew field has no raising component.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem la_lower_pair (p q : ℝ) (x y : 𝔽) :
    ⟪(p / Real.sqrt 5) • selfLALinear x, (q / Real.sqrt 5) • selfLALinear y⟫ =
      p * q * ⟪x, y⟫ / 30 := by
  rw [real_inner_smul_left, real_inner_smul_right, self_la_linear_pair, ← mul_assoc,
    div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  ring

/-- The two products of trace-free symmetric matrices in (EV8). -/
theorem self_la_ev_symmetric (M R : 𝕄) (hm : Mᵀ = M) (ht : M.trace = 0)
    (hr : Rᵀ = R) (hu : R.trace = 0) (a b : 𝔽) :
    let P := (M * Rᵀ).trace * ⟪a, b⟫
    let Q := ⟪toEuclideanLin M b, toEuclideanLin R a⟫
    let U := ⟪toEuclideanLin M a, toEuclideanLin R b⟫
    ⟪selfLARaise M a, selfLARaise R b⟫ = P / 12 + Q / 6 - U / 24 ∧
      (∑ k, ⟪selfLATangent M a k, selfLATangent R b k⟫) = P / 24 - Q / 24 - U / 120 := by
  intro P Q U
  obtain ⟨he, hl⟩ := self_la_symmetric M hm ht a
  obtain ⟨hf, hk⟩ := self_la_symmetric R hr hu b
  have h : ⟪selfLARaise M a, selfLARaise R b⟫ = P / 12 + Q / 6 - U / 24 := by
    rw [he, hf]
    exact self_la_cubic_pair M R hm ht hr hu a b
  refine ⟨h, ?_⟩
  rw [self_la_product_split, self_la_product_pair, h, hl, hk,
    show 1 / (2 * Real.sqrt 5) = 1 / 2 / Real.sqrt 5 by ring,
    la_lower_pair]
  unfold P Q U
  ring

/-- Pair the symmetric and skew tangential components, including the mixed sign. -/
theorem self_la_ev_skew (M N : 𝕄) (hm : Mᵀ = M) (ht : M.trace = 0)
    (hn : Nᵀ = -N) (a b : 𝔽) :
    (∑ k, ⟪selfLATangent M a k, selfLATangent N b k⟫) =
      ⟪toEuclideanLin M b, toEuclideanLin N a⟫ / 8 -
        ⟪toEuclideanLin M a, toEuclideanLin N b⟫ / 40 := by
  obtain ⟨he, hl⟩ := self_la_skew N hn b
  have h : (M * Nᵀ).trace = 0 := by
    rw [hn, mul_neg, trace_neg, trace_mul_comm, self_ak_skew_trace M N hm hn, neg_zero]
  rw [self_la_product_split, self_la_product_pair, he, inner_zero_right, h, hl,
    (self_la_symmetric M hm ht a).2,
    show 1 / (2 * Real.sqrt 5) = 1 / 2 / Real.sqrt 5 by ring, la_lower_pair]
  ring

/-- The skew contribution, polarized to include different directions. -/
theorem self_la_ev_double_skew (M N : 𝕄) (hm : Mᵀ = -M) (hn : Nᵀ = -N) (a b : 𝔽) :
    (∑ k, ⟪selfLATangent M a k, selfLATangent N b k⟫) =
      (M * Nᵀ).trace * ⟪a, b⟫ / 8 + ⟪toEuclideanLin M b, toEuclideanLin N a⟫ / 8 -
        3 * ⟪toEuclideanLin M a, toEuclideanLin N b⟫ / 40 := by
  obtain ⟨he, hl⟩ := self_la_skew N hn b
  rw [self_la_product_split, self_la_product_pair, he, inner_zero_right, hl,
    (self_la_skew M hm a).2, la_lower_pair]
  ring

end HarmonicMap
