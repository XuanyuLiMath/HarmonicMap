module

public import HarmonicMap.Defs.SelfLB
public import Mathlib.Analysis.Matrix.Normed
import HarmonicMap.SixSphere.SelfLAProductLinear
import HarmonicMap.SixSphere.SelfWGLinear

/-!
# Fixed tests for the angular products

III.6A.5, (EC5) of `main.tex`. Pair the raised, tangential and lowered
products against a fixed degree-two field. The remaining test uses
the normalized linear coordinate of an arbitrary vector.
-/

open MeasureTheory Finset
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lb_scalar_test (y : 𝓛) :
    ∃ P : 𝓛 →L[ℝ] ℝ, ∀ x, P x = ⟪x, y⟫ :=
  ⟨innerSL ℝ y, fun x => real_inner_comm x y⟩

private theorem lb_array_test (y : 𝓑) :
    ∃ P : 𝓑 →L[ℝ] ℝ, ∀ x, P x = ∑ k, ⟪x k, y k⟫ := by
  let T : Fin 6 → 𝓑 →L[ℝ] ℝ := fun k =>
    (innerSL ℝ (y k)).comp (ContinuousLinearMap.proj k)
  refine ⟨∑ k, T k, fun x => ?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact sum_congr rfl fun k _ => real_inner_comm (x k) (y k)

private theorem lb_vector_test (y : 𝓑) :
    ∃ Y : 𝔽 →L[ℝ] ℝ, ∀ a, Y a = selfLBY a y := by
  have ha (a b : 𝔽) : selfLALinear (a + b) = selfLALinear a + selfLALinear b := by
    simpa only [selfLALinear, one_smul] using self_wg_linear_add a b 1 1
  have hs (c : ℝ) (a : 𝔽) : selfLALinear (c • a) = c • selfLALinear a := by
    simpa only [selfLALinear, zero_smul, add_zero] using self_wg_linear_add a a c 0
  let L : 𝔽 →L[ℝ] 𝓛 := LinearMap.toContinuousLinearMap
    { toFun := selfLALinear, map_add' := ha, map_smul' := hs }
  obtain ⟨P, hp⟩ := lb_scalar_test (selfLBLower y)
  exact ⟨P.comp (Real.sqrt 6 • L), fun a => hp (Real.sqrt 6 • selfLALinear a)⟩

private theorem lb_pair_maps {D E U V : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a l : D → E → V} {b x : D → E → U} {p q : V → ℝ} {r : U → ℝ} {z : E → ℝ}
    (h : ∃ (A : D →L[ℝ] E →L[ℝ] V) (B : D →L[ℝ] E →L[ℝ] U)
      (L : D →L[ℝ] E →L[ℝ] V) (X : D →L[ℝ] E →L[ℝ] U),
      (∀ M w, A M w = a M w) ∧ (∀ M w, B M w = b M w) ∧
      (∀ M w, L M w = l M w) ∧ (∀ M w, X M w = x M w))
    (hp : ∃ P : V →L[ℝ] ℝ, ∀ u, P u = p u) (hr : ∃ R : U →L[ℝ] ℝ, ∀ u, R u = r u)
    (hq : ∃ Q : V →L[ℝ] ℝ, ∀ u, Q u = q u) (hz : ∃ Y : E →L[ℝ] ℝ, ∀ w, Y w = z w) :
    ∃ (A B L : D →L[ℝ] E →L[ℝ] ℝ) (Y : E →L[ℝ] ℝ),
      (∀ M w, A M w = p (a M w)) ∧ (∀ M w, B M w = r (b M w)) ∧
      (∀ M w, L M w = q (l M w)) ∧ (∀ w, Y w = z w) := by
  obtain ⟨A, B, L, _, ha, hb, hl, _⟩ := h
  obtain ⟨P, hP⟩ := hp
  obtain ⟨Q, hQ⟩ := hq
  obtain ⟨R, hR⟩ := hr
  obtain ⟨Y, hY⟩ := hz
  refine ⟨(ContinuousLinearMap.compL ℝ E V ℝ P).comp A,
    (ContinuousLinearMap.compL ℝ E U ℝ R).comp B,
    (ContinuousLinearMap.compL ℝ E V ℝ Q).comp L, Y, ?_, ?_, ?_, hY⟩
  · exact fun M w => (hP (A M w)).trans (congrArg p (ha M w))
  · exact fun M w => (hR (B M w)).trans (congrArg r (hb M w))
  · exact fun M w => (hQ (L M w)).trans (congrArg q (hl M w))

/-- Testing the four angular components against a fixed field gives continuous maps. -/
theorem self_lb_maps (y : 𝓑) :
    ∃ (A B L : 𝕄 →L[ℝ] 𝔽 →L[ℝ] ℝ) (Y : 𝔽 →L[ℝ] ℝ),
      (∀ M a, A M a = selfLBA M a y) ∧ (∀ M a, B M a = selfLBB M a y) ∧
      (∀ M a, L M a = selfLBL M a y) ∧ (∀ a, Y a = selfLBY a y) :=
  lb_pair_maps (D := 𝕄) (E := 𝔽) (U := 𝓑) (V := 𝓛)
    (a := selfLARaise) (b := selfLATangent) (l := selfLALower) (x := selfLAProduct)
    (p := fun u => ⟪u, selfLBUpper y⟫) (r := fun u => ∑ k, ⟪u k, y k⟫)
    (q := fun u => ⟪u, selfLBLower y⟫) (z := fun w => selfLBY w y)
    self_la_product_linear (lb_scalar_test (selfLBUpper y)) (lb_array_test y)
    (lb_scalar_test (selfLBLower y)) (lb_vector_test y)

end HarmonicMap
