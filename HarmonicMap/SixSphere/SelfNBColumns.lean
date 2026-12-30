module

public import HarmonicMap.SixSphere.SelfNBFamily
public import HarmonicMap.SixSphere.SelfLAProductLinear
public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.SixSphere.SelfLAProductPair
public import HarmonicMap.SixSphere.SelfLURaise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Angular factors in the fixed inverse

III.7B.3 of `main.tex`. The scalar lowering row is isometric.
The other two rows use the sharp contraction factors in (EV8).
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

/-- The lowering column does not increase the cost of its vector input. -/
theorem self_nb_line (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → 𝔽}
    (hx : ContinuousOn x (Icc (-1) 1)) {A P Z D : ℝ}
    (hz : 0 ≤ Z) (hA : 0 ≤ A - P ^ 2 / Z) (hD : 0 ≤ D) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLRFixed ν A P Z D 2 (fun t => selfLSLine (x t)) ≤
      selfLRFixed ν A P Z D 2 x := by
  intro ν
  obtain ⟨L, hl⟩ := self_ls_line
  have h (b : 𝔽) : ‖L b‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [hl, selfLSLine, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq, self_la_linear_pair,
      real_inner_self_eq_norm_sq]
    ring
  have hc (b : 𝔽) : (∑ _ : Unit, ‖L b‖ ^ 2) ≤ 1 * ‖b‖ ^ 2 := by simp [h]
  simpa only [Fintype.sum_unique, hl, one_mul] using
    self_nb_family a ha (fun _ : Unit => L) hx hz hA hD (by norm_num : (0 : ℝ) ≤ 2) hc

/-- The whole raising numerator can be priced after applying the factor .00326 p². -/
theorem self_nb_raise (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → 𝔽}
    (hx : ContinuousOn x (Icc (-1) 1)) {A P Z D : ℝ}
    (hz : 0 ≤ Z) (hA : 0 ≤ A - P ^ 2 / Z) (hD : 0 ≤ D)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    selfLRFixed ν A P Z D 2 (fun t => selfLARaise S (x t)) ≤
      0.00326 * p ^ 2 * selfLRFixed ν A P Z D 2 x := by
  intro ν p
  obtain ⟨R, -, -, -, hR, -, -⟩ := self_la_product_linear
  have hc (b : 𝔽) : (∑ _ : Unit, ‖R S b‖ ^ 2) ≤ 0.00326 * p ^ 2 * ‖b‖ ^ 2 := by
    rw [Fintype.sum_unique, hR]
    refine (self_lu_raise S hs ht b).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [show p = 1040 / 137 * ‖S‖ by dsimp only [p]; ring]
    linarith only [sq_nonneg ‖S‖]
  simpa only [Fintype.sum_unique, hR] using
    self_nb_family a ha (fun _ : Unit => R S) hx hz hA hD (by norm_num : (0 : ℝ) ≤ 2) hc
/-- The sum of all tangential component costs uses the single factor .000724 p². -/
theorem self_nb_tangent (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → 𝔽}
    (hx : ContinuousOn x (Icc (-1) 1)) {A P Z D : ℝ}
    (hz : 0 ≤ Z) (hA : 0 ≤ A - P ^ 2 / Z) (hD : 0 ≤ D)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    (∑ i, selfLRFixed ν A P Z D 8 (fun t => selfLATangent S (x t) i)) ≤
      0.000724 * p ^ 2 * selfLRFixed ν A P Z D 8 x := by
  intro ν p
  obtain ⟨-, B, -, -, -, hB, -⟩ := self_la_product_linear
  let L := fun i => (ContinuousLinearMap.proj i : 𝓑 →L[ℝ] 𝓛).comp (B S)
  have hl (i : Fin 6) (b : 𝔽) : L i b = selfLATangent S b i :=
    congrFun (hB S b) i
  have hc (b : 𝔽) : (∑ i, ‖L i b‖ ^ 2) ≤ 0.000724 * p ^ 2 * ‖b‖ ^ 2 := by
    simp_rw [hl]
    rw [(self_la_ec S 0 hs ht (by simp) b).2.1,
      show p = 1040 / 137 * ‖S‖ by dsimp only [p]; ring]
    linarith only [sq_nonneg ‖toEuclideanLin S b‖, mul_nonneg (sq_nonneg ‖S‖) (sq_nonneg ‖b‖)]
  simpa only [hl] using self_nb_family a ha L hx hz hA hD (by norm_num : (0 : ℝ) ≤ 8) hc

end HarmonicMap
