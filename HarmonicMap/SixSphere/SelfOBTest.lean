module

public import HarmonicMap.SixSphere.SelfOBNine
import Mathlib.Tactic.Ring

/-!
# The mixed term of the shifted symmetric square

III.7D.3 of `main.tex`. Test the two projected products
against the shifted diagonal. Use the symmetry of the test
before converting both products to coordinates.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- Evaluating the two projected products on a trace-free symmetric test. -/
theorem self_ob_test (b v x y : 𝔽) (D : 𝕄) (hs : Dᵀ = D) (hz : D.trace = 0) :
    let T := selfNTRead selfNTUnitR (fun R => selfNTDirect R b x + selfNTDirect R v y)
    (T * Dᵀ).trace = ⟪toEuclideanLin D b, x⟫ + ⟪toEuclideanLin D v, y⟫ := by
  intro T
  let F := fun (_ : ℝ) (q : 𝓦) => selfNTDirect q.2.1 b x + selfNTDirect q.2.1 v y
  have h : ∀ a c : 𝓦, ∀ r : ℝ, F 0 (a + r • c) = F 0 a + r * F 0 c := by
    intro a c r
    change selfNTDirect (a.2.1 + r • c.2.1) b x + selfNTDirect (a.2.1 + r • c.2.1) v y =
      (selfNTDirect a.2.1 b x + selfNTDirect a.2.1 v y) +
      r * (selfNTDirect c.2.1 b x + selfNTDirect c.2.1 v y)
    simp only [selfNTDirect,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, real_inner_smul_left]
    ring
  have e : T = selfMRSym F 0 := by
    ext i j
    exact (self_nt_read F 0 h i j).1
  have he := self_mr_eval F 0 h 0 D 0 hs hz (by simp)
  simp only [transpose_zero, trace_zero, add_zero, mul_zero, zero_add] at he
  rw [e]
  exact he.symm

/-- Expand the norm using the Frobenius inner product with the shifted cubic term. -/
theorem self_ob_square (D T : 𝕄) (t : ℝ) :
    ‖t • D + T‖ ^ 2 = t ^ 2 * ‖D‖ ^ 2 + 2 * t * (T * Dᵀ).trace + ‖T‖ ^ 2 := by
  simp only [self_ak_frobenius, self_ak_pair, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end HarmonicMap
