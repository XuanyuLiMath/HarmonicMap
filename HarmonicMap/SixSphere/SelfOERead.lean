module

public import HarmonicMap.Defs.SelfOE
public import HarmonicMap.SixSphere.SelfNTUnits
import Mathlib.Tactic.Ring

/-!
# Two ordered products and the multiple of the mean

III.7D.3 of `main.tex`. Combine the third and fifth
tables on an arbitrary projected unit. The direct mixed
term belongs to the product whose first input is b.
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

/-- Combine both signed tables before including the constant corrections. -/
theorem self_oe_read (S : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (b v : 𝔽) (k : ℝ)
    (a c : 𝓡) (f h : 𝓒) (w z : 𝓡) :
    let R := selfNTRead selfNTUnitR (selfNTSym S b v a f w)
    let P := selfNTRead selfNTUnitR (selfNTSym S b v c h z)
    let W := selfOBWeight k ‖b‖ ‖v‖ ⟪b, v⟫ w z
    let x := selfOEB S b v k a c f h
    let y := selfOEV S b v k a c f h
    R + k • P = W • S + selfOEProduct b v x y := by
  intro R P W x y
  ext i j
  let T := selfNTUnitR i j
  have ht : Tᵀ = T := (self_nt_shape i j).1
  have he : (T * Sᵀ).trace = S i j := by
    rw [← trace_transpose, transpose_mul, transpose_transpose]
    exact (self_nt_entry S 0 hs hz (by simp) i j).1
  have h₁ : ⟪b, toEuclideanLin T v⟫ = ⟪toEuclideanLin T b, v⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, ht]
  change selfNTSym S b v a f w T + k * selfNTSym S b v c h z T =
    W * S i j + (selfNTDirect T b x + selfNTDirect T v y)
  simp only [selfNTSym, selfNTLow, selfNTBlock, selfNTShift, selfNTDirect, he, h₁,
    real_inner_comm b (toEuclideanLin T b), real_inner_comm v (toEuclideanLin T v),
    x, y, selfOEB, selfOEV, inner_add_right, real_inner_smul_right, W, selfOBWeight]
  ring

end HarmonicMap
