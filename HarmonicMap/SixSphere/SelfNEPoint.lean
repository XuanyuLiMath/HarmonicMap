module

public import HarmonicMap.Defs.SelfNE
public import HarmonicMap.SixSphere.SelfLIRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The two fixed integrands in the radius

III.7B.3 of `main.tex`. The strong mean entering the low pairing
is v minus one fifth of b.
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

/-- The fixed trace, symmetric and pure contributions in (EV10). -/
theorem self_ne_point (b v : 𝔽) (S : 𝕄) (hs : Sᵀ = S) (h t : ℝ)
    (ht : 0 ≤ 1 - t ^ 2) :
    let X := ‖b‖ ^ 2
    let V := ‖v‖ ^ 2
    let Y := ⟪b, v⟫
    let B := ⟪b, toEuclideanLin S b⟫
    let Z := ⟪b, toEuclideanLin S v⟫
    let W := ⟪v, toEuclideanLin S v⟫
    let r := Real.sqrt (1 - t ^ 2)
    selfLAZeroLow b v (selfLCMean b v t) t h S =
      h * selfNEH X Y V r + selfNES B Z W r / Real.sqrt 6 ∧
    selfLCCost b v t = selfNEC X Y V r := by
  intro X V Y B Z W r
  have hr : 1 - r ^ 2 = t ^ 2 := by
    rw [show r ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht]
    ring
  have h₁ : ⟪toEuclideanLin S b, v⟫ = Z := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hs]
  have h₂ : ⟪toEuclideanLin S v, b⟫ = Z := real_inner_comm _ _
  have h₃ : ⟪toEuclideanLin S b, b⟫ = B := real_inner_comm _ _
  have h₄ : ⟪toEuclideanLin S v, v⟫ = W := real_inner_comm _ _
  constructor
  · rw [self_li_rows b v _ h S hs t ht]
    dsimp only [selfLCMean]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      h₁, h₂, h₃, h₄, real_inner_comm b v]
    dsimp only [selfNEH, selfNES, selfLIHB, selfLIHV, selfLISB, selfLISV, selfLIWeight]
    rw [hr]
    dsimp only [r, X, Y, V]
    ring
  · dsimp only [selfLCCost, selfLCMean, selfNEC]
    rw [hr, norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    dsimp only [X, Y, V]
    ring

end HarmonicMap
