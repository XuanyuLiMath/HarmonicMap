module

public import HarmonicMap.Defs.SelfLI
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The two signed rows of the fixed source

III.6B.1 and III.6C.2 of `main.tex`. Only the trace and symmetric parts
of the constant matrix contribute. The odd powers of the radius
have a common factor in both columns of the trace.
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

private theorem li_columns (b v : 𝔽) (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    let U := selfLAU b v t
    let M := selfLAM b v t
    let G := selfLAG b v t
    U + (6 : ℝ) • M + (5 : ℝ) • G = selfLIHB t • b + selfLIHV t • v ∧
      U - G = selfLISB t • b + selfLISV t • v := by
  intro U M G
  have hr : Real.sqrt (1 - t ^ 2) ^ 3 = (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) := by
    rw [pow_succ, Real.sq_sqrt ht]
  constructor
  · dsimp only [U, selfLAU, selfLAUB, selfLAUV, M, selfLAM, selfOCFiveMB, selfOCFiveMV,
      G, selfLAG, selfPairDOne, selfPairP, selfLIHB, selfLIHV, selfLIWeight]
    rw [hr]
    module
  · dsimp only [U, selfLAU, selfLAUB, selfLAUV, G, selfLAG, selfPairDOne, selfPairP,
      selfLISB, selfLISV, selfLIWeight]
    module

/-- The fixed pairing in (EV4) expanded in the four target directions. -/
theorem self_li_rows (b v F : 𝔽) (h : ℝ) (S : 𝕄) (hs : Sᵀ = S)
    (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    selfLAZeroLow b v F t h S =
      -h / 6 * (selfLIHB t * ⟪b, F⟫ + selfLIHV t * ⟪v, F⟫) +
        (selfLISB t * ⟪toEuclideanLin S b, F⟫ + selfLISV t * ⟪toEuclideanLin S v, F⟫) /
          Real.sqrt 6 := by
  obtain ⟨hh, hS⟩ := li_columns b v t ht
  have hr (a : 𝔽) : ⟪a, toEuclideanLin S F⟫ = ⟪toEuclideanLin S a, F⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hs]
  rw [selfLAZeroLow, selfLAZeroRow, hh, hS, map_zero, LinearMap.zero_apply, inner_zero_right,
    add_zero]
  simp only [inner_add_left, real_inner_smul_left, hr, map_add, map_smul]

end HarmonicMap
