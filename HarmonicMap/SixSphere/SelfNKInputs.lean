module

public import HarmonicMap.Defs.SelfNI
public import HarmonicMap.SixSphere.SelfNKDual
import Mathlib.Tactic.Module

/-!
# Two inputs in each of the six rows

III.7B.5 of `main.tex`. Use the same coefficient pairs for both
terms in the formula for the varying source.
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

/-- The ordinary term of the six product rows on b and v. -/
theorem self_nk_values (S : 𝕄) (h : ℝ) (T N : 𝕄) (b v Y J K : 𝔽) (t : ℝ) :
    let F := fun p : ℝ → ℝ → ℝ → ℝ × ℝ => (p 1 0 t).1 • b + (p 0 1 t).1 • v
    let U := selfLAU b v t
    let M := selfLAM b v t
    let H := selfLAHDual b v t
    let A := selfLDADual b v t
    let c := selfLCNu t
    selfNIEval S h T N (U + H) ((1 + c) • U + (12 : ℝ) • M + (7 : ℝ) • H + A)
      (U - H + (c / 45) • (U + (20 : ℝ) • M) + (1 / 5 : ℝ) • A)
      (U - (3 : ℝ) • M + (2 : ℝ) • H - (c / 9) • (U + (5 : ℝ) • M) - (2 / 3 : ℝ) • A)
      (U + (4 : ℝ) • M + (5 : ℝ) • H) (U - M) Y J K =
    selfNIEval S h T N (F selfNJHY) (F selfNJRY) (F selfNJRA)
      (F selfNJRN) (F selfNJNY) (F selfNJNN) Y J K := by
  intro F U M H A c
  dsimp only [F, U, M, H, A, c, selfNJHY, selfNJRY, selfNJRA, selfNJRN, selfNJNY, selfNJNN]
  obtain ⟨hu, hm, -, -, -⟩ := self_lv_vectors b v t
  obtain ⟨hh, ha⟩ := self_nk_dual b v t
  rw [hu, hm, hh, ha]
  congr 1 <;> module

/-- The derivative term of the six product rows on b and v. -/
theorem self_nk_flux (S : 𝕄) (h : ℝ) (T N : 𝕄) (b v Y J K : 𝔽) (t : ℝ) :
    let F := fun p : ℝ → ℝ → ℝ → ℝ × ℝ => (p 1 0 t).2 • b + (p 0 1 t).2 • v
    let U := (0 : 𝔽)
    let M := (0 : 𝔽)
    let H := (2 : ℝ) • selfPairD b v t
    let A := (-2 * selfLCNu t) • selfPairD b v t
    let c := selfLCNu t
    selfNIEval S h T N (U + H) ((1 + c) • U + (12 : ℝ) • M + (7 : ℝ) • H + A)
      (U - H + (c / 45) • (U + (20 : ℝ) • M) + (1 / 5 : ℝ) • A)
      (U - (3 : ℝ) • M + (2 : ℝ) • H - (c / 9) • (U + (5 : ℝ) • M) - (2 / 3 : ℝ) • A)
      (U + (4 : ℝ) • M + (5 : ℝ) • H) (U - M) Y J K =
    selfNIEval S h T N (F selfNJHY) (F selfNJRY) (F selfNJRA)
      (F selfNJRN) (F selfNJNY) (F selfNJNN) Y J K := by
  intro F U M H A c
  dsimp only [F, U, M, H, A, c, selfNJHY, selfNJRY, selfNJRA, selfNJRN, selfNJNY, selfNJNN]
  rw [(self_lv_vectors b v t).2.2.2.2]
  congr 1 <;> module

end HarmonicMap
