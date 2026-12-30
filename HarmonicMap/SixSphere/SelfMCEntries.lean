module

public import HarmonicMap.Defs.SelfMC
public import HarmonicMap.SixSphere.SelfMCCoefficients
import Mathlib.Tactic.Ring

/-!
# The scalar pairs in the actual six rows

III.6B.3 of `main.tex`. The radial polynomial formulas
agree with the angular entries on the full height
interval, including the endpoints.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The six entries in (6B.4) in the radius coordinate of (6B.5). -/
theorem self_mc_entries
    (h h' : ℝ → ℝ) (S N S' N' : ℝ → 𝕄)
    (B V t : ℝ) (ht : 0 ≤ 1 - t ^ 2) (u v : Fin 6) :
    let X := fun B V t => selfLVColumn B V t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    (X B V t).1 =
      selfLZEntry 1 0 0 0 1 0 2 0
        h h' B V t ∧
    (X B V t).2.1 u v =
      selfLZEntry 1 1 12 0 7 1 14 (-2)
        (fun z => S z u v) (fun z => S' z u v) B V t ∧
    (X B V t).2.2.1 u v =
      selfLZEntry 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4)
        (fun z => S z u v) (fun z => S' z u v) B V t ∧
    (X B V t).2.2.2.1 u v =
      selfLZEntry 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3)
        (fun z => S z u v) (fun z => S' z u v) B V t ∧
    (X B V t).2.2.2.2.1 u v =
      selfLZEntry 1 0 4 0 5 0 10 0
        (fun z => N z u v) (fun z => N' z u v) B V t ∧
    (X B V t).2.2.2.2.2 u v =
      selfLZEntry 1 0 (-1) 0 0 0 0 0
        (fun z => N z u v) (fun z => N' z u v) B V t := by
  intro X
  have f (i j k l m n d e : ℝ) (W D : ℝ → ℝ) :=
    self_mc_coefficients i j k l m n d e W D B V t ht
  simp only [X, selfLVColumn, selfLVRows, Prod.mk_add_mk, Prod.smul_mk,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [f]
  all_goals ring

end HarmonicMap
