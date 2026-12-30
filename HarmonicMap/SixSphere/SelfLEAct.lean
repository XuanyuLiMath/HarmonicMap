module

public import HarmonicMap.Defs.SelfLE
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Projected matrix columns in the high-mean estimate

III.6B.1 of `main.tex`, (EV1). Acting on a fixed input preserves
continuity and the span of the two low even height modes.
-/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Continuity of one column of the source acting on a fixed vector. -/
theorem self_le_act_continuous (b : 𝔽) {h : ℝ → ℝ} {S N : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) :
    ContinuousOn (fun t => selfLEAct (h t) (S t) (N t) b) (Icc (-1) 1) := by
  let A : 𝕄 →ₗ[ℝ] 𝔽 :=
    { toFun := fun T => toEuclideanLin T b
      map_add' := fun T U => by rw [map_add]; rfl
      map_smul' := fun c T => by rw [map_smul]; rfl }
  have ca := A.continuous_of_finiteDimensional
  change ContinuousOn (fun t => h t • b + Real.sqrt (6 / 5) • A (S t) -
    Real.sqrt 2 • A (N t)) (Icc (-1) 1)
  have h₁ := hh.smul (continuousOn_const (c := b))
  have h₂ := (continuousOn_const (c := Real.sqrt (6 / 5))).smul (ca.comp_continuousOn hs)
  have h₃ := (continuousOn_const (c := Real.sqrt 2)).smul (ca.comp_continuousOn hn)
  exact (h₁.add h₂).sub h₃

/-- The projected source has only the constant and centered quadratic height modes. -/
theorem self_le_act_proj (ν : Measure ℝ) (b : 𝔽) (h : ℝ → ℝ) (S N : ℝ → 𝕄) :
    ∃ p q : 𝔽, ∀ t : ℝ,
      selfLEAct (selfLEProj ν h t) (selfLEMat ν S t) (selfLEMat ν N t) b =
        p + (t ^ 2 - 1 / 7) • q := by
  let m := fun f : ℝ → ℝ => ∫ z, f z ∂ν
  let c := fun f : ℝ → ℝ => 147 / 4 * ∫ z, (z ^ 2 - 1 / 7) * f z ∂ν
  let M := fun T : ℝ → 𝕄 => Matrix.of fun i j => m (fun z => T z i j)
  let C := fun T : ℝ → 𝕄 => Matrix.of fun i j => c (fun z => T z i j)
  refine ⟨selfLEAct (m h) (M S) (M N) b, selfLEAct (c h) (C S) (C N) b, ?_⟩
  intro t
  have hf (f : ℝ → ℝ) : selfLEProj ν f t = m f + (t ^ 2 - 1 / 7) * c f := by
    unfold selfLEProj m c
    ring
  have hT (T : ℝ → 𝕄) : selfLEMat ν T t = M T + (t ^ 2 - 1 / 7) • C T := by
    ext i j
    simp only [selfLEMat, M, C, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, hf]
  rw [hf, hT, hT]
  simp only [selfLEAct, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

end HarmonicMap
