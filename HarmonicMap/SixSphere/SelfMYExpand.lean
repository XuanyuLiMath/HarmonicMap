module

public import HarmonicMap.Defs.SelfMYProfiles
public import HarmonicMap.SixSphere.SelfLVVectors
public import HarmonicMap.SixSphere.SelfLZRadius
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Polynomial reduction of the three matrix sources

III.7B.2 of `main.tex`. The derivative part of A is unchanged
when replacing ν by V₃. The difference is an ordinary polynomial.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The radial data shared by the three matrix sources in (EV9). -/
theorem self_my_expand (b v : 𝔽) (t : ℝ) (ht : t ∈ Icc (-1) 1) :
    let r := Real.sqrt (1 - t ^ 2)
    selfLCV t = selfLWNu r - 1.62 ∧
    selfLCAThree b v t = selfLWA 1 0 r • b + selfLWA 0 1 r • v -
      (1.62 : ℝ) • ((6 : ℝ) • selfPairDOne b v t + selfPairP b v t) ∧
    1 - t ^ 2 = r ^ 2 ∧ t ^ 2 = 1 - r ^ 2 := by
  intro r
  have ht' : 0 ≤ 1 - t ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  obtain ⟨hn, -, hu⟩ := self_lz_radius 1 0 t ht'
  have hv := (self_lz_radius 0 1 t ht').2.2
  have hr : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht'
  refine ⟨congrArg (· - 1.62) hn.symm, ?_, hr.symm, by linarith only [hr]⟩
  rw [hu, hv, ← (self_lv_vectors b v t).2.2.2.1]
  dsimp only [selfLCAThree, selfLCV, selfLDA]
  module

end HarmonicMap
