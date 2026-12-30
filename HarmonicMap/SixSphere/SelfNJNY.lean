module

public import HarmonicMap.Defs.SelfNJ
public import HarmonicMap.Defs.SelfNHProfiles
public import HarmonicMap.SixSphere.SelfLZRadius
import Mathlib.Tactic.Ring

/-!
# The NY products in the radius

III.7B.5 of `main.tex`. Substitute the two input coefficients
into the three columns of (EV13).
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

/-- The b input of the NY row, in order 0, 2, 4. -/
theorem self_nj_nyb (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    selfNJWeights (selfNJNY 1 0 t) t =
      (selfMYRadial selfNHNYB0 1 t, selfMYRadial selfNHNYB2 (Real.sqrt (147 / 4)) t,
        selfMYRadial selfNHNYB4 (Real.sqrt (99099 / 128)) t) := by
  let r := Real.sqrt (1 - t ^ 2)
  have hr : 1 - t ^ 2 = r ^ 2 := (Real.sq_sqrt ht).symm
  have hx : t ^ 2 = 1 - r ^ 2 := by rw [← hr, sub_sub_cancel]
  dsimp only [selfNJWeights, selfNJNY, selfMYRadial, selfLFU, selfLFM, selfNJH, selfLFD]
  rw [show Real.sqrt (1 - t ^ 2) = r from rfl, hr, hx]
  dsimp only [selfNHNYB0, selfNHNYB2, selfNHNYB4, selfLAUB, selfLAUV,
    selfOCFiveMB, selfOCFiveMV]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The v input of the NY row, in order 0, 2, 4. -/
theorem self_nj_nyv (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    selfNJWeights (selfNJNY 0 1 t) t =
      (selfMYRadial selfNHNYV0 1 t, selfMYRadial selfNHNYV2 (Real.sqrt (147 / 4)) t,
        selfMYRadial selfNHNYV4 (Real.sqrt (99099 / 128)) t) := by
  let r := Real.sqrt (1 - t ^ 2)
  have hr : 1 - t ^ 2 = r ^ 2 := (Real.sq_sqrt ht).symm
  have hx : t ^ 2 = 1 - r ^ 2 := by rw [← hr, sub_sub_cancel]
  dsimp only [selfNJWeights, selfNJNY, selfMYRadial, selfLFU, selfLFM, selfNJH, selfLFD]
  rw [show Real.sqrt (1 - t ^ 2) = r from rfl, hr, hx]
  dsimp only [selfNHNYV0, selfNHNYV2, selfNHNYV4, selfLAUB, selfLAUV,
    selfOCFiveMB, selfOCFiveMV]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

end HarmonicMap
