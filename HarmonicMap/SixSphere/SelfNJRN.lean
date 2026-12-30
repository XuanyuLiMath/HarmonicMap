module

public import HarmonicMap.Defs.SelfNJ
public import HarmonicMap.Defs.SelfNHProfiles
public import HarmonicMap.SixSphere.SelfLZRadius
import Mathlib.Tactic.Ring

/-!
# The RN products in the radius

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

/-- The b input of the RN row, in order 0, 2, 4. -/
theorem self_nj_rnb (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    selfNJWeights (selfNJRN 1 0 t) t =
      (selfMYRadial selfNHRNB0 1 t, selfMYRadial selfNHRNB2 (Real.sqrt (147 / 4)) t,
        selfMYRadial selfNHRNB4 (Real.sqrt (99099 / 128)) t) := by
  let r := Real.sqrt (1 - t ^ 2)
  have hr : 1 - t ^ 2 = r ^ 2 := (Real.sq_sqrt ht).symm
  have hx : t ^ 2 = 1 - r ^ 2 := by rw [← hr, sub_sub_cancel]
  dsimp only [selfNJWeights, selfNJRN, selfMYRadial, selfLFU, selfLFM, selfNJH, selfLFD, selfNJA]
  rw [← (self_lz_radius 1 0 t ht).1, show Real.sqrt (1 - t ^ 2) = r from rfl, hr, hx]
  dsimp only [selfNHRNB0, selfNHRNB2, selfNHRNB4, selfLAUB, selfLAUV,
    selfOCFiveMB, selfOCFiveMV, selfLWNu]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The v input of the RN row, in order 0, 2, 4. -/
theorem self_nj_rnv (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    selfNJWeights (selfNJRN 0 1 t) t =
      (selfMYRadial selfNHRNV0 1 t, selfMYRadial selfNHRNV2 (Real.sqrt (147 / 4)) t,
        selfMYRadial selfNHRNV4 (Real.sqrt (99099 / 128)) t) := by
  let r := Real.sqrt (1 - t ^ 2)
  have hr : 1 - t ^ 2 = r ^ 2 := (Real.sq_sqrt ht).symm
  have hx : t ^ 2 = 1 - r ^ 2 := by rw [← hr, sub_sub_cancel]
  dsimp only [selfNJWeights, selfNJRN, selfMYRadial, selfLFU, selfLFM, selfNJH, selfLFD, selfNJA]
  rw [← (self_lz_radius 1 0 t ht).1, show Real.sqrt (1 - t ^ 2) = r from rfl, hr, hx]
  dsimp only [selfNHRNV0, selfNHRNV2, selfNHRNV4, selfLAUB, selfLAUV,
    selfOCFiveMB, selfOCFiveMV, selfLWNu]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

end HarmonicMap
