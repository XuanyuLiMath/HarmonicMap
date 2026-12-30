module

public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Angular averages on the compact cylinder

III.4C.2 of `main.tex`. The integral over the angular sphere
depends continuously on the height, including the two poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

variable {E : Type*} [NormedAddCommGroup E]

/-- Restrict a continuous family to an angular slice. -/
theorem self_aw_slice {g : ℝ → 𝕋 → E} (h : ContinuousOn g.uncurry 𝕂)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : Continuous (g t) := by
  have hh : Continuous (fun η : 𝕋 => (t, η)) := continuous_const.prodMk continuous_id
  exact h.comp_continuous hh (fun _ => ⟨ht, mem_univ _⟩)

/-- Angular integration preserves continuity on the full height interval. -/
theorem self_aw_mean [NormedSpace ℝ E] {g : ℝ → 𝕋 → E} (h : ContinuousOn g.uncurry 𝕂) :
    ContinuousOn (fun t => ∫ η, g t η ∂σ) (Icc (-1) 1) := by
  let J := Icc (-1 : ℝ) 1
  let F := fun (t : J) (η : 𝕋) => g t η
  have hc : Continuous F.uncurry :=
    h.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ _⟩)
  have h' := continuous_parametric_integral_of_continuous («μ» := σ) hc isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : J => ∫ η, F t η ∂σ
  simpa only [setIntegral_univ] using h'

end HarmonicMap
