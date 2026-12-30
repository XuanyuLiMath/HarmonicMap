module

public import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.ParityParts

/-!
# Separating two positive angular degrees

III.4G.4 of `main.tex`. Use the same Parseval identity for the weak
component and its conformal derivative in (4C.2).
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The remaining mass after extracting the first two nonconstant harmonics. -/
theorem self_wz_mass {f : 𝕋 → ℝ} (hf : Continuous f) :
    let v := fun n => ‖harmonicProj 5 n f‖ ^ 2
    (∫ η, f η ^ 2 ∂σ) - (∫ η, f η ∂σ) ^ 2 =
      v 1 + v 2 + ∑' i, v (i + 3) := by
  intro v
  have hm := memLp_of_continuous_sphere hf
  have hs := self_delta_pair hm hm
  simp only [real_inner_self_eq_norm_sq, ← sq] at hs
  have h := ((hasSum_nat_add_iff' 2).mpr hs).tsum_eq
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

end HarmonicMap
