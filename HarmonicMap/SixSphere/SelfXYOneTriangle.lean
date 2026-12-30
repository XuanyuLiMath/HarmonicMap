module

public import HarmonicMap.Sphere.Measure
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.SixSphere.SelfXYOneSliceCost

/-!
# The four terms of the weak interaction on an angular slice

III.4C.1, `main.tex` lines 14643–14675. Apply the triangle inequality
in angular L² before combining the four scalar bounds in (XY1).
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Angular squared norm of the sum of the four contributions to (XY1). -/
theorem self_xy_one_triangle {A B C D : 𝕋 → ℝ} (iA : Continuous A) (iB : Continuous B)
    (iC : Continuous C) (iD : Continuous D) (j X N E G : ℝ)
    (hn : 0 ≤ N) (he : 0 ≤ E) (hg : 0 ≤ G)
    (ha : (∫ η, A η ^ 2 ∂σ) ≤ (X + 6.8 ^ 2 * N / 6) * j ^ 2)
    (hb : (∫ η, B η ^ 2 ∂σ) ≤ 1.1 ^ 2 * N * j ^ 2)
    (hc : (∫ η, C η ^ 2 ∂σ) ≤ 3.3 ^ 2 * 1.5 * E * j ^ 2)
    (hd : (∫ η, D η ^ 2 ∂σ) ≤ 3.3 ^ 2 * G * j ^ 2) :
    (∫ η, (A η + B η + C η + D η) ^ 2 ∂σ) ≤
      (3.13 * X + 50.2 * N + 54.45 * (E + 0.6 * G)) * j ^ 2 := by
  have hA := memLp_of_continuous_sphere (d := 5) iA
  have hB := memLp_of_continuous_sphere (d := 5) iB
  have hC := memLp_of_continuous_sphere (d := 5) iC
  have hD := memLp_of_continuous_sphere (d := 5) iD
  have hs {f : 𝕋 → ℝ} (hf : MemLp f 2 σ) : ‖hf.toLp f‖ ^ 2 = ∫ η, f η ^ 2 ∂σ := by
    simpa only [Real.norm_eq_abs, sq_abs] using norm_sq_toLp_eq_integral hf
  have h := self_xy_one_slice_cost hn he hg ((hs hA).trans_le ha) ((hs hB).trans_le hb)
    ((hs hC).trans_le hc) ((hs hD).trans_le hd)
  change (∫ η, ((A + B + C + D) η) ^ 2 ∂σ) ≤ _
  rw [← hs (((hA.add hB).add hC).add hD), MemLp.toLp_add ((hA.add hB).add hC) hD,
    MemLp.toLp_add (hA.add hB) hC, MemLp.toLp_add hA hB]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

end HarmonicMap
