module

public import HarmonicMap.SixSphere.SelfAWMean
public import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Sphere.ParityParts

/-!
# Continuity of the angular tail mass

III.4E.2–4 of `main.tex`. At every height, Parseval expresses the mass
above degree k as the angular variance minus a finite sum. This identity
also holds at the poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The squared mass in angular degrees strictly above k varies continuously with height. -/
theorem self_wd_tail_continuous {y : ℝ → 𝕋 → ℝ} (hy : ContinuousOn y.uncurry 𝕂)
    (hp : ∀ n, ContinuousOn (fun z => harmonicProj 5 n (y z)) (Icc (-1) 1)) (k : ℕ) :
    ContinuousOn (fun z => ∑' i, ‖harmonicProj 5 (i + (k + 1)) (y z)‖ ^ 2) (Icc (-1) 1) := by
  let M := fun z => (∫ η, y z η ^ 2 ∂σ) - (∫ η, y z η ∂σ) ^ 2
  let B := fun n z => ‖harmonicProj 5 (n + 1) (y z)‖ ^ 2
  have cy : ContinuousOn (Function.uncurry (fun z η => y z η ^ 2)) 𝕂 := by
    simp only [sq]
    exact hy.mul hy
  have cm : ContinuousOn M (Icc (-1) 1) :=
    (self_aw_mean cy).sub ((self_aw_mean hy).pow 2)
  have cb : ContinuousOn (fun z => ∑ n ∈ Finset.range k, B n z) (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun n _ => (hp (n + 1)).norm.pow 2
  refine (cm.sub cb).congr ?_
  intro z hz
  have h := memLp_of_continuous_sphere (self_aw_slice hy hz)
  have hs : HasSum (fun n => B n z) (M z) := by
    simpa only [real_inner_self_eq_norm_sq, ← sq] using self_delta_pair h h
  exact ((hasSum_nat_add_iff' k).mpr hs).tsum_eq

end HarmonicMap
