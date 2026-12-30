module

public import HarmonicMap.Defs.SelfSphere
public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# Splitting the mean mass in the target frame

III.3C.5, `main.tex` lines 12814–12880, (RE11). Parseval's identity
expresses the mean mass as the sum of its two target contributions.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The strong and weak moments together account for the full squared mean. -/
theorem self_even_mean_mass (u : 𝔼 → 𝔼) (x : Fin 7 → ℝ)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let a := fun r => ⟪sphereAverage u, f r⟫
    (sixHarmonics u x).B = (∑ r, selfStrongMoment a r ^ 2) + ∑ r, selfWeakMoment a r ^ 2 := by
  intro a
  refine (f.sum_sq_inner_left (sphereAverage u)).symm.trans ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  change a r ^ 2 = _
  unfold selfStrongMoment selfWeakMoment
  split <;> simp

end HarmonicMap
