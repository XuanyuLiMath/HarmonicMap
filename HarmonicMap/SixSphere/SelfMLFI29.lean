module

public import HarmonicMap.SixSphere.SelfMLRangeLower
public import HarmonicMap.SixSphere.SelfMLRangeUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace potential comparison on the full interval

III.7C.3 of `main.tex`. Use the left certificate
at the junction. The weak denominator is positive up to x = 1.
-/

public section

namespace HarmonicMap

/-- The polynomial comparison (FI29), including x = 0 and x = 1. -/
theorem self_ml_fi29 {g T R ξ x : ℝ}
    (hg : 0 ≤ g) (ht : 0 ≤ T) (ht' : T ≤ 25.2) (hr : 0 ≤ R) (hr' : R ≤ 1)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ g / (244 + 60 * g)) (hl : 0 ≤ x) (hu : x ≤ 1) :
    let F := 3.03 * x + 0.40 * x ^ 2 + 1.43 * x ^ 3 + 1.05 * x ^ 4 + 0.78 * x ^ 5
    let G := 3.5 * x / (1 - 0.75 * x)
    let A := 1065 - 1560 * (x - 0.62) ^ 2
    (-5.65) + 1.80 * R + 0.098 * T - 5.30 * g ≤
      F + G * R - A * (g / (112 * g + 4 + T)) - 2 * selfLYTrace x * ξ := by
  intro F G A
  let ν := g / (112 * g + 4 + T)
  have h : 0 ≤ selfMLPoly g T R ξ ν x := by
    rcases le_total x 0.55 with h₁ | h₁
    · have he := self_ml_range_lower hg ht ht' hr hr' hx hx' (w := 20 * x / 11)
        (by linarith only [hl]) (by linarith only [h₁])
      rwa [show 0.55 * (20 * x / 11) = x by ring] at he
    · have he := self_ml_range_upper hg ht ht' hr hr' hx hx' (w := (20 * x - 11) / 9)
        (by linarith only [h₁]) (by linarith only [hu])
      rwa [show 0.55 + 0.45 * ((20 * x - 11) / 9) = x by ring] at he
  have hd : 0 < 1 - 0.75 * x := by linarith only [hu]
  have he : G * (1 - 0.75 * x) = 3.5 * x := div_mul_cancel₀ _ hd.ne'
  change 0 ≤ selfMLRow g T R ξ ν (1 - 0.75 * x) ((1 - 0.75 * x) * F)
    (3.5 * x - 1.80 * (1 - 0.75 * x)) ((1 - 0.75 * x) * selfLYTrace x)
    ((1 - 0.75 * x) * A) at h
  apply le_of_mul_le_mul_right _ hd
  unfold selfMLRow ν at h
  linarith only [h, congrArg (fun z : ℝ => R * z) he]

end HarmonicMap
