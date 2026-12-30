module

public import HarmonicMap.Defs.SelfWDPair
public import HarmonicMap.SixSphere.SelfWDLate
public import HarmonicMap.SixSphere.SelfWDSup
import Mathlib.Tactic.NormNum

/-!
# Quadratic tests for the last five rows of (WH12)

III.4E.4 of `main.tex`. Each pair uses the discriminant
test for both adjacent interactions at degree two.
-/

public section

namespace HarmonicMap

/-- The two diagonal prices on row 3 of (WH12). -/
theorem self_wd_quadratic_third {r N σ E O : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ σ)
    (hA : N ≤ 1150 * σ)
    (hg : 8.74 / 1150 * N ≤ (12 / r ^ 2 - 11.26) * σ)
    (hg' : 11.33 / 1150 * N ≤ (8 / r ^ 2 - 2) * σ)
    (hE : 4.8 ≤ E) (hO : 9 ≤ O) :
    selfWDPair r N σ E O (3.5 + 0.5 * σ) 9 := by
  constructor
  · refine self_wd_late_even hN hs (by norm_num) hA hg hE ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))
  · refine self_wd_late_odd hN hs (by norm_num) hA (by norm_num) (by norm_num) hg' hO ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))

/-- The two diagonal prices on row 4 of (WH12). -/
theorem self_wd_quadratic_fourth {r N σ E O : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ σ)
    (hA : N ≤ 3090 * σ)
    (hg : 0.0085 * N ≤ (12 / r ^ 2 - 11.26) * σ)
    (hg' : (0.005666 + 5.506 / 3090) * N ≤ (8 / r ^ 2 - 2) * σ)
    (hE : 4.8 ≤ E) (hO : 22.8 ≤ O) :
    selfWDPair r N σ E O (3 + 1.15 * σ) 8.5 := by
  constructor
  · refine self_wd_late_even hN hs (by norm_num) hA hg hE ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))
  · refine self_wd_late_odd hN hs (by norm_num) hA (by norm_num) (by norm_num) hg' hO ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))

/-- The two diagonal prices on row 5 of (WH12). -/
theorem self_wd_quadratic_fifth {r N σ E O : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ σ)
    (hA : N ≤ 3690 * σ)
    (hg : 0.0085 * N ≤ (12 / r ^ 2 - 11.26) * σ)
    (hg' : (0.005666 + 5.506 / 3690) * N ≤ (8 / r ^ 2 - 2) * σ)
    (hE : 3.26 ≤ E) (hO : 26 ≤ O) :
    selfWDPair r N σ E O (3.3 + 1.1 * σ) 8.5 := by
  constructor
  · refine self_wd_late_even hN hs (by norm_num) hA hg hE ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))
  · refine self_wd_late_odd hN hs (by norm_num) hA (by norm_num) (by norm_num) hg' hO ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))

/-- The two diagonal prices on row 6 of (WH12). -/
theorem self_wd_quadratic_sixth {r N σ E O : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ σ)
    (hA : N ≤ 4310 * σ)
    (hg : 0.0085 * N ≤ (12 / r ^ 2 - 11.26) * σ)
    (hg' : (0.005666 + 5.506 / 4310) * N ≤ (8 / r ^ 2 - 2) * σ)
    (hE : 3.26 ≤ E) (hO : 26 ≤ O) :
    selfWDPair r N σ E O (3.85 + 1 * σ) 8.5 := by
  constructor
  · refine self_wd_late_even hN hs (by norm_num) hA hg hE ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))
  · refine self_wd_late_odd hN hs (by norm_num) hA (by norm_num) (by norm_num) hg' hO ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))

/-- The two diagonal prices on row 7 of (WH12). -/
theorem self_wd_quadratic_seventh {r N σ E O : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ σ)
    (hA : N ≤ 7090 * σ)
    (hg : 0.0085 * N ≤ (12 / r ^ 2 - 11.26) * σ)
    (hg' : (0.005666 + 5.506 / 7090) * N ≤ (8 / r ^ 2 - 2) * σ)
    (hE : 3.26 ≤ E) (hO : 32.6 ≤ O) :
    selfWDPair r N σ E O (4.75 + 1 * σ) 8.5 := by
  constructor
  · refine self_wd_late_even hN hs (by norm_num) hA hg hE ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))
  · refine self_wd_late_odd hN hs (by norm_num) hA (by norm_num) (by norm_num) hg' hO ?_
    intro u hu
    exact self_wd_sup (by norm_num) (by norm_num) (by norm_num) hu
      (by norm_num) (Or.inr (by norm_num))

end HarmonicMap
