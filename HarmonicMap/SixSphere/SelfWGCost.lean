module

public import HarmonicMap.SixSphere.SelfWGQ
public import HarmonicMap.SixSphere.SelfWGImprove
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The constant charge for the first strong mode

III.4G.3 of `main.tex`. The two bounds on X come from the norm and parity
estimates of the pairing. Their common conclusion holds also when j = 0.
-/

public section

namespace HarmonicMap

/-- The two parts of the weak first-mode reserve used at the end of (4F.1). -/
theorem self_wg_reserve (p g R L s t : ℝ)
    (hg : 0 ≤ g) (hr : 0 ≤ R) (hl : 0 ≤ L) (hs : s ≤ 0.60 * g)
    (ht : g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L) ≤ t) :
    let a := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let H := 3.55 * g + 8.88 * (0.05 + 0.19 * p ^ 2 + 0.08 * (R + L))
    H ≤ 8.88 * (a - s) ∧ H ≤ 12 * t - 14 * s := by
  intro a H
  unfold a H
  constructor <;> linarith only [hg, hr, hl, hs, ht, sq_nonneg p]

/-- The three alternatives of (FI27) for the squared pairing. -/
theorem self_wg_cost (P R L l p j g s X N C : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hl : 0 ≤ l) (hl' : l ≤ 0.1 * L) (hL : 0 ≤ L) (hL' : L ≤ 1) (hp : p ^ 2 ≤ 1)
    (hg : 0 ≤ g) (hs : s ≤ 0.60 * g) (hj : j ^ 2 ≤ 0.1104 * P)
    (hd : P + R + 0.44 * L ≤ 1 - 0.429 * p ^ 2 + 0.277 * L)
    (hn : 0 ≤ N) (hc : 2 * N ≤ C)
    (hx : X ≤ (62.5 * j * (Real.sqrt l + 0.369 * Real.sqrt R)) ^ 2 * N)
    (hk : X ≤ 4 * (1 + s) * C) :
    let H := 3.55 * g + 8.88 * (0.05 + 0.19 * p ^ 2 + 0.08 * (R + L))
    let h := min (min (1 + 0.60 * g)
      (488.28125 * j ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    X ≤ 4 * h * (C + H * N) := by
  intro H h
  let Z := 1 + 0.60 * g
  let T := 1.007 - 0.35 * p ^ 2 + 0.085 * L
  let Q := 62.5 * j * (Real.sqrt l + 0.369 * Real.sqrt R)
  have ht : 0 ≤ T := by unfold T; linarith only [hp, hL]
  have hz : 0 < Z := by unfold Z; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  have hc' : 0 ≤ C := (by positivity : 0 ≤ 2 * N).trans hc
  have he : (3.55 / 0.60) * (Z - 1) + 0.444 + 1.6872 * p ^ 2 + 0.7104 * L ≤ H := by
    rw [show (3.55 : ℝ) / 0.60 = 71 / 12 by norm_num]
    unfold Z H
    linarith only [hR]
  have hQ := self_wg_q P R L l p j hP hR hl hl' hj hd
  have hi := self_wg_inverse_clear (p ^ 2) L Q Z H (sq_nonneg p) hp hL hL' hz hh he hQ
  have hz' : X ≤ 4 * Z * C := by
    unfold Z
    linarith only [hk, mul_le_mul_of_nonneg_right hs hc']
  have hq : Q ^ 2 / 8 = 488.28125 * j ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2 := by
    unfold Q
    ring
  unfold h
  rw [← hq, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),
    min_mul_of_nonneg _ _ (by positivity : 0 ≤ C + H * N)]
  refine le_min ?_ (self_wg_improve Q Z H T X N C hz ht hh hn hc' hi hx hz')
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),
    min_mul_of_nonneg _ _ (by positivity : 0 ≤ C + H * N)]
  refine le_min ?_ ?_
  · change X ≤ 4 * Z * (C + H * N)
    exact hz'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by positivity))
  · change X ≤ Q ^ 2 * N at hx
    linarith only [hx, mul_le_mul_of_nonneg_left hc (sq_nonneg Q),
      show 0 ≤ Q ^ 2 * H * N by positivity]

end HarmonicMap
