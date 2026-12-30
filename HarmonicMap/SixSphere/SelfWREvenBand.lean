module

public import HarmonicMap.SixSphere.SelfWRLimit
import HarmonicMap.SixSphere.SelfWREvenRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The even weak radial estimate in zonal coefficients

III.4A.2, `main.tex` lines 13708–13778. Summability of the round
energy removes the terminal pivot. Restoring the mass subtraction
leaves the reserve of 28.9 on degrees four and higher.
-/

public section

namespace HarmonicMap

/-- The even estimate with the constant row and the derivative projection retained. -/
theorem self_wr_even_band (F D Z : ℕ → ℝ)
    (hD : ∀ i, D i = ((i : ℝ) + 6) * selfZonalC i * F (i + 1) +
      (1 - (i : ℝ)) * selfZonalLower i * F (i - 1))
    (hZ : ∀ i, Z i = selfZonalC i * F (i + 1) + selfZonalLower i * F (i - 1))
    {S V L : ℝ} (hs : HasSum (fun j => D j ^ 2) S)
    (hv : HasSum (fun j => Z j ^ 2) V)
    (hl : HasSum (fun j => selfWRLambda j * F j ^ 2) L)
    {M : ℝ} (hm : HasSum (fun i => F (2 * i) ^ 2) M) :
    -83.68 * F 0 ^ 2 + 84.9 * selfWRC 0 * F 0 * F 2 + 3.75 * F 2 ^ 2 +
        28.9 * (M - (F 0 ^ 2 + F 2 ^ 2)) ≤
      6.3536 * S + 42.45 * V + 0.7789 * L - 89.74 * M +
        1.14 / 14 * (112 / 11 * F 2 - 18 * selfWRC 2 * F 4) ^ 2 := by
  have h₀ : selfWRLower 6.3536 42.45 F 0 = 0 := by
    norm_num [selfWRLower, selfZonalLower]
  have h : -83.68 * F 0 ^ 2 + 84.9 * selfWRC 0 * F 0 * F 2 + 3.75 * F 2 ^ 2 -
        28.9 * (F 0 ^ 2 + F 2 ^ 2) ≤
      6.3536 * S + 42.45 * V + 0.7789 * L - 118.64 * M +
        1.14 / 14 * (112 / 11 * F 2 - 18 * selfWRC 2 * F 4) ^ 2 := by
    refine self_wr_limit F D Z hD hZ hs hv hl (by norm_num) (by norm_num) (by norm_num)
      118.64 0 h₀ hm 2.5 _ _ ?_
    intro n hn
    have hp : selfWREvenP (2 * n) = 2.5 * selfWRLambda (2 * n) := by
      rw [show 2 * n = 2 * n - 12 + 12 by omega]
      rfl
    have hr := self_wr_even_rows F n (by omega)
    rw [hp] at hr
    exact hr
  linarith only [h]

end HarmonicMap
