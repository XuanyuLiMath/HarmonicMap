module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKEvenSlope
public import HarmonicMap.SixSphere.SelfAKEvenCollect
import Mathlib.Tactic.Ring

/-!
# The even first-mode comparison at one height

III.5A.3 of `main.tex`. Retain the exact trace deviation, together with all terms of
zero weighted mean. The mixed integral will use the remaining 6.70.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The potential terms of (AK2) before integration in height. -/
theorem self_ak_even_point (v R N : 𝕄) (hv : vᵀ = v) (hz : v.trace = 0)
    (z : Fin 6 → ℝ) (he : (54 : ℝ) • v = diagonal z)
    (hr : Rᵀ = R) (hr₀ : R.trace = 0) (hn : Nᵀ = -N)
    {p r H h₀ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 54 * ‖v‖ ≤ 7.114 * p)
    (hr' : 0 ≤ r) (hr'' : r ≤ 1) (hh : 0 ≤ h₀ + H) :
    let D := r * (39.6812 - 9.8865 * (1 - r ^ 2))
    selfAKEvenBound R N H p r + selfAKTraceTerm H h₀ p r +
      selfAKMeanTerm (h₀ + H) p r * ‖v‖ ^ 2 - (D + 0.684 * r) * h₀ ^ 2 +
      6.70 * ‖R‖ ^ 2 + 2 * selfAKMixedTerm v R h₀ r + selfAKCenteredTerm v R H h₀ p r ≤
      selfAKEvenRaw v (v + R) N (h₀ + H) p r := by
  intro D
  let s := r ^ 2
  let x := 1 - s
  let k := 1 + 0.10 * x
  let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
  let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
  let Vₙ := (-4) * lam - D + V₀
  let t := r * (26.775 + 3.519 * x - 0.14025 * x ^ 2)
  let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
  let C := 26.67 + 37.27 * s + 2.72 * s * x - (29.795 + q) * r - 9.887 * r ^ 3
  let Cₙ := 38.98 + 43.33 * s + 3.58 * s * x -
    (29.795 + 8.24 * p + 0.684 * p ^ 2) * r - 9.887 * r ^ 3
  let L := 50.2 + 13.5 * s
  obtain ⟨ht₀, ht, ht', -⟩ := self_ak_lowering hr' hr''
  have hv₀ : r * t = V₀ := ht₀.symm.trans (by unfold V₀; ring)
  have hy : C + 6.70 - L ≤ selfAKV r - 0.0335 * (r * t) - q * r := by
    rw [hv₀]
    exact (self_ak_even_coeff hr' hr'' p q).1
  have hn' : Cₙ - L ≤ Vₙ - (8.24 * p + 0.684 * p ^ 2) * r :=
    (self_ak_even_coeff hr' hr'' p q).2
  have hj := self_ak_even_slope_bound v R N hv hz z he hr hr₀ hn hp hp' hk ht ht' hh
  have h := self_ak_even_collect (x := x) hr' hp hp' (sq_nonneg ‖R‖) (sq_nonneg ‖N‖)
    hy hn' hj
  rw [hv₀] at h
  unfold selfAKEvenRaw
  rw [self_ak_restore v R]
  exact h

end HarmonicMap
