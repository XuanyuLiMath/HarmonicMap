module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKEvenExpand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Bounds after separating the mean

III.5A.3 of `main.tex`. Apply the diagonal and off-diagonal estimates to the
deviations. Nonnegativity is used only on the original trace coefficient.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Combine the common multiplier cost with the two possible slopes. -/
theorem self_ak_even_slope (p : ℝ) :
    max (6.706 * p + 6.81 * p ^ 2) (8.582 * p) + 0.684 * p ^ 2 =
      max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2) := by
  rw [← max_add_add_right]
  congr 1
  ring

/-- The mean and deviation estimate in the units of (5A.3). -/
theorem self_ak_even_slope_bound (v R N : 𝕄) (hv : vᵀ = v) (hz : v.trace = 0)
    (z : Fin 6 → ℝ) (he : (54 : ℝ) • v = diagonal z)
    (hr : Rᵀ = R) (hr₀ : R.trace = 0) (hn : Nᵀ = -N)
    {p t H h₀ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 54 * ‖v‖ ≤ 7.114 * p)
    (ht : 0 ≤ t) (ht' : t ≤ 26.775) (hh : 0 ≤ h₀ + H) :
    let M := (Real.sqrt 24 / 4) • ((54 : ℝ) • v)
    let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
    let w := (0.005 - 0.0025 * 54 * h₀) • v +
      (0.002 : ℝ) • (v * M - ((v * M).trace / 6) • (1 : 𝕄))
    let A := (v * Rᵀ).trace
    (39.42 + 0.2365 * t - 0.594 * 54 * (h₀ + H) -
      (0.784 + 0.002 * t) * (6.364 * p) - 0.684 * p ^ 2) * ‖v‖ ^ 2 -
      (0.0335 * t + q) * ‖R‖ ^ 2 - (8.24 * p + 0.684 * p ^ 2) * ‖N‖ ^ 2 -
      (3.075 - 0.684) * H ^ 2 - 0.684 * p ^ 2 * (h₀ + H) ^ 2 +
      2 * t * (0.0965 * A + (w * Rᵀ).trace) + 1.784 * (v * M * Rᵀ).trace -
      (54 * h₀ + 1.368 * p ^ 2) * A ≤ selfAKEvenTerms v (v + R) N (h₀ + H) p t := by
  intro M q w A
  let m := fun A B : 𝕄 => (A * M * Bᵀ).trace
  let Q := (1 + 0.002 * t) * m R R + 2 * (1 - t / 600) * m N R + m N N -
    (1 + 0.005 * t) * H * (((54 : ℝ) • v) * Rᵀ).trace
  have hk' : ‖diagonal z‖ ≤ 7.114 * p := by
    rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 54)]
    exact hk
  have ht₀ : (diagonal z).trace = 0 := by rw [← he, trace_smul, hz, smul_zero]
  have hm : -(max (6.706 * p + 6.81 * p ^ 2) (8.582 * p)) * ‖R‖ ^ 2 -
      8.24 * p * ‖N‖ ^ 2 - (3.075 - 0.684) * H ^ 2 ≤ Q := by
    have e := (self_ak_matrix z ht₀ R N hr hr₀ hn hp hp' hk' ht ht' H).2
    rw [← he] at e
    exact e
  have hc := self_ak_constant_pair v M hv hz rfl hp hk
  have hb : 0.46 + 0.005 * t ≤ 0.594 := by linarith only [ht']
  have ha := mul_le_mul_of_nonneg_right hb (mul_nonneg hh (sq_nonneg ‖v‖))
  have hd := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 0.784 + 0.002 * t)
  have hx : selfAKEvenTerms v (v + R) N (h₀ + H) p t =
      (39.42 + 0.2365 * t - (0.46 + 0.005 * t) * 54 * (h₀ + H) -
        0.684 * p ^ 2) * ‖v‖ ^ 2 + (0.784 + 0.002 * t) * m v v +
      Q - 0.0335 * t * ‖R‖ ^ 2 - 0.684 * p ^ 2 * (‖R‖ ^ 2 + ‖N‖ ^ 2 + (h₀ + H) ^ 2) +
      2 * t * (0.0965 * A + (w * Rᵀ).trace) + 1.784 * m v R -
        (54 * h₀ + 1.368 * p ^ 2) * A :=
    self_ak_even_expand v R N hv hr₀ hn H h₀ p t
  rw [hx]
  unfold q
  rw [← self_ak_even_slope]
  have hu : (0.784 + 0.002 * t) * (-(6.364 * p) * ‖v‖ ^ 2) ≤
      (0.784 + 0.002 * t) * m v v := hd
  unfold m
  unfold m at hu
  linarith only [hm, ha, hu]

end HarmonicMap
