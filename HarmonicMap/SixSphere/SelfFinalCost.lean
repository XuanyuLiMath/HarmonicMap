module

public import HarmonicMap.Defs.SelfFinal
public import HarmonicMap.Defs.SelfOF
public import HarmonicMap.SixSphere.SelfNYK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse costs

III.8.3 of `main.tex`: the bound (8.8) for the two squares of the trace row, and the bounds for the
other squares in (8.6). They are combined in `SelfFinalTrace`.
-/

public section

namespace HarmonicMap

/-- Both denominators in (8.7) are positive. -/
theorem self_final_schur {Z s : ℝ} (hZ : 0 < Z) (hs : 0.05 ≤ s) :
    0 < Z + 46.4 + 7.12 * s ∧ 0 < Z + 22.87 - 32.66 * (32.66 / (Z + 46.4 + 7.12 * s)) := by
  have hD : 0 < Z + 46.4 + 7.12 * s := by linarith only [hZ, hs]
  refine ⟨hD, sub_pos.mpr ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hD]
  nlinarith only [hZ, hs, mul_pos hZ hZ, mul_pos hZ (by linarith only [hs] : 0 < s)]

/-- (8.8): the two squares of the trace row are at most the inverse form in III.8.3. -/
theorem self_final_pair {Z t s J B x y : ℝ} (hZ : 0 < Z) (hs : 0.05 ≤ s)
    (hst : s ≤ t) (hB : 0 ≤ B) (hB' : B ≤ y) (hJ : |J| ≤ x + selfNYK 0.87 Z t * y) :
    J ^ 2 / (4 * selfNYQ 0.87 Z t) + B ^ 2 / (4 * selfNYD 0.87 Z t) ≤ selfPInverse Z s x y := by
  obtain ⟨hd, -, hc, hc', hr, -⟩ := self_mk_constants
  obtain ⟨hD, hQ⟩ := self_final_schur hZ hs
  have hDD : Z + 46.4 + 7.12 * s ≤ selfNYD 0.87 Z t := by
    unfold selfNYD; rw [mul_div_assoc]; linarith only [hst, hr]
  have hD' : 0 < selfNYD 0.87 Z t := hD.trans_le hDD
  have hk : selfNYK 0.87 Z t ≤ 32.66 / (Z + 46.4 + 7.12 * s) := by
    unfold selfNYK
    exact div_le_div₀ (by norm_num) (by linarith only [hc']) hD hDD
  have hk₀ : 0 ≤ selfNYK 0.87 Z t :=
    div_nonneg (by linarith only [hc]) hD'.le
  have hQQ : Z + 22.87 - 32.66 * (32.66 / (Z + 46.4 + 7.12 * s)) ≤ selfNYQ 0.87 Z t := by
    have h := mul_le_mul (by linarith only [hc'] : 0.87 * selfMGC ≤ 32.66) hk hk₀ (by norm_num)
    unfold selfNYQ
    linarith only [h, hd]
  have hy : 0 ≤ y := hB.trans hB'
  have hJ' : |J| ≤ x + 32.66 / (Z + 46.4 + 7.12 * s) * y :=
    hJ.trans (by linarith only [mul_le_mul_of_nonneg_right hk hy])
  unfold selfPInverse
  dsimp only
  refine add_le_add (div_le_div₀ (sq_nonneg _) ?_ (by positivity) (by linarith only [hQQ]))
    (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hB hB' 2) (by positivity) (by linarith only [hDD]))
  rw [← sq_abs J]
  exact pow_le_pow_left₀ (abs_nonneg J) hJ' 2

/-- A squared affine source over an affine denominator increases on the relevant range. -/
theorem self_final_tail {Z t T g : ℝ} (hZ : 0 < Z) (hg : 0 ≤ g) (hgt : g ≤ t) (hT : t ≤ T) :
    (1.448 * t + 0.187 * g) ^ 2 / (4 * (Z + 38.72 * t)) ≤
      (1.448 * T + 0.187 * g) ^ 2 / (4 * (Z + 38.72 * T)) := by
  have ht : 0 ≤ t := hg.trans hgt
  have hT₀ : 0 ≤ T := ht.trans hT
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : 0 ≤ T - t := sub_nonneg.mpr hT
  have h₁ : 0 ≤ (T - t) * Z * (1.448 * (T + t) + 0.374 * g) := by positivity
  have h₂ : 0 ≤ (T - t) * ((1.448 * T) * (1.448 * t) - (0.187 * g) ^ 2) := by
    refine mul_nonneg hd (sub_nonneg.mpr ?_)
    have := mul_le_mul (by linarith only [hgt, hT, hT₀, hg] : 0.187 * g ≤ 1.448 * T)
      (by linarith only [hgt, ht] : 0.187 * g ≤ 1.448 * t) (by positivity) (by positivity)
    linarith only [this]
  nlinarith only [h₁, h₂]

/-- The last two squares of (FI23), after the use of the negative term. -/
theorem self_final_price {p g t T : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hgt : g ≤ t)
    (ht : 0 < t) (hT : t ≤ T) :
    selfNYPrice p g t ≤
      ((1.094 + 0.117 * p) * g + 0.148 * p * T) ^ 2 / (4 * (47.25 + 11.68 * g)) +
        (0.000893 + 0.000868 * p) * g := by
  have hT₀ : 0 ≤ T := ht.le.trans hT
  have h₁ : ((1.094 + 0.117 * p) * g + 0.148 * p * t) ^ 2 /
      (4 * (47.25 + 11.68 * t + 0.70 * t ^ 2)) ≤
      ((1.094 + 0.117 * p) * g + 0.148 * p * T) ^ 2 / (4 * (47.25 + 11.68 * g)) := by
    refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity) ?_
    · linarith only [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 0.148 * p)]
    · linarith only [hgt, sq_nonneg t]
  have h₂ : (0.393 * g + 0.191 * p * t) ^ 2 / (4 * (43.28 * t)) ≤
      (0.000893 + 0.000868 * p) * g + 0.000455 * p ^ 2 * t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hgt hg, mul_nonneg (mul_nonneg hp hg) ht.le,
      mul_nonneg (sq_nonneg p) (sq_nonneg t), mul_nonneg hg ht.le]
  unfold selfNYPrice
  linarith only [h₁, h₂]

end HarmonicMap
