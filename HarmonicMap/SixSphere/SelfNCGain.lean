module

public import HarmonicMap.SixSphere.SelfNCBounds
public import HarmonicMap.Defs.SelfNC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The endpoint gain after rounding

III.7B.3 of `main.tex`. Bound the cost of the second endpoint
by the determinant of the two signed directions.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem nc_difference {a c d f : ℝ}
    (ha : a ∈ Icc 1.5057 2.505) (hc : c ∈ Icc 12.44 12.53)
    (hd : d ∈ Icc 63.99 64.669) (hf : f ∈ Icc 192.95 193.82) :
    (a * f - c * d) ^ 2 ≤ 521 ^ 2 := by
  have ha₀ : 0 ≤ a := le_trans (by norm_num) ha.1
  have hc₀ : 0 ≤ c := le_trans (by norm_num) hc.1
  have hd₀ : 0 ≤ d := le_trans (by norm_num) hd.1
  have hf₀ : 0 ≤ f := le_trans (by norm_num) hf.1
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [mul_le_mul ha.1 hf.1 (by norm_num) ha₀,
      mul_le_mul hc.2 hd.2 hd₀ (by norm_num)]
  · linarith only [mul_le_mul ha.2 hf.2 hf₀ (by norm_num), mul_nonneg hc₀ hd₀]

/-- The error of the diagonal endpoint is charged to V² alone. -/
theorem self_nc_error {a c d f p : ℝ}
    (ha : a ∈ Icc 1.5057 2.505) (hc : c ∈ Icc 12.44 12.53)
    (hd : d ∈ Icc 63.99 64.669) (hf : f ∈ Icc 192.95 193.82) (hp : 0 ≤ p) :
    0.1203 * p * (a * f - c * d) ^ 2 / (a * d) ≤ 4 * 30.3 * 2.81 * p := by
  have ha₀ : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hd₀ : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  rw [div_le_iff₀ (mul_pos ha₀ hd₀)]
  have hl := mul_le_mul ha.1 hd.1 (by norm_num) ha₀.le
  linarith only [hp, mul_le_mul_of_nonneg_left hl hp,
    mul_le_mul_of_nonneg_left (nc_difference ha hc hd hf) hp]

/-- The signed lowering estimate after the diagonal maximization. -/
theorem self_nc_gain {a c d f p X V Y : ℝ}
    (ha : a ∈ Icc 1.5057 2.505) (hc : c ∈ Icc 12.44 12.53)
    (hd : d ∈ Icc 63.99 64.669) (hf : f ∈ Icc 192.95 193.82) (hp : 0 ≤ p)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : 0 ≤ X * V + Y) :
    let A := a + 0.1203 * p * d
    let C := c + 0.1203 * p * f
    (A * X + C * V) ^ 2 - 2 * A * C * (X * V + Y) +
      0.1203 * p * (a * f - c * d) ^ 2 / (a * d) * V ^ 2 ≤
      ((2.51 + 7.78 * p) * X + (12.58 + 23.36 * p) * V) ^ 2 - selfNCGain p X V Y := by
  intro A C
  have hA : A ∈ Icc (1.5057 + 7.69 * p) (2.51 + 7.78 * p) := by
    dsimp only [A]
    constructor
    · linarith only [ha.1, hp, mul_le_mul_of_nonneg_left hd.1 hp]
    · linarith only [ha.2, hp, mul_le_mul_of_nonneg_left hd.2 hp]
  have hC : C ∈ Icc (12.44 + 23.20 * p) (12.58 + 23.36 * p) := by
    dsimp only [C]
    constructor
    · linarith only [hc.1, hp, mul_le_mul_of_nonneg_left hf.1 hp]
    · linarith only [hc.2, hp, mul_le_mul_of_nonneg_left hf.2 hp]
  have ha₀ : 0 ≤ A := le_trans (by positivity) hA.1
  have hc₀ : 0 ≤ C := le_trans (by positivity) hC.1
  have ht := pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right hA.2 hx)
      (mul_le_mul_of_nonneg_right hC.2 hv)) 2
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul hA.1 hC.1 (by positivity) ha₀) hy
  unfold selfNCGain
  linarith only [ht, hu,
    mul_le_mul_of_nonneg_right (self_nc_error ha hc hd hf hp) (sq_nonneg V)]

end HarmonicMap
