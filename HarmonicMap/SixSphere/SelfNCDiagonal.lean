module

public import HarmonicMap.SixSphere.SelfNCGain
public import HarmonicMap.SixSphere.SelfMXGain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The signed lowering numerator

III.7B.3 of `main.tex`. Maximize in each diagonal entry of S
before paying the uniform coefficient errors.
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

/-- The combined first lowering projection, with the full signed gain. -/
theorem self_nc_diagonal (b v : 𝔽) (L : 𝔽 →L[ℝ] 𝔽) (e : Fin 6 → ℝ)
    (hL : ∀ z i, L z i = e i * z i) {p a c d f : ℝ} (hp : 0 ≤ p)
    (he : ∀ i, |e i| ≤ 0.1203 * p)
    (ha : -a ∈ Icc 1.5057 2.505) (hc : c ∈ Icc 12.44 12.53)
    (hd : d ∈ Icc 63.99 64.669) (hf : -f ∈ Icc 192.95 193.82) :
    ‖a • b + c • v + L (d • b + f • v)‖ ^ 2 ≤
      ((2.51 + 7.78 * p) * ‖b‖ + (12.58 + 23.36 * p) * ‖v‖) ^ 2 -
        selfNCGain p ‖b‖ ‖v‖ ⟪b, v⟫ := by
  have hy : 0 ≤ ‖b‖ * ‖v‖ + ⟪b, v⟫ := by
    linarith only [(abs_le.mp (abs_real_inner_le_norm b v)).1]
  have h := self_mx_gain b v e (-a) c d (-f) (0.1203 * p)
    (lt_of_lt_of_le (by norm_num) ha.1) (lt_of_lt_of_le (by norm_num) hd.1)
    (by positivity) he
  refine le_trans (le_of_eq ?_) (h.trans
    (self_nc_gain ha hc hd hf hp (norm_nonneg b) (norm_nonneg v) hy))
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply, hL, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The same diagonal bound on an unrestricted input vector. -/
theorem self_nc_operator (L : 𝔽 →L[ℝ] 𝔽) (e : Fin 6 → ℝ)
    (hL : ∀ z i, L z i = e i * z i) {p : ℝ} (hp : 0 ≤ p)
    (he : ∀ i, |e i| ≤ 0.1203 * p) (z : 𝔽) :
    ‖L z‖ ≤ 0.1203 * p * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hL, mul_pow, ← sq_abs (e i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (he i) 2) (sq_nonneg _)

end HarmonicMap
