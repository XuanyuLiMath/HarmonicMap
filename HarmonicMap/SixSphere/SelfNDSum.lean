module

public import HarmonicMap.SixSphere.SelfNDY
public import HarmonicMap.SixSphere.SelfNDA
public import HarmonicMap.SixSphere.SelfNDN
import Mathlib.Tactic.Linarith

/-!
# The sum of the twelve fixed charges

III.7B.3 of `main.tex`. The two angular factors enter after
applying the chords to the inverse denominators.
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

/-- All three coefficient triples and the three decrements following (7B.3). -/
theorem self_nd_sum {p q X V : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hq' : q ≤ 0.70) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNCY p q X V + 0.00326 * p ^ 2 * selfNCA q X V + 0.000724 * p ^ 2 * selfNCN q X V ≤
      (1.437 + 0.376 * p + 2.056 * p ^ 2) * X ^ 2 +
      (0.540 + 2.685 * p + 5.723 * p ^ 2) * X * V +
      (1.307 + 4.852 * p + 6.107 * p ^ 2) * V ^ 2 -
      q * (0.288 + 0.073 * p + 0.289 * p ^ 2) * X ^ 2 := by
  have hp' := sq_nonneg p
  linarith only [self_nd_y hp hq hq' hx hv,
    mul_le_mul_of_nonneg_left (self_nd_a hq hq' hx hv) hp',
    mul_le_mul_of_nonneg_left (self_nd_n hq hq' hx hv) hp',
    mul_nonneg hp' (sq_nonneg X), mul_nonneg hp' (mul_nonneg hx hv),
    mul_nonneg hp' (sq_nonneg V), mul_nonneg hp' (mul_nonneg hq (sq_nonneg X))]

end HarmonicMap
