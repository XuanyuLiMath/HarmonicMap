module

public import HarmonicMap.Defs.SelfLAZero
public import HarmonicMap.SixSphere.SelfOCFiveFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The three contractions of the mean and linear mode

III.6A.3–4 of `main.tex`. The trace coordinate h multiplies the identity.
In the displacement frame it equals minus the normalized trace deficit.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem la_zero_scalar (x y z h u q : ℝ) :
    (Real.sqrt 6 * x - h * u + (Real.sqrt 6 * y - h * q) + (-6 * h) * z) / 6 =
      -h / 6 * (u + q + 6 * z) + (x + y) / Real.sqrt 6 := by
  have h₆ : Real.sqrt 6 / 6 = 1 / Real.sqrt 6 := by
    have hh : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    rw [div_eq_div_iff (by norm_num) hh, Real.mul_self_sqrt (by norm_num), one_mul]
  linear_combination (x + y) * h₆

/-- Insert the three angular contractions of (HT2), with arbitrary H. -/
theorem self_la_zero_form (J M H F : 𝔽) (O : 𝕄) {x y : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun _ => F k)
    (hy : ∀ k, ⇑(y k) =ᵐ[σ] fun η => Matrix.toEuclideanLin O (η : 𝔽) k) :
    selfModeInteraction J (M - H) (M + H) x y =
      selfLAZeroRow (J + M) M H F (-selfAKTrace O) (selfAKSym O) (selfAKSkew O) := by
  rw [self_oc_five_mode F O hx hy, (self_oc_five_frame J F O).2.1,
    (self_oc_five_frame (M - H) F O).1, (self_oc_five_frame J F O).2.2]
  rw [la_zero_scalar]
  unfold selfLAZeroRow
  simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
  ring

end HarmonicMap
