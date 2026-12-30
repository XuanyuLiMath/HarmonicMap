module

public import HarmonicMap.SixSphere.SelfStressVariance
import HarmonicMap.SixSphere.LengthChebyshev
import HarmonicMap.SixSphere.ReductionInputs

/-!
# Variance for the sharper stress estimate

III.1.21, `main.tex` lines 9263–9423. Bound the mean center after
subtracting twice the new exterior correction.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The improved stress center lies between 0.90 and 1, including at zero spread. -/
theorem self_g_thirteen_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 1.89) {s : ℝ} (hs : 0 < s)
    (hd' : spread x ≤ 0.194) :
    let G := 0.36 + 0.425 * (0.756 - 7 * 0.030)
    let Lc := 62.5 * 0.425 * 0.60 * 1.55
    let W := 52.5 * (0.425 * 0.60 ^ 2) + 16 * G + 5.4 - 2 * 0.2008125
    let r := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
    lengthVariance x r ≤ 0.0136 * spread x := by
  intro G Lc W r
  have hd : spread x ≤ 0.36 := by
    exact hd'.trans (by norm_num)
  have hμ := (lengthMean_bounds hx (fun i => (hX i).trans (by norm_num)) hsum).2
  obtain ⟨hlo, hhi⟩ := self_stress_weight_bounds hx hsum hd hs
  have hr : 0.90 ≤ r ∧ r ≤ 1 := by
    dsimp only [r, W, Lc, G]
    simp only [mul_div_assoc _ (lengthWeight s x)]
    rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    constructor <;> linarith only [hlo, hhi, hμ]
  exact self_seventh_variance hx hsum (fun i => (hX i).trans (by norm_num)) hd r hr.1 hr.2

end HarmonicMap
