module

public import HarmonicMap.SixSphere.SelfStressVariance
import HarmonicMap.SixSphere.ReductionInputs

/-!
# Variance at the localized center

III.1.20, `main.tex` lines 9116–9119. The inverse moment bounds put
the selected center in the interval [.90, 1].
-/

open scoped Real

public section

namespace HarmonicMap

/-- Variance at the center used in (J7). -/
theorem self_g_twelve_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 1.89) {s : ℝ} (hs : 0 < s)
    (hd : spread x ≤ 0.25) :
    let G : ℝ := 0.672741
    let Lc := 62.5 * 0.4 * 0.57 * 1.58
    let W := 52.5 * (0.4 * 0.57 ^ 2) + 16 * G + 5.4 - 2 * 0.092169
    let r := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
    lengthVariance x r ≤ 0.0136 * spread x := by
  intro G Lc W r
  have hd' : spread x ≤ 0.36 := hd.trans (by norm_num)
  have hμ := (lengthMean_bounds hx (fun i => (hX i).trans (by norm_num)) hsum).2
  obtain ⟨hlo, hhi⟩ := self_stress_weight_bounds hx hsum hd' hs
  have hr : 0.90 ≤ r ∧ r ≤ 1 := by
    dsimp only [r, W, Lc, G]
    simp only [mul_div_assoc _ (lengthWeight s x)]
    rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    constructor <;> linarith only [hlo, hhi, hμ]
  exact self_seventh_variance hx hsum (fun i => (hX i).trans (by norm_num)) hd' r hr.1 hr.2

end HarmonicMap
