module

public import HarmonicMap.SixSphere.SelfStressVariance
import HarmonicMap.SixSphere.ReductionInputs

/-!
# Variance in the unshifted comparison

III.1.22, `main.tex` lines 9416–9528. The mean center remains in the
range of the seventh variance estimate.
-/

open scoped Real

public section

namespace HarmonicMap

/-- Variance at the center used in (J9). -/
theorem self_g_fourteen_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 1.89) {s : ℝ} (hs : 0 < s)
    (hd : spread x ≤ 0.226) :
    let a : ℝ := 0.59
    let h₀ := a * (4.5 - 7.1 * a)
    let G := 0.36 + 3 * (0 : ℝ) / 11 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - h₀)
    let Lc := 62.5 * 0.68 * a * 1.5
    let W := 52.5 * (0.68 * a ^ 2) + 16 * G + 135 / 11 * (0.44 + 2 * 0)
    let r := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
    lengthVariance x r ≤ 0.0136 * spread x := by
  intro a h₀ G Lc W r
  have hd' : spread x ≤ 0.36 := hd.trans (by norm_num)
  have hμ := (lengthMean_bounds hx (fun i => (hX i).trans (by norm_num)) hsum).2
  obtain ⟨hlo, hhi⟩ := self_stress_weight_bounds hx hsum hd' hs
  have hr : 0.90 ≤ r ∧ r ≤ 1 := by
    dsimp only [r, W, Lc, G, h₀, a]
    simp only [mul_div_assoc _ (lengthWeight s x)]
    rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    constructor <;> linarith only [hlo, hhi, hμ]
  exact self_seventh_variance hx hsum (fun i => (hX i).trans (by norm_num)) hd' r hr.1 hr.2

end HarmonicMap
