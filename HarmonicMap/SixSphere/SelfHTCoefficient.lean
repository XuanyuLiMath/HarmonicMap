module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two coefficient norms of the high angular modes

III.5B.2 of `main.tex`. Split at squared height 0.8, where the larger
bound for the first coefficient is offset by the smaller radius.
-/

public section

namespace HarmonicMap

private theorem ht_coefficient_first {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let x := 1 - s
    let U_b := 289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3
    let U_v := 102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
    let A := U_b - 40 - 7.5 * x
    let C := U_v - 40
    (0.2 ≤ s → Real.sqrt (A ^ 2 / 12 + C ^ 2 / 160) ≤ 57.5) ∧
    (s ≤ 0.2 → Real.sqrt (A ^ 2 / 12 + C ^ 2 / 160) ≤ 70.2) := by
  intro x U_b U_v A C
  have h₂ : s ^ 2 ≤ 1 := pow_le_one₀ hs hs'
  have h₃ : s ^ 3 ≤ 1 := pow_le_one₀ hs hs'
  have h₀ : 0 ≤ s ^ 3 := by positivity
  constructor
  · intro h
    have h₂' := pow_le_pow_left₀ (by norm_num) h 2
    have ha : |A| ≤ 196 := by
      unfold A U_b x
      exact abs_le.mpr ⟨by linarith only [hs', h₂, h₀], by linarith only [h, h₂', h₃]⟩
    have hc : |C| ≤ 123 := by
      unfold C U_v
      exact abs_le.mpr ⟨by linarith only [hs', h₂, h₃], by linarith only [hs, h₀, sq_nonneg s]⟩
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith only [sq_le_sq.mpr (ha.trans (le_abs_self _)),
      sq_le_sq.mpr (hc.trans (le_abs_self _))]
  · intro h
    have h₂' := pow_le_pow_left₀ hs h 2
    have h₃' := pow_le_pow_left₀ hs h 3
    have ha : |A| ≤ 242.3 := by
      unfold A U_b x
      exact abs_le.mpr ⟨by linarith only [h, h₂', h₀], by linarith only [hs, h₃', sq_nonneg s]⟩
    have hc : |C| ≤ 62.4 := by
      unfold C U_v
      exact abs_le.mpr ⟨by linarith only [h, h₂', h₃'], by linarith only [hs, h₀, sq_nonneg s]⟩
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith only [sq_le_sq.mpr (ha.trans (le_abs_self _)),
      sq_le_sq.mpr (hc.trans (le_abs_self _))]

private theorem ht_coefficient_second {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let D := 47.175 * t - 40 - 7.5 * x
    let E := (-270.9375) * t - 40
    Real.sqrt (D ^ 2 / 12 + E ^ 2 / 160) ≤ 24.8 ∧
      (t ≤ 0.484 → Real.sqrt (D ^ 2 / 12 + E ^ 2 / 160) ≤ 15.5) := by
  intro D E
  let d := 47.175 * t - 47.5
  have hd : D ^ 2 ≤ d ^ 2 + 7.5 * 7.175 := by
    have h₁ : 0 ≤ D - d := by unfold D d; linarith only [hx']
    have h₂ : D - d ≤ 7.5 := by unfold D d; linarith only [hx]
    have h₃ : D + d ≤ 7.175 := by unfold D d; linarith only [ht', hx]
    linarith only [mul_le_mul_of_nonneg_left h₃ h₁, h₂]
  unfold E
  unfold d at hd
  constructor
  · refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith only [hd, mul_le_mul_of_nonneg_left ht' ht, ht']
  · intro h
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith only [hd, mul_le_mul_of_nonneg_left h ht, h]

/-- The normalized symmetric product in (HT) costs at most 43.5. -/
theorem self_ht_coefficient {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let U_b := 289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3
    let U_v := 102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
    let A := U_b - 40 - 7.5 * x
    let C := U_v - 40
    let D := 47.175 * r * k - 40 - 7.5 * x
    let E := (-270.9375) * r * k - 40
    (Real.sqrt (A ^ 2 / 12 + C ^ 2 / 160) + Real.sqrt (D ^ 2 / 12 + E ^ 2 / 160)) / 2 ≤
      43.5 := by
  intro s x k U_b U_v A C D E
  have hs : 0 ≤ s := sq_nonneg _
  have hs' : s ≤ 1 := pow_le_one₀ hr hr'
  have hx : 0 ≤ x := sub_nonneg.mpr hs'
  have hx' : x ≤ 1 := sub_le_self _ hs
  have ht : 0 ≤ r * k := by unfold k; positivity
  have ht₂ : (r * k) ^ 2 ≤ 1.21 * s - 0.21 * s ^ 2 := by
    rw [mul_pow]
    change s * k ^ 2 ≤ _
    unfold k x
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg s)]
  have ht' : r * k ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [ht₂, hs', sq_nonneg (s - 1)]
  obtain ⟨ha, ha'⟩ := ht_coefficient_first hs hs'
  obtain ⟨hd, hd'⟩ := ht_coefficient_second hx hx' ht ht'
  unfold D E
  rw [mul_assoc, mul_assoc (-270.9375 : ℝ)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rcases le_total 0.2 s with h | h
  · exact (add_le_add (ha h) hd).trans (by norm_num)
  · have h₀ : r * k ≤ 0.484 := by
      apply le_of_sq_le_sq _ (by norm_num)
      linarith only [ht₂, h, sq_nonneg (s - 0.2)]
    exact (add_le_add (ha' h) (hd' h₀)).trans (by norm_num)

end HarmonicMap
