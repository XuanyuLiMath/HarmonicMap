module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximization of the row I quadratic

III.1.8, `main.tex` lines 6330–6338. The dependence on the payment `B`
is affine with slope in the unit interval at every fixed `v`.
-/

public section

namespace HarmonicMap

local notation "rowP" => (fun Y B v : ℝ => Y * (1 - v) + 0.394 * v * (1 - v) + v * B)
local notation "rowT" => (fun Y B : ℝ =>
  ite (B ≤ Y + 0.394) (Y + (B + 0.394 - Y) ^ 2 / 1.576) B)

/-- The exact maximum is attained at the vertex or at the right endpoint. -/
theorem self_row_envelope {Y B : ℝ} (hY : Y ≤ 0.097) (hB : 0 ≤ B) :
    (∀ v, 0 ≤ v → v ≤ 1 → rowP Y B v ≤ rowT Y B) ∧
    ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ rowP Y B v = rowT Y B := by
  by_cases h : B ≤ Y + 0.394
  · simp only [ite_eq_left h]
    constructor
    · intro v _ _
      rw [← sub_le_iff_le_add', le_div_iff₀ (by norm_num)]
      linarith only [sq_nonneg (0.788 * v - (B + 0.394 - Y))]
    · refine ⟨(B + 0.394 - Y) / 0.788, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith only [hY, hB]) (by norm_num)
      · rw [div_le_iff₀ (by norm_num)]
        linarith only [h]
      · ring
  · simp only [ite_eq_right h]
    constructor
    · intro v _ hv
      linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (le_of_not_ge h)),
        sq_nonneg (1 - v)]
    · exact ⟨1, zero_le_one, le_rfl, by ring⟩

/-- Increasing the payment can increase the maximum by at most the same amount. -/
theorem self_row_envelope_mono {Y B C : ℝ} (hY : Y ≤ 0.097) (hB : 0 ≤ B) (h : B ≤ C) :
    rowT Y B ≤ rowT Y C ∧ rowT Y C - rowT Y B ≤ C - B := by
  obtain ⟨hb, v, hv, hv', he⟩ := self_row_envelope hY hB
  obtain ⟨hc, u, hu, hu', he'⟩ := self_row_envelope hY (hB.trans h)
  constructor
  · linarith only [he, hc v hv hv', mul_le_mul_of_nonneg_left h hv]
  · linarith only [he', hb u hu hu', mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr h)]

/-- The maximum is 1-Lipschitz on the nonnegative half-line. -/
theorem self_row_envelope_lipschitz {Y B C : ℝ} (hY : Y ≤ 0.097) (hB : 0 ≤ B)
    (hC : 0 ≤ C) : |rowT Y B - rowT Y C| ≤ |B - C| := by
  rcases le_total C B with h | h
  · obtain ⟨hm, hl⟩ := self_row_envelope_mono hY hC h
    rwa [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨hm, hl⟩ := self_row_envelope_mono hY hB h
    rwa [abs_sub_comm, abs_sub_comm B C, abs_of_nonneg (sub_nonneg.mpr hm),
      abs_of_nonneg (sub_nonneg.mpr h)]

/-- Evaluate both endpoint quadratics at a maximizer for the interpolated payment. -/
theorem self_row_envelope_convex {Y B C a b : ℝ} (hY : Y ≤ 0.097) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    rowT Y (a * B + b * C) ≤ a * rowT Y B + b * rowT Y C := by
  obtain ⟨-, v, hv, hv', he⟩ := self_row_envelope hY
    (add_nonneg (mul_nonneg ha hB) (mul_nonneg hb hC))
  rw [← he]
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left ((self_row_envelope hY hB).1 v hv hv') ha)
    (mul_le_mul_of_nonneg_left ((self_row_envelope hY hC).1 v hv hv') hb))
  linarith only [congrArg (fun q => q * (Y * (1 - v) + 0.394 * v * (1 - v))) hab]

end HarmonicMap
