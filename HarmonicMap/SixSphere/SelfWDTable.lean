module

public import HarmonicMap.SixSphere.SelfWDApply
public import HarmonicMap.SixSphere.SelfWDCharge
public import HarmonicMap.SixSphere.SelfWHQ
public import HarmonicMap.SixSphere.SelfWDFirst
public import HarmonicMap.SixSphere.SelfWDSecond
public import HarmonicMap.SixSphere.SelfWDThird
public import HarmonicMap.SixSphere.SelfWDFourth
public import HarmonicMap.SixSphere.SelfWDFifth
public import HarmonicMap.SixSphere.SelfWDSixth
public import HarmonicMap.SixSphere.SelfWDSeventh
public import HarmonicMap.SixSphere.SelfWDTinyBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two diagonal bounds on the seven height intervals

III.4E.3 of `main.tex`. Both adjacent rows apply at a shared
endpoint because the charge for Q can be chosen in either way.
-/

public section

namespace HarmonicMap

/-- All entries of (WJ3), with the even and odd entries in each row paired. -/
theorem self_wd_table {r x R l y P j : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (he : r ^ 2 = 1 - x)
    (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hp : 0 ≤ P) (hj : j ^ 2 ≤ 0.1104 * P)
    (hb : R + P + 1.63 * l ≤ min (1 - 0.414 * y) (1.825 - 1.568 * y)) :
    let Q := 62.5 * j * (Real.sqrt (l * x) + 0.369 * Real.sqrt R)
    let E := selfWDD false r R l y (Q ^ 2 / 8)
    let O := selfWDD true r R l y (Q ^ 2 / 8)
    (0 ≤ x → x ≤ 0.025 → 11.26 + 28 * P + 11 * P ^ 2 ≤ E ∧ 9 + 66 * P ≤ O) ∧
    (0.025 ≤ x → x ≤ 0.1 → 11.26 + 26 * P + 11 * P ^ 2 ≤ E ∧ 9 + 60 * P ≤ O) ∧
    (0.1 ≤ x → x ≤ 0.4 → 4.8 + 13.6 * P + 14.68 * P ^ 2 ≤ E ∧ 9 + 34 * P ≤ O) ∧
    (0.4 ≤ x → x ≤ 0.5 → 4.8 ≤ E ∧ 9 ≤ O) ∧
    (0.5 ≤ x → x ≤ 0.7 → 4.8 ≤ E ∧ 22.8 ≤ O) ∧
    (0.7 ≤ x → x ≤ 0.8 → 3.26 ≤ E ∧ 26 ≤ O) ∧
    (0.8 ≤ x → x ≤ 1 → 3.26 ≤ E ∧ 32.6 ≤ O) := by
  intro Q E O
  have hm : P + R ≤ 1 - 1.63 * l := by linarith only [(le_min_iff.mp hb).1, hy]
  have hp' : P ≤ 1 := by linarith only [hm, hR, hl]
  have hx' : x ≤ 1 := by linarith only [sq_nonneg r, he]
  have hz : Q ^ 2 / 8 ≤ 8 := by
    obtain ⟨h, h'⟩ := self_wh_q l x R P j hl hx hR hp hl' hx' hm hj
    change Q ^ 2 ≤ _ at h
    linarith only [h, h']
  have h₁ : Q ^ 2 / 8 ≤ P * (11.02 * R + 162 * (1 - r ^ 2) * l) + 0 := by
    rw [he, sub_sub_cancel, add_zero]
    exact (self_wd_charge j l x R P hl hx hR hp hj).1
  have h₂ : Q ^ 2 / 8 ≤ P * (14.68 * R + 108 * (1 - r ^ 2) * l) + 0 := by
    rw [he, sub_sub_cancel, add_zero]
    exact (self_wd_charge j l x R P hl hx hR hp hj).2
  have h₃ : Q ^ 2 / 8 ≤ P * (0 * R + 0 * l) + 8 := by simpa using hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha hb'
    have hL : 0.987 ≤ r := (sq_le_sq₀ (by norm_num) hr.le).mp (by linarith only [he, hb'])
    have hU : r ≤ 1 := (sq_le_sq₀ hr.le (by norm_num)).mp (by linarith only [he, ha])
    constructor
    · exact self_wd_apply false (h := 11)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₁
        (self_wd_first_even r hL hU)
    · simpa only [zero_mul, add_zero] using self_wd_apply true (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₁
        (self_wd_first_odd r hL hU)
  · intro ha hb'
    have hL : 0.948 ≤ r := (sq_le_sq₀ (by norm_num) hr.le).mp (by linarith only [he, hb'])
    have hU : r ≤ 0.988 := (sq_le_sq₀ hr.le (by norm_num)).mp (by linarith only [he, ha])
    constructor
    · exact self_wd_apply false (h := 11)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₁
        (self_wd_second_even r hL hU)
    · simpa only [zero_mul, add_zero] using self_wd_apply true (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₁
        (self_wd_second_odd r hL hU)
  · intro ha hb'
    have hL : 0.774 ≤ r := (sq_le_sq₀ (by norm_num) hr.le).mp (by linarith only [he, hb'])
    have hU : r ≤ 0.949 := (sq_le_sq₀ hr.le (by norm_num)).mp (by linarith only [he, ha])
    constructor
    · exact self_wd_apply false (h := 14.68)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₂
        (self_wd_third_even r hL hU)
    · simpa only [zero_mul, add_zero] using self_wd_apply true (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₂
        (self_wd_third_odd r hL hU)
  · intro ha hb'
    have hL : 0.707 ≤ r := (sq_le_sq₀ (by norm_num) hr.le).mp (by linarith only [he, hb'])
    have hU : r ≤ 0.775 := (sq_le_sq₀ hr.le (by norm_num)).mp (by linarith only [he, ha])
    constructor
    · simpa only [zero_mul, add_zero] using self_wd_apply false (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₂
        (self_wd_fourth_even r hL hU)
    · simpa only [zero_mul, add_zero] using self_wd_apply true (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₂
        (self_wd_fourth_odd r hL hU)
  · intro ha hb'
    have hL : 0.547 ≤ r := (sq_le_sq₀ (by norm_num) hr.le).mp (by linarith only [he, hb'])
    have hU : r ≤ 0.708 := (sq_le_sq₀ hr.le (by norm_num)).mp (by linarith only [he, ha])
    constructor
    · simpa only [zero_mul, add_zero] using self_wd_apply false (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₂
        (self_wd_fifth_even r hL hU)
    · simpa only [zero_mul, add_zero] using self_wd_apply true (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₂
        (self_wd_fifth_odd r hL hU)
  · intro ha hb'
    have hL : 0.447 ≤ r := (sq_le_sq₀ (by norm_num) hr.le).mp (by linarith only [he, hb'])
    have hU : r ≤ 0.548 := (sq_le_sq₀ hr.le (by norm_num)).mp (by linarith only [he, ha])
    constructor
    · simpa only [zero_mul, add_zero] using self_wd_apply false (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₃
        (self_wd_sixth_even r hL hU)
    · simpa only [zero_mul, add_zero] using self_wd_apply true (h := 0)
        hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₃
        (self_wd_sixth_odd r hL hU)
  · intro ha _
    have hU : r ≤ 0.448 := (sq_le_sq₀ hr.le (by norm_num)).mp (by linarith only [he, ha])
    rcases le_or_gt 0.1 r with hL | ht
    · constructor
      · simpa only [zero_mul, add_zero] using self_wd_apply false (h := 0)
          hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₃
          (self_wd_seventh_even r hL hU)
      · simpa only [zero_mul, add_zero] using self_wd_apply true (h := 0)
          hr hl hl' hp hp' (by norm_num) (by norm_num) hb h₃
          (self_wd_seventh_odd r hL hU)
    · have hr' : r ≤ 0.10 := by linarith only [ht]
      have hR' : R ≤ 1 := by linarith only [hm, hp, hl]
      exact ⟨le_trans (by norm_num : (3.26 : ℝ) ≤ 800)
        (self_wd_tiny_bound false hr hr' hR' hl' hy' hz).le,
        le_trans (by norm_num : (32.6 : ℝ) ≤ 800)
          (self_wd_tiny_bound true hr hr' hR' hl' hy' hz).le⟩

end HarmonicMap
