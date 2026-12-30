module

public import HarmonicMap.SixSphere.SelfWJUniform
public import HarmonicMap.SixSphere.SelfWJEarly
public import HarmonicMap.SixSphere.SelfWJMiddle
public import HarmonicMap.SixSphere.SelfWJLate
import Mathlib.Tactic.Linarith

/-!
# Height ranges for the moment multipliers

III.4E.1 and III.4E.4 of main.tex. Squaring the rational endpoints
transfers the radius certificates to squared height. Only the reciprocal
estimate requires a nonzero radius.
-/

public section

namespace HarmonicMap

/-- Both uniform bounds and all five rows of (WJ2). -/
theorem self_wj_two {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (he : r ^ 2 = 1 - x) :
    selfWJA r ≤ 84.2 ^ 2 ∧
    (0.5 ≤ x → 0 < r → 0.0085 * selfWJA r ≤ 12 / r ^ 2 - 11.26) ∧
    (0 ≤ x → x ≤ 0.025 → selfWJA r ≤ 3844 ∧ selfWJB r ≤ 7396) ∧
    (0.025 ≤ x → x ≤ 0.1 → selfWJA r ≤ 3500 ∧ selfWJB r ≤ 6100) ∧
    (0.1 ≤ x → x ≤ 0.4 → selfWJA r ≤ 1850 ∧ selfWJB r ≤ 2750) ∧
    (0.4 ≤ x → x ≤ 0.5 → selfWJA r ≤ 1150) ∧
    (0.5 ≤ x → x ≤ 0.8 → selfWJA r ≤ 4500) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : r ≤ 1 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, hx])
    exact (self_wj_global r hr hu).trans (by norm_num)
  · intro ha hp
    have hu : r ≤ 0.708 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos hp 2), add_comm]
    exact (self_wj_weight r hr hu).trans (by norm_num)
  · intro ha hb
    have hl : 0.987 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 1 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact ⟨(self_wj_a_first r hl hu).trans (by norm_num),
      (self_wj_b_first r hl hu).trans (by norm_num)⟩
  · intro ha hb
    have hl : 0.948 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.988 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact ⟨(self_wj_a_second r hl hu).trans (by norm_num),
      (self_wj_b_second r hl hu).trans (by norm_num)⟩
  · intro ha hb
    have hl : 0.774 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.949 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact ⟨(self_wj_a_third r hl hu).trans (by norm_num),
      (self_wj_b_third r hl hu).trans (by norm_num)⟩
  · intro ha hb
    have hl : 0.707 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.775 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact (self_wj_a_fourth r hl hu).trans (by norm_num)
  · intro ha hb
    have hl : 0.447 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.708 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact (self_wj_a_fifth r hl hu).trans (by norm_num)

/-- The seven finer upper bounds used in (WH12) and (WH14). -/
theorem self_wj_refined {r x : ℝ} (hr : 0 ≤ r) (he : r ^ 2 = 1 - x) :
    (0.5 ≤ x → x ≤ 0.6 → selfWJA r ≤ 2000) ∧
    (0.6 ≤ x → x ≤ 0.65 → selfWJA r ≤ 2525) ∧
    (0.65 ≤ x → x ≤ 0.7 → selfWJA r ≤ 3090) ∧
    (0.7 ≤ x → x ≤ 0.75 → selfWJA r ≤ 3690) ∧
    (0.75 ≤ x → x ≤ 0.8 → selfWJA r ≤ 4310) ∧
    (0.8 ≤ x → x ≤ 0.85 → selfWJA r ≤ 4950) ∧
    (0.85 ≤ x → x ≤ 0.9 → selfWJA r ≤ 5620) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha hb
    have hl : 0.632 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.708 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact self_wj_at_sixty r hl hu
  · intro ha hb
    have hl : 0.591 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.633 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact self_wj_at_sixty_five r hl hu
  · intro ha hb
    have hl : 0.547 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.592 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact self_wj_at_seventy r hl hu
  · intro ha hb
    have hl : 0.5 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.548 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact self_wj_at_seventy_five r hl hu
  · intro ha hb
    have hl : 0.447 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.501 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact self_wj_at_eighty r hl hu
  · intro ha hb
    have hl : 0.387 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.448 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact self_wj_at_eighty_five r hl hu
  · intro ha hb
    have hl : 0.316 ≤ r := (sq_le_sq₀ (by norm_num) hr).mp (by linarith only [he, hb])
    have hu : r ≤ 0.388 := (sq_le_sq₀ hr (by norm_num)).mp (by linarith only [he, ha])
    exact self_wj_at_ninety r hl hu

end HarmonicMap
