module

public import HarmonicMap.SixSphere.SelfWGSmall
public import HarmonicMap.SixSphere.SelfWGTests
public import HarmonicMap.SixSphere.SelfWGRow1
public import HarmonicMap.SixSphere.SelfWGRow2
public import HarmonicMap.SixSphere.SelfWGRow3
public import HarmonicMap.SixSphere.SelfWGRow4
public import HarmonicMap.SixSphere.SelfWGRow5
public import HarmonicMap.SixSphere.SelfWGRow6
public import HarmonicMap.SixSphere.SelfWGRow7
public import HarmonicMap.SixSphere.SelfWGRow8
public import HarmonicMap.SixSphere.SelfWGRow9
public import HarmonicMap.SixSphere.SelfWGRow10
public import HarmonicMap.SixSphere.SelfWGRow11
public import HarmonicMap.SixSphere.SelfWGRow12
public import HarmonicMap.SixSphere.SelfWGRow13
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The first-mode estimates on all thirteen intervals

III.4G.2 of `main.tex`. Apply (WH14)–(WH17) at the same squared height.
Shared endpoints are assigned to the interval on the left, as in (WH12).
-/

public section

namespace HarmonicMap

private theorem wg_interval_1 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₁ : x ≤ 0.025) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_1 hx h₁
  obtain ⟨hA, hB⟩ :=
    (self_wj_two hr'.le hx hr).2.2.1 hx h₁
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hJ₂ := (le_min_iff.mp hJ).2.trans (mul_le_mul_of_nonneg_right hB hP)
  obtain ⟨hu, hus, hJu, hku⟩ := self_wg_small J s P 3844 7396 2.85 hP (by norm_num)
    (by norm_num) (by norm_num) hJ₁ hJ₂
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 3844 (J ^ 2 / 3844) 2.85 0.083 0.086
    0.50 2 8.5 12 13.79 15.75 5 12 0 0 3.4
    hu hus hJu hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_1
  · unfold selfWDHO
    rw [ite_eq_left (show x ≤ 0.1 by linarith only [h₁])]
    ring
  · unfold selfWDHE
    rw [ite_eq_left (show x ≤ 0.1 by linarith only [h₁])]
  · exact (le_max_left _ _).trans (self_wh_one_phi hpos (sub_le_self _ hx)).1

private theorem wg_interval_2 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.025 < x) (h₁ : x ≤ 0.10) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_2 h₀.le h₁
  obtain ⟨hA, hB⟩ :=
    (self_wj_two hr'.le hx hr).2.2.2.1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hJ₂ := (le_min_iff.mp hJ).2.trans (mul_le_mul_of_nonneg_right hB hP)
  obtain ⟨hu, hus, hJu, hku⟩ := self_wg_small J s P 3500 6100 3.15 hP (by norm_num)
    (by norm_num) (by norm_num) hJ₁ hJ₂
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 3500 (J ^ 2 / 3500) 3.15 0.076 0.084
    0.50 2 9.5 13 14.12 19.06 5 12 0 0 3.4
    hu hus hJu hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_2
  · unfold selfWDHO
    rw [ite_eq_left (show x ≤ 0.1 by linarith only [h₁])]
    ring
  · unfold selfWDHE
    rw [ite_eq_left (show x ≤ 0.1 by linarith only [h₁])]
  · exact (le_max_left _ _).trans (self_wh_one_phi hpos (sub_le_self _ hx)).1

private theorem wg_interval_3 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.10 < x) (h₁ : x ≤ 0.25) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_3 h₀.le h₁
  have hA : selfWJA r ≤ 1850 :=
    (self_wj_two hr'.le hx hr).2.2.2.2.1 (by linarith only [h₀]) (by linarith only [h₁]) |>.1
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 1850 s 1.07 0.068 0.083
    0.60 1.67 10.5 15 15.53 21.06 3.65 9 0 0 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_3
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.4 by linarith only [h₁])]
    ring
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.5 by linarith only [h₁])]
  · exact (le_max_left _ _).trans (self_wh_one_phi hpos (sub_le_self _ hx)).1

private theorem wg_interval_4 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.25 < x) (h₁ : x ≤ 0.40) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_4 h₀.le h₁
  have hA : selfWJA r ≤ 1850 :=
    (self_wj_two hr'.le hx hr).2.2.2.2.1 (by linarith only [h₀]) (by linarith only [h₁]) |>.1
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 1850 s 1.07 0.066 0.098
    0.60 1.67 11 16 15.80 22.80 3.65 9 0 0 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_4
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.4 by linarith only [h₁])]
    ring
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.5 by linarith only [h₁])]
  · exact (le_max_left _ _).trans (self_wh_one_phi hpos (sub_le_self _ hx)).1

private theorem wg_interval_5 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.40 < x) (h₁ : x ≤ 0.50) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_5 h₀.le h₁
  have hA : selfWJA r ≤ 1150 :=
    (self_wj_two hr'.le hx hr).2.2.2.2.2.1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 1150 s 1.07 0.067 0.110
    0.60 1.67 11 16.5 15.55 23.40 3.5 9 0.5 0 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_5
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.5 by linarith only [h₁])]
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.5 by linarith only [h₁])]
  · exact (le_max_left _ _).trans (self_wh_one_phi hpos (sub_le_self _ hx)).1

private theorem wg_interval_6 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.50 < x) (h₁ : x ≤ 0.60) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_6 h₀.le h₁
  have hA : selfWJA r ≤ 2000 :=
    (self_wj_refined hr'.le hr).1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 2000 s 1.07 0.070 0.125
    0.60 1.67 11 16.8 15.34 23.82 3 8.5 1.15 0 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_6
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.7 by linarith only [h₁])]
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · exact (le_max_left _ _).trans (self_wh_one_phi hpos (sub_le_self _ hx)).1

private theorem wg_interval_7 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.60 < x) (h₁ : x ≤ 0.65) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_7 h₀.le h₁
  have hA : selfWJA r ≤ 2525 :=
    (self_wj_refined hr'.le hr).2.1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 2525 s 1.07 0.077 0.134
    0.60 1.67 11 16.8 15 23.82 3 8.5 1.15 0 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_7
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.7 by linarith only [h₁])]
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · exact (le_max_left _ _).trans (self_wh_one_phi hpos (sub_le_self _ hx)).1

private theorem wg_interval_8 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.65 < x) (h₁ : x ≤ 0.70) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_8 h₀.le h₁
  have hA : selfWJA r ≤ 3090 :=
    (self_wj_refined hr'.le hr).2.2.1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 3090 s 1.07 0.081 0.143
    0.60 1.67 11 16.8 14.87 23.92 3 8.5 1.15 0.71 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_8
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.7 by linarith only [h₁])]
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · exact self_wg_gain hx hpos (by linarith only [h₀])

private theorem wg_interval_9 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.70 < x) (h₁ : x ≤ 0.75) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_9 h₀.le h₁
  have hA : selfWJA r ≤ 3690 :=
    (self_wj_refined hr'.le hr).2.2.2.1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 3690 s 1.07 0.086 0.153
    0.60 1.67 11.1 16.7 14.67 23.95 3.3 8.5 1.1 1.66 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_9
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.7 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.75 by linarith only [h₁])]
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · exact self_wg_gain hx hpos (by linarith only [h₀])

private theorem wg_interval_10 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.75 < x) (h₁ : x ≤ 0.80) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_10 h₀.le h₁
  have hA : selfWJA r ≤ 4310 :=
    (self_wj_refined hr'.le hr).2.2.2.2.1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 4310 s 1.07 0.092 0.164
    0.65 1.54 11.4 16.2 14.88 22.88 3.85 8.5 1 3.90 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_10
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.7 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.75 by linarith only [h₀]),
      ite_eq_left (show x ≤ 0.8 by linarith only [h₁])]
    ring
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · have hδ := (self_wh_one_phi hpos (sub_le_self _ hx)).2.1 (by linarith only [h₀])
    linarith only [hδ]

private theorem wg_interval_11 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.80 < x) (h₁ : x ≤ 0.85) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_11 h₀.le h₁
  have hA : selfWJA r ≤ 4950 :=
    (self_wj_refined hr'.le hr).2.2.2.2.2.1 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 4950 s 1.07 0.099 0.176
    0.75 1.34 12 15.5 15.48 21.14 4.75 8.5 1 7.50 3.4
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_11
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.7 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.75 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.8 by linarith only [h₀])]
    ring
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · have hδ := (self_wh_one_phi hpos (sub_le_self _ hx)).2.2.1 (by linarith only [h₀])
    linarith only [hδ]

private theorem wg_interval_12 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.85 < x) (h₁ : x ≤ 0.90) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_12 h₀.le h₁
  have hA : selfWJA r ≤ 5620 :=
    (self_wj_refined hr'.le hr).2.2.2.2.2.2 (by linarith only [h₀]) (by linarith only [h₁])
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 5620 s 1.07 0.107 0.188
    0.85 1.18 12.5 14.5 16.05 19.66 4.75 8.5 1 14.60 4.9
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_12
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.7 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.75 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.8 by linarith only [h₀])]
    ring
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · have hδ := (self_wh_one_phi hpos (sub_le_self _ hx)).2.2.2.1 (by linarith only [h₀])
    linarith only [hδ]

private theorem wg_interval_13 {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (h₀ : 0.90 < x) (h₁ : x ≤ 1) : selfWGThirteen x r R l p P s j J := by
  have hP := hj.trans (le_min_iff.mp hj').1
  have hpos : 0 < 1 - x := hr ▸ (by positivity : 0 < r ^ 2)
  obtain ⟨ha, _, hc, hc', hE, hO, hD, hG⟩ := self_wg_row_13 h₀.le h₁
  have hA : selfWJA r ≤ 7090 := by
    linarith only [(self_wj_two hr'.le hx hr).1]
  have hJ₁ := (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right hA hs)
  have hku : 1.07 * s ≤ 5.5 * P := by linarith only [hs', hP]
  refine self_wg_apply hx hr hR hl hl' hb hs hj hj' 7090 s 1.07 0.115 0.214
    1.10 0.91 13.8 13 17.98 17.20 4.75 8.5 1 30 4.9
    hs le_rfl hJ₁ hku (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hc hc' hE hO hD hG ?_ ?_ ?_ self_wg_tests_13
  · unfold selfWDHO
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.4 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.7 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.75 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.8 by linarith only [h₀])]
    ring
  · unfold selfWDHE
    rw [ite_eq_right (show ¬x ≤ 0.1 by linarith only [h₀]),
      ite_eq_right (show ¬x ≤ 0.5 by linarith only [h₀])]
  · have hδ := (self_wh_one_phi hpos (sub_le_self _ hx)).2.2.2.2 (by linarith only [h₀])
    linarith only [hδ]

/-- (WH13) with the exact mean charges, including the case of zero strong mass. -/
theorem self_wg_thirteen {x r R l p P s j J : ℝ} (hx : 0 ≤ x)
    (hr : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1)
    (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2) (hs : 0 ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ min P (1.44 * s))
    (hr' : 0 < r) (hs' : s ≤ 5.13 * P)
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P)) :
    selfWGThirteen x r R l p P s j J := by
  rcases le_or_gt x 0.025 with h | h1
  · exact wg_interval_1 hx hr hR hl hl' hb hs hj hj' hr' hJ h
  rcases le_or_gt x 0.10 with h | h2
  · exact wg_interval_2 hx hr hR hl hl' hb hs hj hj' hr' hJ h1 h
  rcases le_or_gt x 0.25 with h | h3
  · exact wg_interval_3 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h2 h
  rcases le_or_gt x 0.40 with h | h4
  · exact wg_interval_4 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h3 h
  rcases le_or_gt x 0.50 with h | h5
  · exact wg_interval_5 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h4 h
  rcases le_or_gt x 0.60 with h | h6
  · exact wg_interval_6 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h5 h
  rcases le_or_gt x 0.65 with h | h7
  · exact wg_interval_7 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h6 h
  rcases le_or_gt x 0.70 with h | h8
  · exact wg_interval_8 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h7 h
  rcases le_or_gt x 0.75 with h | h9
  · exact wg_interval_9 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h8 h
  rcases le_or_gt x 0.80 with h | h10
  · exact wg_interval_10 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h9 h
  rcases le_or_gt x 0.85 with h | h11
  · exact wg_interval_11 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h10 h
  rcases le_or_gt x 0.90 with h | h12
  · exact wg_interval_12 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h11 h
  have h : x ≤ 1 := by linarith only [hr, sq_nonneg r]
  exact wg_interval_13 hx hr hR hl hl' hb hs hj hj' hr' hs' hJ h12 h

end HarmonicMap
