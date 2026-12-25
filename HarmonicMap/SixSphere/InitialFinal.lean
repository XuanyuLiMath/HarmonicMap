module

public import HarmonicMap.Defs.SixSphere

/-!
# II.1: the scalar steps around (E.4) and (E.1)

`main.tex` lines 972–979 and 1202–1205.
-/

@[expose] public section

namespace HarmonicMap

/-- `μ = B / c ≤ .073 r` and `B / t < .13`, from (E.4) with `a_6 < .4358` (`main.tex` lines
972–979). -/
theorem mean_scalar {j E B c T : ℝ} (hj : 1 ≤ j) (hB : 0 ≤ B) (hc : c = 1 - B) (hc0 : 0 < c)
    (hT : T = E - 6 * c) (hT0 : 0 ≤ T) (hE : 6 < E)
    (h : E * B * ((504 + 144 * j) / 81) ≤ (355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E) * T) :
    B / c ≤ 0.073 * (E / c - 6) ∧ B / (E - 6) < 0.13 := by
  have h1 : E * B ≤ 0.4358 * T := by
    have h2 : (355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E) * T
        ≤ 0.4358 * ((504 + 144 * j) / 81) * T := by
      refine mul_le_mul_of_nonneg_right ?_ hT0
      nlinarith
    have h3 : 0 < (504 + 144 * j) / 81 := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    linarith
  refine ⟨?_, ?_⟩
  · have h2 : 0.073 * (E / c - 6) = 0.073 * T / c := by rw [hT]; field_simp
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ hc0.le
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- For `E ≤ 6` the mean bound forces `E = 6 (1 - B)` (`main.tex` lines 972–975). -/
theorem energy_eq_of_le_six {j E B : ℝ} (hj : 1 ≤ j) (hB : 0 ≤ B) (hB1 : 0 < 1 - B) (hE0 : 0 ≤ E)
    (hE : E ≤ 6) (hT0 : 0 ≤ E - 6 * (1 - B))
    (h : E * B * ((504 + 144 * j) / 81)
      ≤ (355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E) * (E - 6 * (1 - B))) :
    E ≤ 6 * (1 - B) := by
  have hK : 0 < 355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E := by nlinarith
  have hw : 0 < (504 + 144 * j) / 81 - (355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E) := by
    nlinarith
  have h1 : (1 - B) * ((355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E) * (6 - E))
      + B * (E * ((504 + 144 * j) / 81
        - (355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E))) ≤ 0 := by
    linarith
  have h2 := mul_nonneg hB1.le (mul_nonneg hK.le (sub_nonneg.mpr hE))
  have h3 := mul_nonneg hB (mul_nonneg hE0 hw.le)
  have h4 : (1 - B) * ((355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E) * (6 - E)) = 0 := by
    linarith
  have h5 : E = 6 := by
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linarith
    · rcases mul_eq_zero.mp h5 with h6 | h6 <;> linarith
  have h6 : B = 0 := by
    have h7 : B * (E * ((504 + 144 * j) / 81
        - (355 / 72 + 25 / 27 * j - (21 + 11 * j) / 81 * E))) = 0 := by linarith
    rcases mul_eq_zero.mp h7 with h8 | h8
    · exact h8
    · rcases mul_eq_zero.mp h8 with h9 | h9 <;> linarith
  rw [h5, h6]; norm_num

/-- The remaining bounds of (E.1), from `r < 4/3` (`main.tex` lines 1205–1208). -/
theorem initial_final {s B E : ℝ} {x : Fin 7 → ℝ} (hB1 : 0 < 1 - B)
    (hx : Antitone x) (hx0 : ∀ i, 0 ≤ x i) (hsx : ∑ i, x i = 7) (hE : 6 < E)
    (hr : E / (1 - B) - 6 < 4 / 3)
    (hμ : B / (1 - B) ≤ 0.073 * (E / (1 - B) - 6)) (hs : 8 * (1 - B - s) ≤ E - 6 * (1 - B))
    (h1 : s * x 0 < 0.2943 * E) (h2 : s * x 0 + s * x 1 < 0.55 * E) :
    0.759 < s ∧ (1 - s) / s < 0.318 ∧ (E - 6 + 6 * B) / s < 1.6 ∧ x 0 < 2.6 ∧ spread x < 1.35 := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - B := ⟨_, rfl⟩
  rw [← hc] at hB1 hr hμ hs
  have hE' : E < 22 / 3 * c := by
    have h3 : E / c < 22 / 3 := by linarith
    rwa [div_lt_iff₀ hB1] at h3
  have hμ' : B ≤ 0.073 * (E - 6 * c) := by
    have h3 : 0.073 * (E / c - 6) = 0.073 * (E - 6 * c) / c := by field_simp
    rw [h3] at hμ
    exact (div_le_div_iff_of_pos_right hB1).mp hμ
  have hs1 : 0.759 < s := by nlinarith
  have hs0 : 0 < s := by linarith
  have h88 : E < 8.8 * s := by linarith
  have hx1 : x 0 < 2.59 := by
    refine lt_of_mul_lt_mul_left ?_ hs0.le
    linarith
  have hx2 : x 0 + x 1 < 4.84 := by
    refine lt_of_mul_lt_mul_left ?_ hs0.le
    linarith
  refine ⟨hs1, ?_, ?_, by linarith, ?_⟩
  · rw [div_lt_iff₀ hs0]; linarith
  · rw [div_lt_iff₀ hs0]; linarith
  · simp only [spread, Fin.sum_univ_seven] at hsx ⊢
    have a1 := hx (show (0 : Fin 7) ≤ 1 by decide)
    have a2 := hx (show (1 : Fin 7) ≤ 2 by decide)
    have a3 := hx (show (2 : Fin 7) ≤ 3 by decide)
    have a4 := hx (show (3 : Fin 7) ≤ 4 by decide)
    have a5 := hx (show (4 : Fin 7) ≤ 5 by decide)
    have a6 := hx (show (5 : Fin 7) ≤ 6 by decide)
    have b3 := hx0 3
    have b4 := hx0 4
    have b5 := hx0 5
    have b6 := hx0 6
    -- `∑ x_i² ≤ ∑ x_i v_i ≤ ∑ v_i²` for `v = (2.59, 2.25, 2.16, 0, 0, 0, 0)`
    have c1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2
        ≤ 2.59 * x 0 + 2.25 * x 1 + 2.16 * x 2 := by
      have d0 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr hx1.le)
      have d1 := mul_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr hx2.le)
      have d2 : 0 ≤ (x 2 - x 3) * (7 - x 0 - x 1 - x 2) :=
        mul_nonneg (sub_nonneg.mpr a3) (by linarith)
      have d3 : 0 ≤ (x 3 - x 4) * (7 - x 0 - x 1 - x 2 - x 3) :=
        mul_nonneg (sub_nonneg.mpr a4) (by linarith)
      have d4 : 0 ≤ (x 4 - x 5) * (7 - x 0 - x 1 - x 2 - x 3 - x 4) :=
        mul_nonneg (sub_nonneg.mpr a5) (by linarith)
      have d5 : 0 ≤ (x 5 - x 6) * (7 - x 0 - x 1 - x 2 - x 3 - x 4 - x 5) :=
        mul_nonneg (sub_nonneg.mpr a6) (by linarith)
      have d6 : 0 ≤ x 6 * (7 - x 0 - x 1 - x 2 - x 3 - x 4 - x 5 - x 6) :=
        mul_nonneg b6 (by linarith)
      linarith
    have c2 : 2.59 * x 0 + 2.25 * x 1 + 2.16 * x 2 ≤ 16.4362 := by linarith
    rw [div_lt_iff₀ (by norm_num)]
    linarith

end HarmonicMap
