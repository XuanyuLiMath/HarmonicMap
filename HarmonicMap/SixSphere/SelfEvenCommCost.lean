module

public import HarmonicMap.SixSphere.SelfEvenTenRates

/-!
# Uniform price of the projected scalar and skew pairing

III.3C.4, `main.tex` lines 12764–12864. The commutator contributes
to the off-diagonal and mixed diagonal terms. The trace also pays
for the interaction with the zonal amplitude.
-/

public section

namespace HarmonicMap

/-- Charge the entire signed pairing, including the factor two. -/
theorem self_even_comm_cost {m d q P D O I X Y : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) (hd : 0 ≤ d) (hd' : d ≤ 41.34)
    (hq : 0 ≤ q) (hq' : q ≤ 49.48) (hP : 0 ≤ P) (hD : 0 ≤ D) (hO : 0 ≤ O)
    (hI : I = 2 / 121 * (-q * X) + (2 / 63 - 16 / 847) * Y)
    (hX : |X| ≤ 20.41 * m ^ 2 * O ^ 2 + Real.sqrt 2352 * m ^ 2 * D * O)
    (hY : Y ≤ d * (Real.sqrt (7 / 6) * P * Real.sqrt 21 * m * O) +
      q * (Real.sqrt 147 * m ^ 2 * D * O)) :
    let h := (176 : ℝ) / 9
    let K := 27.636 + 20.5 * m
    let u := m / 0.243
    2 * h * I / K ≤ 1.185 * u * O ^ 2 + 3.39 * u * D * O + 2 * (0.46 * u) * P * O := by
  intro h K u
  let z := (2 : ℝ) / 63 - 16 / 847
  have hK : 0 ≤ K := by unfold K; positivity
  let U := 20.41 * m ^ 2 * O ^ 2 + Real.sqrt 2352 * m ^ 2 * D * O
  let W := d * (Real.sqrt (7 / 6) * P * Real.sqrt 21 * m * O) + q * (Real.sqrt 147 * m ^ 2 * D * O)
  have hu : -X ≤ U := (neg_le_abs X).trans hX
  have he : I ≤ 2 * q / 121 * U + z * W := by
    rw [hI]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 2 / 63 - 16 / 847))
    linarith only [mul_le_mul_of_nonneg_left hu hq]
  obtain ⟨-, h₁, h₂⟩ := self_even_ten_rates hm hm' hq hq'
  have h₃ := self_even_ten_trace_rate hm hd hd'
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by unfold h; positivity : 0 ≤ 2 * h)) hK).trans ?_
  calc
    _ = 2 * h * (2 * q / 121 * 20.41) * m ^ 2 / K * O ^ 2 +
        2 * h * (2 * q / 121 * Real.sqrt 2352 + z * q * Real.sqrt 147) * m ^ 2 / K * D * O +
        2 * (h * z * Real.sqrt (7 / 6) * d * Real.sqrt 21 * m / K) * P * O := by
      unfold U W
      ring
    _ ≤ _ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg O))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hD) hO))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 2)) hP) hO)

end HarmonicMap
