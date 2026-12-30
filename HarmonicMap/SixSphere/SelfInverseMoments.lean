module

public import HarmonicMap.SixSphere.InverseMoments
public import HarmonicMap.SixSphere.SelfLengthBeta

/-!
# Inverse moments for the six-sphere self-map

III.1.8, `main.tex` lines 6299–6318. Split at the unit axis to avoid paying the
largest value of the factor `b` at the smallest effective rank.
-/

public section

namespace HarmonicMap

private theorem self_inverse_rows {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.963) (hd : spread x ≤ 1.51)
    {m n r t η c : ℝ} (hm : 2 < m) (hn : 2 < n)
    (hk : m ≤ 7 / (1 + spread x)) (hk' : ∀ i, 1 ≤ x i → n ≤ kVal x i)
    (hr : chiRatioBound m ≤ r) (ht : chiRatioBound n ≤ t)
    (hrη : r ≤ 1 + η) (htη : t ≤ 1 + η) (hrc : r ≤ 18 * c) (htc : 1.237 * t ≤ 18 * c) :
    (∀ i, lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2) ∧
      ∀ i, lengthNuDiag x i ≤ 18 * c * lengthGamma x i ^ 4 := by
  suffices ∀ i, ∃ p, 2 < p ∧ p ≤ kVal x i ∧ chiRatioBound p ≤ 1 + η ∧
      bVal (x i) * chiRatioBound p ≤ 18 * c by
    constructor
    · intro i
      obtain ⟨p, hp, hpi, hχ, _⟩ := this i
      exact chi_row_wide hx hsum hd i hp hpi hχ
    · intro i
      obtain ⟨p, hp, hpi, _, hν⟩ := this i
      exact nuDiag_row_wide hx hsum hd i hp hpi hν
  intro i
  rcases le_total (x i) 1 with hi | hi
  · have hbase := spread_nonneg x
    have hki := kVal_ge_k0 hx i (by
      nlinarith [mul_nonneg hbase (hx i)])
    refine ⟨m, hm, hk.trans hki, hr.trans hrη, ?_⟩
    exact (mul_le_of_le_one_left (chiRatioBound_nonneg hm.le)
      (bVal_le_one (hx i) hi)).trans (hr.trans hrc)
  · have hb : bVal (x i) ≤ 1.237 := by
      apply bVal_le (hx i)
      nlinarith [hX i, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hX i))]
    exact ⟨n, hn, hk' i hi, ht.trans htη,
      (mul_le_mul hb ht (chiRatioBound_nonneg hn.le) (by norm_num)).trans htc⟩

private theorem self_rank_four {x : Fin 7 → ℝ} (hX : ∀ i, x i ≤ 2.963)
    (hd : spread x ≤ 1.51) (i : Fin 7) (hi : 1 ≤ x i) : 4 ≤ kVal x i := by
  apply kVal_ge
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hX i))]

private theorem self_rank_five {x : Fin 7 → ℝ} (hX : ∀ i, x i ≤ 2.963)
    (hd : spread x ≤ 0.75) (i : Fin 7) (hi : 1 ≤ x i) : 5 ≤ kVal x i := by
  apply kVal_ge
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hX i))]

/-- **III.1.8, (INV)**. The three determinant tests before the first spread reduction.
The conclusions overlap at the endpoints. -/
theorem self_inverse_moment_table {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.963) {s : ℝ} (hs : 0.704 ≤ s) :
    (spread x ≤ 0.75 → IsInverseMomentConstant s x 0.120) ∧
    (spread x ≤ 1.35 → IsInverseMomentConstant s x 0.164) ∧
    (spread x ≤ 1.51 → IsInverseMomentConstant s x 0.213) := by
  have hpos : 0 < 1 + spread x := by linarith [spread_nonneg x]
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hw : spread x ≤ 1.51 := by linarith
    obtain ⟨hχ, hν⟩ := self_inverse_rows hx hsum hX hw (η := 0.186) (c := 0.076)
      (by norm_num) (by norm_num) (by rw [le_div_iff₀ hpos]; linarith)
      (self_rank_five hX hd) self_chiRatioBound_four chiRatioBound_r2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact isInverseMomentConstant_of_wide hx hsum hw (by norm_num) (by norm_num)
      hχ hν (by norm_num) (by linarith) (by linarith)
  · intro hd
    have hw : spread x ≤ 1.51 := by linarith
    obtain ⟨hχ, hν⟩ := self_inverse_rows hx hsum hX hw (η := 0.50) (c := 0.084)
      (by norm_num) (by norm_num) (by rw [le_div_iff₀ hpos]; linarith)
      (self_rank_four hX hw) chiRatioBound_r1 self_chiRatioBound_four
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact isInverseMomentConstant_of_wide hx hsum hw (by norm_num) (by norm_num)
      hχ hν (by norm_num) (by linarith) (by linarith)
  · intro hd
    obtain ⟨hχ, hν⟩ := self_inverse_rows hx hsum hX hd (η := 0.856) (c := 0.104)
      (by norm_num) (by norm_num) (by rw [le_div_iff₀ hpos]; linarith)
      (self_rank_four hX hd) self_chiRatioBound_wide self_chiRatioBound_four
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact isInverseMomentConstant_of_wide hx hsum hd (by norm_num) (by norm_num)
      hχ hν (by norm_num) (by linarith) (by linarith)

end HarmonicMap
