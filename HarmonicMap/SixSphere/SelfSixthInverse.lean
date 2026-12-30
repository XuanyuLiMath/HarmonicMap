module

public import HarmonicMap.SixSphere.SelfShortInverse
public import HarmonicMap.SixSphere.LengthTIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inverse moments for the sixth and seventh comparisons

III.1.9, `main.tex` lines 6766–6771 and 6843–6844. For the second
constant use the smaller range `d ≤ 0.36` to sharpen the rank estimates
in (IM). An upper bound for the sum of the two diagonal factors suffices
for the off-diagonal comparison.
-/

open MeasureTheory Real Set

public section

namespace HarmonicMap

private theorem sixth_rows {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.19) (hd : spread x ≤ 0.47) :
    (∀ i, lengthChi x i ≤ (1 + 0.121) * lengthGamma x i ^ 2) ∧
      ∀ i, lengthNuDiag x i ≤ 18 * 0.070 * lengthGamma x i ^ 4 := by
  have hw : spread x ≤ 1.35 := hd.trans (by norm_num)
  suffices ∀ i, ∃ p, 2 < p ∧ p ≤ kVal x i ∧ chiRatioBound p ≤ 1 + 0.121 ∧
      bVal (x i) * chiRatioBound p ≤ 18 * 0.070 by
    constructor
    · intro i
      obtain ⟨p, hp, hpi, hχ, _⟩ := this i
      exact chi_row hx hsum hw i hp hpi hχ
    · intro i
      obtain ⟨p, hp, hpi, _, hν⟩ := this i
      exact nuDiag_row hx hsum hw i hp hpi hν
  intro i
  rcases le_total (x i) 1 with hi | hi
  · have hbase := spread_nonneg x
    have hki := kVal_ge_k0 hx i (by nlinarith [mul_nonneg hbase (hx i)])
    have hk : 100 / 21 ≤ 7 / (1 + spread x) := by
      rw [le_div_iff₀ (by linarith only [hbase])]
      linarith only [hd]
    refine ⟨100 / 21, by norm_num, hk.trans hki,
      self_chiRatioBound_short.trans (by norm_num), ?_⟩
    exact (mul_le_of_le_one_left (chiRatioBound_nonneg (by norm_num))
      (bVal_le_one (hx i) hi)).trans (self_chiRatioBound_short.trans (by norm_num))
  · have hprod := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hX i))
    have hb : bVal (x i) ≤ 1.132 := bVal_le (hx i) (by linarith only [hprod, hX i])
    have hk5 : 5 ≤ kVal x i := kVal_ge i (by linarith only [hprod, hd, hi])
    exact ⟨5, by norm_num, hk5, chiRatioBound_r2.trans (by norm_num),
      (mul_le_mul hb chiRatioBound_r2 (chiRatioBound_nonneg (by norm_num))
        (by norm_num)).trans (by norm_num)⟩

/-- The logarithmic remainder has derivative `(x-1)³/(3x²)`. -/
private theorem sixth_log {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    0 ≤ log y + y⁻¹ / 3 + 1 / 2 - y + y ^ 2 / 6 := by
  let f := fun x : ℝ => log x + x⁻¹ / 3 + 1 / 2 - x + x ^ 2 / 6
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f ((x - 1) ^ 3 / (3 * x ^ 2)) x := by
    have h := ((((Real.hasDerivAt_log hx.ne').add ((hasDerivAt_inv hx.ne').div_const 3)).add_const
      (1 / 2)).sub (hasDerivAt_id' x)).add (((hasDerivAt_id' x).pow 2).div_const 6)
    convert h using 1
    field_simp
    ring
  have hm : AntitoneOn f (Icc y 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc y 1)
    · exact fun x hx => (hf x (hy.trans_le hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hf x (hy.trans hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hf x (hy.trans hx.1)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hx.2.le))
        (by positivity)
  have h1 : f 1 = 0 := by norm_num [f]
  exact h1.ge.trans (hm (left_mem_Icc.mpr hy') (right_mem_Icc.mpr hy') hy')

private theorem sixth_integrand {u : ℝ} (hu : 1 ≤ u) :
    0.9265 * u ^ (-(5 : ℝ) / 2) - 0.049 * u ^ (-(4 : ℝ) / 2)
      + 0.147 * u ^ (-(6 : ℝ) / 2) - 0.0245 * u ^ (-(7 : ℝ) / 2) ≤
        u ^ (-(5.147 : ℝ) / 2) := by
  have hp : 0 < u := by linarith
  let y := u ^ (-(1 : ℝ) / 2)
  have hy : 0 < y := Real.rpow_pos_of_pos hp _
  have hy' : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
  have h : 0.9265 - 0.049 * y⁻¹ + 0.147 * y - 0.0245 * y ^ 2 ≤ y ^ (0.147 : ℝ) := by
    rw [Real.rpow_def_of_pos hy]
    linarith only [sixth_log hy hy', Real.add_one_le_exp (log y * 0.147)]
  have h₄ : u ^ (-(5 : ℝ) / 2) * y⁻¹ = u ^ (-(4 : ℝ) / 2) := by
    unfold y
    rw [← Real.rpow_neg hp.le, ← Real.rpow_add hp]; norm_num
  have h₆ : u ^ (-(5 : ℝ) / 2) * y = u ^ (-(6 : ℝ) / 2) := by
    unfold y
    rw [← Real.rpow_add hp]; norm_num
  have h₇ : u ^ (-(5 : ℝ) / 2) * y ^ 2 = u ^ (-(7 : ℝ) / 2) := by
    unfold y
    rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  have hm : u ^ (-(5 : ℝ) / 2) * y ^ (0.147 : ℝ) = u ^ (-(5.147 : ℝ) / 2) := by
    unfold y
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]; norm_num
  rw [← h₄, ← h₆, ← h₇, ← hm]
  linarith only [mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hp (-(5 : ℝ) / 2)).le]

private theorem sixth_rank_low : chiRatioBound 5.147 ≤ 1.0912 := by
  let f := fun m t : ℝ => t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-m / 2)
  have h₄ : IntegrableOn (f 4) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₅ : IntegrableOn (f 5) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₆ : IntegrableOn (f 6) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₇ : IntegrableOn (f 7) (Ioi 0) := lapB_integrableOn (by norm_num)
  have hsub : IntegrableOn (fun t => 0.9265 * f 5 t - 0.049 * f 4 t) (Ioi 0) :=
    (h₅.const_mul _).sub (h₄.const_mul _)
  have hsum : IntegrableOn (fun t => 0.9265 * f 5 t - 0.049 * f 4 t + 0.147 * f 6 t)
      (Ioi 0) := hsub.add (h₆.const_mul 0.147)
  have h : 0.9265 * lapB 5 - 0.049 * lapB 4 + 0.147 * lapB 6 - 0.0245 * lapB 7 ≤
      lapB 5.147 := by
    change 0.9265 * (∫ t in Ioi (0 : ℝ), f 5 t) - 0.049 * (∫ t in Ioi (0 : ℝ), f 4 t)
      + 0.147 * (∫ t in Ioi (0 : ℝ), f 6 t) - 0.0245 * (∫ t in Ioi (0 : ℝ), f 7 t) ≤ _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h₅.const_mul _) (h₄.const_mul _),
      ← integral_add hsub (h₆.const_mul _), ← integral_sub hsum (h₇.const_mul _)]
    refine setIntegral_mono_on (hsum.sub (h₇.const_mul 0.0245))
      (lapB_integrableOn (m := 5.147) (by norm_num)) measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only [f]
    linarith only [mul_le_mul_of_nonneg_left (sixth_integrand (u := 1 + t) (by linarith))
      (Real.rpow_pos_of_pos ht0 (-(1 : ℝ) / 2)).le]
  rw [lapB_four_eq, lapB_five_eq, lapB_six_eq, lapB_seven_eq] at h
  exact chiRatioBound_le (B := 1.3054) (by norm_num) (by norm_num)
    (by linarith only [h, Real.pi_gt_d6]) (by norm_num)

private theorem sixth_rank_high : chiRatioBound 6.77 ≤ 1.044 := by
  let f := fun m t : ℝ => t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-m / 2)
  have h₇ : IntegrableOn (f 7) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h₉ : IntegrableOn (f 9) (Ioi 0) := lapB_integrableOn (by norm_num)
  have h : 1.115 * lapB 7 - 0.115 * lapB 9 ≤ lapB 6.77 := by
    change 1.115 * (∫ t in Ioi (0 : ℝ), f 7 t) - 0.115 * (∫ t in Ioi (0 : ℝ), f 9 t) ≤ _
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h₇.const_mul _) (h₉.const_mul _)]
    refine setIntegral_mono_on ((h₇.const_mul 1.115).sub (h₉.const_mul 0.115))
      (lapB_integrableOn (m := 6.77) (by norm_num)) measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := ht
    have hp : 0 < 1 + t := by positivity
    have ha : 1.115 - 0.115 * (1 + t)⁻¹ ≤ (1 + t) ^ (0.115 : ℝ) := by
      rw [Real.rpow_def_of_pos hp]
      linarith only [Real.one_sub_inv_le_log_of_pos hp,
        Real.add_one_le_exp (log (1 + t) * 0.115)]
    have h₁ : (1 + t) ^ (-(7 : ℝ) / 2) * (1 + t)⁻¹ = (1 + t) ^ (-(9 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hp]; norm_num
    have h₂ : (1 + t) ^ (-(7 : ℝ) / 2) * (1 + t) ^ (0.115 : ℝ) =
        (1 + t) ^ (-(6.77 : ℝ) / 2) := by
      rw [← Real.rpow_add hp]; norm_num
    dsimp only [f]
    rw [← h₁, ← h₂]
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤
      t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(7 : ℝ) / 2) by positivity)]
  rw [lapB_seven_eq, lapB_nine_eq] at h
  exact chiRatioBound_le (by norm_num) (by norm_num) h (by norm_num)

private theorem sixth_pair {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 0.36) {i j : Fin 7} (hij : i ≠ j) :
    bVal (x i) + bVal (x j) ≤ 2.205 := by
  have hb (u : ℝ) (hu : 0 ≤ u) : bVal u ≤ 1.021 + 0.046 * (u - 0.62) ^ 2 := by
    apply bVal_le hu
    linarith only [mul_nonneg hu (sq_nonneg (u - 1.95)), sq_nonneg (u - 2.16), hu]
  have hs : (∑ k, (x k - 0.62) ^ 2) = 7 * spread x + 7 * 0.38 ^ 2 := by
    have he (k : Fin 7) : (x k - 0.62) ^ 2 = (x k - 1) ^ 2 + 0.76 * x k - 0.6156 := by ring
    simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, spread]
    push_cast
    ring
  have hi := Finset.add_sum_erase Finset.univ (fun k => (x k - 0.62) ^ 2) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun k => (x k - 0.62) ^ 2) (fun k _ => sq_nonneg _)
    (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  linarith only [hb (x i) (hx i), hb (x j) (hx j), hi, hj, hs, hd]

private theorem sixth_rank_min {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hX : ∀ i, x i ≤ 2.19) (hd : spread x ≤ 0.36) (i : Fin 7) :
    5.147 ≤ kVal x i := by
  have hp := mul_nonneg (hx i) (sub_nonneg.mpr (hX i))
  exact kVal_ge i (by linarith only [hp, hx i, hd])

private theorem sixth_diag {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.19) (hd : spread x ≤ 0.36) (i : Fin 7) :
    lengthNuDiag x i ≤ max 1.0912 (1.044 * bVal (x i)) * lengthGamma x i ^ 4 := by
  let F := max 1.0912 (1.044 * bVal (x i))
  have hbound {m : ℝ} (hm : 2 < m) (hk : m ≤ kVal x i)
      (hb : bVal (x i) * chiRatioBound m ≤ F) :
      lengthNuDiag x i ≤ F * lengthGamma x i ^ 4 := by
    have h := nuDiag_row hx hsum (hd.trans (by norm_num)) i (c := F / 18) hm hk
      (by linarith only [hb])
    rwa [show 18 * (F / 18) = F by ring] at h
  rcases le_total (x i) 1 with hi | hi
  · apply hbound (by norm_num) (sixth_rank_min hx hX hd i)
    exact (mul_le_of_le_one_left (chiRatioBound_nonneg (by norm_num))
      (bVal_le_one (hx i) hi)).trans (sixth_rank_low.trans (le_max_left _ _))
  · have hp := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (hX i))
    have hk : 6.77 ≤ kVal x i := kVal_ge i (by linarith only [hp, hX i, hd])
    apply hbound (by norm_num) hk
    exact (mul_le_mul_of_nonneg_left sixth_rank_high (bVal_pos (hx i)).le).trans
      ((mul_comm _ _).le.trans (le_max_right _ _))

private theorem sixth_nu {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.19) (hd : spread x ≤ 0.36)
    (i j : Fin 7) (hij : i ≠ j) :
    lengthNu x i j ≤ 18 * 0.064 * (lengthGamma x i * lengthGamma x j) ^ 2 := by
  let F := fun k => max 1.0912 (1.044 * bVal (x k))
  have hF (k) : 0 ≤ F k := le_trans (by norm_num : (0 : ℝ) ≤ 1.0912) (le_max_left _ _)
  have hb (k) : bVal (x k) ≤ 1.132 := by
    have hp := mul_nonneg (hx k) (sub_nonneg.mpr (hX k))
    exact bVal_le (hx k) (by linarith only [hp, hX k])
  have hpair : F i + F j ≤ 2.304 := by
    simp only [F, max_def]
    split_ifs <;> linarith only [hb i, hb j, sixth_pair hx hsum hd hij]
  have hp : √(F i) * √(F j) ≤ 18 * 0.064 := by
    linarith only [sq_nonneg (√(F i) - √(F j)), Real.sq_sqrt (hF i), Real.sq_sqrt (hF j),
      hpair]
  have hsqrt (k) : √(lengthNuDiag x k) ≤ √(F k) * lengthGamma x k ^ 2 := by
    have h : √(lengthNuDiag x k) ≤ √(F k * lengthGamma x k ^ 4) :=
      Real.sqrt_le_sqrt (sixth_diag hx hsum hX hd k)
    rwa [show F k * lengthGamma x k ^ 4 = F k * (lengthGamma x k ^ 2) ^ 2 by ring,
      Real.sqrt_mul (hF k), Real.sqrt_sq (sq_nonneg _)] at h
  calc
    _ ≤ √(lengthNuDiag x i) * √(lengthNuDiag x j) :=
      lengthNu_le_sqrt hx hsum (hd.trans (by norm_num)) i j hij
    _ ≤ (√(F i) * lengthGamma x i ^ 2) * (√(F j) * lengthGamma x j ^ 2) :=
      mul_le_mul (hsqrt i) (hsqrt j) (Real.sqrt_nonneg _) (by positivity)
    _ = (√(F i) * √(F j)) * (lengthGamma x i * lengthGamma x j) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (sq_nonneg _)

/-- The sixth comparison uses `0.095`, improved to `0.086` at spread at most `0.36`. -/
theorem self_sixth_inverse {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.19) {s : ℝ} (hs : 0.877 ≤ s) (hd : spread x ≤ 0.47) :
    IsInverseMomentConstant s x 0.095 ∧
      (spread x ≤ 0.36 → IsInverseMomentConstant s x 0.086) := by
  constructor
  · obtain ⟨hχ, hν⟩ := sixth_rows hx hsum hX hd
    exact isInverseMomentConstant_of hx hsum (hd.trans (by norm_num)) (by norm_num)
      (by norm_num) hχ hν (by norm_num) (by linarith only [hs]) (by linarith only [hs])
  · intro hd'
    refine ⟨0.0912, 0.064, by norm_num, by norm_num, ?_, sixth_nu hx hsum hX hd',
      by norm_num, by linarith only [hs], by linarith only [hs]⟩
    intro i
    exact chi_row hx hsum (hd.trans (by norm_num)) i (by norm_num)
      (sixth_rank_min hx hX hd' i) (sixth_rank_low.trans (by norm_num))

/-- At the scale from (MA), the same moment witnesses suffice for the two
projection costs in III.1.12 (`main.tex`, lines 7369–7404). -/
theorem self_j_inverse {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2) {s : ℝ} (hs : 0.925 ≤ s) (hd : spread x ≤ 0.335) :
    IsInverseMomentConstant s x 0.08353 := by
  have hX' : ∀ i, x i ≤ 2.19 := fun i => (hX i).trans (by norm_num)
  have hd' : spread x ≤ 0.36 := hd.trans (by norm_num)
  refine ⟨0.0912, 0.064, by norm_num, by norm_num, ?_, sixth_nu hx hsum hX' hd',
    by norm_num, by linarith only [hs], by linarith only [hs]⟩
  intro i
  exact chi_row hx hsum (hd.trans (by norm_num)) i (by norm_num)
    (sixth_rank_min hx hX' hd' i) (sixth_rank_low.trans (by norm_num))

end HarmonicMap
