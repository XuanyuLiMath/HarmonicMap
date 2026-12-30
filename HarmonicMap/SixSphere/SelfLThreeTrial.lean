module

public import HarmonicMap.SixSphere.SelfTieThree
public import HarmonicMap.SixSphere.SelfLThree
import HarmonicMap.SixSphere.AngularFrame

/-!
# Constant corrections on the smallest axes

III.1.15, `main.tex` lines 8060–8118. Apply (J3) after averaging any
ties at the cutoff. A common upper bound on the selected axes gives
the lower bound on the resulting correction in (L3).
-/

open Finset Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem l_three_row {x w p A : ℝ} (hx : 0 ≤ x) (hw : x ≤ w)
    (hw' : w ≤ 1) (hp : 0 ≤ p) (ha : 0 ≤ A) :
    x * p * ((1 - w) * (1.14 + 0.176 / (1 + w)) - (1.731 + A * w) * p) ≤
      (1 - x) * (1.14 + 0.176 / (1 + x)) * (x * p) - (1.731 + A * x) * (x * p ^ 2) := by
  have h0 := hx.trans hw
  have h₁ := mul_le_mul (sub_le_sub_left hw (1 : ℝ))
    (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.176)
      (by positivity) (add_le_add_right hw (1 : ℝ))) (1.14 : ℝ))
    (by positivity) (sub_nonneg.mpr (hw.trans hw'))
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hx hp),
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg ha hx) (sq_nonneg p))]

/-- The two (L3) thresholds for a trial of height at most .14 on all
axes from index `k` onwards. The last axis can use the single-axis row. -/
theorem self_l_three_trial {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.44)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    (hd₀ : 0.25 ≤ spread x) (k : Fin 7) {w : ℝ} (hw : x k ≤ w) (hw' : w ≤ 1)
    (hb : 0 < ∑ i ∈ Ici k, x i)
    {A B C : ℝ}
    (hc : (A = 1.631 ∧ B = 1.435 ∧ C = 0.476) ∨
      (A = 1.731 ∧ B = 1.13 ∧ C = 0.575 ∧ k = Fin.last 6)) :
    let b := ∑ i ∈ Ici k, x i
    let r := min 0.14 (0.05 / b)
    let f := (1 - w) * (1.14 + 0.176 / (1 + w))
    let Y := 0.073 * spread x * pairRatio x + C * (b * r) ^ 2 +
      b * r * (f - (1.731 + A * w) * r)
    Y < 0.0227 ∧ (0.0067 ≤ 0.230 * (b * r) - B * (b * r ^ 2) → Y < 0.0206) := by
  intro b r f Y
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hx := (frame_facts hF hs0).1
  have hb0 : 0 < b := hb
  have hr : 0 ≤ r := le_min (by norm_num) (by positivity)
  have hr' : r ≤ 0.14 := min_le_left _ _
  have hs₁ : b * r ≤ 0.05 := by
    rw [mul_comm, ← le_div_iff₀ hb0]
    exact min_le_right _ _
  have ht₁ : b * r ^ 2 ≤ 0.007 := by
    rw [sq, ← mul_assoc]
    exact (mul_le_mul hs₁ hr' hr (by norm_num)).trans (by norm_num)
  let p := fun i => if k ≤ i then r else 0
  have hp (i : Fin 7) : 0 ≤ p i := by
    unfold p
    split
    · exact hr
    · exact le_rfl
  have hp' (i : Fin 7) : p i ≤ 0.22 := by unfold p; split <;> linarith only [hr']
  have hp0 (i : Fin 7) (hi : 1 < x i) : p i = 0 := by
    exact ite_eq_right fun h => (not_lt.mpr (((hF.antitone h).trans hw).trans hw')) hi
  have hmono (i j : Fin 7) (hij : x j < x i) : p i ≤ p j := by
    have h : i < j := lt_of_not_ge fun h => (not_lt.mpr (hF.antitone h)) hij
    by_cases hi : k ≤ i
    · simp [p, hi, hi.trans h.le]
    · unfold p
      rw [ite_eq_right hi]
      exact hp j
  have hcase : (A = 1.631 ∧ B = 1.435 ∧ C = 0.476) ∨
      (A = 1.731 ∧ B = 1.13 ∧ C = 0.575 ∧ ∃ i, ∀ j, j ≠ i → p j = 0) := by
    rcases hc with h | ⟨h₁, h₂, h₃, hk⟩
    · exact Or.inl h
    · refine Or.inr ⟨h₁, h₂, h₃, k, fun j hj => ite_eq_right fun h => hj (le_antisymm ?_ h)⟩
      rw [hk]
      exact Fin.le_last _
  have hs' : ∑ i, x i * p i = b * r := by
    unfold b
    rw [sum_mul]
    symm
    calc
      _ = ∑ i ∈ Ici k, x i * p i := sum_congr rfl fun i hi => by simp [p, mem_Ici.mp hi]
      _ = _ := sum_subset (subset_univ _) fun i _ hi => by simp [p, mt mem_Ici.mpr hi]
  have ht₂ : ∑ i, x i * p i ^ 2 = b * r ^ 2 := by
    unfold b
    rw [sum_mul]
    symm
    calc
      _ = ∑ i ∈ Ici k, x i * p i ^ 2 := sum_congr rfl fun i hi => by simp [p, mem_Ici.mp hi]
      _ = _ := sum_subset (subset_univ _) fun i _ hi => by simp [p, mt mem_Ici.mpr hi]
  have hA₀ : 0 ≤ A := by rcases hc with h | h <;> rw [h.1] <;> norm_num
  let Z := ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) * (x i * p i) -
      (1.731 + A * x i) * (x i * p i ^ 2))
  have hZ₁ : b * r * (f - (1.731 + A * w) * r) ≤ Z := by
    rw [← hs', sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : k ≤ i
    · rw [show p i = r from ite_eq_left hi]
      exact l_three_row (hx i) ((hF.antitone hi).trans hw) hw' hr hA₀
    · simp [p, hi]
  let z := (sixHarmonics u x).z
  have hz : 0 < z := div_pos (sub_pos.mpr ht) hs0
  have hg := self_j_three_ties hu hF hA hs ht ht' hZ hd hz' he' hze hw0 hX
    hmono hp hp' hp0 (hs'.le.trans hs₁) (ht₂.le.trans ht₁) hcase
  change 1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
    (0.0023 + 0.308 * spreadGain x + 0.073 * pairRatio x) * spread x / z -
    0.0375 * spread x + (C * (∑ i, x i * p i) ^ 2 + Z) / z +
    (0.230 * (∑ i, x i * p i) - B * (∑ i, x i * p i ^ 2)) ≤ 0 at hg
  rw [hs', ht₂, spreadGain] at hg
  have hB : B ≤ 1.435 := by rcases hc with h | h <;> linarith only [h.2.1]
  have hB₀ : 0 ≤ 0.230 * (b * r) - B * (b * r ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg hb0.le (sq_nonneg r)),
      mul_le_mul_of_nonneg_left hr' (mul_nonneg hb0.le hr), mul_nonneg hb0.le hr]
  suffices h : 1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * (21 * spread x / (9 + 23 * spread x))) * spread x / z -
      0.0375 * spread x + Y / z + (0.230 * (b * r) - B * (b * r ^ 2)) ≤ 0 by
    have hf := self_l_three hz hz'.le hd₀ h
    exact ⟨hf.1 hB₀, hf.2⟩
  have hz₁ := div_le_div_of_nonneg_right hZ₁ hz.le
  unfold Y
  linear_combination hg + hz₁

end HarmonicMap
