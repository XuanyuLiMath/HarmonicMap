module

public import HarmonicMap.SixSphere.SelfHTPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# Ordinary high-degree potential with the rotation reserve

III.5B.1–2 of `main.tex`. Keep the extra rotation term at four
for the quadratic raising component. Pay the two exceptional
multiplier costs on the prescribed degrees.
-/

public section

namespace HarmonicMap

private theorem ht_lam_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    0 ≤ lam ∧ lam ≤ 2.805 := by
  intro k lam
  unfold lam k
  constructor <;> linarith only [hx, hx', sq_nonneg x, mul_le_of_le_one_right hx hx']

private theorem ht_high_mode {n M P L C : ℝ} (hn : 4 ≤ n) (hm : P + L ≤ M)
    (hl : 0 ≤ L) (hc : C = M + (n + 3) * L - (n + 1) * P) :
    -(n + 5) * M + 12 * L ≤ C - 5 * M := by
  linarith only [hc, mul_le_mul_of_nonneg_left hm (by linarith only [hn] : 0 ≤ n + 1),
    mul_le_mul_of_nonneg_right hn hl]

/-- Lower bound on each high angular degree, before summing the series in (W7). -/
theorem self_ht_high_row {i : ℕ} (hi : 4 ≤ i) {r K₀ M P L C : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hk : K₀ ≤ 7.114) (hm : 0 ≤ M) (hpl : P + L ≤ M) (hl : 0 ≤ L)
    (hc : C = M + ((i : ℝ) + 3) * L - ((i : ℝ) + 1) * P) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    let K := 114.3 - 171.5 * r + 143 * s
    (K + 72.4 * s) * M + (if i = 4 then 12 * lam * L + 100 * r * M else 0) +
      (if i = 5 then 160 * r * M else 0) ≤
      A * (((i : ℝ) * (i + 4) - 5) * M) + lam * (C - 5 * M) -
        (D₀ + Real.sqrt 20 * K₀ * r + 17.43) * M := by
  intro s x k lam A D₀ K
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr hr')
  have hx' : x ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hn : (4 : ℝ) ≤ i := by exact_mod_cast hi
  obtain ⟨hlam, hlam'⟩ := ht_lam_bounds hx hx'
  change 0 ≤ lam at hlam
  change lam ≤ 2.805 at hlam'
  have hA : 5.815 + 7.98 * s ≤ A := by unfold A x; linarith
  have he : 0 ≤ (i : ℝ) * (i + 4) - 5 := by
    linarith only [hn, sq_nonneg (i : ℝ)]
  have h₁ := mul_le_mul_of_nonneg_right hA (mul_nonneg he hm)
  have h₂ := mul_le_mul_of_nonneg_left (ht_high_mode hn hpl hl hc) hlam
  have h₃ := mul_le_mul_of_nonneg_right hlam' (mul_nonneg (by positivity : 0 ≤ (i : ℝ) + 5) hm)
  have h₄ := mul_le_mul_of_nonneg_right (self_ht_diagonal hr hx hk) hm
  have h₅ := mul_le_mul_of_nonneg_right (self_ht_potential hi hr hr').2 hm
  change (D₀ + Real.sqrt 20 * K₀ * r) * M ≤ 71.5 * r * M at h₄
  change (K + 72.4 * s) * M ≤
    (((i : ℝ) * (i + 4) - 5) * (5.815 + 7.98 * s) - 2.805 * ((i : ℝ) + 5) -
      71.5 * r - 17.43 - (if i = 4 then 100 * r else 0) -
      (if i = 5 then 160 * r else 0)) * M at h₅
  have h₆ : 0 ≤ 12 * lam * L := mul_nonneg (mul_nonneg (by norm_num) hlam) hl
  split_ifs at h₅ ⊢ <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

end HarmonicMap
