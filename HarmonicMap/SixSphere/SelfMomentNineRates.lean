module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adjacent degree bounds from the normalized moments

III.3E.5, `main.tex` lines 13373–13404. Apply weighted Cauchy–Schwarz
to the full linear combination in (M.9) through degree five. From
degree six on, compare the two quadratics using separate bounds on
the two directions.
-/

public section

namespace HarmonicMap

/-- The four low-degree bounds and the uniform tail estimate in (M.9). -/
theorem self_moment_nine_rates {X V T : ℝ} (hx : 0 ≤ X) (hv : 0 ≤ V)
    (ht : T ≤ 0.6 * X + 8 * V) (hn : 12 * X ^ 2 + 168 * V ^ 2 = 1) :
    let L := fun k : ℕ => (2 * (k : ℝ) + 6) * T + ((k : ℝ) - 1) * ((k : ℝ) + 7) * X / 4
    L 2 ≤ 6.62 ∧ L 3 ≤ 8.21 ∧ L 4 ≤ 9.89 ∧ L 5 ≤ 11.69 ∧
      ∀ k, 6 ≤ k → L k ≤ (k : ℝ) * ((k : ℝ) + 5) / 4 := by
  intro L
  have hc (c d : ℝ) : (c * X + d * V) ^ 2 ≤ c ^ 2 / 12 + d ^ 2 / 168 := by
    calc
      _ ≤ (c ^ 2 / 12 + d ^ 2 / 168) * (12 * X ^ 2 + 168 * V ^ 2) := by
        linarith only [sq_nonneg (14 * c * V - d * X)]
      _ = _ := by rw [hn, mul_one]
  have low (k : ℕ) (r : ℝ) (hr : 0 ≤ r)
      (h : ((2 * (k : ℝ) + 6) * 0.6 + ((k : ℝ) - 1) * ((k : ℝ) + 7) / 4) ^ 2 / 12 +
        ((2 * (k : ℝ) + 6) * 8) ^ 2 / 168 ≤ r ^ 2) : L k ≤ r := by
    refine le_trans ?_ (le_of_sq_le_sq ((hc _ _).trans h) hr)
    unfold L
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * (k : ℝ) + 6)]
  refine ⟨low 2 _ (by norm_num) (by norm_num), low 3 _ (by norm_num) (by norm_num),
    low 4 _ (by norm_num) (by norm_num), low 5 _ (by norm_num) (by norm_num), ?_⟩
  have hT : T ≤ 0.642 := by
    refine ht.trans ((sq_le_sq₀ (by positivity) (by norm_num)).mp ?_)
    exact (hc 0.6 8).trans (by norm_num)
  have hX : X ≤ 0.289 := by
    apply (sq_le_sq₀ hx (by norm_num)).mp
    linarith only [hn, sq_nonneg V]
  intro k hk
  have hk' : 6 ≤ (k : ℝ) := by exact_mod_cast hk
  have ha : 0 ≤ (k : ℝ) - 1 := by linarith only [hk']
  unfold L
  linarith only [hk', sq_nonneg ((k : ℝ) - 6),
    mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2 * (k : ℝ) + 6),
    mul_le_mul_of_nonneg_left hX (mul_nonneg ha (by positivity : 0 ≤ (k : ℝ) + 7))]

end HarmonicMap
