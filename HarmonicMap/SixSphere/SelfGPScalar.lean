module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Accounting for the radial, conformal and trace terms

III.4A.5–6, `main.tex` lines 13935–14104. Apply (FL4)
to the scalar subtraction. The signed fourth cost is retained
until the final trace comparison.
-/

public section

namespace HarmonicMap

/-- The weak subtraction after (4A.3), the variance estimate and (FL4). -/
theorem self_gp_subtraction {l n c G F P J V B Y Z O N : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hN : 0 ≤ N)
    (hY : Y ≤ n + l / 7) (hZ : Z ≤ P + O + N)
    (hC : c * G + 26.25 * P ≤ c * F + (7.5 * n + V - 55 * c / (32 / 11011) * J ^ 2))
    (hF : c * F + 12.5 * n + (5 / 7 + 1.25) * l ≤ 1.953 + 4.22 * l - 16.5 * B) :
    l * (c * G + 5 * Y + 26.25 * Z) ≤
      l * (1.953 + 4.22 * l - 16.5 * B + V - 1.25 * l) + 2.625 * N +
        26.25 * l * O - (55 * c) * l / (32 / 11011) * J ^ 2 := by
  have h := mul_le_mul_of_nonneg_left hC hl
  linarith only [h, mul_le_mul_of_nonneg_left hY hl, mul_le_mul_of_nonneg_left hZ hl,
    mul_le_mul_of_nonneg_left hF hl, mul_le_mul_of_nonneg_right hl' hN]

/-- The final scalar addition giving (GP2) with all three reserves. -/
theorem self_gp_scalar {M ε α J K V B N D₀ D W E R C d H G Z P T I A U Q Y L X S : ℝ}
    (hM : 0 < M) (hW : W + 3.07 * α ^ 2 + E + 2 * α * Q ≤ D₀)
    (hD : D ≤ α ^ 2 * (1.953 + 4.22 * α ^ 2 - 16.5 * B + V - 1.25 * α ^ 2) + 2.625 * N +
        26.25 * α ^ 2 * P - K * α ^ 2 / (32 / 11011) * J ^ 2)
    (hP : P = α ^ 2 / 21 + 2 * α * Y + Z)
    (hI : I = α * A + ε / M * L + X)
    (hT : T = C + d * H + 14.7 * U)
    (hR : R - d * H - 0.177 * α ^ 2 ≤
      E + G - 26.25 * α ^ 2 * Z + 2 * α * (Q - 26.25 * α ^ 2 * Y + ε / M * L) + 2 * α * X)
    (hS : α ^ 2 * (0.686 + 4.39 * ε - 4.35 * α ^ 2) - 0.42 * ε ^ 2 / M ≤
      14.7 * U + S + 2 * α ^ 2 * A + K * α ^ 2 / (32 / 11011) * J ^ 2) :
    W - 2.625 * N + R - 40 * ε ^ 2 / M + C +
        α ^ 2 * (1.47 - 9.15 * α ^ 2 + 4.39 * ε - V) +
        α ^ 2 * (0.15 + 0.57 * α ^ 2 + 16.5 * B) ≤
      D₀ + (-D + 2 * α * I) + (T + S - 39.55 * ε ^ 2 / M) + G := by
  rw [hP] at hD
  rw [hI, hT]
  have hε : 0 ≤ ε ^ 2 / M := div_nonneg (sq_nonneg _) hM.le
  simp only [div_eq_mul_inv] at hD hS hR hε ⊢
  linarith only [hW, hD, hR, hS, hε, sq_nonneg α, sq_nonneg (α ^ 2)]

end HarmonicMap
