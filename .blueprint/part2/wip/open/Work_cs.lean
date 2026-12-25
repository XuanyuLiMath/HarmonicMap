module

public import P2.Work_br2
public import HarmonicMap.Analysis.IntegralCauchySchwarz

/-!
# II.C.1: the Cauchy–Schwarz bound for `ν_{ij}` (C)

`main.tex` lines 3510–3511.  From the Laplace representations and Cauchy–Schwarz with the weight
`J(t) dt`, `ν_{ij}² ≤ N_i N_j` with `N_i = (9/2)∫ J/(1+x_i t)²`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- Cauchy–Schwarz on the Laplace side: `((9/2)∫ J/((1+x_i t)(1+x_j t)))² ≤ N_i N_j`. -/
theorem lengthNu_sq_le (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i j : Fin 7) :
    ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t))) ^ 2
      ≤ ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2)
        * ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x j * t) ^ 2) := by
  have hcs := sq_integral_le_of_sq_le (μ := volume.restrict (Ioi (0:ℝ)))
    (h := fun t => jKer x t / ((1 + x i * t) * (1 + x j * t)))
    (f := fun t => jKer x t / (1 + x i * t) ^ 2) (g := fun t => jKer x t / (1 + x j * t) ^ 2)
    (integrable_jKerDiv2 hx hsum hd i j) (integrable_jKerDiag hx hsum hd i)
    (integrable_jKerDiag hx hsum hd j)
    (fun t => div_nonneg (jKer_nonneg x t) (sq_nonneg _))
    (fun t => div_nonneg (jKer_nonneg x t) (sq_nonneg _))
    (fun t => le_of_eq (by rw [div_pow, mul_pow, div_mul_div_comm, ← pow_two]))
  calc ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t))) ^ 2
      = (9/2) ^ 2 * (∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t))) ^ 2 := by ring
    _ ≤ (9/2) ^ 2 * ((∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2)
          * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x j * t) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2)
          * ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x j * t) ^ 2) := by ring

end HarmonicMap
