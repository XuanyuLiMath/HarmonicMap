module

public import P2.Work_L0d
public import Mathlib.Analysis.MeanInequalities

/-!
# II.C.1: AM–GM bound on the Laplace kernel

`main.tex` lines 3317–3324 (D7a, tangent–line form).  The nine numbers `x_1,…,x_7,x_i,x_i` have
arithmetic mean `μ_i = (7 + 2 x_i)/9`, so by AM–GM `∏_k (1+x_k t)·(1+x_i t)² ≤ (1+μ_i t)^9`, i.e.
`Z_i(t) = J(t)/(1+x_i t) ≥ (1+μ_i t)^{-9/2}`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- AM–GM for the Laplace kernel: `∏_k (1+x_k t)·(1+x_i t)² ≤ (1+μ_i t)^9`, `μ_i = (7+2x_i)/9`. -/
theorem prodKernel_amgm (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 7) :
    prodKernel x t * (1 + x i * t) ^ 2 ≤ (1 + (7 + 2 * x i) / 9 * t) ^ 9 := by
  classical
  set z : Fin 7 → ℝ := fun k => 1 + x k * t with hzdef
  set w : Fin 7 → ℝ := fun k => (1:ℝ)/9 + (if k = i then (2:ℝ)/9 else 0) with hwdef
  have hzpos : ∀ k, 0 < z k := fun k => by rw [hzdef]; nlinarith [mul_nonneg (hx k) ht]
  have hznn : ∀ k, 0 ≤ z k := fun k => (hzpos k).le
  have hif : ∀ (f : Fin 7 → ℝ), (∑ k, (if k = i then f k else 0)) = f i := fun f => by
    rw [Finset.sum_ite_eq' Finset.univ i f]; simp
  have hwnn : ∀ k ∈ (Finset.univ : Finset (Fin 7)), 0 ≤ w k := by
    intro k _
    have h1 : 0 ≤ (if k = i then (2:ℝ)/9 else 0) := by split <;> norm_num
    simp only [hwdef]; linarith
  have hwsum : ∑ k, w k = 1 := by
    have e : (∑ k, w k) = (∑ _k : Fin 7, (1:ℝ)/9) + ∑ k, (if k = i then (2:ℝ)/9 else 0) := by
      simp only [hwdef, Finset.sum_add_distrib]
    rw [e, hif (fun _ => (2:ℝ)/9), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  -- arithmetic mean side
  have hAM : ∑ k, w k * z k = 1 + (7 + 2 * x i) / 9 * t := by
    have e : ∀ k, w k * z k = w k + t * (w k * x k) := by
      intro k; rw [hzdef]; ring
    simp only [e, Finset.sum_add_distrib, hwsum, ← Finset.mul_sum]
    have hwx : ∑ k, w k * x k = (7 + 2 * x i) / 9 := by
      have e2 : (∑ k, w k * x k)
          = (1:ℝ)/9 * ∑ k, x k + ∑ k, (if k = i then (2:ℝ)/9 * x k else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [hwdef, add_mul, ite_mul, zero_mul]
      rw [e2, hsum, hif (fun k => (2:ℝ)/9 * x k)]
      ring
    rw [hwx]; ring
  -- geometric mean ≤ arithmetic mean
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ) w z hwnn hwsum
    (fun k _ => hznn k)
  rw [hAM] at hgm
  -- identify `∏ z_k^(w_k) = (prodKernel · z_i²)^(1/9)`
  have hprodnn : 0 ≤ prodKernel x t := by
    rw [prodKernel]; exact Finset.prod_nonneg fun k _ => hznn k
  have hbasenn : 0 ≤ prodKernel x t * z i ^ 2 := mul_nonneg hprodnn (sq_nonneg _)
  have hgeq : (∏ k, z k ^ w k) = (prodKernel x t * z i ^ 2) ^ ((9:ℕ):ℝ)⁻¹ := by
    have hsplit : (∏ k, z k ^ w k)
        = (∏ k, z k ^ ((1:ℝ)/9)) * ∏ k, z k ^ (if k = i then (2:ℝ)/9 else 0) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [hwdef, Real.rpow_add (hzpos k)]
    rw [hsplit]
    have hA : (∏ k, z k ^ ((1:ℝ)/9)) = (prodKernel x t) ^ ((1:ℝ)/9) := by
      rw [Real.finsetProd_rpow _ _ (fun k _ => hznn k), prodKernel]
    have hB : (∏ k, z k ^ (if k = i then (2:ℝ)/9 else 0)) = z i ^ ((2:ℝ)/9) := by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    rw [hA, hB]
    have hninv : ((9:ℕ):ℝ)⁻¹ = (1:ℝ)/9 := by norm_num
    have hzi29 : (z i ^ 2) ^ ((1:ℝ)/9) = z i ^ ((2:ℝ)/9) := by
      rw [← Real.rpow_natCast (z i) 2, ← Real.rpow_mul (hznn i)]
      congr 1; norm_num
    rw [hninv, Real.mul_rpow hprodnn (sq_nonneg _), hzi29]
  rw [hgeq] at hgm
  -- raise to the 9th power
  calc prodKernel x t * (1 + x i * t) ^ 2
      = prodKernel x t * z i ^ 2 := by rw [hzdef]
    _ = ((prodKernel x t * z i ^ 2) ^ ((9:ℕ):ℝ)⁻¹) ^ 9 :=
        (Real.rpow_inv_natCast_pow hbasenn (by norm_num)).symm
    _ ≤ (1 + (7 + 2 * x i) / 9 * t) ^ 9 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hbasenn _) hgm 9

end HarmonicMap
