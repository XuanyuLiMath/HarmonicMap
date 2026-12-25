module

public import HarmonicMap.SixSphere.LengthKernel
public import HarmonicMap.Defs.SixSphere
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalities

/-!
# Decay and convexity estimates for the Laplace kernel

`main.tex` lines 3510–3516.  When `d = spread x ≤ 1.35`, at least three of the `x_i` are positive,
so the product `P(t) = ∏_k (1+x_k t)` grows at least like `(1+t)^{3}`, giving the decay bound
`J(t) ≤ C (1+t)^{-3/2}`.  The arithmetic–geometric mean inequality gives
`P(t) (1+x_i t)² ≥ (1+μ_i t)^{9}` with `μ_i = (7+2x_i)/9`, and the tangent-line form of concavity of
`w ↦ w/(1+wt)` bounds the logarithmic derivative by `9 μ_i/(1+μ_i t)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `spread x ≥ 0`. -/
theorem spread_nonneg' (x : Fin 7 → ℝ) : 0 ≤ spread x := by
  rw [spread]
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

/-- `∑ x_k² = 7 (1 + spread x)` when `∑ x_k = 7`. -/
theorem sumSq_eq (hsum : ∑ k, x k = 7) : ∑ k, x k ^ 2 = 7 * (1 + spread x) := by
  have e : ∀ k : Fin 7, (x k - 1) ^ 2 = x k ^ 2 - 2 * x k + 1 := fun k => by ring
  have h : ∑ k, (x k - 1) ^ 2 = (∑ k, x k ^ 2) - 2 * (∑ k, x k) + 7 := by
    calc ∑ k, (x k - 1) ^ 2 = ∑ k, (x k ^ 2 - 2 * x k + 1) := by simp_rw [e]
      _ = (∑ k, x k ^ 2) - 2 * (∑ k, x k) + 7 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [Finset.card_univ]
  rw [spread, h, hsum]
  ring

/-- At least three coordinates are positive when `spread x ≤ 1.35` and `∑ x_k = 7`. -/
theorem three_le_card_pos (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) :
    3 ≤ (Finset.univ.filter (fun k => 0 < x k)).card := by
  set P := Finset.univ.filter (fun k => 0 < x k) with hP
  have hsumP : ∑ k ∈ P, x k = 7 := by
    rw [hP, ← hsum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rcases (hx k).eq_or_lt with h | h
    · simp [← h]
    · simp [h]
  have hsqP : ∑ k ∈ P, x k ^ 2 ≤ 7 * (1 + spread x) := by
    rw [← sumSq_eq hsum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro k _ _; positivity
  have hcs := sq_sum_le_card_mul_sum_sq (s := P) (f := x)
  rw [hsumP] at hcs
  have hbound : (49:ℝ) ≤ (P.card : ℝ) * (7 * (1 + spread x)) := by
    calc (49:ℝ) = (7:ℝ)^2 := by norm_num
      _ ≤ (P.card : ℝ) * ∑ k ∈ P, x k ^ 2 := hcs
      _ ≤ (P.card : ℝ) * (7 * (1 + spread x)) :=
          mul_le_mul_of_nonneg_left hsqP (Nat.cast_nonneg _)
  have hsp : (0:ℝ) ≤ spread x := spread_nonneg' x
  have : (49:ℝ) ≤ (P.card : ℝ) * (7 * (1 + 1.35)) := by
    refine le_trans hbound (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    nlinarith [hd]
  have hcard : (49:ℝ) ≤ (P.card : ℝ) * 16.45 := by linarith [this]
  by_contra hlt
  rw [not_le] at hlt
  have h2 : (P.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
  nlinarith [hcard, h2]

/-- A positive lower bound on the product `∏ (1 + x_k t)`: there is `δ > 0` with
`(1 + δ t)^3 ≤ ∏_k (1 + x_k t)` for all `t ≥ 0`. -/
theorem exists_prodKernel_ge (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → (1 + δ * t) ^ 3 ≤ prodKernel x t := by
  have hcard := three_le_card_pos hx hsum hd
  set P := Finset.univ.filter (fun k => 0 < x k) with hP
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨P.inf' hPne x, ?_, fun t ht => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  · set δ := P.inf' hPne x with hδ
    have hδpos : 0 < δ := by
      rw [hδ, Finset.lt_inf'_iff]; intro k hk; exact (Finset.mem_filter.mp hk).2
    have hδt : 0 ≤ δ * t := mul_nonneg hδpos.le ht
    have h1 : ∀ k ∈ P, 1 + δ * t ≤ 1 + x k * t := by
      intro k hk
      have : δ ≤ x k := Finset.inf'_le _ hk
      nlinarith [this, ht]
    calc (1 + δ * t) ^ 3 ≤ (1 + δ * t) ^ P.card :=
          pow_le_pow_right₀ (by linarith) hcard
      _ = ∏ _k ∈ P, (1 + δ * t) := by rw [Finset.prod_const]
      _ ≤ ∏ k ∈ P, (1 + x k * t) :=
          Finset.prod_le_prod₀ (fun k _ => by linarith) h1
      _ ≤ ∏ k, (1 + x k * t) := by
          rw [← Finset.prod_mul_prod_compl P (fun k => 1 + x k * t)]
          refine le_mul_of_one_le_right (Finset.prod_nonneg fun k _ => ?_)
            (Finset.one_le_prod₀ fun k _ => ?_)
          · nlinarith [mul_nonneg (hx k) ht]
          · nlinarith [mul_nonneg (hx k) ht]
      _ = prodKernel x t := by rw [prodKernel]

/-- The decay bound `J(t) ≤ (1 + δ t)^{-3/2}` for a suitable `δ > 0`. -/
theorem exists_jKer_decay (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → jKer x t ≤ (1 + δ * t) ^ (-(3:ℝ)/2) := by
  obtain ⟨δ, hδpos, hge⟩ := exists_prodKernel_ge hx hsum hd
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have hδt1 : (0:ℝ) < 1 + δ * t := by nlinarith [mul_nonneg hδpos.le ht]
  have hPge := hge t ht
  have hPpos : (0:ℝ) < prodKernel x t := prodKernel_pos hx ht
  rw [jKer, show (-(3:ℝ)/2) = -((3:ℝ)/2) by ring, Real.rpow_neg hδt1.le]
  rw [inv_le_inv₀ (Real.sqrt_pos.mpr hPpos) (Real.rpow_pos_of_pos hδt1 _)]
  -- (1+δt)^{3/2} ≤ √(prodKernel)
  rw [Real.sqrt_eq_rpow,
    show ((3:ℝ)/2) = (3:ℕ) * (1/2) by norm_num, Real.rpow_mul hδt1.le, Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) hPge (by norm_num)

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

/-- `P'(t) = P(t) · ∑ x_k/(1+x_k t)` (logarithmic derivative of `∏(1+x_k t)`). -/
theorem prodKernel_logDeriv (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 < t) :
    (∑ i, (∏ j ∈ Finset.univ.erase i, (1 + x j * t)) * x i)
      = prodKernel x t * (∑ i, x i / (1 + x i * t)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hd : (1:ℝ) + x i * t ≠ 0 := by
    have : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
    exact this.ne'
  have hfac : prodKernel x t = (1 + x i * t) * ∏ j ∈ Finset.univ.erase i, (1 + x j * t) :=
    (Finset.mul_prod_erase Finset.univ (fun j => 1 + x j * t) (Finset.mem_univ i)).symm
  rw [← mul_div_assoc, eq_div_iff hd, hfac]; ring

/-- **Jensen / tangent–line bound** (`main.tex` line 3516): `S_1(t) ≤ 9 μ_i/(1+μ_i t)`. -/
theorem logDeriv_le (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    (∑ k, x k / (1 + x k * t)) + 2 * (x i / (1 + x i * t))
      ≤ 9 * ((7 + 2 * x i) / 9) / (1 + (7 + 2 * x i) / 9 * t) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_nonneg hμpos.le ht]
  -- per-number tangent bound
  have htan : ∀ w : ℝ, 0 ≤ w → w / (1 + w * t) ≤ μ / (1 + μ * t) + (w - μ) / (1 + μ * t) ^ 2 := by
    intro w hw
    have hwt : (0:ℝ) < 1 + w * t := by nlinarith [mul_nonneg hw ht]
    rw [div_add_div _ _ hMpos.ne' (pow_ne_zero 2 hMpos.ne'), div_le_div_iff₀ hwt (by positivity)]
    nlinarith [mul_nonneg ht (sq_nonneg (w - μ)), mul_pos hwt hMpos, hMpos, hwt,
      mul_pos (mul_pos hwt hMpos) hMpos]
  -- the linear terms cancel
  have hzero : (∑ k, (x k - μ)) + 2 * (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hsum, hμdef]; ring
  calc (∑ k, x k / (1 + x k * t)) + 2 * (x i / (1 + x i * t))
      ≤ (∑ k, (μ / (1 + μ * t) + (x k - μ) / (1 + μ * t) ^ 2))
          + 2 * (μ / (1 + μ * t) + (x i - μ) / (1 + μ * t) ^ 2) := by
        refine add_le_add (Finset.sum_le_sum (fun k _ => htan (x k) (hx k))) ?_
        linarith [htan (x i) (hx i)]
    _ = 9 * μ / (1 + μ * t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div]
        have hS : (∑ k, (x k - μ)) = -(2 * (x i - μ)) := by linarith [hzero]
        rw [hS]; field_simp; ring

end HarmonicMap
