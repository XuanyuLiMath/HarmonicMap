module

public import HarmonicMap.SixSphere.LengthKernel
public import HarmonicMap.SixSphere.PowerDecay
public import HarmonicMap.SixSphere.LengthLaplace
public import HarmonicMap.SixSphere.LengthChebyshev
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Deriv

/-!
# Convexity of `Z_i^{-2/m}`

`main.tex` lines 3493–3509.  For the nine numbers `x_1,…,x_7,x_i,x_i` the weighted power sums
`S_p(t) = ∑ w_k (x_k/(1+x_k t))^p` (with `x_i` weighted by `3`) satisfy `S₁' = -S₂`, `S₂' = -2S₃`
and, by Cauchy–Schwarz and monotonicity of `S₁²/S₂`, the convexity inequality `k_i S₂ ≤ S₁²`.  With
`Z_i(t) = J(t)/(1+x_i t)` one computes `(Z_i^{-2/m})'' = Z_i^{-2/m}(S₁² - m S₂)/m² ≥ 0` for
`2 < m ≤ k_i`, so `Z_i^{-2/m}` is convex on `[0,∞)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `S₂(t) > 0` for `t ≥ 0` (some `x_k > 0`). -/
theorem sTwo_pos (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    0 < sTwo x i t := by
  obtain ⟨k, _, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := x) (by rw [hsum]; norm_num)
  have hk : 0 < x k := (hx k).lt_of_ne (Ne.symm hk0)
  rw [sTwo]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · have : (0:ℝ) ≤ (if j = i then (3:ℝ) else 1) := by split <;> norm_num
    positivity
  · have hkt : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg hk.le ht]
    have hw : (0:ℝ) < (if k = i then (3:ℝ) else 1) := by split <;> norm_num
    exact mul_pos hw (by positivity)

/-- `S₂ ≥ 0`. -/
theorem sTwo_nonneg (i : Fin 7) (t : ℝ) : 0 ≤ sTwo x i t := by
  rw [sTwo]; refine Finset.sum_nonneg (fun j _ => ?_)
  have : (0:ℝ) ≤ (if j = i then (3:ℝ) else 1) := by split <;> norm_num
  positivity

/-- `S₁ ≥ 0`. -/
theorem sOne_nonneg (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) : 0 ≤ sOne x i t := by
  rw [sOne]; refine Finset.sum_nonneg (fun j _ => ?_)
  have hw : (0:ℝ) ≤ (if j = i then (3:ℝ) else 1) := by split <;> norm_num
  have hjt : (0:ℝ) < 1 + x j * t := by nlinarith [mul_nonneg (hx j) ht]
  exact mul_nonneg hw (div_nonneg (hx j) hjt.le)

/-- Cauchy–Schwarz: `S₂² ≤ S₁ S₃`. -/
theorem sTwo_sq_le (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    sTwo x i t ^ 2 ≤ sOne x i t * sThree x i t := by
  rw [sOne, sTwo, sThree]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun k => (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 2)
    (f := fun k => (if k = i then 3 else 1) * (x k / (1 + x k * t)))
    (g := fun k => (if k = i then 3 else 1) * (x k / (1 + x k * t)) ^ 3)
    (fun k _ => ?_) (fun k _ => ?_) (fun k _ => ?_)
  · have hw : (0:ℝ) ≤ (if k = i then (3:ℝ) else 1) := by split <;> norm_num
    have hkt : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg (hx k) ht]
    exact mul_nonneg hw (div_nonneg (hx k) hkt.le)
  · have hw : (0:ℝ) ≤ (if k = i then (3:ℝ) else 1) := by split <;> norm_num
    have hkt : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg (hx k) ht]
    exact mul_nonneg hw (pow_nonneg (div_nonneg (hx k) hkt.le) 3)
  · exact le_of_eq (by ring)

/-- `a_k(t) = x_k/(1+x_k t)` has derivative `-a_k(t)²` for `t ≥ 0`. -/
private theorem hasDerivAt_ak (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (k : Fin 7) :
    HasDerivAt (fun s => x k / (1 + x k * s)) (-(x k / (1 + x k * t)) ^ 2) t := by
  have hpos : (0:ℝ) < 1 + x k * t := by nlinarith [mul_nonneg (hx k) ht]
  have hd : HasDerivAt (fun s : ℝ => 1 + x k * s) (x k) t := by
    simpa using ((hasDerivAt_id t).const_mul (x k)).const_add 1
  have h := (hasDerivAt_const t (x k)).div hd hpos.ne'
  convert h using 1
  rw [div_pow]; ring

/-- `ContinuousOn (a_k)` on `[0,∞)`. -/
private theorem continuousOn_ak (hx : ∀ k, 0 ≤ x k) (k : Fin 7) :
    ContinuousOn (fun s => x k / (1 + x k * s)) (Ici 0) := by
  refine ContinuousOn.div continuousOn_const (by fun_prop) (fun s hs => ?_)
  have : (0:ℝ) ≤ s := hs; nlinarith [mul_nonneg (hx k) this]

/-- `ContinuousOn S₁`, `ContinuousOn S₂` on `[0,∞)`. -/
private theorem continuousOn_sOne (hx : ∀ k, 0 ≤ x k) (i : Fin 7) :
    ContinuousOn (sOne x i) (Ici 0) :=
  continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul (continuousOn_ak hx k))

private theorem continuousOn_sTwo (hx : ∀ k, 0 ≤ x k) (i : Fin 7) :
    ContinuousOn (sTwo x i) (Ici 0) :=
  continuousOn_finsetSum _ (fun k _ => continuousOn_const.mul ((continuousOn_ak hx k).pow 2))

/-- `S₁' = -S₂`. -/
theorem hasDerivAt_sOne (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    HasDerivAt (sOne x i) (-sTwo x i t) t := by
  have he : -sTwo x i t
      = ∑ k, (if k = i then (3:ℝ) else 1) * (-(x k / (1 + x k * t)) ^ 2) := by
    rw [sTwo, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [show sOne x i = fun s => ∑ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * s)) from rfl,
    he]
  exact HasDerivAt.fun_sum (fun k _ => (hasDerivAt_ak hx ht k).const_mul _)

/-- `S₂' = -2 S₃`. -/
theorem hasDerivAt_sTwo (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    HasDerivAt (sTwo x i) (-2 * sThree x i t) t := by
  have he : -2 * sThree x i t
      = ∑ k, (if k = i then (3:ℝ) else 1)
        * (2 * (x k / (1 + x k * t)) ^ (2 - 1) * -(x k / (1 + x k * t)) ^ 2) := by
    rw [sThree, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)
  rw [show sTwo x i
      = fun s => ∑ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * s)) ^ 2 from rfl, he]
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  exact ((hasDerivAt_ak hx ht k).pow 2).const_mul _

/-- `S₁(0) = 7 + 2 x_i`. -/
theorem sOne_zero (hsum : ∑ k, x k = 7) (i : Fin 7) : sOne x i 0 = 7 + 2 * x i := by
  rw [sOne]
  have hpt : ∀ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * 0))
      = x k + (if k = i then 2 * x k else 0) := by
    intro k; simp only [mul_zero, add_zero, div_one]; split <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, hsum,
    Finset.sum_ite_eq' Finset.univ i (fun k => 2 * x k)]
  simp

/-- `S₂(0) = 7(1 + d) + 2 x_i²`. -/
theorem sTwo_zero (hsum : ∑ k, x k = 7) (i : Fin 7) :
    sTwo x i 0 = 7 * (1 + spread x) + 2 * (x i) ^ 2 := by
  rw [sTwo, ← sumSq_eq hsum]
  have hpt : ∀ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * 0)) ^ 2
      = x k ^ 2 + (if k = i then 2 * (x k) ^ 2 else 0) := by
    intro k; simp only [mul_zero, add_zero, div_one]; split <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i (fun k => 2 * (x k) ^ 2)]
  simp

/-- **The convexity inequality** (`main.tex` lines 3493–3509): `k_i S₂(t) ≤ S₁(t)²`. -/
theorem sOne_sq_ge (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    kVal x i * sTwo x i t ≤ sOne x i t ^ 2 := by
  have hS2pos : ∀ {s : ℝ}, 0 ≤ s → 0 < sTwo x i s := fun hs => sTwo_pos hx hsum hs i
  have hmono : MonotoneOn (fun s => sOne x i s ^ 2 / sTwo x i s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuousOn_sOne hx i).pow 2).div (continuousOn_sTwo hx i)
        (fun s hs => (hS2pos hs).ne')
    · rw [interior_Ici]
      intro s hs
      have hs0 : (0:ℝ) ≤ s := le_of_lt hs
      exact (((hasDerivAt_sOne hx hs0 i).pow 2).div (hasDerivAt_sTwo hx hs0 i)
        (hS2pos hs0).ne').differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs0 : (0:ℝ) ≤ s := le_of_lt hs
      have hR := ((hasDerivAt_sOne hx hs0 i).pow 2).div (hasDerivAt_sTwo hx hs0 i) (hS2pos hs0).ne'
      change 0 ≤ deriv (sOne x i ^ 2 / sTwo x i) s
      rw [hR.deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hcs := sTwo_sq_le hx hs0 i
      have h1nn := sOne_nonneg hx hs0 i
      have hps : sOne x i s ^ (2 - 1) = sOne x i s := by norm_num
      simp only [Pi.pow_apply, hps]
      push_cast
      nlinarith [mul_nonneg h1nn (by linarith [hcs] :
        (0:ℝ) ≤ sOne x i s * sThree x i s - sTwo x i s ^ 2)]
  have hφt := hmono (le_refl (0:ℝ)) ht ht
  have hφ0 : sOne x i 0 ^ 2 / sTwo x i 0 = kVal x i := by
    rw [sOne_zero hsum, sTwo_zero hsum, kVal]
  simp only [] at hφt
  rw [hφ0, le_div_iff₀ (hS2pos ht)] at hφt
  exact hφt

/-- `S₁(t) = ∑_k x_k/(1+x_k t) + 2 x_i/(1+x_i t)`. -/
theorem sOne_eq (i : Fin 7) (t : ℝ) :
    sOne x i t = (∑ k, x k / (1 + x k * t)) + 2 * (x i / (1 + x i * t)) := by
  rw [sOne]
  have hpt : ∀ k, (if k = i then (3:ℝ) else 1) * (x k / (1 + x k * t))
      = x k / (1 + x k * t) + (if k = i then 2 * (x k / (1 + x k * t)) else 0) := by
    intro k; split <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i (fun k => 2 * (x k / (1 + x k * t)))]
  simp

/-- The Laplace factor `J(t) = (∏(1+x_k t))^{-1/2}` has derivative `-(1/2) J ∑ x_k/(1+x_k t)`. -/
theorem hasDerivAt_jKer (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (jKer x) (-(1/2) * jKer x t * (∑ k, x k / (1 + x k * t))) t := by
  have hP := hasDerivAt_prodKernel x t
  have hPpos : 0 < prodKernel x t := prodKernel_pos hx ht.le
  have hsqrtpos : 0 < Real.sqrt (prodKernel x t) := Real.sqrt_pos.mpr hPpos
  have hs : HasDerivAt (fun s => Real.sqrt (prodKernel x s))
      ((∑ i, (∏ j ∈ Finset.univ.erase i, (1 + x j * t)) * x i)
        / (2 * Real.sqrt (prodKernel x t))) t :=
    hP.sqrt hPpos.ne'
  have hinv := hs.inv hsqrtpos.ne'
  rw [prodKernel_logDeriv hx ht] at hinv
  have hval : -((prodKernel x t * ∑ i, x i / (1 + x i * t)) / (2 * Real.sqrt (prodKernel x t)))
        / Real.sqrt (prodKernel x t) ^ 2
      = -(1/2) * jKer x t * (∑ k, x k / (1 + x k * t)) := by
    rw [show jKer x t = (Real.sqrt (prodKernel x t))⁻¹ from rfl]
    set Q := Real.sqrt (prodKernel x t) with hQ
    have hQ2 : Q ^ 2 = prodKernel x t := Real.sq_sqrt hPpos.le
    rw [← hQ2]; field_simp
    rw [neg_inj]
    exact Finset.sum_congr rfl (fun k _ => by rw [mul_comm (x k) t])
  rw [← hval]
  exact hinv

/-- `Z_i(t) = J(t)/(1+x_i t)` has derivative `-(1/2) S₁(t) Z_i(t)` for `t > 0`. -/
theorem hasDerivAt_zOne (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 < t) (i : Fin 7) :
    HasDerivAt (fun s => jKer x s / (1 + x i * s))
      (-(1/2) * sOne x i t * (jKer x t / (1 + x i * t))) t := by
  have hJ := hasDerivAt_jKer hx ht
  have hden : HasDerivAt (fun s : ℝ => 1 + x i * s) (x i) t := by
    simpa using ((hasDerivAt_id t).const_mul (x i)).const_add 1
  have hdenpos : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
  have hdiv := hJ.div hden hdenpos.ne'
  have hval : (-(1/2) * jKer x t * (∑ k, x k / (1 + x k * t)) * (1 + x i * t)
        - jKer x t * x i) / (1 + x i * t) ^ 2
      = -(1/2) * sOne x i t * (jKer x t / (1 + x i * t)) := by
    rw [sOne_eq]
    set S := ∑ k, x k / (1 + x k * t) with hS
    field_simp
    ring
  rw [← hval]
  exact hdiv

/-- `Z_i(t) > 0` for `t ≥ 0`. -/
theorem zOne_pos (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    0 < jKer x t / (1 + x i * t) :=
  div_pos (jKer_pos hx ht) (by nlinarith [mul_nonneg (hx i) ht])

/-- **Convexity of `G = Z_i^{-2/m}`** (`main.tex` lines 3493–3509): for `2 < m ≤ k_i`, the function
`t ↦ (J(t)/(1+x_i t))^{-2/m}` is convex on `[0,∞)`. -/
theorem convexOn_zOne_rpow (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (i : Fin 7)
    {m : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i) :
    ConvexOn ℝ (Ici 0) (fun t => (jKer x t / (1 + x i * t)) ^ (-(2:ℝ)/m)) := by
  have hm0 : 0 < m := by linarith
  set c : ℝ := -(2:ℝ)/m with hc
  -- continuity on `[0,∞)`
  have hZcont : ContinuousOn (fun t => jKer x t / (1 + x i * t)) (Ici 0) := by
    have hjc : ContinuousOn (jKer x) (Ici 0) := by
      refine ContinuousOn.inv₀ ?_ (fun t ht => (Real.sqrt_pos.mpr (prodKernel_pos hx ht)).ne')
      exact (Real.continuous_sqrt.comp (continuous_prodKernel x)).continuousOn
    refine hjc.div ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
      (fun t ht => ?_)
    have : (0:ℝ) ≤ t := ht
    nlinarith [mul_nonneg (hx i) this]
  have hf : ContinuousOn (fun t => (jKer x t / (1 + x i * t)) ^ c) (Ici 0) :=
    hZcont.rpow_const (fun t ht => Or.inl (zOne_pos hx ht i).ne')
  -- first derivative on `(0,∞)`
  have hGder : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun s => (jKer x s / (1 + x i * s)) ^ c)
        (sOne x i t / m * (jKer x t / (1 + x i * t)) ^ c) t := by
    intro t ht
    have hZpos := zOne_pos hx ht.le i
    have hr := (hasDerivAt_zOne hx ht i).rpow_const (p := c) (Or.inl hZpos.ne')
    have hZc : (jKer x t / (1 + x i * t)) ^ (c - 1) * (jKer x t / (1 + x i * t))
        = (jKer x t / (1 + x i * t)) ^ c := by
      rw [← Real.rpow_add_one hZpos.ne', show c - 1 + 1 = c from by ring]
    have hval : -(1/2) * sOne x i t * (jKer x t / (1 + x i * t)) * c
          * (jKer x t / (1 + x i * t)) ^ (c - 1)
        = sOne x i t / m * (jKer x t / (1 + x i * t)) ^ c := by
      rw [← hZc, hc]
      field_simp
    rw [← hval]; exact hr
  -- second derivative on `(0,∞)`
  have hGder2 : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun s => sOne x i s / m * (jKer x s / (1 + x i * s)) ^ c)
        ((sOne x i t ^ 2 - m * sTwo x i t) / m ^ 2 * (jKer x t / (1 + x i * t)) ^ c) t := by
    intro t ht
    have h1 := (hasDerivAt_sOne hx ht.le i).div_const m
    have h2 := hGder ht
    have hprod := h1.mul h2
    have hval : -sTwo x i t / m * (jKer x t / (1 + x i * t)) ^ c
          + sOne x i t / m * (sOne x i t / m * (jKer x t / (1 + x i * t)) ^ c)
        = (sOne x i t ^ 2 - m * sTwo x i t) / m ^ 2 * (jKer x t / (1 + x i * t)) ^ c := by
      field_simp; ring
    rw [← hval]; exact hprod
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) hf
    (f' := fun t => sOne x i t / m * (jKer x t / (1 + x i * t)) ^ c)
    (f'' := fun t => (sOne x i t ^ 2 - m * sTwo x i t) / m ^ 2 * (jKer x t / (1 + x i * t)) ^ c)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht; exact (hGder ht).hasDerivWithinAt
  · rw [interior_Ici] at ht; exact (hGder2 ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have ht0 : (0:ℝ) < t := ht
    have hZc : 0 < (jKer x t / (1 + x i * t)) ^ c := Real.rpow_pos_of_pos (zOne_pos hx ht0.le i) _
    have hs := sOne_sq_ge hx hsum ht0.le i
    have hmstwo : m * sTwo x i t ≤ kVal x i * sTwo x i t :=
      mul_le_mul_of_nonneg_right hmk (sTwo_nonneg i t)
    have hnum : 0 ≤ sOne x i t ^ 2 - m * sTwo x i t := by linarith
    exact mul_nonneg (div_nonneg hnum (sq_nonneg m)) hZc.le

end HarmonicMap
