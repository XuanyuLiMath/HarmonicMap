module

public import P2.Work_jens
public import P2.Work_integ
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# II.C.1: monotonicity of the Laplace ratio `ρ = Z_i/P`

`main.tex` lines 3510–3516 (Chebyshev step).  With `P(t) = (1+μ_i t)^{-9/2}`, the ratio
`ρ(t) = Z_i(t)/P(t) = (J/(1+x_i t))·(1+μ_i t)^{9/2}` is nondecreasing on `[0,∞)`: its square
`R(t) = (1+μ_i t)^9/(∏(1+x_k t)·(1+x_i t)²)` has nonnegative derivative by the Jensen bound.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `R(t) = (1+μt)^9/(∏(1+x_k t)·(1+x_i t)²)` is nondecreasing on `[0,∞)`. -/
theorem Rratio_mono (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (i : Fin 7) :
    MonotoneOn (fun t => (1 + (7 + 2 * x i) / 9 * t) ^ 9
      / (prodKernel x t * (1 + x i * t) ^ 2)) (Ici 0) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hcontD : Continuous (fun t => prodKernel x t * (1 + x i * t) ^ 2) :=
    (continuous_prodKernel x).mul
      ((continuous_const.add (continuous_const.mul continuous_id)).pow 2)
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · -- continuity
    refine ContinuousOn.div ?_ hcontD.continuousOn ?_
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 9).continuousOn
    · intro t ht
      have ht0 : (0:ℝ) ≤ t := ht
      exact (mul_pos (prodKernel_pos hx ht0) (by nlinarith [mul_nonneg (hx i) ht0] : _)).ne'
  · -- differentiability on Ioi 0
    rw [interior_Ici]
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have hDne : prodKernel x s * (1 + x i * s) ^ 2 ≠ 0 :=
      (mul_pos (prodKernel_pos hx hs0.le) (by nlinarith [mul_nonneg (hx i) hs0.le] : _)).ne'
    exact (((((hasDerivAt_id s).const_mul μ).const_add 1).pow 9).div
      ((hasDerivAt_prodKernel x s).mul
        ((((hasDerivAt_id s).const_mul (x i)).const_add 1).pow 2)) hDne).differentiableAt
        |>.differentiableWithinAt
  · -- deriv ≥ 0 on Ioi 0
    rw [interior_Ici]
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have hpe : (0:ℝ) < 1 + x i * s := by nlinarith [mul_nonneg (hx i) hs0.le]
    have hme : (0:ℝ) < 1 + μ * s := by nlinarith [mul_nonneg hμpos.le hs0.le]
    have hprod := prodKernel_pos hx hs0.le
    have hDne : prodKernel x s * (1 + x i * s) ^ 2 ≠ 0 := (mul_pos hprod (by positivity)).ne'
    set p : ℝ := ∏ j ∈ Finset.univ.erase i, (1 + x j * s) with hpdef
    set q : ℝ := ∑ k, (∏ j ∈ Finset.univ.erase k, (1 + x j * s)) * x k with hqdef
    have hpk : prodKernel x s = (1 + x i * s) * p := by
      rw [prodKernel, hpdef]
      exact (Finset.mul_prod_erase Finset.univ (fun j => 1 + x j * s) (Finset.mem_univ i)).symm
    have h1N : HasDerivAt (fun t : ℝ => 1 + μ * t) μ s := by
      simpa using ((hasDerivAt_id s).const_mul μ).const_add 1
    have h2D : HasDerivAt (fun t : ℝ => 1 + x i * t) (x i) s := by
      simpa using ((hasDerivAt_id s).const_mul (x i)).const_add 1
    have hN : HasDerivAt (fun t => (1 + μ * t) ^ 9) (9 * (1 + μ * s) ^ 8 * μ) s := by
      convert h1N.pow 9 using 1
    have hp2 : HasDerivAt (fun t : ℝ => (1 + x i * t) ^ 2) (2 * (1 + x i * s) * x i) s := by
      convert h2D.pow 2 using 1; push_cast; ring
    have hD : HasDerivAt (fun t => prodKernel x t * (1 + x i * t) ^ 2)
        (q * (1 + x i * s) ^ 2 + prodKernel x s * (2 * (1 + x i * s) * x i)) s := by
      convert (hasDerivAt_prodKernel x s).mul hp2 using 1
    have hR := hN.div hD hDne
    change 0 ≤ deriv ((fun t => (1 + μ * t) ^ 9)
      / (fun t => prodKernel x t * (1 + x i * t) ^ 2)) s
    rw [hR.deriv]
    apply div_nonneg _ (sq_nonneg _)
    -- Jensen, cleared of denominators
    have hJ : (q + 2 * x i * p) * (1 + μ * s) ≤ 9 * μ * prodKernel x s := by
      have hlog := logDeriv_le hx hsum hs0.le i
      rw [← hμdef] at hlog
      have hS1 : prodKernel x s * ((∑ k, x k / (1 + x k * s)) + 2 * (x i / (1 + x i * s)))
          = q + 2 * x i * p := by
        rw [mul_add, hqdef, ← prodKernel_logDeriv hx hs0]
        congr 1
        rw [hpk]; field_simp
      have h2 : q + 2 * x i * p ≤ prodKernel x s * (9 * μ / (1 + μ * s)) := by
        rw [← hS1]; exact mul_le_mul_of_nonneg_left hlog hprod.le
      have hfinal : prodKernel x s * (9 * μ / (1 + μ * s)) * (1 + μ * s)
          = 9 * μ * prodKernel x s := by
        field_simp
      have h3 := mul_le_mul_of_nonneg_right h2 hme.le
      rw [hfinal] at h3
      exact h3
    -- numerator identity and nonnegativity
    have hid : 9 * (1 + μ * s) ^ 8 * μ * (prodKernel x s * (1 + x i * s) ^ 2)
          - (1 + μ * s) ^ 9 * (q * (1 + x i * s) ^ 2 + prodKernel x s * (2 * (1 + x i * s) * x i))
        = (1 + μ * s) ^ 8 * (1 + x i * s) ^ 2
          * (9 * μ * prodKernel x s - (1 + μ * s) * (q + 2 * x i * p)) := by
      rw [hpk]; ring
    rw [hid]
    apply mul_nonneg (by positivity)
    nlinarith [hJ]

/-- `ρ = Z_i/P` is nondecreasing on `[0,∞)`. -/
theorem rho_mono (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (i : Fin 7) :
    MonotoneOn (fun t => (jKer x t / (1 + x i * t)) * (1 + (7 + 2 * x i) / 9 * t) ^ ((9:ℝ)/2))
      (Ici 0) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hsqrt : ∀ t ∈ Ici (0:ℝ),
      √((1 + μ * t) ^ 9 / (prodKernel x t * (1 + x i * t) ^ 2))
        = (jKer x t / (1 + x i * t)) * (1 + μ * t) ^ ((9:ℝ)/2) := by
    intro t ht
    have ht0 : (0:ℝ) ≤ t := ht
    have hpe : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0]
    have hme : (0:ℝ) < 1 + μ * t := by nlinarith [mul_nonneg hμpos.le ht0]
    have hprod := prodKernel_pos hx ht0
    have hjsq : jKer x t ^ 2 = (prodKernel x t)⁻¹ := by
      rw [jKer, inv_pow, Real.sq_sqrt hprod.le]
    have hρnn : 0 ≤ (jKer x t / (1 + x i * t)) * (1 + μ * t) ^ ((9:ℝ)/2) :=
      mul_nonneg (div_nonneg (jKer_nonneg x t) hpe.le) (Real.rpow_nonneg hme.le _)
    have h92 : ((1 + μ * t) ^ ((9:ℝ)/2)) ^ 2 = (1 + μ * t) ^ 9 := by
      rw [← Real.rpow_natCast ((1 + μ * t) ^ ((9:ℝ)/2)) 2, ← Real.rpow_mul hme.le,
        show ((9:ℝ)/2 * ((2:ℕ):ℝ)) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [← Real.sqrt_sq hρnn]
    congr 1
    rw [mul_pow, div_pow, hjsq, h92]
    field_simp
  refine MonotoneOn.congr (Real.sqrt_monotone.comp_monotoneOn (Rratio_mono hx hsum i)) ?_
  intro t ht
  rw [Function.comp_apply, hsqrt t ht]

end HarmonicMap
