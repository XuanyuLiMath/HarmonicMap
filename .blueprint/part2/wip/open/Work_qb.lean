module

public import P2.Work_tint13

/-!
# II.C.1: the `∫ h P` bound (Q–bound)

`main.tex` lines 3510–3516.  A quadratic tangent bound on `T/(1+(r-1)T)` with the optimal weight
`lam = 11(7+2x_i)/(49+50x_i)` gives
`∫₀^∞ (1+x_i t)⁻¹ (1+μ_i t)^{-9/2} dt ≤ 2(7+4x_i)/((49+50x_i)μ_i)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- **Q–bound** (`main.tex` line 3516): `∫ (1+x_i t)⁻¹ P ≤ 2(7+4x_i)/((49+50x_i)μ)`. -/
theorem qbound (hx : ∀ k, 0 ≤ x k) (i : Fin 7) (hxi : 0 < x i) :
    (∫ t in Ioi (0:ℝ), (1 + x i * t)⁻¹ * (1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2))
      ≤ 2 * (7 + 4 * x i) / ((49 + 50 * x i) * ((7 + 2 * x i) / 9)) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  set lam : ℝ := 11 * (7 + 2 * x i) / (49 + 50 * x i) with hlamdef
  set d1 : ℝ := x i * (2 * lam - lam ^ 2) with hd1def
  set d2 : ℝ := x i * lam ^ 2 * (x i - μ) with hd2def
  have h50 : (0:ℝ) < 49 + 50 * x i := by have := hx i; positivity
  -- pointwise bound
  have hpt : ∀ t ∈ Ioi (0:ℝ),
      (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)
        ≤ (1 + μ * t) ^ (-(9:ℝ)/2) - d1 * (t * (1 + μ * t) ^ (-(11:ℝ)/2))
          + d2 * (t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hpe : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_pos hμpos ht0]
    have hA13 : (0:ℝ) ≤ (1 + μ * t) ^ (-(13:ℝ)/2) := Real.rpow_nonneg hMpos.le _
    have e9 : (1 + μ * t) ^ (-(9:ℝ)/2) = (1 + μ * t) ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2) := by
      rw [← Real.rpow_natCast (1 + μ * t) 2, ← Real.rpow_add hMpos]; norm_num
    have e11 : (1 + μ * t) ^ (-(11:ℝ)/2) = (1 + μ * t) * (1 + μ * t) ^ (-(13:ℝ)/2) := by
      rw [show -(11:ℝ)/2 = 1 + -(13:ℝ)/2 by ring, Real.rpow_add hMpos, Real.rpow_one]
    rw [e9, e11]
    rw [show (1 + x i * t)⁻¹ * ((1 + μ * t) ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2))
        = ((1 + x i * t)⁻¹ * (1 + μ * t) ^ 2) * (1 + μ * t) ^ (-(13:ℝ)/2) by ring,
      show (1 + μ * t) ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)
          - d1 * (t * ((1 + μ * t) * (1 + μ * t) ^ (-(13:ℝ)/2)))
          + d2 * (t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2))
        = ((1 + μ * t) ^ 2 - d1 * (t * (1 + μ * t)) + d2 * t ^ 2)
            * (1 + μ * t) ^ (-(13:ℝ)/2) by ring]
    refine mul_le_mul_of_nonneg_right ?_ hA13
    rw [inv_mul_eq_div, div_le_iff₀ hpe, hd1def, hd2def]
    nlinarith [mul_nonneg (mul_nonneg hxi.le ht0.le)
      (sq_nonneg ((1 - lam) * (1 + μ * t) - lam * (x i - μ) * t))]
  -- integrability of the RHS
  have hRHSint : IntegrableOn (fun t => (1 + μ * t) ^ (-(9:ℝ)/2)
      - d1 * (t * (1 + μ * t) ^ (-(11:ℝ)/2)) + d2 * (t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)))
      (Ioi 0) :=
    ((integrable_P hμpos).sub ((integrable_tA11 hμpos).const_mul d1)).add
      ((integrable_t2A13 hμpos).const_mul d2)
  -- integral comparison
  have hmono := setIntegral_mono_on (integrable_hP i hμpos (hx i)) hRHSint measurableSet_Ioi hpt
  -- evaluate the RHS integral
  have hsub : IntegrableOn (fun t => (1 + μ * t) ^ (-(9:ℝ)/2)
      - d1 * (t * (1 + μ * t) ^ (-(11:ℝ)/2))) (Ioi 0) :=
    (integrable_P hμpos).sub ((integrable_tA11 hμpos).const_mul d1)
  rw [integral_add hsub ((integrable_t2A13 hμpos).const_mul d2),
    integral_sub (integrable_P hμpos) ((integrable_tA11 hμpos).const_mul d1),
    integral_const_mul, integral_const_mul, tInt9 hμpos, intTA11 hμpos, intT2A13 hμpos] at hmono
  refine hmono.trans (le_of_eq ?_)
  -- the optimal–weight algebraic identity
  rw [hd1def, hd2def, hlamdef, hμdef]
  have h7 : (0:ℝ) < 7 + 2 * x i := by have := hx i; linarith
  field_simp
  ring

end HarmonicMap
