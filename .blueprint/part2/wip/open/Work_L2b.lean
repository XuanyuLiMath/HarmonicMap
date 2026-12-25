module

public import P2.Work_L2a
public import P2.Work_L1

/-!
# II.C.1: the fourth–moment Laplace formulas (L2)

`main.tex` lines 3510–3516.  Specializing the two–coordinate integration by parts to
`F(s) = (1 + t s)^{-9/2}` and using `L1` gives, for `t > 0`,
`63 ∫ ξ_i² ξ_j² (1+t s)^{-11/2} = J(t)/((1 + x_i t)(1 + x_j t))` for `i ≠ j`, and
`21 ∫ ξ_i⁴ (1+t s)^{-11/2} = J(t)/(1 + x_i t)²`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- Continuity on the sphere of `ξ ↦ ξ_i² ξ_j² (1 + t s)^p` for `t ≥ 0`. -/
private theorem cont_coordSq2_rpow (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin 7) (p : ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ p) := by
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hcoordi : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
    (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hcoordj : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j) :=
    (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  refine ((hcoordi.pow 2).mul (hcoordj.pow 2)).mul (Continuous.rpow_const (by fun_prop) ?_)
  intro ξ
  left
  have hs := (powerForm_sphere_bound hx hsum ξ).1
  exact (by nlinarith [mul_nonneg ht hs] : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6)).ne'

/-- Smoothness hypotheses for `F(s) = (1 + t s)^{-9/2}`, `t > 0`. -/
private theorem hF9_contdiff {t : ℝ} (ht : 0 < t) (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) :
    ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      ContDiffAt ℝ ∞ (fun s => (1 + t * s) ^ (-(9:ℝ)/2)) (powerForm x 1 ξ) := by
  intro ξ hξ
  have hpos : (0:ℝ) < 1 + t * powerForm x 1 ξ := by
    have hs := (powerForm_sphere_bound hx hsum ⟨ξ, hξ⟩).1
    nlinarith [mul_nonneg ht.le hs]
  have hpoly : ContDiffAt ℝ ∞ (fun s : ℝ => 1 + t * s) (powerForm x 1 ξ) := by fun_prop
  exact hpoly.rpow_const_of_ne hpos.ne'

/-- Derivative hypothesis for `F(s) = (1 + t s)^{-9/2}`, `t > 0`. -/
private theorem hF9_deriv {t : ℝ} (ht : 0 < t) (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) :
    ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      HasDerivAt (fun s => (1 + t * s) ^ (-(9:ℝ)/2))
        ((fun s => -(9:ℝ)/2 * t * (1 + t * s) ^ (-(11:ℝ)/2)) (powerForm x 1 ξ))
        (powerForm x 1 ξ) := by
  intro ξ hξ
  have hpos : (0:ℝ) < 1 + t * powerForm x 1 ξ := by
    have hs := (powerForm_sphere_bound hx hsum ⟨ξ, hξ⟩).1
    nlinarith [mul_nonneg ht.le hs]
  have hb : HasDerivAt (fun s : ℝ => (1 + t * s) ^ (-(9:ℝ)/2))
      (t * 1 * (-(9:ℝ)/2) * (1 + t * powerForm x 1 ξ) ^ (-(9:ℝ)/2 - 1)) (powerForm x 1 ξ) :=
    ((HasDerivAt.const_mul t (hasDerivAt_id _)).const_add 1).rpow_const (Or.inl hpos.ne')
  convert hb using 1
  rw [show (-(9:ℝ)/2 - 1) = -(11:ℝ)/2 by ring]; ring

/-- **L2, off–diagonal** (`main.tex` lines 3510–3516): for `i ≠ j` and `t > 0`,
`63 ∫ ξ_i² ξ_j² (1+t s)^{-11/2} = J(t)/((1 + x_i t)(1 + x_j t))`. -/
theorem moment4_ne (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t)
    {i j : Fin 7} (hij : i ≠ j) :
    63 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂(sphereMeasure (𝔼 6))
      = jKer x t / ((1 + x i * t) * (1 + x j * t)) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hdi : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
  have hdj : (0:ℝ) < 1 + x j * t := by nlinarith [mul_nonneg (hx j) ht.le]
  have hibp := twoCoord_ibp x hij (F := fun s => (1 + t * s) ^ (-(9:ℝ)/2))
    (F' := fun s => -(9:ℝ)/2 * t * (1 + t * s) ^ (-(11:ℝ)/2))
    (hF9_contdiff ht hx hsum) (hF9_deriv ht hx hsum)
  -- rewrite the integrand as `ξ_i² a^{-9/2} - 9 (1 + t x_j) (ξ_i² ξ_j² a^{-11/2})`
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (((ξ : 𝔼 6) i ^ 2 - 9 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2))
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))
        + 2 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) * (x j - powerForm x 1 (ξ : 𝔼 6))
          * (-(9:ℝ)/2 * t * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2))
      = (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
        - 9 * (1 + t * x j) * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) := by
    intro ξ
    have hpos : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
      have hs := (powerForm_sphere_bound hx hsum ξ).1
      nlinarith [mul_nonneg ht.le hs]
    have hab : (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
        = (1 + t * powerForm x 1 (ξ : 𝔼 6)) * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) := by
      rw [show (-(9:ℝ)/2) = 1 + (-(11:ℝ)/2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [hab]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hibp
  have hintA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)
  have hintB0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq2_rpow hx hsum ht.le i j _)
  rw [integral_sub hintA (hintB0.const_mul _), integral_const_mul] at hibp
  -- `∫ ξ_i² a^{-9/2} = jKer/(7(1+x_i t))` by L1
  have hL1 := iKer_moment2 hx hsum ht i
  have hM9 : (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
      = jKer x t / (1 + x i * t) / 7 := by
    rw [eq_div_iff (by norm_num : (7:ℝ) ≠ 0)]
    rw [show (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ) * 7
        = 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ by ring]
    rw [hL1]
  rw [hM9] at hibp
  -- solve
  set M := ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
    * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂σ with hMdef
  have hsolve : 63 * M = jKer x t / ((1 + x i * t) * (1 + x j * t)) := by
    have h9j : (0:ℝ) < 1 + t * x j := by nlinarith [mul_nonneg (hx j) ht.le]
    field_simp at hibp ⊢
    nlinarith [hibp, h9j, hdi, hdj, mul_comm (x j) t]
  exact hsolve

/-- **L2, diagonal** (`main.tex` lines 3510–3516): for `t > 0`,
`21 ∫ ξ_i⁴ (1+t s)^{-11/2} = J(t)/(1 + x_i t)²`. -/
theorem moment4_diag (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) (i : Fin 7) :
    21 * ∫ ξ, (ξ : 𝔼 6) i ^ 4
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂(sphereMeasure (𝔼 6))
      = jKer x t / (1 + x i * t) ^ 2 := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hdi : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
  have hibp := cube_ibp x i (F := fun s => (1 + t * s) ^ (-(9:ℝ)/2))
    (F' := fun s => -(9:ℝ)/2 * t * (1 + t * s) ^ (-(11:ℝ)/2))
    (hF9_contdiff ht hx hsum) (hF9_deriv ht hx hsum)
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ((3 * (ξ : 𝔼 6) i ^ 2 - 9 * (ξ : 𝔼 6) i ^ 4)
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))
        + 2 * (ξ : 𝔼 6) i ^ 4 * (x i - powerForm x 1 (ξ : 𝔼 6))
          * (-(9:ℝ)/2 * t * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2))
      = 3 * ((ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))
        - 9 * (1 + t * x i) * ((ξ : 𝔼 6) i ^ 4
            * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) := by
    intro ξ
    have hpos : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
      have hs := (powerForm_sphere_bound hx hsum ξ).1
      nlinarith [mul_nonneg ht.le hs]
    have hab : (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
        = (1 + t * powerForm x 1 (ξ : 𝔼 6)) * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) := by
      rw [show (-(9:ℝ)/2) = 1 + (-(11:ℝ)/2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [hab]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hibp
  have hcont4 : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 4
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) := by
    have hcoordi : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
      (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
      (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
    refine (hcoordi.pow 4).mul (Continuous.rpow_const (by fun_prop) ?_)
    intro ξ; left
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    exact (by nlinarith [mul_nonneg ht.le hs] : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6)).ne'
  have hintA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)
  have hintB0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 4
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ hcont4
  rw [integral_sub (hintA.const_mul _) (hintB0.const_mul _), integral_const_mul,
    integral_const_mul] at hibp
  have hL1 := iKer_moment2 hx hsum ht i
  have hM9 : (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
      = jKer x t / (1 + x i * t) / 7 := by
    rw [eq_div_iff (by norm_num : (7:ℝ) ≠ 0)]
    rw [show (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ) * 7
        = 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ by ring]
    rw [hL1]
  rw [hM9] at hibp
  set M := ∫ ξ, (ξ : 𝔼 6) i ^ 4 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂σ with hMdef
  have h9i : (0:ℝ) < 1 + t * x i := by nlinarith [mul_nonneg (hx i) ht.le]
  field_simp at hibp ⊢
  nlinarith [hibp, h9i, hdi, mul_comm (x i) t]

end HarmonicMap
