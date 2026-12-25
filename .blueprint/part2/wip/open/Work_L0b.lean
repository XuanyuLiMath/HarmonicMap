module

public import P2.Work_L0a

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- Continuity on the sphere of `ξ ↦ ξ_i^2 · (1 + t·s)^p` for `t ≥ 0`. -/
theorem cont_coordSq_rpow (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 7) (p : ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ p) := by
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hcoord : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  refine (hcoord.pow 2).mul (Continuous.rpow_const (by fun_prop) ?_)
  intro ξ
  left
  have hs := (powerForm_sphere_bound hx hsum ξ).1
  have : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by nlinarith [mul_nonneg ht hs]
  exact this.ne'

/-- The simplified derivative of `iKer`: `I'(t) = -(7/2) ∫ s (1 + t·s)^{-9/2}`. -/
theorem hasDerivAt_iKer' (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (iKer x)
      ((-(7:ℝ)/2) * ∫ ξ, powerForm x 1 (ξ : 𝔼 6)
        * (1 + t₀ * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂(sphereMeasure (𝔼 6))) t₀ := by
  have h := hasDerivAt_iKer hx hsum ht₀
  convert h using 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [show (-(7:ℝ)/2 - 1) = -(9:ℝ)/2 by ring]
  ring

/-- **L0'** (`main.tex` line 3516): `I(t) = 7(1 + x_i t) ∫ ξ_i² (1 + t·s)^{-9/2}`. -/
theorem iKer_ibp (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) (i : Fin 7) :
    iKer x t = 7 * (1 + x i * t) * ∫ ξ, (ξ : 𝔼 6) i ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂(sphereMeasure (𝔼 6)) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  set F : ℝ → ℝ := fun w => (1 + t * w) ^ (-(7:ℝ)/2) with hFdef
  set F' : ℝ → ℝ := fun w => t * 1 * (-(7:ℝ)/2) * (1 + t * w) ^ (-(7:ℝ)/2 - 1) with hF'def
  have hposw : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
    intro ξ
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    nlinarith [mul_nonneg ht.le hs]
  have hF : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ F (powerForm x 1 ξ) := by
    intro ξ hξ
    have hne : (1 + t * powerForm x 1 ξ) ≠ 0 := by
      have := hposw ⟨ξ, hξ⟩; exact this.ne'
    have hpoly : ContDiffAt ℝ ∞ (fun w : ℝ => 1 + t * w) (powerForm x 1 ξ) := by fun_prop
    exact hpoly.rpow_const_of_ne hne
  have hF' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      HasDerivAt F (F' (powerForm x 1 ξ)) (powerForm x 1 ξ) := by
    intro ξ hξ
    have hne : (1 + t * powerForm x 1 ξ) ≠ 0 := by
      have := hposw ⟨ξ, hξ⟩; exact this.ne'
    have hb : HasDerivAt (fun w : ℝ => 1 + t * w) (t * 1) (powerForm x 1 ξ) :=
      (HasDerivAt.const_mul t (hasDerivAt_id _)).const_add 1
    exact hb.rpow_const (Or.inl hne)
  obtain ⟨hint, hzero⟩ := zeroMean_coord_ibp x i hF hF'
  -- pointwise rewrite of the IBP integrand
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (1 - 7 * (ξ : 𝔼 6) i ^ 2) * F (powerForm x 1 ξ)
        + 2 * (ξ : 𝔼 6) i ^ 2 * (x i - powerForm x 1 ξ) * F' (powerForm x 1 ξ)
      = (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)
        - 7 * (1 + x i * t) * ((ξ : 𝔼 6) i ^ 2
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) := by
    intro ξ
    have hp := hposw ξ
    set s := powerForm x 1 (ξ : 𝔼 6) with hs
    have hAB : (1 + t * s) ^ (-(7:ℝ)/2) = (1 + t * s) * (1 + t * s) ^ (-(9:ℝ)/2) := by
      rw [show (-(7:ℝ)/2) = 1 + (-(9:ℝ)/2) by ring, Real.rpow_add hp, Real.rpow_one]
    have hF'exp : (1 + t * s) ^ (-(7:ℝ)/2 - 1) = (1 + t * s) ^ (-(9:ℝ)/2) := by
      rw [show (-(7:ℝ)/2 - 1) = -(9:ℝ)/2 by ring]
    simp only [hFdef, hF'def, hF'exp]
    rw [hAB]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hzero
  -- split the integral
  have hIntA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)) σ := by
    refine integrable_sphere_of_continuous 6 _ (Continuous.rpow_const ?_ ?_)
    · exact continuous_const.add (continuous_const.mul hscont)
    · intro ξ; left; exact (hposw ξ).ne'
  have hIntB0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)
  have hIntB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      7 * (1 + x i * t) * ((ξ : 𝔼 6) i ^ 2
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))) σ := hIntB0.const_mul _
  rw [integral_sub hIntA hIntB, integral_const_mul] at hzero
  have hI : iKer x t = ∫ ξ, (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) ∂σ := rfl
  rw [hI]; linarith [hzero]

end HarmonicMap
