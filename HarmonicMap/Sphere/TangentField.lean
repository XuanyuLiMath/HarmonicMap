module

public import HarmonicMap.Sphere.Defect
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.SpectralGap

/-!
# Tangent fields on the sphere: the link inequality of `lem:model`

`main.tex` `lem:model` (lines 296–322): for the identity link the first Jacobi eigenvalue is
`2 - d`, which is the inequality `∫ |dW|² ≥ 2 ∫ |W|²` for tangent fields `W` on `S^d` in the
extrinsic calculus (`|dW|² = |∇W|² + |W|²` in the notation of the paper). The paper uses the Bochner
formula. Here `W` is split into its mean `c`, its first harmonic `W₁` and the rest `R`: the spectral
gap gives `∫ |dW|² ≥ d ∫ |W₁|² + 2 (d + 1) ∫ |R|²`, and testing `ξ · W = 0` against `ξ · c` gives
`|c|² ≤ d ∫ |R|²`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- For a tangent field `W` on `S^d` the mean is controlled by the part beyond the first harmonic:
`|W̄|² ≤ d ∫ |W - W̄ - Π₁W|²`. -/
theorem normSq_sphereAverage_le_of_tangent {d : ℕ} (hd : 1 ≤ d)
    {W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ)
    (htan : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ⟪ξ, W ξ⟫ = 0) :
    ‖sphereAverage W‖ ^ 2 ≤ (d : ℝ) * ∫ ξ, ‖W ξ - sphereAverage W - firstHarmonic W ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  set c := sphereAverage W with hc
  set B := firstHarmonic W with hB
  set μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) with hμ
  set R : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun ξ => W ξ - c - B ξ with hR
  have hcW : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => W ξ :=
    continuous_sphere_restrict hW.continuousOn
  have hcx : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) := continuous_subtype_val
  have hcB : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => B ξ :=
    B.continuous.comp hcx
  have hcR : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => R ξ :=
    (hcW.sub continuous_const).sub hcB
  have hcl : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ) := hcx.inner continuous_const
  have hn : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ‖(ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := fun ξ => mem_sphere_zero_iff_norm.mp ξ.2
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- second moment of `⟨ξ, c⟩`
  have m2 : ∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ) ^ 2 ∂μ
      = ‖c‖ ^ 2 / ((d : ℝ) + 1) := by
    have := sphere_inner_moment d c c
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]; exact integral_congr_ae (.of_forall fun ξ => by simp only; ring)
  -- `∫ ⟨R, ⟨ξ,c⟩ ξ⟩ = - |c|² / (d+1)`
  have hodd : ∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), B ξ⟫ : ℝ)
      * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ ∂μ = 0 :=
    sphere_integral_eq_zero_of_odd (f := fun x => (⟪x, B x⟫ : ℝ) * ⟪x, c⟫) fun x => by
      simp only [map_neg, inner_neg_left, inner_neg_right]; ring
  have hRmean : ∫ ξ, R ξ ∂μ = 0 := (firstHarmonic_residual_moments d W hW).1
  have iR : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => R ξ) μ :=
    integrable_sphere_of_continuous d _ hcR
  have hRc : ∫ ξ, (⟪c, R ξ⟫ : ℝ) ∂μ = 0 := by
    rw [integral_inner iR, hRmean, inner_zero_right]
  have i1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ) ^ 2) μ :=
    integrable_sphere_of_continuous d _ (hcl.pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), B ξ⟫ : ℝ)
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫) μ :=
    integrable_sphere_of_continuous d _ ((hcx.inner hcB).mul hcl)
  have i3 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), R ξ⟫ : ℝ)
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫) μ :=
    integrable_sphere_of_continuous d _ ((hcx.inner hcR).mul hcl)
  have hRl : ∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), R ξ⟫ : ℝ)
      * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ ∂μ = -(‖c‖ ^ 2 / ((d : ℝ) + 1)) := by
    have h0 : ∫ ξ, ((⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ) ^ 2
        + (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), B ξ⟫ : ℝ)
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
        + (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), R ξ⟫ : ℝ)
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫) ∂μ = 0 := by
      rw [← integral_zero (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ℝ (μ := μ)]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      have h := htan ξ ξ.2
      have hWe : W ξ = c + B ξ + R ξ := by simp only [hR]; abel
      rw [hWe, inner_add_right, inner_add_right] at h
      simp only
      linear_combination (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ) * h
    rw [integral_add (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ) ^ 2
        + (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), B ξ⟫ : ℝ)
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫) (i1.add i2) i3,
      integral_add i1 i2, m2, hodd] at h0
    linarith
  -- complete the square with `V = ⟨ξ,c⟩ ξ - c/(d+1)` and `t = (d+1)/d`
  set e : ℝ := ((d : ℝ) + 1)⁻¹ with he
  set t : ℝ := ((d : ℝ) + 1) / d with ht
  have hvec : ∀ x y : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ = 1 →
      ‖y + t • ((⟪x, c⟫ : ℝ) • x - e • c)‖ ^ 2
        = ‖y‖ ^ 2 + 2 * t * ((⟪x, y⟫ : ℝ) * ⟪x, c⟫) - 2 * t * e * ⟪c, y⟫
          + t ^ 2 * (1 - 2 * e) * ⟪x, c⟫ ^ 2 + t ^ 2 * e ^ 2 * ‖c‖ ^ 2 := fun x y hx => by
    have h1 : ‖(⟪x, c⟫ : ℝ) • x - e • c‖ ^ 2
        = (1 - 2 * e) * ⟪x, c⟫ ^ 2 + e ^ 2 * ‖c‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, hx, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    have h2 : (⟪y, (⟪x, c⟫ : ℝ) • x - e • c⟫ : ℝ) = ⟪x, y⟫ * ⟪x, c⟫ - e * ⟪c, y⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm x y,
        real_inner_comm c y]
      ring
    rw [norm_add_sq_real, real_inner_smul_right, h2, norm_smul, mul_pow, h1, Real.norm_eq_abs,
      sq_abs]
    ring
  have iRn : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖R ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous d _ (hcR.norm.pow 2)
  have iRc : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪c, R ξ⟫ : ℝ)) μ := integrable_sphere_of_continuous d _ (continuous_const.inner hcR)
  have hlin : ∀ (f₁ f₂ f₃ f₄ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) (a b g k : ℝ),
      Integrable f₁ μ → Integrable f₂ μ → Integrable f₃ μ → Integrable f₄ μ →
      ∫ ξ, (f₁ ξ + a * f₂ ξ - b * f₃ ξ + g * f₄ ξ + k) ∂μ
        = ∫ ξ, f₁ ξ ∂μ + a * ∫ ξ, f₂ ξ ∂μ - b * ∫ ξ, f₃ ξ ∂μ + g * ∫ ξ, f₄ ξ ∂μ + k := by
    intro f₁ f₂ f₃ f₄ a b g k h1 h2 h3 h4
    have e1 := integral_add h1 (h2.const_mul a)
    have e2 := integral_sub (h1.add (h2.const_mul a)) (h3.const_mul b)
    have e3 := integral_add ((h1.add (h2.const_mul a)).sub (h3.const_mul b)) (h4.const_mul g)
    have e4 := integral_add (((h1.add (h2.const_mul a)).sub (h3.const_mul b)).add
      (h4.const_mul g)) (integrable_const (μ := μ) k)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, integral_const, probReal_univ,
      one_smul] at e1 e2 e3 e4
    rw [e4, e3, e2, e1]
  have hsq : 0 ≤ ∫ ξ, ‖R ξ + t • ((⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ)
      • (ξ : EuclideanSpace ℝ (Fin (d + 1))) - e • c)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ => by positivity
  simp only [fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
    hvec (ξ : EuclideanSpace ℝ (Fin (d + 1))) (R ξ) (hn ξ)] at hsq
  rw [hlin _ _ _ _ _ _ _ _ iRn i3 iRc i1, hRl, hRc, m2] at hsq
  have hte : t * e = 1 / d := by rw [ht, he]; field_simp
  have hfin : 2 * t * -(‖c‖ ^ 2 / ((d : ℝ) + 1)) - 2 * t * e * 0
      + t ^ 2 * (1 - 2 * e) * (‖c‖ ^ 2 / ((d : ℝ) + 1)) + t ^ 2 * e ^ 2 * ‖c‖ ^ 2
      = -(‖c‖ ^ 2 / d) := by
    rw [ht, he]; field_simp; ring
  have hle : ‖c‖ ^ 2 / d ≤ ∫ ξ, ‖R ξ‖ ^ 2 ∂μ := by linarith
  rw [div_le_iff₀ hd0] at hle
  linarith

/-- `lem:model` as a link inequality: `2 ∫ |W|² ≤ ∫ |dW|²` for a smooth tangent field `W` on `S^d`,
`d ≥ 2`. -/
theorem two_mul_integral_normSq_le_of_tangent {d : ℕ} (hd : 2 ≤ d)
    {W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ)
    (htan : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ⟪ξ, W ξ⟫ = 0) :
    2 * ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ ξ, gradNormSq (homExt W) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have h1 := normSq_sphereAverage_le_of_tangent (by omega) hW htan
  have h2 := sphere_pythagoras d W hW
  have h3 := energy_split_firstHarmonic d W hW
  have hRs : ContDiffOn ℝ ∞ (homExt fun η => W η - sphereAverage W - firstHarmonic W η)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (hW.sub contDiffOn_const).sub
      (contDiffOn_homExt_of_contDiffOn (firstHarmonic W).contDiff.contDiffOn)
  have hm := firstHarmonic_residual_moments d W hW
  have h4 := spectral_gap d _ hRs hm.1 hm.2
  have h5 : 0 ≤ ∫ ξ, ‖firstHarmonic W ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integral_nonneg fun _ => by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [mul_nonneg (sub_nonneg.mpr hd2) h5]

end HarmonicMap
