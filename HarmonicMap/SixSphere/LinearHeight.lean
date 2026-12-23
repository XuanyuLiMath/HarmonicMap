module

public import HarmonicMap.SixSphere.OmittedColumns

/-!
# The product of a linear function and a height

For a smooth harmonic link `u : S⁶ → S^k`, a unit vector `b` perpendicular to the range of the first
harmonic, `y = u · b` and `χ = χ₀ + ⟨ξ, a⟩`: the energy of `χ y` (`main.tex` lines 1270–1271)
and the bounds for its components of degrees zero and one (lines 1272–1280).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `∫ |∇(χ y)|² = ∫ |∇u|² χ² y² + ∫ y² |∇f|²` for a height `y = u · b` and `χ = χ₀ + f`, `f`
linear (`main.tex` lines 1270–1271). -/
theorem integral_gradNormSq_linear_mul_height (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : 𝔼 6) (χ₀ : ℝ) (b : 𝔼 k) :
    ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) ∧
    ∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ⟪u ξ, b⟫ ^ 2 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ
          + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)) ∂(sphereMeasure (𝔼 6)) := by
  have hU := hu.contDiffOn
  have hy : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hU.inner ℝ contDiffOn_const
  have hf : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := by
    refine (contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)).congr fun x _ => ?_
    simp only [homExt, innerSL_apply_apply, real_inner_comm a]
  have hχ : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 6 => (χ₀ + ⟪ξ, a⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_const.add hf
  have hg : ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    hχ.mul hy
  have hψ : ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * ((χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)))
      ({0}ᶜ : Set (𝔼 6)) := hχ.mul hg
  refine ⟨hg, ?_⟩
  -- the equation of `y`, tested with `χ² y`
  have h1 := scalarJacobiBilin_const (d := 6) hu hharm 0 b hψ
  rw [zero_mul, scalarJacobiBilin] at h1
  have e := stdOrthonormalBasis ℝ (𝔼 6)
  have hp : ∀ ξ : sphere (0 : 𝔼 6) 1,
      gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ
        = gradInner (homExt fun ζ => (⟪u ζ, b⟫ : ℝ))
            (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * ((χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ))) ξ
          + ⟪u ξ, b⟫ ^ 2 * (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2) := fun ξ => by
    have d1 := hasFDerivAt_homExt_sphere hχ ξ.2
    have d2 := hasFDerivAt_homExt_sphere hy ξ.2
    have d3 := hasFDerivAt_homExt_sphere hg ξ.2
    have v1 := homExt_apply_sphere (fun ζ : 𝔼 6 => (χ₀ + ⟪ζ, a⟫ : ℝ)) ξ.2
    have v2 := homExt_apply_sphere (fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ.2
    have v3 := homExt_apply_sphere (fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ.2
    have e1 : ∀ v, fderiv ℝ (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 6) v
        = (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 6) v
          + ⟪u ξ, b⟫ * fderiv ℝ (homExt fun ζ : 𝔼 6 => (χ₀ + ⟪ζ, a⟫ : ℝ)) (ξ : 𝔼 6) v :=
      fun v => by
        refine (congrArg (fun T => T v) (d1.mul d2).fderiv).trans ?_
        simp only [v1, v2, add_apply, smul_apply, smul_eq_mul]
    have e2 : ∀ v, fderiv ℝ (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * ((χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)))
          (ξ : 𝔼 6) v
        = (χ₀ + ⟪(ξ : 𝔼 6), a⟫)
            * fderiv ℝ (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 6) v
          + (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫
            * fderiv ℝ (homExt fun ζ : 𝔼 6 => (χ₀ + ⟪ζ, a⟫ : ℝ)) (ξ : 𝔼 6) v := fun v => by
      refine (congrArg (fun T => T v) (d1.mul d3).fderiv).trans ?_
      simp only [v1, v3, add_apply, smul_apply, smul_eq_mul]
    have e3 : ∀ v, fderiv ℝ (homExt fun ζ : 𝔼 6 => (χ₀ + ⟪ζ, a⟫ : ℝ)) (ξ : 𝔼 6) v
        = ⟪v, a⟫ - ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), a⟫ := fun v => by
      have h2 := conformalField_clm (d := 6) (innerSL ℝ a) v ξ.2
      have h3 : (homExt fun ζ : 𝔼 6 => (χ₀ + ⟪ζ, a⟫ : ℝ))
          = fun x => χ₀ + homExt (fun ζ => innerSL ℝ a ζ) x := by
        funext x; simp only [homExt, innerSL_apply_apply, real_inner_comm a]
      rw [h3, fderiv_const_add]
      simpa only [conformalField, innerSL_apply_apply, smul_eq_mul, real_inner_comm a] using h2
    have s1 := (sum_linear_derivatives (0 : (𝔼 6) →L[ℝ] 𝔼 k) a 0 ξ.2
      (stdOrthonormalBasis ℝ (𝔼 6))).1
    rw [← s1, Finset.mul_sum, gradNormSq, gradInner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2, e1, e3]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  have hU' := hU.continuousOn
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ := continuous_sphere_restrict hU'
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hU).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have i1 := integrable_gradInner_add_mul (d := 6) (c := fun x => 0 - gradNormSq (homExt u) x)
    (continuousOn_const.sub (continuousOn_gradNormSq hU)) hy hψ
  simp only [RCLike.inner_apply, conj_trivial] at i1
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) ^ 2 *
      ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    ((cy.pow 2).mul ((((continuous_const.add cf).pow 2).mul ce).add
      (continuous_const.sub (cf.pow 2))))
  have h2 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ) = fun ξ : sphere (0 : 𝔼 6) 1 =>
      (gradInner (homExt fun ζ => (⟪u ζ, b⟫ : ℝ))
          (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * ((χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ))) ξ
        + (0 - gradNormSq (homExt u) ξ)
          * (⟪u ξ, b⟫ * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫))))
      + ⟪u ξ, b⟫ ^ 2 * ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) ^ 2 * gradNormSq (homExt u) ξ
          + (‖a‖ ^ 2 - ⟪(ξ : 𝔼 6), a⟫ ^ 2)) := by
    funext ξ
    rw [hp ξ]
    ring
  rw [h2, integral_add _ i2, h1, zero_add]
  refine i1.congr (Filter.Eventually.of_forall fun ξ => ?_)
  ring

/-- `|∫ f y ξ|² ≤ (4/147) |a|² ∫ y²` for `f = ⟨ξ, a⟩` and `∫ y = 0`: Cauchy–Schwarz with the
products `f ξ_v` minus their means, and the fourth moments (`main.tex` lines 1274–1280). -/
theorem normSq_integral_linear_mul_le {y : (𝔼 6) → ℝ}
    (hy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => y ξ)
    (hy0 : ∫ ξ, y ξ ∂(sphereMeasure (𝔼 6)) = 0) (a : 𝔼 6) :
    ‖∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * y ξ) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))‖ ^ 2
      ≤ 4 / 147 * ‖a‖ ^ 2 * ∫ ξ, y ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * y ξ) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) :=
    ⟨_, rfl⟩
  rw [← hm]
  have cf : ∀ v : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
    fun v => continuous_subtype_val.inner continuous_const
  have hY : 0 ≤ ∫ ξ, y ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := integral_nonneg fun ξ => sq_nonneg _
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) hY
  have hmpos : 0 < ‖m‖ ^ 2 := by positivity
  -- `|m|² = ∫ (f ⟨ξ, m⟩ - ⟨a, m⟩ / 7) y`
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ * y ξ) • (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((cf a).mul hy).smul continuous_subtype_val)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), a⟫ * y ξ) * (⟪(ξ : 𝔼 6), m⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((cf a).mul hy).mul (cf m))
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪a, m⟫ / 7 * y ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul hy)
  have e1 : ‖m‖ ^ 2 = ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * y ξ * ⟪(ξ : 𝔼 6), m⟫ - ⟪a, m⟫ / 7 * y ξ)
      ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_sub i2 i3, integral_const_mul, hy0, mul_zero, sub_zero,
      ← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hm]
    rw [← integral_inner i1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm m]
  -- the second moments of `f ⟨ξ, m⟩ - ⟨a, m⟩ / 7`
  have h4 : ∫ ξ, ⟪(ξ : 𝔼 6), m⟫ ^ 2 * ⟪(ξ : 𝔼 6), a⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = (‖m‖ ^ 2 * ‖a‖ ^ 2 + 2 * ⟪a, m⟫ ^ 2) / 63 := by
    have hm1 : ‖(‖m‖)⁻¹ • m‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have h := sphere_inner_sq_mul_inner_sq (d := 6) hm1 a
    simp only [real_inner_smul_right, mul_pow, mul_assoc] at h
    rw [integral_const_mul] at h
    have hm2 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h5 : ∀ I : ℝ, ((6 : ℕ) + 1 : ℝ) * (((6 : ℕ) + 3 : ℝ) * ((‖m‖)⁻¹ ^ 2 * I))
        = ‖a‖ ^ 2 + 2 * ((‖m‖)⁻¹ ^ 2 * ⟪a, m⟫ ^ 2) →
        I = (‖m‖ ^ 2 * ‖a‖ ^ 2 + 2 * ⟪a, m⟫ ^ 2) / 63 := fun I hI => by
      push_cast at hI
      field_simp at hI
      linarith
    exact h5 _ h
  have h2 : ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫ ∂(sphereMeasure (𝔼 6)) = ⟪a, m⟫ / 7 := by
    have h := sphere_inner_moment 6 a m
    norm_num at h ⊢
    exact h
  have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), m⟫ ^ 2 * (⟪(ξ : 𝔼 6), a⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((cf m).pow 2).mul ((cf a).pow 2))
  have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), m⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cf a).mul (cf m))
  have e2 : ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫ - ⟪a, m⟫ / 7) ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖m‖ ^ 2 * ‖a‖ ^ 2 / 63 + 5 / 441 * ⟪a, m⟫ ^ 2 := by
    have h : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫ - ⟪a, m⟫ / 7 : ℝ) ^ 2)
        = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), m⟫ ^ 2 * ⟪(ξ : 𝔼 6), a⟫ ^ 2
          - 2 * ⟪a, m⟫ / 7 * (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫)) + (⟪a, m⟫ / 7) ^ 2 := by
      funext ξ; ring
    have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * ⟪a, m⟫ / 7 * (⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), m⟫ : ℝ))) (sphereMeasure (𝔼 6)) :=
      j2.const_mul _
    have j4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), m⟫ ^ 2 * (⟪(ξ : 𝔼 6), a⟫ : ℝ) ^ 2
          - 2 * ⟪a, m⟫ / 7 * (⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), m⟫ : ℝ))) (sphereMeasure (𝔼 6)) :=
      j1.sub j3
    rw [h, integral_add j4 (integrable_const _), integral_sub j1 j3, integral_const_mul, h4, h2]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have h3 := sq_integral_le_of_sq_le (h := fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), a⟫ * y ξ * ⟪(ξ : 𝔼 6), m⟫ - ⟪a, m⟫ / 7 * y ξ : ℝ))
    (f := fun ξ => (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫ - ⟪a, m⟫ / 7 : ℝ) ^ 2)
    (g := fun ξ => y ξ ^ 2) (i2.sub i3)
    (integrable_sphere_of_continuous 6 _ ((((cf a).mul (cf m)).sub continuous_const).pow 2))
    (integrable_sphere_of_continuous 6 _ (hy.pow 2)) (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _)
    (fun ξ => le_of_eq (by ring))
  rw [← e1, e2] at h3
  have h6 : ⟪a, m⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖m‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm a m)) (real_inner_le_norm a m)
  refine le_of_mul_le_mul_right ?_ hmpos
  generalize (⟪a, m⟫ : ℝ) = c at *
  generalize (∫ ξ, y ξ ^ 2 ∂(sphereMeasure (𝔼 6))) = Y at *
  have h7 := mul_le_mul_of_nonneg_right h6 hY
  nlinarith

/-- For `b` with `ū · b = 0` and `A v · b = 0`: `14 ∫ (χ y)² - (32/21) |a|² ∫ y² ≤ ∫ |∇(χ y)|²`
(`main.tex` lines 1270–1280). -/
theorem linear_mul_height_gap (hu : IsSmoothLink 6 k u) (a : 𝔼 6) (χ₀ : ℝ) {b : 𝔼 k}
    (hb0 : ⟪sphereAverage u, b⟫ = 0) (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hg : ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6))) :
    14 * (∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * ⟪u ξ, b⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 32 / 21 * ‖a‖ ^ 2 * (∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ ∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * (⟪u ζ, b⟫ : ℝ)) ξ
          ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) := cu.inner continuous_const
  have cf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hy0 : ∫ ξ, (⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
    have h := integral_inner (𝕜 := ℝ) (integrable_sphere_of_continuous 6 _ cu) b
    simp only [real_inner_comm _ b] at h ⊢
    exact h.trans hb0
  have hfy : ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * ⟪u ξ, b⟫ : ℝ) ∂(sphereMeasure (𝔼 6)) = 0 := by
    rw [sphere_integral_inner_mul_inner hu.contDiffOn a b, hb1, zero_div]
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * (⟪u ξ, b⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul cy)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ * ⟪u ξ, b⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cf.mul cy)
  -- degree zero
  have h0 : harmonicComponentSq 6 0 (fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)) = 0 := by
    rw [harmonicComponentSq_zero hg]
    simp only [add_mul]
    rw [integral_add i1 i2, integral_const_mul, hy0, hfy]
    ring
  -- degree one
  have h1 : harmonicComponentSq 6 1 (fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ))
      ≤ 4 / 21 * ‖a‖ ^ 2 * ∫ ξ, ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have e1 : ∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
      have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6))
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
        ((continuous_const.mul cy).smul continuous_subtype_val)
      have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          (⟪(ξ : 𝔼 6), a⟫ * (⟪u ξ, b⟫ : ℝ)) • (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
        integrable_sphere_of_continuous 6 _ ((cf.mul cy).smul continuous_subtype_val)
      have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u ξ, b⟫ : ℝ) • (ξ : 𝔼 6))
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
        (cy.smul continuous_subtype_val)
      have e2 : ∫ ξ, (⟪u ξ, b⟫ : ℝ) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 := by
        refine ext_inner_left ℝ fun v => ?_
        rw [← integral_inner j3, inner_zero_right]
        have h := sphere_integral_inner_mul_inner hu.contDiffOn v b
        rw [hb1, zero_div] at h
        refine (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans h
        simp only [real_inner_smul_right, real_inner_comm v]
        ring
      simp only [add_mul, add_smul]
      rw [integral_add j1 j2]
      simp only [mul_smul]
      rw [integral_smul, e2, smul_zero, zero_add]
    rw [harmonicComponentSq_one hg, e1]
    have h := normSq_integral_linear_mul_le (y := fun ξ => ⟪u ξ, b⟫) cy hy0 a
    push_cast
    linarith
  have h2 := integral_gradNormSq_ge_degrees hg
  have h3 := sum_harmonicComponentSq_le hg 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h3
  have h4 := harmonicComponentSq_nonneg 6 2 fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)
  have h5 := harmonicComponentSq_nonneg 6 3 fun ξ => (χ₀ + ⟪ξ, a⟫) * (⟪u ξ, b⟫ : ℝ)
  linarith

end HarmonicMap
