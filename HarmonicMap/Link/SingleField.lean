module

public import HarmonicMap.Link.EqAll

/-!
# The single-field bound `eq:single`

`main.tex` `lem:pairs`, lines 371–372 and 381–386, for every `d`, `k` and every shift `h ≥ 0`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `|K_b x|² ≤ (|m|² - ⟨b, m⟩²) |x|²` for `K_b = b mᵗ - m bᵗ` and a unit vector `b`
(`main.tex` lines 384–385, the operator norm). -/
theorem normSq_rotation_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : F}
    (hb : ‖b‖ = 1) (m x : F) :
    ‖⟪m, x⟫ • b - ⟪b, x⟫ • m‖ ^ 2 ≤ (‖m‖ ^ 2 - ⟪b, m⟫ ^ 2) * ‖x‖ ^ 2 := by
  have hbb : ⟪b, b⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  -- Cauchy–Schwarz on the components of `m` and `x` orthogonal to `b`.
  have e1 : ⟪m - ⟪b, m⟫ • b, x - ⟪b, x⟫ • b⟫ = ⟪m, x⟫ - ⟪b, m⟫ * ⟪b, x⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb]
    rw [real_inner_comm b m]
    ring
  have e2 : ⟪m - ⟪b, m⟫ • b, m - ⟪b, m⟫ • b⟫ = ‖m‖ ^ 2 - ⟪b, m⟫ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb]
    rw [real_inner_self_eq_norm_sq m, real_inner_comm b m]
    ring
  have e3 : ⟪x - ⟪b, x⟫ • b, x - ⟪b, x⟫ • b⟫ = ‖x‖ ^ 2 - ⟪b, x⟫ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb]
    rw [real_inner_self_eq_norm_sq x, real_inner_comm b x]
    ring
  have key : (⟪m, x⟫ - ⟪b, m⟫ * ⟪b, x⟫) ^ 2
      ≤ (‖m‖ ^ 2 - ⟪b, m⟫ ^ 2) * (‖x‖ ^ 2 - ⟪b, x⟫ ^ 2) := by
    have cs := real_inner_mul_inner_self_le (m - ⟪b, m⟫ • b) (x - ⟪b, x⟫ • b)
    rw [e1, e2, e3] at cs
    nlinarith [cs]
  -- Expand the left-hand norm via `⟨·, ·⟩` and combine with `key`.
  have hExp : ‖⟪m, x⟫ • b - ⟪b, x⟫ • m‖ ^ 2
      = ⟪m, x⟫ ^ 2 - 2 * ⟪m, x⟫ * ⟪b, x⟫ * ⟪b, m⟫ + ⟪b, x⟫ ^ 2 * ‖m‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (⟪m, x⟫ • b - ⟪b, x⟫ • m)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb]
    rw [real_inner_self_eq_norm_sq m, real_inner_comm b m]
    ring
  rw [hExp]
  nlinarith [key]

/-- `|W_b|²` pointwise on the sphere, with `normSq_rotation_le` for the rotation `K_b u`. -/
theorem normSq_linkTestField_le {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink d k u) {b : EuclideanSpace ℝ (Fin (k + 1))}
    (hb : ‖b‖ = 1) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖linkTestField u b ξ‖ ^ 2 ≤ 1 - ⟪b, u ξ⟫ ^ 2
      - 2 * (⟪sphereAverage u, u ξ⟫ - ⟪b, u ξ⟫ * ⟪b, sphereAverage u⟫)
      + (‖sphereAverage u‖ ^ 2 - ⟪b, sphereAverage u⟫ ^ 2) := by
  have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have h1 := normSq_rotation_le hb (sphereAverage u) (u ξ)
  rw [hn, one_pow, mul_one] at h1
  have h2 := normSq_proj_unit u hu hb hξ
  have h3 : ⟪b - ⟪u ξ, b⟫ • u ξ, ⟪sphereAverage u, u ξ⟫ • b - ⟪b, u ξ⟫ • sphereAverage u⟫
      = ⟪sphereAverage u, u ξ⟫ - ⟪b, u ξ⟫ * ⟪b, sphereAverage u⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hb, real_inner_comm (u ξ) b,
      real_inner_comm (u ξ) (sphereAverage u)]
    ring
  rw [linkTestField, norm_sub_sq_real, h2, h3]
  linarith

/-- The `L²` norm of the field `W_b` (`main.tex` lines 384–386):
`∫ |W_b|² ≤ c - ∫ (b · (u - ū))²` for a unit vector `b`, `c = 1 - |ū|²`. -/
theorem integral_normSq_linkTestField_le {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink d k u) {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1) :
    ∫ ξ, ‖linkTestField u b ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ 1 - ‖sphereAverage u‖ ^ 2
        - ∫ ξ, ⟪b, u ξ - sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hW : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      linkTestField u b ξ :=
    continuous_sphere_restrict (linkTestField_isLinkVariation u hu b).1.continuousOn
  have I : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ, Continuous f →
      Integrable f (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun f hf =>
    integrable_sphere_of_continuous d f hf
  have hy : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ⟪b, u ξ⟫ :=
    (continuous_const (y := b)).inner hc
  have hm : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪sphereAverage u, u ξ⟫ := (continuous_const (y := sphereAverage u)).inner hc
  -- the means of `b · u` and `ū · u`
  have m1 : ∫ ξ, ⟪b, u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ⟪b, sphereAverage u⟫ := by
    rw [sphereAverage, ← integral_inner (integrable_sphere_of_continuous d _ hc)]
  have m2 := integral_inner_sphereAverage u hu.contDiffOn.continuousOn
  have h1 : ∫ ξ, ‖linkTestField u b ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ((1 + ‖sphereAverage u‖ ^ 2 - ⟪b, sphereAverage u⟫ ^ 2) + (-2) * ⟪sphereAverage u, u ξ⟫
          + ((-1) * ⟪b, u ξ⟫ ^ 2 + 2 * ⟪b, sphereAverage u⟫ * ⟪b, u ξ⟫))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_mono (I _ (hW.norm.pow 2)) (I _ (by fun_prop)) fun ξ => ?_
    have := normSq_linkTestField_le hu hb ξ.2
    simp only
    linarith
  have h2 : ∫ ξ, ⟪b, u ξ - sphereAverage u⟫ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, (⟪b, sphereAverage u⟫ ^ 2
        + (1 * ⟪b, u ξ⟫ ^ 2 + (-2 * ⟪b, sphereAverage u⟫) * ⟪b, u ξ⟫))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [inner_sub_right]
    ring
  have Iy2 : ∀ c : ℝ, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      c * ⟪b, u ξ⟫ ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun c =>
    I _ (by fun_prop)
  have Iy : ∀ c : ℝ, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      c * ⟪b, u ξ⟫) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun c =>
    I _ (by fun_prop)
  have Iyy : ∀ c c' : ℝ, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      c * ⟪b, u ξ⟫ ^ 2 + c' * ⟪b, u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun c c' => I _ (by fun_prop)
  have Im : ∀ c : ℝ, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      c * ⟪sphereAverage u, u ξ⟫) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun c =>
    I _ (by fun_prop)
  have Icm : ∀ c c' : ℝ, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      c + c' * ⟪sphereAverage u, u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun c c' => I _ (by fun_prop)
  rw [integral_add (Icm _ _) (Iyy _ _), integral_add (integrable_const _) (Im _),
    integral_add (Iy2 _) (Iy _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, m1, m2] at h1
  rw [h2, integral_add (integrable_const _) (Iyy _ _), integral_add (Iy2 _) (Iy _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, m1]
  linarith

/-- **`eq:single`** (`main.tex` lines 371–372): for a unit target vector `b` and `h ≥ 0`,
`H(W_b) ≤ 3 ∫ |∇u|² (b · u)² - E + h (c - ∫ (b · (u - ū))²)`. -/
theorem shiftedJacobiForm_linkTestField_le {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {h : ℝ}
    (hh : 0 ≤ h) {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1) :
    shiftedJacobiForm h u (linkTestField u b)
      ≤ 3 * (∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + h * (1 - ‖sphereAverage u‖ ^ 2
          - ∫ ξ, ⟪b, u ξ - sphereAverage u⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  rw [shiftedJacobiForm_hShift_eq h hu.contDiffOn (linkTestField_isLinkVariation u hu b).1,
    shiftedJacobiForm_zero_linkTestField_unit u hu hharm hb]
  linarith [mul_le_mul_of_nonneg_left (integral_normSq_linkTestField_le hu hb) hh]

end HarmonicMap
