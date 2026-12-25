module

public import HarmonicMap.Defs.QuadraticSplit
public import HarmonicMap.Sphere.Isometry
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.SixSphere.ColumnFormula
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.SixSphere.LinearHeight
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Link.ColumnForms
public import HarmonicMap.Sphere.HarmonicPoly
public import HarmonicMap.Calculus.EvalPoly
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Analysis.HarmonicLadder
public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.SixSphere.OmittedColumns

/-!
# The second-order splitting of a function on `S⁶`

This file develops the degree-two splitting `y = β + ⟨ξ, T ξ⟩ + h` of a smooth function on the
six-sphere (`main.tex` lines 2290–2551, the test with one omitted column).  It records the
fully-polarized fourth moments of the sphere, the existence and elementary properties of the
operator `T` (symmetry, trace, the norm `‖T v‖² ≤ 27 ‖v‖² ∫⟨ξ, T ξ⟩²`, the second moment of a
linear factor against the quadratic part), the smoothness and derivative of the extended quadratic
form, and the cubic pairing bounds used to control the mean in `main.tex`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- **Fourth moments**, fully polarized, in every dimension:
`(d + 1) (d + 3) ∫ ⟨ξ, v⟩ ⟨ξ, w⟩ ⟨ξ, a⟩ ⟨ξ, b⟩ = ⟨v, w⟩ ⟨a, b⟩ + ⟨v, a⟩ ⟨w, b⟩ + ⟨v, b⟩ ⟨w, a⟩`.
(`main.tex` lines 650–653, polarized.) -/
theorem sphere_fourth_moment {d : ℕ} (v w a b : 𝔼 d) :
    ((d : ℝ) + 1) * ((d : ℝ) + 3) * ∫ ξ, ⟪(ξ : 𝔼 d), v⟫ * ⟪(ξ : 𝔼 d), w⟫
          * (⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), b⟫) ∂(sphereMeasure (𝔼 d))
      = ⟪v, w⟫ * ⟪a, b⟫ + ⟪v, a⟫ * ⟪w, b⟫ + ⟪v, b⟫ * ⟪w, a⟫ := by
  -- the "diagonal" fourth moment, from the unit-vector case
  have sq : ∀ p q : 𝔼 d, ((d : ℝ) + 1) * ((d : ℝ) + 3)
        * ∫ ξ, ⟪(ξ : 𝔼 d), p⟫ ^ 2 * ⟪(ξ : 𝔼 d), q⟫ ^ 2 ∂(sphereMeasure (𝔼 d))
      = ‖p‖ ^ 2 * ‖q‖ ^ 2 + 2 * ⟪p, q⟫ ^ 2 := by
    intro p q
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have hpne : (‖p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hp
      have hpn : ‖(‖p‖)⁻¹ • p‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpne]
      have h := sphere_inner_sq_mul_inner_sq (d := d) hpn q
      simp only [real_inner_smul_right, mul_pow, mul_assoc] at h
      rw [integral_const_mul, real_inner_comm p q] at h
      field_simp at h
      linarith [h]
  -- pointwise polarization
  have hcf : ∀ x : 𝔼 d, Continuous fun ξ : sphere (0 : 𝔼 d) 1 => (⟪(ξ : 𝔼 d), x⟫ : ℝ) :=
    fun x => continuous_subtype_val.inner continuous_const
  have ipow : ∀ x z : 𝔼 d, Integrable
      (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪(ξ : 𝔼 d), x⟫ ^ 2 * ⟪(ξ : 𝔼 d), z⟫ ^ 2)
      (sphereMeasure (𝔼 d)) :=
    fun x z => integrable_sphere_of_continuous d _ (((hcf x).pow 2).mul ((hcf z).pow 2))
  have hpt : (fun ξ : sphere (0 : 𝔼 d) 1 => (16 : ℝ) * (⟪(ξ : 𝔼 d), v⟫ * ⟪(ξ : 𝔼 d), w⟫
        * (⟪(ξ : 𝔼 d), a⟫ * ⟪(ξ : 𝔼 d), b⟫)))
      = fun ξ : sphere (0 : 𝔼 d) 1 =>
        ⟪(ξ : 𝔼 d), v + w⟫ ^ 2 * ⟪(ξ : 𝔼 d), a + b⟫ ^ 2
          + (-1) * (⟪(ξ : 𝔼 d), v + w⟫ ^ 2 * ⟪(ξ : 𝔼 d), a - b⟫ ^ 2)
          + (-1) * (⟪(ξ : 𝔼 d), v - w⟫ ^ 2 * ⟪(ξ : 𝔼 d), a + b⟫ ^ 2)
          + 1 * (⟪(ξ : 𝔼 d), v - w⟫ ^ 2 * ⟪(ξ : 𝔼 d), a - b⟫ ^ 2) + 0 * (0 : ℝ) := by
    funext ξ
    simp only [inner_add_right, inner_sub_right]
    ring
  have hint := integral_combination_five (μ := sphereMeasure (𝔼 d)) (ipow (v + w) (a + b))
    (ipow (v + w) (a - b)) (ipow (v - w) (a + b)) (ipow (v - w) (a - b))
    (integrable_const (0 : ℝ)) (-1) (-1) 1 0
  rw [← hpt, integral_const_mul] at hint
  -- the expanded diagonal moments
  have m1 : (⟪v + w, a + b⟫ : ℝ) = ⟪v, a⟫ + ⟪v, b⟫ + ⟪w, a⟫ + ⟪w, b⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  have m2 : (⟪v + w, a - b⟫ : ℝ) = ⟪v, a⟫ - ⟪v, b⟫ + ⟪w, a⟫ - ⟪w, b⟫ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right]; ring
  have m3 : (⟪v - w, a + b⟫ : ℝ) = ⟪v, a⟫ + ⟪v, b⟫ - ⟪w, a⟫ - ⟪w, b⟫ := by
    rw [inner_sub_left, inner_add_right, inner_add_right]; ring
  have m4 : (⟪v - w, a - b⟫ : ℝ) = ⟪v, a⟫ - ⟪v, b⟫ - ⟪w, a⟫ + ⟪w, b⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have s1 := sq (v + w) (a + b)
  have s2 := sq (v + w) (a - b)
  have s3 := sq (v - w) (a + b)
  have s4 := sq (v - w) (a - b)
  rw [norm_add_sq_real v w, norm_add_sq_real a b, m1] at s1
  rw [norm_add_sq_real v w, norm_sub_sq_real a b, m2] at s2
  rw [norm_sub_sq_real v w, norm_add_sq_real a b, m3] at s3
  rw [norm_sub_sq_real v w, norm_sub_sq_real a b, m4] at s4
  linear_combination (((d : ℝ) + 1) * ((d : ℝ) + 3) / 16) * hint
    + (1 / 16) * s1 - (1 / 16) * s2 - (1 / 16) * s3 + (1 / 16) * s4

/-- `ζ ↦ ⟨ζ, T ζ⟩` has a `C^∞` degree-0 extension off the origin. -/
theorem contDiffOn_homExt_quadratic (T : (𝔼 6) →L[ℝ] 𝔼 6) :
    ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
  contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ T.contDiff).contDiffOn

/-- On the sphere, `D(⟨ζ, T ζ⟩)(ξ) v = 2 ⟨ξ, T v⟩ - 2 ⟨ξ, v⟩ ⟨ξ, T ξ⟩` for a symmetric `T`. -/
theorem fderiv_homExt_quadratic {T : (𝔼 6) →L[ℝ] 𝔼 6} (hT : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) (v : 𝔼 6) :
    fderiv ℝ (homExt fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ)) ξ v
      = 2 * ⟪ξ, T v⟫ - 2 * ⟪ξ, v⟫ * ⟪ξ, T ξ⟫ := by
  have hd : HasFDerivAt (fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ))
      ((fderivInnerCLM ℝ (ξ, T ξ)).comp
        ((ContinuousLinearMap.id ℝ (𝔼 6)).prod T)) ξ :=
    (hasFDerivAt_id ξ).inner ℝ T.hasFDerivAt
  rw [fderiv_homExt_of_differentiableAt hξ hd.differentiableAt, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, map_sub, map_smul, smul_eq_mul]
  have hsym : (⟪v, T ξ⟫ : ℝ) = ⟪ξ, T v⟫ := by rw [real_inner_comm, hT]
  rw [hsym]
  ring

section

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

/-- `⟨ξ, T ξ⟩` is continuous on the sphere. -/
theorem continuous_sphere_quadratic (T : (𝔼 6) →L[ℝ] 𝔼 6) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) :=
  continuous_subtype_val.inner (T.continuous.comp continuous_subtype_val)

/-- The coordinate functions on the sphere are continuous. -/
theorem continuous_sphere_coord (a : 𝔼 6) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
  continuous_subtype_val.inner continuous_const

/-- `T` is symmetric: `⟨T v, w⟩ = ⟨v, T w⟩`. -/
theorem QuadraticSplit.symm (hs : QuadraticSplit y β T h) (v w : 𝔼 6) : ⟪T v, w⟫ = ⟪v, T w⟫ := by
  have he : (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  rw [hs.moment v w, hs.moment w v] at he
  have : ⟪T v, w⟫ = ⟪T w, v⟫ := by linarith [he]
  rw [this]; exact real_inner_comm v (T w)

/-- The pointwise expansion `⟨ξ, T ξ⟩ = ∑ᵢ ⟨ξ, eᵢ⟩ ⟨ξ, T eᵢ⟩`. -/
theorem QuadraticSplit.quadratic_sum {ι : Type*} [Fintype ι] (hs : QuadraticSplit y β T h)
    (e : OrthonormalBasis ι ℝ (𝔼 6)) (ξ : 𝔼 6) :
    (⟪ξ, T ξ⟫ : ℝ) = ∑ i, ⟪ξ, e i⟫ * ⟪ξ, T (e i)⟫ := by
  rw [← e.sum_inner_mul_inner ξ (T ξ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hs.symm (e i) ξ, real_inner_comm (T (e i)) ξ]

/-- `∫ ⟨ξ, T ξ⟩² = (2/63) ∑ᵢ ‖T eᵢ‖²`. -/
theorem QuadraticSplit.integral_quadratic_sq {ι : Type*} [Fintype ι] (hs : QuadraticSplit y β T h)
    (e : OrthonormalBasis ι ℝ (𝔼 6)) :
    ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) = 2 / 63 * ∑ i, ‖T (e i)‖ ^ 2 := by
  have cq := continuous_sphere_quadratic T
  have hptw : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
      = fun ξ : sphere (0 : 𝔼 6) 1 =>
        ∑ i, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ := by
    funext ξ
    rw [sq, hs.quadratic_sum e (ξ : 𝔼 6), Finset.sum_mul]
  have hintQ : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) (sphereMeasure (𝔼 6)) :=
    fun i => integrable_sphere_of_continuous 6 _
      (((continuous_sphere_coord (e i)).mul (continuous_sphere_coord (T (e i)))).mul cq)
  rw [hptw, integral_finsetSum _ (fun i _ => hintQ i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs.moment (e i) (T (e i)), real_inner_self_eq_norm_sq]

/-- `∑ᵢ ⟨T eᵢ, eᵢ⟩ = 0`: `T` has trace zero. -/
theorem QuadraticSplit.sum_inner_apply {ι : Type*} [Fintype ι] (hs : QuadraticSplit y β T h)
    (e : OrthonormalBasis ι ℝ (𝔼 6)) : ∑ i, ⟪T (e i), e i⟫ = 0 := by
  have cq := continuous_sphere_quadratic T
  have hintN : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) (sphereMeasure (𝔼 6)) :=
    fun i => integrable_sphere_of_continuous 6 _
      (((continuous_sphere_coord (e i)).mul (continuous_sphere_coord (e i))).mul cq)
  have key : (2 / 63 : ℝ) * ∑ i, ⟪T (e i), e i⟫ = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => (hs.moment (e i) (e i)).symm,
      ← integral_finsetSum _ (fun i _ => hintN i)]
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 =>
          ∑ i, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)
        = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) from ?_]
    · exact hs.mean
    · funext ξ
      have hs1 : ∑ i, (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 = 1 := by
        rw [e.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp ξ.2]; norm_num
      calc ∑ i, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T ξ⟫
          = (∑ i, (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2) * ⟪(ξ : 𝔼 6), T ξ⟫ := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ⟪(ξ : 𝔼 6), T ξ⟫ := by rw [hs1, one_mul]
  linarith [key]

/-- `∫ ⟨ξ, T ξ⟩ h = 0`. -/
theorem QuadraticSplit.integral_quadratic_mul_rest (hs : QuadraticSplit y β T h) :
    ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ * h ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
  obtain ⟨e, hedef⟩ : ∃ e, e = EuclideanSpace.basisFun (Fin 7) ℝ := ⟨_, rfl⟩
  have cq := continuous_sphere_quadratic T
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have hptw : (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))
      = fun ξ : sphere (0 : 𝔼 6) 1 =>
        ∑ i, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫ * h (ξ : 𝔼 6) := by
    funext ξ
    rw [hs.quadratic_sum e (ξ : 𝔼 6), Finset.sum_mul]
  have hintR : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), T (e i)⟫ * h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    fun i => integrable_sphere_of_continuous 6 _
      (((continuous_sphere_coord (e i)).mul (continuous_sphere_coord (T (e i)))).mul ch)
  rw [hptw, integral_finsetSum _ (fun i _ => hintR i)]
  exact Finset.sum_eq_zero fun i _ => hs.rest_two (e i) (T (e i))

/-- `∫ y² = β² + ∫ ⟨ξ, T ξ⟩² + ∫ h²`. -/
theorem QuadraticSplit.integral_sq (hs : QuadraticSplit y β T h) :
    ∫ ξ, y (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6))
      = β ^ 2 + (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, h (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cq := continuous_sphere_quadratic T
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have hexp : (fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) ^ 2)
      = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 + h (ξ : 𝔼 6) ^ 2 + β ^ 2)
        + (2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + 2 * β * h (ξ : 𝔼 6)
          + 2 * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))) := by
    funext ξ; rw [hs.eq (ξ : 𝔼 6)]; ring
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 + h (ξ : 𝔼 6) ^ 2 + β ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((cq.pow 2).add (ch.pow 2)).add continuous_const)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + 2 * β * h (ξ : 𝔼 6) + 2 * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    (((continuous_const.mul cq).add (continuous_const.mul ch)).add
      (continuous_const.mul (cq.mul ch)))
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.pow 2)
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (ch.pow 2)
  have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul cq)
  have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * h (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul ch)
  have j3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) :=
        integrable_sphere_of_continuous 6 _ (continuous_const.mul (cq.mul ch))
  have j12 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + 2 * β * h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) := j1.add j2
  have i34 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2 + h (ξ : 𝔼 6) ^ 2)
      (sphereMeasure (𝔼 6)) := i3.add i4
  have hz : ∫ ξ, (2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + 2 * β * h (ξ : 𝔼 6)
      + 2 * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))) ∂(sphereMeasure (𝔼 6)) = 0 := by
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul, hs.mean, hs.rest_zero, hs.integral_quadratic_mul_rest]
    ring
  rw [hexp, integral_add i1 i2, hz, add_zero, integral_add i34 (integrable_const _),
    integral_add i3 i4, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- `‖T v‖² ≤ 27 ‖v‖² ∫ ⟨ξ, T ξ⟩²`. -/
theorem QuadraticSplit.normSq_apply_le (hs : QuadraticSplit y β T h) (v : 𝔼 6) :
    ‖T v‖ ^ 2 ≤ 27 * ‖v‖ ^ 2 * ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cq := continuous_sphere_quadratic T
  have cE : ∀ a : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    fun a => continuous_subtype_val.inner continuous_const
  have hint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) • (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((cE v).mul cq).smul continuous_subtype_val)
  have hm : ∫ ξ, (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = (2 / 63 : ℝ) • T v := by
    refine ext_inner_left ℝ fun w => ?_
    rw [← integral_inner (𝕜 := ℝ) hint w]
    simp only [real_inner_smul_right]
    rw [show (∫ ξ, (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) * ⟪w, (ξ : 𝔼 6)⟫ ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)) from
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          simp only [real_inner_comm (ξ : 𝔼 6) w]; ring)]
    rw [hs.moment v w, real_inner_comm w (T v)]
  have hle := normSq_integral_linear_mul_le (y := fun ξ => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)) cq hs.mean v
  rw [hm, norm_smul] at hle
  have h263 : ‖(2 / 63 : ℝ)‖ = 2 / 63 := by rw [Real.norm_eq_abs]; norm_num
  rw [h263] at hle
  nlinarith [hle]

/-- `⟨ξ, T ξ⟩² ≤ 27 ∫ ⟨ζ, T ζ⟩²` on the sphere. -/
theorem QuadraticSplit.sq_quadratic_le (hs : QuadraticSplit y β T h) {ξ : 𝔼 6} (hξ : ‖ξ‖ = 1) :
    ⟪ξ, T ξ⟫ ^ 2 ≤ 27 * ∫ ζ, ⟪(ζ : 𝔼 6), T ζ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have h1 := hs.normSq_apply_le ξ
  rw [hξ] at h1
  have h2 : ⟪ξ, T ξ⟫ ^ 2 ≤ ‖T ξ‖ ^ 2 := by
    have hb := abs_real_inner_le_norm ξ (T ξ)
    rw [hξ, one_mul] at hb
    nlinarith [hb, abs_nonneg (⟪ξ, T ξ⟫ : ℝ), sq_abs (⟪ξ, T ξ⟫ : ℝ)]
  nlinarith [h1, h2]

/-- The second moment of a linear factor against the quadratic part:
`11 ∫ (⟨ξ, v⟩ ⟨ξ, T ξ⟩)² = ‖v‖² ∫ ⟨ξ, T ξ⟩² + (8/63) ‖T v‖²`. -/
theorem QuadraticSplit.integral_sq_linear_mul (hs : QuadraticSplit y β T h) (v : 𝔼 6) :
    11 * ∫ ξ, (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖v‖ ^ 2 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) + 8 / 63 * ‖T v‖ ^ 2 := by
  have cq := continuous_sphere_quadratic T
  have cE : ∀ a : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    fun a => continuous_subtype_val.inner continuous_const
  have hg : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => ⟪ζ, v⟫ * ⟪ζ, T ζ⟫ ^ 2) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_of_contDiffOn
      ((contDiff_id.inner ℝ contDiff_const).mul ((contDiff_id.inner ℝ T.contDiff).pow 2)).contDiffOn
  -- pointwise derivative on the sphere
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      fderiv ℝ (homExt fun ζ : 𝔼 6 => ⟪ζ, v⟫ * ⟪ζ, T ζ⟫ ^ 2) (ξ : 𝔼 6) v
        = ‖v‖ ^ 2 * ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 - 5 * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
          + 4 * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) := by
    intro ξ
    have hξ := ξ.2
    have hf1 : HasFDerivAt (fun ζ : 𝔼 6 => (⟪ζ, v⟫ : ℝ))
        ((fderivInnerCLM ℝ ((ξ : 𝔼 6), v)).comp
          ((ContinuousLinearMap.id ℝ (𝔼 6)).prod 0)) (ξ : 𝔼 6) :=
      (hasFDerivAt_id (ξ : 𝔼 6)).inner ℝ (hasFDerivAt_const v (ξ : 𝔼 6))
    have hf2 : HasFDerivAt (fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ))
        ((fderivInnerCLM ℝ ((ξ : 𝔼 6), T ξ)).comp
          ((ContinuousLinearMap.id ℝ (𝔼 6)).prod T)) (ξ : 𝔼 6) :=
      (hasFDerivAt_id (ξ : 𝔼 6)).inner ℝ T.hasFDerivAt
    have hgf : HasFDerivAt (fun ζ : 𝔼 6 => ⟪ζ, v⟫ * ⟪ζ, T ζ⟫ ^ 2) _ (ξ : 𝔼 6) :=
      hf1.mul (hf2.pow 2)
    rw [fderiv_homExt_of_differentiableAt hξ hgf.differentiableAt, hgf.fderiv]
    have hsymm : (⟪v, T (ξ : 𝔼 6)⟫ : ℝ) = ⟪(ξ : 𝔼 6), T v⟫ :=
      (real_inner_comm (T (ξ : 𝔼 6)) v).trans (hs.symm (ξ : 𝔼 6) v)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, fderivInnerCLM_apply,
      smul_eq_mul, map_sub, map_smul, inner_zero_right,
      real_inner_self_eq_norm_sq, hsymm]
    ring
  have hfd := sphere_integral_fderiv_homExt_apply (d := 6) hg v
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hfd
  -- the RHS of `hfd` is `6 * ∫ (⟨ξ,v⟩ ⟨ξ,Tξ⟩)²`
  rw [show (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (fun ζ : 𝔼 6 => ⟪ζ, v⟫ * ⟪ζ, T ζ⟫ ^ 2) (ξ : 𝔼 6)
        ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only; ring)] at hfd
  -- split the LHS integral
  have iQ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖v‖ ^ 2 * ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul (cq.pow 2))
  have iN : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      5 * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (((cE v).mul cq).pow 2))
  have iM : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      4 * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (((cE v).mul (cE (T v))).mul cq))
  have iQN : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖v‖ ^ 2 * ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 - 5 * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := iQ.sub iN
  rw [integral_add iQN iM, integral_sub iQ iN, integral_const_mul, integral_const_mul,
    integral_const_mul,
    show (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)))
      = 2 / 63 * ‖T v‖ ^ 2 from by
        rw [hs.moment v (T v), real_inner_self_eq_norm_sq]] at hfd
  linarith [hfd]

open MvPolynomial in
/-- `⟨ξ, T ξ⟩` agrees a.e. on `S⁶` with a harmonic polynomial of degree two. -/
theorem QuadraticSplit.exists_mem (hs : QuadraticSplit y β T h) :
    ∃ φ ∈ sphericalHarmonic 6 2,
      φ =ᵐ[sphereMeasure (𝔼 6)] fun ξ => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) := by
  classical
  obtain ⟨e, hedef⟩ : ∃ e, e = EuclideanSpace.basisFun (Fin 7) ℝ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : Fin 7 → MvPolynomial (Fin 7) ℝ,
      L = fun i => ∑ j, C (⟪e j, T (e i)⟫ : ℝ) * X j := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin 7) ℝ, P = ∑ i, X i * L i := ⟨_, rfl⟩
  have hLhom : ∀ i, (L i).IsHomogeneous 1 := fun i => by
    rw [hLdef]
    refine (MvPolynomial.mem_homogeneousSubmodule 1 _).mp (Submodule.sum_mem _ fun j _ => ?_)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact (MvPolynomial.isHomogeneous_C (Fin 7) (⟪e j, T (e i)⟫ : ℝ)).mul
      (MvPolynomial.isHomogeneous_X ℝ j)
  have hPhom : P.IsHomogeneous 2 := by
    rw [hPdef]
    refine (MvPolynomial.mem_homogeneousSubmodule 2 _).mp (Submodule.sum_mem _ fun i _ => ?_)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact (MvPolynomial.isHomogeneous_X ℝ i).mul (hLhom i)
  have hterm : ∀ (l j : Fin 7) (c : ℝ),
      pderiv l (pderiv l ((C c : MvPolynomial (Fin 7) ℝ) * X j)) = 0 := by
    intro l j c
    simp only [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have hLlap : ∀ i, ∑ l, pderiv l (pderiv l (L i)) = 0 := fun i =>
    Finset.sum_eq_zero fun l _ => by
      rw [hLdef]; simp only [map_sum]; exact Finset.sum_eq_zero fun j _ => hterm l j _
  have hpderivL : ∀ i, pderiv i (L i) = C (⟪e i, T (e i)⟫ : ℝ) := fun i => by
    rw [hLdef]
    simp only [map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hPlap : ∑ l, pderiv l (pderiv l P) = 0 := by
    rw [hPdef]
    have hswap : ∑ l, pderiv l (pderiv l (∑ i, X i * L i))
        = ∑ i, ∑ l, pderiv l (pderiv l (X i * L i)) := by
      simp only [map_sum]; rw [Finset.sum_comm]
    rw [hswap]
    have hstep : ∀ i, ∑ l, pderiv l (pderiv l (X i * L i)) = 2 * C (⟪e i, T (e i)⟫ : ℝ) :=
      fun i => by rw [laplacian_X_mul i (hLlap i), hpderivL i]
    rw [Finset.sum_congr rfl fun i _ => hstep i, ← Finset.mul_sum, ← map_sum]
    have hsum : ∑ i, (⟪e i, T (e i)⟫ : ℝ) = 0 := by
      rw [Finset.sum_congr rfl fun i _ => real_inner_comm (T (e i)) (e i)]
      exact hs.sum_inner_apply e
    rw [hsum, map_zero, mul_zero]
  obtain ⟨φ, hφmem, hφae⟩ := exists_mem_of_harmonicPoly hPhom hPlap
  refine ⟨φ, hφmem, hφae.trans (Filter.Eventually.of_forall fun ξ => ?_)⟩
  have he_coord : ∀ i, (⟪(ξ : 𝔼 6), e i⟫ : ℝ) = (ξ : 𝔼 6) i := fun i => by
    rw [hedef, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp
  change MvPolynomial.eval (fun k => (ξ : 𝔼 6) k) P = ⟪(ξ : 𝔼 6), T ξ⟫
  rw [hPdef]
  simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_X]
  rw [hs.quadratic_sum e (ξ : 𝔼 6)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hLdef]
  simp only [map_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← he_coord i]
  congr 1
  rw [← e.sum_inner_mul_inner (ξ : 𝔼 6) (T (e i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← he_coord j]; ring

/-- Abstract cubic bound: for `φ` of degree two and `γ` orthogonal to degree one,
`⟨γ, m φ⟩² ≤ ‖Π₃ γ‖² (‖φ‖² + 7 ‖m φ‖²)/18`, where `m φ = p + r` with `p` of degree three. -/
private theorem ladder_cubic_bound {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {H : ℕ → Submodule ℝ 𝓗} {m : 𝓗 →L[ℝ] 𝓗} [∀ j, (H j).HasOrthogonalProjection]
    (hm : HarmonicLadder 6 H m) {φ : 𝓗} (hφ : φ ∈ H 2) (γ : 𝓗)
    (hγ : ∀ ψ ∈ H 1, ⟪ψ, γ⟫ = 0) :
    ⟪γ, m φ⟫ ^ 2 ≤ ‖(H 3).orthogonalProjectionOnto γ‖ ^ 2 * ((‖φ‖ ^ 2 + 7 * ‖m φ‖ ^ 2) / 18) := by
  obtain ⟨p, hp, r, hr, hpr, hid⟩ := hm.succ 1 φ hφ
  have hnorm := hm.norm_sq_add (show (3 : ℕ) ≠ 1 by norm_num) hp hr
  rw [← hpr] at hnorm
  have hpval : ‖p‖ ^ 2 = (‖φ‖ ^ 2 + 7 * ‖m φ‖ ^ 2) / 18 := by
      push_cast at hid; nlinarith [hid, hnorm]
  have hinner : (⟪γ, m φ⟫ : ℝ) = ⟪p, γ⟫ := by
    rw [hpr, inner_add_right, real_inner_comm r γ, hγ r hr, add_zero, real_inner_comm p γ]
  rw [hinner, ← sq_abs, ← hpval]
  nlinarith [pow_le_pow_left₀ (abs_nonneg (⟪p, γ⟫ : ℝ))
    (HarmonicLadder.abs_inner_le_proj hp γ) 2]

/-- The cubic pairing bound (`main.tex` lines, the `J`-type estimate): for `g` with vanishing first
moments, `(∫ g ⟨ξ, v⟩ ⟨ξ, T ξ⟩)² ≤ ‖Π₃ g‖² (‖v‖² ∫⟨ξ,Tξ⟩² + (4/81) ‖T v‖²)/11`. -/
theorem QuadraticSplit.sq_integral_cubic_le (hs : QuadraticSplit y β T h) {g : (𝔼 6) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ • g ξ ∂(sphereMeasure (𝔼 6)) = 0) (v : 𝔼 6) :
    (∫ ξ, g (ξ : 𝔼 6) * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ harmonicComponentSq 6 3 g
        * ((‖v‖ ^ 2 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + 4 / 81 * ‖T v‖ ^ 2) / 11) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hvn : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv0
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (‖v‖)⁻¹ • v := ⟨_, rfl⟩
  have hε : ‖ε‖ = 1 := by rw [hεdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  have hk := memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  obtain ⟨φ, hφmem, hφae⟩ := hs.exists_mem
  -- `m φ` represented by `⟨ξ, ε⟩ ⟨ξ, T ξ⟩`
  have hae_mφ : ⇑(sphereMul 6 ε φ) =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => ⟪(ξ : 𝔼 6), ε⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ := by
    filter_upwards [coeFn_sphereMul 6 ε φ, hφae] with ξ e1 e2; rw [e1, e2]
  have hnphi : ‖φ‖ ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq φ φ hφae hφae]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (sq _).symm)
  have hnmφ : ‖sphereMul 6 ε φ‖ ^ 2
      = ∫ ξ, (⟪(ξ : 𝔼 6), ε⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hae_mφ hae_mφ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (sq _).symm)
  have hinnerγ : (⟪hk.toLp _, sphereMul 6 ε φ⟫ : ℝ)
      = ∫ ξ, g (ξ : 𝔼 6) * (⟪(ξ : 𝔼 6), ε⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)) :=
    inner_eq_integral_of_aeeq _ _ hk.coeFn_toLp hae_mφ
  have hproj : ‖(sphericalHarmonic 6 3).orthogonalProjectionOnto (hk.toLp _)‖ ^ 2
      = harmonicComponentSq 6 3 g := norm_sq_proj_toLp hk 3
  have hγ1 : ∀ ψ ∈ sphericalHarmonic 6 1, ⟪ψ, hk.toLp _⟫ = 0 :=
    inner_toLp_eq_zero_of_one hk h1
  have hbound := ladder_cubic_bound (sphere_harmonicLadder hε) hφmem
    (hk.toLp _) hγ1
  rw [hinnerγ, hproj, hnphi, hnmφ] at hbound
  -- the bound for `T` with the unit vector `ε`
  have hB5 := hs.integral_sq_linear_mul ε
  rw [hε, one_pow, one_mul] at hB5
  -- the scaling `⟨ξ, v⟩ = ‖v‖ ⟨ξ, ε⟩`
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ξ, g (ξ : 𝔼 6) * (⟪(ξ : 𝔼 6), ε⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)
      ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ ξ, (⟪(ξ : 𝔼 6), ε⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  rw [← hQ, ← hI, ← hM] at hbound
  rw [← hQ, ← hM] at hB5
  rw [← hQ]
  have hIv : (∫ ξ, g (ξ : 𝔼 6) * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)))
      = ‖v‖ * I := by
    rw [hI, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hvε : (⟪(ξ : 𝔼 6), v⟫ : ℝ) = ‖v‖ * ⟪(ξ : 𝔼 6), ε⟫ := by
      rw [hεdef, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hvn, one_mul]
    simp only [hvε]; ring
  have hTε : ‖v‖ ^ 2 * ‖T ε‖ ^ 2 = ‖T v‖ ^ 2 := by
    rw [hεdef, map_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow]
    field_simp
  rw [hIv]
  -- `11 M = Q + (8/63) ‖T ε‖²` and the bound `I² ≤ hcs (Q + 7 M)/18`
  have hMval : M = (Q + 8 / 63 * ‖T ε‖ ^ 2) / 11 := by linarith [hB5]
  rw [hMval] at hbound
  have hhcs := harmonicComponentSq_nonneg 6 3 g
  have hcalc : harmonicComponentSq 6 3 g * ((Q + 7 * ((Q + 8 / 63 * ‖T ε‖ ^ 2) / 11)) / 18)
      = harmonicComponentSq 6 3 g * ((Q + 4 / 81 * ‖T ε‖ ^ 2) / 11) := by ring
  rw [hcalc] at hbound
  have hstep := mul_le_mul_of_nonneg_left hbound (sq_nonneg ‖v‖)
  refine (by nlinarith [hstep] : (‖v‖ * I) ^ 2 ≤ ‖v‖ ^ 2
      * (harmonicComponentSq 6 3 g * ((Q + 4 / 81 * ‖T ε‖ ^ 2) / 11))).trans (le_of_eq ?_)
  rw [← hTε]; ring

/-- The pairing `∫ ⟨ξ, v⟩ ⟨ξ, T ξ⟩ h` is controlled by the quadratic and the rest masses:
`(∫ ⟨ξ, v⟩ ⟨ξ, T ξ⟩ h)² ≤ (7/33) ‖v‖² (∫ ⟨ξ, T ξ⟩²) (∫ h²)`. -/
theorem QuadraticSplit.sq_integral_linear_mul_le (hs : QuadraticSplit y β T h) (v : 𝔼 6) :
    (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 7 / 33 * ‖v‖ ^ 2 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        * ∫ ξ, h (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have h1 : ∀ w : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), w⟫ • h (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 :=
    fun w => by simpa only [smul_eq_mul] using hs.rest_one w
  have hB8 := hs.sq_integral_cubic_le hs.smooth h1 v
  have hIeq : (∫ ξ, h (ξ : 𝔼 6) * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  rw [hIeq] at hB8
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ ξ, h (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))
      ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  rw [← hQ, ← hI] at hB8
  rw [← hQ, ← hR, ← hI]
  -- nonnegativity and the two key inequalities
  have hQ0 : 0 ≤ Q := hQ ▸ integral_nonneg fun ξ => sq_nonneg _
  have hR0 : 0 ≤ R := hR ▸ integral_nonneg fun ξ => sq_nonneg _
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have hC0 : 0 ≤ harmonicComponentSq 6 3 h := harmonicComponentSq_nonneg 6 3 h
  have hCR : harmonicComponentSq 6 3 h ≤ R := by
    have hsum := sum_harmonicComponentSq_le hs.smooth 4
    rw [← hR] at hsum
    refine le_trans ?_ hsum
    exact Finset.single_le_sum (f := fun j => harmonicComponentSq 6 j h)
      (fun j _ => harmonicComponentSq_nonneg 6 j h) (Finset.mem_range.mpr (by norm_num))
  have hTv : ‖T v‖ ^ 2 ≤ 27 * ‖v‖ ^ 2 * Q := by rw [hQ]; exact hs.normSq_apply_le v
  -- the bracket in `hB8` is bounded by `(7/33) ‖v‖² Q`
  have hbr : (‖v‖ ^ 2 * Q + 4 / 81 * ‖T v‖ ^ 2) / 11 ≤ 7 / 33 * ‖v‖ ^ 2 * Q := by
    linarith [hTv]
  have hbrpos : 0 ≤ 7 / 33 * ‖v‖ ^ 2 * Q := mul_nonneg (by positivity) hQ0
  calc I ^ 2 ≤ harmonicComponentSq 6 3 h * ((‖v‖ ^ 2 * Q + 4 / 81 * ‖T v‖ ^ 2) / 11) := hB8
    _ ≤ harmonicComponentSq 6 3 h * (7 / 33 * ‖v‖ ^ 2 * Q) :=
        mul_le_mul_of_nonneg_left hbr hC0
    _ ≤ R * (7 / 33 * ‖v‖ ^ 2 * Q) := mul_le_mul_of_nonneg_right hCR hbrpos
    _ = 7 / 33 * ‖v‖ ^ 2 * Q * R := by ring

end

/-- Existence of the second-order splitting `y = β + ⟨ξ, T ξ⟩ + h` for a smooth function on `S⁶`
with vanishing first moments.  `main.tex` lines 2290–2551 (the construction of the degree-two
operator from the second moments of `y - β`). -/
theorem exists_quadraticSplit {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) ({0}ᶜ : Set (𝔼 6)))
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * y (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0)
    {β : ℝ} (hβ : ∫ ξ, y (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = β) :
    ∃ (T : (𝔼 6) →L[ℝ] 𝔼 6) (h : (𝔼 6) → ℝ), QuadraticSplit y β T h := by
  classical
  obtain ⟨E, -⟩ : ∃ E : OrthonormalBasis (Fin 7) ℝ (𝔼 6),
      E = EuclideanSpace.basisFun (Fin 7) ℝ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : Fin 7 → Fin 7 → ℝ,
      c = fun i j => 63 / 2 * ∫ ξ, ⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫ * (y (ξ : 𝔼 6) - β)
        ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : (𝔼 6) →L[ℝ] (𝔼 6),
      T = ∑ i, ∑ j, c i j • (innerSL ℝ (E i)).smulRight (E j) := ⟨_, rfl⟩
  -- continuity helpers
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) :=
    continuous_sphere_restrict hy.continuousOn
  have cE : ∀ a : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    fun a => continuous_subtype_val.inner continuous_const
  have cT : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) :=
    continuous_subtype_val.inner (T.continuous.comp continuous_subtype_val)
  -- the quadratic form in coordinates
  have e2 : ∀ ξ : 𝔼 6, (⟪ξ, T ξ⟫ : ℝ) = ∑ i, ∑ j, c i j * (⟪ξ, E i⟫ * ⟪ξ, E j⟫) := by
    intro ξ
    rw [hTdef]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (E i) ξ]
  have e1 : ∀ v w : 𝔼 6, (⟪T v, w⟫ : ℝ) = ∑ i, ∑ j, c i j * (⟪E i, v⟫ * ⟪E j, w⟫) := by
    intro v w
    rw [hTdef]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      sum_inner, real_inner_smul_left]
  have csymm : ∀ i j, c i j = c j i := fun i j => by
    simp only [hcdef]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  -- trace zero
  have hiβ : ∫ ξ, (y (ξ : 𝔼 6) - β) ∂(sphereMeasure (𝔼 6)) = 0 := by
    rw [integral_sub (integrable_sphere_of_continuous 6 _ cy) (integrable_const β), hβ,
      integral_const, probReal_univ, one_smul, sub_self]
  have ctrace : ∑ i, c i i = 0 := by
    have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E i⟫ * (y (ξ : 𝔼 6) - β)) (sphereMeasure (𝔼 6)) :=
      fun i => integrable_sphere_of_continuous 6 _
        (((cE (E i)).mul (cE (E i))).mul (cy.sub continuous_const))
    calc ∑ i, c i i
        = 63 / 2 * ∑ i, ∫ ξ, ⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E i⟫ * (y (ξ : 𝔼 6) - β)
            ∂(sphereMeasure (𝔼 6)) := by simp only [hcdef]; rw [← Finset.mul_sum]
      _ = 63 / 2 * ∫ ξ, ∑ i, ⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E i⟫ * (y (ξ : 𝔼 6) - β)
            ∂(sphereMeasure (𝔼 6)) := by rw [integral_finsetSum _ (fun i _ => hint i)]
      _ = 63 / 2 * ∫ ξ, (y (ξ : 𝔼 6) - β) ∂(sphereMeasure (𝔼 6)) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          have hξ : ‖(ξ : 𝔼 6)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
          change (∑ i, ⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E i⟫ * (y (ξ : 𝔼 6) - β)) = y (ξ : 𝔼 6) - β
          rw [show (fun i => ⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E i⟫ * (y (ξ : 𝔼 6) - β))
              = fun i => ⟪(ξ : 𝔼 6), E i⟫ ^ 2 * (y (ξ : 𝔼 6) - β) from by funext i; ring,
            ← Finset.sum_mul, E.sum_sq_inner_left, hξ, one_pow, one_mul]
      _ = 0 := by rw [hiβ, mul_zero]
  -- `∫ ⟨ξ, Eᵢ⟩ ⟨ξ, Eⱼ⟩ (y - β) = (2/63) c i j`
  have hcij : ∀ i j, (∫ ξ, ⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫ * (y (ξ : 𝔼 6) - β)
      ∂(sphereMeasure (𝔼 6))) = 2 / 63 * c i j := fun i j => by simp only [hcdef]; ring
  -- the fourth moment, per pair of basis vectors
  have moment : ∀ v w : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫
      ∂(sphereMeasure (𝔼 6)) = 2 / 63 * ⟪T v, w⟫ := by
    intro v w
    have hMval : ∀ i j, (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫
          * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫) ∂(sphereMeasure (𝔼 6)))
        = (⟪v, w⟫ * (if i = j then (1 : ℝ) else 0) + ⟪v, E i⟫ * ⟪w, E j⟫
          + ⟪v, E j⟫ * ⟪w, E i⟫) / 63 := by
      intro i j
      have hf := sphere_fourth_moment (d := 6) v w (E i) (E j)
      rw [show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num, show ((6 : ℕ) : ℝ) + 3 = 9 by norm_num,
        E.inner_eq_ite] at hf
      linear_combination hf / 63
    have hintij : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        c i j * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫)))
        (sphereMeasure (𝔼 6)) :=
      fun i j => integrable_sphere_of_continuous 6 _ (continuous_const.mul
        (((cE v).mul (cE w)).mul ((cE (E i)).mul (cE (E j)))))
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫
          = ∑ i, ∑ j, c i j * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫
            * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫)) := by
      intro ξ
      rw [e2 (ξ : 𝔼 6), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hintij i j))]
    have hcong : ∀ i, (∫ ξ, ∑ j, c i j * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫
          * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫)) ∂(sphereMeasure (𝔼 6)))
        = ∑ j, c i j * ((⟪v, w⟫ * (if i = j then (1 : ℝ) else 0) + ⟪v, E i⟫ * ⟪w, E j⟫
          + ⟪v, E j⟫ * ⟪w, E i⟫) / 63) := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hintij i j)]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hMval i j]
    rw [Finset.sum_congr rfl (fun i _ => hcong i)]
    -- the three sub-sums
    have hS1 : (∑ i, ∑ j, c i j * (⟪v, w⟫ * (if i = j then (1 : ℝ) else 0))) = 0 := by
      have hinner : ∀ i, (∑ j, c i j * (⟪v, w⟫ * (if i = j then (1 : ℝ) else 0)))
          = c i i * ⟪v, w⟫ := by
        intro i
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.sum_mul, ctrace, zero_mul]
    have hS2 : (∑ i, ∑ j, c i j * (⟪v, E i⟫ * ⟪w, E j⟫)) = ⟪T v, w⟫ := by
      rw [e1 v w]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm v (E i), real_inner_comm w (E j)]
    have hS3 : (∑ i, ∑ j, c i j * (⟪v, E j⟫ * ⟪w, E i⟫)) = ⟪T v, w⟫ := by
      rw [← hS2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [csymm b a]
    -- combine
    have hcomb : (∑ i, ∑ j, c i j * ((⟪v, w⟫ * (if i = j then (1 : ℝ) else 0) + ⟪v, E i⟫ * ⟪w, E j⟫
          + ⟪v, E j⟫ * ⟪w, E i⟫) / 63))
        = 1 / 63 * (∑ i, ∑ j, c i j * (⟪v, w⟫ * (if i = j then (1 : ℝ) else 0)))
          + 1 / 63 * (∑ i, ∑ j, c i j * (⟪v, E i⟫ * ⟪w, E j⟫))
          + 1 / 63 * (∑ i, ∑ j, c i j * (⟪v, E j⟫ * ⟪w, E i⟫)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hcomb, hS1, hS2, hS3]; ring
  -- `∫ ⟨ξ, v⟩ ⟨ξ, w⟩ (y - β) = (2/63) ⟨T v, w⟩`
  have hAv : ∀ v w : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * (y (ξ : 𝔼 6) - β)
      ∂(sphereMeasure (𝔼 6)) = 2 / 63 * ⟪T v, w⟫ := by
    intro v w
    have hintij : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪E i, v⟫ * ⟪E j, w⟫ * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫ * (y (ξ : 𝔼 6) - β)))
        (sphereMeasure (𝔼 6)) :=
      fun i j => integrable_sphere_of_continuous 6 _ (continuous_const.mul
        (((cE (E i)).mul (cE (E j))).mul (cy.sub continuous_const)))
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * (y (ξ : 𝔼 6) - β)
          = ∑ i, ∑ j, ⟪E i, v⟫ * ⟪E j, w⟫ * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫
            * (y (ξ : 𝔼 6) - β)) := by
      intro ξ
      rw [← E.sum_inner_mul_inner (ξ : 𝔼 6) v, ← E.sum_inner_mul_inner (ξ : 𝔼 6) w,
        Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hintij i j))]
    have hcong : ∀ i, (∫ ξ, ∑ j, ⟪E i, v⟫ * ⟪E j, w⟫ * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫
          * (y (ξ : 𝔼 6) - β)) ∂(sphereMeasure (𝔼 6)))
        = ∑ j, ⟪E i, v⟫ * ⟪E j, w⟫ * (2 / 63 * c i j) := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hintij i j)]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hcij i j]
    rw [Finset.sum_congr rfl (fun i _ => hcong i), e1 v w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have mean : ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0 := by
    have hintij : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        c i j * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫)) (sphereMeasure (𝔼 6)) :=
      fun i j => integrable_sphere_of_continuous 6 _
        (continuous_const.mul ((cE (E i)).mul (cE (E j))))
    have hpt2 : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)
        = ∑ i, ∑ j, c i j * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫) := fun ξ => e2 (ξ : 𝔼 6)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt2),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hintij i j))]
    have hcong : ∀ i, (∫ ξ, ∑ j, c i j * (⟪(ξ : 𝔼 6), E i⟫ * ⟪(ξ : 𝔼 6), E j⟫)
          ∂(sphereMeasure (𝔼 6))) = ∑ j, c i j * (⟪E i, E j⟫ / 7) := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hintij i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, show (7 : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num,
        ← sphere_inner_moment 6 (E i) (E j)]
    rw [Finset.sum_congr rfl (fun i _ => hcong i)]
    have hinner : ∀ i, (∑ j, c i j * (⟪E i, E j⟫ / 7)) = c i i / 7 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [E.inner_eq_zero (Ne.symm hj)]; ring)
        (fun h => absurd (Finset.mem_univ i) h), E.inner_eq_one]; ring
    rw [Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.sum_div, ctrace, zero_div]
  -- the remainder
  refine ⟨T, fun ξ => y ξ - β - ⟪ξ, T ξ⟫, ?_, fun ξ => by ring, moment, mean, ?_, ?_, ?_⟩
  · -- smoothness
    have hfun : (homExt fun ξ : 𝔼 6 => y ξ - β - (⟪ξ, T ξ⟫ : ℝ))
        = fun x => homExt y x - β - homExt (fun ζ : 𝔼 6 => (⟪ζ, T ζ⟫ : ℝ)) x := rfl
    rw [hfun]
    exact (hy.sub contDiffOn_const).sub (contDiffOn_homExt_quadratic T)
  · -- rest_zero
    have iyβ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) - β) (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ cy).sub (integrable_const β)
    have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cT
    rw [integral_sub iyβ iq, mean, sub_zero, hiβ]
  · -- rest_one
    intro v
    have hoddq : ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0 :=
      sphere_integral_eq_zero_of_odd (f := fun x : 𝔼 6 => ⟪x, v⟫ * ⟪x, T x⟫) fun x => by
        simp only [inner_neg_left, map_neg, inner_neg_right]; ring
    have iAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), v⟫ * y (ξ : 𝔼 6) - β * ⟪(ξ : 𝔼 6), v⟫) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (((cE v).mul cy).sub (continuous_const.mul (cE v)))
    have iC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((cE v).mul cT)
    have iA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), v⟫ * y (ξ : 𝔼 6))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cE v).mul cy)
    have iB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β * ⟪(ξ : 𝔼 6), v⟫)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul (cE v))
    rw [show (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * (y (ξ : 𝔼 6) - β - ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (⟪(ξ : 𝔼 6), v⟫ * y (ξ : 𝔼 6) - β * ⟪(ξ : 𝔼 6), v⟫
          - ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)) from
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)]
    rw [integral_sub iAB iC, integral_sub iA iB, h1 v, integral_const_mul,
      sphere_inner_mean_zero 6 v, hoddq]
    ring
  · -- rest_two
    intro v w
    have iD : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * (y (ξ : 𝔼 6) - β)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (((cE v).mul (cE w)).mul (cy.sub continuous_const))
    have iE : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (((cE v).mul (cE w)).mul cT)
    rw [show (∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * (y (ξ : 𝔼 6) - β - ⟪(ξ : 𝔼 6), T ξ⟫)
          ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * (y (ξ : 𝔼 6) - β)
          - ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6)) from
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)]
    rw [integral_sub iD iE, hAv v w, moment v w, sub_self]

end HarmonicMap
