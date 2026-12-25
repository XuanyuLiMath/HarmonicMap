module

public import HarmonicMap.Sphere.QuadraticPart
public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Link.DegreeMass
public import HarmonicMap.Analysis.IntegralCauchySchwarz
public import HarmonicMap.Sphere.Parseval
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The degree-gap inequalities on `S⁶`

The spectral-gap estimates for the Dirichlet energy that feed the one-omitted-column test
(`main.tex` lines 2290–2551).  A function orthogonal to all polynomials of degree at most two has
Dirichlet energy bounded below by `14` times its `L²` norm up to the degree-`0,1` corrections and a
degree-three remainder; specialised to `(χ₀ + ⟨ξ, a⟩) y` this gives the energy inequality used in
the column estimate.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- If all second moments of `g` vanish, its degree-two component is zero. -/
theorem harmonicComponentSq_two_eq_zero {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h2 : ∀ v w : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * g ξ ∂(sphereMeasure (𝔼 6)) = 0) :
    harmonicComponentSq 6 2 g = 0 := by
  classical
  have hm : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g ξ) 2 (sphereMeasure (𝔼 6)) :=
    memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn
  rw [harmonicComponentSq_eq_normSq, ← real_inner_self_eq_norm_sq]
  have hψmem := harmonicProj_mem 6 2 (fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6))
  obtain ⟨P, hPhom, hPlap, hPae⟩ := exists_harmonicPoly_of_mem hψmem
  rw [inner_harmonicProj_eq_integral hψmem hPae hm]
  -- `∫ eval P * g = 0` via Euler's identity
  have hlin : ∀ i, ∃ a : 𝔼 6, ∀ ξ : 𝔼 6,
      MvPolynomial.eval (fun k => ξ k) (MvPolynomial.pderiv i P) = ⟪ξ, a⟫ := fun i =>
    evalPoly_homogeneous_one_linear 6 (MvPolynomial.pderiv i P) hPhom.pderiv
  choose a ha using hlin
  have hpt : ∀ ξ : 𝔼 6, 2 * MvPolynomial.eval (fun k => ξ k) P
      = ∑ i, ⟪ξ, EuclideanSpace.single i 1⟫ * ⟪ξ, a i⟫ := by
    intro ξ
    have hE := congrArg (MvPolynomial.eval (fun k => ξ k)) hPhom.sum_X_mul_pderiv
    rw [map_sum, map_nsmul] at hE
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, nsmul_eq_mul, Nat.cast_ofNat] at hE
    rw [← hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha i ξ, show (ξ i : ℝ) = ⟪ξ, EuclideanSpace.single i 1⟫ by
      rw [EuclideanSpace.inner_single_right]; simp]
  -- integrate: `2 ∫ eval P g = ∑ᵢ ∫ ⟨ξ, eᵢ⟩ ⟨ξ, aᵢ⟩ g = 0`
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6) :=
    continuous_sphere_restrict hg.continuousOn
  have cE : ∀ b : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ : ℝ) :=
    fun b => continuous_subtype_val.inner continuous_const
  have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), EuclideanSpace.single i 1⟫ * ⟪(ξ : 𝔼 6), a i⟫ * g (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) :=
    fun i => integrable_sphere_of_continuous 6 _
      (((cE (EuclideanSpace.single i 1)).mul (cE (a i))).mul cg)
  have hev : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        2 * MvPolynomial.eval (fun k => (ξ : 𝔼 6) k) P * g (ξ : 𝔼 6))
      = fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, ⟪(ξ : 𝔼 6), EuclideanSpace.single i 1⟫
          * ⟪(ξ : 𝔼 6), a i⟫ * g (ξ : 𝔼 6) := by
    funext ξ
    rw [hpt (ξ : 𝔼 6), Finset.sum_mul]
  have key : 2 * ∫ ξ, MvPolynomial.eval (fun k => (ξ : 𝔼 6) k) P * g (ξ : 𝔼 6)
      ∂(sphereMeasure (𝔼 6)) = 0 := by
    rw [← integral_const_mul]
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 =>
          2 * (MvPolynomial.eval (fun k => (ξ : 𝔼 6) k) P * g (ξ : 𝔼 6)))
        = fun ξ : sphere (0 : 𝔼 6) 1 => 2 * MvPolynomial.eval (fun k => (ξ : 𝔼 6) k) P * g (ξ : 𝔼 6)
        from by funext ξ; ring]
    rw [hev, integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_eq_zero fun i _ => h2 (EuclideanSpace.single i 1) (a i)
  linarith [key]

/-- The degree-one component of `(χ₀ + ⟨ξ, a⟩) y` is bounded by `(1/3) ‖a‖² ∫ y²`. -/
theorem harmonicComponentSq_one_linear_mul_le {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * y ξ ∂(sphereMeasure (𝔼 6)) = 0) (a : 𝔼 6) (χ₀ : ℝ) :
    harmonicComponentSq 6 1 (fun ξ => (χ₀ + ⟪ξ, a⟫) * y ξ)
      ≤ 1 / 3 * ‖a‖ ^ 2 * ∫ ξ, y (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) :=
    continuous_sphere_restrict hy.continuousOn
  have cE : ∀ b : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ : ℝ) :=
    fun b => continuous_subtype_val.inner continuous_const
  have hf : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := by
    refine (contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)).congr fun x _ => ?_
    simp only [homExt, innerSL_apply_apply, real_inner_comm a]
  have hg : ContDiffOn ℝ ∞ (homExt fun ξ => (χ₀ + ⟪ξ, a⟫) * y ξ) ({0}ᶜ : Set (𝔼 6)) :=
    (contDiffOn_const.add hf).mul hy
  rw [harmonicComponentSq_one hg]
  -- `m := ∫ (χ y) ξ = ∫ (⟨ξ,a⟩ y) ξ` (the constant part integrates to `0` by `h1`)
  have hyi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) • (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cy.smul continuous_subtype_val)
  have hy0 : ∫ ξ, y (ξ : 𝔼 6) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 := by
    refine ext_inner_left ℝ fun v => ?_
    rw [← integral_inner (𝕜 := ℝ) hyi v, inner_zero_right]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans (h1 v)
    simp only [real_inner_smul_right, real_inner_comm (ξ : 𝔼 6) v]; ring
  have hm : ∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6)) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
    have j1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
      ((continuous_const.mul cy).smul continuous_subtype_val)
    have j2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (((cE a).mul cy).smul continuous_subtype_val)
    have hre : (fun ξ : sphere (0 : 𝔼 6) 1 => ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6)) • (ξ : 𝔼 6))
        = fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6)
          + (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6) := by
      funext ξ; rw [← add_smul]; congr 1; ring
    rw [hre, integral_add j1 j2]
    have : ∫ ξ, (χ₀ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 := by
      rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6))
          = fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ • (y (ξ : 𝔼 6) • (ξ : 𝔼 6)) from by
          funext ξ; rw [smul_smul]]
      rw [integral_smul, hy0, smul_zero]
    rw [this, zero_add]
  rw [hm]
  obtain ⟨m, hmdef⟩ : ∃ m, m = ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6)
      ∂(sphereMeasure (𝔼 6)) := ⟨_, rfl⟩
  rw [← hmdef]
  have hY : 0 ≤ ∫ ξ, y (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := integral_nonneg fun ξ => sq_nonneg _
  have hint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6)) • (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
    (((cE a).mul cy).smul continuous_subtype_val)
  have e1 : ‖m‖ ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫ * y (ξ : 𝔼 6)
      ∂(sphereMeasure (𝔼 6)) := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hmdef]
    rw [← integral_inner (𝕜 := ℝ) hint m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm m (ξ : 𝔼 6)]; ring
  -- Cauchy–Schwarz and the fourth moment
  have h4 : ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫) ^ 2 ∂(sphereMeasure (𝔼 6))
      = (‖a‖ ^ 2 * ‖m‖ ^ 2 + 2 * ⟪a, m⟫ ^ 2) / 63 := by
    have h := sphere_fourth_moment (d := 6) a a m m
    rw [show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num, show ((6 : ℕ) : ℝ) + 3 = 9 by norm_num,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have h2 : ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫) ^ 2 ∂(sphereMeasure (𝔼 6))
        = ∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), a⟫ * (⟪(ξ : 𝔼 6), m⟫ * ⟪(ξ : 𝔼 6), m⟫)
          ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    rw [h2, eq_div_iff (by norm_num : (63 : ℝ) ≠ 0)]
    nlinarith [h]
  have h3 := sq_integral_le_of_sq_le
    (h := fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫ * y (ξ : 𝔼 6))
    (f := fun ξ => (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), m⟫) ^ 2) (g := fun ξ => y (ξ : 𝔼 6) ^ 2)
    (integrable_sphere_of_continuous 6 _ (((cE a).mul (cE m)).mul cy))
    (integrable_sphere_of_continuous 6 _ (((cE a).mul (cE m)).pow 2))
    (integrable_sphere_of_continuous 6 _ (cy.pow 2)) (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _)
    (fun ξ => le_of_eq (by ring))
  rw [← e1, h4] at h3
  have h6 : ⟪a, m⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖m‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm a m)) (real_inner_le_norm a m)
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  · have hmpos : 0 < ‖m‖ ^ 2 := by positivity
    have h7 := mul_le_mul_of_nonneg_right h6 hY
    nlinarith [h3, h7, hmpos, hY]

/-- The degree-gap inequality: for `h` orthogonal to degrees `0,1,2`,
`14 ∫ g² - 14 ‖Π₀g‖² - 8 ‖Π₁g‖² + 10 (2 ∫ g h - ∫ h²) ≤ ∫ |∇g|²`. -/
theorem gradNormSq_gap_three {g h : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hh : ContDiffOn ℝ ∞ (homExt h) {0}ᶜ) (h0 : harmonicComponentSq 6 0 h = 0)
    (h1 : harmonicComponentSq 6 1 h = 0) (h2 : harmonicComponentSq 6 2 h = 0) :
    14 * (∫ ξ, g (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6))) - 14 * harmonicComponentSq 6 0 g
        - 8 * harmonicComponentSq 6 1 g
        + 10 * (2 * (∫ ξ, g (ξ : 𝔼 6) * h (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
          - ∫ ξ, h (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 6)) := by
  classical
  -- the four Parseval sums
  have hA : HasSum (fun j => harmonicComponentSq 6 j g) (∫ ξ, g (ξ : 𝔼 6) ^ 2
      ∂(sphereMeasure (𝔼 6))) := by
    have := sphere_l2_parseval 6 g hg
    rwa [show (∫ ξ, ‖g (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, g (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) from
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          simp only [Real.norm_eq_abs, sq_abs])] at this
  have hC : HasSum (fun j => harmonicComponentSq 6 j h) (∫ ξ, h (ξ : 𝔼 6) ^ 2
      ∂(sphereMeasure (𝔼 6))) := by
    have := sphere_l2_parseval 6 h hh
    rwa [show (∫ ξ, ‖h (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, h (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) from
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          simp only [Real.norm_eq_abs, sq_abs])] at this
  have hB := hasSum_inner_harmonicProj hg hh
  have hD := sphere_dirichlet_parseval 6 g hg
  -- the two single-point corrections
  have hite0 : HasSum (fun j => if j = 0 then 14 * harmonicComponentSq 6 0 g else 0)
      (14 * harmonicComponentSq 6 0 g) := hasSum_ite_eq 0 _
  have hite1 : HasSum (fun j => if j = 1 then 8 * harmonicComponentSq 6 1 g else 0)
      (8 * harmonicComponentSq 6 1 g) := hasSum_ite_eq 1 _
  have hE := ((((hD.sub (hA.mul_left 14)).sub (hB.mul_left 20)).add (hC.mul_left 10)).add
    hite0).add hite1
  have hnn : ∀ j, (0 : ℝ) ≤ sphericalEigenvalue 6 j * harmonicComponentSq 6 j g
        - 14 * harmonicComponentSq 6 j g
        - 20 * ⟪harmonicProj 6 j (fun ξ => g (ξ : 𝔼 6)), harmonicProj 6 j (fun ξ => h (ξ : 𝔼 6))⟫
        + 10 * harmonicComponentSq 6 j h
        + (if j = 0 then 14 * harmonicComponentSq 6 0 g else 0)
        + (if j = 1 then 8 * harmonicComponentSq 6 1 g else 0) := by
    intro j
    have hgnn : (0 : ℝ) ≤ harmonicComponentSq 6 j g := harmonicComponentSq_nonneg 6 j g
    have hhnn : (0 : ℝ) ≤ harmonicComponentSq 6 j h := harmonicComponentSq_nonneg 6 j h
    have hcs : 2 * ⟪harmonicProj 6 j (fun ξ => g (ξ : 𝔼 6)),
        harmonicProj 6 j (fun ξ => h (ξ : 𝔼 6))⟫
        ≤ harmonicComponentSq 6 j g + harmonicComponentSq 6 j h := by
      rw [harmonicComponentSq_eq_normSq 6 j g, harmonicComponentSq_eq_normSq 6 j h]
      have he := norm_sub_sq_real (harmonicProj 6 j (fun ξ => g (ξ : 𝔼 6)))
        (harmonicProj 6 j (fun ξ => h (ξ : 𝔼 6)))
      nlinarith [sq_nonneg ‖harmonicProj 6 j (fun ξ => g (ξ : 𝔼 6))
        - harmonicProj 6 j (fun ξ => h (ξ : 𝔼 6))‖, he]
    rcases j with _ | _ | _ | n
    · have hph : harmonicProj 6 0 (fun ξ => h (ξ : 𝔼 6)) = 0 := by
        have hz : ‖harmonicProj 6 0 (fun ξ => h (ξ : 𝔼 6))‖ ^ 2 = 0 := by
          rw [← harmonicComponentSq_eq_normSq 6 0 h]; exact h0
        exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hz)
      simp only [h0, hph, inner_zero_right,
        mul_zero, sphericalEigenvalue]
      push_cast; nlinarith [hgnn]
    · have hph : harmonicProj 6 1 (fun ξ => h (ξ : 𝔼 6)) = 0 := by
        have hz : ‖harmonicProj 6 1 (fun ξ => h (ξ : 𝔼 6))‖ ^ 2 = 0 := by
          rw [← harmonicComponentSq_eq_normSq 6 1 h]; exact h1
        exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hz)
      simp only [h1, hph, inner_zero_right,
        mul_zero, sphericalEigenvalue]
      push_cast; nlinarith [hgnn]
    · have hph : harmonicProj 6 2 (fun ξ => h (ξ : 𝔼 6)) = 0 := by
        have hz : ‖harmonicProj 6 2 (fun ξ => h (ξ : 𝔼 6))‖ ^ 2 = 0 := by
          rw [← harmonicComponentSq_eq_normSq 6 2 h]; exact h2
        exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hz)
      simp only [
        hph, inner_zero_right, mul_zero, sphericalEigenvalue]
      push_cast; nlinarith [hgnn]
    · have hev : (24 : ℝ) ≤ sphericalEigenvalue 6 (n + 1 + 1 + 1) := by
        rw [sphericalEigenvalue]; push_cast; nlinarith [(by positivity : (0:ℝ) ≤ (n:ℝ))]
      simp only [show (n + 1 + 1 + 1 = 0) = False by simp,
        show (n + 1 + 1 + 1 = 1) = False by simp, ite_false]
      nlinarith [hcs, hgnn, hhnn, mul_nonneg (by linarith [hev] :
        (0 : ℝ) ≤ sphericalEigenvalue 6 (n + 1 + 1 + 1) - 24) hgnn]
  have hfinal := hasSum_le hnn hasSum_zero hE
  -- hfinal : 0 ≤ (((∫|∇g|² - 14∫g²) - 20∫gh) + 10∫h²) + 14 Π₀g + 8 Π₁g
  linarith [hfinal]

section

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

/-- The degree-gap energy inequality for a linear factor times a height with a quadratic splitting:
`14 ∫ (χ y)² - 14 (χ₀ β)² - (8/3) ‖a‖² ∫ y² + 10 (2 χ₀ ∫ (χ y) h - χ₀² ∫ h²) ≤ ∫ |∇(χ y)|²`. -/
theorem energy_linear_mul_ge (hs : QuadraticSplit y β T h) (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (h1 : ∀ v : 𝔼 6, ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ * y ξ ∂(sphereMeasure (𝔼 6)) = 0) (a : 𝔼 6) (χ₀ : ℝ) :
    14 * (∫ ξ, ((χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6)) ^ 2 ∂(sphereMeasure (𝔼 6)))
        - 14 * (χ₀ * β) ^ 2 - 8 / 3 * ‖a‖ ^ 2 * (∫ ξ, y (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 10 * (2 * χ₀ * (∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6) * h (ξ : 𝔼 6)
            ∂(sphereMeasure (𝔼 6))) - χ₀ ^ 2 * ∫ ξ, h (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ ∫ ξ, gradNormSq (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * y ζ) ξ ∂(sphereMeasure (𝔼 6)) := by
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6) :=
    continuous_sphere_restrict hy.continuousOn
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have cq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) :=
    continuous_subtype_val.inner (T.continuous.comp continuous_subtype_val)
  have cE : ∀ b : 𝔼 6, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ : ℝ) :=
    fun b => continuous_subtype_val.inner continuous_const
  have hfa : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) := by
    refine (contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)).congr fun x _ => ?_
    simp only [homExt, innerSL_apply_apply, real_inner_comm a]
  have hg : ContDiffOn ℝ ∞ (homExt fun ζ => (χ₀ + ⟪ζ, a⟫) * y ζ) ({0}ᶜ : Set (𝔼 6)) :=
    (contDiffOn_const.add hfa).mul hy
  have hgh : ContDiffOn ℝ ∞ (homExt fun ζ => χ₀ * h ζ) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_const.mul hs.smooth
  -- the degree-gap for `g = χ y`, `h̃ = χ₀ h`
  have hh0 : harmonicComponentSq 6 0 (fun ζ => χ₀ * h ζ) = 0 := by
    refine harmonicComponentSq_zero_eq_zero 6 _ hgh ?_
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * h (ξ : 𝔼 6))
        = fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * h (ξ : 𝔼 6) from rfl, integral_const_mul,
      hs.rest_zero, mul_zero]
  have hh1 : harmonicComponentSq 6 1 (fun ζ => χ₀ * h ζ) = 0 := by
    refine harmonicComponentSq_one_eq_zero 6 _ hgh fun v => ?_
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), v⟫ • (χ₀ * h (ξ : 𝔼 6)))
        = fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * (⟪(ξ : 𝔼 6), v⟫ * h (ξ : 𝔼 6)) from by
        funext ξ; rw [smul_eq_mul]; ring, integral_const_mul, hs.rest_one, mul_zero]
  have hh2 : harmonicComponentSq 6 2 (fun ζ => χ₀ * h ζ) = 0 := by
    refine harmonicComponentSq_two_eq_zero hgh fun v w => ?_
    rw [show (fun ξ : sphere (0 : 𝔼 6) 1 =>
          ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * (χ₀ * h (ξ : 𝔼 6)))
        = fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), w⟫ * h (ξ : 𝔼 6)) from by
        funext ξ; ring, integral_const_mul, hs.rest_two, mul_zero]
  have hC2 := gradNormSq_gap_three hg hgh hh0 hh1 hh2
  -- `∫ (χ y) = χ₀ β`, hence `hcs₀ (χ y) = (χ₀ β)²`
  have hiy : ∫ ξ, y (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = β := by
    have hrw : (fun ξ : sphere (0 : 𝔼 6) 1 => y (ξ : 𝔼 6))
        = fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ + h (ξ : 𝔼 6)) + β := by
      funext ξ; rw [hs.eq (ξ : 𝔼 6)]; ring
    have iqh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) + h (ξ : 𝔼 6))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.add ch)
    have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cq
    have ih : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ch
    rw [hrw, integral_add iqh (integrable_const β), integral_add iq ih,
      hs.mean, hs.rest_zero, integral_const]
    simp only [probReal_univ, one_smul]; ring
  have hichy : ∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = χ₀ * β := by
    have hrw : (fun ξ : sphere (0 : 𝔼 6) 1 => (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6))
        = fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * y (ξ : 𝔼 6) + ⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6) := by
      funext ξ; ring
    have ic : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => χ₀ * y (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cy)
    have iay : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), a⟫ * y (ξ : 𝔼 6))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cE a).mul cy)
    rw [hrw, integral_add ic iay, integral_const_mul, hiy, h1, add_zero]
  have hcs0 : harmonicComponentSq 6 0 (fun ζ => (χ₀ + ⟪ζ, a⟫) * y ζ) = (χ₀ * β) ^ 2 := by
    rw [harmonicComponentSq_zero hg, hichy]
  -- `hcs₁ (χ y) ≤ (1/3) ‖a‖² ∫ y²`
  have hcs1 := harmonicComponentSq_one_linear_mul_le hy h1 a χ₀
  -- rewrite the two `χ₀`-scaled integrals in `hC2`
  have hirw1 : ∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6) * (χ₀ * h (ξ : 𝔼 6))
      ∂(sphereMeasure (𝔼 6)) = χ₀ * ∫ ξ, (χ₀ + ⟪(ξ : 𝔼 6), a⟫) * y (ξ : 𝔼 6) * h (ξ : 𝔼 6)
        ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  have hirw2 : ∫ ξ, (χ₀ * h (ξ : 𝔼 6)) ^ 2 ∂(sphereMeasure (𝔼 6))
      = χ₀ ^ 2 * ∫ ξ, h (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  rw [hcs0, hirw1, hirw2] at hC2
  linarith [hC2, hcs1]

end

end HarmonicMap
