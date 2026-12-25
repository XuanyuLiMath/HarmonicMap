module

public import HarmonicMap.SixSphere.QuadraticLength
public import HarmonicMap.Sphere.QuadraticPart
public import HarmonicMap.SixSphere.AngularFrame
public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.SixSphere.EvenOddPart
public import HarmonicMap.SixSphere.ThetaIdentity
public import HarmonicMap.Sphere.ProjectionParity

/-!
# II.B.5: the pairing of the length with the even part, (E.EM2)

`main.tex` lines 3425–3445. Each coordinate of the even part is `ū_α + ⟨ξ, T_α ξ⟩ + h_α` with `h_α`
orthogonal to all polynomials of degree at most two. The pairing of `φ = |V|` with the quadratic
part is bounded by `θ n_2`, and the pairing with `h_α` by the variance of `(φ - 1)²`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

section Split

variable {y h : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6}

/-- The norm of a directional step is the norm of the projection of `⟨ξ, a⟩ φ`. -/
theorem norm_dirStep {d : ℕ} (m : ℕ) (a : 𝔼 d) (φ : 𝓛 d) :
    ‖dirStep d m a φ‖ = ‖(sphericalHarmonic d m).orthogonalProjectionOnto (sphereMul d a φ)‖ :=
  rfl

/-- `‖Π_1(⟨ξ, a⟩ ⟨ξ, T ξ⟩)‖² = (4 / 567) |T a|²` for the quadratic part of a splitting. -/
theorem QuadraticSplit.normSq_dirStep_one (hs : QuadraticSplit y β T h) {φ : 𝓛 6}
    (hφ : φ =ᵐ[sphereMeasure (𝔼 6)] fun ξ => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ)) (a : 𝔼 6) :
    ‖dirStep 6 1 a φ‖ ^ 2 = 4 / 567 * ‖T a‖ ^ 2 := by
  have cid : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) := continuous_subtype_val
  have cP := continuous_sphere_quadratic T
  have ca : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    cid.inner continuous_const
  have h1 : (∫ ξ, (sphereMul 6 a φ) ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))) = (2 / 63 : ℝ) • T a := by
    have h2 : (∫ ξ, (sphereMul 6 a φ) ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_sphereMul 6 a φ, hφ] with ξ k1 k2
      rw [k1, k2]
    have hint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) • (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((ca.mul cP).smul cid)
    rw [h2]
    refine ext_inner_right ℝ fun w => ?_
    rw [real_inner_comm w, ← integral_inner hint w, real_inner_smul_left, ← hs.moment a w]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change ⟪w, (⟪(ξ : 𝔼 6), a⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) • (ξ : 𝔼 6)⟫ = _
    rw [real_inner_smul_right, real_inner_comm (ξ : 𝔼 6) w]
    ring
  calc ‖dirStep 6 1 a φ‖ ^ 2
      = ‖(sphericalHarmonic 6 1).orthogonalProjectionOnto (sphereMul 6 a φ)‖ ^ 2 := by
        rw [norm_dirStep]
    _ = (((6 : ℕ) : ℝ) + 1) * ‖∫ ξ, (sphereMul 6 a φ) ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))‖ ^ 2 :=
        norm_sq_proj_one (sphereMul 6 a φ)
    _ = (((6 : ℕ) : ℝ) + 1) * ‖(2 / 63 : ℝ) • T a‖ ^ 2 := congrArg (fun v => _ * ‖v‖ ^ 2) h1
    _ = 4 / 567 * ‖T a‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        norm_num
        ring

/-- The projection to degree two of a function with a splitting is its quadratic part. -/
theorem QuadraticSplit.harmonicProj_two (hs : QuadraticSplit y β T h)
    (hy : ContDiffOn ℝ ∞ (homExt y) ({0}ᶜ : Set (𝔼 6))) :
    harmonicProj 6 2 (fun ξ => y ξ) =ᵐ[sphereMeasure (𝔼 6)] fun ξ => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) := by
  obtain ⟨φ, hφm, hφ⟩ := hs.exists_mem
  have cid : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) := continuous_subtype_val
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h ξ :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have hyL := memLp_sphere_of_continuousOn_homExt 6 y hy.continuousOn
  have h1 : harmonicProj 6 2 (fun ξ => y ξ) = φ := by
    rw [harmonicProj_of_ae_eq hyL.coeFn_toLp.symm]
    refine Submodule.eq_starProjection_of_mem_orthogonal hφm ?_
    refine (Submodule.mem_orthogonal _ _).mpr fun ψ hψ => ?_
    obtain ⟨Q, hQ, hQ', hQψ⟩ := exists_harmonicPoly_of_mem hψ
    have hd : ⇑(hyL.toLp _ - φ) =ᵐ[sphereMeasure (𝔼 6)] fun ξ => β + h ξ := by
      filter_upwards [Lp.coeFn_sub (hyL.toLp _) φ, hyL.coeFn_toLp, hφ] with ξ k1 k2 k3
      rw [k1, Pi.sub_apply, k2, k3, hs.eq]
      ring
    rw [inner_eq_integral_of_aeeq _ _ hQψ hd]
    -- `2 Q = ∑ ξ_i ⟨ξ, b_i⟩`
    have hb : ∀ i : Fin 7, ∃ b : 𝔼 6, ∀ ξ : 𝔼 6,
        MvPolynomial.eval (fun j => ξ j) (MvPolynomial.pderiv i Q) = ⟪ξ, b⟫ := fun i =>
      evalPoly_homogeneous_one_linear 6 _ hQ.pderiv
    choose b hb using hb
    have hE : ∀ ξ : 𝔼 6, MvPolynomial.eval (fun j => ξ j) Q
        = 1 / 2 * ∑ i, ⟪ξ, EuclideanSpace.single i 1⟫ * ⟪ξ, b i⟫ := fun ξ => by
      have k1 := congrArg (MvPolynomial.eval fun j => ξ j) hQ.sum_X_mul_pderiv
      rw [map_sum, map_nsmul, nsmul_eq_mul] at k1
      have k2 : ∑ i, ⟪ξ, EuclideanSpace.single i 1⟫ * ⟪ξ, b i⟫
          = ∑ i, MvPolynomial.eval (fun j => ξ j)
              (MvPolynomial.X i * MvPolynomial.pderiv i Q) :=
        Finset.sum_congr rfl fun i _ => by
          rw [map_mul, MvPolynomial.eval_X, hb i ξ, EuclideanSpace.inner_single_right]
          simp
      rw [k2, k1]
      push_cast
      ring
    -- the mean of `Q` vanishes, and `h` is orthogonal to all quadratic functions
    have hQ0 : ∫ ξ, MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q ∂(sphereMeasure (𝔼 6)) = 0 := by
      obtain ⟨χ, hχm, hχ⟩ := exists_mem_of_harmonicPoly
        (P := (1 : MvPolynomial (Fin (6 + 1)) ℝ)) (MvPolynomial.isHomogeneous_one _ _) (by simp)
      have k1 := sphericalHarmonic_orthogonalFamily 6 (show (2 : ℕ) ≠ 0 by norm_num)
        ⟨ψ, hψ⟩ ⟨χ, hχm⟩
      change ⟪ψ, χ⟫ = 0 at k1
      rw [inner_eq_integral_of_aeeq _ _ hQψ hχ] at k1
      simpa using k1
    have cQ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q := by
      simp only [hE]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (cid.inner continuous_const).mul (cid.inner continuous_const))
    have hQh : ∫ ξ, MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q * h ξ
        ∂(sphereMeasure (𝔼 6)) = 0 := by
      have k1 : ∀ i : Fin 7, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          1 / 2 * (⟪(ξ : 𝔼 6), EuclideanSpace.single i 1⟫ * ⟪(ξ : 𝔼 6), b i⟫ * h ξ))
          (sphereMeasure (𝔼 6)) := fun i => integrable_sphere_of_continuous 6 _
        (continuous_const.mul
          (((cid.inner continuous_const).mul (cid.inner continuous_const)).mul ch))
      calc ∫ ξ, MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q * h ξ ∂(sphereMeasure (𝔼 6))
          = ∫ ξ, ∑ i : Fin 7, 1 / 2 * (⟪(ξ : 𝔼 6), EuclideanSpace.single i 1⟫ * ⟪(ξ : 𝔼 6), b i⟫
              * h ξ) ∂(sphereMeasure (𝔼 6)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            change MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q * h ξ = _
            rw [hE, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        _ = 0 := by
            rw [integral_finsetSum _ fun i _ => k1 i]
            exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hs.rest_two, mul_zero]
    have k3 : (∫ ξ, MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q * (β + h ξ) ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (β * MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q
            + MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q * h ξ) ∂(sphereMeasure (𝔼 6)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    have k4 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        β * MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cQ)
    have k5 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) Q * h ξ) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cQ.mul ch)
    rw [k3, integral_add k4 k5, integral_const_mul, hQ0, hQh, mul_zero, add_zero]
  rw [h1]
  exact hφ

end Split

end HarmonicMap
