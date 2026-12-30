module

public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.EvenWeighted

/-!
# The cubic pair in III.1.4

The quadratic weight `ζ` couples a linear coordinate only to degrees one and
three. This identifies the residual formula for `P₃` with the pair in (S1).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

private theorem band_sum_degree_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {P Q : ℕ → H} (h0 : ∀ j, j ≠ 1 → P j = 0) (h1 : P 1 = Q 1)
    {a : ℝ} (h : HasSum (fun j => ⟪T (P j), Q j⟫ + ⟪T (P j), Q (j + 2)⟫
      + ⟪T (P (j + 2)), Q j⟫) a) :
    a = ⟪T (Q 1), Q 1⟫ + ⟪T (Q 1), Q 3⟫ := by
  have hsum := h.unique (hasSum_single 1 fun j hj => by
    simp [h0 j hj, h0 (j + 2) (by omega)])
  rw [hsum, h1, h0 (1 + 2) (by decide), map_zero, inner_zero_left, add_zero]

private theorem cubic_coord_first (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicProj 6 1 (fun ξ => firstHarmonic u ξ α) = harmonicProj 6 1 (fun ξ => u ξ α) := by
  have hae : (fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ α)
      =ᵐ[sphereMeasure (𝔼 6)] harmonicProj 6 1 (fun ξ => u ξ α) := by
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ hξ
    exact congrArg (fun v : 𝔼 k => v α) hξ.symm
  rw [harmonicProj_of_ae_eq hae]
  exact Submodule.starProjection_eq_self_iff.mpr (harmonicProj_mem 6 1 _)

private theorem cubic_coord_ne_one (u : (𝔼 6) → 𝔼 k) (α : Fin (k + 1)) (j : ℕ) (hj : j ≠ 1) :
    harmonicProj 6 j (fun ξ => firstHarmonic u ξ α) = 0 := by
  have h : ∀ ξ : 𝔼 6, firstHarmonic u ξ α =
      ⟪ξ, (firstHarmonic u).adjoint (EuclideanSpace.single α 1)⟫ := fun ξ => by
    rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]
    simp
  simp_rw [h]
  exact harmonicProj_inner_linear _ hj

/-- The degree selection rule for a single coordinate of `v = A ξ`. -/
private theorem cubic_pair_coord (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (α : Fin (k + 1)) :
    (∫ ξ, lengthDefect u ξ * (firstHarmonic u ξ α * u ξ α) ∂(sphereMeasure (𝔼 6)))
      = ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 1 fun ξ => u ξ α), harmonicProj 6 1 fun ξ => u ξ α⟫
        + ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i)
          (harmonicProj 6 1 fun ξ => u ξ α), harmonicProj 6 3 fun ξ => u ξ α⟫ := by
  have hv : ContDiffOn ℝ ∞ (homExt fun ξ => firstHarmonic u ξ α) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn
      ((EuclideanSpace.proj α).contDiff.comp (firstHarmonic u).contDiff).contDiffOn
  exact band_sum_degree_one (P := fun j => harmonicProj 6 j fun ξ => firstHarmonic u ξ α)
    (Q := fun j => harmonicProj 6 j fun ξ => u ξ α)
    (T := quadraticOp (fun i => sphereMul 6 (e i)) fun i => 1 - x i)
    (cubic_coord_ne_one u α) (cubic_coord_first hu α)
    (hasSum_lengthDefect_mul hF hs (f := fun ξ => firstHarmonic u ξ α) (g := fun ξ => u ξ α)
      hv (contDiffOn_homExt_coord hu α))

/-- `∫ ζ u · v = ∫ ζ |v|² + ∫ ζ v · u₃`, by the quadratic selection rule. -/
theorem integral_lengthDefect_inner_firstHarmonic (hu : IsSmoothLink 6 k u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    (∫ ξ, lengthDefect u ξ * ⟪u ξ, firstHarmonic u ξ⟫ ∂(sphereMeasure (𝔼 6)))
      = weightedMass u 1 + weightedPair u 1 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub
      (((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.pow 2)
  have hi : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      lengthDefect u ξ * (firstHarmonic u ξ α * u ξ α)) (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _ (cζ.mul (((EuclideanSpace.proj α).continuous.comp cv).mul
      ((EuclideanSpace.proj α).continuous.comp cu)))
  rw [weightedMass, weightedPair]
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [integral_lengthDefect_inner hF hs 1 1, integral_lengthDefect_inner hF hs 1 (1 + 2),
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun α _ => (cubic_pair_coord hu hF hs α).symm),
    ← integral_finsetSum _ (fun α _ => hi α)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]

/-- The unnormalized weight `ψ = s - |v|²` equals `s ζ`. -/
theorem firstHarmonicMass_sub_normSq_eq (hs : 0 < firstHarmonicMass u) (ξ : 𝔼 6) :
    firstHarmonicMass u - ‖firstHarmonic u ξ‖ ^ 2 = firstHarmonicMass u * lengthDefect u ξ := by
  rw [lengthDefect, normalizedHarmonic, smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inv_pow, Real.sq_sqrt hs.le, mul_sub, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

/-- Expansion of `Ψ = ∫ ψ |u - v|²` before dividing by the energy excess. -/
theorem integral_weighted_residual_sq (hu : IsSmoothLink 6 k u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    let s := firstHarmonicMass u
    (∫ ξ, (s - ‖firstHarmonic u ξ‖ ^ 2) * ‖u ξ - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (𝔼 6))) = 2 / 9 * (s ^ 2 * spread x) - 2 * s * weightedPair u 1 := by
  intro s
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cζ : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ :=
    continuous_const.sub (cV.pow 2)
  have hz : (∫ ξ, lengthDefect u ξ ∂(sphereMeasure (𝔼 6))) = 0 := by
    have iV : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cV.pow 2)
    simp only [lengthDefect]
    rw [integral_sub (integrable_const (1 : ℝ)) iV, (lengthMean_mem hF hs).1]
    simp
  have hM : (∫ ξ, lengthDefect u ξ * ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = weightedMass u 1 := by
    unfold weightedMass
    refine integral_congr_ae ?_
    filter_upwards [harmonicPart_one_ae hu.contDiffOn] with ξ hξ
    rw [hξ]
  have iz := integrable_sphere_of_continuous 6 _ cζ
  have ip : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      lengthDefect u ξ * ⟪u ξ, firstHarmonic u ξ⟫) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cζ.mul (cu.inner cv))
  have im : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      lengthDefect u ξ * ‖firstHarmonic u ξ‖ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (cζ.mul (cv.norm.pow 2))
  have idiff : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      lengthDefect u ξ - 2 * (lengthDefect u ξ * ⟪u ξ, firstHarmonic u ξ⟫))
      (sphereMeasure (𝔼 6)) := iz.sub (ip.const_mul 2)
  rw [integral_congr_ae (g := fun ξ : sphere (0 : 𝔼 6) 1 =>
        s * ((lengthDefect u ξ - 2 * (lengthDefect u ξ * ⟪u ξ, firstHarmonic u ξ⟫))
          + lengthDefect u ξ * ‖firstHarmonic u ξ‖ ^ 2)) ?_,
    integral_const_mul, integral_add idiff im,
    integral_sub iz (ip.const_mul 2), integral_const_mul, hz, hM,
    integral_lengthDefect_inner_firstHarmonic hu hF hs, weightedMass_one hu hF hs]
  · dsimp only [s]
    ring
  · refine Filter.Eventually.of_forall fun ξ => ?_
    dsimp only [s]
    rw [firstHarmonicMass_sub_normSq_eq hs, norm_sub_sq_real,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)]
    ring

/-- **III.1.4, before (S1).** The two expressions for `P₃`, with `D_A = s² d`. -/
theorem self_cubic_pair (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    let s := firstHarmonicMass u
    let Ψ := ∫ ξ, (s - ‖firstHarmonic u ξ‖ ^ 2) * ‖u ξ - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (𝔼 6))
    (s ^ 2 * spread x - 9 / 2 * Ψ) / (s * (linkEnergy u - 6))
      = 9 * (weightedPair u 1 / (linkEnergy u - 6)) := by
  dsimp only
  rw [integral_weighted_residual_sq hu hF hs, div_mul_eq_div_div]
  rw [show firstHarmonicMass u ^ 2 * spread x - 9 / 2 *
      (2 / 9 * (firstHarmonicMass u ^ 2 * spread x) - 2 * firstHarmonicMass u * weightedPair u 1)
      = firstHarmonicMass u * (9 * weightedPair u 1) by ring,
    mul_div_cancel_left₀ _ hs.ne', mul_div_assoc]

end HarmonicMap
