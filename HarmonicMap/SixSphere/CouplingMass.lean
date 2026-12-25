module

public import HarmonicMap.SixSphere.CouplingSums
public import HarmonicMap.SixSphere.CouplingGeom

/-!
# The mass of the first harmonic of `V · p`

`main.tex` lines 3307–3331: the coupling estimate, summed over the coordinates.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The degree-`j` harmonic component is bounded by the full `L²` mass. -/
theorem harmonicComponentSq_le_integral_sq {g : 𝔼 6 → ℝ}
    (hg : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6)) 2 (sphereMeasure (𝔼 6))) (j : ℕ) :
    harmonicComponentSq 6 j g ≤ ∫ ξ, ‖g (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  rw [← norm_sq_proj_toLp hg j, ← norm_sq_toLp_eq_integral hg]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((sphericalHarmonic 6 j).norm_orthogonalProjectionOnto_apply_le _) 2

/-- The first-harmonic mass of `V · p` is controlled by the odd tail and the
even tail through the coupling estimate. -/
theorem evenContraction_firstHarmonicMass_le (hu : IsSmoothLink 6 k u)
    (hs : 0 < firstHarmonicMass u) :
    firstHarmonicMass u * firstHarmonicMass (evenContraction u)
      ≤ 7 * ((18 * degreeMass u 3
            + 44 * ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
              - degreeMass u 3))
          * (3 / 1400 * (8 * degreeMass u 2
            + 30 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) - ‖sphereAverage u‖ ^ 2
              - degreeMass u 2)))) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  set s := firstHarmonicMass u with hsdef
  -- continuity of the even contraction and the first-harmonic vector moment
  have hecc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u (ξ : 𝔼 6) := by
    simp only [evenContraction]
    exact ((normalizedHarmonic u).continuous.comp continuous_subtype_val).inner
      (continuous_sphere_evenPart hu)
  set y := ∫ ξ, evenContraction u (ξ : 𝔼 6) • (ξ : 𝔼 6) ∂σ with hy
  have iy : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u (ξ : 𝔼 6) • (ξ : 𝔼 6)) σ :=
    integrable_sphere_of_continuous 6 _ (hecc.smul continuous_subtype_val)
  have hF : firstHarmonicMass (evenContraction u) = 7 * ‖y‖ ^ 2 :=
    firstHarmonicMass_scalar hecc
  -- the sums of the coupling bounds
  have hAsum : (∑ α, (18 * harmonicComponentSq 6 3 (fun ξ => u ξ α)
        + 44 * ((∫ ξ, ‖oddPart u ξ α - firstHarmonic u ξ α‖ ^ 2 ∂σ)
          - harmonicComponentSq 6 3 (fun ξ => u ξ α))))
      = 18 * degreeMass u 3
        + 44 * ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂σ) - degreeMass u 3) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_integral_normSq_oddResidual hu]
    rfl
  have hBsum : (∑ α, (3 / 1400 * (8 * harmonicComponentSq 6 2 (fun ξ => u ξ α)
        + 30 * ((∫ ξ, ‖evenPart u ξ α - sphereAverage u α‖ ^ 2 ∂σ)
          - harmonicComponentSq 6 2 (fun ξ => u ξ α)))))
      = 3 / 1400 * (8 * degreeMass u 2
        + 30 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂σ) - ‖sphereAverage u‖ ^ 2 - degreeMass u 2)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sum_integral_normSq_evenResidual hu]
    rfl
  -- nonnegativity of the two factors
  have hAnn : ∀ α : Fin (k + 1), 0 ≤ 18 * harmonicComponentSq 6 3 (fun ξ => u ξ α)
      + 44 * ((∫ ξ, ‖oddPart u ξ α - firstHarmonic u ξ α‖ ^ 2 ∂σ)
        - harmonicComponentSq 6 3 (fun ξ => u ξ α)) := fun α => by
    have h1 := harmonicComponentSq_nonneg 6 3 (fun ξ => u ξ α)
    have h2 : harmonicComponentSq 6 3 (fun ξ => u ξ α)
        ≤ ∫ ξ, ‖oddPart u ξ α - firstHarmonic u ξ α‖ ^ 2 ∂σ := by
      rw [← harmonicComponentSq_oddResidual hu α]
      exact harmonicComponentSq_le_integral_sq (memLp_oddResidual hu α) 3
    nlinarith [h1, h2]
  have hBnn : ∀ α : Fin (k + 1), 0 ≤ 3 / 1400 * (8 * harmonicComponentSq 6 2 (fun ξ => u ξ α)
      + 30 * ((∫ ξ, ‖evenPart u ξ α - sphereAverage u α‖ ^ 2 ∂σ)
        - harmonicComponentSq 6 2 (fun ξ => u ξ α))) := fun α => by
    have h1 := harmonicComponentSq_nonneg 6 2 (fun ξ => u ξ α)
    have h2 : harmonicComponentSq 6 2 (fun ξ => u ξ α)
        ≤ ∫ ξ, ‖evenPart u ξ α - sphereAverage u α‖ ^ 2 ∂σ := by
      rw [← harmonicComponentSq_evenResidual hu α]
      exact harmonicComponentSq_le_integral_sq (memLp_evenResidual hu α) 2
    nlinarith [h1, h2]
  -- `∫ (V·p) ⟨ξ,b⟩ = ⟨y,b⟩`
  have hyb : ∀ b : 𝔼 6, (∫ ξ, evenContraction u (ξ : 𝔼 6) * ⟪(ξ : 𝔼 6), b⟫ ∂σ) = ⟪y, b⟫ :=
    fun b => by
    rw [real_inner_comm b y, hy, ← integral_inner iy b]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_comm (ξ : 𝔼 6) b]
  -- the key `s ‖y‖² ≤ RHS` via the coupling for a unit direction `b`
  have hCauchy : ∀ b : 𝔼 6, ‖b‖ = 1 →
      s * (∫ ξ, evenContraction u (ξ : 𝔼 6) * ⟪(ξ : 𝔼 6), b⟫ ∂σ) ^ 2
      ≤ (18 * degreeMass u 3
          + 44 * ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂σ) - degreeMass u 3))
        * (3 / 1400 * (8 * degreeMass u 2
          + 30 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂σ) - ‖sphereAverage u‖ ^ 2 - degreeMass u 2))) :=
    fun b hb => by
    have hgeom := geom_identity hu hs b
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun α _ => hAnn α)
      (fun α _ => hBnn α) (fun α _ => per_alpha_coupling hu hb α)
    rw [hAsum, hBsum] at hcs
    have heq : s * (∫ ξ, evenContraction u (ξ : 𝔼 6) * ⟪(ξ : 𝔼 6), b⟫ ∂σ) ^ 2
        = (∑ α, ∫ ξ, (oddPart u ξ α - firstHarmonic u ξ α)
            * (⟪(ξ : 𝔼 6), b⟫ * (evenPart u ξ α - sphereAverage u α)) ∂σ) ^ 2 := by
      rw [hsdef, show firstHarmonicMass u = (√(firstHarmonicMass u)) ^ 2 from
        (Real.sq_sqrt hs.le).symm, ← mul_pow, hgeom, neg_sq]
    rw [heq]; exact hcs
  -- `s ‖y‖² ≤ RHS`
  have hmain : s * ‖y‖ ^ 2
      ≤ (18 * degreeMass u 3
          + 44 * ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂σ) - degreeMass u 3))
        * (3 / 1400 * (8 * degreeMass u 2
          + 30 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂σ) - ‖sphereAverage u‖ ^ 2 - degreeMass u 2))) := by
    rcases eq_or_ne y 0 with hy0 | hy0
    · rw [hy0, norm_zero]
      have hAnn' : (0 : ℝ) ≤ 18 * degreeMass u 3
          + 44 * ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂σ) - degreeMass u 3) := by
        rw [← hAsum]; exact Finset.sum_nonneg fun α _ => hAnn α
      have hBnn' : (0 : ℝ) ≤ 3 / 1400 * (8 * degreeMass u 2
          + 30 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂σ) - ‖sphereAverage u‖ ^ 2 - degreeMass u 2)) := by
        rw [← hBsum]; exact Finset.sum_nonneg fun α _ => hBnn α
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      have hbnorm : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hyn]
      have hcy := hCauchy (‖y‖⁻¹ • y) hbnorm
      have hint : (∫ ξ, evenContraction u (ξ : 𝔼 6) * ⟪(ξ : 𝔼 6), ‖y‖⁻¹ • y⟫ ∂σ) = ‖y‖ := by
        rw [hyb (‖y‖⁻¹ • y), real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      rw [hint] at hcy
      exact hcy
  rw [hF, show s * (7 * ‖y‖ ^ 2) = 7 * (s * ‖y‖ ^ 2) from by ring]
  exact mul_le_mul_of_nonneg_left hmain (by norm_num)

end HarmonicMap
