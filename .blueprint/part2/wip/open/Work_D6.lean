module

public import P2.MeanOfHeight

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

private theorem crcW {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set (𝔼 6))) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g ξ :=
  hg.continuousOn.comp_continuous continuous_subtype_val
    fun ξ => Set.mem_compl_singleton_iff.mpr (ne_of_mem_sphere ξ.2 one_ne_zero)

/-- D6a: the low (mean + degree-two) part of a residual pairing is cubic-bounded. -/
theorem residual_low_pairing_sq_le {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
    (hs : QuadraticSplit y β T h) (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set (𝔼 6))) (c : 𝔼 k)
    (v : 𝔼 6) :
    (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) * (6 * ⟪(ξ : 𝔼 6), v⟫ * ⟪c, linkResidual u ξ⟫
        - 2 * fderiv ℝ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ξ v)
        ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 100 / 18 * (8 * residualMass u c + residualExcess u c)
        * ((‖v‖ ^ 2 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) + 4 / 81 * ‖T v‖ ^ 2)
          / 11) := by
  have hρ : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_inner_linkResidual hu c
  have hψ : ContDiffOn ℝ ∞ (homExt fun ζ => (β + ⟪ζ, T ζ⟫ : ℝ)) ({0}ᶜ : Set (𝔼 6)) :=
    contDiffOn_homExt_of_contDiffOn (contDiff_const.add (contDiff_id.inner ℝ T.contDiff)).contDiffOn
  have hmom := inner_linkResidual_moments (d := 6) hu c
  -- derivative of the shifted quadratic
  have hψder : ∀ ξ : sphere (0 : 𝔼 6) 1,
      fderiv ℝ (homExt fun ζ => (β + ⟪ζ, T ζ⟫ : ℝ)) (ξ : 𝔼 6) v
        = 2 * ⟪(ξ : 𝔼 6), T v⟫ - 2 * ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫ := fun ξ => by
    have hfd : HasFDerivAt (homExt fun ζ => (β + ⟪ζ, T ζ⟫ : ℝ))
        (fderiv ℝ (homExt fun ζ => (⟪ζ, T ζ⟫ : ℝ)) (ξ : 𝔼 6)) (ξ : 𝔼 6) :=
      ((hasFDerivAt_homExt_sphere (contDiffOn_homExt_quadratic T) ξ.2).const_add β).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp only [homExt])
    rw [hfd.fderiv, fderiv_homExt_quadratic hs.symm ξ.2 v]
  -- the commutator reduces to the cubic integral
  have hcomm := integral_mul_commutator hρ hψ v
  have hRHS : (∫ ξ, (⟪c, linkResidual u ξ⟫ : ℝ)
      * (2 * fderiv ℝ (homExt fun ζ => (β + ⟪ζ, T ζ⟫ : ℝ)) ξ v
        - 6 * ⟪(ξ : 𝔼 6), v⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
      = -10 * ∫ ξ, (⟪c, linkResidual u ξ⟫ : ℝ) * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)
          ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_const_mul]
    have cρ := crcW hρ
    have cTv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T v⟫ : ℝ) :=
      continuous_subtype_val.inner continuous_const
    have cv : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
      continuous_subtype_val.inner continuous_const
    have cTq : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) :=
      continuous_sphere_restrict (contDiffOn_homExt_quadratic T).continuousOn
    -- split the integrand and use vanishing of the linear moments
    have hTv : (∫ ξ, (⟪c, linkResidual u ξ⟫ : ℝ) * ⟪(ξ : 𝔼 6), T v⟫ ∂(sphereMeasure (𝔼 6))) = 0 := by
      have := (hmom.2 (T v))
      rw [← this]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [smul_eq_mul]; ring
    have hvv : (∫ ξ, (⟪c, linkResidual u ξ⟫ : ℝ) * ⟪(ξ : 𝔼 6), v⟫ ∂(sphereMeasure (𝔼 6))) = 0 := by
      have := (hmom.2 v)
      rw [← this]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [smul_eq_mul]; ring
    have iTv : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪c, linkResidual u ξ⟫ : ℝ) * ⟪(ξ : 𝔼 6), T v⟫) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cρ.mul cTv)
    have ivβ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪c, linkResidual u ξ⟫ : ℝ) * ⟪(ξ : 𝔼 6), v⟫) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cρ.mul cv)
    have icub : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪c, linkResidual u ξ⟫ : ℝ) * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cρ.mul (cv.mul cTq))
    have hsplit : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (⟪c, linkResidual u ξ⟫ : ℝ)
          * (2 * fderiv ℝ (homExt fun ζ => (β + ⟪ζ, T ζ⟫ : ℝ)) (ξ : 𝔼 6) v
            - 6 * ⟪(ξ : 𝔼 6), v⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
        = 4 * ((⟪c, linkResidual u ξ⟫ : ℝ) * ⟪(ξ : 𝔼 6), T v⟫)
          - 6 * β * ((⟪c, linkResidual u ξ⟫ : ℝ) * ⟪(ξ : 𝔼 6), v⟫)
          + -10 * ((⟪c, linkResidual u ξ⟫ : ℝ) * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)) := fun ξ => by
      rw [hψder ξ]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
      integral_add (((iTv.const_mul 4).sub (ivβ.const_mul (6 * β)))) (icub.const_mul (-10)),
      integral_sub (iTv.const_mul 4) (ivβ.const_mul (6 * β)),
      integral_const_mul, integral_const_mul, integral_const_mul, hTv, hvv]
    ring
  rw [hcomm, hRHS, mul_pow]
  have hB8 := hs.sq_integral_cubic_le hρ hmom.2 v
  have hD5 := residual_component_three_le hu c
  have hnn : (0 : ℝ) ≤ (‖v‖ ^ 2 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      + 4 / 81 * ‖T v‖ ^ 2) / 11 := by positivity
  nlinarith [hB8, hD5, hnn, harmonicComponentSq_nonneg 6 3
    (fun ζ => (⟪c, linkResidual u ζ⟫ : ℝ)), sq_nonneg
    (∫ ξ, (⟪c, linkResidual u ξ⟫ : ℝ) * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)
      ∂(sphereMeasure (𝔼 6)))]

end HarmonicMap
