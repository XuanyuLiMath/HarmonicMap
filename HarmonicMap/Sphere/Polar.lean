module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Port.Polar
public import HarmonicMap.Defs.Sphere

/-!
# Radial × angular splitting in polar coordinates

For a radial cutoff `η(‖x‖)` supported away from the origin and a density `H` that is homogeneous
of degree `-2` off the origin, `∫_{ℝ^{d+1}} η(‖x‖) H(x) dx` factors as
`(∫_0^∞ r^d r⁻² η(r) dr) · ∫_{S^d} H` (raw surface measure `volume.toSphere`). This is the
mechanism of `main.tex` `pr:link` (separation of variables), shared by the sphere Green identity
and the second-variation computation. Stated for general `d`.
-/

open MeasureTheory Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Polar splitting of `∫ η(‖x‖) H(x)` for `H` homogeneous of degree `-2` off the origin. -/
theorem integral_radial_smul_homogeneousNegTwo {d : ℕ}
    (H : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (η : ℝ → ℝ)
    (hH : ContinuousOn H {0}ᶜ)
    (hHom : ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 →
      H (r • x) = (r ^ 2)⁻¹ * H x)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : tsupport η ⊆ Set.Ioi 0) :
    ∫ x, η ‖x‖ * H x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r)
        * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, H u
            ∂((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) := by
  -- `η ∘ ‖·‖` has compact support: it vanishes outside a ball of radius bounding `tsupport η`.
  have hcs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (d + 1)) => η ‖x‖) := by
    obtain ⟨R, hR⟩ := hηc.isCompact.bddAbove
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R) ?_
    intro x hx
    refine image_eq_zero_of_notMem_tsupport (f := η) ?_
    intro hmem
    exact hx (by simp only [Metric.mem_closedBall, dist_zero_right]; exact hR hmem)
  -- hence so does `η ‖·‖ * H`.
  have hcsf : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (d + 1)) => η ‖x‖ * H x) :=
    HasCompactSupport.mono' hcs (fun _ hx => subset_tsupport _ (left_ne_zero_of_mul hx))
  -- `η ‖·‖ * H` is continuous: both factors are on `{0}ᶜ`, and the cutoff kills a ball at `0`.
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) => η ‖x‖ * H x) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine Filter.EventuallyEq.continuousAt (y := (0 : ℝ)) ?_
      have hopen : IsOpen
          ((fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖) ⁻¹' (tsupport η)ᶜ) :=
        (isOpen_compl_iff.mpr (isClosed_tsupport η)).preimage continuous_norm
      have hmem0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
          (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖) ⁻¹' (tsupport η)ᶜ := by
        have h0 : (0 : ℝ) ∉ tsupport η := fun hc => lt_irrefl (0 : ℝ) (hη0 hc)
        simpa [Set.mem_preimage, Set.mem_compl_iff, norm_zero] using h0
      filter_upwards [hopen.mem_nhds hmem0] with y hy
      have hynt : ‖y‖ ∉ tsupport η := hy
      rw [image_eq_zero_of_notMem_tsupport hynt, zero_mul]
    · have h1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => η ‖x‖) x :=
        (hη.continuous.comp continuous_norm).continuousAt
      have h2 : ContinuousAt H x := hH.continuousAt (isOpen_compl_singleton.mem_nhds hx)
      exact h1.mul h2
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => η ‖x‖ * H x)
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hcont.integrable_of_hasCompactSupport hcsf
  -- The radial exponent `finrank - 1` produced by `integral_polar` is `d`.
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  -- On each ray `r ↦ r • u` (`u ∈ S^d`), the radial integral is the radial weight times `H u`.
  have key : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (∫ r : Set.Ioi (0 : ℝ),
          η ‖(r : ℝ) • (u : EuclideanSpace ℝ (Fin (d + 1)))‖
            * H ((r : ℝ) • (u : EuclideanSpace ℝ (Fin (d + 1))))
          ∂Measure.volumeIoiPow d)
        = (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r)
            * H (u : EuclideanSpace ℝ (Fin (d + 1))) := by
    intro u
    have hu : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hune : (u : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
      intro h; rw [h, norm_zero] at hu; exact one_ne_zero hu.symm
    calc (∫ r : Set.Ioi (0 : ℝ),
            η ‖(r : ℝ) • (u : EuclideanSpace ℝ (Fin (d + 1)))‖
              * H ((r : ℝ) • (u : EuclideanSpace ℝ (Fin (d + 1))))
            ∂Measure.volumeIoiPow d)
        = ∫ r : Set.Ioi (0 : ℝ),
            η (r : ℝ) * ((r : ℝ) ^ 2)⁻¹ * H (u : EuclideanSpace ℝ (Fin (d + 1)))
            ∂Measure.volumeIoiPow d := by
          apply integral_congr_ae
          filter_upwards with r
          rw [norm_smul, Real.norm_of_nonneg r.2.le, hu, mul_one,
            hHom (r : ℝ) r.2 (u : EuclideanSpace ℝ (Fin (d + 1))) hune]
          ring
      _ = (∫ r : Set.Ioi (0 : ℝ), η (r : ℝ) * ((r : ℝ) ^ 2)⁻¹ ∂Measure.volumeIoiPow d)
            * H (u : EuclideanSpace ℝ (Fin (d + 1))) := integral_mul_const _ _
      _ = (∫ r in Set.Ioi (0 : ℝ), r ^ d • (η r * (r ^ 2)⁻¹))
            * H (u : EuclideanSpace ℝ (Fin (d + 1))) := by
          congr 1
          exact integral_ioiPow d (fun t => η t * (t ^ 2)⁻¹)
      _ = (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r)
            * H (u : EuclideanSpace ℝ (Fin (d + 1))) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
          simp only [smul_eq_mul]; ring
  -- Polar coordinates, then the radial evaluation, then pull the radial constant out.
  rw [integral_polar (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (fun x => η ‖x‖ * H x) hInt, hfr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  exact key u

/-- A smooth radial cutoff supported in `(0, ∞)` with positive weight `∫ r^d r⁻² η(r) dr`. -/
theorem exists_radial_cutoff_pos (d : ℕ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Set.Ioi 0 ∧
      0 < ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r := by
  -- A smooth bump centered at `3/2` with inner radius `1/4` and outer radius `1/2`:
  -- supported in `closedBall (3/2) (1/2) = [1, 2]` and equal to `1` on `[5/4, 7/4]`.
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hrIn : f.rIn = 1 / 4 := rfl
  have hrOut : f.rOut = 1 / 2 := rfl
  -- The support of the cutoff stays away from the origin.
  have hsupp : tsupport (f : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    rw [f.tsupport_eq, hrOut, Real.closedBall_eq_Icc]
    intro r hr
    rw [Set.mem_Icc] at hr
    rw [Set.mem_Ioi]
    linarith [hr.1]
  refine ⟨(f : ℝ → ℝ), f.contDiff, f.hasCompactSupport, hsupp, ?_⟩
  -- The radial integrand is continuous: the cutoff kills the `r⁻²` singularity at `0`.
  have hcont : Continuous fun r : ℝ => r ^ d * (r ^ 2)⁻¹ * (f : ℝ → ℝ) r := by
    rw [continuous_iff_continuousAt]
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · refine Filter.EventuallyEq.continuousAt (y := (0 : ℝ)) ?_
      have h0 : (0 : ℝ) ∉ tsupport (f : ℝ → ℝ) := fun hc => by
        have := hsupp hc; rw [Set.mem_Ioi] at this; exact lt_irrefl 0 this
      filter_upwards [(isClosed_tsupport (f : ℝ → ℝ)).isOpen_compl.mem_nhds h0] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    · have h1 : ContinuousAt (fun r : ℝ => r ^ d * (r ^ 2)⁻¹) r :=
        (continuous_pow d).continuousAt.mul
          ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hr))
      exact h1.mul f.continuous.continuousAt
  -- Hence it has compact support (inside that of the cutoff) and is integrable on `(0, ∞)`.
  have hcsF : HasCompactSupport fun r : ℝ => r ^ d * (r ^ 2)⁻¹ * (f : ℝ → ℝ) r :=
    HasCompactSupport.mono' f.hasCompactSupport
      (fun _ hr => subset_tsupport _ (right_ne_zero_of_mul hr))
  have hint : IntegrableOn (fun r : ℝ => r ^ d * (r ^ 2)⁻¹ * (f : ℝ → ℝ) r)
      (Set.Ioi (0 : ℝ)) volume :=
    (hcont.integrable_of_hasCompactSupport hcsF).integrableOn
  -- The integrand is nonnegative on `(0, ∞)`.
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun r : ℝ => r ^ d * (r ^ 2)⁻¹ * (f : ℝ → ℝ) r := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun r hr => ?_)
    rw [Set.mem_Ioi] at hr
    exact mul_nonneg (mul_nonneg (pow_nonneg hr.le d) (inv_nonneg.mpr (sq_nonneg r))) f.nonneg
  -- Positivity: the integrand is strictly positive on the inner ball `[5/4, 7/4]`.
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hint).mpr ?_
  have hsub : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆
      Function.support (fun r : ℝ => r ^ d * (r ^ 2)⁻¹ * (f : ℝ → ℝ) r) ∩ Set.Ioi 0 := by
    intro r hr
    rw [Set.mem_Icc] at hr
    have hrpos : (0 : ℝ) < r := by linarith [hr.1]
    have hfr : (f : ℝ → ℝ) r = 1 := by
      apply f.one_of_mem_closedBall
      rw [hrIn, Real.closedBall_eq_Icc, Set.mem_Icc]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨?_, hrpos⟩
    change r ^ d * (r ^ 2)⁻¹ * (f : ℝ → ℝ) r ≠ 0
    rw [hfr, mul_one]
    exact (mul_pos (pow_pos hrpos d) (inv_pos.mpr (pow_pos hrpos 2))).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Icc, ENNReal.ofReal_pos]
  norm_num

/-- General radial × angular splitting: if `f (r • u) = ρ r * a u` on rays, then
`∫ f = (∫_0^∞ r^(dim E - 1) ρ(r) dr) · ∫_{S} a d(volume.toSphere)`. -/
theorem integral_radialAngular_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] (ρ : ℝ → ℝ) (a f : E → ℝ)
    (hf : Integrable f (volume : Measure E))
    (hsep : ∀ r : ℝ, 0 < r → ∀ u ∈ sphere (0 : E) 1, f (r • u) = ρ r * a u) :
    ∫ x, f x ∂(volume : Measure E)
      = (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * ρ r)
        * ∫ u : sphere (0 : E) 1, a (u : E) ∂(volume : Measure E).toSphere := by
  -- Polar coordinates: split `∫ f` into a sphere integral of radial integrals.
  rw [integral_polar (volume : Measure E) f hf]
  -- On each ray, `f (r • u) = ρ r * a u`; integrate out the radial factor.
  have key : ∀ u : sphere (0 : E) 1,
      (∫ r : Set.Ioi (0 : ℝ), f (r.1 • (u : E))
          ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1))
        = (∫ r in Set.Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * ρ r) * a (u : E) := by
    intro u
    rw [integral_congr_ae (Filter.Eventually.of_forall
        (fun r : Set.Ioi (0 : ℝ) => hsep r.1 r.2 (u : E) u.2)),
      integral_mul_const, integral_ioiPow (Module.finrank ℝ E - 1) ρ]
    simp only [smul_eq_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_const_mul]

end HarmonicMap
