module

public import HarmonicMap.SixSphere.CouplingResidual
public import HarmonicMap.Sphere.RoundHarmonics

/-!
# The coupling estimate for one coordinate

`main.tex` lines 3307–3331. For a unit vector `b` the pairing of `(z_o - v)_α` with `⟨ξ, b⟩ (p -
ū)_α` is bounded with the ladder norms of the degrees two to four.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The odd residual `z_α - v_α` has vanishing first moments. -/
theorem oddResidual_moment_zero (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) (a : 𝔼 6) :
    ∫ ξ, (⟪(ξ : 𝔼 6), a⟫ : ℝ) • (oddPart u ξ α - firstHarmonic u ξ α)
      ∂(sphereMeasure (𝔼 6)) = 0 := by
  have hoddsmooth : ContDiffOn ℝ ∞ (homExt (oddPart u)) {0}ᶜ := by
    rw [show (homExt (oddPart u))
        = fun x => (1 / 2 : ℝ) • (homExt u x - homExt (fun ξ => u (-ξ)) x) from rfl]
    exact (hu.contDiffOn.sub (contDiffOn_homExt_comp_neg hu.contDiffOn)).const_smul (1 / 2 : ℝ)
  have hsa : sphereAverage (oddPart u) = 0 :=
    sphere_integral_eq_zero_of_odd' (f := oddPart u)
      (fun ξ => by simp only [oddPart, neg_neg]; module)
  have hvec := (firstHarmonic_residual_moments 6 (oddPart u) hoddsmooth).2 a
  rw [hsa, firstHarmonic_oddPart hu] at hvec
  simp only [sub_zero] at hvec
  have hcoeff : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), a⟫ : ℝ) • (oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcoeff.smul
      ((continuous_sphere_oddPart hu).sub
        ((firstHarmonic u).continuous.comp continuous_subtype_val)))
  have hcomp := (EuclideanSpace.proj α).integral_comp_comm hint
  rw [hvec] at hcomp
  simp only [map_zero] at hcomp
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [map_smul, map_sub, EuclideanSpace.coe_proj, smul_eq_mul]

/-- `L²` membership of the odd residual's `α`-coordinate. -/
theorem memLp_oddResidual (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α) 2
      (sphereMeasure (𝔼 6)) :=
  memLp_of_continuous_sphere
    (((EuclideanSpace.proj α).continuous.comp (continuous_sphere_oddPart hu)).sub
    ((EuclideanSpace.proj α).continuous.comp
      ((firstHarmonic u).continuous.comp continuous_subtype_val)))

/-- `L²` membership of the even residual's `α`-coordinate. -/
theorem memLp_evenResidual (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) α - sphereAverage u α) 2
      (sphereMeasure (𝔼 6)) :=
  memLp_of_continuous_sphere
    (((EuclideanSpace.proj α).continuous.comp (continuous_sphere_evenPart hu)).sub continuous_const)

/-- The `L²` class of the odd residual is orthogonal to the degree-one harmonics. -/
theorem oddResidual_toLp_perp (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ∀ φ ∈ sphericalHarmonic 6 1, ⟪φ, (memLp_oddResidual hu α).toLp _⟫ = (0 : ℝ) :=
  inner_toLp_eq_zero_of_one (g := fun ξ => oddPart u ξ α - firstHarmonic u ξ α)
    (memLp_oddResidual hu α) (fun a => oddResidual_moment_zero hu α a)

/-- The squared norm of the degree-`j` star-projection is `harmonicComponentSq`. -/
theorem norm_sq_starProjection_harmonic {g : 𝔼 6 → ℝ}
    (hg : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6)) 2 (sphereMeasure (𝔼 6))) (j : ℕ) :
    ‖(sphericalHarmonic 6 j).starProjection (hg.toLp _)‖ ^ 2 = harmonicComponentSq 6 j g := by
  rw [Submodule.starProjection_apply]
  exact norm_sq_proj_toLp hg j

/-- The coupling estimate for one target coordinate: the squared cross pairing against the ladder is
controlled by the degree-three tail of the odd residual and the degree-two tail of the even
residual (`main.tex` lines 3319–3326). -/
theorem per_alpha_coupling (hu : IsSmoothLink 6 k u) {b : 𝔼 6} (hb : ‖b‖ = 1) (α : Fin (k + 1)) :
    (∫ ξ, (oddPart u ξ α - firstHarmonic u ξ α)
        * (⟪(ξ : 𝔼 6), b⟫ * (evenPart u ξ α - sphereAverage u α)) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (18 * harmonicComponentSq 6 3 (fun ξ => u ξ α)
          + 44 * ((∫ ξ, ‖oddPart u ξ α - firstHarmonic u ξ α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
            - harmonicComponentSq 6 3 (fun ξ => u ξ α)))
        * (3 / 1400 * (8 * harmonicComponentSq 6 2 (fun ξ => u ξ α)
          + 30 * ((∫ ξ, ‖evenPart u ξ α - sphereAverage u α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
            - harmonicComponentSq 6 2 (fun ξ => u ξ α)))) := by
  have hcoup := HarmonicLadder.coupling_le (sphere_harmonicLadder hb)
    (P := (memLp_evenResidual hu α).toLp _) (oddResidual_toLp_perp hu α)
  simp only [norm_sq_starProjection_harmonic (g := fun ξ => oddPart u ξ α - firstHarmonic u ξ α)
      (memLp_oddResidual hu α) 3,
    norm_sq_starProjection_harmonic (g := fun ξ => evenPart u ξ α - sphereAverage u α)
      (memLp_evenResidual hu α) 2,
    norm_sq_toLp_eq_integral (memLp_oddResidual hu α),
    norm_sq_toLp_eq_integral (memLp_evenResidual hu α),
    harmonicComponentSq_oddResidual hu α, harmonicComponentSq_evenResidual hu α] at hcoup
  rw [inner_eq_integral_of_aeeq _ _ (memLp_oddResidual hu α).coeFn_toLp
    (sphereMul_toLp (g := fun ξ => evenPart u ξ α - sphereAverage u α) b
      (memLp_evenResidual hu α))] at hcoup
  exact hcoup

end HarmonicMap
