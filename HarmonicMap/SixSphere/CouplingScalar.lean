module

public import HarmonicMap.SixSphere.DegreeSums
public import HarmonicMap.SixSphere.AngularLength
public import HarmonicMap.Analysis.LadderNorms
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Analysis.L2Parseval

/-!
# Coordinates of the even and the odd part

`main.tex` lines 3307–3331. Smoothness and `L²` membership of the coordinates of `p` and `z_o`, and
the degree-one mass of a scalar function.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The degree-one mass of a continuous scalar field is `7 ‖∫ g ξ • ξ‖²`. -/
theorem firstHarmonicMass_scalar {g : 𝔼 6 → ℝ}
    (hg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6)) :
    firstHarmonicMass g = 7 * ‖∫ ξ, g ξ • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6))‖ ^ 2 := by
  set y := ∫ ξ, g (ξ : 𝔼 6) • (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) with hy
  have igη : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6) • (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hg.smul continuous_subtype_val)
  have hfh : ∀ ξ : sphere (0 : 𝔼 6) 1, firstHarmonic g (ξ : 𝔼 6) = 7 * ⟪(ξ : 𝔼 6), y⟫ := fun ξ => by
    have hval : ∫ η, (⟪(η : 𝔼 6), (ξ : 𝔼 6)⟫ : ℝ) • g (η : 𝔼 6) ∂(sphereMeasure (𝔼 6))
        = ⟪(ξ : 𝔼 6), y⟫ := by
      rw [hy, ← integral_inner igη (ξ : 𝔼 6)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only
      rw [real_inner_smul_right, smul_eq_mul, real_inner_comm (η : 𝔼 6) (ξ : 𝔼 6)]; ring
    rw [firstHarmonic_apply g hg (ξ : 𝔼 6), finrank_euclideanSpace_fin, hval]
    push_cast; ring
  have hfhm : firstHarmonicMass g
      = ∫ ξ, ‖firstHarmonic g (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := rfl
  rw [hfhm]
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖firstHarmonic g (ξ : 𝔼 6)‖ ^ 2
      = 49 * (⟪(ξ : 𝔼 6), y⟫ * ⟪(ξ : 𝔼 6), y⟫) := fun ξ => by
    rw [hfh ξ, Real.norm_eq_abs, sq_abs]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    sphere_inner_moment 6 y y, real_inner_self_eq_norm_sq]
  ring

/-- A continuous scalar field on the sphere is in `L²`. -/
theorem memLp_sphere_cont {F : sphere (0 : 𝔼 6) 1 → ℝ} (hF : Continuous F) :
    MemLp F 2 (sphereMeasure (𝔼 6)) := by
  have : CompactSpace (sphere (0 : 𝔼 6) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The degree-0 extension of the even part's `α`-coordinate is smooth off the origin. -/
theorem contDiffOn_homExt_evenPart_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt (fun ξ => evenPart u ξ α)) {0}ᶜ := by
  have heq : (fun ξ : 𝔼 6 => evenPart u ξ α) = fun ξ => 1 / 2 * (u ξ α + u (-ξ) α) := by
    funext ξ; simp only [evenPart, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [heq, show (homExt fun ξ : 𝔼 6 => 1 / 2 * (u ξ α + u (-ξ) α))
      = fun x => 1 / 2 * (homExt (fun ξ => u ξ α) x + homExt (fun ξ => u (-ξ) α) x) from rfl]
  exact contDiffOn_const.mul ((contDiffOn_homExt_coord hu α).add
    (contDiffOn_homExt_comp_neg (contDiffOn_homExt_coord hu α)))

/-- The degree-0 extension of the odd part's `α`-coordinate is smooth off the origin. -/
theorem contDiffOn_homExt_oddPart_coord (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt (fun ξ => oddPart u ξ α)) {0}ᶜ := by
  have heq : (fun ξ : 𝔼 6 => oddPart u ξ α) = fun ξ => 1 / 2 * (u ξ α - u (-ξ) α) := by
    funext ξ; simp only [oddPart, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [heq, show (homExt fun ξ : 𝔼 6 => 1 / 2 * (u ξ α - u (-ξ) α))
      = fun x => 1 / 2 * (homExt (fun ξ => u ξ α) x - homExt (fun ξ => u (-ξ) α) x) from rfl]
  exact contDiffOn_const.mul ((contDiffOn_homExt_coord hu α).sub
    (contDiffOn_homExt_comp_neg (contDiffOn_homExt_coord hu α)))

end HarmonicMap
