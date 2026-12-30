module

public import HarmonicMap.SixSphere.SelfAxisSeries
public import HarmonicMap.SixSphere.SelfAxisProjection
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.Link.DegreeMass
import HarmonicMap.Sphere.QuadraticMoment
import HarmonicMap.Sphere.FirstMoment

/-!
# The directional Parseval identity for a scalar coordinate

In III.1.12 (AX) the energy of rotations is computed by degree. Equivalently
combine the Dirichlet energy of the product with the directional derivative
before summing. The two cross terms cancel in every positive degree.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem axis_scalar_step {w : 𝔼 6 → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (a : 𝔼 6) (l : ℕ) :
    let m := fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ) * w ξ
    let D := fun ξ : 𝔼 6 => fderiv ℝ (homExt w) ξ a
    let P := fun j => harmonicProj 6 j fun ξ => w ξ
    let L := fun j => ‖dirStep 6 j a (P (j + 1))‖ ^ 2
    let T := fun j => sphericalEigenvalue 6 j * harmonicComponentSq 6 j m
      - 6 * harmonicComponentSq 6 j m + harmonicComponentSq 6 j D
    T (l + 1) =
      (2 * (l : ℝ) + 7) * (l : ℝ) * ‖dirStep 6 (l + 1) a (P l)‖ ^ 2 +
        (2 * (l : ℝ) + 7) * ((l : ℝ) + 7) * L (l + 1) := by
  intro m D P L T
  have hw' := memLp_sphere_of_continuousOn_homExt 6 w hw.continuousOn
  have hmul (j : ℕ) : harmonicProj 6 j (fun ξ => m ξ) = dirStep 6 j a (hw'.toLp _) :=
    harmonicProj_of_ae_eq (sphereMul_toLp a hw').symm
  have he : harmonicProj 6 (l + 1) (fun ξ => m ξ) =
      dirStep 6 (l + 1) a (P l) + dirStep 6 (l + 1) a (P (l + 2)) := by
    rw [hmul]
    dsimp only [P]
    rw [harmonicProj_of_ae_eq hw'.coeFn_toLp.symm,
      harmonicProj_of_ae_eq hw'.coeFn_toLp.symm]
    exact dirStep_eq_neighbours l a (hw'.toLp _)
  unfold T
  rw [harmonicComponentSq_eq_normSq 6 _ m, harmonicComponentSq_eq_normSq 6 _ D, he,
    show harmonicProj 6 (l + 1) (fun ξ => D ξ) = _ from self_axis_projection hw a l]
  exact self_axis_squares l _ _

/-- The scalar series in (AX), with no division by a degree mass. -/
theorem self_axis_scalar {w : 𝔼 6 → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    {a : 𝔼 6} (ha : ‖a‖ = 1) :
    let m := fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ) * w ξ
    let D := fun ξ : 𝔼 6 => fderiv ℝ (homExt w) ξ a
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * harmonicComponentSq 6 (j + 1) w +
        (2 * j + 5) * (2 * j + 7) *
          ‖dirStep 6 j a (harmonicProj 6 (j + 1) fun ξ => w ξ)‖ ^ 2)
      ((∫ ξ, gradNormSq (homExt m) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * (∫ ξ, m ξ ^ 2 ∂(sphereMeasure (𝔼 6))) +
        (∫ ξ, D ξ ^ 2 ∂(sphereMeasure (𝔼 6)))) := by
  intro m D
  have hm : ContDiffOn ℝ ∞ (homExt m) {0}ᶜ :=
    (contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn).mul hw
  have hd : ContDiffOn ℝ ∞ (homExt D) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hw a)
  let N := fun j => harmonicComponentSq 6 j w
  let P := fun j => harmonicProj 6 j fun ξ => w ξ
  let L := fun j => ‖dirStep 6 j a (P (j + 1))‖ ^ 2
  let T := fun j => sphericalEigenvalue 6 j * harmonicComponentSq 6 j m
    - 6 * harmonicComponentSq 6 j m + harmonicComponentSq 6 j D
  have h := ((sphere_dirichlet_parseval 6 m hm).sub
    ((sphere_l2_parseval 6 m hm).mul_left 6)).add (sphere_l2_parseval 6 D hd)
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hw' := memLp_sphere_of_continuousOn_homExt 6 w hw.continuousOn
  have hmul (j : ℕ) : harmonicProj 6 j (fun ξ => m ξ) = dirStep 6 j a (hw'.toLp _) :=
    harmonicProj_of_ae_eq (sphereMul_toLp a hw').symm
  apply self_axis_series (T := T) (N := N) (L := L) h
    (fun j => harmonicComponentSq_nonneg 6 j _) (fun j => sq_nonneg _)
  · have hL : L 0 = harmonicComponentSq 6 0 m := by
      rw [harmonicComponentSq_eq_normSq, hmul, self_axis_constant ha]
      dsimp only [L, P]
      rw [harmonicProj_of_ae_eq hw'.coeFn_toLp.symm]
    unfold T
    rw [hL, harmonicComponentSq_zero hm, harmonicComponentSq_zero hd]
    dsimp only [D, m, sphericalEigenvalue]
    rw [sphere_integral_fderiv_homExt_apply hw]
    push_cast
    ring
  · have h₁ : T 1 = 7 * 7 * L 1 := by simpa using axis_scalar_step hw a 0
    norm_num at h₁
    exact h₁
  · intro j
    have hh := (sphereMul_eq_dirStep_add a (harmonicProj_mem 6 (j + 1) (fun ξ => w ξ))).2
    rw [ha, one_pow, one_mul] at hh
    have he : T (j + 2) = (2 * ((j + 1 : ℕ) : ℝ) + 7) * ((j + 1 : ℕ) : ℝ) *
        ‖dirStep 6 (j + 2) a (P (j + 1))‖ ^ 2 +
        (2 * ((j + 1 : ℕ) : ℝ) + 7) * (((j + 1 : ℕ) : ℝ) + 7) * L (j + 2) :=
      axis_scalar_step hw a (j + 1)
    dsimp only [P] at he
    dsimp only [N]
    change T _ = _ * (_ + _ * ‖dirStep 6 j a (P (j + 1))‖ ^ 2) + _ * L (j + 2)
    dsimp only [P]
    rw [harmonicComponentSq_eq_normSq]
    push_cast at he hh
    linear_combination he + ((j : ℝ) + 1) * hh

end HarmonicMap
