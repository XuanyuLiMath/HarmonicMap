module

public import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.Green
import HarmonicMap.Sphere.RoundHarmonics
import HarmonicMap.Calculus.GradInner
import HarmonicMap.Calculus.LinearHomExt

/-!
# Subtracting the angular position field in (Cyl)

III.2A.2, `main.tex` lines 10548–10563. Green's identity on the
five-sphere makes the shifted gradient pairing vanish against every
linear field. Apply this to both terms introduced by the displacement.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem cylinder_linear_pair (L : 𝔽 →L[ℝ] 𝔼) {V : 𝔽 → 𝔼}
    (hv : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) :
    let J := fun η : 𝕋 => gradInner (homExt L) (homExt V) η - 5 * ⟪L η, V η⟫
    Integrable J σ ∧ (∫ η, J η ∂σ) = 0 := by
  intro J
  have hL := contDiffOn_homExt_clm (d := 5) L
  have hi : Integrable (fun η : 𝕋 => gradInner (homExt L) (homExt V) η) σ :=
    integrable_sphere_of_continuousOn 5 _ (continuousOn_gradInner hL hv isOpen_compl_singleton)
  have hj : Integrable (fun η : 𝕋 => 5 * ⟪L η, V η⟫) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.mul
      ((L.continuous.comp continuous_subtype_val).inner
        (continuous_sphere_restrict hv.continuousOn)))
  refine ⟨hi.sub hj, ?_⟩
  unfold J
  rw [integral_sub hi hj, sphere_green_identity 5 L V hL hv, sub_eq_zero, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [laplacian_homExt_linear L η η.2, real_inner_smul_left, finrank_euclideanSpace_fin]
  norm_num

/-- The angular shifted energy of the displacement equals that of the unit field. -/
theorem self_cylinder_shift (L : 𝔽 →L[ℝ] 𝔼) {U : 𝔽 → 𝔼}
    (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) (hn : ∀ η ∈ sphere (0 : 𝔽) 1, ‖U η‖ = 1) :
    let X := fun η => U η - L η
    (∫ η, gradNormSq (homExt X) η - 5 * ‖X η‖ ^ 2 ∂σ) =
      ∫ η, gradNormSq (homExt U) η - 5 ∂σ := by
  intro X
  let J := fun (V : 𝔽 → 𝔼) (η : 𝕋) =>
    gradInner (homExt L) (homExt V) η - 5 * ⟪L η, V η⟫
  let A := fun η : 𝕋 => gradNormSq (homExt U) η - 5
  have hL := contDiffOn_homExt_clm (d := 5) L
  obtain ⟨iL, eL⟩ : Integrable (J L) σ ∧ (∫ η, J L η ∂σ) = 0 := cylinder_linear_pair L hL
  obtain ⟨iU, eU⟩ : Integrable (J U) σ ∧ (∫ η, J U η ∂σ) = 0 := cylinder_linear_pair L hu
  have iA : Integrable A σ := by
    have hi := integrable_sphere_of_continuousOn 5 _
      (continuousOn_gradInner hu hu isOpen_compl_singleton)
    simp only [gradInner_self] at hi
    exact hi.sub (integrable_const _)
  have hX (η : 𝕋) : gradNormSq (homExt X) η - 5 * ‖X η‖ ^ 2 =
      A η + (J L η - 2 * J U η) := by
    have hd {V : 𝔽 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) :
        DifferentiableAt ℝ (homExt V) η :=
      (hv.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere η))
    have hs : gradNormSq (homExt X) η = gradNormSq (homExt U) η -
        2 * gradInner (homExt U) (homExt L) η + gradNormSq (homExt L) η :=
      gradNormSq_sub (homExt U) (homExt L) η (hd hu) (hd hL)
    rw [hs, gradInner_comm (homExt U) (homExt L)]
    unfold X A J
    rw [norm_sub_sq_real, hn η η.2, real_inner_comm (L η) (U η),
      gradInner_self, real_inner_self_eq_norm_sq]
    ring
  have iD : Integrable (fun η => J L η - 2 * J U η) σ := iL.sub (iU.const_mul _)
  simp_rw [hX]
  rw [integral_add iA iD, integral_sub iL (iU.const_mul _), integral_const_mul,
    eL, eU, mul_zero, sub_zero, add_zero]

end HarmonicMap
