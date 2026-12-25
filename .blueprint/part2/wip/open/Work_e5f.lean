module

public import P2.Work_e5e

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- A coordinate of the exterior product is continuous in its arguments. -/
theorem continuous_bivector_coord {k : ℕ} {X : Type*} [TopologicalSpace X] {a b : X → 𝔼 k}
    (ha : Continuous a) (hb : Continuous b) (p : Fin (k + 1) × Fin (k + 1)) :
    Continuous fun ξ => bivector (a ξ) (b ξ) p := by
  have he : (fun ξ => bivector (a ξ) (b ξ) p)
      = fun ξ => (a ξ p.1 * b ξ p.2 - a ξ p.2 * b ξ p.1) / √2 := by
    funext ξ; rw [bivector_apply]
  rw [he]
  have h1 : Continuous fun ξ => a ξ p.1 := (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp ha
  have h2 : Continuous fun ξ => a ξ p.2 := (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp ha
  have h3 : Continuous fun ξ => b ξ p.1 := (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp hb
  have h4 : Continuous fun ξ => b ξ p.2 := (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp hb
  exact (((h1.mul h4).sub (h2.mul h3)).div_const _)

/-- Continuity of the field `ξ ↦ conformalField g e ξ` on the sphere. -/
theorem continuous_conformalField_sphere {k : ℕ} {g : (𝔼 6) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (e : 𝔼 6) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => conformalField (fun ζ => g ζ) e ξ :=
  (contDiffOn_conformalField hg e).continuousOn.comp_continuous continuous_subtype_val
    fun ξ => ne_zero_of_mem_unit_sphere ξ

/-- Continuity of a coordinate of a test gradient on the sphere. -/
theorem continuous_fderiv_homExt_single {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (i : Fin 7) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      fderiv ℝ (homExt y) (ξ : 𝔼 6) (EuclideanSpace.single i 1) :=
  ((hy.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
      (by exact_mod_cast le_top)).clm_apply continuousOn_const).comp_continuous
    continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ

/-- Integrability of a bracket integrand of E5. -/
theorem integrable_bivector_dsum {k : ℕ} {a : (𝔼 6) → 𝔼 k}
    (ha : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => a ξ) {g : (𝔼 6) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (α β : Fin (k + 1)) {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, bivector (a ξ) (conformalField (fun ζ => g ζ) (EuclideanSpace.single i 1) ξ) (α, β)
        * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _ (continuous_finsetSum _ fun i _ =>
    (continuous_bivector_coord ha (continuous_conformalField_sphere hg _) (α, β)).mul
      (continuous_fderiv_homExt_single hy i))

end HarmonicMap
