module

public import HarmonicMap.Link.Array
import HarmonicMap.SixSphere.CurrentBrackets
import HarmonicMap.Sphere.FirstMoment

/-!
# Integral cancellation for a target rotation

III.2A.2, `main.tex` lines 10572–10599. Combine Green's identity on a
linear function, co-closedness of the current and the height divergence
formula. All integrands here extend smoothly across the poles.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem target_wedge_integrable {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (b : 𝔼) {V : 𝔼 → 𝔼} (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) :
    Integrable (fun ξ : 𝕊 => wedgePairing u (fun _ => b) V ξ) μ := by
  have cu : Continuous (fun ξ : 𝕊 => u ξ) := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cd {f : 𝔼 → 𝔼} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (v : 𝔼) :
      Continuous (fun ξ : 𝕊 => conformalField f v ξ) :=
    (contDiffOn_conformalField hf v).continuousOn.comp_continuous continuous_subtype_val
      fun ξ => ne_zero_of_mem_unit_sphere ξ
  refine integrable_sphere_of_continuous 6 _ ?_
  unfold wedgePairing
  exact continuous_finsetSum _ fun i _ =>
    ((cu.inner continuous_const).mul ((cd hu.contDiffOn _).inner (cd hV _))).sub
      ((cu.inner (cd hV _)).mul ((cd hu.contDiffOn _).inner continuous_const))

/-- Cancellation before inserting the target rotation profile. -/
theorem self_target_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    {W V : 𝔼 → 𝔼} {g : 𝔼 → ℝ} (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ)
    (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    (∫ ξ : 𝕊, gradInner (homExt T) (homExt W) ξ - 6 * ⟪T ξ, W ξ⟫ -
        wedgePairing u (fun _ => b) V ξ +
        (fderiv ℝ (homExt g) ξ a - 6 * (⟪(ξ : 𝔼), a⟫ * g ξ)) ∂μ) = 0 := by
  have hT := contDiffOn_homExt_clm (d := 6) T
  have hi := sphere_green_identity 6 T W hT hW
  have hΔ (ξ : 𝕊) : ⟪Δ (homExt T) ξ, W ξ⟫ = -(6 * ⟪T ξ, W ξ⟫) := by
    rw [laplacian_homExt_linear T ξ ξ.property, real_inner_smul_left]
    norm_num
  simp only [hΔ, integral_neg, neg_neg, integral_const_mul] at hi
  have hj := integral_wedgePairing_comm hu hharm (f := fun _ => b) contDiffOn_const hV
  have hj' (ξ : 𝕊) : wedgePairing u V (fun _ => b) ξ = 0 := by
    simp [wedgePairing, conformalField_const]
  simp only [hj', integral_zero] at hj
  have hk := sphere_integral_fderiv_homExt_apply hg a
  have i₁ : Integrable (fun ξ : 𝕊 => gradInner (homExt T) (homExt W) ξ) μ :=
    integrable_sphere_of_continuousOn 6 _
      (continuousOn_gradInner hT hW isOpen_compl_singleton)
  have i₂ : Integrable (fun ξ : 𝕊 => ⟪T ξ, W ξ⟫) μ :=
    integrable_sphere_of_continuous 6 _ ((T.continuous.comp continuous_subtype_val).inner
      (continuous_sphere_restrict hW.continuousOn))
  have i₃ := target_wedge_integrable hu b hV
  have i₄ : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a) μ :=
    integrable_sphere_of_continuousOn 6 _
      ((hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
        continuousOn_const)
  have i₅ : Integrable (fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ * g ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_subtype_val.inner continuous_const).mul
      (continuous_sphere_restrict hg.continuousOn))
  have iχ : Integrable (fun ξ : 𝕊 => gradInner (homExt T) (homExt W) ξ - 6 * ⟪T ξ, W ξ⟫) μ :=
    i₁.sub (i₂.const_mul 6)
  have iχ' : Integrable (fun ξ : 𝕊 => gradInner (homExt T) (homExt W) ξ - 6 * ⟪T ξ, W ξ⟫ -
      wedgePairing u (fun _ => b) V ξ) μ := iχ.sub i₃
  have iD : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a - 6 * (⟪(ξ : 𝔼), a⟫ * g ξ)) μ :=
    i₄.sub (i₅.const_mul 6)
  rw [integral_add iχ' iD, integral_sub iχ i₃, integral_sub i₁ (i₂.const_mul 6),
    integral_sub i₄ (i₅.const_mul 6), integral_const_mul, integral_const_mul, hi, hj, hk]
  norm_num

end HarmonicMap
