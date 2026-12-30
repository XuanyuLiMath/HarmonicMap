module

public import HarmonicMap.SixSphere.SelfStrongProduct
public import HarmonicMap.SixSphere.SelfTrialLaplacian
import HarmonicMap.Calculus.Continuity
import HarmonicMap.Sphere.Green
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Two projection identities for the strong correction

III.2B.1, `main.tex` lines 10943–10988. Apply Green's identity to
the trial field and the height times the link. This computes the
full projection pairing and its seventh-column part with one formula.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two choices of (p,n) in the projection identities are (6,10) and (1,2). -/
theorem self_strong_green {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a c : 𝔼) (ha : ‖a‖ = 1) (hc : ⟪a, c⟫ = (0 : ℝ))
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (b₀ p n : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, T c⟫ : ℝ)
    let D := fun ξ => gradInner (homExt u) (homExt v) ξ
    let M := fun ξ => (p - n) * dk ξ + p * 6.25 * k ξ - n * (k ξ + 2 * b₀ * z ξ ^ 2)
    let I := fun ξ => f ξ * (p * ((dk ξ + 6.25 * k ξ) * τ ξ) - n * D ξ)
    let R := fun ξ => n * k ξ * y ξ + M ξ * f ξ * τ ξ
    Integrable (fun ξ : 𝕊 => R ξ) μ ∧ (∫ ξ : 𝕊, I ξ ∂μ) = ∫ ξ : 𝕊, R ξ ∂μ := by
  intro z f k v dk τ y D M I R
  have hk := (self_trial_gradient a ha b₀).1
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ := hk.smul (contDiffOn_homExt_clm T)
  let W := fun ξ => f ξ • u ξ
  have hw : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ :=
    (contDiffOn_homExt_inner_left c).smul hu.contDiffOn
  let G := fun ξ : 𝕊 => gradInner (homExt v) (homExt W) ξ + ⟪Δ (homExt v) ξ, W ξ⟫
  have i₁ := integrable_sphere_of_continuousOn 6 _
    (continuousOn_gradInner hv hw isOpen_compl_singleton)
  have cΔ : Continuous fun ξ : 𝕊 => Δ (homExt v) ξ :=
    (continuousOn_laplacian_of_contDiffOn hv isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have i₂ := integrable_sphere_of_continuous 6 _
    (cΔ.inner (𝕜 := ℝ) (continuous_sphere_restrict hw.continuousOn))
  have iG : Integrable G μ := i₁.add i₂
  have hG : (∫ ξ, G ξ ∂μ) = 0 := by
    unfold G
    rw [integral_add i₁ i₂]
    rw [sphere_green_identity 6 v W hv hw, neg_add_cancel]
  have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
  have cf : Continuous (fun ξ : 𝕊 => f ξ) := continuous_subtype_val.inner continuous_const
  have ck : Continuous (fun ξ : 𝕊 => k ξ) := continuous_sphere_restrict hk.continuousOn
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cy : Continuous (fun ξ : 𝕊 => y ξ) := cu.inner continuous_const
  have ct : Continuous (fun ξ : 𝕊 => τ ξ) := cu.inner (T.continuous.comp continuous_subtype_val)
  have cd : Continuous (fun ξ : 𝕊 => dk ξ) :=
    continuous_const.add (continuous_const.mul (cz.pow 2))
  have cm : Continuous (fun ξ : 𝕊 => M ξ) :=
    ((continuous_const.mul cd).add (continuous_const.mul ck)).sub
      (continuous_const.mul (ck.add (continuous_const.mul (cz.pow 2))))
  have iR : Integrable (fun ξ : 𝕊 => R ξ) μ :=
    integrable_sphere_of_continuous 6 _
      (((continuous_const.mul ck).mul cy).add ((cm.mul cf).mul ct))
  have he (ξ : 𝕊) : I ξ = R ξ - n * G ξ := by
    have h₁ : gradInner (homExt v) (homExt W) ξ = f ξ * D ξ +
        ⟪u ξ, conformalField v c ξ⟫ := self_strong_product hu hv c ξ.2
    have h₂ : conformalField v c ξ =
        k ξ • T c - ((k ξ + 2 * b₀ * z ξ ^ 2) * f ξ) • T ξ :=
      self_strong_direction a c ha hc T b₀ ξ.2
    have h₃ : Δ (homExt v) ξ = -dk ξ • T ξ := self_trial_laplacian a ha T hT b₀ ξ.2
    unfold G
    rw [h₁, h₂, h₃, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left]
    unfold W
    rw [real_inner_smul_right, real_inner_comm (u ξ) (T ξ)]
    unfold I R M τ y
    ring
  refine ⟨iR, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_sub iR (iG.const_mul n), integral_const_mul, hG, mul_zero, sub_zero]

end HarmonicMap
