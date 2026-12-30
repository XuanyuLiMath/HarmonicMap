module

public import HarmonicMap.SixSphere.SelfCylField
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.Sphere.Measure
import Mathlib.Tactic.NormNum

/-!
# Angular degree two on the equator

III.2A.1 and III.4E.3 of `main.tex`. A scalar field odd under
the antipodal map restricts to an odd function at height zero.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem cyl_equator_zero {g : 𝔽 → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (ho : ∀ ξ, g (-ξ) = -g ξ) : harmonicProj 5 2 (fun η : 𝕋 => g η) = 0 := by
  have hm := memLp_sphere_of_continuousOn_homExt 5 g hg.continuousOn
  let U : 𝓗 := hm.toLp _
  have hn : (fun η : 𝕋 => g (-(η : 𝔽))) =ᵐ[σ] ⇑(-U) := by
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_neg U] with η h₁ h₂
    rw [h₂, Pi.neg_apply, ho]
    exact congrArg Neg.neg h₁.symm
  have h := harmonicProj_neg hg 2
  rw [harmonicProj_of_ae_eq hn, map_neg, show (-1 : ℝ) ^ 2 = 1 by norm_num,
    one_smul, harmonicProj_of_ae_eq hm.coeFn_toLp.symm] at h
  rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm]
  let v := (sphericalHarmonic 5 2).starProjection U
  have he : -v = v := h
  have hz : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The odd degree-two coefficient vanishes on the central latitude. -/
theorem self_cyl_equator {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (ho : ∀ ξ, y (-ξ) = -y ξ) (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    harmonicProj 5 2 (fun η => y (F 0 η)) = 0 := by
  intro I
  obtain ⟨B, hB, h, -⟩ := self_angular_frame e
  rw [← show ⇑B = I from funext hB]
  intro a F
  have hs := (self_cyl_smooth hy B a h (e.norm_eq_one _) 1 0 (by norm_num)).1
  have hc : ContDiffOn ℝ ∞ (homExt (fun w => y (B w))) {0}ᶜ := by simpa using hs
  have h₀ := cyl_equator_zero hc (fun w => by rw [map_neg, ho])
  simpa [F] using h₀

end HarmonicMap
