module

public import HarmonicMap.SixSphere.SpectralInputs

/-!
# Projecting the scalar link equation for (M.1)

III.3E.1, `main.tex` lines 13107–13133. Pair the harmonic-map equation
with an arbitrary target vector before projecting onto round degrees.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The energy-weighted scalar component has the Laplacian eigenvalue
as its multiplier on every harmonic degree. -/
theorem self_moment_one_equation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (p : 𝔼) :
    let g := fun ξ : 𝕊 => ⟪u ξ, p⟫
    let L := fun ξ : 𝕊 => gradNormSq (homExt u) ξ * g ξ
    MemLp g 2 μ ∧ MemLp L 2 μ ∧ ∀ j, harmonicProj 6 j L =
      sphericalEigenvalue 6 j • harmonicProj 6 j g := by
  intro g L
  let F := fun x => innerSL ℝ p (u x)
  have hF : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ :=
    contDiffOn_homExt_CLM_comp (innerSL ℝ p) hu.contDiffOn
  have hg : g = fun ξ : 𝕊 => F ξ := funext fun ξ => real_inner_comm p (u ξ)
  have hL : L = fun ξ : 𝕊 => -Δ (homExt F) (ξ : 𝔼) := by
    funext ξ
    unfold L F
    rw [hg, laplacian_homExt_CLM_comp_link u hu hharm (innerSL ℝ p) ξ ξ.2,
      neg_smul, neg_neg, smul_eq_mul]
  rw [hL, hg]
  exact ⟨memLp_sphere_of_continuousOn_homExt 6 F hF.continuousOn,
    memLp_neg_laplacian hF, fun j => harmonicProj_neg_laplacian j hF⟩

end HarmonicMap
