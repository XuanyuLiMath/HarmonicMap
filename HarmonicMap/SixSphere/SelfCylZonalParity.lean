module

public import HarmonicMap.SixSphere.SelfCylParity
public import HarmonicMap.SixSphere.SelfGPCubic

/-!
# Zonal coefficients of the antipodal parts

III.4E.2–3, `main.tex` lines 15308–15351. A zonal coefficient depends
only on the round projection of its degree, which is unchanged on
passing to the matching antipodal part.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The even and odd zonal coefficients are recovered from their respective parity parts. -/
theorem self_cyl_zonal_parity {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (w a : 𝔼)
    (ha : ‖a‖ = 1) :
    let y := fun ξ => (⟪u ξ, w⟫ : ℝ)
    let E := fun ξ => (y ξ + y (-ξ)) / 2
    let O := fun ξ => (y ξ - y (-ξ)) / 2
    let Z := fun (g : 𝔼 → ℝ) j => ∫ ξ : 𝕊, selfZonal j ⟪(ξ : 𝔼), a⟫ * g ξ ∂μ
    (∀ j, Even j → Z E j = Z y j) ∧ (∀ j, ¬ Even j → Z O j = Z y j) := by
  intro y E O Z
  obtain ⟨hE, hO, -, he, ho⟩ := self_cyl_parity hu w a
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have h (g : 𝔼 → ℝ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (j : ℕ)
      (hp : harmonicProj 6 j (fun ξ : 𝕊 => g ξ) = harmonicProj 6 j (fun ξ : 𝕊 => y ξ)) :
      Z g j = Z y j := by
    unfold Z
    rw [← self_gp_projected ha j _ (memLp_sphere_of_continuousOn_homExt 6 g hg.continuousOn),
      hp, self_gp_projected ha j _ (memLp_sphere_of_continuousOn_homExt 6 y hy.continuousOn)]
  exact ⟨fun j hj => h E hE j ((he j).trans (ite_eq_left hj)),
    fun j hj => h O hO j ((ho j).trans (ite_eq_right hj))⟩

end HarmonicMap
