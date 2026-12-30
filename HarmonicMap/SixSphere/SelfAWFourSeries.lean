module

public import HarmonicMap.SixSphere.SelfAWFourTrace
public import HarmonicMap.SixSphere.SelfAWFourSteps
import HarmonicMap.SixSphere.SelfAWFourContinuous
import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.SixSphere.SelfDeltaPair
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# The two rotation eigenvalues in the mixed series

III.4C.2, (4C.4) of `main.tex`. Index by the weak angular
degree n + 1. The strong input of degree n has eigenvalue
−n and the input of degree n + 2 has eigenvalue n + 6.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

variable {B : 𝔽 → 𝔽} {y : 𝔽 → ℝ}

/-- The angular pairing and the derivative term split into the two neighboring projections. -/
theorem self_aw_four_series (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (c d : ℝ) :
    let b := fun n a => harmonicProj 5 n (fun η : 𝕋 => B η a)
    let p := fun n => ∑ a, degreeStep 5 (n + 1) a (b n a)
    let q := fun n => ∑ a, degreeStep 5 (n + 1) a (b (n + 2) a)
    let w := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    let G := fun η : 𝕋 => (⟪(η : 𝔽), B η⟫ : ℝ)
    HasSum (fun n : ℕ =>
      (c + (5 - (-(n : ℝ))) * d) * ⟪p n, w n⟫ + (c + (5 - ((n : ℝ) + 6)) * d) * ⟪q n, w n⟫)
      (c * ((∫ η, G η * y η ∂σ) - (∫ η, G η ∂σ) * (∫ η : 𝕋, y η ∂σ)) +
        d * (∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ)) := by
  intro b p q w G
  let H := fun η : 𝕋 => (⟪(η : 𝔽), currentOperator B η⟫ : ℝ)
  have cb := continuous_sphere_restrict hB.continuousOn
  have cc := self_aw_four_continuous hB
  have cy := continuous_sphere_restrict hy.continuousOn
  have cg : Continuous G := continuous_subtype_val.inner cb
  have ch : Continuous H := continuous_subtype_val.inner cc
  have my := memLp_of_continuous_sphere cy
  have hg := self_delta_pair (memLp_of_continuous_sphere cg) my
  have hh := self_delta_pair (memLp_of_continuous_sphere ch) my
  have hs := (hg.mul_left (c + 5 * d)).sub (hh.mul_left d)
  obtain ⟨hm, hd⟩ := self_aw_four_trace hB hy
  change (∫ η, H η ∂σ) = 5 * (∫ η, G η ∂σ) at hm
  rw [hm] at hs
  have heq :
      (c + 5 * d) * ((∫ η, G η * y η ∂σ) - (∫ η, G η ∂σ) * (∫ η : 𝕋, y η ∂σ)) -
        d * ((∫ η, H η * y η ∂σ) - 5 * (∫ η, G η ∂σ) * (∫ η : 𝕋, y η ∂σ)) =
      c * ((∫ η, G η * y η ∂σ) - (∫ η, G η ∂σ) * (∫ η : 𝕋, y η ∂σ)) +
        d * (∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ) := by
    rw [hd]
    dsimp only [G, H]
    ring
  rw [← heq]
  refine hs.congr_fun fun n => ?_
  have hp : harmonicProj 5 (n + 1) G = p n + q n := self_mode_contraction_proj cb n
  have hq : harmonicProj 5 (n + 1) H = (-(n : ℝ)) • p n + ((n : ℝ) + 6) • q n := by
    have he := self_mode_contraction_proj cc n
    obtain ⟨h₁, h₂⟩ := self_aw_four_steps n hB
    exact he.trans (congrArg₂ (· + ·) h₁ h₂)
  symm
  change (c + 5 * d) * ⟪harmonicProj 5 (n + 1) G, w n⟫ -
    d * ⟪harmonicProj 5 (n + 1) H, w n⟫ = _
  rw [hp, hq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

end HarmonicMap
