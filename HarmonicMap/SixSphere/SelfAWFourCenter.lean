module

public import HarmonicMap.SixSphere.SelfAWFourSeries
public import HarmonicMap.SixSphere.SelfAWFourTangent
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring

/-!
# The mixed series in the original trial variables

III.4C.2 of `main.tex`, (4C.4). The constant part of the
strong radial pairing disappears from the centered product with y.
The angular derivative uses the tangent field from (W7) and (AE).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem aw_four_covariance {p : 𝔽 → 𝔽} (hp : Continuous fun η : 𝕋 => p η)
    {y : 𝔽 → ℝ} (hy : Continuous fun η : 𝕋 => y η) :
    let G := fun η : 𝕋 => (⟪(η : 𝔽), p η - (η : 𝔽)⟫ : ℝ)
    let g := fun η : 𝕋 => (⟪(η : 𝔽), p η⟫ : ℝ)
    (∫ η, G η * y η ∂σ) - (∫ η, G η ∂σ) * (∫ η : 𝕋, y η ∂σ) =
      (∫ η, g η * y η ∂σ) - (∫ η, g η ∂σ) * (∫ η : 𝕋, y η ∂σ) := by
  intro G g
  have hg : Continuous g := continuous_subtype_val.inner hp
  have he (η : 𝕋) : G η = g η - 1 := by
    unfold G g
    rw [inner_sub_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2, one_pow]
  have hi := integrable_sphere_of_continuous 5 _ hg
  have hj := integrable_sphere_of_continuous 5 _ hy
  have hk : Integrable (fun η => g η * y η) σ := integrable_sphere_of_continuous 5 _ (hg.mul hy)
  simp only [he, sub_mul, one_mul]
  rw [integral_sub hk hj, integral_sub hi (integrable_const _),
    integral_const, probReal_univ, one_smul]
  ring

/-- The positive-degree mixed series at a fixed angular slice of the link. -/
theorem self_aw_four_center {U : 𝔽 → 𝔼} (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (a : 𝔼) (P : 𝔼 →L[ℝ] 𝔽) (c d : ℝ) :
    let p₀ := fun w => P (U w)
    let B := fun w => p₀ w - w
    let y := fun w => (⟪U w, a⟫ : ℝ)
    let g := fun w => (⟪w, p₀ w⟫ : ℝ)
    let D := fun η : 𝕋 => (⟪fderiv ℝ (homExt U) η (p₀ η - g η • (η : 𝔽)), a⟫ : ℝ)
    let b := fun n a => harmonicProj 5 n (fun η : 𝕋 => B η a)
    let p := fun n => ∑ a, degreeStep 5 (n + 1) a (b n a)
    let q := fun n => ∑ a, degreeStep 5 (n + 1) a (b (n + 2) a)
    let w := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    HasSum (fun n : ℕ =>
      (c + (5 - (-(n : ℝ))) * d) * ⟪p n, w n⟫ + (c + (5 - ((n : ℝ) + 6)) * d) * ⟪q n, w n⟫)
      (c * ((∫ η : 𝕋, g η * y η ∂σ) - (∫ η : 𝕋, g η ∂σ) * (∫ η : 𝕋, y η ∂σ)) +
        d * (∫ η, D η ∂σ)) := by
  intro p₀ B y g D b p q w
  obtain ⟨hy, hB⟩ := self_aw_four_smooth hu a P
  have hp : Continuous fun η : 𝕋 => p₀ η :=
    P.continuous.comp (continuous_sphere_restrict hu.continuousOn)
  have hv := aw_four_covariance (p := p₀) hp (y := y) (continuous_sphere_restrict hy.continuousOn)
  have hD : (∫ η, D η ∂σ) = ∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ :=
    integral_congr_ae (ae_of_all _ (self_aw_four_tangent hu a p₀))
  dsimp only at hv
  unfold g
  rw [hD, ← hv]
  exact self_aw_four_series hB hy c d

end HarmonicMap
