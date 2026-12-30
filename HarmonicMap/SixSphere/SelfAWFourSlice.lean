module

public import HarmonicMap.SixSphere.SelfAWFourCenter
public import HarmonicMap.Defs.SelfAW
import Mathlib.Tactic.Ring

/-!
# Rotation coefficients of the weak mixed terms

III.4C.2, (4C.4) of `main.tex`. Insert the mixed coefficients
of (AE) and (W7) into the two series at arbitrary signed height.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The coefficient at rotation eigenvalue i, including the sign of the angular derivative. -/
theorem self_aw_four_coefficient (i b Y α z : ℝ) :
    let x := z ^ 2
    let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - x)
    let K := 0.45 * b + 1.5 * (Y / 10)
    let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10 : ℝ)
    selfWRSixA b Y x - α * z * selfWRU x + (5 - i) * (-4 * N * K - α * z * W) =
      selfAWC i b Y x - α * z * selfAWU i x := by
  intro x N K W
  unfold selfAWC selfAWU N K W
  ring

/-- The full mixed series of (4C.4) before multiplication by twice the radius. -/
theorem self_aw_four_slice {U : 𝔽 → 𝔼} (hu : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (a : 𝔼) (P : 𝔼 →L[ℝ] 𝔽) (β Y α z : ℝ) :
    let p₀ := fun w => P (U w)
    let B := fun w => p₀ w - w
    let y := fun w => (⟪U w, a⟫ : ℝ)
    let g := fun w => (⟪w, p₀ w⟫ : ℝ)
    let D := fun η : 𝕋 => (⟪fderiv ℝ (homExt U) η (p₀ η - g η • (η : 𝔽)), a⟫ : ℝ)
    let b := fun n a => harmonicProj 5 n (fun η : 𝕋 => B η a)
    let p := fun n => ∑ a, degreeStep 5 (n + 1) a (b n a)
    let q := fun n => ∑ a, degreeStep 5 (n + 1) a (b (n + 2) a)
    let w := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    let x := z ^ 2
    let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - x)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10 : ℝ)
    let c := selfWRSixA β Y x - α * z * selfWRU x
    let d := -4 * N * K - α * z * W
    let C := fun i => selfAWC i β Y x - α * z * selfAWU i x
    HasSum (fun n : ℕ => C (-(n : ℝ)) * ⟪p n, w n⟫ + C ((n : ℝ) + 6) * ⟪q n, w n⟫)
      (c * ((∫ η : 𝕋, g η * y η ∂σ) - (∫ η : 𝕋, g η ∂σ) * (∫ η : 𝕋, y η ∂σ)) +
        d * (∫ η, D η ∂σ)) := by
  intro p₀ B y g D b p q w x N K W c d C
  refine (self_aw_four_center hu a P c d).congr_fun fun n => ?_
  have he (i : ℝ) : c + (5 - i) * d = C i := self_aw_four_coefficient i β Y α z
  symm
  change (c + (5 - (-(n : ℝ))) * d) * ⟪p n, w n⟫ +
    (c + (5 - ((n : ℝ) + 6)) * d) * ⟪q n, w n⟫ = _
  rw [he, he]

end HarmonicMap
