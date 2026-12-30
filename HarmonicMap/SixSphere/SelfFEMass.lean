module

public import HarmonicMap.SixSphere.SelfWRBessel
public import HarmonicMap.SixSphere.SelfZonalFirst
import HarmonicMap.SixSphere.SelfZonalParity

/-!
# Mass and radial energy of the even residual

III.5C.1 of `main.tex`, (5C.2). The vanishing constant and quadratic
coefficients also remove the first two even radial differences.
All three series therefore restrict to the same even degrees.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem fe_even_restrict {F : ℕ → ℝ} {L : ℝ} (hs : HasSum F L)
    (h₀ : F 0 = 0) (h₂ : F 2 = 0) (ho : ∀ j, Odd j → F j = 0) :
    HasSum (fun i => F (2 * i + 4)) L := by
  have hi : Function.Injective (fun i : ℕ => 2 * i + 4) := by
    intro i j h
    change 2 * i + 4 = 2 * j + 4 at h
    omega
  refine (hi.hasSum_iff (f := F) ?_).mpr hs
  intro j hj
  by_cases h : j = 0
  · exact h.symm ▸ h₀
  by_cases h' : j = 2
  · exact h'.symm ▸ h₂
  apply ho
  rw [Nat.odd_iff]
  by_contra hn
  exact hj ⟨j / 2 - 2, by change 2 * (j / 2 - 2) + 4 = j; omega⟩

/-- The ordinary and weighted masses and the derivative bound on the same tail. -/
theorem self_fe_mass (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := selfZonalCoeff ν f
    A 0 = 0 → A 2 = 0 →
      HasSum (fun i => A (2 * i + 4) ^ 2) (∫ t, f t ^ 2 ∂ν) ∧
      HasSum (fun i => selfZonalH A (2 * i + 4) ^ 2) (∫ t, (1 - t ^ 2) * f t ^ 2 ∂ν) ∧
      ∃ L : ℝ, HasSum (fun i => selfWRLambda (2 * i + 4) * A (2 * i + 4) ^ 2) L ∧
        L ≤ ∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν A h₀ h₂
  have hz (j : ℕ) (hj : Odd j) : A j = 0 ∧ selfZonalH A j = 0 :=
    self_zonal_even a ha he j hj
  have hm : HasSum (fun j => A j ^ 2) (∫ t, f t ^ 2 ∂ν) := self_zonal_parseval a ha hf
  have hw : HasSum (fun j => selfZonalH A j ^ 2) (∫ t, (1 - t ^ 2) * f t ^ 2 ∂ν) :=
    (self_zonal_first a ha hf hD hd).1
  obtain ⟨L, hs, hl⟩ := self_wr_bessel a ha hf hD hd
  change HasSum (fun j => selfWRLambda j * A j ^ 2) L at hs
  refine ⟨fe_even_restrict hm ?_ ?_ ?_, fe_even_restrict hw ?_ ?_ ?_,
    L, fe_even_restrict hs ?_ ?_ ?_, hl⟩
  · simp [h₀]
  · simp [h₂]
  · intro j hj; simp [(hz j hj).1]
  · simp [selfZonalH, h₀]
  · simp [selfZonalH, h₂, h₀]
  · intro j hj; simp [(hz j hj).2]
  · simp [h₀]
  · simp [h₂]
  · intro j hj; simp [(hz j hj).1]

end HarmonicMap
