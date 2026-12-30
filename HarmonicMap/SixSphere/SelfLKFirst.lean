module

public import HarmonicMap.SixSphere.SelfLKMix
public import HarmonicMap.SixSphere.SelfLKCoeff
public import HarmonicMap.SixSphere.SelfLKER
public import HarmonicMap.SixSphere.SelfLKProjection
public import HarmonicMap.SixSphere.SelfLKSquares
public import HarmonicMap.SixSphere.SelfLKResidual
public import HarmonicMap.SixSphere.SelfFEMass
public import HarmonicMap.SixSphere.SelfZonalParseval

/-!
# The common mixed entry of the two radial forms

III.6B.2 of `main.tex`. Apply the even remainder identity to
the original function and the transformed mass identity to
its high part. Only the first square differs.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two high squares, the potential moment and the first derivative estimate of (EV5). -/
theorem self_lk_first (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => f t - selfLEProj ν f t
    let F := selfZonalCoeff ν f
    let m := F 0
    let n := F 2
    let x := F 4
    let y := F 6
    let M := ∫ t, H t ^ 2 ∂ν
    let S := ∫ t, s t * H t ^ 2 ∂ν
    (selfZonalA 4 * x) ^ 2 + (selfZonalA 6 * y - selfZonalD 6 * x) ^ 2 ≤ S ∧
    (∫ t, t ^ 2 * f t ^ 2 ∂ν) = m ^ 2 / 7 + 2 * Real.sqrt (4 / 147) * m * n +
      selfZonalM 2 * n ^ 2 + 2 * n * (selfZonalC 2 * selfZonalC 3 * x) + M - S ∧
    selfZonalT 2 * n ^ 2 - 2 * selfZonalU 2 * n * x + 8 * M + 18 * S ≤ ∫ t, D t ^ 2 ∂ν := by
  intro ν s H F m n x y M S
  obtain ⟨T, ch, ct, eh, dh, -⟩ := self_lk_residual a ha hf hD he hd
  obtain ⟨h₀, h₂, hh⟩ := self_lk_coeff a ha hf
  have hS := (self_fe_mass a ha ch ct eh dh h₀ h₂).2.1
  obtain ⟨hu, hD'⟩ := self_lk_er a ha hf hD he hd
  obtain ⟨hu', hs⟩ := self_lk_squares h₂ hh hu hS
  obtain ⟨hm, hc, hn, -⟩ := self_wr_low a ha hf
  rw [self_lk_c] at hc
  rw [← hm] at hu' hD'
  have hx := self_zonal_difference a ha hf
  simp_rw [mul_pow] at hx
  exact ⟨hs, self_lk_mix hc hn (self_lk_mass a ha hf) hx hu' hD'⟩

end HarmonicMap
