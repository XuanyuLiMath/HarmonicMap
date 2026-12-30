module

public import HarmonicMap.SixSphere.SelfDiagonalTrace
public import HarmonicMap.SixSphere.TestRotation

/-!
# Simultaneous mean and linear variations

III.1.7, `main.tex` lines 5926–5969. Keep the vector defining the linear
harmonic free. This allows its direction to depend on the quadratic
contraction as well as the mean.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼}

/-- Full seven-column stability for the shifted array with a constant
rotation and an arbitrary linear multiple of the projection. -/
theorem self_variation_trace (hu : IsStableLink 6 6 u) (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (L M : 𝔼 →L[ℝ] 𝔼) (c d ℓ : ℝ) (g : 𝔼) :
    let G := fun ξ => (⟪ξ, g⟫ : ℝ) • u ξ
    let v := sphereAverage u
    let H := reducedTrace (d := 6) 6 (hShift 6) u
    let h := reducedBilin (d := 6) 6 (hShift 6) u
    0 ≤ H (fun ξ => L ξ) M
      + 2 * c * (31.25 * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, L ξ⟫ ∂μ)
      + c ^ 2 * (6.25 * (‖v‖ ^ 2 + 5 * ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ))
      + (13.5 - 4 * (linkEnergy u - 6)) * d ^ 2
      - 2 * d * (13.5 / 7 * ((∑ i, ⟪firstHarmonic u (e i), L (e i)⟫)
        + ∑ i, ⟪firstHarmonic u (e i), M (e i)⟫) + 37.5 * c * ‖v‖ ^ 2)
      - 2 * ℓ * (h (fun ξ => L ξ) M G 0 + c * h (fun _ => v) 0 G 0)
      + ℓ ^ 2 * H G 0 := by
  intro G v H h
  have hU := hu.contDiffOn
  have hL := contDiffOn_homExt_clm (d := 6) L
  have hv : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => v) {0}ᶜ := contDiffOn_const
  have hG : ContDiffOn ℝ ∞ (homExt G) {0}ᶜ := (contDiffOn_homExt_inner_left g).smul hU
  have h₀ : ContDiffOn ℝ ∞ (homExt fun ξ => L ξ + c • v) {0}ᶜ := hL.add (hv.const_smul c)
  have h₁ : ContDiffOn ℝ ∞ (homExt fun ξ => L ξ + c • v + (-d) • u ξ) {0}ᶜ :=
    h₀.add (hU.const_smul (-d))
  have htr := reducedTrace_nonneg (f := fun ξ => L ξ + c • v + (-d) • u ξ + (-ℓ) • G ξ)
    hu (h₁.add (hG.const_smul (-ℓ))) (M + c • 0 + (-d) • 0 + (-ℓ) • 0)
  rw [reducedTrace_add_smul hU _ _ (-ℓ) h₁ hG _ 0,
    reducedTrace_add_smul hU _ _ (-d) h₀ hU _ 0,
    reducedTrace_add_smul hU _ _ c hL hv M 0,
    reducedBilin_add_smul_left hU _ _ (-d) h₀ hU hG _ 0 0,
    reducedBilin_add_smul_left hU _ _ c hL hv hG M 0 0,
    reducedBilin_add_smul_left hU _ _ c hL hv hU M 0 0] at htr
  have hh := hu.harmonic
  have hs := hu.toIsSmoothLink
  obtain ⟨-, h₂, h₃⟩ := reducedBilin_average_r hs hh 6 M
  norm_num only [Nat.cast_ofNat] at htr
  rw [reducedBilin_comm _ _ u (fun ξ => L ξ) (fun _ => v) M 0,
    reducedBilin_comm _ _ u (fun ξ => L ξ) u M 0,
    h₃ L, h₂, (reducedBilin_average_r hs hh 6 0).1, reducedTrace_self hs hh,
    (arrayForms_six hs hh 6 L M e).1, (reducedBilin_inner_smul_self hs hh 6 g).1] at htr
  dsimp only [h, H, v, G] at *
  norm_num only [Nat.cast_ofNat, hShift] at htr ⊢
  linear_combination htr

end HarmonicMap
