module

public import HarmonicMap.SixSphere.SelfOCFourMass
public import HarmonicMap.SixSphere.SelfAKFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polarization of the first angular mass

III.4G.4 and III.5F.1 of `main.tex`. Polarizing the angular mass
splitting identifies the two matrix pairings in (4G.1) after
subtracting the scalar trace contribution.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_polar_matrix (A B : 𝕄) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * (A * Bᵀ).trace + ‖B‖ ^ 2 := by
  have he : (B * Aᵀ).trace = (A * Bᵀ).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose]
  rw [← self_ak_trace, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    trace_add, trace_add, trace_add, self_ak_trace, self_ak_trace, he]
  ring

/-- Pair two angular linear fields after removing their scalar components. -/
theorem self_os_polar (M D : 𝕄) {B X : Fin 6 → 𝓛}
    (hB : ∀ i, ⇑(B i) =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) i)
    (hX : ∀ i, ⇑(X i) =ᵐ[σ] fun η => Matrix.toEuclideanLin D (η : 𝔽) i) :
    (∑ i, ⟪B i, X i⟫) - selfAKTrace M * selfAKTrace D =
      (selfAKSym M * (selfAKSym D)ᵀ).trace + (selfAKSkew M * (selfAKSkew D)ᵀ).trace := by
  have hs : ‖M + D‖ ^ 2 / 6 = ∑ i, ‖B i + X i‖ ^ 2 := by
    apply self_oc_four_mass (V := fun i => B i + X i)
    intro i
    filter_upwards [Lp.coeFn_add (B i) (X i), hB i, hX i] with η h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂, map_add, LinearMap.add_apply]
    rfl
  have hm := self_oc_four_mass M hB
  have hd := self_oc_four_mass D hX
  rw [(self_ak_frame M).2.2.2.2] at hm
  rw [(self_ak_frame D).2.2.2.2] at hd
  rw [(self_ak_frame (M + D)).2.2.2.2] at hs
  obtain ⟨S, N, T, hS, hN, hT⟩ := self_ak_frame_maps
  rw [← hS, ← hN, ← hT, map_add, map_add, map_add, os_polar_matrix, os_polar_matrix,
    hS, hN, hT] at hs
  simp only [norm_add_sq_real, sum_add_distrib, ← mul_sum] at hs
  linarith only [hs, hm, hd]

end HarmonicMap
