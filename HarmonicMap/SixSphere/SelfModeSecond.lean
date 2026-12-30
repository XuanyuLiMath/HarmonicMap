module

public import HarmonicMap.SixSphere.SelfModeSecondCoordinate
public import HarmonicMap.SixSphere.SelfModeMatrix
public import HarmonicMap.SixSphere.SelfModeCubicProjection
import HarmonicMap.SixSphere.SelfModeTensor
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# The second squared norm in the contraction series

III.2C.1, `main.tex` lines 11249–11276. Test the projection against
its own matrix representative and the candidate matrix obtained
from the first and third degrees of the field.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem matrix_recovery {g : 𝕋 → ℝ} (hg : MemLp g 2 σ)
    (W : 𝕄) (hs : Wᵀ = W) (ht : W.trace = 0)
    (hw : ∀ T : 𝕄, Tᵀ = T → T.trace = 0 →
      (∫ η : 𝕋, (Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) * g η ∂σ) =
        ∑ i, ∑ j, T i j * W i j) :
    let p := harmonicProj 5 2 g
    (⇑p =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin W η⟫) ∧
      ‖p‖ ^ 2 = ‖W‖ ^ 2 := by
  intro p
  have hp : p ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  obtain ⟨D, hd, hd', he⟩ := self_mode_tensor hp
  obtain ⟨y, hy, hy', hn⟩ := self_mode_matrix W hs ht
  have hD : ‖p‖ ^ 2 = ‖D‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
    simp_rw [← sq]
    exact (self_axes_isometry D hd hd').1
  have h := self_mode_matrix_compare D W p y hD hn
    ((self_mode_matrix_test hg hp he).trans (hw D hd hd'))
    ((self_mode_matrix_test hg hy hy').trans (hw W hs ht))
  rw [h]
  exact ⟨hy', hn⟩

/-- The cubic coordinate and the normalized second scalar projection in (2C.1). -/
theorem self_mode_second {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, b η i * (η : 𝔽) j ∂σ)
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    ∃ Y : 𝕄, Yᵀ = Y ∧ Y.trace = 0 ∧
      ‖Y‖ ^ 2 ≤ (∫ η : 𝕋, ‖b η‖ ^ 2 ∂σ) ∧
      (∀ T : 𝕄, Tᵀ = T → T.trace = 0 →
        let L := Matrix.toEuclideanLin T
        let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
          ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
        (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ i, ∑ j, T i j * Y i j) ∧
      (let L := Matrix.toEuclideanLin Y
       let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
         ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
       let b₃ := fun k => harmonicProj 5 3 (fun η : 𝕋 => b η k)
       let q := ∑ k, degreeStep 5 2 k (b₃ k)
       let v := Real.sqrt 3 / 2
       let ψ := v⁻¹ • q
       (⇑ψ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), L η⟫) ∧
         ∀ k, ⇑(v⁻¹ • degreeStep 5 3 k ψ) =ᵐ[σ] fun η => H η k) ∧
      (let W := (2 : ℝ)⁻¹ • (S + Real.sqrt 3 • Y)
       Wᵀ = W ∧ W.trace = 0 ∧
         let p := harmonicProj 5 2 (fun η => ⟪(η : 𝔽), b η⟫)
         (⇑p =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin W η⟫) ∧
           ‖p‖ ^ 2 = ‖S + Real.sqrt 3 • Y‖ ^ 2 / 4) := by
  intro M t K S
  obtain ⟨Y, hs, ht, hn, hc, hW, hW', hw⟩ := self_mode_second_coordinate hb
  let W := (2 : ℝ)⁻¹ • (S + Real.sqrt 3 • Y)
  refine ⟨Y, hs, ht, hn, hc, self_mode_cubic_projection hb Y hs ht hc, hW, hW', ?_⟩
  have hg : MemLp (fun η : 𝕋 => (⟪(η : 𝔽), b η⟫ : ℝ)) 2 σ :=
    memLp_of_continuous_sphere (continuous_subtype_val.inner hb)
  obtain ⟨he, hp⟩ := matrix_recovery hg W hW hW' hw
  refine ⟨he, hp.trans ?_⟩
  unfold W
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

end HarmonicMap
