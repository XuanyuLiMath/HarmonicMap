module

public import HarmonicMap.SixSphere.SelfAKLowerSlice
public import HarmonicMap.SixSphere.SelfAKSplitCost
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The two cubic weights for actual angular fields

III.5A.1 of `main.tex`. Apply the decomposition to the given cubic field and to the
multiplier product. The additional lowering term lies in the first component.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_perp_add (R : 𝕋 → 𝔽) (hr : MemLp R 2 σ)
    (hp : ∀ U : 𝕄, Uᵀ = U → U.trace = 0 → (∫ η, ⟪R η, selfAKLower U η⟫ ∂σ) = 0)
    (Y W : 𝕄) (hy : Yᵀ = Y) (ht : Y.trace = 0) (hw : Wᵀ = W) (hz : W.trace = 0)
    (a : ℝ) :
    (∫ η, ⟪selfAKLower Y η + a • selfAKLower W η, R η⟫ ∂σ) = 0 := by
  have hi := self_ak_inner_integrable hr (self_ak_lower_mem Y)
  have hj := self_ak_inner_integrable hr (self_ak_lower_mem W)
  have he (η : 𝕋) : ⟪selfAKLower Y η + a • selfAKLower W η, R η⟫ =
      ⟪R η, selfAKLower Y η⟫ + a * ⟪R η, selfAKLower W η⟫ := by
    rw [real_inner_comm (R η), inner_add_right, real_inner_smul_right]
  simp_rw [he]
  rw [integral_add hi (hj.const_mul _), integral_const_mul, hp Y hy ht, hp W hw hz,
    mul_zero, zero_add]

/-- Split the cubic at a single height and retain both shifted positive squares. -/
theorem self_ak_cubic_square (b F : 𝔽 → 𝔽) (hb : Continuous (fun η : 𝕋 => b η))
    (hF : Continuous F) (W : 𝕄) (hw : Wᵀ = W) (hz : W.trace = 0) (a : ℝ) :
    let B := degreePart 5 3 b
    let P := degreePart 5 3 F
    let C := fun η : 𝕋 => P η + a • selfAKLower W η
    let q := ∑ k, degreeStep 5 2 k (harmonicProj 5 3 (fun η : 𝕋 => b η k))
    let ψ := (Real.sqrt 3 / 2)⁻¹ • q
    ∃ X Y : 𝕄, Xᵀ = X ∧ X.trace = 0 ∧ Yᵀ = Y ∧ Y.trace = 0 ∧
      ψ = harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta X η) ∧ ‖ψ‖ = ‖X‖ ∧
      let B₁ := fun η : 𝕋 => selfAKLower X η
      let B₂ := fun η => B η - B₁ η
      let L := fun η : 𝕋 => selfAKLower Y η
      let C₁ := fun η : 𝕋 => L η + a • selfAKLower W η
      let C₂ := fun η => P η - L η
      let I := ∫ η, ‖P η‖ ^ 2 ∂σ
      let G := ∫ η, ‖C η‖ ^ 2 ∂σ
      let E := fun η => 150 * ‖B₁ η‖ ^ 2 + 100 * ‖B₂ η‖ ^ 2 + 2 * ⟪C η, B η⟫
      let S₁ := fun η => 150 * ‖B₁ η + (150 : ℝ)⁻¹ • C₁ η‖ ^ 2
      let S₂ := fun η => 100 * ‖B₂ η + (100 : ℝ)⁻¹ • C₂ η‖ ^ 2
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η, ⟪B₂ η, selfAKLower U η⟫ ∂σ) = 0) ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η, ⟪C₂ η, selfAKLower U η⟫ ∂σ) = 0) ∧
      Integrable E σ ∧ Integrable S₁ σ ∧ Integrable S₂ σ ∧
        0 ≤ (∫ η, S₁ η ∂σ) ∧ 0 ≤ (∫ η, S₂ η ∂σ) ∧
        (∫ η, E η ∂σ) + (I / 100 + (G - I) / 150) =
          (∫ η, S₁ η ∂σ) + (∫ η, S₂ η ∂σ) + ‖Y‖ ^ 2 / 300 := by
  intro B P C q ψ
  obtain ⟨X, hx, hx₀, hp, hn, iB, hB⟩ := self_ak_lower_slice b hb
  obtain ⟨Y, hy, hy₀, -, -, iR, hR⟩ := self_ak_lower_split F hF
  refine ⟨X, Y, hx, hx₀, hy, hy₀, hp, hn, ?_⟩
  intro B₁ B₂ L C₁ C₂ I G E S₁ S₂
  have iL : MemLp L 2 σ := self_ak_lower_mem Y
  have iC : MemLp C₁ 2 σ := iL.add ((self_ak_lower_mem W).const_smul a)
  have h₁₂ := ak_perp_add B₂ iB hB Y W hy hy₀ hw hz a
  have h₂₁ := hR X hx hx₀
  have he : (∫ η, ⟪L η, C₂ η⟫ ∂σ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hR Y hy hy₀)
    exact Filter.Eventually.of_forall fun η => real_inner_comm _ _
  have he' := ak_perp_add C₂ iR hR Y W hy hy₀ hw hz a
  have hs := self_ak_split_square B₁ B₂ L C₂ C₁ (self_ak_lower_mem X) iB iL iR iC he he' h₁₂ h₂₁
  have eB (η : 𝕋) : B₁ η + B₂ η = B η := by
    unfold B₂
    rw [add_comm (B₁ η), sub_add_cancel]
  have eP (η : 𝕋) : L η + C₂ η = P η := by
    unfold C₂
    rw [add_comm (L η), sub_add_cancel]
  have eC (η : 𝕋) : C₁ η + C₂ η = C η := by
    unfold C₁ C
    rw [add_right_comm, eP]
  have eL : (∫ η, ‖L η‖ ^ 2 ∂σ) = ‖Y‖ ^ 2 := (self_axes_isometry Y hy hy₀).2
  simp only [eB, eP, eC, eL] at hs
  exact ⟨hB, hR, hs⟩

end HarmonicMap
