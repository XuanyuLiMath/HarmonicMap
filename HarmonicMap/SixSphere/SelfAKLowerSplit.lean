module

public import HarmonicMap.SixSphere.SelfAKLowerPair
public import HarmonicMap.SixSphere.SelfAWTwoCubic
import Mathlib.Tactic.Ring

/-!
# Separating the lowering cubic

III.5A.1 of `main.tex`. The matrix representing all lowering tests gives the
orthogonal component used at rate 150 in (5A.2).
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- L² angular fields have integrable pairings. -/
theorem self_ak_inner_integrable {C B : 𝕋 → 𝔽} (hc : MemLp C 2 σ) (hb : MemLp B 2 σ) :
    Integrable (fun η => ⟪C η, B η⟫) σ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hc.toLp C) (hb.toLp B)).congr ?_
  filter_upwards [hc.coeFn_toLp, hb.coeFn_toLp] with η h₁ h₂
  exact congrArg₂ (inner ℝ) h₁ h₂

/-- The normalized contraction of the cubic and its orthogonal complement. -/
theorem self_ak_lower_split (F : 𝔽 → 𝔽) (hF : Continuous F) :
    let b₃ := fun k => harmonicProj 5 3 (fun η : 𝕋 => F η k)
    let q := ∑ k, degreeStep 5 2 k (b₃ k)
    let ψ := (Real.sqrt 3 / 2)⁻¹ • q
    ∃ Y : 𝕄, Yᵀ = Y ∧ Y.trace = 0 ∧
      ψ = harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta Y η) ∧ ‖ψ‖ = ‖Y‖ ∧
      let R := fun η : 𝕋 => degreePart 5 3 F η - selfAKLower Y η
      MemLp R 2 σ ∧
      (∀ W : 𝕄, Wᵀ = W → W.trace = 0 →
        (∫ η : 𝕋, ⟪R η, selfAKLower W η⟫ ∂σ) = 0) := by
  intro b₃ q ψ
  obtain ⟨Y, hy, hz, hp, he, hn⟩ := self_aw_two_cubic (b := F) (hF.comp continuous_subtype_val)
  refine ⟨Y, hy, hz, he, hn, ?_⟩
  intro R
  have iF := self_ak_degree_mem F 3
  have iY := self_ak_lower_mem Y
  refine ⟨iF.sub iY, fun W hw ht => ?_⟩
  have cW : Continuous (selfAKLower W) := (self_axes_tests_continuous W).1
  have hW : degreePart 5 3 (selfAKLower W) =ᵐ[σ] fun η => selfAKLower W η :=
    self_axes_cubic W hw ht
  have iW := self_ak_lower_mem W
  have h : (∫ η : 𝕋, ⟪F η, selfAKLower W η⟫ ∂σ) = (W * Yᵀ).trace := by
    rw [self_ak_pair]
    exact hp W hw ht
  have e : (Y * Wᵀ).trace = (W * Yᵀ).trace := by
    rw [← trace_transpose (Y * Wᵀ), transpose_mul, transpose_transpose]
  simp only [R, inner_sub_left]
  rw [integral_sub (self_ak_inner_integrable iF iW) (self_ak_inner_integrable iY iW),
    self_ak_lower F (selfAKLower W) hF cW hW, h, self_ak_lower_pair Y W hy hz hw ht, e,
    sub_self]

end HarmonicMap
