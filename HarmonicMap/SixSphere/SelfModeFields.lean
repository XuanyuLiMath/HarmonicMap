module

public import HarmonicMap.SixSphere.SelfModeEigenfield
import HarmonicMap.SixSphere.SelfModeSpectrum

/-!
# Smooth eigenfields for the three angular spaces

III.2C.1, `main.tex` lines 11214–11248. The raising and lowering
images and the tangential kernel have pointwise eigenrelations,
with the degree-zero endpoint included in the raising image.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- The raising image consists of eigenfields of eigenvalue minus the vector degree. -/
theorem self_mode_raise_field (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) :
    ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∀ a, ⇑(degreeStep 5 i a φ) =ᵐ[σ] fun η => B η a) ∧
      ∀ η : 𝕋, currentOperator B η = (-(i : ℝ)) • B η := by
  apply self_mode_eigenfield (b := fun a => degreeStep 5 i a φ) (fun a => degreeStep_mem i a φ)
  intro B hB hb a
  cases i with
  | zero => simp only [self_mode_rotation_zero hB a, Nat.cast_zero, neg_zero, zero_smul]
  | succ i =>
    have h := self_mode_spectrum i hB hφ ((sphericalHarmonic 5 i).zero_mem)
      (N := fun _ => 0) (by simp) (by simpa using hb) a
    simpa only [Nat.cast_succ, map_zero, smul_zero, add_zero] using h

/-- The lowering image has eigenvalue four more than the vector degree. -/
theorem self_mode_lower_field (i : ℕ) {ψ : 𝓛} (hψ : ψ ∈ sphericalHarmonic 5 i) :
    ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∀ a, ⇑(degreeStep 5 (i + 1) a ψ) =ᵐ[σ] fun η => B η a) ∧
      ∀ η : 𝕋, currentOperator B η = ((i : ℝ) + 5) • B η := by
  apply self_mode_eigenfield (b := fun a => degreeStep 5 (i + 1) a ψ)
    (fun a => degreeStep_mem (i + 1) a ψ)
  intro B hB hb a
  have h := self_mode_spectrum i hB ((sphericalHarmonic 5 (i + 2)).zero_mem) hψ
    (N := fun _ => 0) (by simp) (by simpa using hb) a
  simpa only [map_zero, smul_zero, zero_add, add_zero] using h

/-- Every tangential vector harmonic of positive degree has eigenvalue one. -/
theorem self_mode_tangent_field (i : ℕ) {N : Fin 6 → 𝓛}
    (hN : ∀ k, N k ∈ sphericalHarmonic 5 (i + 1))
    (ht : (∑ k, sphereMul 5 (EuclideanSpace.single k 1) (N k)) = 0) :
    ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∀ a, ⇑(N a) =ᵐ[σ] fun η => B η a) ∧
      ∀ η : 𝕋, currentOperator B η = (1 : ℝ) • B η := by
  apply self_mode_eigenfield hN
  intro B hB hb a
  have h := self_mode_spectrum i hB ((sphericalHarmonic 5 (i + 2)).zero_mem)
    ((sphericalHarmonic 5 i).zero_mem) ht (by simpa using hb) a
  simpa only [map_zero, smul_zero, zero_add, one_smul] using h

end HarmonicMap
