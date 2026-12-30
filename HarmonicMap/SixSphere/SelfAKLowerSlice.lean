module

public import HarmonicMap.SixSphere.SelfAKLowerSplit
import Mathlib.Topology.TietzeExtension

/-!
# Lowering decomposition on a spherical slice

III.5A.1 of `main.tex`. Only continuity on the sphere is needed. Extend to the
ambient space and identify all projections before using the splitting.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Continuous spherical data have the same lowering decomposition as an ambient extension. -/
theorem self_ak_lower_slice (F : 𝔽 → 𝔽) (hF : Continuous (fun η : 𝕋 => F η)) :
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
  let : TietzeExtension.{0} 𝔽 :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 6 => ℝ))
  let f : C(𝕋, 𝔽) := ⟨fun η => F η, hF⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere : IsClosed 𝕋) f
  have eq (η : 𝕋) : g η = F η := DFunLike.congr_fun hg η
  have ep : degreePart 5 3 g = degreePart 5 3 F := by
    unfold degreePart
    simp_rw [eq]
  have h := self_ak_lower_split g g.continuous
  rw [ep] at h
  simp_rw [eq] at h
  exact h

end HarmonicMap
