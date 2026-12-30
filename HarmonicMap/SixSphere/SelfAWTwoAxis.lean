module

public import HarmonicMap.SixSphere.SelfModeMatrix
import HarmonicMap.Sphere.DirStep
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quadratic axis of the degree-two interaction

III.2B.3 and III.4C.3, `main.tex` lines 11160–11165 and 14808–14818. The projected quadratic of a
symmetric trace-free matrix on the angular five-sphere has the norm of the matrix.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Projecting the normalized quadratic of a symmetric trace-free matrix preserves its norm. -/
theorem self_aw_two_isometry (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let θ := harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
    ‖θ‖ = ‖T‖ ∧ (⇑θ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) := by
  intro θ
  obtain ⟨φ, hp, he, hn⟩ := self_mode_matrix T hs ht
  have hθ : θ = φ := (harmonicProj_of_ae_eq he.symm).trans
    (Submodule.starProjection_eq_self_iff.mpr hp)
  rw [hθ]
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn, he⟩

end HarmonicMap
