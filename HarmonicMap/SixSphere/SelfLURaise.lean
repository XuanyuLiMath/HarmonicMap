module

public import HarmonicMap.SixSphere.SelfLAEC
import Mathlib.Tactic.Linarith

/-!
# The raising column of the varying source

III.6B.3 of `main.tex`. Nonnegativity of the symmetric tangential
mass in (EC4) gives the sharp contraction estimate for the raising term.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Uniform bound for the raising projection of a symmetric trace-free matrix. -/
theorem self_lu_raise (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) :
    ‖selfLARaise S a‖ ^ 2 ≤ (3 / 16 * ‖S‖ ^ 2) * ‖a‖ ^ 2 := by
  obtain ⟨hu, hn, -⟩ := self_la_ec S 0 hs ht (by simp) a
  have h : 0 ≤ ∑ k, ‖selfLATangent S a k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hn] at h
  rw [hu]
  linarith only [h]

end HarmonicMap
