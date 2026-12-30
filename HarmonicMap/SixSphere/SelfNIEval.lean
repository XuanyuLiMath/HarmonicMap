module

public import HarmonicMap.Defs.SelfNI
public import HarmonicMap.Defs.SelfLS
import HarmonicMap.SixSphere.SelfLAEV
import HarmonicMap.SixSphere.SelfLAProductPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The six angular products against the fixed shift

III.7B.5–7 of `main.tex`. Apply (EV8) to the raising and tangential
components, with the skew field in the first slot of the pairing.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Evaluate the angular pairing of the six varying rows with the fixed shift. -/
theorem self_ni_eval (S : 𝕄) (h : ℝ) (T N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hr : Tᵀ = T) (hu : T.trace = 0) (hn : Nᵀ = -N) (U M H A : 𝔽) (c : ℝ) (Y J K : 𝔽) :
    selfLSPair (selfLSRows h T N U M H A c) (selfLSLine Y, selfLARaise S J, selfLATangent S K) =
      selfNIEval S h T N (U + H) ((1 + c) • U + (12 : ℝ) • M + (7 : ℝ) • H + A)
        (U - H + (c / 45) • (U + (20 : ℝ) • M) + (1 / 5 : ℝ) • A)
        (U - (3 : ℝ) • M + (2 : ℝ) • H - (c / 9) • (U + (5 : ℝ) • M) - (2 / 3 : ℝ) • A)
        (U + (4 : ℝ) • M + (5 : ℝ) • H) (U - M) Y J K := by
  have hline (x y : 𝔽) : ⟪selfLSLine x, selfLSLine y⟫ = ⟪x, y⟫ := by
    unfold selfLSLine
    rw [real_inner_smul_left, real_inner_smul_right, self_la_linear_pair, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num)]
    ring
  have hsym (x y : 𝔽) :
      ⟪selfLARaise T x, selfLARaise S y⟫ = selfNIRaise S T x y ∧
      (∑ i, ⟪selfLATangent T x i, selfLATangent S y i⟫) = selfNITangent S T x y := by
    unfold selfNIRaise selfNITangent
    rw [real_inner_comm (toEuclideanLin T y) (toEuclideanLin S x),
      real_inner_comm (toEuclideanLin T x) (toEuclideanLin S y)]
    exact self_la_ev_symmetric T S hr hu hs ht x y
  have hskew (x y : 𝔽) :
      (∑ i, ⟪selfLATangent N x i, selfLATangent S y i⟫) = selfNISkew S N x y := by
    refine Eq.trans ?_ (self_la_ev_skew S N hs ht hn y x)
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  simp only [selfLSRows, selfLSPair, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
  rw [hline, (hsym _ J).1, (hsym _ K).2, hskew]
  unfold selfNIEval
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  ring

end HarmonicMap
