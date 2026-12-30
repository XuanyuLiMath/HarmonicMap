module

public import HarmonicMap.SixSphere.SelfOddFlip
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Reflection splitting of the fourth projection

III.3C.3, `main.tex` lines 12528–12538. The rotation field intertwines
the last reflection, as does projection onto round degree four. Inputs of
opposite reflection parity therefore give orthogonal projected rows.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_field_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗᵢ[ℝ] E} {x y : E} (he : T x = x) (ho : T y = -y) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hi := T.inner_map_map x y
  rw [he, ho, inner_neg_right] at hi
  rw [norm_add_sq_real]
  linarith only [hi]

variable (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (c : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ)

include hT h₀ hm

/-- The fourth projection of each rotation row commutes with the last reflection. -/
theorem self_even_field_flip (V : Fin 7 → 𝓛) (r : Fin 7) :
    let F := selfREField e (Matrix.diagonal c) (selfREArray δ) h
    let P := (sphericalHarmonic 6 4).starProjection
    T (P (F V r)) = P (F (T ∘ V) r) := by
  intro F P
  unfold P F
  rw [(self_flip_degree e hT h₀ hm 4).2.1, self_odd_flip e hm]
  rfl

/-- The squared fourth projection is additive on opposite reflection parities. -/
theorem self_even_field_norm_add {V U : Fin 7 → 𝓛} (hv : ∀ i, T (V i) = V i)
    (hu : ∀ i, T (U i) = -U i) (r : Fin 7) :
    let F := selfREField e (Matrix.diagonal c) (selfREArray δ) h
    let P := (sphericalHarmonic 6 4).starProjection
    ‖P (F (V + U) r)‖ ^ 2 = ‖P (F V r)‖ ^ 2 + ‖P (F U r)‖ ^ 2 := by
  intro F P
  have ha : F (V + U) r = F V r + F U r := by
    simp only [F, self_re_field_diagonal, selfRESkew, Pi.add_apply, map_add,
      smul_add, sum_add_distrib]
    abel
  have he : T (P (F V r)) = P (F V r) := by
    have ht : T ∘ V = V := funext hv
    exact (self_even_field_flip e hT h₀ hm c δ h V r).trans
      (congrArg (fun X => P (F X r)) ht)
  have ho : T (P (F U r)) = -P (F U r) := self_odd_raise e hT h₀ hm c δ h hu r 4
  rw [ha, map_add]
  exact even_field_pythagoras he ho

end HarmonicMap
