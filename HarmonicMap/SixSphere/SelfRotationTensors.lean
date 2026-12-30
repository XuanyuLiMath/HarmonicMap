module

public import HarmonicMap.SixSphere.SelfRotationColumn
public import HarmonicMap.SixSphere.SelfRotationCost
import Mathlib.Tactic.Linarith

/-!
# Quadratic and fourth-degree tensors

III.1.18, `main.tex` lines 8760–8818. Sum the six symmetrized
contributions over the target index using Cauchy–Schwarz. The
two restricted masses are retained explicitly.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "I" => Fin 7

/-- The array version of the quadratic to fourth-degree estimate (SN3).
The coefficients of the off-diagonal pairs are kept for later applications. -/
theorem self_rotation_tensors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : I → I → ℝ} (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hl : ∀ i, b i (Fin.last 6) = 0) (F : I → I → I → E)
    (G : I → I → I → I → I → E)
    (hs : ∀ i c d, F i c d = F i d c)
    (hG₁ : ∀ i a b c d, G i a b c d = G i b a c d)
    (hG₂ : ∀ i a b c d, G i a b c d = G i a c b d)
    (hG₃ : ∀ i a b c d, G i a b c d = G i a b d c) :
    let J := ∑ h, ∑ i, ∑ c, ∑ d, b i h * ⟪F i c d, G h h i c d⟫
    let M := ∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2
    let H := ∑ i, ∑ l ∈ univ.erase (Fin.last 6), ∑ d, ‖F i l d‖ ^ 2
    let W := ∑ i, ∑ h, ∑ l, (if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
      (b i h ^ 2 + b i l ^ 2) * ‖F i h l‖ ^ 2 else 0)
    J ^ 2 ≤ (M + 2 * H + W) / 12 * ∑ h, ∑ a, ∑ i, ∑ c, ∑ d, ‖G h a i c d‖ ^ 2 := by
  intro J M H W
  let X := fun h i c d => b i h • F i c d
  let S := fun h => (∑ i, ∑ c, ∑ d, ‖X h i c d‖ ^ 2) +
    2 * ((∑ i, ∑ l, ∑ d, ⟪X h i l d, X h l i d⟫) + ∑ i, ∑ d, ‖X h i h d‖ ^ 2) +
    2 * ∑ i, ∑ l, ⟪X h i h l, X h l h i⟫
  let U := fun h => ∑ a, ∑ i, ∑ c, ∑ d, ‖G h a i c d‖ ^ 2
  have hU (h) : 0 ≤ U h := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hcol (h : I) := self_rotation_column h (X h) (G h)
    (fun c d => by simp [X, show b h h = 0 by linarith only [hb h h]])
    (fun i c d => by unfold X; rw [hs i c d]) (hG₁ h) (hG₂ h) (hG₃ h)
  have hS : ∑ h, S h ≤ M + 2 * H + W := self_rotation_cost hb hb' hl F hs
  refine le_trans (b := (∑ h, S h / 12) * ∑ h, U h) ?_ ?_
  · unfold J
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun h _ => div_nonneg (show 0 ≤ S h from (hcol h).1) (by norm_num))
      (fun h _ => hU h) fun h _ => ?_
    simp_rw [← real_inner_smul_left]
    exact (hcol h).2
  · rw [← sum_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hS (by norm_num))
      (sum_nonneg fun h _ => hU h)

end HarmonicMap
