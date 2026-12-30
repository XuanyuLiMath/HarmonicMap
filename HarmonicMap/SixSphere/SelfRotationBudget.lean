module

public import HarmonicMap.SixSphere.SelfRotationWeight
public import HarmonicMap.SixSphere.SelfConcentration

/-!
# Weighted cost of the quadratic tensor

III.1.18, `main.tex` lines 8793–8818. Apply the trace estimate to
each target component and retain a variable lower bound on the
sixth axis for the partial swaps.
-/

open Finset

public section

namespace HarmonicMap

local notation "I" => Fin 7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : I → ℝ}

private theorem rotation_trace (hx : Antitone x) (hx0 : 0 ≤ x 6)
    (hs : ∑ i, x i = 7) (hd : spread x ≤ 0.25)
    (C : I → I → E) (hsymm : ∀ i j, C i j = C j i) (htr : ∑ i, C i i = 0) :
    0.135 * (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ ∑ i, x i * ∑ j, ‖C i j‖ ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.135 : ℝ) ≤ 0.1351)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)) ?_
  refine self_trace_rayleigh hx ?_ C hsymm htr
  intro hp
  obtain ⟨u, v, c, hu, hv, hc, h₁, h₂⟩ :=
    self_reciprocal_rows.2.2.2.1 (0.1351 - x 6) (sub_pos.mpr hp) (sub_le_self _ hx0)
  exact self_reciprocal_bound hs hd hp hu hv hc h₁ h₂

omit [InnerProductSpace ℝ E] in
private theorem rotation_partial_weight (hx : Antitone x) (hx0 : 0 ≤ x 6)
    {m : ℝ} (hm : m ≤ x 5) (F : I → I → I → E) :
    m * (∑ i, ∑ c ∈ univ.erase (Fin.last 6), ∑ d, ‖F i c d‖ ^ 2) ≤
      ∑ i, ∑ c, x c * ∑ d, ‖F i c d‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_erase_add _ (fun c => x c * ∑ d, ‖F i c d‖ ^ 2) (mem_univ (Fin.last 6)), mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun c hc => ?_) (mul_nonneg hx0
    (sum_nonneg fun _ _ => sq_nonneg _))
  have hle : c ≤ (5 : I) := by
    have hlt := lt_of_le_of_ne (Fin.le_last c) (mem_erase.mp hc).1
    exact Nat.le_of_lt_succ hlt
  exact mul_le_mul_of_nonneg_right (hm.trans (hx hle)) (sum_nonneg fun _ _ => sq_nonneg _)

private theorem rotation_budget_scalar {M H W n θ m : ℝ}
    (hm : 0 < m) (hM : M = 2 / 63 * n) (hH : m * H ≤ 2 / 63 * (θ * n))
    (hW : W ≤ 1.33 * (2 / 63 * (θ * n) - 0.135 * M)) :
    63 / 2 * (M + 2 * H + W) ≤ (1 + 2 * θ / m + 1.33 * (θ - 0.135)) * n := by
  have h := (le_div_iff₀' hm).mpr hH
  rw [div_eq_mul_inv _ m] at h ⊢
  linarith only [hM, h, hW]

/-- The three contributions to the symmetrized cost at the normalizations
of the lowering operators. -/
theorem self_rotation_budget (hx : Antitone x) (hx0 : 0 ≤ x 6) (h₆ : 0.53 ≤ x 5)
    (hs : ∑ i, x i = 7) (hd : spread x ≤ 0.25) {m : ℝ} (hm : 0 < m) (hm' : m ≤ x 5)
    {b : I → I → ℝ} (hb : ∀ i h l, h ≠ l → h ≠ Fin.last 6 → l ≠ Fin.last 6 →
      b i h ^ 2 + b i l ^ 2 ≤ 1.33 * ((x h + x l) / 2 - 0.135))
    (F : I → I → I → E) (hsymm : ∀ i c d, F i c d = F i d c) (htr : ∀ i, ∑ c, F i c c = 0)
    {n θ : ℝ} (hn : (∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2) = 2 / 63 * n)
    (hθ : (∑ i, ∑ c, x c * ∑ d, ‖F i c d‖ ^ 2) = 2 / 63 * (θ * n)) :
    let M := ∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2
    let H := ∑ i, ∑ l ∈ univ.erase (Fin.last 6), ∑ d, ‖F i l d‖ ^ 2
    let W := ∑ i, ∑ h, ∑ l, (if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
      (b i h ^ 2 + b i l ^ 2) * ‖F i h l‖ ^ 2 else 0)
    63 / 2 * (M + 2 * H + W) ≤ (1 + 2 * θ / m + 1.33 * (θ - 0.135)) * n := by
  intro M H W
  refine rotation_budget_scalar hm hn ((rotation_partial_weight hx hx0 hm' F).trans_eq hθ) ?_
  have h := sum_le_sum (s := univ) fun i _ =>
    self_rotation_weight hx hx0 h₆ (rotation_trace hx hx0 hs hd) (F i) (hsymm i) (htr i) (hb i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, hθ] at h
  exact h

end HarmonicMap
