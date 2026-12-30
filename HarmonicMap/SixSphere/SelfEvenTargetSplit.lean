module

public import HarmonicMap.Defs.SelfEvenForm
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfREPairing

/-!
# Splitting the even form by target coordinates

III.3C.4, `main.tex` lines 12600–12629. The skew array has zero last
row and column, so the field preserves the two target blocks before
the fourth harmonic is projected out.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The rotation field commutes with both target projections. -/
theorem self_even_field_target (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (c : Fin 7 → ℝ) (δ : Fin 6 → ℝ) (h : ℝ) (V : Fin 7 → 𝓛) :
    let F := selfREField e (Matrix.diagonal c) (selfREArray δ) h
    F (selfStrongTarget V) = selfStrongTarget (F V) ∧
    F (selfWeakTarget V) = selfWeakTarget (F V) := by
  intro F
  have ha (r) : selfRESkew e (selfREArray δ) (selfStrongTarget V) r =
      selfRESkew e (selfREArray δ) V r := by
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = Fin.last 6
    · subst k
      simp only [selfREArray, Fin.lastCases_last, zero_smul]
    · rw [show selfStrongTarget V k = V k from ite_eq_right hk]
  have hb : selfRESkew e (selfREArray δ) V (Fin.last 6) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    induction k using Fin.lastCases <;>
      simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul]
  have hw (r) : selfRESkew e (selfREArray δ) (selfWeakTarget V) r = 0 := by
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = Fin.last 6
    · subst k
      simp only [selfREArray, Fin.lastCases_last, zero_smul]
    · rw [show selfWeakTarget V k = 0 from ite_eq_right hk, map_zero, map_zero, smul_zero]
  constructor
  · funext r
    unfold F
    rw [self_re_field_diagonal, ha]
    by_cases hr : r = Fin.last 6
    · subst r
      simp only [selfStrongTarget, ite_true, hb, map_zero, smul_zero, sub_zero]
    · simp only [selfStrongTarget, ite_eq_right hr, self_re_field_diagonal]
  · funext r
    unfold F
    rw [self_re_field_diagonal, hw, smul_zero, sub_zero]
    by_cases hr : r = Fin.last 6
    · subst r
      simp only [selfWeakTarget, ite_true, self_re_field_diagonal, hb, smul_zero, sub_zero]
    · simp only [selfWeakTarget, ite_eq_right hr, map_zero]

private theorem even_target_rows (b : 𝓛 → ℝ) (hb : b 0 = 0) (U : Fin 7 → 𝓛) :
    (∑ r, b (U r)) = (∑ r, b (selfStrongTarget U r)) + ∑ r, b (selfWeakTarget U r) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold selfStrongTarget selfWeakTarget
  split <;> simp only [hb, zero_add, add_zero]

private theorem even_target_base_zero (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) : selfEvenBase e x 0 = 0 := by
  have he (i j) : selfEvenEntry e 0 i j = 0 := by
    unfold selfEvenEntry
    refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ξ hz
    simp only [hz, Pi.zero_apply, mul_zero]
  simp [selfEvenBase, he]

private theorem even_target_difference (a b : 𝓛 → ℝ) (ha : a 0 = 0) (hb : b 0 = 0)
    (F : (Fin 7 → 𝓛) → Fin 7 → 𝓛) (V : Fin 7 → 𝓛) (d : ℝ)
    (hF : F (selfStrongTarget V) = selfStrongTarget (F V) ∧
      F (selfWeakTarget V) = selfWeakTarget (F V)) :
    let G := fun U : Fin 7 → 𝓛 => (∑ r, a (U r)) - (∑ r, b (F U r)) / d
    G V = G (selfStrongTarget V) + G (selfWeakTarget V) := by
  intro G
  unfold G
  rw [hF.1, hF.2, even_target_rows a ha V, even_target_rows b hb (F V), add_div,
    add_sub_add_comm]

/-- The even form is the sum of its strong and weak target contributions. -/
theorem self_even_target_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (V : Fin 7 → 𝓛) :
    selfEvenForm e x V =
      selfEvenForm e x (selfStrongTarget V) + selfEvenForm e x (selfWeakTarget V) := by
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
  let W := fun i => J * (1 - x i) + selfREWeight δ i
  let h := (16 : ℝ) * (2 * 2 + 7) / 9
  exact even_target_difference (selfEvenBase e x)
    (fun φ => ‖(sphericalHarmonic 6 4).starProjection φ‖ ^ 2)
    (even_target_base_zero e x) (by simp)
    (selfREField e (Matrix.diagonal W) (selfREArray δ) h) V (27.636 + 20.5 * Real.sqrt v)
    (self_even_field_target e W δ h V)

end HarmonicMap
