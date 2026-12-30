module

public import HarmonicMap.SixSphere.SelfEvenSkewCost
public import HarmonicMap.SixSphere.SelfEvenSkewBound
public import HarmonicMap.SixSphere.SelfEvenSkewCancel
public import HarmonicMap.SixSphere.SelfREPairing
public import HarmonicMap.SixSphere.SelfREWeight

/-!
# Projection cost on the mixed degree-two subspace

III.3C.3, `main.tex` lines 12547–12588. After the skew cancellation the
cross term at degree two appears with a positive sign. Both error
bounds use the mass of the entire input.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_skew_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →L[ℝ] E) (h : ℝ) (x y : E) :
    ‖P (x - h • y)‖ ^ 2 = ‖P x‖ ^ 2 -
      2 * h * ⟪P x, P y⟫ + h ^ 2 * ‖P y‖ ^ 2 := by
  rw [map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc 2 h]

/-- Expansion before cancelling the signed pairing of degree four. -/
theorem self_even_skew_expand (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛)
    (b : Fin 7 → Fin 7 → ℝ) (c : Fin 7 → ℝ) (h : ℝ) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e b V
    let F := selfREField e (Matrix.diagonal c) b h V
    let P := fun j => (sphericalHarmonic 6 j).starProjection
    (∑ r, ‖P 4 (F r)‖ ^ 2) = (∑ r, ‖P 4 (Q (V r))‖ ^ 2) +
      2 * h * (-(∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫)) + h ^ 2 * (∑ r, ‖P 4 (L r)‖ ^ 2) := by
  intro Q L F P
  have he (r) : ‖P 4 (F r)‖ ^ 2 = ‖P 4 (Q (V r))‖ ^ 2 -
      2 * h * ⟪P 4 (Q (V r)), P 4 (L r)⟫ + h ^ 2 * ‖P 4 (L r)‖ ^ 2 := by
    unfold F
    rw [self_re_field_diagonal]
    exact even_skew_hilbert (P 4) h (Q (V r)) (L r)
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_neg, ← sub_eq_add_neg]

private theorem even_skew_expand (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r i, selfEvenEntry e (V r) i i = 0)
    (b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i) (c : Fin 7 → ℝ) (h : ℝ) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e b V
    let F := selfREField e (Matrix.diagonal c) b h V
    let P := fun j => (sphericalHarmonic 6 j).starProjection
    (∑ r, ‖P 4 (F r)‖ ^ 2) = (∑ r, ‖P 4 (Q (V r))‖ ^ 2) +
      2 * h * (∑ r, ⟪L r, P 2 (Q (V r))⟫) + h ^ 2 * (∑ r, ‖P 4 (L r)‖ ^ 2) := by
  intro Q L F P
  have hc : (∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫) = -(∑ r, ⟪L r, P 2 (Q (V r))⟫) :=
    self_even_skew_cancel e c b hb V hV hm
  have hp := self_even_skew_expand e V b c h
  change (∑ r, ‖P 4 (F r)‖ ^ 2) = (∑ r, ‖P 4 (Q (V r))‖ ^ 2) +
    2 * h * (-(∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫)) + h ^ 2 * (∑ r, ‖P 4 (L r)‖ ^ 2) at hp
  rw [hc, neg_neg] at hp
  exact hp

/-- Sum of the scalar projection and the two skew costs of (RE9). -/
theorem self_even_skew_projection (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) (a q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 49.48)
    (hd : ∀ i : Fin 6, c i.castSucc + c (Fin.last 6) =
      a - q * (x i.castSucc - (7 - x (Fin.last 6)) / 6)) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let h := (16 : ℝ) * (2 * 2 + 7) / 9
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let F := selfREField e (Matrix.diagonal c) (selfREArray δ) h V
    let P := (sphericalHarmonic 6 4).starProjection
    (∑ r, ‖P (F r)‖ ^ 2) ≤ (∑ r, ‖P (Q (V r))‖ ^ 2) +
      (430 + 84 * h ^ 2 / 143) * v * selfOddMass V := by
  intro ℓ v δ h Q F P
  obtain ⟨h₀, h₂, -⟩ := self_re_spread hs hl hv'
  have hb := (self_re_weight e h₀).2.1
  have h₁ := self_even_skew_cost e V hV hm δ hc a q hd hq hq' hv h₀ h₂
  have h₃ := self_even_skew_bound e V hV hm hs hl hv hv'
  have he := even_skew_expand e V hV (fun r i => hm r i i Iff.rfl) _ hb c h
  refine he.trans_le ?_
  calc
    _ ≤ (∑ r, ‖P (Q (V r))‖ ^ 2) + 430 * v * selfOddMass V +
        h ^ 2 * (84 * v / 143 * selfOddMass V) :=
      add_le_add (add_le_add le_rfl h₁) (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
    _ = _ := by ring

end HarmonicMap
