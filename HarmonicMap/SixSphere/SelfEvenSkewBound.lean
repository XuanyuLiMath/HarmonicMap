module

public import HarmonicMap.SixSphere.SelfEvenMixedRaise
public import HarmonicMap.SixSphere.SelfRESpread
public import HarmonicMap.Defs.SelfOdd

/-!
# Fourth projection of the skew multiplier on angular-linear input

III.3C.3, `main.tex` lines 12527–12580. Sum the row estimates and use
the bound on the squared norm of every column of the skew array.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_skew_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (δ : Fin 6 → ℝ) (i : Fin 6) :
    let L := selfRESkew e (selfREArray δ) V
    ‖(sphericalHarmonic 6 4).starProjection (L i.castSucc)‖ ^ 2 ≤
      2 / 143 * ∑ j : Fin 6, (δ i - δ j) ^ 2 * ‖V j.castSucc‖ ^ 2 := by
  intro L
  let b := fun j => δ i - δ j
  have hl : L i.castSucc = ∑ j : Fin 6, b j • sphereMul 6 (e i.castSucc)
      (sphereMul 6 (e j.castSucc) (V j.castSucc)) := by
    unfold L selfRESkew
    rw [Fin.sum_univ_castSucc]
    simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul, add_zero, b]
  rw [hl]
  refine (self_even_mixed_raise e (fun j => V j.castSucc) (fun _ => hV _) (fun _ => hm _)
    b i (sub_self _)).trans_eq ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [(self_even_mixed_mass e (hV j.castSucc)).2 (hm j.castSucc)]
  simp only [mul_pow, ← mul_sum, b]
  ring

private theorem even_skew_average {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (B : Fin 7 → ℝ) (hB : ∀ i, 0 ≤ B i) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    (∑ i : Fin 6, 2 / 143 * ∑ j : Fin 6, (δ i - δ j) ^ 2 * B j.castSucc) ≤
      84 * v / 143 * ∑ j, B j := by
  intro ℓ v δ
  obtain ⟨-, -, hδ, -, hc, -⟩ := self_re_spread hs hl hv'
  have hb (j : Fin 6) : (∑ i, (δ i - δ j) ^ 2) ≤ 42 * v := by
    have he : (∑ i, (δ i - δ j) ^ 2) = 6 * δ j ^ 2 + 7 * v := by
      refine Eq.trans (sum_congr rfl (fun i _ => by ring :
        ∀ i ∈ univ, (δ i - δ j) ^ 2 = (δ j - δ i) ^ 2)) (hc j)
    have hd : δ j ^ 2 ≤ 35 * v / 6 := hδ j
    linarith only [he, hd]
  have hv₀ : 0 ≤ v := hv
  rw [Fin.sum_univ_castSucc (n := 6), mul_add]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (hB _))
  rw [← mul_sum, sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (hb j) (hB j.castSucc)]

/-- The squared raising norm on the entire mixed block is at most `84 v / 143`. -/
theorem self_even_skew_bound (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let L := selfRESkew e (selfREArray δ) V
    (∑ r, ‖(sphericalHarmonic 6 4).starProjection (L r)‖ ^ 2) ≤
      84 * v / 143 * selfOddMass V := by
  intro ℓ v δ L
  have hz : L (Fin.last 6) = 0 := by
    unfold L selfRESkew
    rw [Fin.sum_univ_castSucc]
    simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul,
      sum_const_zero, add_zero]
  rw [Fin.sum_univ_castSucc, hz, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact (sum_le_sum fun i _ => even_skew_row e V hV hm δ i).trans
    (even_skew_average hs hl hv hv' (fun j => ‖V j‖ ^ 2) fun _ => sq_nonneg _)

end HarmonicMap
