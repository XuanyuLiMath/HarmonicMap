module

public import HarmonicMap.SixSphere.SelfEvenMixedPair
public import HarmonicMap.SixSphere.SelfEvenMiddle
public import HarmonicMap.SixSphere.SelfEvenSkewTrace

/-!
# Pairing a skew row with the scalar quadratic projection

III.3C.3, `main.tex` lines 12547–12580. The scalar projection acts
by a diagonal weight on the mixed entries. The two orders in the
pairing give a difference of weights and hence a squared deviation.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_skew_mixed_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (δ : Fin 6 → ℝ) {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) (a q : ℝ)
    (hd : ∀ i : Fin 6, c i.castSucc + c (Fin.last 6) = a - q * δ i) (i : Fin 6) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e (selfREArray δ) V
    let A := fun i j : Fin 6 => selfEvenEntry e (V i.castSucc) j.castSucc (Fin.last 6)
    let D := fun j => a - q * δ j
    ⟪L i.castSucc, (sphericalHarmonic 6 2).starProjection (Q (V i.castSucc))⟫ =
      4 / 121 * ∑ j, (δ i - δ j) * (A j i * (D j * A i j) + A j j * (D i * A i i)) := by
  intro Q L A D
  let ψ := (sphericalHarmonic 6 2).starProjection (Q (V i.castSucc))
  have hψ : ψ ∈ sphericalHarmonic 6 2 := Submodule.starProjection_apply_mem _ _
  let b := fun j => δ i - δ j
  let R := fun (j k : Fin 6) => b j * A j k
  let p := fun k : Fin 6 => selfEvenEntry e ψ k.castSucc (Fin.last 6)
  have hp (k) : p k = 2 / 11 * (D k * A i k) := by
    unfold p ψ Q
    rw [self_even_multiplier_entry e hc (hV _)]
    simp only [Fin.castSucc_ne_last, ite_false, sub_zero, hd, D, A]
  have hl : L i.castSucc = ∑ j : Fin 6, b j • sphereMul 6 (e i.castSucc)
      (sphereMul 6 (e j.castSucc) (V j.castSucc)) := by
    unfold L selfRESkew
    rw [Fin.sum_univ_castSucc]
    simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul, add_zero, b]
  have he : ⟪L i.castSucc, ψ⟫ =
      2 / 11 * ((∑ j, R j i * p j) + (∑ j, R j j) * p i) := by
    rw [hl]
    exact (self_even_mixed_pair e (fun j => V j.castSucc) (fun _ => hV _) (fun _ => hm _)
      b i (sub_self _) hψ).1
  rw [he, sum_mul, ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hp, hp]
  unfold R b
  ring

/-- The summed scalar-skew pairing in degree two. -/
theorem self_even_skew_mixed (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (δ : Fin 6 → ℝ) {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) (a q : ℝ)
    (hd : ∀ i : Fin 6, c i.castSucc + c (Fin.last 6) = a - q * δ i) (hq : 0 ≤ q) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e (selfREArray δ) V
    let A := fun i j : Fin 6 => selfEvenEntry e (V i.castSucc) j.castSucc (Fin.last 6)
    |∑ r, ⟪L r, (sphericalHarmonic 6 2).starProjection (Q (V r))⟫| ≤
      4 / 121 * (q / 2 * Real.sqrt (∑ i, ∑ j, (δ i - δ j) ^ 4) * (∑ i, ∑ j, A i j ^ 2)) := by
  intro Q L A
  let D := fun j => a - q * δ j
  have hz : L (Fin.last 6) = 0 := by
    unfold L selfRESkew
    rw [Fin.sum_univ_castSucc]
    simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, zero_smul,
      sum_const_zero, add_zero]
  have he (i : Fin 6) :
      ⟪L i.castSucc, (sphericalHarmonic 6 2).starProjection (Q (V i.castSucc))⟫ =
        4 / 121 * ∑ j, (δ i - δ j) * (A j i * (D j * A i j) + A j j * (D i * A i i)) :=
    even_skew_mixed_row e V hV hm δ hc a q hd i
  rw [Fin.sum_univ_castSucc, hz, inner_zero_left, add_zero,
    sum_congr rfl (fun i _ => he i), ← mul_sum, abs_mul, abs_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 4 / 121)]
  exact mul_le_mul_of_nonneg_left (self_even_skew_trace δ A a q hq) (by norm_num)

end HarmonicMap
