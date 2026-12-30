module

public import HarmonicMap.SixSphere.SelfEvenCross
public import HarmonicMap.SixSphere.SelfEvenMixedMass
import HarmonicMap.Sphere.DirStep

/-!
# The first raising on angular-linear quadratics

III.3C.3, `main.tex` lines 12527–12580. Only one product survives
in each contraction of two strong rows. Subtract the first-degree
part before taking the next upward step.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The single column surviving in the product of two strong rows. -/
theorem self_even_mixed_cross (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (hm : ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e φ i j = 0)
    (i j : Fin 6) :
    let T := fun k : Fin 6 => selfEvenEntry e φ k.castSucc (Fin.last 6)
    let P := fun k : Fin 6 => selfEvenEntry e ψ k.castSucc (Fin.last 6)
    11 * ⟪sphereMul 6 (e i.castSucc) φ, sphereMul 6 (e j.castSucc) ψ⟫ =
      (if i = j then ⟪φ, ψ⟫ else 0) + 2 * (T i * P j + T j * P i) ∧
    11 * ⟪dirStep 6 3 (e i.castSucc) φ, dirStep 6 3 (e j.castSucc) ψ⟫ =
      (if i = j then ⟪φ, ψ⟫ else 0) + 2 * (T j * P i - 2 / 9 * (T i * P j)) := by
  intro T P
  have hs (r s : Fin 6) :
      (∑ k, selfEvenEntry e φ r.castSucc k * selfEvenEntry e ψ s.castSucc k) =
        T r * P s := by
    rw [Fin.sum_univ_castSucc]
    have hz (k : Fin 6) : selfEvenEntry e φ r.castSucc k.castSucc = 0 :=
      hm _ _ (by simp only [Fin.castSucc_ne_last])
    simp only [hz, zero_mul, sum_const_zero, zero_add, T, P]
  have h := self_even_cross e hφ hψ i.castSucc j.castSucc
  simp only [hs, Fin.castSucc_inj] at h
  refine ⟨h, ?_⟩
  rw [inner_sphereMul_dirStep (l := 1) _ _ hφ hψ,
    self_even_entry_cross e hφ hψ, hs] at h
  linarith only [h]

/-- Exact norm after raising the first coordinate in a skew row. -/
theorem self_even_mixed_cubic (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 6 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (b : Fin 6 → ℝ) :
    let R := fun j (k : Fin 6) => b j * selfEvenEntry e (V j) k.castSucc (Fin.last 6)
    let U := ∑ j : Fin 6, b j • dirStep 6 3 (e j.castSucc) (V j)
    11 * ‖U‖ ^ 2 = 2 * ((∑ j, ∑ k, R j k ^ 2) + (∑ j, ∑ k, R j k * R k j) -
      2 / 9 * (∑ j, R j j) ^ 2) := by
  intro R U
  let p := fun j : Fin 6 => b j • dirStep 6 3 (e j.castSucc) (V j)
  have he (j k) : 11 * ⟪p j, p k⟫ =
      (if j = k then 2 * ∑ i, R j i ^ 2 else 0) +
        2 * (R j k * R k j - 2 / 9 * (R j j * R k k)) := by
    have h := (self_even_mixed_cross e (hV j) (hV k) (hm j) j k).2
    unfold p
    rw [real_inner_smul_left, real_inner_smul_right, mul_left_comm, mul_left_comm _ (b k), h]
    unfold R
    by_cases hjk : j = k
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl, real_inner_self_eq_norm_sq,
        (self_even_mixed_mass e (hV j)).2 (hm j)]
      simp only [mul_pow, ← mul_sum]
      ring
    · rw [ite_eq_right hjk, ite_eq_right hjk]
      ring
  change 11 * ‖∑ j, p j‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, mul_sum, he, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true]
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul, sq]
  ring

end HarmonicMap
