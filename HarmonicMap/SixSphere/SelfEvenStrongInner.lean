module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.Defs.DirStep
import HarmonicMap.SixSphere.SelfEvenCross
import HarmonicMap.SixSphere.SelfEvenStrongProduct
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The skew pairing of strong quadratics

III.3C.4, `main.tex` lines 12717–12763. The last source row and column
vanish, so the six-axis matrices retain the full mass. The two coordinate
products give the two summands in the strong product estimate.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem strong_inner_last (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hz : dirStep 6 1 (e (Fin.last 6)) φ = 0)
    (i : Fin 7) : selfEvenEntry e φ i (Fin.last 6) = 0 := by
  have h := (self_even_entry e hφ (Fin.last 6) i).2
  rw [hz, map_zero, norm_zero, zero_pow (by decide)] at h
  rw [self_even_entry_symm]
  apply sq_eq_zero_iff.mp
  linarith only [h]

private theorem strong_inner_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {V : Fin 7 → 𝓛} (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, dirStep 6 1 (e (Fin.last 6)) (V r) = 0) :
    (∑ r, ∑ i : Fin 6, ∑ k : Fin 6, selfEvenEntry e (V r) i.castSucc k.castSucc ^ 2) =
      selfOddMass V := by
  refine sum_congr rfl fun r _ => ?_
  have h (j) := strong_inner_last e (hV r) (hz r) j
  have h' (j) : selfEvenEntry e (V r) (Fin.last 6) j = 0 :=
    (self_even_entry_symm _ _ _ _).trans (h j)
  rw [← self_even_entry_mass e (hV r)]
  simp only [Fin.sum_univ_castSucc (n := 6), h, h', zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, add_zero]

private theorem strong_inner_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (hz : dirStep 6 1 (e (Fin.last 6)) φ = 0) {i j : Fin 6} (hij : i ≠ j) :
    ⟪ψ, sphereMul 6 (e i.castSucc) (sphereMul 6 (e j.castSucc) φ)⟫ =
      2 / 11 * ∑ k : Fin 6,
        (selfEvenEntry e φ j.castSucc k.castSucc * selfEvenEntry e ψ i.castSucc k.castSucc +
          selfEvenEntry e φ i.castSucc k.castSucc * selfEvenEntry e ψ j.castSucc k.castSucc) := by
  have h := self_even_cross e hφ hψ j.castSucc i.castSucc
  simp only [ite_eq_right ((Fin.castSucc_injective 6).ne hij.symm), zero_add,
    Fin.sum_univ_castSucc (n := 6), strong_inner_last e hφ hz, zero_mul, add_zero] at h
  rw [← sphereMul_symm, real_inner_comm]
  simp only [sum_add_distrib]
  linarith only [h]

/-- The skew multiplier paired against any strong field of degree two. -/
theorem self_even_strong_inner (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (δ : Fin 6 → ℝ) {v : ℝ} (hv : 0 ≤ v) (hδ : ∑ i, δ i = 0)
    (h₂ : ∑ i, δ i ^ 2 = 7 * v) (hw : ∀ i j, (δ i - δ j) ^ 2 ≤ 14 * v)
    (A G : Fin 7 → 𝓛) (hA : ∀ r, A r ∈ sphericalHarmonic 6 2)
    (hG : ∀ r, G r ∈ sphericalHarmonic 6 2)
    (hzA : ∀ r, dirStep 6 1 (e (Fin.last 6)) (A r) = 0)
    (hzG : ∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) :
    |∑ r, ⟪A r, selfRESkew e (selfREArray δ) G r⟫| ≤
      2 / 11 * Real.sqrt (56 * v) * Real.sqrt (selfOddMass G) * Real.sqrt (selfOddMass A) := by
  let F := fun r (j k : Fin 6) => selfEvenEntry e (G r) j.castSucc k.castSucc
  let B := fun r (j k : Fin 6) => selfEvenEntry e (A r) j.castSucc k.castSucc
  have he : (∑ r, ⟪A r, selfRESkew e (selfREArray δ) G r⟫) =
      2 / 11 * ∑ i : Fin 6, ∑ j : Fin 6, (δ i - δ j) * ∑ k,
        (F j.castSucc j k * B i.castSucc i k + F j.castSucc i k * B i.castSucc j k) := by
    simp only [selfRESkew, inner_sum, real_inner_smul_right]
    simp only [Fin.sum_univ_castSucc (n := 6), selfREArray, Fin.lastCases_last,
      Fin.lastCases_castSucc, zero_mul, sum_const_zero, add_zero]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rw [sub_self, zero_mul, zero_mul, mul_zero]
    rw [strong_inner_pair e (hG j.castSucc) (hA i.castSucc) (hzG j.castSucc) hij, mul_left_comm]
  have hc := self_even_strong_product_cs hv hδ h₂ hw F B
  have hf : (∑ r, ∑ j, ∑ k, F r j k ^ 2) = selfOddMass G := strong_inner_mass e hG hzG
  have hb : (∑ r, ∑ j, ∑ k, B r j k ^ 2) = selfOddMass A := strong_inner_mass e hA hzA
  rw [hf, hb] at hc
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 11),
    mul_assoc (2 / 11 : ℝ) _ (Real.sqrt (selfOddMass G)), mul_assoc (2 / 11 : ℝ)]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end HarmonicMap
