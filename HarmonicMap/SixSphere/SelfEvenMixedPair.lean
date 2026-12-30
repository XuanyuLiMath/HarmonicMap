module

public import HarmonicMap.SixSphere.SelfEvenMixedCross
import HarmonicMap.SixSphere.SelfMomentElevenAxial
import HarmonicMap.SixSphere.SelfRotationEigen
import HarmonicMap.Sphere.DirStep

/-!
# The quadratic correction to the first raising

III.3C.3, `main.tex` lines 12527–12580. Pair the skew row and
the lowered cubic against an arbitrary quadratic. The trace
correction of the latter has coefficient −2/9.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Test the two quadratic parts by the same normalized mixed entries. -/
theorem self_even_mixed_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 6 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (b : Fin 6 → ℝ) (i : Fin 6) (hb : b i = 0)
    {ψ : 𝓛} (hψ : ψ ∈ sphericalHarmonic 6 2) :
    let R := fun j (k : Fin 6) => b j * selfEvenEntry e (V j) k.castSucc (Fin.last 6)
    let U := ∑ j : Fin 6, b j • dirStep 6 3 (e j.castSucc) (V j)
    let L := ∑ j : Fin 6, b j • sphereMul 6 (e i.castSucc) (sphereMul 6 (e j.castSucc) (V j))
    let P := fun k : Fin 6 => selfEvenEntry e ψ k.castSucc (Fin.last 6)
    let t := ∑ j, R j j
    ⟪L, ψ⟫ = 2 / 11 * ((∑ j, R j i * P j) + t * P i) ∧
      ⟪dirStep 6 2 (e i.castSucc) U, ψ⟫ =
        2 / 11 * ((∑ j, R j i * P j) - 2 / 9 * (t * P i)) := by
  intro R U L P t
  have hU : U ∈ sphericalHarmonic 6 3 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (dirStep_mem _ _ _)
  have h₀ (j : Fin 6) :
      b j * (if j = i then ⟪V j, ψ⟫ else 0) = 0 := by
    by_cases h : j = i
    · subst j
      rw [hb, zero_mul]
    · rw [ite_eq_right h, mul_zero]
  have h₁ (j : Fin 6) :
      ⟪b j • sphereMul 6 (e i.castSucc) (sphereMul 6 (e j.castSucc) (V j)), ψ⟫ =
        2 / 11 * (R j i * P j + R j j * P i) := by
    rw [real_inner_smul_left, sphereMul_symm]
    have h := congrArg (b j * ·) (self_even_mixed_cross e (hV j) hψ (hm j) j i).1
    dsimp only at h
    rw [mul_add, h₀] at h
    unfold R P
    linarith only [h]
  have h₂ (j : Fin 6) :
      ⟪b j • dirStep 6 3 (e j.castSucc) (V j), dirStep 6 3 (e i.castSucc) ψ⟫ =
        2 / 11 * (R j i * P j - 2 / 9 * (R j j * P i)) := by
    rw [real_inner_smul_left]
    have h := congrArg (b j * ·) (self_even_mixed_cross e (hV j) hψ (hm j) j i).2
    dsimp only at h
    rw [mul_add, h₀] at h
    unfold R P
    linarith only [h]
  rw [self_moment_eleven_adjoint _ hU hψ]
  unfold L U t
  simp only [sum_inner, h₁, h₂, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_mul, and_self]

end HarmonicMap
