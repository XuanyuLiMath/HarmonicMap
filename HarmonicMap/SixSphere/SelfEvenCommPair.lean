module

public import HarmonicMap.SixSphere.SelfEvenCross
public import HarmonicMap.SixSphere.SelfEvenMiddle
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Linarith

/-!
# Mixed pairing through round degree two

III.3C.4, `main.tex` lines 12743–12765. Move one coordinate to the
projected quadratic and use the two polarized rows. The diagonal
correction in each row pairs with the same symmetric entry.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_comm_rows (c : Fin 7 → ℝ) (A B C : Fin 7 → Fin 7 → ℝ) (t : ℝ)
    (hs : ∀ i j, B i j = B j i)
    (hC : ∀ i k, C i k = 2 / 11 * ((c i + c k) * A i k - if i = k then 2 / 7 * t else 0))
    (i j : Fin 7) {x : ℝ}
    (hx : 11 * x = 2 * ((∑ k, C i k * B j k) + ∑ k, C j k * B i k)) :
    x = 4 / 121 * (∑ k, ((c i + c k) * A i k * B j k + (c j + c k) * A j k * B i k)) -
      16 / 847 * t * B i j := by
  have he (r s) : (∑ k, C r k * B s k) =
      2 / 11 * ((∑ k, (c r + c k) * A r k * B s k) - 2 / 7 * t * B s r) := by
    simp only [hC, mul_assoc (2 / 11 : ℝ), sub_mul, ite_mul, zero_mul, ← mul_sum,
      sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [he, he, hs j i] at hx
  rw [sum_add_distrib]
  linarith only [hx]

/-- Two distinct coordinates paired against the quadratic projection of the scalar field. -/
theorem self_even_comm_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (i j : Fin 7) (hij : i ≠ j) :
    let Q := quadraticOp (fun k => sphereMul 6 (e k)) c
    let A := selfEvenEntry e φ
    let B := selfEvenEntry e ψ
    let t := ∑ k, c k * A k k
    let P := (sphericalHarmonic 6 2).starProjection
    ⟪sphereMul 6 (e i) (sphereMul 6 (e j) ψ), P (Q φ)⟫ =
      4 / 121 * (∑ k, ((c i + c k) * A i k * B j k + (c j + c k) * A j k * B i k)) -
        16 / 847 * t * B i j := by
  intro Q A B t P
  have hp : P (Q φ) ∈ sphericalHarmonic 6 2 := Submodule.starProjection_apply_mem _ _
  have hx := self_even_cross e hp hψ i j
  simp only [ite_eq_right hij, zero_add] at hx
  rw [sphereMul_symm, real_inner_comm]
  exact even_comm_rows c A B (selfEvenEntry e (P (Q φ))) t (self_even_entry_symm e ψ)
    (self_even_multiplier_entry e hc hφ) i j hx

end HarmonicMap
