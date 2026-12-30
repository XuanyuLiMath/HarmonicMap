module

public import HarmonicMap.Defs.SelfRE
public import HarmonicMap.SixSphere.SelfEvenStrongFourth

/-!
# Radial fourth projection paired with a strong skew row

III.3C.4, `main.tex` lines 12717–12763. The last row and column
of the skew array vanish, so each remaining coordinate product
has the same signed fourth pairing.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The fourth pairing with a strong skew row and the squared norm of the radial lift. -/
theorem self_even_strong_skew (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (δ : Fin 6 → ℝ)
    (A G : Fin 7 → 𝓛) (hA : ∀ r, A r ∈ sphericalHarmonic 6 2)
    (hG : ∀ r, G r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, dirStep 6 1 (e (Fin.last 6)) (A r) = 0)
    (hw : ∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) :
    let P := (sphericalHarmonic 6 4).starProjection
    let L := selfRESkew e (selfREArray δ) G
    let M := sphereMul 6 (e (Fin.last 6))
    ∀ r, ⟪P (M (M (A r))), P (L r)⟫ = (-2 / 143) * ⟪A r, L r⟫ ∧
      ‖P (M (M (A r)))‖ ^ 2 = 20 / 1573 * ‖A r‖ ^ 2 := by
  intro P L M r
  have hp (s i : Fin 7) (j k : Fin 6) :=
    self_even_strong_fourth (e (Fin.last 6)) (e j.castSucc) (e k.castSucc)
      (e.norm_eq_one _) (e.orthonormal.2 (Fin.castSucc_ne_last j).symm)
      (e.orthonormal.2 (Fin.castSucc_ne_last k).symm) (hA s) (hG i) (hz s) (hw i)
  refine ⟨?_, (hp r r 0 0).2⟩
  unfold L selfRESkew
  rw [map_sum, inner_sum, inner_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [selfREArray, Fin.lastCases_last, zero_smul, map_zero, inner_zero_right, mul_zero]
  | cast i =>
    induction r using Fin.lastCases with
    | last =>
      simp only [selfREArray, Fin.lastCases_castSucc, Fin.lastCases_last, zero_smul, map_zero,
        inner_zero_right, mul_zero]
    | cast r =>
      simp only [map_smul, real_inner_smul_right]
      rw [mul_left_comm (-2 / 143 : ℝ)]
      exact congrArg (selfREArray δ i.castSucc r.castSucc * ·) (hp r.castSucc i.castSucc r i).1

end HarmonicMap
