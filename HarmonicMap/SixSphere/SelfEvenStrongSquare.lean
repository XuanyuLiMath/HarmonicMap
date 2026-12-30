module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfEvenStrongAction
public import HarmonicMap.SixSphere.SelfEvenStrongSkew

/-!
# Squared norm of the fourth skew projection on the strong block

III.3C.4, `main.tex` lines 12707–12763. Expand the zonal and strong
rows before summing. The fourth pairing retains the sign of the
radial coefficient −2/143.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem strong_square_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c : ℝ) :
    ‖y + c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * c * ⟪x, y⟫ := by
  rw [add_comm y, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, ← mul_assoc, add_right_comm]

private theorem strong_square_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D Y : Fin 7 → E) (c : ℝ)
    (he : ∀ r, C r = B r + c • D r)
    (hs : ∀ r, ⟪D r, B r⟫ = (-2 / 143) * ⟪A r, Y r⟫ ∧
      ‖D r‖ ^ 2 = 20 / 1573 * ‖A r‖ ^ 2) :
    (∑ r, ‖C r‖ ^ 2) =
      c ^ 2 * (20 / 1573 * ∑ r, ‖A r‖ ^ 2) + (∑ r, ‖B r‖ ^ 2) +
        2 * c * ((-2 / 143) * ∑ r, ⟪A r, Y r⟫) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [he, strong_square_norm, (hs r).2, (hs r).1]

/-- Exact zonal, strong and mixed terms of the fourth projected skew square. -/
theorem self_even_strong_square (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (δ : Fin 6 → ℝ)
    (V U : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 0)
    (hU : ∀ r, ⇑(U r) =ᵐ[μ] fun ξ => V r ξ *
      (Real.sqrt 147 / 2 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7)))
    (G : Fin 7 → 𝓛) (hG : ∀ r, G r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) :
    let A := selfRESkew e (selfREArray δ) V
    let L := selfRESkew e (selfREArray δ)
    let P := (sphericalHarmonic 6 4).starProjection
    (∑ r, ‖P (L (G + U) r)‖ ^ 2) =
      (Real.sqrt 147 / 2) ^ 2 * (20 / 1573 * selfOddMass A) + (∑ r, ‖P (L G r)‖ ^ 2) +
        2 * (Real.sqrt 147 / 2) * ((-2 / 143) * ∑ r, ⟪A r, L G r⟫) := by
  intro A L P
  let M := sphereMul 6 (e (Fin.last 6))
  have ha := self_even_strong_mean e δ hV
  have hs := self_even_strong_skew e δ A G (fun i => (ha i).1) hG (fun i => (ha i).2) hz
  have he (r) : P (L (G + U) r) = P (L G r) + (Real.sqrt 147 / 2) • P (M (M (A r))) := by
    have h : L (G + U) r = L G r + L U r := by
      simp only [L, selfRESkew, Pi.add_apply, map_add, smul_add, sum_add_distrib]
    rw [h, map_add]
    exact congrArg (P (L G r) + ·) (self_even_strong_action e δ V U hV hU r)
  exact strong_square_sum A (fun r => P (L G r)) (fun r => P (L (G + U) r))
    (fun r => P (M (M (A r)))) (L G) (Real.sqrt 147 / 2) he hs

end HarmonicMap
