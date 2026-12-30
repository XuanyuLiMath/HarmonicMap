module

public import HarmonicMap.SixSphere.SelfOCFiveRow
public import HarmonicMap.Defs.SelfOCFiveRows
public import HarmonicMap.Defs.SelfRadialPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The right placement of the zero-to-one pair

III.5E.2 of `main.tex`. Move the derivative to angular degree one.
For this identity the shift is zero, so all coefficients are finite
at the equator.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_five_g (b v : 𝔽) (t : ℝ) :
    (2 : ℝ) • selfPairDOne b v t + selfPairP b v t =
      (selfOCFiveGB t + 2 * (1 - t ^ 2) * (13 + 6 * t ^ 2)) • b +
      (selfOCFiveGV t + 2 * (1 - t ^ 2) * 16) • v := by
  unfold selfOCFiveGB selfOCFiveGV selfPairDOne selfPairP
  module

/-- The two directional rows recover the original signed interaction in (HT2). -/
theorem self_oc_five_right (b v F : 𝔽) (O E : 𝕄) {x y Y : Fin 6 → 𝓛}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun _ => F k)
    (hy : ∀ k, ⇑(y k) =ᵐ[σ] fun η => Matrix.toEuclideanLin O (η : 𝔽) k)
    (hY : ∀ k, ⇑(Y k) =ᵐ[σ] fun η => Matrix.toEuclideanLin E (η : 𝔽) k)
    (t r : ℝ) :
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := selfOCFiveMB r • b + selfOCFiveMV r • v
    let H := selfOCFiveH t (selfWJCoeffB r + selfOCFiveMB r) (selfOCFiveMB r)
      (selfOCFiveGB t) (13 + 6 * t ^ 2) O E
    let H' := selfOCFiveH t (selfWJCoeffV r + selfOCFiveMV r) (selfOCFiveMV r)
      (selfOCFiveGV t) 16 O E
    selfPairRight 0 t 0 J M (selfPairDOne b v t) (selfPairD b v t) (selfPairP b v t) x y Y =
      selfOCFiveForm b F (selfOCFiveSB t r O E) (selfOCFiveNB t r O E) H +
      selfOCFiveForm v F (selfOCFiveSV t r O E) (selfOCFiveNV t r O E) H' := by
  intro J M H H'
  simp only [selfPairRight, Nat.cast_zero, mul_zero, zero_add, zero_div, zero_smul, sub_zero,
    oc_five_g, self_oc_five_mode F O hx hy, self_oc_five_mode F E hx hY, inner_zero_left]
  unfold H H' selfOCFiveSB selfOCFiveSV selfOCFiveNB selfOCFiveNV
  rw [← self_oc_five_row, ← self_oc_five_row]
  dsimp only [J, M, selfPairD]
  simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left]
  ring

end HarmonicMap
