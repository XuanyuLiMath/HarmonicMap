module

public import HarmonicMap.SixSphere.SelfLAZeroLeft
public import HarmonicMap.SixSphere.SelfModeAdd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The constant frame in the first even pair

III.6A.3–4 of `main.tex`. The matrix of the fixed linear field is symmetric,
with scalar coefficient −h₀. In this part only, the right derivative
placement removes the derivative term.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Extract the three coordinates of the constant matrix. -/
theorem self_la_zero_frame (h₀ : ℝ) (S₀ : 𝕄) (hs : S₀ᵀ = S₀) (ht : S₀.trace = 0) :
    let K := Real.sqrt 6 • S₀ - h₀ • (1 : 𝕄)
    selfAKTrace K = h₀ ∧ selfAKSym K = S₀ ∧ selfAKSkew K = 0 := by
  intro K
  have h₆ : 2 * Real.sqrt 6 ≠ 0 := by positivity
  have h : K.trace / 6 = -h₀ := by
    unfold K
    rw [trace_sub, trace_smul, ht, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  have hk : K - (K.trace / 6) • (1 : 𝕄) = Real.sqrt 6 • S₀ := by
    unfold K at h ⊢
    rw [h, neg_smul, sub_neg_eq_add, sub_add_cancel]
  refine ⟨by rw [selfAKTrace, h, neg_neg], ?_, ?_⟩
  · simp only [selfAKSym, hk, transpose_smul, hs]
    rw [← add_smul, ← two_mul, inv_smul_smul₀ h₆]
  · simp only [selfAKSkew, hk, transpose_smul, hs, sub_self, smul_zero]

/-- The constant contribution in (6A.1) has no derivative on the mean. -/
theorem self_la_zero_right (b v F : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) (hs : S₀ᵀ = S₀)
    (htr : S₀.trace = 0) {x y : 𝓑} (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun _ => F k)
    (hy : ∀ k, ⇑(y k) =ᵐ[σ] fun η =>
      toEuclideanLin (Real.sqrt 6 • S₀ - h₀ • (1 : 𝕄)) (η : 𝔽) k)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    selfPairRight 0 t 0 J (selfLAM b v t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) x y 0 = selfLAZeroLow b v F t h₀ S₀ := by
  intro r J
  obtain ⟨h, he, hn⟩ := self_la_zero_frame h₀ S₀ hs htr
  simp only [selfPairRight, Nat.cast_zero, mul_zero, zero_add, zero_div, zero_smul,
    sub_zero, self_mode_zero_right]
  rw [self_la_zero_form _ _ _ F _ hx hy, h, he, hn, self_la_coefficients b v ht]
  rfl

end HarmonicMap
