module

public import HarmonicMap.SixSphere.SelfOddTensor
public import HarmonicMap.SixSphere.SelfSNOne

/-!
# Weighted raising bound (RE5)

III.3B.2, `main.tex` lines 12228–12252. A constant shift removes the
trace correction before projection. The seventh diagonal entry of
the new multiplier is 11.5 and its strong entries are −18 δᵢ.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_five_diagonal (δ : Fin 6 → ℝ) {v : ℝ}
    (hv : ∑ i, δ i ^ 2 = 7 * v) :
    let w := fun i => selfREWeight δ i + 11.5 / 7
    let D := Matrix.diagonal w
    w (Fin.last 6) = 11.5 ∧
      (∑ p, ∑ q, D p q ^ 2) = 11.5 ^ 2 + 18 ^ 2 * (7 * v) := by
  intro w D
  have he (p) : ∑ q, D p q ^ 2 = w p ^ 2 := by
    unfold D
    rw [sum_eq_single p]
    · rw [Matrix.diagonal_apply_eq]
    · intro q _ hq
      rw [Matrix.diagonal_apply_ne _ hq.symm, zero_pow (by decide : 2 ≠ 0)]
    · simp
  have hw : w (Fin.last 6) = 11.5 := by
    simp only [w, selfREWeight, Fin.lastCases_last]
    norm_num
  have h (i : Fin 6) : w i.castSucc ^ 2 = 18 ^ 2 * δ i ^ 2 := by
    simp only [w, selfREWeight, Fin.lastCases_castSucc]
    ring
  refine ⟨hw, ?_⟩
  simp only [he]
  rw [Fin.sum_univ_castSucc, hw, add_comm]
  simp only [h, ← mul_sum, hv]

private theorem odd_five_scalar {v x h n : ℝ}
    (hn : 0 ≤ n) (hx : x / 63 ≤ 2 * v / 3) :
    20 / (13 * 15) * (0.6 * ((11.5 ^ 2 + 18 ^ 2 * (7 * v) + h ^ 2 / 2 * x) * n) +
      0.4 * (11.5 ^ 2 * n)) ≤
    (63 * 5 * 4 / (2 * 13 * 15) *
      (2 * 11.5 ^ 2 / 63 + 0.6 * (2 * 18 ^ 2 / 9 + 2 * h ^ 2 / 3) * v)) * n := by
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (sq_nonneg h) hn)]

/-- **(RE5)** on cubic inputs odd under the last reflection. -/
theorem self_re_five (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (h : ℝ) (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3)
    (ho : ∀ i, T (V i) = -V i) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Γ₂ := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    (∑ r, ‖(sphericalHarmonic 6 5).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h V r)‖ ^ 2) ≤
      (Γ₂ * (2 * 11.5 ^ 2 / 63 + 0.6 * (2 * 18 ^ 2 / 9 + 2 * h ^ 2 / 3) * v)) *
        ∑ r, ‖V r‖ ^ 2 := by
  intro ℓ v δ Γ₂
  let w := fun i => selfREWeight δ i + 11.5 / 7
  obtain ⟨hd, hd₂, -⟩ := self_re_spread hs hl hv'
  obtain ⟨hw, hD⟩ := odd_five_diagonal δ hd₂
  have hb := (self_re_weight e hd).2.1
  obtain ⟨hcol, hle⟩ := self_sn_columns hs hl hv'
  have h₁ := self_odd_tensor e hT h₀ hm w δ hb h V hV ho
  have hshift := self_odd_shift e (selfREWeight δ) (selfREArray δ) h (11.5 / 7)
    hV (by decide : 5 ≠ 3)
  simp only [w, hshift, hD, hw] at h₁
  refine h₁.trans ?_
  rw [mul_sum _ _ 0.6, mul_sum _ _ 0.4, ← sum_add_distrib, mul_sum, mul_sum]
  exact sum_le_sum fun i _ => odd_five_scalar (sq_nonneg _) ((hcol i).trans_le (hle i))

end HarmonicMap
