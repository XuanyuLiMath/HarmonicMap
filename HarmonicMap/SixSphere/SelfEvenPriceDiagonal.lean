module

public import HarmonicMap.SixSphere.SelfEvenPriceOff
public import HarmonicMap.SixSphere.SelfEvenPricePay
import HarmonicMap.SixSphere.SelfEvenNineColumn
import HarmonicMap.SixSphere.SelfRESpread
import HarmonicMap.SixSphere.SelfEvenWeight

/-!
# Evaluation of the diagonal matrix entries

III.3C.4, `main.tex` lines 12622–12714. The diagonal price on
a strong axis is quadratic in its deviation. The trace correction
couples the zonal amplitude only to the strong diagonal.
-/

open Finset

public section

namespace HarmonicMap

/-- Separate the zonal and strong contributions to a diagonal trace. -/
theorem self_even_price_trace {W U : Fin 7 → ℝ} {δ f : Fin 6 → ℝ}
    {d q a : ℝ} (hw : W (Fin.last 6) = d)
    (hw' : ∀ i : Fin 6, W i.castSucc = -d / 6 - q * δ i)
    (hu : U (Fin.last 6) = 6 * a) (hu' : ∀ i : Fin 6, U i.castSucc = f i - a)
    (hδ : ∑ i, δ i = 0) (hf : ∑ i, f i = 0) :
    (∑ i, W i * U i) = 7 * d * a - q * ∑ i, δ i * f i := by
  have he (i : Fin 6) : W i.castSucc * U i.castSucc =
      d * a / 6 - d / 6 * f i + q * a * δ i - q * (δ i * f i) := by
    rw [hw', hu']
    ring
  rw [Fin.sum_univ_castSucc, hw, hu]
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, hδ, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem even_price_diagonal {x W : Fin 7 → ℝ} {δ : Fin 6 → ℝ} {d q ℓ : ℝ}
    (hx : x (Fin.last 6) = ℓ) (hx' : ∀ i : Fin 6, x i.castSucc = (7 - ℓ) / 6 + δ i)
    (hw : W (Fin.last 6) = d) (hw' : ∀ i : Fin 6, W i.castSucc = -d / 6 - q * δ i)
    (K S : ℝ) :
    let h' := (24 : ℝ) / 143 - 16 / 121
    let A := 9.8563 + 12.293 * ((7 - ℓ) / 6) + 276 / (77 * 6) -
      (2 / 143 * S + h' * (d ^ 2 / 36)) / K
    let B := 12.293 + 72 / 11 - h' * d * q / (3 * K)
    let C := -h' * q ^ 2 / K
    let E := 9.8563 + 12.293 * ℓ - 276 / 77 - (2 / 143 * S + h' * d ^ 2) / K
    let R := selfEvenPrice x (selfREWeight δ) W K S
    R (Fin.last 6) (Fin.last 6) = E ∧
      ∀ i : Fin 6, R i.castSucc i.castSucc = A + B * δ i + C * δ i ^ 2 := by
  intro h' A B C E R
  constructor
  · unfold R selfEvenPrice E h'
    rw [hw, hx, ite_eq_left rfl, selfREWeight, Fin.lastCases_last]
    ring
  · intro i
    unfold R selfEvenPrice A B C h'
    rw [hw', hx', ite_eq_left rfl, selfREWeight, Fin.lastCases_castSucc, div_mul_eq_div_div _ 3 K]
    ring

/-- The trace-corrected diagonal price on the actual singular frame. -/
theorem self_even_price_diagonal {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → ℝ) {a : ℝ} {f : Fin 6 → ℝ}
    (hu : U (Fin.last 6) = 6 * a) (hu' : ∀ i : Fin 6, U i.castSucc = f i - a)
    (hf : ∑ i, f i = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let K := 27.636 + 20.5 * m
    let S := ∑ i, W i ^ 2
    let w := (4 : ℝ) / 143 - 2 / 63 + 16 / 847
    let R := selfEvenPrice x (selfREWeight δ) W K S
    (4.8 + 15 * ℓ + (176 / 9) ^ 2 * 0.312 * m ^ 2 / K) * (42 * a ^ 2) +
      (23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243)) * (∑ i, f i ^ 2) -
      2 * (1.35 * (m / 0.243)) * (Real.sqrt 42 * |a|) * Real.sqrt (∑ i, f i ^ 2) ≤
      (∑ i, R i i * U i ^ 2) - w * (∑ i, W i * U i) ^ 2 / K := by
  intro ℓ v δ J W m K S w R
  let d := J * (1 - ℓ) + 69 / 7
  let q := J + 18
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm₂ : m ^ 2 = v := Real.sq_sqrt hv
  have hm' : m ≤ 0.243 := by
    change v < 0.059 at hv'
    nlinarith only [hm₂, hv']
  obtain ⟨hδ, h₂, -⟩ := self_re_spread hs hl hv'
  change ∑ k, δ k ^ 2 = 7 * v at h₂
  rw [← hm₂] at h₂
  obtain ⟨h₀, h₁, hd, hd', hq, hq', hw, -⟩ := self_even_weight hs hl₀ hl hv'
  change W (Fin.last 6) = d at h₀
  change ∀ i : Fin 6, W i.castSucc = -d / 6 - q * δ i at h₁
  have hS : S = 7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2 := by
    rw [hm₂]
    exact (self_even_weight_diagonal W).symm.trans hw
  have hx (i : Fin 6) : x i.castSucc = (7 - ℓ) / 6 + δ i := by unfold δ; ring
  obtain ⟨he, hr⟩ := even_price_diagonal (show x (Fin.last 6) = ℓ from rfl) hx h₀ h₁ K S
  rw [self_even_price_trace h₀ h₁ hu hu' hδ hf, Fin.sum_univ_castSucc (n := 6)]
  unfold R
  simp only [he, hr, hu, hu']
  rw [hS]
  exact self_even_price_pay hm hm' hl₀ hl hd.le hd'.le hq.le hq'.le hδ h₂ hf a

end HarmonicMap
