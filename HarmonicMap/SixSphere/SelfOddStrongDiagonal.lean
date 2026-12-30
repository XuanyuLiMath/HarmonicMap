module

public import HarmonicMap.SixSphere.SelfOddStrongBasis
public import HarmonicMap.SixSphere.SelfOddStrongScalar
public import HarmonicMap.SixSphere.SelfOddEvenMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Diagonal coefficients of the strong cubic

III.3B.3, `main.tex` lines 12261–12308. The signed term in the
second matrix is the weighted sum of squares of the angular-one
coefficients. The target index enters only through the raising cost.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼
local notation "L" => Fin.last 6

/-- The row of (RE6) with target deviation `t`. -/
theorem self_odd_strong_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm₀ : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    {U : Fin 6 → 𝓛}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (horth : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) (ho : T φ = φ)
    {t : ℝ} (ht : |t| < 0.587) (ht₂ : t ^ 2 ≤ 35 * m ^ 2 / 6) :
    let v := m ^ 2
    let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    let h := 16 * 13 / (9 : ℝ)
    let K := G * (4 * 11.5 ^ 2 / 147 + 72 * v +
      2 / 3 * h ^ 2 * (v / 6 + t ^ 2 / 7))
    let d := 15.36 - 12.9 * v
    let D := 16.70 - 20.1 * m - 37.7 * v
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let a := fun i => ⟪U i, φ⟫
    let R := φ - ∑ i, a i • U i
    ⟪Q φ, φ⟫ + (K / 48 * ‖φ‖ ^ 2 + (1 / 36.87 - 1 / 48) * K * ‖R‖ ^ 2) +
      ((∑ i, (d + 38 / 13 * δ i - 3.44 * t ^ 2) * a i ^ 2) + D * ‖R‖ ^ 2) ≤
        18 * ‖φ‖ ^ 2 := by
  intro v G h K d D Q a R
  let z := fun i : Fin 6 => dirStep 6 0 (e L)
    (dirStep 6 1 (e L) (dirStep 6 2 (e i.castSucc) φ))
  let A := Real.sqrt (231 / 2 * (27 / 8 * (∑ i, ‖z i‖ ^ 2)))
  let B := Real.sqrt (‖φ‖ ^ 2 - A ^ 2)
  obtain ⟨hn, hq, -⟩ := self_odd_even_matrix e h₀ hd hφ ho hs hm₀ hδ hb
  obtain ⟨-, -, hn', hz⟩ := self_odd_strong_basis e hU hu horth hφ
  change ‖φ‖ ^ 2 = A ^ 2 + B ^ 2 at hn
  change ‖φ‖ ^ 2 = (∑ i, a i ^ 2) + ‖R‖ ^ 2 at hn'
  change ∀ i, a i ^ 2 = 6237 / 16 * ‖z i‖ ^ 2 at hz
  have hA : ∑ i, a i ^ 2 = A ^ 2 := by
    have hZ : 0 ≤ ∑ i, ‖z i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold A
    simp only [hz, ← mul_sum]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hB : ‖R‖ ^ 2 = B ^ 2 := by linarith only [hn, hn', hA]
  let Y := ∑ i, δ i * a i ^ 2
  have hY : Y = 231 / 2 * (27 / 8 * (∑ i, δ i * ‖z i‖ ^ 2)) := by
    unfold Y
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hz]; ring
  have hL : (∑ i, (d + 38 / 13 * δ i - 3.44 * t ^ 2) * a i ^ 2) =
      (d - 3.44 * t ^ 2) * A ^ 2 + 38 / 13 * Y := by
    unfold Y
    rw [← hA, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hn, hB, hL]
  apply self_odd_strong_scalar hm₀ hv ht ht₂
  rw [hY]
  exact hq

end HarmonicMap
