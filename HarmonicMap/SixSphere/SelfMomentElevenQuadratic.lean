module

public import HarmonicMap.SixSphere.SelfMomentElevenTensor
public import HarmonicMap.SixSphere.SelfMomentElevenEntries
public import HarmonicMap.SixSphere.SelfMomentElevenMean
import HarmonicMap.SixSphere.SelfMomentElevenLinear
import HarmonicMap.SixSphere.SelfMomentElevenShift
import HarmonicMap.SixSphere.SelfMomentElevenTail
import HarmonicMap.SixSphere.SelfMomentElevenTriangle
import HarmonicMap.SixSphere.SelfMomentElevenQuadraticRate
import HarmonicMap.SixSphere.SelfMomentPairSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Full linear cost on the angular quadratic

III.3E.6, `main.tex` lines 13511–13563. Keep the mean and
first harmonic together, then use the two cubic components
and the 5.9 charge from (M.2) to obtain the stated F₂.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Joint coefficient bound, with one factor of β still to apply to the quadratic norm. -/
theorem self_moment_eleven_quadratic (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (U Q J L : Fin 7 → 𝓛) (a α δ b v : Fin 6 → ℝ) (β : ℝ)
    (hU : ∀ r : Fin 6, ⇑(U r.castSucc) =ᵐ[sphereMeasure 𝔼] fun _ => a r)
    (hL : ∀ i, ⇑(L i) =ᵐ[sphereMeasure 𝔼] fun ξ => ⟪(ξ : 𝔼), e i⟫)
    (hJ : ∀ i : Fin 6, J i.castSucc = α i • L i.castSucc)
    (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (h₀ : ∀ r, dirStep 6 1 (e (Fin.last 6)) (Q r) = 0) (hz : Q (Fin.last 6) = 0)
    {s ρ ℓ m : ℝ} (hs : 1 / 1.044 ≤ s) (hs' : s ≤ 1) (hr : 1.052 ≤ ρ)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hδ : ∑ i, δ i = 0) (hd : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hα : ∀ i, α i ^ 2 = s * ((7 - ℓ) / 6 + δ i))
    (hv : ∀ i, v i = β * a i + 0.2 * b i)
    (A F : Fin 6 → 𝓛) (B : Fin 6 → ℝ) {o D h : ℝ}
    (hA : ∀ i, ⇑(A i) =ᵐ[sphereMeasure 𝔼] fun ξ =>
      Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (h₃ : ∀ i, F i ∈ sphericalHarmonic 6 3)
    (hD : 0 < D) (hh : 0 ≤ h) (hF : Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * h)
    (h₁ : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    (ho : |o| ≤ 0.107) (hb : ∑ i, B i = 0)
    (hB : ∑ i, B i ^ 2 ≤ 6 * 0.264 ^ 2 * m ^ 2) :
    let X := Real.sqrt (∑ i, b i ^ 2)
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let q := Real.sqrt (selfOddMass Q)
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      ((o + B i) / Real.sqrt 6) • A i + D⁻¹ • F i
    let M := fun i => α i - ρ
    let N := ∑ i, M i ^ 2
    let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
    let R := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
    (∑ i, M i) = 0 → 1.86 ^ 2 * N ≤ 7 * m ^ 2 →
    (∑ i, (M i ^ 2 - N / 6) ^ 2) ≤ (1.51 * m ^ 2) ^ 2 →
    5.9 * m * X * q + (selfMomentPair e 8 0 t d Q J + selfMomentPair e (-10) 9 t d Q C) +
        2 * β * (∑ r, ⟪R r, Q r⟫) ≤
      (0.069 + m * Real.sqrt ((13.73 + 1.26 * m + 8.25 * h) ^ 2 / 12 +
        (8.54 + 16.8 * m + 80 * h) ^ 2 / 168)) * q := by
  intro X t d q C M N cW R hM hn hN
  let V := Real.sqrt (∑ i, v i ^ 2)
  let S : Fin 7 → 𝓛 := Fin.lastCases 0 fun i => ((o + B i) / Real.sqrt 6) • A i
  let W : Fin 7 → 𝓛 := Fin.lastCases 0 fun i => D⁻¹ • F i
  have hC : C = S + W := by
    funext i
    induction i using Fin.lastCases with
    | last => simp only [C, S, W, Pi.add_apply, Fin.lastCases_last, add_zero]
    | cast i => simp only [C, S, W, Pi.add_apply, Fin.lastCases_castSucc]
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have hv₀ : 0 ≤ V := Real.sqrt_nonneg _
  have hv₁ : 12 * X ^ 2 + 168 * V ^ 2 = 1 := by
    unfold X V
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact h₁
  have hp := self_moment_eleven_quadratic_rate hx hv₀ hm hh hv₁
    (self_moment_eleven_triangle b v (by norm_num : (0 : ℝ) ≤ 0.6) (by norm_num : (0 : ℝ) ≤ 8))
  have hlin := self_moment_eleven_linear e U Q J L a α δ b v d β hU hL hJ hQ h₀ hz
    hs hs' hr hl hl' hm hm' hδ hd hα hv hM hn hN
  have hshift := self_moment_eleven_shift e Q S A hQ h₀ hz hA b v B h₁ ho hm hb hB
    (fun i => by simp only [S, Fin.lastCases_castSucc])
  have htail := self_moment_eleven_tail e b v F h₃ hD hm hh hF hQ
  rw [hC, self_moment_pair_add_right]
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _ : 0 ≤ q))
  dsimp only [q, R, cW, t, d, W] at hlin hshift htail ⊢
  linarith only [(le_abs_self _).trans hlin, (le_abs_self _).trans hshift,
    (le_abs_self _).trans htail]

end HarmonicMap
