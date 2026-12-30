module

public import HarmonicMap.SixSphere.SelfMomentElevenMerge
import HarmonicMap.SixSphere.SelfMomentElevenError
import HarmonicMap.SixSphere.SelfMomentElevenSourceRate
import HarmonicMap.SixSphere.SelfMomentElevenRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The combined coefficient on the strong quadratic

III.3E.6, `main.tex` lines 13511–13543. The mean and the
first harmonic use the same matrices and the same axes.
-/

open Finset

public section

namespace HarmonicMap

/-- Apply the diagonal and column estimates to the two signed terms together. -/
theorem self_moment_eleven_source (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hsym : ∀ r i j, E r i j = E r j i) (ht : ∀ r, (∑ i, E r i i) = 0)
    (α δ μ b v d : Fin 6 → ℝ) {s ρ ℓ m : ℝ}
    (hs : 1 / 1.044 ≤ s) (hs' : s ≤ 1) (hr : 1.052 ≤ ρ)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hδ : ∑ i, δ i = 0) (hd : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hα : ∀ i, α i ^ 2 = s * ((7 - ℓ) / 6 + δ i))
    (hv : ∀ i, v i = μ i + 0.2 * b i) :
    let X := Real.sqrt (∑ i, b i ^ 2)
    let V := Real.sqrt (∑ i, v i ^ 2)
    let t := fun i => 0.6 * b i + 8 * v i
    let T := Real.sqrt (∑ i, t i ^ 2)
    let M := fun i => α i - ρ
    let N := ∑ i, M i ^ 2
    let c := 1 / Real.sqrt (63 / 2)
    (∑ i, M i) = 0 → 1.86 ^ 2 * N ≤ 7 * m ^ 2 →
    (∑ i, (M i ^ 2 - N / 6) ^ 2) ≤ (1.51 * m ^ 2) ^ 2 →
    |c * (∑ r, ∑ i, (8 * t r * α i * E r i i +
      ((8 * t i + 0 * d i) * α r - 8 * t i * α i) * E r i r)) +
      c * (∑ r, ∑ i, (-36 * μ r * δ i * E r i i +
        (-224 / 9) * (δ r - δ i) * μ i * E r i r))| ≤
      (m * (7.43 * X + 5.5 * V) + 2.1 * m ^ 2 * T) *
        Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  intro X V t T M N c hM hn hN
  let D := fun i => M i ^ 2 - N / 6
  let a := 4 * s / ρ
  have h₁ (i) : (ρ + M i) ^ 2 = s * ((7 - ℓ) / 6 + δ i) := by
    rw [show ρ + M i = α i by unfold M; ring, hα]
  obtain ⟨hD, he, ha, ha'⟩ :=
    self_moment_eleven_ratio M δ hs hs' hr hl hl' hm hm' hM hδ hn h₁
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  have hcore := self_moment_eleven_distribution E hsym δ
    (fun i => a * t i - 36 * μ i) (fun i => a * t i - 224 / 9 * μ i)
    hδ (R := m * (7.43 * X + 5.5 * V)) (by unfold X V; positivity)
  have hb : (∑ i, δ i ^ 2) * ((∑ i, (a * t i - 36 * μ i) ^ 2) +
      3 * ∑ i, (a * t i - 224 / 9 * μ i) ^ 2) ≤ 63 / 2 * (m * (7.43 * X + 5.5 * V)) ^ 2 := by
    rw [hd, mul_pow, mul_left_comm (63 / 2 : ℝ), mul_comm (7 : ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg m)
    simpa only [a, t, X, V, hv, add_sub_cancel_right] using
      self_moment_eleven_source_rate b v ha ha'
  rw [self_moment_eleven_merge E ht α δ D μ t d hρ he, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hcore hb)
    (self_moment_eleven_error E hsym D t hr hD hN))

end HarmonicMap
