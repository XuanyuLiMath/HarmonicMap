module

public import HarmonicMap.SixSphere.SelfRERho
public import HarmonicMap.SixSphere.SelfREProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered spread correction in (RE2)

III.3A.3, `main.tex` lines 12069–12088. Expand the centered squares
and use the pair identity for ρ. Cauchy–Schwarz and the fourth-moment
bound on both centered six-vectors control their mixed moment.
-/

open Finset

public section

namespace HarmonicMap

/-- The exact expression for ε in centered coordinates and its variance bound. -/
theorem self_re_epsilon (a δ : Fin 6 → ℝ) {y v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = y + δ i) (hv₀ : 0 < v) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let ρ := R / (42 * v)
    let ε := y + η / 2 - ρ
    let t := fun i => a i - S / 6
    let n := ∑ i, t i ^ 2
    ε = (6 * (∑ i, δ i ^ 2 * t i ^ 2) + 7 * v * n + 2 * T ^ 2) / (84 * v) ∧
      ε ≤ 11 / 18 * n := by
  intro S T R η ρ ε t n
  have hr : S * (∑ i, a i * δ i ^ 2) - T ^ 2 = R := self_re_rho a δ
  have hs (i) : t i ^ 2 = y + δ i - S / 3 * a i + S ^ 2 / 36 := by
    unfold t
    rw [sub_sq, ha]
    ring
  have hn : n = 6 * y - S ^ 2 / 6 := by
    simp only [n, hs, sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    unfold S
    ring
  have hm : (∑ i, δ i ^ 2 * t i ^ 2) = y * (7 * v) + (∑ i, δ i ^ 3) -
      S / 3 * (∑ i, a i * δ i ^ 2) + S ^ 2 / 36 * (7 * v) := by
    have he (i) : δ i ^ 2 * t i ^ 2 = y * δ i ^ 2 + δ i ^ 3 -
        S / 3 * (a i * δ i ^ 2) + S ^ 2 / 36 * δ i ^ 2 := by rw [hs]; ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hv]
  have he : ε = (6 * (∑ i, δ i ^ 2 * t i ^ 2) + 7 * v * n + 2 * T ^ 2) / (84 * v) := by
    unfold ε η ρ
    rw [← hr, hn, hm]
    field_simp
    ring
  have ht : ∑ i, t i = 0 := by
    simp only [t, S, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hT : (∑ i, t i * δ i) = T := by
    simp only [t, T, sub_mul, sum_sub_distrib, ← mul_sum, hδ, mul_zero, sub_zero]
  have hcs := sum_mul_sq_le_sq_mul_sq univ t δ
  rw [hT, hv] at hcs
  have hp := self_re_epsilon_product hδ ht
  rw [hv] at hp
  refine ⟨he, ?_⟩
  rw [he, div_le_iff₀ (by positivity)]
  unfold n
  linarith only [hcs, hp]

end HarmonicMap
