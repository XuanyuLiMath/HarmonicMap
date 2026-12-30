module

public import HarmonicMap.SixSphere.SelfREQDiag
public import HarmonicMap.SixSphere.SelfREQTotal

/-!
# Combining the two sums for the angular cubic

III.3A.3, (RE13), `main.tex` lines 11998–12068. Insert the rotation
coefficients 18 and 16 in the centered row and diagonal identities.
For zero variance all six deviations vanish.
-/

open Finset

public section

namespace HarmonicMap

/-- The algebraic identity in (RE13), before the spherical norm conversion. -/
theorem self_re_thirteen (a δ : Fin 6 → ℝ) {ℓ v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let Q := fun i j => -18 * a i * δ j - 16 * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * T ^ 2 / (7 * v)
    (∑ i, ∑ j, Q i j ^ 2) + 1.5 * (∑ i, Q i i ^ 2) =
      v * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) := by
  intro S T R Q η ρ ε Λ
  by_cases hz : v = 0
  · rw [hz, mul_zero] at hv
    have hd (i) : δ i = 0 := by
      have h := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (δ k))).mp hv i (mem_univ i)
      exact sq_eq_zero_iff.mp h
    simp [Q, T, hd, hz]
  unfold Λ ε ρ η Q R T S
  rw [self_re_q_total a δ hδ hv ha 18 16, self_re_q_diag a δ hδ hv ha 18 16]
  field_simp
  ring

end HarmonicMap
