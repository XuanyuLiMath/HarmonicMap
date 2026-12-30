module

public import HarmonicMap.SixSphere.SelfCenteredEven
public import HarmonicMap.SixSphere.SelfZAdjacent
public import HarmonicMap.SixSphere.SelfCenteredPayments
import HarmonicMap.SixSphere.SelfCenteredQuadratic
import HarmonicMap.SixSphere.SpreadBasic
import HarmonicMap.SixSphere.EvenSums

/-!
# The even harmonic sum in the signed centered comparison

III.1.14, `main.tex` lines 7996–8015. The bound on the concentration
parameter is used only if the degree-two mass is nonzero.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem centered_balance {b U T A p c q h h' r r' q₄ q₆ S : ℝ}
    (hq : p * q ≤ c * q) (h4 : h ≤ h') (h6 : r ≤ r') (hq4 : 0 ≤ q₄) (hq6 : 0 ≤ q₆)
    (hh : h' * q₄ + r' * q₆ + S ≤ -b * U + T)
    (ha : -(p * q + h * q₄ + r * q₆ + S) ≤ A) :
    0 ≤ c * q - b * U + T + A := by
  linarith only [hq, hh, ha, mul_le_mul_of_nonneg_right h4 hq4, mul_le_mul_of_nonneg_right h6 hq6]

/-- The even harmonic terms cover `(.783 + .116 θ) q + 2.26 U` together with the
centered mean cost. -/
theorem self_centered_even_sum {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.89)
    (hd : spread x ≤ 0.30) (h₅ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20)
    {H : ℝ} (hH : 0.52426 ≤ H) (hH' : H ≤ 0.5895) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * D.θ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    0 ≤ (QC 0.72 - (0.783 + 0.116 * D.θ)) * D.q 2 - (G * 0.265 * d + 2.26) * D.U +
      (∑' i, tail (2 * i + 4)) + (∑' i, A (2 * i + 2) * D.N (2 * i + 2)) := by
  intro β γ D d a h₀ T Q G L J Dm QC A tail
  have hd0 : 0 ≤ d := spread_nonneg x
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  let P := 0.098 * d + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
  let h₄ := 12 * H + 5.18
  let h₆ := 42 * H + 3.41
  have h2 : 136.9 / h₄ * P * D.q 2 ≤ (QC 0.72 - (0.783 + 0.116 * D.θ)) * D.q 2 := by
    by_cases h : D.q 2 = 0
    · rw [h, mul_zero, mul_zero]
    have hθ : 0.12 ≤ D.θ := (self_centered_quadratic hF hs ht hd h₅ hl h).le
    exact mul_le_mul_of_nonneg_right (self_centered_payments hX hd0 hd hθ hH hH').2.2.2 (hq 2)
  obtain ⟨h4, h6, h46, -⟩ :=
    self_centered_payments hX hd0 hd (le_refl (0.12 : ℝ)) hH hH'
  have h6' : h₆ + 1 ≤ 42 * H + 4.41 := by unfold h₆; linarith
  exact centered_balance h2 h46 h6' (hq 4) (hq 6)
    (self_centered_high hu hharm hF hs ht hX hd h₅ hH)
    (self_z_adjacent hu hharm hF hs ht hX h4 h6)

end HarmonicMap
