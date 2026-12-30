module

public import HarmonicMap.SixSphere.SelfZCost
import HarmonicMap.SixSphere.EvenSums

/-!
# Centered projection cost in the stress rows

III.1.16, `main.tex` lines 8305–8326. Apply Young's inequality
directly to the two squared mass bounds before separating q and U.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem stress_cost_scalar {a b t q U E F M q₀ u₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hrow : (E = 11.4 ∧ F = 12.2 ∧ M = 0.0076 ∧ q₀ = 0.133 ∧ u₀ = 0.264) ∨
        (E = 13 ∧ F = 13 ∧ M = 0.0037 ∧ q₀ = 0.13 ∧ u₀ = 0.18))
    (hZ : a ≤ 4 / 21 * M * (t * (q + U))) (h₁ : b ≤ t * (0.060 * q + 0.225 * U)) :
    E * a + F * √a * √b ≤ t * (q₀ * q + u₀ * U) := by
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hmix : 12.2 * √a * √b ≤ 47 * a + 37.21 / 47 * b := by
      linarith only [sq_nonneg (47 * √a - 6.1 * √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith only [hmix, hZ, h₁, mul_nonneg ht hq, mul_nonneg ht hU]
  · have hmix : 13 * √a * √b ≤ 116 * a + 42.25 / 116 * b := by
      linarith only [sq_nonneg (116 * √a - 6.5 * √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith only [hmix, hZ, h₁, mul_nonneg ht hq, mul_nonneg ht hU]

/-- The adjusted projection terms paid from the two nonconstant even masses. -/
theorem self_stress_cost {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (T : TestCoeffs)
    {E F M q₀ u₀ : ℝ}
    (hrow : (E = 11.4 ∧ F = 12.2 ∧ M = 0.0076 ∧ q₀ = 0.133 ∧ u₀ = 0.264) ∨
        (E = 13 ∧ F = 13 ∧ M = 0.0037 ∧ q₀ = 0.13 ∧ u₀ = 0.18))
    (hT : ∑ i, x i * T.p i ^ 2 ≤ M)
    (h₁ : let D := sixHarmonics u x
          firstHarmonicMass (evenContraction u) ≤ D.t * (0.060 * D.q 2 + 0.225 * D.U)) :
    let D := sixHarmonics u x
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - sphereAverage u⟫ : ℝ)).adjoint (1 : ℝ)
    E * (‖Z‖ ^ 2 / 7) +
      F * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) ≤
        D.t * (q₀ * D.q 2 + u₀ * D.U) := by
  intro D W Z
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  exact stress_cost_scalar (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    ht₀.le (hq 2) hU hrow (self_z_centered_bound hu hF hs ht T hT) h₁

end HarmonicMap
