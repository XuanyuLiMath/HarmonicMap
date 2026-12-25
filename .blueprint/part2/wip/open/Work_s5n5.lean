module

public import P2.StressScalar

open Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **N5** (`main.tex` lines 2270–2288): the cross term between the normalized first harmonic and
the diagonal correction is bounded by `1.25 ⟪V, y⟫² + .685 ‖y‖²`. The two inputs on the correction
`Z = corrMap u e (stressTest x)` are the norm bound `‖Z v‖² ≤ .001024 ‖v‖²` and the inner-product
bound `⟪V v, Z v⟫ ≥ -.01216 ‖v‖²` (II.5.F7). -/
theorem stress_cross {k : ℕ}
    (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (x : Fin 7 → ℝ)
    (hN : ∀ v, ‖corrMap u e (stressTest x) v‖ ^ 2 ≤ 0.001024 * ‖v‖ ^ 2)
    (hNV : ∀ v, -(0.0128 * 0.95) * ‖v‖ ^ 2
      ≤ ⟪normalizedHarmonic u v, corrMap u e (stressTest x) v⟫) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, ∀ y : EuclideanSpace ℝ (Fin (k + 1)),
      10.5 * (stressTest x).a * ((stressTest x).r - 1)
          * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e (stressTest x) ξ, y⟫
            - ⟪normalizedHarmonic u ξ, corrMap u e (stressTest x) ξ⟫ * ‖y‖ ^ 2)
        ≤ 1.25 * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + 0.685 * ‖y‖ ^ 2 := by
  intro ξ hξ y
  have hξ2 : ‖ξ‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hξ]; norm_num
  have hcoeff : 10.5 * (stressTest x).a * ((stressTest x).r - 1) = 35.28 := by
    norm_num [stressTest]
  rw [hcoeff]
  have hb2 : ⟪corrMap u e (stressTest x) ξ, y⟫ ^ 2 ≤ 0.001024 * ‖y‖ ^ 2 := by
    have h1 := real_inner_mul_inner_self_le (corrMap u e (stressTest x) ξ) y
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have h2 := hN ξ
    rw [hξ2, mul_one] at h2
    nlinarith [h1, mul_nonneg (show (0:ℝ) ≤ 0.001024 - ‖corrMap u e (stressTest x) ξ‖ ^ 2 by
      linarith [h2]) (sq_nonneg ‖y‖)]
  have hc : -(0.01216 : ℝ) ≤ ⟪normalizedHarmonic u ξ, corrMap u e (stressTest x) ξ⟫ := by
    have h3 := hNV ξ
    rw [hξ2, mul_one] at h3
    linarith [h3]
  nlinarith [sq_nonneg (2.5 * ⟪normalizedHarmonic u ξ, y⟫
      - 35.28 * ⟪corrMap u e (stressTest x) ξ, y⟫), hb2,
    mul_nonneg (sq_nonneg ‖y‖)
      (show (0:ℝ) ≤ ⟪normalizedHarmonic u ξ, corrMap u e (stressTest x) ξ⟫ + 0.01216 by
        linarith [hc]), sq_nonneg ‖y‖]

end HarmonicMap
