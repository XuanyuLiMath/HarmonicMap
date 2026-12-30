module

public import HarmonicMap.Defs.SelfSphere

/-!
# Strong mean penalty in six coordinates

III.6A.2 of `main.tex`. The penalty in (FL1) retains the signed
pairing of the two projected moments from (RE11).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The strong block of (RE11) in the target coordinates of (FL1). -/
theorem self_fl_strong (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (m B : 𝔼) (ℓ w τ : ℝ) :
    let M := fun i => ⟪m, f i⟫
    let D := fun i => ⟪B, f i⟫
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := P B
    let μ := P m
    selfREPenalty ℓ w τ 13.25 (selfStrongMoment M) (selfStrongMoment D) =
      (3.38 + 32.5 * w + 6.72 * ℓ) * ‖μ‖ ^ 2 + (0.90 + 2.8125 * ℓ) * ‖b‖ ^ 2 -
        23 / 14 * ⟪μ, b⟫ - w * (2.685 * ‖b‖ + 13.25 * ‖μ‖) ^ 2 /
          (23.4 - 51.1 * Real.sqrt w - τ) := by
  intro M D P b μ
  have hn (v : 𝔽) : Real.sqrt (∑ i, v i ^ 2) = ‖v‖ := by
    rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]
  have hm : Real.sqrt (∑ i : Fin 6, M i.castSucc ^ 2) = ‖μ‖ := hn μ
  have hb : Real.sqrt (∑ i : Fin 6, D i.castSucc ^ 2) = ‖b‖ := hn b
  have h : (∑ i : Fin 6, M i.castSucc * D i.castSucc) = ⟪μ, b⟫ := by
    simp only [PiLp.inner_apply, Real.inner_apply]
    rfl
  simp only [selfREPenalty, Fin.sum_univ_castSucc (n := 6), selfStrongMoment,
    Fin.castSucc_ne_last, ite_false, ite_true, zero_pow (by decide : 2 ≠ 0), zero_mul,
    add_zero, hm, hb, h]

end HarmonicMap
