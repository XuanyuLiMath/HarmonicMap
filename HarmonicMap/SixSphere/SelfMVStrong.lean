module

public import HarmonicMap.SixSphere.SelfFLStrong
public import HarmonicMap.SixSphere.SelfMVBounds
public import HarmonicMap.SixSphere.SelfMVShift

/-!
# The strong mean bound

III.7A.2 of `main.tex`. The coefficient on the mixed product is
kept signed and the latitude contribution is retained.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- (FI10) in the same strong coordinates as the finite comparison. -/
theorem self_mv_strong (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (z B : 𝔼) (ℓ w : ℝ)
    (hl : 0 ≤ ℓ) (hw : 0 ≤ w) (hm : Real.sqrt w ≤ 0.243) :
    let M := fun i => ⟪z, f i⟫
    let D := fun i => ⟪B, f i⟫
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := P B
    let μ := P z
    let v := μ + (0.2 : ℝ) • b
    let m := Real.sqrt w
    let c := max (40 * m - 6.72) 0
    let Ps := selfREPenalty ℓ w ((12.48 - c) * (1 - m)) 13.25
      (selfStrongMoment M) (selfStrongMoment D)
    ∃ θ : ℝ, 2.04 ≤ θ ∧ θ ≤ 3.60 ∧
      1.31 * ‖b‖ ^ 2 - 0.28 * ‖v‖ ^ 2 - θ * ⟪b, v⟫ +
        ℓ * (2.8125 * ‖b‖ ^ 2 + 6.72 * ‖μ‖ ^ 2) ≤ Ps / (1 - m) := by
  intro M D P b μ v m c Ps
  let d := 10.92 - 38.62 * m + (1 - m) * c
  let K := 3.38 + (32.5 - 353.44375 / d) * m ^ 2
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  have hm₁ : 0 < 1 - m := by change m ≤ _ at hm; linarith only [hm]
  obtain ⟨hd, h₁, h₂, h₃, h₄⟩ := self_mv_bounds m hm₀ hm
  let θ := (23 / 14 + 0.4 * K) / (1 - m)
  refine ⟨θ, (le_div_iff₀ hm₁).mpr h₁, (div_le_iff₀ hm₁).mpr h₂, (le_div_iff₀ hm₁).mpr ?_⟩
  have ht : θ * (1 - m) = 23 / 14 + 0.4 * K := div_mul_cancel₀ _ hm₁.ne'
  have hH : ⟪μ, b⟫ = ⟪b, v⟫ - 0.2 * ‖b‖ ^ 2 := by
    rw [show v = μ + (0.2 : ℝ) • b from rfl, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm b μ]
    ring
  have hM : ‖μ‖ ^ 2 = ‖v‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖b‖ ^ 2 / 25 := by
    have hv : ‖v‖ ^ 2 = ‖μ‖ ^ 2 + 2 * (0.2 * ⟪μ, b⟫) + 0.2 ^ 2 * ‖b‖ ^ 2 := by
      dsimp only [v]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith only [hH, hv]
  have he : Ps = (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * ‖μ‖ ^ 2 +
      (0.90 + 2.8125 * ℓ) * ‖b‖ ^ 2 - 23 / 14 * ⟪μ, b⟫ -
        m ^ 2 * (2.685 * ‖b‖ + 13.25 * ‖μ‖) ^ 2 / d := by
    rw [show m ^ 2 = w from Real.sq_sqrt hw,
      show d = 23.4 - 51.1 * Real.sqrt w - (12.48 - c) * (1 - m) by dsimp [d, m]; ring]
    exact self_fl_strong f z B ℓ w _
  rw [he]
  apply le_trans _ (self_mv_shift _ _ _ _ _ _ _ _ hd hM hH)
  have hs : 0 ≤ m * (ℓ * (2.8125 * ‖b‖ ^ 2 + 6.72 * ‖μ‖ ^ 2)) :=
    mul_nonneg hm₀ (mul_nonneg hl (by positivity))
  have hY : θ * (1 - m) * ⟪b, v⟫ = (23 / 14 + 0.4 * K) * ⟪b, v⟫ := by rw [ht]
  dsimp only [K, d, c] at hY
  linarith only [hs, hY, mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖b‖)]

end HarmonicMap
