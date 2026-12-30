module

public import HarmonicMap.SixSphere.SelfModeLowering

/-!
# Cross contractions of adjacent angular modes

III.2C.3, `main.tex` lines 11339–11371. In degree-step coordinates
the two contractions have a common scalar pairing. The first field
is the homogeneous gradient divided by `2i + 6`.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem cross_contraction {j : ℕ} {φ : 𝓛} {B : 𝔽 → 𝔽}
    (hB : ∀ k, ⇑(degreeStep 5 j k φ) =ᵐ[σ] fun η => B η k) :
    ⇑(∑ k, sphereMul 5 (EuclideanSpace.single k 1) (degreeStep 5 j k φ) : 𝓛)
      =ᵐ[σ] fun η => ⟪(η : 𝔽), B η⟫ := by
  let f := fun k => sphereMul 5 (EuclideanSpace.single k 1) (degreeStep 5 j k φ)
  have he (k : Fin 6) : ⇑(f k) =ᵐ[σ] fun η => B η k * (η : 𝔽) k := by
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) (degreeStep 5 j k φ),
      hB k] with η hm hk
    simp only [f, hm, hk, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm]
  filter_upwards [Lp.coeFn_fun_finsetSum univ f, ae_all_iff.mpr he] with η hs hη
  change (∑ k, f k) η = _
  rw [hs]
  simp only [hη, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- The two moments in (2C.4) expressed through the scalar coordinate pairing. -/
theorem self_mode_cross (i : ℕ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1))
    (hψ : ψ ∈ sphericalHarmonic 5 i) {B C : 𝔽 → 𝔽}
    (hB : ∀ k, ⇑(degreeStep 5 i k φ) =ᵐ[σ] fun η => B η k)
    (hC : ∀ k, ⇑(degreeStep 5 (i + 1) k ψ) =ᵐ[σ] fun η => C η k) (k : Fin 6) :
    let J := (⟪φ, degreeStep 5 (i + 1) k ψ⟫ : ℝ)
    (∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * C η k ∂σ) = (((i : ℝ) + 1) / (2 * i + 6)) * J ∧
    (∫ η : 𝕋, ⟪(η : 𝔽), C η⟫ * B η k ∂σ) = (((i : ℝ) + 4) / (2 * i + 4)) * J := by
  intro J
  constructor
  · rw [← inner_eq_integral_of_aeeq _ _ (cross_contraction hB) (hC k),
      self_mode_raising i hφ, real_inner_smul_left]
  · have hJ : J = ⟪degreeStep 5 i k φ, ψ⟫ := by
      unfold J
      rw [inner_degreeStep_left k φ hψ, real_inner_comm _ φ, inner_degreeStep_left k ψ hφ,
        real_inner_comm _ ψ, sphereMul_symm]
    rw [← inner_eq_integral_of_aeeq _ _ (cross_contraction hC) (hB k),
      self_mode_lowering i hψ, real_inner_smul_left, hJ, real_inner_comm _ ψ]

end HarmonicMap
