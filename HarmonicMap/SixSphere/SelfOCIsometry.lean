module

public import HarmonicMap.SixSphere.SelfModeLinear
import HarmonicMap.SixSphere.SelfWGLinear
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Isometry for the lowering quadratic

III.2C.1 and III.5D.3 of `main.tex`. Raising a linear form in each
coordinate produces the trace-free quadratic field. The degree-step
mass identity fixes the normalization of the embedding.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))

/-- The vector component of the angular quadratic is an isometric copy of ℝ⁶. -/
theorem self_oc_isometry :
    ∃ L : 𝔽 →ₗᵢ[ℝ] 𝓔, ∀ (Y : 𝔽) i, ⇑(↑(L Y i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), Y⟫ * (η : 𝔽) i - Y i) / Real.sqrt 5 := by
  let W := fun Y : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), Y⟫ : ℝ))
  let c := 6 / Real.sqrt 5
  let U : 𝔽 → 𝓔 := fun Y => WithLp.toLp 2 fun i =>
    ⟨c • degreeStep 5 2 i (W Y), (sphericalHarmonic 5 2).smul_mem c
      (degreeStep_mem (d := 5) 2 i (W Y))⟩
  have hadd (Y Z : 𝔽) : U (Y + Z) = U Y + U Z := by
    have h : W (Y + Z) = W Y + W Z := by
      simpa only [one_smul] using self_wg_linear_add Y Z 1 1
    refine PiLp.ext fun i => Subtype.ext ?_
    change c • degreeStep 5 2 i (W (Y + Z)) =
      c • degreeStep 5 2 i (W Y) + c • degreeStep 5 2 i (W Z)
    rw [h, map_add, smul_add]
  have hsmul (t : ℝ) (Y : 𝔽) : U (t • Y) = t • U Y := by
    have h : W (t • Y) = t • W Y := by
      simpa only [zero_smul, add_zero] using self_wg_linear_add Y Y t 0
    refine PiLp.ext fun i => Subtype.ext ?_
    change c • degreeStep 5 2 i (W (t • Y)) = t • c • degreeStep 5 2 i (W Y)
    rw [h, map_smul, smul_comm]
  have hn (Y : 𝔽) : ‖U Y‖ = ‖Y‖ := by
    have hw : W Y ∈ sphericalHarmonic 5 1 := (self_wh_six_lift Y).1
    have hw' : ‖W Y‖ = ‖Y‖ / Real.sqrt 6 := (self_wh_six_lift Y).2.2
    have h := (sum_normSq_degreeStep 0 hw).2
    rw [hw', div_pow, Real.sq_sqrt (by norm_num)] at h
    norm_num at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ i, ‖c • degreeStep 5 2 i (W Y)‖ ^ 2) = _
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    rw [show c ^ 2 = 36 / 5 by unfold c; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    linarith only [h]
  let L : 𝔽 →ₗᵢ[ℝ] 𝓔 :=
    { toFun := U
      map_add' := hadd
      map_smul' := hsmul
      norm_map' := hn }
  refine ⟨L, fun Y i => ?_⟩
  have hY : ⇑(W Y) =ᵐ[σ] fun η => ⟪(η : 𝔽), Y⟫ := (self_wh_six_lift Y).2.1
  change ⇑(c • degreeStep 5 2 i (W Y)) =ᵐ[σ] _
  filter_upwards [Lp.coeFn_smul c (degreeStep 5 2 i (W Y)),
    self_mode_linear_step hY i] with η h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
  unfold c
  ring

end HarmonicMap
