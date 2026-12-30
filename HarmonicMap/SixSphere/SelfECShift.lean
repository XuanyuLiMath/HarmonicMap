module

public import HarmonicMap.Defs.SelfAKSquare
import HarmonicMap.SixSphere.SelfAKSplitCost
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing the multiplier shift from the even cubic

III.5G.1 of `main.tex`, (EC1)–(EC2). Young's inequality removes the two
components of the projected multiplier. Orthogonality combines their
costs at the larger inverse weight, leaving the prescribed lowering shift.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ec_young_point {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (u v : 𝔽) :
    d * ‖u‖ ^ 2 ≤ (1 + η) * (d * ‖u + d⁻¹ • v‖ ^ 2) +
      (1 + 1 / η) * (‖v‖ ^ 2 / d) := by
  have h := norm_sub_le (u + d⁻¹ • v) (d⁻¹ • v)
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)] at h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hd.le).trans ?_
  field_simp
  linarith only [sq_nonneg (η * d * ‖u + (1 / d) • v‖ - ‖v‖)]

private theorem ec_young_integral {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    {U V : 𝕋 → 𝔽} (hu : MemLp U 2 σ) (hv : MemLp V 2 σ) :
    d * (∫ w, ‖U w‖ ^ 2 ∂σ) ≤ (1 + η) * (∫ w, d * ‖U w + d⁻¹ • V w‖ ^ 2 ∂σ) +
      (1 + 1 / η) * ((∫ w, ‖V w‖ ^ 2 ∂σ) / d) := by
  have hi : Integrable (fun w => d * ‖U w + d⁻¹ • V w‖ ^ 2) σ :=
    (self_ak_shift U V hu hv d hd).2.1
  have hj : Integrable (fun w => ‖V w‖ ^ 2 / d) σ := hv.norm.integrable_sq.div_const d
  rw [← integral_const_mul, ← integral_const_mul (1 + η), ← integral_div,
    ← integral_const_mul (1 + 1 / η), ← integral_add (hi.const_mul _) (hj.const_mul _)]
  exact integral_mono (hu.norm.integrable_sq.const_mul d)
    ((hi.const_mul _).add (hj.const_mul _)) fun w => ec_young_point hd hη (U w) (V w)

/-- Keep the lowering shift of (EC1) and charge the multiplier at rate 1/100. -/
theorem self_ec_shift (B P : 𝕋 → 𝔽) (hB : MemLp B 2 σ) (hP : MemLp P 2 σ)
    (X Y W : 𝕄) (a : ℝ) {η : ℝ} (hη : 0 < η)
    (ho : (∫ w, ⟪P w - selfAKLower Y w, selfAKLower Y w⟫ ∂σ) = 0) :
    let Z := fun w : 𝕋 => selfAKLower X w + (a / 150) • selfAKLower W w
    150 * (∫ w : 𝕋, ‖Z w‖ ^ 2 ∂σ) +
        100 * (∫ w : 𝕋, ‖B w - selfAKLower X w‖ ^ 2 ∂σ) ≤
      (1 + η) * (selfAKLowerSquare X Y W a + selfAKComplementSquare B P X Y) +
        (1 + 1 / η) * ((∫ w, ‖P w‖ ^ 2 ∂σ) / 100) := by
  intro Z
  let L := fun w : 𝕋 => selfAKLower Y w
  let R := fun w => P w - L w
  let U := fun w : 𝕋 => B w - selfAKLower X w
  have hL : MemLp L 2 σ := self_ak_lower_mem Y
  have hR : MemLp R 2 σ := hP.sub hL
  have hU : MemLp U 2 σ := hB.sub (self_ak_lower_mem X)
  have hZ : MemLp Z 2 σ := (self_ak_lower_mem X).add ((self_ak_lower_mem W).const_smul (a / 150))
  have hs (w : 𝕋) : Z w + (150 : ℝ)⁻¹ • L w =
      selfAKLower X w + (150 : ℝ)⁻¹ • (selfAKLower Y w + a • selfAKLower W w) := by
    unfold Z L
    rw [smul_add, smul_smul, div_eq_inv_mul, add_right_comm, add_assoc]
  have h₁ := ec_young_integral (d := 150) (by norm_num) hη hZ hL
  simp_rw [hs] at h₁
  have h₂ := ec_young_integral (d := 100) (by norm_num) hη hU hR
  have hp := self_ak_perp_sq R L hR hL ho
  have he (w : 𝕋) : R w + L w = P w := sub_add_cancel _ _
  simp_rw [he] at hp
  have hc : (∫ w, ‖L w‖ ^ 2 ∂σ) / 150 + (∫ w, ‖R w‖ ^ 2 ∂σ) / 100 ≤
      (∫ w, ‖P w‖ ^ 2 ∂σ) / 100 := by
    linarith only [hp, show 0 ≤ ∫ w, ‖L w‖ ^ 2 ∂σ from integral_nonneg fun _ => sq_nonneg _]
  refine (add_le_add h₁ h₂).trans ?_
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity))

end HarmonicMap
