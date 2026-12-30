module

public import HarmonicMap.SixSphere.SelfLBTrace
public import HarmonicMap.SixSphere.SelfLBField
public import HarmonicMap.SixSphere.SelfAKFrame
import HarmonicMap.SixSphere.SelfModeAdd
import Mathlib.Tactic.NormNum

/-!
# The linear coefficient in the quadratic interaction

III.6A.5 of `main.tex`, (6A.3). The trace deficit enters with a minus
sign, while the symmetric and skew fields use the same normalization.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lb_frame_vector (O : 𝕄) (w : 𝔽) :
    toEuclideanLin O w + selfAKTrace O • w =
      selfAKLinear (selfAKSym O) w + selfAKLinear (selfAKSkew O) w := by
  obtain ⟨-, -, -, ho, -⟩ := self_ak_frame O
  have h₆ : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  rw [smul_sub, smul_smul, mul_div_cancel₀ _ h₆] at ho
  have hid : toEuclideanLin (1 : 𝕄) = LinearMap.id := Matrix.toLpLin_one 2
  conv_lhs => lhs; rw [ho]
  rw [map_sub, map_smul, map_add, map_smul, hid, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_add_cancel, smul_add]
  rfl

private theorem lb_frame_scale (J d e : 𝔽) (x y : 𝓑) (t : ℝ) :
    selfModeInteraction J d e (t • x) y = t * selfModeInteraction J d e x y := by
  have he : selfModeAxis e (t • x) = t • selfModeAxis e x := by
    simp only [selfModeAxis, Pi.smul_apply, smul_sum]
    exact sum_congr rfl fun k _ => smul_comm (e k) t (x k)
  rw [selfModeInteraction, selfModeInteraction, he]
  simp only [selfModeProduct, selfModeContract, Pi.smul_apply, map_smul, ← smul_sum,
    real_inner_smul_left, real_inner_smul_right, ← mul_sum, mul_add]

/-- Separate the two normalized linear fields and the trace term of (6A.3). -/
theorem self_lb_frame (O : 𝕄) {x : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (J d e : 𝔽) {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeInteraction J d e x y =
      selfModeInteraction J d e (selfLBField (selfAKSym O)) y +
      selfModeInteraction J d e (selfLBField (selfAKSkew O)) y -
      selfAKTrace O * (Real.sqrt 5 / 6 * selfLBY (J + e) y) := by
  let p : 𝓑 := fun k => selfLALinear (EuclideanSpace.single k 1)
  have hp (k : Fin 6) : ⇑(p k) =ᵐ[σ] fun η => (η : 𝔽) k := by
    have h : ⇑(p k) =ᵐ[σ] fun η => ⟪(η : 𝔽), EuclideanSpace.single k 1⟫ :=
      (self_wh_six_lift _).2.1
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using h
  have h : x + selfAKTrace O • p =
      selfLBField (selfAKSym O) + selfLBField (selfAKSkew O) := by
    funext k
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (x k) (selfAKTrace O • p k),
      Lp.coeFn_smul (selfAKTrace O) (p k), hx k, hp k,
      Lp.coeFn_add (selfLBField (selfAKSym O) k) (selfLBField (selfAKSkew O) k),
      self_lb_field (selfAKSym O) k, self_lb_field (selfAKSkew O) k]
      with η h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [Pi.add_apply, Pi.smul_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
    exact congrArg (fun w : 𝔽 => w k) (lb_frame_vector O η)
  rw [eq_sub_iff_add_eq, ← self_lb_trace J d e hp hy, ← lb_frame_scale,
    ← self_mode_add_left, h, self_mode_add_left]

end HarmonicMap
