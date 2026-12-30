module

public import HarmonicMap.SixSphere.SelfModeVectorProjection
public import HarmonicMap.SixSphere.SelfSCDeviation
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.NormNum

/-!
# Angular coordinates for the two low contractions

III.4F.3 and III.5C.3 of `main.tex`. The constant and quadratic
contractions in (WH9) are the linear lifts of the mean and the
remaining radial moment of the strong displacement.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The two unnormalized contractions of (WH9) in the vector coordinates of (SC3). -/
theorem self_hb_one_coordinates {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let n := e (Fin.last 6)
    let ι := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (ι (r z • η) + z • n)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let Z := fun i z => ∑ k : Fin 6, degreeStep 5 1 k (B i k z)
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 =>
      ∫ η : 𝕋, (⟪u₀ t η, f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), p₀ t η⟫ : ℝ) • (η : 𝔽) ∂σ
    ∀ t ∈ Icc (-1 : ℝ) 1, Z 0 t = X (V t) ∧ Z 2 t = X ((6 : ℝ) • G t - V t) := by
  intro n ι r X u₀ p₀ B Z V G t ht
  let q := fun w : 𝔽 => p₀ t w - w
  have cq : Continuous fun η : 𝕋 => q η :=
    (self_aw_slice (self_aw_coordinates hu e f).2 ht).sub continuous_subtype_val
  have hm : (∫ η : 𝕋, q η ∂σ) = V t ∧
      (∫ η : 𝕋, (⟪(η : 𝔽), q η⟫ : ℝ) • (η : 𝔽) ∂σ) = G t :=
    self_sc_deviation hu e f t ht
  have h₀ : ⇑(Z 0 t) =ᵐ[σ] fun η : 𝕋 => ⟪(η : 𝔽), (∫ w : 𝕋, q w ∂σ)⟫ :=
    self_mode_vector_mean (b := q) cq
  have h₂ : ⇑(Z 2 t) =ᵐ[σ] fun η : 𝕋 => ⟪(η : 𝔽), Real.sqrt 5 •
      ((Real.sqrt 5)⁻¹ • ((6 : ℝ) • (∫ w : 𝕋, (⟪(w : 𝔽), q w⟫ : ℝ) • (w : 𝔽) ∂σ) -
        ∫ w : 𝕋, q w ∂σ))⟫ := self_mode_vector_q (b := q) cq
  have h : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  rw [hm.1] at h₀
  rw [hm.1, hm.2, smul_inv_smul₀ h] at h₂
  exact ⟨Lp.ext (h₀.trans (self_wh_six_lift (V t)).2.1.symm),
    Lp.ext (h₂.trans (self_wh_six_lift ((6 : ℝ) • G t - V t)).2.1.symm)⟩

end HarmonicMap
