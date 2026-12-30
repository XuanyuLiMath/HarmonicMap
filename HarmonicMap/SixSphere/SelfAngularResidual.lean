module

public import HarmonicMap.SixSphere.SelfAngularMatched
public import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfRadialReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the angular residuals to the radius

III.2A.1, `main.tex` lines 10467–10500. Reflection preserves the weighted
mean because the radius is even. The matched frame therefore determines
the constant terms of the even parts of the first angular mode.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem angular_residual_mean {ν : Measure ℝ} {r : ℝ → ℝ}
    (hn : MeasurePreserving (fun z : ℝ => -z) ν ν) (ir : Integrable r ν)
    (hr : ∀ z, r (-z) = r z) (f : ℝ → ℝ) (d c : ℝ)
    (hf : Integrable (fun z => r z * f z) ν)
    (he : d * (∫ z, r z * f z ∂ν) = (∫ z, r z ∂ν) * c) :
    Integrable (fun z => r z * (d * (f z + f (-z)) / 2 - c)) ν ∧
      (∫ z, r z * (d * (f z + f (-z)) / 2 - c) ∂ν) = 0 := by
  have hi := hn.integrable_comp_of_integrable hf
  have hm := hn.integral_comp measurableEmbedding_neg (fun z => r z * f z)
  simp only [Function.comp_def, hr] at hi hm
  have hs (z : ℝ) : r z * (d * (f z + f (-z)) / 2 - c) =
      d * (r z * f z + r z * f (-z)) / 2 - r z * c := by ring
  simp_rw [hs]
  have hj : Integrable (fun z => d * (r z * f z + r z * f (-z)) / 2) ν :=
    ((hf.add hi).const_mul d).div_const 2
  refine ⟨hj.sub (ir.mul_const c), ?_⟩
  rw [integral_sub hj (ir.mul_const c), integral_div, integral_const_mul,
    integral_add hf hi, hm, integral_mul_const, ← he]
  ring

/-- The three even radial residuals have zero mean against the radius. -/
theorem self_angular_residual {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let F := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let p := fun (z : ℝ) (η : 𝕋) (i : Fin 6) => (⟪u (F z η), f i.castSucc⟫ : ℝ)
    let M := fun z => Matrix.of (fun i j : Fin 6 =>
      (6 : ℝ) * ∫ η, (p z η i - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let t := fun z => (M z).trace / 6
    let K := fun z => M z - t z • (1 : Matrix (Fin 6) (Fin 6) ℝ)
    let S := fun z => (2 * Real.sqrt 6)⁻¹ • (K z + (K z)ᵀ)
    let N := fun z => (2 * Real.sqrt 6)⁻¹ • (K z - (K z)ᵀ)
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let R := 75 * Real.pi / 256
    let h₀ := (R - (∑ i : Fin 6, α i.castSucc) / 7) / R
    let S₀ := (Real.sqrt 6 / (7 * R)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m)
    Integrable (fun z => r z * (-(t z + t (-z)) / 2 - h₀)) ν ∧
      (∫ z, r z * (-(t z + t (-z)) / 2 - h₀) ∂ν) = 0 ∧
      ∀ i j, Integrable (fun z => r z * ((S z i j + S (-z) i j) / 2 - S₀ i j)) ν ∧
        (∫ z, r z * ((S z i j + S (-z) i j) / 2 - S₀ i j) ∂ν) = 0 ∧
        Integrable (fun z => r z * ((N z i j + N (-z) i j) / 2)) ν ∧
        (∫ z, r z * ((N z i j + N (-z) i j) / 2) ∂ν) = 0 := by
  intro B a ν r F p M t K S N m R h₀ S₀
  have cz : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have ir : Integrable r ν :=
    (integrable_map_measure cr.aestronglyMeasurable cz.aemeasurable).mpr
      (integrable_sphere_of_continuous 6 _ (cr.comp cz))
  have hr : (∫ z, r z ∂ν) = R :=
    (integral_map cz.aemeasurable cr.aestronglyMeasurable).trans
      (self_radial_reference a (e.norm_eq_one _))
  have hR : 0 < R := by unfold R; positivity
  have aux := angular_residual_mean (ν := ν) (self_angular_reflect a) ir
    (fun z => by simp only [r, neg_sq])
  have h := self_angular_matched hu hA
  have ht : (∫ z, r z * t z ∂ν) = (∑ i : Fin 6, α i.castSucc) / 7 - R := h.2.1
  have h₁ := aux t (-1) h₀ h.1 (by
    rw [ht, hr]
    unfold h₀
    rw [mul_div_cancel₀ _ hR.ne']
    ring)
  simp only [neg_one_mul] at h₁
  refine ⟨h₁.1, h₁.2, fun i j => ?_⟩
  obtain ⟨hSi, hNi, hs, hn⟩ := h.2.2 i j
  have h₂ := aux (fun z => S z i j) 1 (S₀ i j) hSi (by
    rw [one_mul, hr]
    refine hs.trans ?_
    change (if i = j then Real.sqrt 6 / 7 * (α i.castSucc - m) else 0) = R * S₀ i j
    simp only [S₀, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    split
    · field_simp
    · rw [mul_zero, mul_zero])
  have h₃ := aux (fun z => N z i j) 1 0 hNi (by rw [one_mul, mul_zero]; exact hn)
  simpa only [one_mul, sub_zero] using And.intro h₂.1 (And.intro h₂.2 h₃)

end HarmonicMap
