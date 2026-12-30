module

public import HarmonicMap.SixSphere.SelfAngularMatched
public import HarmonicMap.SixSphere.SelfAKFrame
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfGapRadius
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius-weighted means of the even angular coefficients

III.5A.3, `main.tex` lines 16505–16512. The radius is invariant under height
reflection. Thus the even parts have the same weighted means as the full
coefficients, and subtracting the corresponding constants centers them.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem ak_profile_center (a : 𝔼) (ha : ‖a‖ = 1) (g H : ℝ → ℝ) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    Integrable (fun z => r z * g z) ν →
    (∫ z, r z * g z ∂ν) = 75 * Real.pi / 256 * c →
    (∀ z, H z = (1 / 2 : ℝ) * (g z + g (-z)) - c) →
    (∫ z, r z * H z ∂ν) = 0 := by
  intro ν r hi he hH
  let G := fun z => r z * g z
  have hr := self_angular_reflect a
  have hn : Integrable (fun z => G (-z)) ν := hr.integrable_comp_of_integrable hi
  have en : (∫ z, G (-z) ∂ν) = ∫ z, G z ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding G
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have ir : Integrable r ν := self_pair_integrable a ha cr.continuousOn
  have er : (∫ z, r z ∂ν) = 75 * Real.pi / 256 := (self_gap_radius a ha).1
  have eq (z : ℝ) : r z * H z = 1 / 2 * (G z + G (-z)) - r z * c := by
    rw [hH]
    simp only [G, r, neg_sq]
    ring
  change Integrable G ν at hi
  change (∫ z, G z ∂ν) = _ at he
  have ia : Integrable (fun z => G z + G (-z)) ν := hi.add hn
  simp_rw [eq]
  rw [integral_sub (ia.const_mul _) (ir.mul_const _), integral_const_mul,
    integral_add hi hn, en, he, integral_mul_const, er]
  ring

/-- The symmetric, skew and trace deviations in the even profile have zero weighted means. -/
theorem self_ak_profile_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let O := fun z => (1 / 2 : ℝ) • (M z + M (-z))
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let h₀ := ε / M₀
    let R := fun z => selfAKSym (O z) - S₀
    let N := fun z => selfAKSkew (O z)
    let H := fun z => selfAKTrace (O z) - h₀
    (∀ i j, (∫ z, r z * R z i j ∂ν) = 0) ∧
      (∀ i j, (∫ z, r z * N z i j ∂ν) = 0) ∧ (∫ z, r z * H z ∂ν) = 0 := by
  intro B a ν r F p M O M₀ m S₀ ε h₀ R N H
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hpos : 0 < M₀ := by unfold M₀; positivity
  obtain ⟨hi, he, hM⟩ := self_angular_matched hu hA
  obtain ⟨S, K, T, hS, hK, hT⟩ := self_ak_frame_maps
  refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
  · refine ak_profile_center a ha (fun z => selfAKSym (M z) i j) (fun z => R z i j)
      (S₀ i j) (hM i j).1 ((hM i j).2.2.1.trans ?_) (fun z => ?_)
    · change (if i = j then Real.sqrt 6 / 7 * (α i.castSucc - m) else 0) = M₀ * S₀ i j
      simp only [S₀, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
      split
      · field_simp
      · rw [mul_zero, mul_zero]
    · unfold R O
      rw [← hS, map_smul, map_add, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
  · refine ak_profile_center a ha (fun z => selfAKSkew (M z) i j) (fun z => N z i j)
      0 (hM i j).2.1 ((hM i j).2.2.2.trans (mul_zero _).symm) (fun z => ?_)
    unfold N O
    rw [← hK, map_smul, map_add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, sub_zero]
  · let t := fun z => (M z).trace / 6
    change Integrable (fun z => r z * t z) ν at hi
    change (∫ z, r z * t z ∂ν) = (∑ i : Fin 6, α i.castSucc) / 7 - M₀ at he
    refine ak_profile_center a ha (fun z => selfAKTrace (M z)) H h₀ ?_ ?_ (fun z => ?_)
    · change Integrable (fun z => r z * -t z) ν
      simp_rw [mul_neg]
      exact hi.neg
    · change (∫ z, r z * -t z ∂ν) = M₀ * h₀
      simp_rw [mul_neg]
      rw [integral_neg, he, neg_sub, show M₀ * h₀ = ε from mul_div_cancel₀ _ hpos.ne']
    · unfold H O
      rw [← hT, map_smul, map_add, smul_eq_mul]

end HarmonicMap
