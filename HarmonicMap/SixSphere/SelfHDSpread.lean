module

public import HarmonicMap.SixSphere.SelfHDSpreadPolar
public import HarmonicMap.Defs.SelfWSStrong
import HarmonicMap.SixSphere.SelfAxesCoordinate
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# The spread term in the strong comparison

III.4G.4, (AX5) and III.5B.1 of `main.tex`. Average the two
latitudes against the signed height law and keep the linear term
on the even height profile.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem hd_spread_mean (a : 𝔼) (ha : ‖a‖ = 1) (c : ℝ) (f g : ℝ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable f ν → (∀ t ∈ Icc (-1 : ℝ) 1, 2 * g t = c * (f t + f (-t))) →
    Integrable g ν ∧ (∫ t, g t ∂ν) = c * ∫ t, f t ∂ν := by
  intro ν hf he
  have hr := self_angular_reflect a
  have hi : Integrable (fun t => f (-t)) ν := hr.integrable_comp_of_integrable hf
  have h : (∫ t, f (-t) ∂ν) = ∫ t, f t ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  refine self_pair_mean (F := fun t => c * f t) (G := fun t => c * f (-t))
    (hf.const_mul c) (hi.const_mul c) (integral_const_mul _ _) ?_ ?_
  · rw [integral_const_mul, h]
  · filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [he t (abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)), mul_add]

private theorem hd_spread_split (a : 𝔼) (ha : ‖a‖ = 1) (q : ℝ → 𝕋 → 𝔽)
    (hq : ContinuousOn q.uncurry 𝕂) (S : 𝕄) :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let T := (54 : ℝ) • S
    let F := fun (c : ℝ) t η => (1 / 2 : ℝ) • (q t η + c • q (-t) η)
    let Y := fun t => ∫ η : 𝕋, r t * ⟪q t η, selfAKLower S η⟫ ∂σ
    let K := fun t => ∫ η : 𝕋, r t * (selfAKTheta S η * ‖q t η‖ ^ 2) ∂σ
    let L := fun t => Real.sqrt 3 * r t * (∫ η : 𝕋, ⟪F 1 t η, selfAKLower T η⟫ ∂σ)
    let J := fun c t => r t * (∫ η : 𝕋, selfAKTheta T η * ‖F c t η‖ ^ 2 ∂σ)
    Integrable L ν ∧ Integrable (fun t => J 1 t + J (-1) t) ν ∧
      (∫ t, L t ∂ν) = Real.sqrt 3 * 54 * (∫ t, Y t ∂ν) ∧
      (∫ t, J 1 t + J (-1) t ∂ν) = 54 * (∫ t, K t ∂ν) := by
  intro r ν T F Y K L J
  have cr : ContinuousOn (fun x : ℝ × 𝕋 => r x.1) 𝕂 :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt.continuousOn
  have cw : Continuous (fun x : ℝ × 𝕋 => (x.2 : 𝔽)) :=
    continuous_subtype_val.comp continuous_snd
  have ch : ContinuousOn (fun x : ℝ × 𝕋 => selfAKLower S x.2) 𝕂 :=
    ((self_axes_tests_continuous S).1.comp cw).continuousOn
  have ct : ContinuousOn (fun x : ℝ × 𝕋 => selfAKTheta S x.2) 𝕂 :=
    ((self_axes_tests_continuous S).2.comp cw).continuousOn
  have iy : Integrable Y ν :=
    (self_adjacent_integrable a ha (cr.mul (hq.inner (𝕜 := ℝ) ch))).integral_prod_left
  have ik : Integrable K ν :=
    (self_adjacent_integrable a ha (cr.mul (ct.mul (hq.norm.pow 2)))).integral_prod_left
  have he (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      2 * L t = Real.sqrt 3 * 54 * (Y t + Y (-t)) ∧
      2 * (J 1 t + J (-1) t) = 54 * (K t + K (-t)) := by
    have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
    have hr : r (-t) = r t := by simp [r]
    unfold Y K
    rw [hr]
    exact self_hd_spread_polar (self_aw_slice hq ht) (self_aw_slice hq hn) S (r t)
  obtain ⟨il, el⟩ := hd_spread_mean a ha (Real.sqrt 3 * 54) Y L iy fun t ht => (he t ht).1
  obtain ⟨ij, ej⟩ := hd_spread_mean a ha 54 K (fun t => J 1 t + J (-1) t) ik
    fun t ht => (he t ht).2
  exact ⟨il, ij, el, ej⟩

/-- The constant, linear and quadratic terms of (AX5) for the two reflected fields. -/
theorem self_hd_spread {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M₀ := 75 * Real.pi / 256
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
    let T := (54 : ℝ) • S₀
    let L := fun t => Real.sqrt 3 * r t * (∫ η : 𝕋, ⟪F 1 t η, selfAKLower T η⟫ ∂σ)
    let J := fun c t => r t * (∫ η : 𝕋, selfAKTheta T η * ‖F c t η‖ ^ 2 ∂σ)
    Integrable L ν ∧ Integrable (fun t => J 1 t + J (-1) t) ν ∧
      selfWSSpread u e f α = M₀ * (54 * ‖S₀‖ ^ 2) + (∫ t, L t ∂ν) +
        ∫ t, J 1 t + J (-1) t ∂ν := by
  intro B a r Z q F ν M₀ ρ S₀ T L J
  have cw : ContinuousOn (fun x : ℝ × 𝕋 => (x.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cq : ContinuousOn (fun x : ℝ × 𝕋 => q x.1 x.2) 𝕂 :=
    (self_aw_coordinates hu e f).2.sub cw
  obtain ⟨il, ij, el, ej⟩ :=
    hd_spread_split a (e.norm_eq_one _) (fun t η => q t η) cq S₀
  refine ⟨il, ij, ?_⟩
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ el.symm) ej.symm
  change 54 * M₀ * ‖S₀‖ ^ 2 = M₀ * (54 * ‖S₀‖ ^ 2)
  ring

end HarmonicMap
