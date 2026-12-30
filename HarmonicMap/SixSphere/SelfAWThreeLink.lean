module

public import HarmonicMap.SixSphere.SelfAxesMatched
public import HarmonicMap.SixSphere.SelfAWThreeProfiles
import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAxesCoordinate
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The spread constraint with the weak angular mean separated

III.2B.3 and III.4C.2–3, (AX5) and (4C.3) of `main.tex`. Split the
displacement square into the strong and weak components, then separate
the weak mean and its pairing with the second angular projection.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem aw_three_strong (a : 𝔼) (ha : ‖a‖ = 1) {θ : 𝕋 → ℝ} (hθ : Continuous θ)
    {Q : ℝ → 𝕋 → 𝔽} {y : ℝ → 𝕋 → ℝ} (hQ : ContinuousOn Q.uncurry 𝕂)
    (hy : ContinuousOn y.uncurry 𝕂) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t => ∫ η, r t * (θ η * (‖Q t η‖ ^ 2 + y t η ^ 2)) ∂σ
    let J := fun t => ∫ η, r t * (θ η * ‖Q t η‖ ^ 2) ∂σ
    let W := fun t => 54 * r t * (∫ η, θ η * y t η ^ 2 ∂σ)
    Integrable W ν → Integrable J ν ∧
      54 * (∫ t, Z t ∂ν) = 54 * (∫ t, J t ∂ν) + ∫ t, W t ∂ν := by
  intro ν r Z J W iW
  have cr : ContinuousOn (fun q : ℝ × 𝕋 => r q.1) 𝕂 :=
    (continuousOn_const.sub (continuous_fst.continuousOn.pow 2)).sqrt
  have ct : ContinuousOn (fun q : ℝ × 𝕋 => θ q.2) 𝕂 := (hθ.comp continuous_snd).continuousOn
  have iJ : Integrable J ν := self_pair_integrable a ha
    (self_aw_mean (g := fun t η => r t * (θ η * ‖Q t η‖ ^ 2))
      (cr.mul (ct.mul (hQ.norm.pow 2))))
  refine ⟨iJ, ?_⟩
  have he : (fun t => 54 * Z t) =ᵐ[ν] fun t => 54 * J t + W t := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
    have h₁ : Integrable (fun η => θ η * ‖Q t η‖ ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ (hθ.mul ((self_aw_slice hQ ht').norm.pow 2))
    have h₂ : Integrable (fun η => θ η * y t η ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ (hθ.mul ((self_aw_slice hy ht').pow 2))
    unfold Z J W
    rw [integral_const_mul, integral_const_mul]
    simp only [mul_add, integral_add h₁ h₂]
    ring
  rw [← integral_const_mul, integral_congr_ae he, integral_add (iJ.const_mul 54) iW,
    integral_const_mul]

/-- The matched (AX5) identity with the centered square and mean pairing of (4C.3). -/
theorem self_aw_three_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let p₀ := fun t w => P (U t w)
    let y := fun t w => (⟪U t w, a'⟫ : ℝ)
    let Q := fun t w => p₀ t w - w
    let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
    let M := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let T := (Real.sqrt 6 / (7 * M)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m)
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
    let Y := fun t => ∫ η : 𝕋, r t * ⟪Q t η, H η⟫ ∂σ
    let Z := fun t => ∫ η : 𝕋, r t * (θ η * N t η) ∂σ
    let ψ := harmonicProj 5 2 (fun η : 𝕋 => θ η)
    let y₀ := fun t => ∫ η : 𝕋, y t η ∂σ
    let k := 54 * ‖T‖
    let θ₀ := NormedSpace.normalize ψ
    let J := fun t => ∫ η : 𝕋, r t * (θ η * ‖Q t η‖ ^ 2) ∂σ
    let C := fun t => 54 * r t * (∫ η : 𝕋, θ η * (y t η - y₀ t) ^ 2 ∂σ)
    let D := fun t => 2 * r t * (k * y₀ t * ⟪θ₀, harmonicProj 5 2 (fun η : 𝕋 => y t η)⟫)
    Tᵀ = T ∧ T.trace = 0 ∧ Integrable Y ν ∧ Integrable Z ν ∧
      Integrable J ν ∧ Integrable C ν ∧ Integrable D ν ∧
      54 * (∫ t, Z t ∂ν) = 54 * (∫ t, J t ∂ν) + (∫ t, C t ∂ν) + (∫ t, D t ∂ν) ∧
      54 * M * ‖T‖ ^ 2 + Real.sqrt 3 * 54 * (∫ t, Y t ∂ν) + 54 * (∫ t, J t ∂ν) +
        (∫ t, C t ∂ν) + (∫ t, D t ∂ν) = 0 := by
  intro B a a' P ν r F U p₀ y Q N M m T L H θ Y Z ψ y₀ k θ₀ J C D
  obtain ⟨hs, ht, iY, iZ, hax⟩ := self_axes_matched hu hA
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cy : ContinuousOn (fun t (η : 𝕋) => y t η).uncurry 𝕂 := (self_aw_coordinates hu e f).1
  have cp : ContinuousOn (fun t (η : 𝕋) => p₀ t η).uncurry 𝕂 := (self_aw_coordinates hu e f).2
  have cq : ContinuousOn (fun t (η : 𝕋) => Q t η).uncurry 𝕂 :=
    cp.sub (continuous_subtype_val.comp continuous_snd).continuousOn
  have cθ : Continuous (fun η : 𝕋 => θ η) :=
    (self_axes_tests_continuous T).2.comp continuous_subtype_val
  obtain ⟨iW, iC, iD, hW⟩ := self_aw_three_profiles a ha T hs ht cy
  obtain ⟨iJ, hJ⟩ := aw_three_strong a ha cθ cq cy iW
  have he : 54 * (∫ t, Z t ∂ν) = 54 * (∫ t, J t ∂ν) + (∫ t, C t ∂ν) + (∫ t, D t ∂ν) := by
    rw [add_assoc]
    exact hJ.trans (congrArg (fun x => 54 * (∫ t, J t ∂ν) + x) hW)
  refine ⟨hs, ht, iY, iZ, iJ, iC, iD, he, ?_⟩
  have hx : 54 * M * ‖T‖ ^ 2 + Real.sqrt 3 * 54 * (∫ t, Y t ∂ν) + 54 * (∫ t, Z t ∂ν) = 0 :=
    hax
  rw [he, ← add_assoc, ← add_assoc] at hx
  exact hx

end HarmonicMap
