module

public import HarmonicMap.SixSphere.SelfAWFourLink
public import HarmonicMap.SixSphere.SelfAWFourIntegrable
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Integrated mixed series on the smooth link

III.4C.2 of `main.tex`. Separate the angular average and retain
the series in (4C.4) inside the integral over signed heights.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The rotation coefficient of (W7) in radial variables. -/
theorem self_aw_four_weight (x : ℝ) :
    26.25 * (1 + 0.10 * x) + 10 * 0.10 * (1 - x) + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10) =
      selfWRU x := by
  unfold selfWRU
  ring

/-- The two raw trial integrals split into their angular means and (4C.4). -/
theorem self_aw_four_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α : ℝ) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let g := fun z (η : 𝕋) => (⟪(η : 𝔽), p z η⟫ : ℝ)
    let y := fun z (η : 𝕋) => (⟪U z η, b⟫ : ℝ)
    let D := fun z (η : 𝕋) =>
      (⟪fderiv ℝ (homExt (U z)) η (p z η - g z η • (η : 𝔽)), b⟫ : ℝ)
    let b₁ := fun z (i : Fin 6) (η : 𝕋) => (⟪U z η, f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let Q := fun n m z => ∑ i, degreeStep 5 (n + 1) i (harmonicProj 5 m (b₁ z i))
    let V := fun n z => harmonicProj 5 (n + 1) (y z)
    let C := fun i z => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Q n n z, V n z⟫ +
      C ((n : ℝ) + 6) z * ⟪Q n (n + 2) z, V n z⟫
    let K := 0.45 * β + 1.5 * (Y / 10)
    let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10 : ℝ)
    let N := fun z : ℝ => (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - z ^ 2)
    let c := fun z => selfWRSixA β Y (z ^ 2) - α * z * selfWRU (z ^ 2)
    let M := fun z => (∫ η, g z η ∂σ) * (∫ η, y z η ∂σ)
    let R := fun z => ∫ η, r z *
      (selfWRSixA β Y (z ^ 2) * g z η * y z η - 4 * N z * K * D z η) ∂σ
    let L := fun z => ∫ η, r z * z * (selfWRU (z ^ 2) * g z η * y z η + W * D z η) ∂σ
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => 2 * r z * (c z * M z)
    let H := fun z => 2 * r z * ∑' n, T n z
    Integrable R ν ∧ Integrable L ν ∧ Integrable F ν ∧ Integrable H ν ∧
      2 * (∫ z, R z ∂ν) - 2 * α * (∫ z, L z ∂ν) =
        (∫ z, F z ∂ν) + ∫ z, H z ∂ν := by
  intro B a b r U p g y D b₁ Q V C T K W N c M R L ν F H
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hg, hy, hD, -⟩ := self_aw_four_profiles hu e f
  have hA : Continuous fun z : ℝ => selfWRSixA β Y (z ^ 2) := by
    unfold selfWRSixA
    fun_prop
  have hN : Continuous N := by unfold N; fun_prop
  have hU : Continuous fun z : ℝ => selfWRU (z ^ 2) := by unfold selfWRU; fun_prop
  have hi : Integrable R ν ∧ Integrable L ν ∧ Integrable F ν :=
    self_aw_four_integrable a ha hg hy hD hA hN hU K W α
  obtain ⟨iR, iL, iF⟩ := hi
  let G := fun z => 2 * R z - 2 * α * L z
  have iG : Integrable G ν := (iR.const_mul _).sub (iL.const_mul _)
  have he : (fun z => G z - F z) =ᵐ[ν] H := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have ht : G z = 2 * r z * (c z * M z + ∑' n, T n z) :=
      (self_aw_four_link hu e f β Y α z (sub_nonneg.mp hz.le)).2
    rw [ht, mul_add]
    unfold F H
    rw [add_sub_cancel_left]
  refine ⟨iR, iL, iF, (iG.sub iF).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sub iG iF]
  unfold G
  rw [integral_sub (iR.const_mul _) (iL.const_mul _), integral_const_mul, integral_const_mul]
  ring

end HarmonicMap
