module

public import HarmonicMap.SixSphere.SelfAWDiagonalLink
public import HarmonicMap.SixSphere.SelfAWDiagonalIntegrable
public import HarmonicMap.Defs.SelfWRFour
import HarmonicMap.SixSphere.SelfAWDiagonalProfiles
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The weak diagonal on the matched link

III.4C.2, (4C.2) of `main.tex`. The signed height measure excludes
the poles. Keep the antipodal pairing in each angular degree.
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

/-- Stated once for its uses here and in `SelfWZPoint`. -/
theorem self_aw_diagonal_mean (z d y : ℝ) :
    (selfWRBc + 1.14 * (1 - z ^ 2) + selfWRSigma / (1 - z ^ 2)) * d ^ 2 +
      selfWRPotential z * y ^ 2 = selfWRForm z d y := by
  unfold selfWRForm
  ring

/-- Signed-height integral of the diagonal series and parity pairing in (4C.2). -/
theorem self_aw_diagonal_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y₀ α : ℝ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let G := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let H := fun t (η : 𝕋) => gradNormSq (homExt w) (F t η)
    let M := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let Y := fun n t => harmonicProj 5 (n + 1) (fun η : 𝕋 => y t η)
    let X := fun n t => harmonicProj 5 (n + 1) (D t)
    let E := fun t (η : 𝕋) => (y t η + y (-t) (-(η : 𝔽))) / 2
    let O := fun t (η : 𝕋) => (y t η - y (-t) (-(η : 𝔽))) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let B := fun z => selfWRBc + 1.14 * s z
    let A := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let W := fun z : ℝ => selfWRSixD β Y₀ (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β Y₀ (z ^ 2)
    let k := fun z => 2 * α * z * C z
    let R := fun z => ∫ η, B z * D z η ^ 2 + A z * G z η + selfWRSigma * H z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let L := fun z => selfWRForm z (∫ η, D z η ∂σ) (∫ η : 𝕋, y z η ∂σ)
    let P := fun z => (W z + 2.625 + 2.15) * M z
    let J := fun z => k z * ((M z - M (-z)) / 4)
    let T := fun (n : ℕ) z => (B z + selfWRSigma / s z) * ‖X n z‖ ^ 2 +
      (selfWRPotential z + ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A z + selfWRSigma / s z) -
        W z - 2.625 - 2.15) * ‖Y n z‖ ^ 2 +
      k z * ⟪harmonicProj 5 (n + 1) (E z), harmonicProj 5 (n + 1) (O z)⟫
    Integrable R ν ∧ Integrable L ν ∧ Integrable P ν ∧ Integrable J ν ∧
      Integrable (fun z => ∑' n, T n z) ν ∧
      (∫ z, ∑' n, T n z ∂ν) =
        (∫ z, R z ∂ν) - (∫ z, L z ∂ν) - (∫ z, P z ∂ν) + ∫ z, J z ∂ν := by
  intro I a b r F w y D G H M Y X E O ν s B A W C k R L P J T
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hA : Continuous A := by unfold A; fun_prop
  have hW : Continuous W := by unfold W selfWRSixD; fun_prop
  have hk : Continuous k := by unfold k C selfWRFourC selfWRFourB; fun_prop
  obtain ⟨cy, hd, hg, hh⟩ := self_aw_diagonal_profiles hu e f
  have hi : Integrable R ν ∧ Integrable L ν ∧ Integrable P ν ∧ Integrable J ν :=
    self_aw_diagonal_integrable a ha (y := fun z (η : 𝕋) => y z η) cy hd hg hh hA hW hk
  obtain ⟨iR, iL, iP, iJ⟩ := hi
  have he : (fun z => R z - L z - P z + J z) =ᵐ[ν] (fun z => ∑' n, T n z) := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have hs := self_aw_diagonal_link hu e f z hz (A z) (B z) selfWRSigma
      (selfWRPotential z) (W z) (k z)
    have hl : (B z + selfWRSigma / s z) * (∫ η, D z η ∂σ) ^ 2 +
        selfWRPotential z * (∫ η : 𝕋, y z η ∂σ) ^ 2 = L z := self_aw_diagonal_mean z _ _
    rw [← hl]
    exact hs.tsum_eq.symm
  have i₁ : Integrable (fun z => R z - L z) ν := iR.sub iL
  have i₂ : Integrable (fun z => R z - L z - P z) ν := i₁.sub iP
  refine ⟨iR, iL, iP, iJ, (i₂.add iJ).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_add i₂ iJ, integral_sub i₁ iP, integral_sub iR iL]

end HarmonicMap
