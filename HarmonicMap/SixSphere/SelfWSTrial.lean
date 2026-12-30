module

public import HarmonicMap.Defs.SelfComparison
public import HarmonicMap.Defs.SelfWRDensity
public import HarmonicMap.SixSphere.SelfWSTrialStrong
public import HarmonicMap.SixSphere.SelfWSTrialSplit
import HarmonicMap.SixSphere.SelfAWDiagonalProfiles
import HarmonicMap.SixSphere.SelfAWFourMatched
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The strong and weak parts of the trial difference

III.4G.4 of `main.tex`, item 1. In the integrated trial formula (W7),
keep the strong bracket separate and group the weak terms according
to the diagonal, the axial moment and the mixed rotation.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem ws_trial_collect {I S R N L α G U Z : ℝ}
    (h : I = S + R - α ^ 2 * N - 2 * α * L) (hn : N = 5 * U + 26.25 * Z) :
    let Λ := 5 - (9 / 4) * 0.68 / (1 + 0.10 / 4)
    let V := 1.69 * (13.5 + 6 * Λ / 1.1)
    I + α ^ 2 * (2 * V / 7 - 1.75 - Λ ^ 2 * G / (1.1 * 2.25)) =
      S + R + (2 * selfWRSeven / 7 - 1.75) * α ^ 2 -
        α ^ 2 * (Λ ^ 2 / (1.1 * (9 / 4)) * G + 5 * U + 26.25 * Z) - 2 * α * L := by
  intro Λ V
  rw [h, hn]
  unfold V Λ selfWRSeven
  ring

/-- Split (W7) into the strong bracket, the weak diagonal and the two axial terms. -/
theorem self_ws_trial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α₇ : ℝ) :
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let X := fun (z : ℝ) (η : 𝔽) => G (r z • η) + z • n
    let U := fun z η => u (X z η)
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let p := fun z η => P (U z η)
    let q := fun z η => p z η - η
    let g := fun z η => (⟪η, p z η⟫ : ℝ)
    let v := fun z η => p z η - g z η • η
    let κ := fun z : ℝ => 1 + 0.10 * z ^ 2
    let J := fun z => s z * (5.25 * κ z ^ 2 - 4 * 0.10 * z ^ 2 * κ z + 4 * 0.10 ^ 2 * z ^ 2 * s z)
    let A := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let B := fun z => selfWRBc + 1.14 * s z
    let D₀ := fun z => r z * (39.6812 - 9.8865 * z ^ 2)
    let lam := fun z => 5.1 * κ z ^ 2 - 4.5 * 0.68 * κ z
    let F := conformalField u n
    let S := fun z (η : 𝕋) => B z * ‖P (F (X z η))‖ ^ 2 +
      A z * (gradNormSq (homExt (q z)) η - 5 * ‖q z η‖ ^ 2) +
      lam z * ⟪q z η, currentOperator (q z) η - (5 : ℝ) • q z η⟫ -
      D₀ z * ‖q z η‖ ^ 2 + 5.1 * J z * ‖v z η‖ ^ 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let Str := fun z => ∫ η, S z η ∂σ
    let b := f (Fin.last 6)
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun z η => w (X z η)
    let Dc := fun z (η : 𝕋) => (⟪F (X z η), b⟫ : ℝ)
    let Gc := fun z (η : 𝕋) => gradNormSq (homExt (y z)) η
    let Hc := fun z (η : 𝕋) => gradNormSq (homExt w) (X z η)
    let R := fun z η => B z * Dc z η ^ 2 + A z * Gc z η + selfWRSigma * Hc z η +
      selfWRPotential z * y z η ^ 2
    let Rc := fun z => ∫ η, R z η ∂σ
    let l := α₇ ^ 2
    let Λ := 5 - (9 / 4) * 0.68 / (1 + 0.10 / 4)
    let c := Λ ^ 2 / (1.1 * (9 / 4))
    let D := l * (c * (∫ ξ, ‖F ξ‖ ^ 2 ∂μ) + 5 * (∫ ξ, w ξ ^ 2 ∂μ) +
      26.25 * (∫ ξ, (⟪(ξ : 𝔼), n⟫ * w ξ) ^ 2 ∂μ))
    let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10 : ℝ)
    let T := fun z (η : 𝕋) => (⟪fderiv ℝ (homExt (U z)) η (v z η), b⟫ : ℝ)
    let L := fun z => ∫ η, r z * z * (selfWRU (z ^ 2) * g z η * y z η + W * T z η) ∂σ
    Integrable Str ν ∧ selfTrialDifference u e f α₇ =
      (∫ z, Str z ∂ν) + (∫ z, Rc z ∂ν) + (2 * selfWRSeven / 7 - 1.75) * l -
        D - 2 * α₇ * (∫ z, L z ∂ν) := by
  intro n G s r X U P p q g v κ J A B D₀ lam F S ν Str b w y Dc Gc Hc R Rc l Λ c D W T L
  let Z := fun z (η : 𝕋) => (5 + 26.25 * z ^ 2) * y z η ^ 2
  let U₀ := fun z => 26.25 * κ z + 10 * 0.10 * s z + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
  let M := fun z (η : 𝕋) => r z * z * (U₀ z * g z η * y z η + W * T z η)
  have cs : ContinuousOn S.uncurry 𝕂 := self_ws_trial_strong hu e f
  obtain ⟨cy, cd, cg, ch⟩ := self_aw_diagonal_profiles hu e f
  obtain ⟨cg', -, ct, -⟩ := self_aw_four_profiles hu e f
  have cp {h : ℝ → ℝ} (hc : Continuous h) :
      ContinuousOn (fun x : ℝ × 𝕋 => h x.1) 𝕂 := (hc.comp continuous_fst).continuousOn
  have cb : Continuous B := by unfold B s; fun_prop
  have ca : Continuous A := by unfold A; fun_prop
  have cv : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
  have cu : Continuous U₀ := by unfold U₀ κ s; fun_prop
  have cr : Continuous r := by unfold r s; fun_prop
  have cR : ContinuousOn R.uncurry 𝕂 :=
    (((((cp cb).mul (cd.pow 2)).add ((cp ca).mul cg)).add
      ((continuousOn_const (c := selfWRSigma)).mul ch)).add ((cp cv).mul (cy.pow 2)))
  have cZ : ContinuousOn Z.uncurry 𝕂 :=
    (cp (h := fun z => 5 + 26.25 * z ^ 2) (by fun_prop)).mul (cy.pow 2)
  have cM : ContinuousOn M.uncurry 𝕂 := ((cp cr).mul continuous_fst.continuousOn).mul
    ((((cp cu).mul cg').mul cy).add ((continuousOn_const (c := W)).mul ct))
  obtain ⟨is, he⟩ := self_ws_trial_split n (e.norm_eq_one _) α₇ cs cR cZ cM
  have hm : (fun z => ∫ η, M z η ∂σ) = L := by
    funext z
    have h : U₀ z = selfWRU (z ^ 2) := self_aw_four_weight (z ^ 2)
    unfold M L
    simp only [h]
  rw [show (∫ z, ∫ η, M z η ∂σ ∂ν) = ∫ z, L z ∂ν from congrArg (fun l => ∫ z, l z ∂ν) hm] at he
  exact ⟨is, ws_trial_collect (G := ∫ ξ, ‖F ξ‖ ^ 2 ∂μ) he (self_ws_trial_moment hu e b)⟩

end HarmonicMap
