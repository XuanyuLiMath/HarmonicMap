module

public import HarmonicMap.SixSphere.SelfWJLink
public import HarmonicMap.SixSphere.SelfWJOddLink
public import HarmonicMap.SixSphere.SelfWJExchange
public import HarmonicMap.SixSphere.SelfWJUpper
public import HarmonicMap.SixSphere.SelfWJLow
public import HarmonicMap.SixSphere.SelfWJBalance
import HarmonicMap.SixSphere.SelfAWDiagonalProfiles
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Radial integration of the first multiplier estimate

III.4E.1 of `main.tex`. Combine the angular series estimate with
the odd part of the degree-two radial term. The other radial terms,
the rotation pairing, and the weak penalty of (4C.2) are separate.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The integrated estimate for the centered part of (4C.3) with both series summable. -/
theorem self_wj_radial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let M := 75 * Real.pi / 256
    let m₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let T := (Real.sqrt 6 / (7 * M)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m₀)
    let p := 52 * ‖T‖ / 6.85
    let s := fun z : ℝ => 1 - z ^ 2
    let A := fun z : ℝ => 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n z => selfWRPotential z + L n * (A z + selfWRSigma / s z)
    let m := fun i z => ‖harmonicProj 5 i (fun η : 𝕋 => y z η)‖ ^ 2
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫
    let Y := fun z => ∫ η : 𝕋, y z η ∂σ
    let C := fun z => 54 * r z * (∫ η : 𝕋, θ η * (y z η - Y z) ^ 2 ∂σ)
    let O := fun z (η : 𝕋) => (y z η - y (-z) (-(η : 𝔽))) / 2
    let X := fun z (η : 𝕋) => (⟪conformalField u a (F z η), b⟫ : ℝ)
    let D := fun z => (selfWRBc + 1.14 * s z + selfWRSigma / s z) *
      ‖harmonicProj 5 2 (X z)‖ ^ 2
    let P := fun z => (W 1 z - 8.62 * p * r z) * m 1 z +
      (22.49 + 53.31 * s z + 9.34 / s z - 14 * r z) * m 2 z + 82 * m 3 z
    let U := fun (n : ℕ) z => 3 * L (n + 4) * m (n + 4) z
    let H := fun (n : ℕ) z => W (n + 1) z * m (n + 1) z
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    p ≤ 1 →
    Summable (fun n => ∫ z, U n z ∂ν) ∧ Summable (fun n => ∫ z, H n z ∂ν) ∧
      (∫ z, P z ∂ν) + (∑' n, ∫ z, U n z ∂ν) + 36 * (∫ z, ‖harmonicProj 5 2 (O z)‖ ^ 2 ∂ν) ≤
        (∑' n, ∫ z, H n z ∂ν) + (∫ z, C z ∂ν) + ∫ z, D z ∂ν := by
  intro I a b r F w y M m₀ T p s A L W m θ Y C O X D P U H ν hp
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have ca : Continuous A := by unfold A; fun_prop
  have cv : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
  have ha' (z : ℝ) (hz : 0 < 1 - z ^ 2) : 0 ≤ A z := by
    unfold A
    linarith only [hz]
  have hs (z : ℝ) (hz : 0 < 1 - z ^ 2) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z (sub_pos.mp hz).le).inner ℝ contDiffOn_const
  have hj (n) : ContinuousOn (fun z => harmonicProj 5 n (fun η : 𝕋 => y z η)) (Icc (-1) 1) :=
    (self_aw_projection hu e b n).1
  have hm (n) : ContinuousOn (m n) (Icc (-1) 1) := by
    simp only [m, sq]
    exact (hj n).norm.mul (hj n).norm
  obtain ⟨hy, -, hg, -⟩ := self_aw_diagonal_profiles hu e f
  obtain ⟨iU, -, hU⟩ := self_wj_upper a ha (y := y) hg hs hj
  obtain ⟨iE, -, hH⟩ := self_wj_exchange a ha (y := y) hy hg hs hj ca cv
    (show 0 ≤ selfWRSigma by norm_num [selfWRSigma]) ha'
  have iC : Integrable C ν := (self_aw_three_link hu hA).2.2.2.2.2.1
  have iP : Integrable P ν := by
    have hl := self_wj_low a ha p ca (hm 1) (hm 2) (hm 3)
    have h₁ : L 1 = 5 := by norm_num [L]
    unfold P W
    rw [h₁]
    exact hl
  refine ⟨hU.summable, hH.summable, self_wj_balance (U := U) (T := H)
    (O := fun z => ‖harmonicProj 5 2 (O z)‖ ^ 2) (D := D) iP iE iC iU hU hH ?_
    (self_wj_odd_link hu e f)⟩
  filter_upwards [(self_angular_poles a ha).1] with z hz
  exact self_wj_link hu hA z hz hp

end HarmonicMap
