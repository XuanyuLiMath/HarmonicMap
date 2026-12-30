module

public import HarmonicMap.SixSphere.SelfWJSlice
public import HarmonicMap.SixSphere.SelfAWThreeLink
import HarmonicMap.SixSphere.SelfAngularSmooth
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfTwoBThreeScalar
import Mathlib.Tactic.Positivity

/-!
# The weak angular comparison in the matched frame

III.4E.1 of `main.tex`. Use the spread matrix of (AX5) and the
last target component of the link on the open latitude interval.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The height-by-height estimate for the centered term in the matched (AX5). -/
theorem self_wj_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (z : ℝ) (hz : 0 < 1 - z ^ 2) :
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
    let s := 1 - z ^ 2
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n => selfWRPotential z + L n * (A + selfWRSigma / s)
    let m := fun i => ‖harmonicProj 5 i (fun η : 𝕋 => y z η)‖ ^ 2
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫
    let Y := ∫ η : 𝕋, y z η ∂σ
    let V := (∫ η : 𝕋, y z η ^ 2 ∂σ) - Y ^ 2
    let G := ∫ η : 𝕋, gradNormSq (homExt (y z)) η ∂σ
    p ≤ 1 →
    (W 1 - 8.62 * p * r z) * m 1 + (22.49 + 53.31 * s + 9.34 / s - 14 * r z) * m 2 +
      82 * m 3 + (∑' n : ℕ, 3 * L (n + 4) * m (n + 4)) ≤
      (A + selfWRSigma / s) * G + selfWRPotential z * V +
        54 * r z * (∫ η, θ η * (y z η - Y) ^ 2 ∂σ) := by
  intro I
  obtain ⟨J, hI, h, -⟩ := self_angular_frame e
  rw [← show ⇑J = I from funext hI]
  intro a b r F w y M m₀ T p s A L W m θ Y V G hp
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hr : r z ^ 2 + z ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt hz.le, sub_add_cancel]
  have hy : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    (self_angular_smooth hu J a h ha _ z hr).1.inner ℝ contDiffOn_const
  obtain ⟨hs, ht, -⟩ := self_aw_three_link hu hA
  have hk : 54 * ‖T‖ ≤ 7.114 * p := self_axes_multiplier (norm_nonneg _)
  exact self_wj_slice T hs ht hk (by unfold p; positivity) hp hz hy

end HarmonicMap
