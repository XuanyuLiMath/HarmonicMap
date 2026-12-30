module

public import HarmonicMap.SixSphere.SelfXYOne
public import HarmonicMap.SixSphere.SelfXYOneCentered
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seventh-column error in the cost variables of the weak comparison

III.4C.1–2 of `main.tex`. Use the same strong coordinates as
the trial and the centered angular mass of (4B.4). The numerical
inputs are those of the non-isometric branch of (G19).
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The last term of (XY) is controlled by the costs of (XY1) on the matched frame. -/
theorem self_xy_one_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.938 < firstHarmonicMass u) (hz : (linkEnergy u - 6) / firstHarmonicMass u < 0.388)
    (T : 𝔼 →L[ℝ] 𝔼) (ht : T (e (Fin.last 6)) = 0)
    (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc)
    (j : 𝔽) {ℓ : ℝ} (hl : ℓ < 0.10) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let y := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * Z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * Z ξ ^ 2
    let W := fun ξ => 6.25 * k ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt v) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
        ⟪u ξ, conformalField v (B j) ξ⟫
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y₀ := fun z => ∫ η, y (F z η) ∂σ
    let Y := ∫ z, y₀ z ^ 2 ∂ν
    let N := ∫ z, (∫ η, (y (F z η) - y₀ z) ^ 2 ∂σ) ∂ν
    let ε := 75 * Real.pi / 256 - (∑ i : Fin 6, α i.castSucc) / 7
    ε < 0.01465 + 0.040 * ℓ →
    |∫ ξ : 𝕊, 2 * 0.10 * y ξ ^ 2 * W ξ ∂μ| ≤ 0.60 * ‖j‖ ^ 2 + 0.346 * Y + 2.15 * N := by
  intro B a y Z k v dk W ν F y₀ Y N ε he
  obtain ⟨B', hb, h, -⟩ := self_angular_frame e
  have hj : ⟪a, B j⟫ = (0 : ℝ) := by rw [real_inner_comm, ← show ⇑B' = B from funext hb, h]
  have hn : ‖B j‖ = ‖j‖ := by rw [← show ⇑B' = B from funext hb, B'.norm_map]
  obtain ⟨hsum, -, -, hmass, hp⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs' : firstHarmonicMass u ≤ 1 := by
    rw [← hmass]
    exact le_hasSum hsum 1 fun i _ => hp i
  have hE : linkEnergy u - 6 < 0.388 :=
    ((div_lt_iff₀ (by linarith only [hs] : 0 < firstHarmonicMass u)).mp hz).trans_le
      (by linarith only [hs'])
  have he' : ε < 0.01865 := by linarith only [he, hl]
  have hy : Continuous fun ξ : 𝕊 => y ξ :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
  have hc := (self_xy_one_centered e y hy).1
  have hxy := self_xy_one hu.toIsSmoothLink hu.harmonic hA T ht hT (B j) hj he' hE
  rw [hn] at hxy
  change (∫ z, (∫ η, y (F z η) ^ 2 ∂σ) - y₀ z ^ 2 ∂ν) = N at hc
  rw [← hc]
  simp_rw [mul_assoc (2 * (0.10 : ℝ))]
  rw [integral_const_mul, show 2 * (0.10 : ℝ) = 0.2 by norm_num]
  exact hxy

end HarmonicMap
