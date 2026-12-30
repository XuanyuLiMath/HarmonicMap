module

public import HarmonicMap.SixSphere.SelfXYOneNorms
public import HarmonicMap.SixSphere.SelfXYOnePairing
import HarmonicMap.SixSphere.SelfAngularCoordinates
import Mathlib.Tactic.Linarith

/-!
# Seventh-column estimate on a smooth link

III.4C.1, (XY1) of `main.tex`. The angular average and the complement
use the same weak coordinate as the preceding radial estimates.
The transverse direction may vanish.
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

/-- Estimate (XY1) for the last bracket of (XY) on the matched smooth link. -/
theorem self_xy_one {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (T : 𝔼 →L[ℝ] 𝔼) (ht : T (e (Fin.last 6)) = 0)
    (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc)
    (j : 𝔼) (hj : ⟪e (Fin.last 6), j⟫ = (0 : ℝ)) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let y := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * Z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * Z ξ ^ 2
    let W := fun ξ => 6.25 * k ξ * ⟪ξ, j⟫ - ⟪ξ, j⟫ *
      (3 * gradInner (homExt u) (homExt v) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
        ⟪u ξ, conformalField v j ξ⟫
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y₀ := fun z => ∫ η, y (F z η) ∂σ
    let Y := ∫ z, y₀ z ^ 2 ∂ν
    let R := ∫ z, (∫ η, y (F z η) ^ 2 ∂σ) - y₀ z ^ 2 ∂ν
    let ε := 75 * Real.pi / 256 - (∑ i : Fin 6, α i.castSucc) / 7
    ε < 0.01865 → linkEnergy u - 6 < 0.388 →
    |0.2 * (∫ ξ : 𝕊, y ξ ^ 2 * W ξ ∂μ)| ≤ 0.60 * ‖j‖ ^ 2 + 0.346 * Y + 2.15 * R := by
  intro B₀
  obtain ⟨B, p, hB, h, -, hp, -, -, -⟩ := self_angular_coordinates e
  have hj' : j = B (p j) := by
    have h₁ := hp j
    rw [real_inner_comm (e (Fin.last 6)) j, hj, zero_smul, add_zero] at h₁
    exact h₁
  rw [← show ⇑B = B₀ from funext hB, hj', B.norm_map]
  intro a y Z k v dk W ν F y₀ Y R ε he hE
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cy : Continuous fun ξ : 𝕊 => y ξ :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
  have cw : Continuous fun ξ : 𝕊 => W ξ := (self_xy_one_continuous hu a ha T (B (p j))).1
  have hb (ξ : 𝔼) (hξ : ξ ∈ sphere 0 1) : |y ξ| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ), f.norm_eq_one, one_mul]
  obtain ⟨h₁, h₂⟩ := self_xy_one_norms hu hharm hA T ht hT B p hB h hp (p j) he hE
  exact self_xy_one_pairing B a h ha p hp y W cy cw hb ‖p j‖ h₁ h₂

end HarmonicMap
