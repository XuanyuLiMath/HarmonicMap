module

public import HarmonicMap.SixSphere.SelfWRBound
public import HarmonicMap.SixSphere.SelfWRRegular
public import HarmonicMap.SixSphere.SelfWRMean

/-!
# Weak radial estimate in a matched singular frame

III.4A.1–3, `main.tex` lines 13618–13837. Apply (WR) to
the actual angular average, with its weighted derivative and
the original two vector moments of the link.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The radial part of the weak comparison on the smooth link. -/
theorem self_wr_applied {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let F := fun z => ∫ η, y z η ∂σ
    let D := fun z => ∫ η, ⟪conformalField u a (X z η), f (Fin.last 6)⟫ ∂σ
    let α₇ := α (Fin.last 6)
    let p := fun t => (F t + F (-t)) / 2
    let g := fun t => (F t - F (-t)) / 2 - α₇ * t
    let m := ⟪sphereAverage u, f (Fin.last 6)⟫
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b := ⟪b₀, f (Fin.last 6)⟫
    let η := fun t => p t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    (∫ t, t ^ 2 * (selfWRW (r t) + 54) ^ 2 ∂ν) < 0.37 ∧
    -83.68 * m ^ 2 + 84.9 / 14 * m * b + 0.7015 * b ^ 2 +
        28.9 * (∫ t, η t ^ 2 ∂ν) + 3.07 * α₇ ^ 2 +
        ((37 + 18 * τ) * (∫ t, g t ^ 2 ∂ν) - 28 * τ * (∫ t, (t * g t) ^ 2 ∂ν)) +
        2 * α₇ * (∫ t, t * (selfWRW (r t) + 54) * g t ∂ν) ≤
      (∫ t, selfWRDensity α₇ t (D t) (F t) ∂ν) +
        (2 * selfWRSeven / 7 - 1.75) * α₇ ^ 2 := by
  intro B a ν r X y F D α₇ p g m b₀ b η
  obtain ⟨hf, hD, hd⟩ := self_wr_regular hu e f
  obtain ⟨h₀, hm, hb⟩ := self_wr_mean hu hA hf
  have h := self_wr_bound a (e.norm_eq_one _) hf hD hd α₇ ht ht' h₀
  rw [hm, hb] at h
  exact h

end HarmonicMap
