module

public import HarmonicMap.SixSphere.SelfDeltaApplied
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# The weak angular variance at signed height

III.4C.2 of `main.tex`. The weak rotation pairing is a difference
of variances. This gives a continuous radial representative without
an exchange of an infinite sum and an integral.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem delta_mean_continuous (y : ℝ → 𝔽 → ℝ)
    (hy : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) (Set.prod (Icc (-1) 1) univ)) :
    ContinuousOn (fun z => ∫ η : 𝕋, y z η ∂σ) (Icc (-1) 1) := by
  let J := Icc (-1 : ℝ) 1
  let g := fun (t : J) (η : 𝕋) => y t η
  have hc : Continuous g.uncurry :=
    hy.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ _⟩)
  have h := continuous_parametric_integral_of_continuous («μ» := σ) hc isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : J => ∫ η, g t η ∂σ
  simpa only [setIntegral_univ] using h

private theorem delta_slice_continuous {y : ℝ → 𝔽 → ℝ}
    (cy : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) (Set.prod (Icc (-1) 1) univ))
    (t : ℝ) (ht : t ^ 2 ≤ 1) : Continuous fun η : 𝕋 => y t η := by
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  have hh : Continuous (fun η : 𝕋 => (t, η)) := continuous_const.prodMk continuous_id
  exact cy.comp_continuous hh (fun _ => ⟨ht', mem_univ _⟩)

private theorem delta_variance_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b : 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let U := fun (t : ℝ) (η : 𝔽) => u (B (Real.sqrt (1 - t ^ 2) • η) + t • a)
    let y := fun t η => (⟪U t η, b⟫ : ℝ)
    let Y := fun t => ∫ η : 𝕋, y t η ∂σ
    let V := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - Y t ^ 2
    ContinuousOn V (Icc (-1) 1) ∧ ∀ t : ℝ, t ^ 2 ≤ 1 → Continuous fun η : 𝕋 => y t η := by
  intro B a U y Y V
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  have cu := (self_adjacent_continuous hu B' a h (e.norm_eq_one _)).1
  rw [show ⇑B' = B from funext hB] at cu
  have cy : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) (Set.prod (Icc (-1) 1) univ) :=
    cu.inner (𝕜 := ℝ) (continuousOn_const (c := b))
  exact ⟨(delta_mean_continuous (fun t η => y t η ^ 2) (cy.pow 2)).sub
    ((delta_mean_continuous y cy).pow 2), delta_slice_continuous (y := y) cy⟩

/-- At all heights the difference of weak variances accounts for Δ minus its strong part. -/
theorem self_delta_variance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let U := fun (t : ℝ) (η : 𝔽) => u (B (Real.sqrt (1 - t ^ 2) • η) + t • a)
    let p := fun t η => WithLp.toLp 2 (fun i : Fin 6 => (⟪U t η, f i.castSucc⟫ : ℝ))
    let y := fun t η => (⟪U t η, b⟫ : ℝ)
    let F := fun t => ∫ η : 𝕋, ⟪U t η, Ω η⟫ ∂σ
    let Y := fun t => ∫ η : 𝕋, y t η ∂σ
    let V := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - Y t ^ 2
    ContinuousOn V (Icc (-1) 1) ∧ ∀ z : ℝ, z ^ 2 ≤ 1 →
    let H := (F (-z) - F z) / 2
    let Hₑ := 1 - (F z + F (-z)) / 2
    let Δ := H - (Y z + Y (-z)) / 2 * ((Y z - Y (-z)) / 2) - Hₑ * H
    let R := fun (t : ℝ) (η : 𝕋) => p t η - F t • (η : 𝔽)
    let S := ∫ η, ⟪(1 / 2 : ℝ) • (R z η + R (-z) η),
      (1 / 2 : ℝ) • (R z η - R (-z) η)⟫ ∂σ
    Δ - S = (V z - V (-z)) / 4 := by
  intro B Ω a b U p y F Y V
  obtain ⟨hv, cs⟩ := delta_variance_continuous hu e b
  refine ⟨hv, ?_⟩
  intro z hz H Hₑ Δ R S
  have hw := self_delta_weak (y z) (y (-z)) (cs z hz) (cs (-z) (by rwa [neg_sq]))
  exact HasSum.unique (self_delta_applied hu e f z hz) hw

end HarmonicMap
