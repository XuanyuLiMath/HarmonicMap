module

public import HarmonicMap.SixSphere.SelfHRColumn
public import HarmonicMap.SixSphere.SelfHRTails

/-!
# High spherical energy of the smooth displacement

III.5B.2–4 of `main.tex`. The three tails from (RE11) and (RE12)
control the entire σ-weighted spherical energy in (HT3) and (HT4).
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Collect the high spherical estimates for the two actual latitude parities. -/
theorem self_hr_collect {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {a₀ t₀ σ₀ : ℝ}
    (hb : σ₀ ≤ a₀) (ht : σ₀ ≤ 0.60 * t₀) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => F c t η l)
    let X := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => D c t η l)
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun (odd : Bool) k => if odd then (fun ξ => (y k ξ - y k (-ξ)) / 2)
      else (fun ξ => (y k ξ + y k (-ξ)) / 2)
    let V := fun o k i t => harmonicProj 5 i (fun η : 𝕋 => H o k (Z t η))
    let W := fun o k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H o k)) (Z t η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let A := fun o k i t =>
      (‖W o k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V o k i t‖ ^ 2) / s t
    let E := fun o i => ∑ k, ∫ t, A o k i t ∂ν
    let L := fun c i t => ((∑ k, ‖X c i t k‖ ^ 2) +
      sphericalEigenvalue 5 i * (∑ k, ‖x c i t k‖ ^ 2)) / s t
    let R := fun c i => ∫ t, L c i t ∂ν
    (∀ o k i, Integrable (A o k i) ν) →
    Summable (fun i => E false (i + 4)) →
    Summable (fun i => E true (2 * i + 4)) →
    Summable (fun i => E true (2 * i + 5)) →
    (∀ c, c = 1 ∨ c = -1 →
      (∀ i, Integrable (L c (i + 4)) ν ∧ (∀ᵐ z ∂ν, 0 ≤ L c (i + 4) z)) ∧
      Summable (fun i => R c (i + 4))) ∧
    σ₀ * ((∑' i, R 1 (i + 4)) + ∑' i, R (-1) (i + 4)) ≤
      a₀ * (∑' i, E false (i + 4)) + a₀ * (∑' i, E true (2 * i + 4)) +
        0.60 * t₀ * (∑' i, E true (2 * i + 5)) := by
  intro B a r Z q d F D x X y H V W ν s A E L R hi sa se so
  have h (i : ℕ) := self_hr_column hu e f (j := i + 4) (by omega)
    (fun o k => hi o k _)
  have hp (i) : 0 ≤ R 1 (i + 4) :=
    integral_nonneg_of_ae ((h i).2.1 1 (.inl rfl)).2
  have hn (i) : 0 ≤ R (-1) (i + 4) :=
    integral_nonneg_of_ae ((h i).2.1 (-1) (.inr rfl)).2
  obtain ⟨sp, sn, h'⟩ := self_hr_tails (A := E false) (C := E true) hp hn
    (fun i => (h i).1 false) (fun i => (h i).1 true) (fun i => (h i).2.2) sa se so hb ht
  refine ⟨fun c hc => ⟨fun i => (h i).2.1 c hc, ?_⟩, h'⟩
  rcases hc with rfl | rfl
  · exact sp
  · exact sn

end HarmonicMap
