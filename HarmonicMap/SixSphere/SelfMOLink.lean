module

public import HarmonicMap.SixSphere.SelfMOSplit
public import HarmonicMap.SixSphere.SelfMOEntry
public import HarmonicMap.SixSphere.SelfMOBlock
public import HarmonicMap.SixSphere.SelfMGLink
public import HarmonicMap.SixSphere.SelfHRMatrix
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Separation of the first angular price on the link

III.6B.4 of `main.tex`. Use the same centered profiles as in (ET2). Only
the trace and symmetric matrix have nonzero constant shifts.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Entrywise prices of the three summands of (RE12) on the fixed singular frame. -/
theorem self_mo_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let d := selfHRSource x (firstHarmonicMass u)
    selfHRFirst u e f α x =
      selfMOPrice ν h (1 - h₀) ((∑ i, d i) / Real.sqrt 6) +
      (∑ i, ∑ j, selfMOPrice ν (fun t => S t i j) (S₀ i j) (selfMOCubic d i j)) +
      (∑ i, ∑ j, selfMOPrice ν (fun t => N t i j) 0 0) := by
  intro ι a r Z M₁ O M₀ m S₀ h₀ ν h S N d
  let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
  let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
  let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
    ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
  let D := diagonal (fun i : Fin 6 => Real.sqrt 6 / (7 * M₀) * α i.castSucc)
  let T := fun z => A z - D
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, -, cs, cn, -, -, hsn, -⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  have hg : ∀ᵐ t ∂ν, A t = (Real.sqrt 6)⁻¹ • (O t + 1) := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact self_hr_matrix hu e f t ⟨by nlinarith [sq_nonneg (t + 1)],
      by nlinarith [sq_nonneg (t - 1)]⟩
  have hT : ∀ᵐ t ∂ν, T t = selfMOJoin (h t) (S t) (N t) := by
    filter_upwards [hg] with t ht
    unfold T
    rw [ht]
    exact (self_mo_frame (O t) α).1
  have he : ∀ᵐ t ∂ν, A t = selfMOJoin (h t + (1 - h₀)) (S t + S₀) (N t + 0) := by
    filter_upwards [hg] with t ht
    exact ht.trans (self_mo_frame (O t) α).2
  have h₁ : selfHRFirst u e f α x = selfMOBlock ν T A (diagonal d) :=
    self_mo_block hu e f hA hα hs hx hsq
  have h₂ := self_mo_split a ha (A := A) (T := T) (h := h) (S := S) (N := N)
    hh cs cn (fun t => (hsn t).1) (fun t => (hsn t).2.1)
    (fun t => (hsn t).2.2) hs₀ ht₀ (1 - h₀) d hT he
  exact h₁.trans (h₂.trans (congrArg₂ (· + ·)
    (congrArg (_ + ·) (self_mo_entry a ha S cs S₀ (selfMOCubic d)))
    (self_mo_entry a ha N cn 0 0)))

end HarmonicMap
