module

public import HarmonicMap.SixSphere.SelfOSComponent
public import HarmonicMap.SixSphere.SelfG18Decomposition
public import HarmonicMap.SixSphere.SelfAxisFlip
public import HarmonicMap.SixSphere.EvenSums

/-!
# The global bound on the first angular mass

III.5F.3 of `main.tex`. Sum the first angular column in
the matched target frame. The quadratic part is the odd
projection for reflection of the last source coordinate.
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

/-- The mixed quadratic and the even tail in (G18) control the angular-one mass. -/
theorem self_os_global {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let y := fun (k : Fin 7) (t : ℝ) (w : 𝔽) => (⟪u (Z t w), f k⟫ : ℝ)
    let Y := fun k t => harmonicProj 5 1 (fun η : 𝕋 => (y k t η + y k (-t) (-(η : 𝔽))) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    (∑ k, ∫ t, ‖Y k t‖ ^ 2 ∂ν) ≤ M + ∑' j : ℕ, degreeMass u (2 * j + 4) := by
  intro ι a r Z y Y ν M
  obtain ⟨R, hr, he⟩ := self_axis_flip e (Fin.last 6)
  obtain ⟨S, hS, ha, hm⟩ := self_axis_pullback hr e
    (fun i => if Fin.last 6 = i then (-1 : ℝ) else 1) he
  have h₀ := self_reflection_constants ha
  let P := fun (k : Fin 7) (j : ℕ) => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f k⟫)
  let H := fun k => ‖(2 : ℝ)⁻¹ • (P k 2 - S (P k 2))‖ ^ 2
  let B := fun k (j : ℕ) => ‖P k (2 * j + 4)‖ ^ 2
  have h (k : Fin 7) : Summable (B k) ∧ (∫ t, ‖Y k t‖ ^ 2 ∂ν) ≤ H k + ∑' j, B k j :=
    self_os_component hu e (f k) hS h₀ hm
  have hM : ∑ k, H k = M := (self_g_eighteen_decomposition hu e f he ha hS hm).1
  have hB (j : ℕ) : degreeMass u (2 * j + 4) = ∑ k, B k j := by
    rw [degreeMass_eq_sum_normSq]
    exact (self_g_eighteen_target_mass hu f (2 * j + 4) (ContinuousLinearMap.id ℝ 𝓛)).symm
  refine (Finset.sum_le_sum fun k _ => (h k).2).trans ?_
  rw [Finset.sum_add_distrib, hM]
  simp_rw [hB]
  rw [Summable.tsum_finsetSum (fun i _ => (h i).1)]

end HarmonicMap
