module

public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfAKTraceMatched
public import HarmonicMap.SixSphere.SelfAKTwoApply
public import HarmonicMap.SixSphere.SelfAKProfileMean

/-!
# The even comparison in matched coordinates

III.5A.3 of `main.tex`. Identify the trace in the integrated estimate with the subtraction
already present in the Chapter 4 comparison.
-/

open MeasureTheory Metric Set Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- (AK2) on a smooth link, expressed using the trace form of the strong comparison. -/
theorem self_ak_two_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z + M (-z))
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let h₀ := ε / M₀
    let h := fun z => selfAKTrace (O z)
    let H := fun z => h z - h₀
    let S := fun t => selfAKSym (O t)
    let R := fun t => S t - S₀
    let N := fun t => selfAKSkew (O t)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let G := fun t => selfAKEvenRaw S₀ (S t) (N t) (h t) p (r t)
    let C := fun t => selfAKEvenBound (R t) (N t) (H t) p (r t)
    p < 1 → 0 ≤ ε → ε ≤ 0.01865 →
    Integrable G ρ ∧ Integrable C ρ ∧
    (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖S₀‖ ^ 2 +
      selfWSTrace u e f α + (∫ t, C t ∂ρ) ≤ ∫ t, G t ∂ρ := by
  intro B a M₀ m S₀ p F M O ρ ε h₀ h H S R N r G C hp hε hε'
  obtain ⟨hv, hz, hn, hk, z, he, -⟩ := self_ak_matched_scale α
  obtain ⟨B', -, hB, hb, -⟩ := self_angular_coordinates e
  have hm : ⇑B' = B := funext hB
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cM : ContinuousOn M (Icc (-1) 1) := by
    have c := (self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)).1
    rw [hm] at c
    exact c
  obtain ⟨hh, ht⟩ := self_ak_trace_matched hu e f α
  obtain ⟨hR, -, hH⟩ := self_ak_profile_mean hu hA
  obtain ⟨iG, iC, -, hq⟩ := self_ak_two_apply a ha S₀ hv hz z he hn hp.le hk hε hε'
    cM hh hR hH
  refine ⟨iG, iC, ?_⟩
  rw [ht]
  exact hq

end HarmonicMap
