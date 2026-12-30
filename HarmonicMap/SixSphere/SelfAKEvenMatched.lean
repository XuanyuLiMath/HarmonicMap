module

public import HarmonicMap.SixSphere.SelfAKTwoMatched
public import HarmonicMap.SixSphere.SelfAKEvenGaps
public import HarmonicMap.SixSphere.SelfAKEvenRetain

/-!
# The radially even form on the given smooth link

III.5A.3 of `main.tex`. The potential part includes the trace term from (4A.4).
Insert the weighted derivative, keeping all three nonnegative gaps.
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

/-- (AK2) and the three comparisons (AX6) on one matched frame. -/
theorem self_ak_even_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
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
    let E := fun t => (1 / 2 : ℝ) • (D t - D (-t))
    let DR := fun t => selfAKSym (E t)
    let DN := fun t => selfAKSkew (E t)
    let DH := fun t => selfAKTrace (E t)
    let L := fun t : ℝ => 50.2 + 13.5 * (1 - t ^ 2)
    let A := fun t : ℝ => 6.3536 + 1.14 * (1 - t ^ 2)
    let U := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (‖E t‖ ^ 2 / 6)
    let V := fun t => A t * (‖DR t‖ ^ 2 + ‖DN t‖ ^ 2 + DH t ^ 2)
    p < 1 → 0 ≤ ε → ε ≤ 0.01865 →
    (∫ t, L t * ‖R t‖ ^ 2 ∂ρ) ≤ (∫ t, A t * ‖DR t‖ ^ 2 ∂ρ) ∧
    (∫ t, L t * ‖N t‖ ^ 2 ∂ρ) ≤ (∫ t, A t * ‖DN t‖ ^ 2 ∂ρ) ∧
    (∫ t, L t * H t ^ 2 ∂ρ) ≤ (∫ t, A t * DH t ^ 2 ∂ρ) ∧
    Integrable (fun t => U t + G t) ρ ∧ Integrable (fun t => V t + C t) ρ ∧
    (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖S₀‖ ^ 2 +
      selfWSTrace u e f α + (∫ t, V t + C t ∂ρ) ≤ ∫ t, U t + G t ∂ρ := by
  intro B a M₀ m S₀ p F M D O ρ ε h₀ h H S R N r G C E DR DN DH L A U V hp hε hε'
  obtain ⟨B', -, hB, hb, -⟩ := self_angular_coordinates e
  have hm : ⇑B' = B := funext hB
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have ht := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [hm] at ht
  obtain ⟨cM, cD, hd⟩ := ht
  obtain ⟨hR, hN, hH⟩ := self_ak_profile_mean hu hA
  obtain ⟨gR, gN, gH⟩ := self_ak_even_gaps a ha S₀ h₀ cM cD hd hR hN hH
  obtain ⟨iG, iC, hq⟩ := self_ak_two_matched hu hA hp hε hε'
  have cE : ContinuousOn E (Icc (-1) 1) := (self_ak_even_meridian cM cD hd).2.1
  exact ⟨gR, gN, gH, self_ak_even_retain a ha cE iG iC hq⟩

end HarmonicMap
