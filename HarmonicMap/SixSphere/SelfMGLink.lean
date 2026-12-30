module

public import HarmonicMap.SixSphere.SelfMGMatrix
public import HarmonicMap.SixSphere.SelfLGProfiles
public import HarmonicMap.SixSphere.SelfLFProfiles
public import HarmonicMap.SixSphere.SelfAKProfileMean
public import HarmonicMap.SixSphere.SelfAKMatched

/-!
# The three centered energies of the smooth link

III.6B.4 of `main.tex`. Use the trace, symmetric and skew
coordinates of the same linear coefficient as in (EV7).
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

/-- Estimate (ET2) for each of the three profiles before the last completion. -/
theorem self_mg_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (E₁ t)
    let S' := fun t => selfAKSym (E₁ t)
    let N' := fun t => selfAKSkew (E₁ t)
    let C := fun (W : ℝ → 𝕄) (f : ℝ → ℝ) => Matrix.of (fun i j => ∫ t, f t * W t i j ∂ν)
    selfMGD * ((∫ t, selfMGThree t * h t ∂ν) -
        selfMGC / selfMGD * (∫ t, selfMGFive t * h t ∂ν)) ^ 2 ≤ selfMGEnergy ν h h' ∧
      selfMGD * ‖C S selfMGThree - (selfMGC / selfMGD) • C S selfMGFive‖ ^ 2 ≤
        selfMGEnergy ν (fun t => ‖S t‖) (fun t => ‖S' t‖) ∧
      selfMGD * ‖C N selfMGThree - (selfMGC / selfMGD) • C N selfMGFive‖ ^ 2 ≤
        selfMGEnergy ν (fun t => ‖N t‖) (fun t => ‖N' t‖) := by
  intro ι a r Z M₁ D₁₁ O E₁ M₀ m S₀ h₀ ν h S N h' S' N' C
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', -⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  obtain ⟨ce, cd⟩ := self_lg_profiles hu e f h₀ S₀
  obtain ⟨ms, mn, mh⟩ := self_ak_profile_mean hu hA
  have mh' : (∫ t, r t * h t ∂ν) = 0 := by
    have hneg (t : ℝ) : r t * h t = -(r t * (selfAKTrace (O t) - h₀)) := by
      rw [← mul_neg, neg_sub]
    simp_rw [hneg]
    rw [integral_neg, neg_eq_zero]
    exact mh
  exact ⟨self_mg_et a ha hh hh' (fun t _ => (ce t).1) (fun t ht => (cd t ht).1) mh',
    self_mg_matrix a ha hs hs' (fun t _ => (ce t).2.1) (fun t ht => (cd t ht).2.1) ms,
    self_mg_matrix a ha hn hn' (fun t _ => (ce t).2.2) (fun t ht => (cd t ht).2.2) mn⟩

end HarmonicMap
