module

public import HarmonicMap.SixSphere.SelfMDBound
public import HarmonicMap.Defs.SelfMDBalance
public import HarmonicMap.SixSphere.SelfLGProfiles
public import HarmonicMap.SixSphere.SelfLFProfiles
public import HarmonicMap.SixSphere.SelfAKProfileMean
public import HarmonicMap.SixSphere.SelfAKMatched
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of the varying source on the smooth link

III.6B.3 of `main.tex`. Orthogonality to the radius holds for
all three profiles, including each matrix entry.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The full bound in (EV7) on the link, with the external factor g/4. -/
theorem self_md_ev {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (w : ℝ) (hw : 1 < w)
    (b v : 𝔽) {s : ℝ} :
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
    let p := 52 * ‖S₀‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * s - 6.72) 0
    let V := fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t
    p < 1 → g < 5 / 3 → s < 0.243 →
    selfLTVariable ν p g δ c V / 4 ≤ selfMDCharge ν w p g δ c h S N h' S' N' := by
  intro ι a r Z M₁ D₁₁ O E₁ M₀ m S₀ h₀ ν h S N h' S' N' p g δ c V hp hg hm
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', he, he'⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  obtain ⟨ce, cd⟩ := self_lg_profiles hu e f h₀ S₀
  obtain ⟨ms, mn, mh⟩ := self_ak_profile_mean hu hA
  have mh' : (∫ t, r t * h t ∂ν) = 0 := by
    have hneg (t : ℝ) : r t * h t = -(r t * (selfAKTrace (O t) - h₀)) := by
      rw [← mul_neg, neg_sub]
    simp_rw [hneg]
    rw [integral_neg, neg_eq_zero]
    exact mh
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hg₀ : 0 ≤ g := by unfold g; positivity
  have ht := self_md_bound a ha b v hh hs hn hh' hs' hn' ce cd he he' hw hp₀ hp hg₀ hg hm mh' ms mn
  refine (div_le_div_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 4)).trans_eq ?_
  exact mul_div_right_comm _ _ _

end HarmonicMap
