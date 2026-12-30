module

public import HarmonicMap.Defs.SelfMPFull
public import HarmonicMap.Defs.SelfMNBalance
public import HarmonicMap.SixSphere.SelfMPMatrix
public import HarmonicMap.SixSphere.SelfMOLink
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The full radial completion in the singular frame

III.6B.4 of `main.tex`. Combine the three completions, placing the trace-free
part of the cubic source on the symmetric matrix.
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


private theorem mp_collect (a b c u v w x y z t : ℝ) :
    a + u + t * x + (b + v + t * y) + (c + w + t * z) =
      a + b + c + (u + v + w) + t * (x + y + z) := by
  ring

/-- For any continuous radial sources, (FL3) is a lower bound on the three rows. -/
theorem self_mp_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (l R g m hB β : ℝ) {F : ℝ → ℝ} {G J : ℝ → 𝕄}
    (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1))
    (hj : ContinuousOn J (Icc (-1) 1)) :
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
    let m₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m₀)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (E₁ t)
    let S' := fun t => selfAKSym (E₁ t)
    let N' := fun t => selfAKSkew (E₁ t)
    let p := 52 * ‖S₀‖ / 6.85
    let d := selfHRSource x (firstHarmonicMass u)
    let y := p ^ 2
    let δ := 0.05 + 0.19 * y
    let δ₁ := 0.08 * (R + 10 * l)
    let t := (g + δ + δ₁) / (1 - m)
    let c := max (40 * m - 6.72) 0
    let C := 28 * g + 1 + 3.60 * y + 30 * δ₁
    let u₀ := hB + 0.494 * y * Real.sqrt g
    let H := -5.65 + 1.80 * R + 0.098 * (14.4 * y + 9.6 * (R + 10 * l)) - 5.30 * g
    let X := 13.24 - 3.78 * y + (5.57 + 3.27 * p) * g -
      (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * (10 * l)
    let V := (4.56 + 0.70 * t) * t
    selfMLBounds p l R g m hB → selfMNBounds p l R g m hB β →
    selfMPFull ν X V t h₀ S₀ d F G J ≤
      selfMJRemainder ν p l R β u₀ g δ c C H h S N h' S' N' +
        selfMPLinear ν F G J h S N + t * selfHRFirst u e f α x := by
  intro ι a r Z M₁ D₁₁ O E₁ M₀ m₀ S₀ h₀ ν h S N h' S' N' p d y δ δ₁ t c C u₀ H X V hl hr
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', cs, hn, hs', hn', -⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  obtain ⟨ce, cd⟩ := self_lg_profiles hu e f h₀ S₀
  obtain ⟨ms, mn, mh⟩ := self_ak_profile_mean hu hA
  have mh' : (∫ t, r t * h t ∂ν) = 0 := by
    have hneg (t : ℝ) : r t * h t = -(r t * (selfAKTrace (O t) - h₀)) := by
      rw [← mul_neg, neg_sub]
    simp_rw [hneg]
    rw [integral_neg, neg_eq_zero]
    exact mh
  obtain ⟨ht, -, hm, hq, -⟩ := hl
  obtain ⟨⟨hX, -⟩, hv, hV, -⟩ := hr
  have ht' : 0 ≤ t := le_trans (by norm_num : (0 : ℝ) ≤ 0.05) ht
  have h₁ := self_mp_trace a ha hh hh' hf (fun z _ => (ce z).1) (fun z hz => (cd z hz).1)
    (by norm_num : (0 : ℝ) ≤ 0.87) hX ht' hm (1 - h₀) ((∑ i, d i) / Real.sqrt 6) mh'
  have h₂ := self_mp_matrix a ha cs hs' hg (fun z _ => (ce z).2.1)
    (fun z hz => (cd z hz).2.1) (by norm_num : (0 : ℝ) ≤ 0.885) hV ht' hv S₀ (selfMOCubic d) ms
  have h₃ := self_mp_matrix a ha hn hn' hj (fun z _ => (ce z).2.2)
    (fun z hz => (cd z hz).2.2) (by norm_num : (0 : ℝ) ≤ 0.90)
    (by norm_num : (0 : ℝ) < 18.5) ht' hq 0 0 mn
  rw [self_mo_link hu e f hA hα hs hx hsq]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (mp_collect _ _ _ _ _ _ _ _ _ _)

end HarmonicMap
