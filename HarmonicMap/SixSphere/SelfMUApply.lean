module

public import HarmonicMap.Defs.SelfMU
public import HarmonicMap.SixSphere.SelfMPLink
public import HarmonicMap.SixSphere.SelfMTLink

/-!
# Removal of the varying radial profiles

III.6B.4 of `main.tex`. Apply the last three square completions with the
projected signed source on the given smooth link.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- The sum of (FL3) absorbs all three varying terms from the even comparison. -/
theorem self_mu_apply {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (l R g m hB β : ℝ) (b v m₁ : 𝔽) :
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
    let U := selfLSFixed b v h₀ S₀
    let A := fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t
    let P := fun t : ℝ => m₁ + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Q := fun t => selfMEForm b v (P t) t (1 - 0.16) (1 - 0) (1 - 0)
      (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let L := ∫ t, selfMJLinear h₀ u₀ (h t) S₀ (S t) ∂ν
    let G := ∫ t, selfLSPair (A t) (selfLTStar ν p g δ c U t) ∂ν
    let K := selfMJRemainder ν p l R β u₀ g δ c C H h S N h' S' N'
    selfMLBounds p l R g m hB → selfMNBounds p l R g m hB β →
    selfMUInverse ν p g δ c h₀ u₀ b v m₁ S₀ X V t d ≤
      K + ((∫ t, Q t ∂ν) + G + L) + t * selfHRFirst u e f α x := by
  intro ι a r Z M₁ D₁₁ O E₁ M₀ m₀ S₀ h₀ ν h S N h' S' N' p d y δ δ₁ t c C u₀ H X V U A P Q L G K
    hl hr
  let F := selfMSForm ν p g δ c h₀ u₀ b v m₁ S₀
  have hf : ∀ y, Continuous (fun t => F t y) := self_ms_form ν p g δ c h₀ u₀ b v m₁ S₀
  obtain ⟨ch, cs, cn⟩ := self_mr_continuous hf
  have he : selfMPLinear ν (selfMRTrace F) (selfMRSym F) (selfMRSkew F) h S N =
      (∫ t, Q t ∂ν) + G + L :=
    self_mt_link hu e f α p g δ c u₀ b v m₁
  rw [← he]
  exact self_mp_link hu e f hA hα hs hx hsq l R g m hB β
    ch.continuousOn cs.continuousOn cn.continuousOn hl hr

end HarmonicMap
