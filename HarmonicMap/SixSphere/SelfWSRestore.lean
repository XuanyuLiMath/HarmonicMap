module

public import HarmonicMap.Defs.SelfWSStrong
public import HarmonicMap.SixSphere.SelfWSDensity
public import HarmonicMap.SixSphere.SelfWSRadialLink
public import HarmonicMap.SixSphere.SelfWSSquareLink
public import HarmonicMap.SixSphere.SelfAWFourMatched
public import HarmonicMap.SixSphere.SelfWSWeak
public import HarmonicMap.SixSphere.SelfWSTrial
public import HarmonicMap.SixSphere.SelfWSRestoreSum

/-!
# Reassembling the radial and weak angular terms

III.4G.4 of `main.tex`. Return the radial comparison and (4C.4) to (W7)
and (AE) with the original strong bracket and trace explicitly separated.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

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

/-- Recover the two unabridged terms in (2B.3) using the same frame and moments. -/
theorem self_ws_restore {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (d₀ : Fin 7 → ℝ) :
    let α := d₀ (Fin.last 6)
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let s₀ := fun z : ℝ => 1 - z ^ 2
    let Bc := fun z => selfWRBc + 1.14 * s₀ z
    let Ac := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let Wc := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let ξ₀ := fun z (η : 𝕋) => G (r z • (η : 𝔽)) + z • n
    let a' := f (Fin.last 6)
    let w₀ := fun ξ => (⟪u ξ, a'⟫ : ℝ)
    let Dc := fun t (η : 𝕋) => (⟪conformalField u n (ξ₀ t η), a'⟫ : ℝ)
    let Gc := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let Hc := fun t (η : 𝕋) => gradNormSq (homExt w₀) (ξ₀ t η)
    let Mc := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let Rc := fun z => ∫ η, Bc z * Dc z η ^ 2 + Ac z * Gc z η + selfWRSigma * Hc z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let Lc := fun z => selfWRForm z (∫ η, Dc z η ∂σ) (∫ η : 𝕋, y z η ∂σ)
    let V₀ := fun i z => harmonicProj 5 i (fun η : 𝕋 => y z η)
    let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
    let Th := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Zh n n z, V₀ (n + 1) z⟫ +
      C ((n : ℝ) + 6) z * ⟪Zh n (n + 2) z, V₀ (n + 1) z⟫
    let Hf := fun z => 2 * r z * ∑' i, Th i z
    selfWSMeanCost u e f d₀ + (∫ z, Rc z ∂ν) - (∫ z, Lc z ∂ν) - (∫ z, Wc z * Mc z ∂ν) +
      (∫ z, Hf z ∂ν) =
    selfTrialDifference u e f α - selfWSTrial u e f + selfWeakCorrection u e f α +
      selfWSTrace u e f d₀ := by
  intro α n B₀ β Y G ν r u₀ y p₀ B C s₀ Bc Ac Wc ξ₀ a' w₀ Dc Gc Hc Mc Rc Lc V₀ Zh Th Hf
  let M := 75 * Real.pi / 256
  let ε := M - (∑ i : Fin 6, d₀ i.castSucc) / 7
  obtain ⟨hy, hd, -⟩ := self_wr_regular hu e f
  have h₁ := self_ws_density n (e.norm_eq_one _) hy hd α
  have h₂ := self_ws_radial_link hu e f β Y α (ε / M)
  have h₃ := self_ws_square_link hu e f β Y α
  have h₄ := (self_aw_four_matched hu e f β Y α).2.2.2.2
  exact self_ws_restore_sum h₁ h₂ h₃ h₄ (self_ws_weak hu e f α)
    (self_ws_trial hu e f α).2 (selfWSTrace u e f d₀)

end HarmonicMap
