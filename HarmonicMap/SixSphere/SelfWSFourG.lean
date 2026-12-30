module

public import HarmonicMap.Defs.SelfWSPenalty
public import HarmonicMap.SixSphere.SelfWSFrame
public import HarmonicMap.SixSphere.SelfWSSphereSplit
public import HarmonicMap.SixSphere.SelfREEleven
public import HarmonicMap.SixSphere.SelfWSFiveTerms
import Mathlib.Tactic.Positivity

/-!
# The five terms of the strong comparison

III.4G.4 of `main.tex`. Use the same reflection and cubic basis for every
allowed weight on the ordinary quadratic.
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

/-- Positivity of the coefficient used to apply (RE11). -/
theorem self_ws_scale_pos (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (d₀ : Fin 7 → ℝ) : 0 < selfWSScale u e f d₀ := by
  unfold selfWSScale
  dsimp only
  unfold selfWRSixR
  positivity

/-- All five terms of III.4G.4 in a singular frame satisfying the Chapter 3 bounds. -/
theorem self_ws_four_g {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x d₀ : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hd₀' : ∀ i, d₀ i ^ 2 = firstHarmonicMass u * x i)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = d₀ i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) < 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let ε := M₀ - (∑ i : Fin 6, d₀ i.castSucc) / 7
    let l₀ := firstHarmonicMass u * x (Fin.last 6)
    let B' := (0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857
    B' ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l₀ →
    (1.049 + 1.30 * l₀) * B' + 1.63 * l₀ + 0.269 * p ^ 2 < 1 →
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ i : Fin 6, (d₀ i.castSucc - ρ₀) ^ 2) / 7) →
    p < 1 → 0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let V := fun i => J (2 * i + 3)
    let H := fun A : ℕ → Fin 7 → 𝓛 =>
      (∀ i r, A i r ∈ sphericalHarmonic 6 (2 * i + 3)) ∧
      Summable (fun i => selfOddMass (A i)) ∧
      Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (A i))
    let sgn := fun i => if Fin.last 6 = i then (-1 : ℝ) else 1
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧ (∀ φ ∈ sphericalHarmonic 6 0, T φ = φ) ∧
      (∀ i φ, T (sphereMul 6 (e i) φ) = sgn i • sphereMul 6 (e i) (T φ)) ∧
      let W := fun i => selfWeakTarget (V i)
      let E := fun i => selfRadialEven T (selfStrongTarget (V i))
      let O := fun i => selfRadialOdd T (selfStrongTarget (V i))
      H E ∧ H O ∧ H W ∧ (∀ i r, T (E i r) = E i r) ∧ (∀ i r, T (O i r) = -O i r) ∧
      ∃ Uₛ : Fin 6 → 𝓛, (∀ i, Uₛ i ∈ sphericalHarmonic 6 3) ∧
        (∀ i, ⇑(Uₛ i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
          (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) ∧
        (∀ i j, ⟪Uₛ i, Uₛ j⟫ = if i = j then 1 else 0) ∧
        ∀ γ : ℝ, 0 ≤ γ → γ ≤ 12.48 →
        selfWSBase u e f d₀ + selfWSPenalty u e f x T Uₛ (selfWSScale u e f d₀) γ ≤ 0 := by
  intro M₀ ρ₀ S₀ p n B₀ ε l₀ B' hB h₃ hr hp he hε J V H sgn
  obtain ⟨T, hT, h₀, hM, hE, hO, hW, hE', hO', Uₛ, hU, hU', hi, hRE⟩ :=
    self_re_eleven hu hF f hA' hd₀ hd₀' (lt_trans (by norm_num) hs) ht ht'
      (hZ.trans (by norm_num)) hd hz' hze hX h₆ hl.le hv hv' hw.le
  refine ⟨T, hT, h₀, hM, hE, hO, hW, hE', hO', Uₛ, hU, hU', hi, ?_⟩
  intro γ hγ hγ'
  let a := selfWSScale u e f d₀
  let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
  have hframe := self_ws_frame hu hF hd₀' hs ht ht' hd₀ hA hA' hX h₆ hl hd hv hv'
    hZ hz' hze hw hT h₀ hM hB h₃ hr hp he hε
  have hr₀ := hRE a γ (self_ws_scale_pos u e f d₀) hγ hγ'
  exact self_ws_five_terms hr₀ (self_ws_sphere_split hu.toIsSmoothLink e f T a (a / (1 - m)) m)
    hframe

end HarmonicMap
