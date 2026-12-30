module

public import HarmonicMap.SixSphere.SelfWSInitial
public import HarmonicMap.SixSphere.SelfWSMatched
public import HarmonicMap.SixSphere.SelfWSRestore
public import HarmonicMap.SixSphere.SelfWSAdjacent
public import HarmonicMap.SixSphere.SelfAWThreeLink
public import HarmonicMap.SixSphere.SelfAxesMatched
public import HarmonicMap.SixSphere.SelfWSFrameSum

/-!
# The strong comparison in one singular frame

III.4G.4 of `main.tex`. Use (2B.3) in the frame of the numerical
bounds. Only the weak penalty from (RE11) is still on the right.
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

/-- Items 1–3 and 5 of the comparison, bounded by the weak component of item 4. -/
theorem self_ws_frame {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
      0.060 * x (Fin.last 6) < 0.044)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hM : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ)) :
    let δ := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let α := d₀ (Fin.last 6)
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let R := selfWRSixR β Y
    let L := 10 * α ^ 2
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let t := A / (1 - δ)
    let ε := M₀ - (∑ i : Fin 6, d₀ i.castSucc) / 7
    let l₀ := firstHarmonicMass u * x (Fin.last 6)
    let B' := (0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857
    let H₀ := 396203 / 5600 - 9226893 / 409600 * Real.pi
    B' ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l₀ →
    (1.049 + 1.30 * l₀) * B' + 1.63 * l₀ + 0.269 * p ^ 2 < 1 →
    ‖S₀‖ ^ 2 = 6 / (7 * M₀ ^ 2) * ((∑ i : Fin 6, (d₀ i.castSucc - ρ₀) ^ 2) / 7) →
    p < 1 → 0 ≤ ε → ε < 0.01465 + 0.040 * x (Fin.last 6) →
    (-H₀) + selfWSTrial u e f - 9.14 * ‖j‖ ^ 2 + (selfStrongTerms u e f).1 +
      selfWSAdjacent u e f + selfWSSpread u e f d₀ - selfWSTrace u e f d₀ +
      selfWSRetained u e f d₀ ≤ selfWSSphere u e f S A t δ := by
  intro δ M₀ ρ₀ S₀ p α n B₀ π₀ β Y m b v j g R L A t ε l₀ B' H₀ hB h₃ hr hp he hε
  have hu' := hu.toIsSmoothLink
  obtain ⟨T, hT, hT', hi⟩ :=
    self_ws_initial hu hF hd₀ hA hA' hs ht hl hv hv' hw hz' hze
  have hm := self_ws_matched hu hF T hT hT' hd₀' hs ht ht' hd₀ hA hA' hX h₆ hl hd hv hv'
    hZ hz' hze hw hS h₀ hM hB h₃ hr hp he hε
  have hk := (self_axes_matched hu' hA).2.2.2.2
  have hk' := (self_aw_three_link hu' hA).2.2.2.2.2.2.2.2
  exact self_ws_frame_sum hm (self_ws_restore hu' e f d₀) (self_ws_adjacent hu' e f).2 hk hk' hi

end HarmonicMap
