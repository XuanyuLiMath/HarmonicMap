module

public import HarmonicMap.SixSphere.SelfHDEffective
public import HarmonicMap.SixSphere.SelfHDPolar
public import HarmonicMap.SixSphere.SelfHDHigh
public import HarmonicMap.SixSphere.SelfHDTwo
public import HarmonicMap.SixSphere.SelfHDLow
public import HarmonicMap.SixSphere.SelfHDIntegrate
public import HarmonicMap.SixSphere.SelfHBPairLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The integrated strong angular comparison

III.5B and III.5H of `main.tex`. Combine both height parities and restore the terms of
(4G.4). This leaves only the low forms and the mixed rotation charges.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Eliminate degrees four and above, with the full signed low-mode interactions. -/
theorem self_hd_comparison {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (a₀ : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let p := fun t w => P (u (Z t w))
    let q := fun t w => p t w - w
    let d := fun t w => P (conformalField u a (Z t w))
    let b := P ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let m := P (sphereAverage u)
    let v := m + (0.2 : ℝ) • b
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let p₀ := 52 * ‖S₀‖ / 6.85
    let T := (54 : ℝ) • S₀
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let x := fun c i t k => harmonicProj 5 i (fun η : 𝕋 => F c t η k)
    let Y := fun c t => ∑' i, ∑ k, ‖x c (i + 3) t k‖ ^ 2
    let S := fun c t => ∑' i, selfHRDensity u e f c i t
    let N := fun t => ∑ k, ‖x (-1) 3 t k‖ ^ 2
    let L := fun t => Real.sqrt 3 * r t * (∫ η : 𝕋, ⟪F 1 t η, selfAKLower T η⟫ ∂σ)
    let A := fun t => selfHDLow (F 1 t) (D 1 t) t b v p₀ T true
    let O := fun t => selfHDLow (F (-1) t) (D (-1) t) t b v p₀ T false
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (p t η i - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let U := fun t => 1.30 * r t * ‖selfAKSym ((1 / 2 : ℝ) • (A₀ t - A₀ (-t)))‖ ^ 2
    let W := fun t => ‖selfAKSym ((1 / 2 : ℝ) • (A₀ t + A₀ (-t))) - S₀‖ ^ 2
    p₀ ≤ 1 → g ≤ a₀ → τ ≤ 1 → Integrable (S 1) ν → Integrable (S (-1)) ν →
    M₀ * (54 * ‖S₀‖ ^ 2) + (∫ t, L t ∂ν) + (∫ t, A t ∂ν) + (∫ t, O t ∂ν) +
        (19 + 41 * τ) * (∫ t, N t ∂ν) + 2.13 * ((∫ t, Y (-1) t ∂ν) + ∫ t, Y 1 t ∂ν) -
        ((∫ t, U t ∂ν) + 5 * (∫ t, W t ∂ν)) ≤
      selfWSTrial u e f + selfWSAdjacent u e f + selfWSSpread u e f α -
        selfWSHigh u e f - selfWSTwo u e f α + 36 * a₀ * (∫ t, N t ∂ν) +
        τ * ((∫ t, S 1 t ∂ν) + ∫ t, S (-1) t ∂ν) := by
  intro B a r Z P p q d b m v F D ν M₀ ρ₀ S₀ p₀ T g τ x Y S N L A O A₀ U W hp ha hτ iS iS'
  obtain ⟨hs, ht, hp₀, hk, -⟩ := self_ak_matched_scale α
  obtain ⟨R, iR, hR, h⟩ := self_hd_effective hu e f true b v S₀ hs ht hk hp₀ hp hτ ha
  obtain ⟨R', iR', hR', h'⟩ := self_hd_effective hu e f false b v S₀ hs ht hk hp₀ hp hτ ha
  obtain ⟨iA, iO⟩ := self_hd_low hu e f α
  obtain ⟨-, -, iN⟩ := self_hd_integrable hu e f (-1) b v p₀
  obtain ⟨iH, hH⟩ := self_hd_high hu e f
  obtain ⟨iX, iX', hX⟩ := self_hd_two hu hA
  obtain ⟨-, -, -, iY', iY, -⟩ :=
    self_hb_pair_link hu e f (α := 0) (m := 0) (by norm_num)
  obtain ⟨iT, hT⟩ := self_hd_polar hu e f
  obtain ⟨-, iJ, hJ⟩ := self_hd_spread hu e f α
  refine self_hd_reassemble (self_hd_integrate (τ := τ) (a := a₀)
    iA iO iN iH iX iX' iY iY' iT iJ iS iS' iR iR' hR hR' ?_) hT hJ hH hX
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t hz
  have ht : t ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  exact self_hd_both (h t ht) (h' t ht)

end HarmonicMap
