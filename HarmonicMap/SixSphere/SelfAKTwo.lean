module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKEvenContinuous
public import HarmonicMap.SixSphere.SelfAKEvenIntegrate
public import HarmonicMap.SixSphere.SelfAKEvenPoint
public import HarmonicMap.SixSphere.SelfAKMixedCost
public import HarmonicMap.SixSphere.SelfAKTraceCost
public import HarmonicMap.SixSphere.SelfAKMeanCost
public import HarmonicMap.SixSphere.SelfAKCentered
import Mathlib.Tactic.Linarith

/-!
# The radially even estimate on matrix profiles

III.5A.3 of `main.tex`. Integrate (5A.3) after separating the mean matrix and trace.
The comparison is on potentials. Each of the three weighted derivative terms
can be added on both sides without a change of coefficient.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The potential comparison of (AK2) with the exact trace subtraction (4A.4). -/
theorem self_ak_two (a : 𝔼) (ha : ‖a‖ = 1) (v : 𝕄) (hv : vᵀ = v) (hz : v.trace = 0)
    (z : Fin 6 → ℝ) (he : (54 : ℝ) • v = diagonal z)
    {p ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 54 * ‖v‖ ≤ 7.114 * p)
    (hε : 0 ≤ ε) (hε' : ε ≤ 0.01865)
    {R N : ℝ → 𝕄} {H : ℝ → ℝ}
    (cR : ContinuousOn R (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (cH : ContinuousOn H (Icc (-1) 1))
    (hr : ∀ t ∈ Icc (-1 : ℝ) 1, (R t)ᵀ = R t)
    (hr₀ : ∀ t ∈ Icc (-1 : ℝ) 1, (R t).trace = 0)
    (hn : ∀ t ∈ Icc (-1 : ℝ) 1, (N t)ᵀ = -N t) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    let h₀ := ε / M
    let h := fun t => h₀ + H t
    let S := fun t => v + R t
    let F := fun t => selfAKEvenRaw v (S t) (N t) (h t) p (r t)
    let B := fun t => selfAKEvenBound (R t) (N t) (H t) p (r t)
    let T := fun t => selfAKTraceTerm (H t) h₀ p (r t)
    (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ h t) →
    (∀ i j, (∫ t, r t * R t i j ∂ρ) = 0) → (∫ t, r t * H t ∂ρ) = 0 →
    Integrable F ρ ∧ Integrable B ρ ∧ Integrable T ρ ∧
    (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖v‖ ^ 2 +
      ((∫ t, T t ∂ρ) - 39.55 * ε ^ 2 / M) + (∫ t, B t ∂ρ) ≤ ∫ t, F t ∂ρ := by
  intro ρ r M h₀ h S F B T hh hR hH
  let U := fun t => selfAKMeanTerm (h t) p (r t)
  let D := fun t => (r t * (39.6812 - 9.8865 * (1 - r t ^ 2)) + 0.684 * r t) * h₀ ^ 2
  let Y := fun t => ‖R t‖ ^ 2
  let W := fun t => selfAKMixedTerm v (R t) h₀ (r t)
  let Z := fun t => selfAKCenteredTerm v (R t) (H t) h₀ p (r t)
  have cS : ContinuousOn S (Icc (-1) 1) := continuousOn_const.add cR
  have ch : ContinuousOn h (Icc (-1) 1) := continuousOn_const.add cH
  have iY : Integrable Y ρ := self_pair_integrable a ha (cR.norm.pow 2)
  have iF : Integrable F ρ :=
    self_pair_integrable a ha (self_ak_even_raw_continuous v p cS cN ch)
  obtain ⟨cB, cT⟩ := self_ak_even_bound_continuous h₀ p cR cN cH
  have iB : Integrable B ρ := self_pair_integrable a ha cB
  have iT : Integrable T ρ := self_pair_integrable a ha cT
  obtain ⟨hl, hu, hm, iD, hd⟩ := self_ak_trace_cost a ha hε hε' cH hH
  obtain ⟨iU, hU⟩ := self_ak_mean_cost a ha hp ch (hm.trans_le hε')
  obtain ⟨hq, iZ, hZ⟩ := self_ak_centered a ha v h₀ p cR cH hR hH
  obtain ⟨iW, hW⟩ := self_ak_mixed_cost a ha v _ hv hz rfl hp hp' hk hl hu cR hq
  refine ⟨iF, iB, iT, self_ak_even_integrate a ha F B T U D Y W Z hp hp'
    (sq_nonneg ‖v‖) iF iB iT iU iD iY iW iZ hU hd hW hZ ?_⟩
  intro t ht
  have hs : r t ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg t))
  exact self_ak_even_point v (R t) (N t) hv hz z he (hr t ht) (hr₀ t ht) (hn t ht)
    hp hp' hk (Real.sqrt_nonneg _) hs (hh t ht)

end HarmonicMap
