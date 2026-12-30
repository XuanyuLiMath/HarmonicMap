module

public import HarmonicMap.SixSphere.SelfWRBound
public import HarmonicMap.SixSphere.SelfGPReserve
public import HarmonicMap.SixSphere.SelfGPSigned
import HarmonicMap.SixSphere.SelfGPSplit
import HarmonicMap.SixSphere.SelfGPScalar
import HarmonicMap.SixSphere.SelfGPPotential
import HarmonicMap.SixSphere.SelfWRProfiles
import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Radial combination in (GP2)

III.4A.5–6, `main.tex` lines 13935–14104. Use the same odd
parameter for (WR) and the trace coupling. The projection
estimate enters with its signed degree-four term.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The radial comparison with the subtraction supplied by the full link estimates. -/
theorem self_gp_radial (a : 𝔼) (ha : ‖a‖ = 1) {y D h : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ z ∈ Ioo (-1) 1, HasDerivAt y (D z / (1 - z ^ 2)) z)
    (hh : ContinuousOn h (Icc (-1) 1)) {m p g R S α σ ε K : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : (0.28064 - 0.0365 * p) * p ≤ m) (hm' : m < 1)
    (hg : 0 ≤ g) (hR : 0 ≤ R) (hS : 0 ≤ S) (hs : S ≤ 1.03 * g)
    (hl : α ^ 2 ≤ 0.10) (hσ : σ ≤ 0.60 * g) (he : 0 ≤ ε) (hK : 273.35 ≤ K)
    (V B N Y : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let M := 75 * Real.pi / 256
    let l := α ^ 2
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let f := fun z => (y z + y (-z)) / 2
    let O := fun z => (y z - y (-z)) / 2
    let e₀ := fun z => O z - α * z
    let H := fun z => ε / M + h z
    let J := ∫ z, r z * z ^ 2 * (z ^ 2 - 3 / 11) * (1 - H z) ∂ν
    let d := (37 - 10 * p) * l
    let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
      3.075 * r z + 0.684 * (1 - p ^ 2) * r z
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - d +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let D₀ := (∫ z, selfWRDensity α z (D z) (y z) ∂ν) + (2 * selfWRSeven / 7 - 1.75) * l
    let D₁ := -Y + 2 * α * (∫ z, r z * z * selfWRU (z ^ 2) * H z * O z ∂ν)
    let T₀ := (∫ z, T z * h z ^ 2 ∂ν) + 2 * 9.8865 * (ε / M) * (∫ z, r z * z ^ 2 * h z ∂ν) -
      39.55 * ε ^ 2 / M
    let u := ∫ z, f z ∂ν
    let b := 14 * (∫ z, (z ^ 2 - 1 / 7) * f z ∂ν)
    let η := fun z => f z - (u + 21 / 8 * (z ^ 2 - 1 / 7) * b)
    (∫ z, z * y z ∂ν) = α / 7 → (∫ z, r z * h z ∂ν) = 0 → ε / M ≤ 0.021 →
    Y ≤ l * (1.953 + 4.22 * l - 16.5 * B + V - 1.25 * l) + 2.625 * N +
      26.25 * l * (∫ z, (z * O z) ^ 2 ∂ν) - K * l / (32 / 11011) * J ^ 2 →
    (-83.68) * u ^ 2 + 84.9 / 14 * u * b + 0.7015 * b ^ 2 + 28.9 * (∫ z, η z ^ 2 ∂ν) -
      2.625 * N + (15 + 15.375 - 10 / (1 + 5.5 * S)) * (∫ z, e₀ z ^ 2 ∂ν) -
      40 * ε ^ 2 / M + (∫ z, C z * h z ^ 2 ∂ν) + l * (1.47 - 9.15 * l + 4.39 * ε - V) +
      l * (0.15 + 0.57 * l + 16.5 * B) ≤
        D₀ + D₁ + T₀ + 6 * (t - σ) * (∫ z, e₀ z ^ 2 ∂ν) := by
  intro ν r M l t f O e₀ H J d T C D₀ D₁ T₀ u b η hy₀ hh₀ hε hY
  have hM : 0 < M := lt_trans (by norm_num) self_radial_reference_bounds.1
  obtain ⟨-, -, -, -, hc, -, -, -, hz⟩ := self_wr_profiles a ha hy hD hd α hy₀
  obtain ⟨ht, ht', hr⟩ := self_gp_reserve a ha hc hh hp hp' hm hm' hg hR hS hs hl hσ
    (div_nonneg he hM.le) hε
  have hw := (self_wr_bound a ha hy hD hd α ht ht' hy₀).2
  obtain ⟨hP, hI⟩ := self_gp_split a ha hc hh α (ε / M) hz
  have ho (z : ℝ) : α * z + ((y z - y (-z)) / 2 - α * z) = O z := by unfold O; ring
  simp only [ho] at hP hI
  have hT := self_gp_potential a ha hh p l
  have hG := self_gp_signed a ha hh he (sq_nonneg α) hK hh₀
  exact self_gp_scalar (ε := ε) (α := α) (B := B) (V := V) (K := K) (J := J)
    hM hw hY hP hI hT hr hG

end HarmonicMap
