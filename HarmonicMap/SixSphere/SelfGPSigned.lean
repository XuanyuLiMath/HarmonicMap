module

public import HarmonicMap.SixSphere.SelfGPProfile
import HarmonicMap.SixSphere.SelfGPDual
import HarmonicMap.SixSphere.SelfGPGain
import HarmonicMap.SixSphere.SelfGPGram
import Mathlib.Tactic.Linarith

/-!
# Net gain of the signed fourth projection

III.4A.6, `main.tex` lines 14042–14104. Apply the signed tangent
to the actual fourth moment. The negative trace correction in
that tangent enters the second functional in the completed square.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_signed_combine {Q S T K M N ε l u V W L J I : ℝ}
    (hL : L = 9.8865 * (ε / M) + l * (u + 3 / 11 * 1.625))
    (hJ : J = (M - ε) * 3 / 880 - W)
    (hI : I = ε * (u / 8 + 3 * 1.625 / 80) + (u + 3 / 11 * 1.625) * V + 1.625 * W)
    (hd : -(Q * L ^ 2 - 2 * (l * 143.375) * S * L + (l * 143.375) ^ 2 * T) / 14.7 ≤
      14.7 * N + 2 * L * V - 2 * (l * 143.375) * W)
    (hg : l * (0.686 + 4.39 * ε - 4.35 * l) - 0.42 * ε ^ 2 / M ≤
      K * l / (32 / 11011) * ((M - ε) * 3 / 880 - W) ^ 2 -
        (Q * L ^ 2 - 2 * l * 143.375 * S * L + l ^ 2 * 143.375 ^ 2 * T) / 14.7 +
        2 * l * 145 * W + 2 * l * ε * (u / 8 + 3 * 1.625 / 80)) :
    l * (0.686 + 4.39 * ε - 4.35 * l) - 0.42 * ε ^ 2 / M ≤
      14.7 * N + 2 * 9.8865 * (ε / M) * V + 2 * l * I + K * l / (32 / 11011) * J ^ 2 := by
  rw [hJ, hI]
  have hw (x : ℝ) : x / 14.7 = x * 10 / 147 := by ring
  rw [hw] at hd hg
  linarith only [hd, hg, congrArg (· * V) hL]

/-- The trace remainder pays for both functionals with a signed gain linear in l. -/
theorem self_gp_signed (a : 𝔼) (ha : ‖a‖ = 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) {ε l K : ℝ}
    (he : 0 ≤ ε) (hl : 0 ≤ l) (hK : 273.35 ≤ K) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    let H := fun t => ε / M + h t
    let V := ∫ t, r t * t ^ 2 * h t ∂ν
    let N := ∫ t, (t ^ 2 + 1 / 25) * h t ^ 2 ∂ν
    let J := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * (1 - H t) ∂ν
    let I := ∫ t, r t * t ^ 2 * selfWRU (t ^ 2) * H t ∂ν
    (∫ t, r t * h t ∂ν) = 0 →
    l * (0.686 + 4.39 * ε - 4.35 * l) - 0.42 * ε ^ 2 / M ≤
      14.7 * N + 2 * 9.8865 * (ε / M) * V + 2 * l * I + K * l / (32 / 11011) * J ^ 2 := by
  intro ν r M H V N J I h₀
  let u : ℝ := 27.25 + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
  let L := 9.8865 * (ε / M) + l * (u + 3 / 11 * 1.625)
  let W := ∫ t, r t * t ^ 2 * (t ^ 2 - 3 / 11) * h t ∂ν
  obtain ⟨hJ, hI⟩ := self_gp_profile a ha hh ε
  obtain ⟨hQ, hS, hT⟩ := self_gp_gram a ha
  exact gp_signed_combine (u := u) (L := L) (W := W) rfl hJ hI
    (self_gp_dual a ha hh L (l * 143.375) h₀) (self_gp_gain he hl hK hQ hS hT W)

end HarmonicMap
