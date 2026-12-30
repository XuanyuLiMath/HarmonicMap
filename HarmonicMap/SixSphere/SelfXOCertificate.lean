module

public import HarmonicMap.SixSphere.SelfFITwentySix
public import HarmonicMap.SixSphere.SelfXOCubic
public import HarmonicMap.SixSphere.SelfXOAmount
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Tactic.Linarith

/-!
# The cubic price for a second use of the comparison

III.4D.3, (4D.2) of `main.tex`. Use (FI3) and (FI26) at the
same spread, with the entire Frobenius norm available in (RE11).
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The cost of the matrix square, (FI26), and the weak loss is strictly below 0.147. -/
theorem self_xo_certificate {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (r p : ℝ) (hp : p = 52 * r / 6.85) (hp₀ : 0 ≤ p) (hp' : p ≤ 1)
    (hr : let m := (∑ j : Fin 6, α j.castSucc) / 6
          r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) *
            ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7)) :
    let s := firstHarmonicMass u
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let Di := fun i => 15.36 - 12.9 * v + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let C := fun i => 2 * Real.sqrt (16 * s / 6237) * (99 / 128 * Di i * a i - b i)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * T ^ 2 / (7 * v)
    let l := s * ℓ
    let D := 16.70 - 20.1 * Real.sqrt v - 37.7 * v
    let k : ℝ := 99 / 128
    let d := 15.36 - 12.9 * v
    let Cₛ := (2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ)) / D +
      Real.sqrt (16 * s / 6237) ^ 2 * (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
        k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η)))
    let K := Cₛ - 0.02577 * s - 3.112 * s * v + (0.0606 + 1.034 * v) * l
    ∀ U : Fin 6 → Fin 6 → ℝ,
      1 / (1 - Real.sqrt v) * (K -
        (11.68 * (∑ i, ∑ j, U i j ^ 2) + ∑ i, C i * U i i) + 0.0165 * l) < 0.147 := by
  intro s ℓ v a δ S T b Di C η R ρ ε Λ l D k d Cₛ K U
  have hℓ := (frame_facts hF hs).1 (Fin.last 6)
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs₁ : s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  have hl₀ : 0 ≤ l := mul_nonneg hs.le hℓ
  have hl₁ : l ≤ 0.10 := (mul_le_mul_of_nonneg_right hs₁ hℓ).trans (by rwa [one_mul])
  obtain ⟨-, -, -, -, ht, -⟩ :=
    self_fi_three hu hF hs hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr
  have hc : |(∑ i, C i) / Real.sqrt 6| ≤ 0.102 := self_xo_trace hs₁ hv hv'.le ht
  have he := self_xo_cubic C U hc
  obtain ⟨c, h⟩ : ∃ c : ℝ, (p ≤ 0.315 ∧ c = 0.1311) ∨
      (0.315 ≤ p ∧ p ≤ 0.90 ∧ c = 0.172 - 0.130 * p) ∨
      (0.90 ≤ p ∧ c = 0.109 - 0.060 * p) := by
    rcases le_total p 0.315 with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    rcases le_total p 0.90 with h' | h'
    · exact ⟨_, Or.inr (Or.inl ⟨h, h', rfl⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨h', rfl⟩)⟩
  obtain ⟨h₂, h₃⟩ := self_fi_twenty_six hu hF hs hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr
    (1 / (4 * 11.68)) c (by norm_num) (by norm_num) h
  exact self_xo_amount hl₀ hl₁ hv'.le h₂ he (h₃ 1 (by norm_num))

end HarmonicMap
