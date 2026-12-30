module

public import HarmonicMap.SixSphere.SelfFIFour
public import HarmonicMap.SixSphere.SelfFITwentySixSum
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeSums

/-!
# The scaled cubic price

III.3D.2, `main.tex` lines 13029–13074. Apply the three closed
interval estimates to the actual link, keeping the choice of price
at an endpoint and the minimum of the two weak linear coefficients.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The three interval prices of (FI26) in the same frame as (RE11). -/
theorem self_fi_twenty_six {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let X := ∑ i, (C i - (∑ j, C j) / 6) ^ 2
    ∀ w c : ℝ, 0 ≤ w → w ≤ 0.025 →
      ((p ≤ 0.315 ∧ c = 0.1311) ∨
        (0.315 ≤ p ∧ p ≤ 0.90 ∧ c = 0.172 - 0.130 * p) ∨
        (0.90 ≤ p ∧ c = 0.109 - 0.060 * p)) →
      c ≤ 0.1311 ∧ ∀ a₀ : ℝ, 0 < a₀ →
        a₀ / (1 - Real.sqrt v) * (K + w * X) ≤
          a₀ * (c + l * min 0.130 (0.039 + 0.017 * p + 0.153 * p ^ 2)) := by
  intro s ℓ v a δ S T b Di C η R ρ ε Λ l D k d Cₛ K X w c hw₀ hw' hc
  have hℓ := (frame_facts hF hs).1 (Fin.last 6)
  have hm : Real.sqrt v ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs₁ : s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  obtain ⟨hlo, hhi, -, hη, -⟩ :=
    self_fi_three hu hF hs hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr
  obtain ⟨ha, hb⟩ := self_fi_twenty_six_width hp₀ hp' hl hlo hhi
  refine self_fi_twenty_six_sum hs.le hs₁ (mul_nonneg hs.le hℓ) hp₀ hp' (Real.sqrt_nonneg v)
    hm ha hb hη hw' hc ?_
  dsimp only
  rw [Real.sq_sqrt (show 0 ≤ v from hv)]
  exact self_fi_four hu hF hs hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr w hw₀

end HarmonicMap
