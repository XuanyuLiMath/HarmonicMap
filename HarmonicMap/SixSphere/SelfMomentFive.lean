module

public import HarmonicMap.SixSphere.SelfMomentFiveBound
public import HarmonicMap.SixSphere.SelfFIFour
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeSums

/-!
# The constant after centering the strong cubic

III.3E.3, `main.tex` lines 13258–13280. Use the full diagonal cost
to include the trace contribution from (FI3).
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- (M.5) for the signed cubic term in the same singular frame. -/
theorem self_moment_five {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    p ^ 2 ≤ 17 * v → 10 < D →
    K + 0.0165 * l + (∑ i, C i ^ 2) / 46.72 ≤
      0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * v - 1.01 * ℓ) * v := by
  intro s ℓ v a δ S T b Di C η R ρ ε Λ l D k d Cₛ K hp₂ hD
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu
  have hs' : s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  obtain ⟨-, -, -, hη, ht, -⟩ :=
    self_fi_three hu hF hs hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr
  have hd : D ≤ 16.70 := by
    unfold D
    linarith only [Real.sqrt_nonneg v, show 0 ≤ v from hv]
  exact self_moment_five_bound hs.le hs' ((frame_facts hF hs).1 _) hv hv' hp₂ hD.le hd hη C ht
    (self_fi_four hu hF hs hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr _ (by norm_num))

end HarmonicMap
