module

public import HarmonicMap.Defs.SelfHR
public import HarmonicMap.SixSphere.SelfOFCubic
public import HarmonicMap.SixSphere.SelfFITwentySix

/-!
# Combining the cubic costs of (FI24) and (FI26)

III.7D.4 of `main.tex`. The squared norm of the centered matrix
in the first term of (FI24) is the variance term of (FI26).
-/

open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The three prices of (FI26) expressed using the cubic matrix in (FI24). -/
theorem self_of_twenty_six {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let l := s * ℓ
    let C := selfMOCubic (selfHRSource x s)
    ∀ w c : ℝ, 0 ≤ w → w ≤ 0.025 →
      ((p ≤ 0.315 ∧ c = 0.1311) ∨
        (0.315 ≤ p ∧ p ≤ 0.90 ∧ c = 0.172 - 0.130 * p) ∨
        (0.90 ≤ p ∧ c = 0.109 - 0.060 * p)) →
      c ≤ 0.1311 ∧ ∀ a₀ : ℝ, 0 < a₀ →
        a₀ / (1 - Real.sqrt v) * (selfHRK x s + w * ‖C‖ ^ 2) ≤
          a₀ * (c + l * min 0.130 (0.039 + 0.017 * p + 0.153 * p ^ 2)) := by
  intro s ℓ v l C
  unfold C
  rw [(self_of_cubic (selfHRSource x s)).2.2.2]
  exact self_fi_twenty_six hu hF hs hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr

end HarmonicMap
