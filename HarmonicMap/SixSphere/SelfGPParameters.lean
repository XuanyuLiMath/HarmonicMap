module

public import HarmonicMap.SixSphere.SelfREMatched
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SelfFITwentySixSum
import Mathlib.Tactic.Linarith

/-!
# The matched width and weak singular value

III.4A.5, `main.tex` lines 13945–13952, with (FR4) and (FI18).
The width bounds in (RE14) give a positive denominator for the test
parameter. The first harmonic mass bounds the weak singular value.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The scalar restrictions used in the signed projection estimate. -/
theorem self_gp_parameters {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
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
    let ℓ := x (Fin.last 6)
    let m := Real.sqrt (spread x - (1 - ℓ) ^ 2 / 6)
    (0.28064 - 0.0365 * p) * p ≤ m ∧ m < 1 ∧ α (Fin.last 6) ^ 2 ≤ 0.10 := by
  intro ℓ m
  obtain ⟨h₁, h₂, -⟩ := self_re_matched hu hF hs hA hα hα₂ h₆ hl hv hv' hw r p hp hp₀ hp' hr
  obtain ⟨hm, hm'⟩ := self_fi_twenty_six_width hp₀ hp' hl h₁ h₂
  refine ⟨hm, hm'.trans_lt (by linarith only [hp']), ?_⟩
  obtain ⟨hfull, -, -, hj, hn⟩ := degreeMass_sums hu
  have hs₁ : firstHarmonicMass u ≤ 1 := hj.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  rw [hα₂]
  exact (mul_le_mul_of_nonneg_left hl hs.le).trans (by linarith only [hs₁])

end HarmonicMap
