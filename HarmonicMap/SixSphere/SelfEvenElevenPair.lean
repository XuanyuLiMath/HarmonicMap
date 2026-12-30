module

public import HarmonicMap.SixSphere.SelfEvenElevenBlock
public import HarmonicMap.SixSphere.SelfEvenMeanMass

/-!
# The pair of penalties in (RE11)

III.3C.5, `main.tex` lines 12815–12891. Distribute the mean
coefficient across the two blocks before completing either square.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem eleven_pair_sum {A B P Q C X Y D E : ℝ}
    (hs : A + P ≤ C * X + D) (hy : B + Q ≤ C * Y + E) :
    A + B + (P + Q) ≤ C * (X + Y) + (D + E) := by
  rw [mul_add, add_add_add_comm A B, add_add_add_comm (C * X) (C * Y)]
  exact add_le_add hs hy

/-- Complete both squares in (RE10) using the full mean mass exactly once. -/
theorem self_even_eleven_pair (u : 𝔼 → 𝔼) (x : Fin 7 → ℝ)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b : Fin 7 → ℝ) (E : Fin 7 → 𝓛)
    {v γ : ℝ} (hv : 0 ≤ v) (hv' : v < 0.059) (hγ : 0 ≤ γ) (hγ' : γ ≤ 12.48) :
    let ℓ := x (Fin.last 6)
    let a := fun r => ⟪sphereAverage u, f r⟫
    let τ := γ * (1 - Real.sqrt v)
    (τ * selfEvenAngularMass e (selfStrongTarget E) +
        1.644 * selfEvenAngularMass e (selfWeakTarget E)) +
      (selfREPenalty ℓ v τ 13.25 (selfStrongMoment a) (selfStrongMoment b) +
        selfREPenalty ℓ v 1.644 8.5 (selfWeakMoment a) (selfWeakMoment b)) ≤
      (3.38 + 32.5 * v + 6.72 * ℓ) * (sixHarmonics u x).B +
        (selfRETenCost e ℓ v 13.25 (selfStrongMoment a) (selfStrongMoment b) (selfStrongTarget E) +
          selfRETenCost e ℓ v 8.5 (selfWeakMoment a) (selfWeakMoment b) (selfWeakTarget E)) := by
  intro ℓ a τ
  have hm : Real.sqrt v ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  obtain ⟨hs, hw⟩ := self_even_eleven_denominators (Real.sqrt_nonneg v) hm hγ hγ'
  rw [self_even_mean_mass u x f]
  exact eleven_pair_sum
    (self_even_eleven_block e ℓ v τ 13.25 (selfStrongMoment a) (selfStrongMoment b)
      (selfStrongTarget E) hv (lt_trans (by norm_num) hs))
    (self_even_eleven_block e ℓ v 1.644 8.5 (selfWeakMoment a) (selfWeakMoment b)
      (selfWeakTarget E) hv hw)

end HarmonicMap
