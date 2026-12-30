module

public import HarmonicMap.SixSphere.SelfEvenTenForm
public import HarmonicMap.SixSphere.SelfEvenMeanBound

/-!
# Angular degrees zero and two (RE10)

III.3C.4, `main.tex` lines 12600–12812. Combine the normalized
zonal and strong angular components with the signed mean term.
The cost is uniform in the first six target coordinates. The
smaller coefficient is valid with a weak mean.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_ten_collect {ℓ m P Q M L B C c : ℝ}
    (h : (4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - m * 12.4 * P * Q ≤ B)
    (hC : C ≤ 23 / 28 * L + m * c * M * Q) :
    (4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - 23 / 14 * L -
      m * (12.4 * P + 2 * c * M) * Q ≤ B - 2 * C := by
  linarith only [h, hC]

/-- (RE10) on either target block, with the separate mean interaction. -/
theorem self_re_ten (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ) (hU : ∀ r, U r ∈ sphericalHarmonic 6 0)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r)
    {c : ℝ} (hc : c = 13.25 ∨ c = 8.5 ∧ ∀ i : Fin 6, U i.castSucc = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let m := Real.sqrt v
    let F := selfEvenCore e V
    let M := Real.sqrt (∑ r, μ r ^ 2)
    let X := Real.sqrt (∑ r, b r ^ 2)
    let P := Real.sqrt (3 / 16) * X
    let Q := Real.sqrt (selfEvenDiagSq F + selfEvenOffSq F)
    let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (112 / 9) U
    (4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - 23 / 14 * (∑ r, μ r * b r) -
      m * (12.4 * P + 2 * c * M) * Q ≤ selfEvenForm e x V - 2 * (∑ r, ⟪A r, V r⟫) := by
  intro ℓ v δ m F M X P Q A
  have ht : (4.8 + 15 * ℓ) * (Real.sqrt (∑ r, 42 * (selfEvenAxis e V r) ^ 2)) ^ 2 +
      (23.4 - 51.1 * m) * Q ^ 2 - m * 12.4 *
        Real.sqrt (∑ r, 42 * (selfEvenAxis e V r) ^ 2) * Q ≤ selfEvenForm e x V :=
    self_even_ten_form e V hV hz hs hl₀ hl hv hv'
  rw [self_even_axis_mass e V b hb] at ht
  exact even_ten_collect ht (self_even_mean_bound e V hV hz hs hl hv hv' U μ b hU hμ hb hc)

end HarmonicMap
