module

public import HarmonicMap.Defs.SelfMomentTwo
public import HarmonicMap.SixSphere.SelfEvenMeanBound
public import HarmonicMap.SixSphere.SelfMomentTwoReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Positivity of the even moment cost

III.3E.2, `main.tex` lines 13195–13209. Apply the uniform mean
bound of (RE10) and Cauchy–Schwarz to retain the two positive
terms in (M.2) before normalizing the even modes.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_two_mean_cost {m ℓ B M N L C : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) (hl : 0 ≤ ℓ)
    (hb : 0 ≤ B) (ha : 0 ≤ M) (hn : 0 ≤ N)
    (hs : L ≤ Real.sqrt M * Real.sqrt B)
    (hc : C ≤ 23 / 28 * L + m * 13.25 * Real.sqrt M * Real.sqrt N) :
    2 * N + 0.038 * B ≤
      (1.208 - 0.64 * m + 2.45 * ℓ) * Real.sqrt B ^ 2 + (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * M +
        (23.4 - 51.1 * m) * Real.sqrt N ^ 2 - 5.9 * m * Real.sqrt B * Real.sqrt N - 2 * C := by
  have h := self_moment_two_reserve hm hm' hl (Real.sqrt_nonneg B)
    (Real.sqrt_nonneg M) (Real.sqrt_nonneg N)
  rw [Real.sq_sqrt ha] at h
  rw [Real.sq_sqrt hb, Real.sq_sqrt hn] at h ⊢
  linarith only [h, hs, hc]

/-- The cost of either target block in (M.2) covers both reserved terms. -/
theorem self_moment_two_nonneg (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ) (hU : ∀ r, U r ∈ sphericalHarmonic 6 0)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    2 * selfEvenAngularMass e V + 0.038 * (∑ r, b r ^ 2) ≤ selfMomentCost e x U V μ b := by
  have hm : Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  have hn : 0 ≤ selfEvenAngularMass e V := by
    unfold selfEvenAngularMass selfEvenDiagSq selfEvenOffSq
    exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact moment_two_mean_cost (Real.sqrt_nonneg _) hm hl₀
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) hn
    (Real.sum_mul_le_sqrt_mul_sqrt univ μ b)
    (self_even_mean_bound e V hV hz hs hl hv hv' U μ b hU hμ hb (c := 13.25) (Or.inl rfl))

end HarmonicMap
