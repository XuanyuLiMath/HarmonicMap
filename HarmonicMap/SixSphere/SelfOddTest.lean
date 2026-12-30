module

public import HarmonicMap.SixSphere.SelfOddLower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# The weighted fifth-degree test for (RE5)

III.3B.2, `main.tex` lines 12230–12252. The two mixed sums agree
by symmetry. Together they pay for the extra weight on pairs of
strong directions.
-/

open Finset MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_test_sum (d : Fin 7 → Fin 7 → ℝ)
    (hs : ∀ i : Fin 6, d (Fin.last 6) i.castSucc = d i.castSucc (Fin.last 6))
    (hr : ∀ i : Fin 6, (∑ k : Fin 6, d i.castSucc k.castSucc) ≤
      3 * d i.castSucc (Fin.last 6)) :
    5 / 3 * (∑ i : Fin 6, ∑ k : Fin 6, d i.castSucc k.castSucc) +
      d (Fin.last 6) (Fin.last 6) ≤ ∑ i, ∑ k, d i k := by
  have h := sum_le_sum (s := univ) fun i _ => hr i
  rw [← mul_sum] at h
  have he (i : Fin 7) := Fin.sum_univ_castSucc (d i)
  rw [Fin.sum_univ_castSucc (fun i => ∑ k, d i k)]
  simp only [he, hs, sum_add_distrib]
  linarith only [h]

/-- On an odd test harmonic of degree five, weighting the strong pairs
by 5/3 and discarding the mixed pairs does not increase the squared norm. -/
theorem self_odd_test (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 5) (ho : T φ = -φ) :
    let d := fun i k => ‖dirStep 6 3 (e k) (dirStep 6 4 (e i) φ)‖ ^ 2
    5 / 3 * (∑ i : Fin 6, ∑ k : Fin 6, d i.castSucc k.castSucc) +
      d (Fin.last 6) (Fin.last 6) ≤ ∑ i, ∑ k, d i k := by
  intro d
  refine odd_test_sum d (fun i => ?_) (fun i => ?_)
  · unfold d
    rw [dirStep_second_comm (l := 3) (e i.castSucc) (e (Fin.last 6)) hφ]
  · have hi : T (dirStep 6 4 (e i.castSucc) φ) = -dirStep 6 4 (e i.castSucc) φ := by
      rw [hd, ite_eq_right (Fin.castSucc_ne_last i).symm, ho, map_neg, one_smul]
    simpa only [Nat.cast_ofNat] using
      self_odd_lower e h₀ hd 3 (dirStep_mem 4 (e i.castSucc) φ) hi

end HarmonicMap
