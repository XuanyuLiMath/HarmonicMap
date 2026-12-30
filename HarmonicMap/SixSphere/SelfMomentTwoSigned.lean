module

public import HarmonicMap.Defs.SelfMomentTwo
import HarmonicMap.SixSphere.SelfEvenMeanBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The signed mean interaction in (M.2)

III.3E.2, `main.tex` lines 13134–13175. Extract the zonal contribution
to the moment polynomial and retain the pairing with the angular
degree-two field. The factor −2 changes the diagonal and skew
coefficients to 36 and 224/9, respectively.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Exact decomposition of one block of the moment cost with its field `U₂,₂`. -/
theorem self_moment_two_signed (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (U : Fin 7 → 𝓛) (μ b : Fin 7 → ℝ)
    (hμ : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hb : ∀ r, selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) =
      Real.sqrt (63 / 2) / 14 * b r) :
    ∃ G : Fin 7 → 𝓛, (∀ r, G r ∈ sphericalHarmonic 6 2) ∧
      (∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) ∧
      (∀ r (i j : Fin 6), selfEvenEntry e (G r) i.castSucc j.castSucc = selfEvenCore e V r i j) ∧
      (∀ r, ⇑(V r - G r) =ᵐ[sphereMeasure 𝔼] fun ξ => Real.sqrt 42 * selfEvenAxis e V r *
        (Real.sqrt 147 / 2 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))) ∧
      selfOddMass G = selfEvenAngularMass e V ∧
      let ℓ := x (Fin.last 6)
      let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
      let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
      let B := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
      let m := Real.sqrt (spread x - (1 - ℓ) ^ 2 / 6)
      let X := Real.sqrt (∑ r, b r ^ 2)
      let Q := Real.sqrt (selfOddMass G)
      let P := (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 +
        (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ r, μ r ^ 2) - 23 / 14 * (∑ r, μ r * b r)
      selfMomentCost e x U V μ b = P + (23.4 - 51.1 * m) * Q ^ 2 - 5.9 * m * X * Q -
        2 * (∑ r, ⟪B r, G r⟫) := by
  obtain ⟨G, hg, hd, hG, hz', hN⟩ := self_even_core_split e V hV hz
  refine ⟨G, hg, hd, hG, hz', hN, ?_⟩
  intro ℓ δ cW B m X Q P
  have hδ : ∑ i, δ i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [δ, ℓ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, eq_sub_of_add_eq hs]
    ring
  let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (112 / 9) U
  have he (r) : ⟪A r, V r⟫ = 23 / 28 * (μ r * b r) + ⟪B r, G r⟫ := by
    refine (self_even_mean_pair e δ hδ (112 / 9) U μ V G hμ hV hG r).trans ?_
    rw [hb]
    congr 1
    rw [div_eq_iff (by positivity)]
    ring
  have hp : (∑ r, ⟪A r, V r⟫) = 23 / 28 * (∑ r, μ r * b r) + ∑ r, ⟪B r, G r⟫ := by
    rw [sum_congr rfl (fun r _ => he r), sum_add_distrib, ← mul_sum]
  change selfOddMass G = selfEvenAngularMass e V at hN
  unfold selfMomentCost
  dsimp only [P, Q, X, m, A, δ, ℓ] at hp ⊢
  rw [hp, hN]
  ring

end HarmonicMap
