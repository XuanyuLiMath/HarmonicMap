module

public import HarmonicMap.SixSphere.SelfOddStrongFull
public import HarmonicMap.SixSphere.SelfOddStrongLimit
public import HarmonicMap.SixSphere.SelfOddSeries
public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Linarith

/-!
# Summing the strong odd-angular block

III.3B.3, `main.tex` lines 12261–12370. Sum the tail and retain the
signed cubic source, with the first two degrees treated separately.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The tail estimate used in (RE12), for arbitrary degree-three and degree-five data. -/
theorem self_odd_strong_tail (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm₀ : 0 ≤ m) (hm' : m ≤ 0.243)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    (P : Fin 7 → 𝓛)
    (V : ℕ → Fin 7 → 𝓛) (hV : ∀ i r, V i r ∈ sphericalHarmonic 6 (2 * i + 3))
    (hN : Summable (fun i => selfOddMass (V i)))
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (V i))) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let F := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (16 * 13 / 9)
    let A := 18 * selfOddMass (V 0) + (68.72 - 31.1 * m ^ 2) * selfOddMass (V 1) -
      (∑ r, ⟪Q (V 0 r), V 0 r⟫) - 2 * (∑ r, ⟪F (V 0) r, V 1 r⟫) -
      2 * (∑ r, ⟪P r, V 0 r⟫)
    A + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (V (i + 2))) ≤
      selfOddCost e δ P V := by
  intro ℓ δ Q F A
  let h := fun i : ℕ => 16 * (2 * (↑(2 * i + 3) : ℝ) + 7) / 9
  let N := fun i => selfOddMass (V i)
  let M := fun i => ∑ r, ⟪Q (V i r), V i r⟫
  let C := fun i => ∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ)
    (h i) (V i) r, V (i + 1) r⟫
  let b := ∑ r, ⟪P r, V 0 r⟫
  obtain ⟨sM, sC⟩ := self_odd_series e (selfREWeight δ) (selfREArray δ)
    (fun i => 2 * i + 3) V hN hE
  have h₀ : M 0 + 2 * C 0 ≤ 18 * N 0 - (A + 2 * b) + (68.72 - 31.1 * m ^ 2) * N 1 := by
    have hh : h 0 = 16 * 13 / 9 := by norm_num [h]
    unfold C
    rw [hh]
    unfold N A b F M
    exact le_of_eq (by ring)
  have ht := self_odd_strong_limit M C N (A + 2 * b) (m ^ 2) sM sC hN hE h₀
    (fun n => self_odd_strong_full e hs hl hv' hm₀ hm' hv
      (fun i => V (i + 1)) (fun i => hV (i + 1)) n)
  change A + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * N (i + 2)) ≤
    (18 * N 0 + ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)) -
      2 * b - (∑' i, M i) - 2 * (∑' i, C i)
  linarith only [ht]

end HarmonicMap
