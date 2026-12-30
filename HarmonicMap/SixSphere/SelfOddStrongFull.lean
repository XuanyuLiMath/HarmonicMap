module

public import HarmonicMap.SixSphere.SelfOddFull
public import HarmonicMap.SixSphere.SelfOddStrongPrice
import Mathlib.Tactic.Linarith

/-!
# The tail with a reserve for the higher angular modes

III.3B.3, `main.tex` lines 12261–12275. Leave sixty percent of the
round eigenvalue on every odd degree from seven onward.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Combine the scalar and skew charges on the strong target. -/
theorem self_odd_strong_full (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    (V : ℕ → Fin 7 → 𝓛) (hV : ∀ i r, V i r ∈ sphericalHarmonic 6 (2 * i + 5)) (n : ℕ) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let h := fun i : ℕ => 16 * (2 * (↑(2 * i + 5) : ℝ) + 7) / 9
    let N := fun i => ∑ r, ‖V i r‖ ^ 2
    let M := fun i => ∑ r, ⟪Q (V i r), V i r⟫
    let C := fun i => ∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ)
      (h i) (V i) r, V (i + 1) r⟫
    (∑ i ∈ range (n + 2), M i) + 2 * (∑ i ∈ range (n + 1), C i) ≤
      9.86 * (∑ i ∈ range (n + 2), N i) + 31.1 * m ^ 2 * N 0 +
      (∑ i ∈ range (n + 1), (1.73 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
        N (i + 1)) := by
  intro ℓ δ Q h N M C
  let X := fun i => ∑ r, ⟪Q (V i r), V (i + 1) r⟫
  let Y := fun i => ∑ r, ⟪selfREField e 0 (selfREArray δ) (h i) (V i) r, V (i + 1) r⟫
  have hN (i) : 0 ≤ N i := sum_nonneg fun _ _ => sq_nonneg _
  have hc (i) : C i = X i + Y i :=
    self_odd_separate e (selfREWeight δ) (selfREArray δ) (h i) (V i) (V (i + 1))
  obtain ⟨-, -, -, hd, -⟩ := self_re_spread hs hl hv'
  have hw : ∀ i, selfREWeight δ i ≤ 9.86 := self_odd_weight hd
  have hX : (∑ i ∈ range (n + 2), M i) + 2 * (∑ i ∈ range (n + 1), X i) ≤
      9.86 * (∑ i ∈ range (n + 2), N i) := self_odd_band e hw V hV (n + 1)
  have hY : 2 * (∑ i ∈ range (n + 1), Y i) ≤
      31.1 * m ^ 2 * N 0 + (∑ i ∈ range (n + 1),
        (1.73 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 1)) := by
    refine self_odd_strong_price hm hm' N Y hN (fun i => ?_) n
    have hy := self_odd_skew_sq e hs hl hv' (h i) (V i) (V (i + 1)) (hV i) (hV (i + 1))
    dsimp only at hy
    rw [hv] at hy
    exact hy
  simp only [hc, sum_add_distrib]
  linarith only [hX, hY]

end HarmonicMap
