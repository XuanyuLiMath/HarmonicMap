module

public import P2.DefsCubicCoupling

/-!
# STUB: the II.B.2 lemmas used by group J of II.D

These are the lemmas D4(b), D6, D8, R2, R3 of `plans/II.B.2.md`, which another prover is writing.
They are stated here with `sorry` so that group J (`OddReserve.lean`) can be developed and compiled;
when the real II.B.2 file is available, this stub is to be removed and the imports redirected.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- II.B.2 D4(b) `weightedPair_one` (STUB). -/
theorem weightedPair_one (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    weightedPair u 1 = ∑ i, ∑ j, (x i - x j) * cubicEntry u e i j := sorry

/-- II.B.2 D6 `cubic_square_completion` (STUB). -/
theorem cubic_square_completion (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    3.96 * ∑ i, ∑ j, (x i - x j) * F i j * cubicEntry u e i j
        - 0.396 / 63 * firstHarmonicMass u * rowCost x F l
      ≤ 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) := sorry

/-- II.B.2 D8 `integral_cubic_link` (STUB). -/
theorem integral_cubic_link (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {i j : Fin 7} (hij : i ≠ j) :
    ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪u ξ, firstHarmonic u (e i)⟫
        ∂(sphereMeasure (𝔼 6))
      = cubicEntry u e i j + firstHarmonicMass u * x i / 63 := sorry

/-- II.B.2 R2 `rowCost_one` (STUB). -/
theorem rowCost_one {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (h7 : ∑ i, x i = 7) :
    rowCost x (fun _ _ => 1) (spreadGain x)
      = 49 * spread x * ((1 - spreadGain x)
        - (3 - 2 * spreadGain x) ^ 2 / 3
          * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) := sorry

/-- II.B.2 R3 `rowCost_one_sub` (STUB). -/
theorem rowCost_one_sub (x : Fin 7 → ℝ) (φ : Fin 7 → Fin 7 → ℝ) (l : ℝ) :
    rowCost x (fun i j => 1 - φ i j) l
      = rowCost x (fun _ _ => 1) l
        - 2 * ∑ i, ∑ j, φ i j * (x i * (x i - x j) * ((1 - l) * x i - x j) / (x i + 2 * x j))
        + ∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j)) := sorry

/-- II.B.2 R2 step `sum_sum_eq_pairAverage` (STUB). -/
theorem sum_sum_eq_pairAverage {x : Fin 7 → ℝ} (f : ℝ → ℝ → ℝ) (hf : ∀ a b, f a b = f b a) :
    ∑ i, ∑ j, (x i - x j) ^ 2 * f (x i) (x j) = 98 * (spread x * pairAverage x f) := sorry

end HarmonicMap
