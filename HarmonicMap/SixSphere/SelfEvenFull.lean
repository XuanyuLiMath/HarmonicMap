module

public import HarmonicMap.SixSphere.SelfEvenPriceSum
public import HarmonicMap.SixSphere.SelfOddFull
public import HarmonicMap.SixSphere.SelfOddSkew
public import HarmonicMap.SixSphere.SelfOddBand
public import HarmonicMap.SixSphere.SelfREPairing

/-!
# Joint scalar and skew bound on the even tail

III.3C.1, `main.tex` lines 12429–12469. Bound the full scalar
form on degrees at least six and separate the initial skew cost.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_full_head {m x y c : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : c ^ 2 ≤ 63.3 ^ 2 * m ^ 2 * x * y) :
    c ≤ 63.3 * m * Real.sqrt (x * y) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hx hy), ← mul_assoc]
  exact h

/-- The pairings from degree six through degree `2n + 8`. -/
theorem self_even_full (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    (V : ℕ → Fin 7 → 𝓛) (hV : ∀ i r, V i r ∈ sphericalHarmonic 6 (2 * i + 6)) (n : ℕ) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let h := fun i : ℕ => 16 * (2 * (↑(2 * i + 6) : ℝ) + 7) / 9
    let N := fun i => ∑ r, ‖V i r‖ ^ 2
    let M := fun i => ∑ r, ⟪Q (V i r), V i r⟫
    let C := fun i => ∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ)
      (h i) (V i) r, V (i + 1) r⟫
    (∑ i ∈ range (n + 2), M i) + 2 * (∑ i ∈ range (n + 1), C i) ≤
      9.86 * (∑ i ∈ range (n + 2), N i) + 2 * (63.3 * m * Real.sqrt (N 0 * N 1)) +
      (∑ i ∈ range (n + 1), ((1.406 + m) * sphericalEigenvalue 6 (2 * i + 8) - 78.56) *
        N (i + 1)) - (67 + 27 * m) * N 1 := by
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
  have hY (i : ℕ) :
        let j : ℕ := 2 * i + 6
        let k := (j : ℝ) + 2
        let G := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
        Y i ^ 2 ≤ G * (h i ^ 2 * (2 * m ^ 2 / 3)) * N i * N (i + 1) := by
    have hy := self_odd_skew_sq e hs hl hv' (h i) (V i) (V (i + 1)) (hV i) (hV (i + 1))
    dsimp only at hy
    rw [hv] at hy
    exact hy
  have h₀ : Y 0 ≤ 63.3 * m * Real.sqrt (N 0 * N 1) := by
    refine even_full_head hm (hN 0) (hN 1) ((hY 0).trans ?_)
    have hx := mul_le_mul_of_nonneg_right ((self_even_rates 6).1 rfl)
      (mul_nonneg (sq_nonneg m) (mul_nonneg (hN 0) (hN 1)))
    unfold h
    norm_num at hx ⊢
    linarith only [hx]
  have ht := self_even_price_sum hm hm' (fun i => N (i + 1)) (fun i => Y (i + 1))
    (fun i => hN _) (fun i => hY (i + 1)) n
  simp only [hc, sum_add_distrib]
  rw [sum_range_succ' Y]
  linarith only [hX, h₀, ht]

end HarmonicMap
