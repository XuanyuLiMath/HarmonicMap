module

public import HarmonicMap.SixSphere.SelfEvenTracePair
public import HarmonicMap.SixSphere.SelfEvenCommPair
public import HarmonicMap.SixSphere.SelfEvenSkewCancel

/-!
# Antisymmetrizing the two lower-degree pairings

III.3C.4, `main.tex` lines 12743–12764. The trace removed from
the degree-two projection contributes -16/847. Exchanging the
two target components cancels the third-index weights.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_comm_exchange (c : Fin 7 → ℝ) (T : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i) :
    let R := fun i j => ∑ k, ((c i + c k) * T i i k * T j j k +
      (c j + c k) * T i j k * T j i k)
    2 * (∑ i, ∑ j, b j i * R i j) =
      ∑ i, ∑ j, b j i * (c i - c j) *
        (∑ k, (T i i k * T j j k - T i j k * T j i k)) := by
  intro R
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hb i j]
  unfold R
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

private theorem even_comm_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0)
    (b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i)
    (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2) (i j : Fin 7) :
    let Q := quadraticOp (fun k => sphereMul 6 (e k)) c
    let P := fun j => (sphericalHarmonic 6 j).starProjection
    let T := fun i => selfEvenEntry e (V i)
    let t := fun i => ∑ k, c k * T i k k
    let R := fun i j => ∑ k, ((c i + c k) * T i i k * T j j k +
      (c j + c k) * T i j k * T j i k)
    let M := sphereMul 6 (e i) (sphereMul 6 (e j) (V j))
    b j i * ⟪M, P 0 (Q (V i))⟫ + b j i * ⟪M, P 2 (Q (V i))⟫ =
      4 / 121 * (b j i * R i j) + (2 / 63 - 16 / 847) * (b j i * t i * T j i j) := by
  intro Q P T t R M
  by_cases hij : i = j
  · have hz : b j i = 0 := by rw [hij]; linarith only [hb j j]
    rw [hz]
    ring
  have h₀ : ⟪M, P 0 (Q (V i))⟫ = 2 / 63 * t i * T j i j :=
    self_even_trace_pair e c (hV i) (hV j) i j
  have h₂ : ⟪M, P 2 (Q (V i))⟫ = 4 / 121 * R i j - 16 / 847 * t i * T j i j :=
    self_even_comm_pair e hc (hV i) (hV j) i j hij
  rw [h₀, h₂]
  ring

private theorem even_comm_add (A B : Fin 7 → Fin 7 → ℝ)
    (X Y : Fin 7 → ℝ) {S : ℝ} (hS : 2 * (∑ i, ∑ j, A i j) = S)
    (h : ∀ i, X i + Y i = ∑ j, (4 / 121 * A i j + (2 / 63 - 16 / 847) * B i j)) :
    (∑ i, (X i + Y i)) = 2 / 121 * S + (2 / 63 - 16 / 847) * (∑ i, ∑ j, B i j) := by
  rw [sum_congr rfl (fun i _ => h i), ← hS]
  simp only [sum_add_distrib, ← mul_sum]
  ring

/-- Signed trace and commutator formula for the scalar and skew multipliers. -/
theorem self_even_commute (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0)
    (b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i)
    (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2) :
    let Q := quadraticOp (fun k => sphereMul 6 (e k)) c
    let P := fun j => (sphericalHarmonic 6 j).starProjection
    let T := fun i => selfEvenEntry e (V i)
    let t := fun i => ∑ k, c k * T i k k
    let L := selfRESkew e b V
    (-(∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫)) =
      2 / 121 * (∑ i, ∑ j, b j i * (c i - c j) *
        (∑ k, (T i i k * T j j k - T i j k * T j i k))) +
      (2 / 63 - 16 / 847) * (∑ i, ∑ j, b j i * t i * T j i j) := by
  intro Q P T t L
  let R := fun i j => ∑ k, ((c i + c k) * T i i k * T j j k +
    (c j + c k) * T i j k * T j i k)
  have h₀ : (∑ r, ⟪P 4 (Q (V r)), P 4 (L r)⟫) =
      -(∑ r, (⟪L r, P 0 (Q (V r))⟫ + ⟪L r, P 2 (Q (V r))⟫)) :=
    self_even_skew_full e c b hb V hV
  have hx : 2 * (∑ i, ∑ j, b j i * R i j) =
      ∑ i, ∑ j, b j i * (c i - c j) *
        (∑ k, (T i i k * T j j k - T i j k * T j i k)) :=
    even_comm_exchange c T b hb
  refine (congrArg Neg.neg h₀).trans ((neg_neg _).trans ?_)
  refine even_comm_add (fun i j => b j i * R i j) (fun i j => b j i * t i * T j i j)
    (fun i => ⟪L i, P 0 (Q (V i))⟫) (fun i => ⟪L i, P 2 (Q (V i))⟫) hx ?_
  intro i
  unfold L selfRESkew
  rw [sum_inner, sum_inner, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left]
  exact even_comm_row e hc b hb V hV i j

end HarmonicMap
