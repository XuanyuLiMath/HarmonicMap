module

public import HarmonicMap.SixSphere.SelfEvenCommCore
public import HarmonicMap.SixSphere.SelfEvenCommute
public import HarmonicMap.SixSphere.SelfEvenPriceDiagonal
import HarmonicMap.SixSphere.SelfREWeight

/-!
# Trace and commutator on the reflection-even subspace

III.3C.4, `main.tex` lines 12764–12812. The off-diagonal skew
coefficients vanish on the last axis. On the strong axes the
difference of scalar coefficients is -q times the skew coefficient.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_comm_restrict (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (δ : Fin 6 → ℝ) {c : Fin 7 → ℝ} {d q : ℝ}
    (hw : ∀ i : Fin 6, c i.castSucc = -d / 6 - q * δ i) :
    let T := fun i => selfEvenEntry e (V i)
    let b := selfREArray δ
    (∑ i, ∑ j, b j i * (c i - c j) *
      (∑ k, (T i i k * T j j k - T i j k * T j i k))) =
      -q * selfEvenComm δ (selfEvenCore e V) := by
  intro T b
  have hb (i) : b (Fin.last 6) i = 0 := by simp only [b, selfREArray, Fin.lastCases_last]
  have hb' (i) : b i (Fin.last 6) = 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [b, selfREArray, Fin.lastCases_last,
      Fin.lastCases_castSucc]
  rw [Fin.sum_univ_castSucc (n := 6)]
  simp only [hb', zero_mul, sum_const_zero, add_zero]
  unfold selfEvenComm
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc (n := 6), hb, zero_mul, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : b j.castSucc i.castSucc * (c i.castSucc - c j.castSucc) =
      -q * (δ i - δ j) ^ 2 := by
    simp only [b, selfREArray, Fin.lastCases_castSucc, hw]
    ring
  rw [he, mul_assoc]
  exact congrArg (fun z => -q * ((δ i - δ j) ^ 2 * z)) (self_even_comm_core e V hz i j)

private theorem even_trace_restrict (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    {δ : Fin 6 → ℝ} (hδ : ∑ i, δ i = 0) {c : Fin 7 → ℝ} {d q : ℝ}
    (h₀ : c (Fin.last 6) = d) (hw : ∀ i : Fin 6, c i.castSucc = -d / 6 - q * δ i) :
    let T := fun i => selfEvenEntry e (V i)
    let b := selfREArray δ
    let t := fun i => ∑ k, c k * T i k k
    let a := selfEvenAxis e V
    let F := selfEvenCore e V
    let s := fun i => ∑ k, δ k * F i k k
    (∑ i, ∑ j, b j i * t i * T j i j) =
      ∑ i : Fin 6, (7 * d * a i.castSucc - q * s i.castSucc) * selfEvenTraceRow δ F i := by
  intro T b t a F s
  have hb (i) : b i (Fin.last 6) = 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [b, selfREArray, Fin.lastCases_last,
      Fin.lastCases_castSucc]
  rw [Fin.sum_univ_castSucc (n := 6)]
  simp only [hb, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨h₇, hf, -, hs, -⟩ := self_even_core e V hV i.castSucc
  have ht : t i.castSucc = 7 * d * a i.castSucc - q * s i.castSucc :=
    self_even_price_trace (U := fun k => T i.castSucc k k) h₀ hw h₇ hf hδ hs
  have hR : (∑ j, b j i.castSucc * T j i.castSucc j) = selfEvenTraceRow δ F i :=
    self_even_trace_row e V δ i
  rw [← hR, ← ht, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The entire degree-four pairing with the zonal contribution isolated. -/
theorem self_even_comm_restrict (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {δ : Fin 6 → ℝ} (hδ : ∑ i, δ i = 0)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {d q : ℝ}
    (h₀ : c (Fin.last 6) = d) (hw : ∀ i : Fin 6, c i.castSucc = -d / 6 - q * δ i) :
    let a := selfEvenAxis e V
    let F := selfEvenCore e V
    let s := fun i => ∑ k, δ k * F i k k
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let L := selfRESkew e (selfREArray δ) V
    let P := (sphericalHarmonic 6 4).starProjection
    (-(∑ r, ⟪P (Q (V r)), P (L r)⟫)) =
      2 / 121 * (-q * selfEvenComm δ F) +
      (2 / 63 - 16 / 847) *
        (∑ i : Fin 6, (7 * d * a i.castSucc - q * s i.castSucc) * selfEvenTraceRow δ F i) := by
  intro a F s Q L P
  have hb := (self_re_weight e hδ).2.1
  exact (self_even_commute e hc _ hb V hV).trans
    (congrArg₂ (fun p t => 2 / 121 * p + (2 / 63 - 16 / 847) * t)
      (even_comm_restrict e V hz δ hw) (even_trace_restrict e V hV hδ h₀ hw))

end HarmonicMap
