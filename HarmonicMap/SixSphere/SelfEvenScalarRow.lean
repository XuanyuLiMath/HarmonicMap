module

public import HarmonicMap.SixSphere.SelfEvenCoreRows
public import HarmonicMap.SixSphere.SelfEvenPriceMatrix
public import HarmonicMap.SixSphere.SelfEvenNineColumn

/-!
# The scalar comparison on each reflection-even row

III.3C.4, `main.tex` lines 12622–12714. Apply the trace-corrected
matrix estimate to the actual normalized harmonic coefficients.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Scalar terms on one reflection-even quadratic harmonic. -/
theorem self_even_scalar_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) (r : Fin 7) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let K := 27.636 + 20.5 * m
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) W
    let a := selfEvenAxis e V r
    let F := selfEvenCore e V r
    let f := fun i => F i i
    let o := ∑ i, ∑ j ∈ univ.erase i, F i j ^ 2
    (4.8 + 15 * ℓ + (176 / 9) ^ 2 * 0.312 * m ^ 2 / K) * (42 * a ^ 2) +
      (23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243)) * (∑ i, f i ^ 2) -
      2 * (1.35 * (m / 0.243)) * (Real.sqrt 42 * |a|) * Real.sqrt (∑ i, f i ^ 2) +
      (23.4 * (1 - m / 0.243) + 17.10 * (m / 0.243)) * o ≤
        selfEvenBase e x (V r) - ‖(sphericalHarmonic 6 4).starProjection (Q (V r))‖ ^ 2 / K := by
  intro ℓ v δ J W m K Q a F f o
  let T := selfEvenEntry e (V r)
  have hw : ∑ i, W i = 0 := self_even_weight_sum e hs (self_re_spread hs hl hv').1 J
  obtain ⟨h₇, hd, hoff, hf, -⟩ := self_even_core e V hV r
  have he : o = ∑ i : Fin 6, ∑ j ∈ univ.erase i, T i.castSucc j.castSucc ^ 2 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    exact congrArg (· ^ 2) (hoff i j (mem_erase.mp hj).1.symm).symm
  have hr (i : Fin 6) : T (Fin.last 6) i.castSucc = 0 :=
    hz r _ _ (fun h => Fin.castSucc_ne_last i (h.mp rfl))
  have hc (i : Fin 6) : T i.castSucc (Fin.last 6) = 0 :=
    hz r _ _ (fun h => Fin.castSucc_ne_last i (h.mpr rfl))
  rw [he]
  exact (self_even_price_matrix hs hl₀ hl hv hv' T hr hc h₇ hd hf).trans_eq
    (self_even_entry_price e (hV r) x hw K).symm

end HarmonicMap
