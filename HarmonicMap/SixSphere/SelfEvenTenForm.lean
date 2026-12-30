module

public import HarmonicMap.SixSphere.SelfEvenScalarBlock
public import HarmonicMap.SixSphere.SelfEvenCommApplied
public import HarmonicMap.SixSphere.SelfEvenStrongBound
public import HarmonicMap.SixSphere.SelfEvenSkewProjection
public import HarmonicMap.SixSphere.SelfEvenTenCombine

/-!
# Reflection-even quadratic bound before the mean term

III.3C.4, `main.tex` lines 12600–12813. Use the same field in
the scalar, skew and signed pairing estimates. Here I denotes
the negative of the degree-four pairing in the paper.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Expand the negative square while keeping its three terms together. -/
theorem self_even_form_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (V : Fin 7 → 𝓛) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let h := (176 : ℝ) / 9
    let H := (sphericalHarmonic 6 4).starProjection
    let R := quadraticOp (fun i => sphereMul 6 (e i)) W
    let L := selfRESkew e (selfREArray δ) V
    let A := ∑ r, selfEvenBase e x (V r)
    let S := ∑ r, ‖H (R (V r))‖ ^ 2
    let I := -(∑ r, ⟪H (R (V r)), H (L r)⟫)
    let N := ∑ r, ‖H (L r)‖ ^ 2
    selfEvenForm e x V = A - (S + 2 * h * I + h ^ 2 * N) / (27.636 + 20.5 * Real.sqrt v) := by
  intro ℓ v δ J W h H R L A S I N
  let U := selfREField e (Matrix.diagonal W) (selfREArray δ) h V
  have he : (∑ r, ‖H (U r)‖ ^ 2) = S + 2 * h * I + h ^ 2 * N :=
    self_even_skew_expand e V (selfREArray δ) W h
  rw [← he]
  have hh : (16 : ℝ) * (2 * 2 + 7) / 9 = h := by unfold h; norm_num
  unfold U
  rw [← hh]
  rfl

/-- (RE10) with the mean interaction still to be estimated. -/
theorem self_even_ten_form (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let m := Real.sqrt v
    let F := selfEvenCore e V
    let P := Real.sqrt (∑ r, 42 * (selfEvenAxis e V r) ^ 2)
    let Q := Real.sqrt (selfEvenDiagSq F + selfEvenOffSq F)
    (4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - m * 12.4 * P * Q ≤
      selfEvenForm e x V := by
  intro ℓ v m F P Q
  let D := Real.sqrt (selfEvenDiagSq F)
  let O := Real.sqrt (selfEvenOffSq F)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm' : m ≤ 0.243 := (self_even_deviations hs hl hv hv').1
  have hd : 0 ≤ selfEvenDiagSq F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ho : 0 ≤ selfEvenOffSq F :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hQ : Q ^ 2 = D ^ 2 + O ^ 2 := by
    unfold D O Q
    rw [Real.sq_sqrt hd, Real.sq_sqrt ho, Real.sq_sqrt (add_nonneg hd ho)]
  rw [self_even_form_split]
  refine self_even_ten_combine hm hm' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hQ ?_
    (self_even_strong_bound e V hV hz hs hl hv hv')
    (self_even_comm_applied e V hV hz hs hl₀ hl hv hv')
  have hp : 0 ≤ ∑ r, 42 * selfEvenAxis e V r ^ 2 := by positivity
  rw [Real.sq_sqrt hp, Real.sq_sqrt hd, Real.sq_sqrt ho]
  exact self_even_scalar_block e V hV hz hs hl₀ hl hv hv'

end HarmonicMap
