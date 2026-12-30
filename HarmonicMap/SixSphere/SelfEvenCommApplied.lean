module

public import HarmonicMap.SixSphere.SelfEvenCommBound
public import HarmonicMap.SixSphere.SelfEvenCommRestrict
public import HarmonicMap.SixSphere.SelfEvenCommCost
public import HarmonicMap.SixSphere.SelfEvenNineColumn
import HarmonicMap.SixSphere.SelfRESpread
import HarmonicMap.SixSphere.SelfEvenWeight

/-!
# The pairing on the reflection-even subspace

III.3C.4, `main.tex` lines 12764–12864. Apply the commutator
and trace bounds to the true weights in the shared singular frame.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The deviation estimates in terms of the square root of the residual spread. -/
theorem self_even_deviations {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let m := Real.sqrt v
    m ≤ 0.243 ∧ (∑ i, δ i) = 0 ∧ (∑ i, δ i ^ 2) = 7 * m ^ 2 ∧
      (∀ i, ∑ j, (δ i - δ j) ^ 2 ≤ 42 * m ^ 2) ∧
      (∀ i j, (δ i - δ j) ^ 2 ≤ 14 * m ^ 2) := by
  intro ℓ v δ m
  have hm : m ^ 2 = v := Real.sq_sqrt hv
  obtain ⟨hδ, h₂, h₃, -, h₄, h₅⟩ := self_re_spread hs hl hv'
  rw [hm]
  refine ⟨?_, hδ, h₂, fun i => ?_, h₅⟩
  · change v < 0.059 at hv'
    nlinarith only [hm, hv']
  · have he : (∑ j, (δ i - δ j) ^ 2) = 6 * δ i ^ 2 + 7 * v := h₄ i
    have hi : δ i ^ 2 ≤ 35 * v / 6 := h₃ i
    linarith only [he, hi]

/-- Bound the signed scalar-skew term after division by the reserve K. -/
theorem self_even_comm_applied (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let K := 27.636 + 20.5 * m
    let a := selfEvenAxis e V
    let F := selfEvenCore e V
    let P := Real.sqrt (∑ r, 42 * a r ^ 2)
    let D := Real.sqrt (selfEvenDiagSq F)
    let O := Real.sqrt (selfEvenOffSq F)
    let u := m / 0.243
    let h := (176 : ℝ) / 9
    let Q := quadraticOp (fun k => sphereMul 6 (e k)) W
    let L := selfRESkew e (selfREArray δ) V
    let H := (sphericalHarmonic 6 4).starProjection
    let I := -(∑ r, ⟪H (Q (V r)), H (L r)⟫)
    2 * h * I / K ≤ 1.185 * u * O ^ 2 + 3.39 * u * D * O + 2 * (0.46 * u) * P * O := by
  intro ℓ v δ J W m K a F P D O u h Q L H I
  let d := J * (1 - ℓ) + 69 / 7
  let q := J + 18
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨hm', hδ, h₂, hr, hw⟩ := self_even_deviations hs hl hv hv'
  have hc : ∑ i, W i = 0 := self_even_weight_sum e hs hδ J
  obtain ⟨h₀, h₁, hd, hd', hq, hq', -⟩ := self_even_weight hs hl₀ hl hv'
  change 38.18 < d at hd
  change 49.47 < q at hq
  change d < 41.34 - 31.47 * ℓ at hd'
  change 0 ≤ ℓ at hl₀
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hd₁ : d ≤ 41.34 := by linarith only [hd', hl₀]
  have hq₀ : 0 ≤ q := le_trans (by norm_num : (0 : ℝ) ≤ 49.47) hq.le
  have hsym (r i j) : F r i j = F r j i := (self_even_core e V hV r).2.2.2.2 i j
  have hf (r) : ∑ i, F r i i = 0 := (self_even_core e V hV r).2.2.2.1
  have hI := self_even_comm_restrict e V hV hz hδ hc h₀ h₁
  exact self_even_comm_cost hm hm' hd₀ hd₁ hq₀ hq'.le (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hI
    (self_even_comm_bound (sq_nonneg m) hδ h₂ hw F hsym hf)
    (self_even_trace_bound hm h₂ hr F hsym a hd₀ hq₀)

end HarmonicMap
