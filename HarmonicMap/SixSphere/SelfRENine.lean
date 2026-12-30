module

public import HarmonicMap.Defs.SelfEvenForm
public import HarmonicMap.SixSphere.SelfEvenNineRow
public import HarmonicMap.SixSphere.SelfEvenSkewProjection

/-!
# The angular-linear quadratic (RE9)

III.3C.3, `main.tex` lines 12527–12599. Distribute both skew
costs according to the column masses, using the full projection
of the scalar multiplier on each target component.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_nine_base (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (φ : 𝓛) (hm : ∀ i, selfEvenEntry e φ i i = 0) :
    let δ := fun i : Fin 6 => x i.castSucc - (7 - x (Fin.last 6)) / 6
    let T := selfEvenEntry e φ
    selfEvenBase e x φ = 9.8563 * ‖φ‖ ^ 2 + 14.295 * (∑ i, x i * ∑ j, T i j ^ 2) -
        4 / 11 * (∑ i, selfREWeight δ i * ∑ j, T i j ^ 2) := by
  intro δ T
  have he (i) : (∑ j ∈ univ.erase i, T i j ^ 2) = ∑ j, T i j ^ 2 := by
    have ha := sum_erase_add univ (fun j => T i j ^ 2) (mem_univ i)
    have hz : T i i = 0 := hm i
    simpa only [hz, zero_pow (by decide : 2 ≠ 0), add_zero] using ha
  unfold selfEvenBase
  simp only [T] at he
  simp only [he, T, δ, sub_self, mul_zero, add_zero]

private theorem even_nine_projection (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let h := (16 : ℝ) * (2 * 2 + 7) / 9
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) W
    let F := selfREField e (Matrix.diagonal W) (selfREArray δ) h V
    let P := (sphericalHarmonic 6 4).starProjection
    (∑ r, ‖P (F r)‖ ^ 2) ≤ (∑ r, ‖P (Q (V r))‖ ^ 2) +
      (430 + 84 * h ^ 2 / 143) * v * selfOddMass V := by
  intro ℓ v δ J W h Q F P
  let d := J * (1 - ℓ) + 69 / 7
  let q := J + 18
  have hw : ∑ i, W i = 0 := self_even_weight_sum e hs (self_re_spread hs hl hv').1 J
  obtain ⟨h₀, h₁, -, -, hq, hq', -⟩ := self_even_weight hs hl₀ hl hv'
  change W (Fin.last 6) = d at h₀
  change ∀ j : Fin 6, W j.castSucc = -d / 6 - q * δ j at h₁
  refine self_even_skew_projection e V hV hm hs hl hv hv' hw (5 * d / 6) q
    (le_trans (by norm_num : (0 : ℝ) ≤ 49.47) hq.le) hq'.le ?_
  intro i
  rw [h₁, h₀]
  change -d / 6 - q * δ i + d = 5 * d / 6 - q * δ i
  ring

/-- (RE9) on the subspace with one weak and one strong source index. -/
theorem self_re_nine (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hm : ∀ r, ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    8.88 * (1 - m) * selfOddMass V ≤ selfEvenForm e x V := by
  intro m
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
  let W := fun i => J * (1 - x i) + selfREWeight δ i
  let h := (16 : ℝ) * (2 * 2 + 7) / 9
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) W
  let P := (sphericalHarmonic 6 4).starProjection
  let z := (430 + 84 * h ^ 2 / 143) * v
  let K := 27.636 + 20.5 * m
  have hk : 0 ≤ K := by unfold K m; positivity
  have hr (r : Fin 7) : 8.88 * (1 - m) * ‖V r‖ ^ 2 ≤
      selfEvenBase e x (V r) - (‖P (Q (V r))‖ ^ 2 + z * ‖V r‖ ^ 2) / K := by
    rw [even_nine_base e x (V r) (fun i => hm r i i Iff.rfl)]
    exact self_even_nine_row e (hV r) (hm r) hs hl₀ hl hv hv'
  have ha := sum_le_sum (s := univ) fun r _ => hr r
  rw [← mul_sum, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum] at ha
  exact ha.trans (sub_le_sub_left
    (div_le_div_of_nonneg_right (even_nine_projection e V hV hm hs hl₀ hl hv hv') hk) _)

end HarmonicMap
