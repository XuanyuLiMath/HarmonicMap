module

public import HarmonicMap.SixSphere.SelfOddEvenMatrix
public import HarmonicMap.SixSphere.SelfOddWeakLinear
public import HarmonicMap.SixSphere.SelfOddWeakCost
public import HarmonicMap.SixSphere.SelfFlipDegree
import Mathlib.Tactic.Linarith

/-!
# Cubic reserves for the seventh target

III.3B.4, `main.tex` lines 12372–12422. Reflect the input across the
last source coordinate. Keep the full coefficient twelve in the even
part and the zonal correction in the odd part.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼
local notation "L" => Fin.last 6

private theorem odd_weak_even_scalar {a b m : ℝ} (hm : 0 ≤ m) (hv : m ^ 2 < 0.059) :
    (2.39 + 7.07 * m) * a ^ 2 + 2 * 2.61 * m * a * b +
      (20.1 * m - 0.757) * b ^ 2 ≤ (18 - 0.554 - 12) * (a ^ 2 + b ^ 2) := by
  have hm' : m ≤ 0.243 := le_of_sq_le_sq (by linarith only [hv]) (by norm_num)
  linarith only [mul_nonneg hm (sq_nonneg (a - b)), sq_nonneg a, sq_nonneg b,
    mul_le_mul_of_nonneg_right hm' (sq_nonneg a), mul_le_mul_of_nonneg_right hm' (sq_nonneg b)]

private theorem odd_weak_odd_scalar {a b m α d p : ℝ} (hm : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (hd : d ≤ 3.372 * a ^ 2 + 2 * 3.47 * m * a * b + (1.012 + 13.41 * m) * b ^ 2)
    (hp : p ≤ Real.sqrt (0.764 * α ^ 2) * a + Real.sqrt (6.55 * α ^ 2 * m ^ 2) * b) :
    d + 2 * p ≤ (18 - 0.554 - 6 * (1 - m)) * (a ^ 2 + b ^ 2) -
      6 * m * a ^ 2 + α ^ 2 * (0.0957 + m ^ 2) := by
  have hm' : m ≤ 0.243 := le_of_sq_le_sq (by linarith only [hv]) (by norm_num)
  have hc := self_odd_weak_cost (a := a) (b := b) hm hv.le (sq_nonneg α)
    (Real.sq_sqrt (show 0 ≤ 0.764 * α ^ 2 by positivity)).le
    (Real.sq_sqrt (show 0 ≤ 6.55 * α ^ 2 * m ^ 2 by positivity)).le
  linarith only [hd, hp, hc, sq_nonneg b, mul_le_mul_of_nonneg_right hm' (sq_nonneg b)]

/-- The parity with angular degrees zero and two. The zonal mass is retained. -/
theorem self_odd_weak_odd (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm₀ : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    {α : ℝ} {P φ : 𝓛}
    (hp : ⇑P =ᵐ[μ] fun ξ => α * (11.5 * ⟪(ξ : 𝔼), e L⟫ *
      (⟪(ξ : 𝔼), e L⟫ ^ 2 - 1 / 3) -
      18 * ⟪(ξ : 𝔼), e L⟫ * (∑ i : Fin 6, δ i * ⟪(ξ : 𝔼), e i.castSucc⟫ ^ 2)))
    (hφ : φ ∈ sphericalHarmonic 6 3) (ho : T φ = -φ) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let z := dirStep 6 0 (e L) (dirStep 6 1 (e L) (dirStep 6 2 (e L) φ))
    ⟪Q φ, φ⟫ + 2 * ⟪P, φ⟫ ≤ (18 - 0.554 - 6 * (1 - m)) * ‖φ‖ ^ 2 -
      6 * m * (693 / 4 * ‖z‖ ^ 2) + α ^ 2 * (0.0957 + m ^ 2) := by
  intro Q z
  obtain ⟨a, b, ha, hb', haz, hbz, hnorm, hq⟩ :=
    self_odd_matrix_data e h₀ hd hφ ho hs hm₀ hδ hb
  have hlin := self_odd_weak_linear e δ hp hφ hs hδ a b ha hb' haz hbz
  have he : 693 / 4 * ‖z‖ ^ 2 = a ^ 2 := by
    rw [haz]
    unfold z
    ring
  rw [he, hnorm]
  exact odd_weak_odd_scalar hm₀ hv hq hlin

/-- The other parity permits a uniform coefficient on angular degrees one and three. -/
theorem self_odd_weak_even (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm₀ : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) (ho : T φ = φ) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    ⟪Q φ, φ⟫ ≤ (18 - 0.554 - 12) * ‖φ‖ ^ 2 := by
  intro Q
  obtain ⟨hn, -, he⟩ := self_odd_even_matrix e h₀ hd hφ ho hs hm₀ hδ hb
  rw [hn]
  exact he.trans (odd_weak_even_scalar hm₀ hv)

end HarmonicMap
