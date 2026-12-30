module

public import HarmonicMap.SixSphere.SelfOddWeakDiagonal
public import HarmonicMap.SixSphere.SelfOddWeakHead
public import HarmonicMap.SixSphere.SelfOddWeakTail
public import HarmonicMap.SixSphere.SelfREWeak
public import HarmonicMap.SixSphere.SelfRESpread
import Mathlib.Tactic.Linarith

/-!
# Estimate on the seventh target in odd round degrees

III.3B.4, `main.tex` lines 12372–12422. The uniform coefficient twelve
on angular one and three covers both requested weights. On angular two
use the full coefficient six times one minus the square root of the
spread, with the extra payment on the zonal cubic kept separately.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼
local notation "L" => Fin.last 6

/-- **(RE7)** for a finite-energy weak block with the source of (RE3). -/
theorem self_re_seven (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm₀ : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    (hd : ∀ i, |δ i| < 0.587)
    {α : ℝ} (P : Fin 7 → 𝓛)
    (hp : ⇑(P L) =ᵐ[μ] fun ξ => α * (11.5 * ⟪(ξ : 𝔼), e L⟫ *
      (⟪(ξ : 𝔼), e L⟫ ^ 2 - 1 / 3) -
      18 * ⟪(ξ : 𝔼), e L⟫ * (∑ i : Fin 6, δ i * ⟪(ξ : 𝔼), e i.castSucc⟫ ^ 2)))
    (hP : T (P L) = -P L)
    (V : ℕ → Fin 7 → 𝓛)
    (hV : ∀ i r, selfWeakTarget (V i) r ∈ sphericalHarmonic 6 (2 * i + 3))
    (hN : Summable (fun i => selfOddMass (selfWeakTarget (V i))))
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) *
        selfOddMass (selfWeakTarget (V i)))) :
    let φ := V 0 L
    let E := (2 : ℝ)⁻¹ • (φ + T φ)
    let O := (2 : ℝ)⁻¹ • (φ - T φ)
    let Z := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), e L⟫ * φ ξ ∂μ) ^ 2
    let A := 12 * ‖E‖ ^ 2 + 6 * (1 - m) * ‖O‖ ^ 2 + 6 * m * Z
    let W := fun i => selfWeakTarget (V i)
    A + 0.671 * (34 * selfOddMass (W 1) + ∑' i : ℕ,
      (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (W (i + 2))) -
        α ^ 2 * (0.0957 + m ^ 2) ≤ selfOddCost e δ P W := by
  intro φ E O Z A W
  have h (i) : V i L ∈ sphericalHarmonic 6 (2 * i + 3) := by
    simpa only [selfWeakTarget, ite_true] using hV i L
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
  have he : ⟪Q (V 0 L), V 0 L⟫ + 2 * ⟪P L, V 0 L⟫ ≤
      (18 - 0.554) * ‖V 0 L‖ ^ 2 - A + α ^ 2 * (0.0957 + m ^ 2) :=
    self_odd_weak_diagonal e hT h₀ hm hs hm₀ hv hδ hb hp hP (h 0)
  have hc : 2 * ⟪Q (V 0 L), V 1 L⟫ ≤
      0.554 * ‖V 0 L‖ ^ 2 + (68.72 - 0.671 * 34) * ‖V 1 L‖ ^ 2 :=
    self_odd_weak_head e hs hδ hv (h 0) (h 1)
  rw [add_comm A, add_sub_assoc, add_comm _ (A - _)]
  refine self_odd_weak_tail e hd P V hV hN hE (A - α ^ 2 * (0.0957 + m ^ 2)) ?_
  change ⟪Q (V 0 L), V 0 L⟫ + 2 * ⟪P L, V 0 L⟫ + 2 * ⟪Q (V 0 L), V 1 L⟫ ≤ _
  linarith only [he, hc]

end HarmonicMap
