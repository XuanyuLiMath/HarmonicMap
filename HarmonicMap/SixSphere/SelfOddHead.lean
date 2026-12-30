module

public import HarmonicMap.SixSphere.SelfOddMatrix
public import HarmonicMap.SixSphere.SelfOddConvex
public import HarmonicMap.SixSphere.SelfOddPair
public import HarmonicMap.SixSphere.SelfREFive

/-!
# The first pair on the strong even-angular block

III.3B.2, `main.tex` lines 12213–12259. The joint raising bound
and the diagonal matrix estimate leave the required coefficient
at degree three after charging the interaction to degree five.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The diagonal estimate for a family of cubics, with the charge
from (RE5) on each cubic row. -/
theorem self_odd_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ} (hm₀ : 0 ≤ m) (hm' : m ≤ 0.243)
    (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3) (ho : ∀ i, T (V i) = -V i) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    let h := 16 * 13 / (9 : ℝ)
    let L := G * (2 * 11.5 ^ 2 / 63 + 0.6 * (2 * 18 ^ 2 / 9 + 2 * h ^ 2 / 3) * m ^ 2) /
      (17.72 + 18.9 * m)
    (∑ i, ⟪Q (V i), V i⟫) + L * (∑ i, ‖V i‖ ^ 2) ≤
      (18 - 13.5 * (1 - m)) * ∑ i, ‖V i‖ ^ 2 := by
  intro Q G h L
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hd := fun j => (self_flip_degree e hT h₀ hm j).2.2
  obtain ⟨a, b, -, -, hq, he⟩ := self_odd_matrix e h₀ hd (hV i) (ho i) hs hm₀ hδ hb
  rw [hq]
  exact (add_le_add_left he _).trans (self_odd_convex hm₀ hm')

/-- First two degrees of (RE4), with the full (3,5) coefficient. -/
theorem self_odd_head (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm₀ : 0 ≤ m) (hm' : m ≤ 0.243)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    (V W : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3)
    (ho : ∀ i, T (V i) = -V i) (hW : ∀ i, W i ∈ sphericalHarmonic 6 5) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let F := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (16 * 13 / 9) V
    (∑ i, ⟪Q (V i), V i⟫) + 2 * (∑ i, ⟪F i, W i⟫) ≤
      (18 - 13.5 * (1 - m)) * (∑ i, ‖V i‖ ^ 2) + (17.72 + 18.9 * m) * ∑ i, ‖W i‖ ^ 2 := by
  intro ℓ δ Q F
  let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
  let h := 16 * 13 / (9 : ℝ)
  let K := G * (2 * 11.5 ^ 2 / 63 + 0.6 * (2 * 18 ^ 2 / 9 + 2 * h ^ 2 / 3) * m ^ 2)
  obtain ⟨hδ, hδ₂, hb, -⟩ := self_re_spread hs hl hv'
  have hr := self_re_five e hT h₀ hm hs hl hv' h V hV ho
  dsimp only at hr
  rw [hv] at hδ₂ hb hr
  have hd := self_odd_diagonal e hT h₀ hm hδ hm₀ hm' hδ₂ hb V hV ho
  have hA : 0 ≤ ∑ i, ‖V i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, ‖W i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := by unfold K G h; positivity
  have hp := self_odd_charge (by positivity : 0 < 17.72 + 18.9 * m) hA hB hK
    ((self_odd_pair_sq 5 F W hW).trans (mul_le_mul_of_nonneg_right hr hB))
  change (∑ i, ⟪Q (V i), V i⟫) + K / (17.72 + 18.9 * m) * (∑ i, ‖V i‖ ^ 2) ≤
    (18 - 13.5 * (1 - m)) * ∑ i, ‖V i‖ ^ 2 at hd
  linarith only [hd, hp]

end HarmonicMap
