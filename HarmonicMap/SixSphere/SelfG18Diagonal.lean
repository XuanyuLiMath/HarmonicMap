module

public import HarmonicMap.SixSphere.SelfG18Slice
public import HarmonicMap.SixSphere.SelfG18Average
public import HarmonicMap.Analysis.QuadraticLadder

/-!
# Diagonal moments on the quadratic inputs of (G18)

III.1.26, `main.tex` lines 10162–10171 and 10217–10239. Sum the
one-index slices over the target components. On the mixed input the
same six pair masses determine the angle and the localized moment.
The other inputs use the general estimate from (J10).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- A trace-free diagonal multiplier evaluates the weighted downward slices. -/
theorem self_g_eighteen_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : Fin 7 → 𝓛)
    (hp : ∀ a, p a ∈ sphericalHarmonic 6 2) (w : Fin 7 → ℝ) (hw : ∑ i, w i = 0) :
    let W := fun u : Fin 7 → ℝ => 9 / 2 * ∑ a, ∑ i, u i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2
    (∑ a, ⟪quadraticOp (fun i => sphereMul 6 (e i)) w (p a), p a⟫) = 4 / 11 * W w := by
  intro W
  have hm := fun i => sphere_harmonicLadder (d := 6) (e.norm_eq_one i)
  unfold W
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h : 11 * ⟪quadraticOp (fun i => sphereMul 6 (e i)) w (p a), p a⟫ =
      18 * ∑ i, w i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2 := by
    have h' := inner_quadraticOp_self hm w 1 (hp a)
    rw [hw] at h'
    norm_num at h'
    exact h'
  linarith only [h]

private theorem eighteen_slice_sum (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : Fin 7 → 𝓛)
    (hp : ∀ a, p a ∈ sphericalHarmonic 6 2)
    (hmix : ∀ a c d, (c = Fin.last 6 ↔ d = Fin.last 6) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) (p a)) = 0) :
    let A := fun i : Fin 6 => ∑ a,
      63 * ‖dirStep 6 0 (e (Fin.last 6)) (dirStep 6 1 (e i.castSucc) (p a))‖ ^ 2
    (∑ i, A i) = (∑ a, ‖p a‖ ^ 2) ∧
      ∀ w : Fin 7 → ℝ, (9 / 2 * ∑ a, ∑ i, w i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2) =
        ∑ i : Fin 6, (w i.castSucc + w (Fin.last 6)) / 2 * A i := by
  intro A
  constructor
  · unfold A
    rw [sum_comm]
    exact sum_congr rfl fun a _ => (self_g_eighteen_slice e (hp a) (hmix a) (fun _ => 1)).1
  intro w
  unfold A
  rw [mul_sum]
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [sum_comm]
  exact sum_congr rfl fun a _ => (self_g_eighteen_slice e (hp a) (hmix a) w).2.2

/-- Both diagonal moments of a mixed input, including the case of vanishing mass. -/
theorem self_g_eighteen_mixed_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : Fin 7 → 𝓛)
    (hp : ∀ a, p a ∈ sphericalHarmonic 6 2)
    (hmix : ∀ a c d, (c = Fin.last 6 ↔ d = Fin.last 6) →
      dirStep 6 0 (e d) (dirStep 6 1 (e c) (p a)) = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : 0 ≤ x (Fin.last 6))
    (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let N := ∑ a, ‖p a‖ ^ 2
    let W := fun w : Fin 7 → ℝ => 9 / 2 * ∑ a, ∑ i, w i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2
    let A := fun i : Fin 6 => ∑ a,
      63 * ‖dirStep 6 0 (e (Fin.last 6)) (dirStep 6 1 (e i.castSucc) (p a))‖ ^ 2
    let R := (∑ i : Fin 6, r i.castSucc * A i) / N
    W x = (7 / 6 + 5 * ℓ / 6 + R) / 2 * N ∧ W (fun i => -r i) = -R / 2 * N ∧
      -0.587 * Real.sqrt (v / 0.059) ≤ R ∧ R ≤ 0.587 := by
  intro ℓ y r v N W A R
  have hN : ∑ i, A i = N := (eighteen_slice_sum e p hp hmix).1
  have hW (w : Fin 7 → ℝ) : W w = ∑ i : Fin 6, (w i.castSucc + w (Fin.last 6)) / 2 * A i :=
    (eighteen_slice_sum e p hp hmix).2 w
  have hA (i) : 0 ≤ A i := sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)
  have h := self_g_eighteen_average hs hl hl' hv hv' hA
  dsimp only at h
  rw [hN] at h
  have hr (i : Fin 6) : r i.castSucc = x i.castSucc - y :=
    ite_eq_right (Fin.castSucc_lt_last i).ne
  have hR : R = (∑ i : Fin 6, (x i.castSucc - y) * A i) / N := by
    simp only [R, hr]
  rw [hR]
  refine ⟨(hW x).trans h.2.2.2.2.1, ?_, h.2.1, h.2.2.1⟩
  rw [hW]
  have he : (∑ i : Fin 6, (x i.castSucc - y) * A i) =
      ((∑ i : Fin 6, (x i.castSucc - y) * A i) / N) * N := h.2.2.2.1
  calc
    _ = (-1 / 2) * (∑ i : Fin 6, (x i.castSucc - y) * A i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hr, show r (Fin.last 6) = 0 from ite_eq_left rfl]
      ring
    _ = _ := by linear_combination (-1 / 2 : ℝ) * he

/-- On arbitrary inputs the first six deviations control the localized moment
by the ordinary weighted moment. -/
theorem self_g_eighteen_diagonal_le (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : Fin 7 → 𝓛)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : 0 ≤ x (Fin.last 6))
    (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (ha : Antitone x) (h₆ : 0.563 ≤ x 5) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let W := fun w : Fin 7 → ℝ => 9 / 2 * ∑ a, ∑ i, w i * ‖dirStep 6 1 (e i) (p a)‖ ^ 2
    W (fun i => -r i) ≤ 0.587 / 0.563 * W x := by
  intro y r W
  let w := fun i : Fin 6 => ∑ a, ‖dirStep 6 1 (e i.castSucc) (p a)‖ ^ 2
  have hw (i) : 0 ≤ w i := sum_nonneg fun _ _ => sq_nonneg _
  have hdev := (self_g_eighteen_average hs hl hl' hv hv' hw).1
  have hb : Real.sqrt ((spread x - (1 - x (Fin.last 6)) ^ 2 / 6) / 0.059) ≤ 1 :=
    Real.sqrt_le_one.mpr (div_le_one_of_le₀ hv' (by norm_num))
  have hcoef (i : Fin 7) : -r i ≤ 0.587 / 0.563 * x i := by
    induction i using Fin.lastCases with
    | last =>
      rw [show r (Fin.last 6) = 0 from ite_eq_left rfl, neg_zero]
      exact mul_nonneg (by norm_num) hl
    | cast i =>
      have hmin := h₆.trans (ha (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt))
      rw [show r i.castSucc = x i.castSucc - y from ite_eq_right (Fin.castSucc_lt_last i).ne]
      unfold y
      linarith only [hmin, (abs_le.mp (hdev i)).1, hb]
  unfold W
  rw [mul_left_comm (0.587 / 0.563) (9 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcoef i) (sq_nonneg _)

end HarmonicMap
