module

public import HarmonicMap.SixSphere.SelfG18Raising
public import HarmonicMap.SixSphere.SelfG18Average
public import HarmonicMap.SixSphere.SelfG18Slice
public import HarmonicMap.SixSphere.SelfG15QFour

/-!
# The scalar adjacent pair on the mixed input

III.1.26, `main.tex` lines 10191–10215. Sum the slice estimate
in the target frame, then apply Cauchy–Schwarz against the
quartic input with the same reflection parity.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "k" => Fin.last 6


/-- The squared adjacent pairing on the mixed sector with its weighted mean. -/
theorem self_g_eighteen_raising_sum (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x k ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x k) ^ 2 / 6)
    (hv' : spread x - (1 - x k) ^ 2 / 6 ≤ 0.059)
    {p q : Fin 7 → 𝓛} (hp : ∀ a, p a ∈ sphericalHarmonic 6 2)
    (hq : ∀ a, q a ∈ sphericalHarmonic 6 4)
    (hm : ∀ a c d, (c = k ↔ d = k) → dirStep 6 0 (e d) (dirStep 6 1 (e c) (p a)) = 0) :
    let y := (7 - x k) / 6
    let r := fun i => if i = k then (0 : ℝ) else x i - y
    let κ := 12 * (9 / 22) * 0.30 / (2.16 + 21.182886 : ℝ)
    let z := fun i => x i + κ * r i
    let A := fun i : Fin 6 => ∑ a, 63 * ‖dirStep 6 0 (e k)
      (dirStep 6 1 (e i.castSucc) (p a))‖ ^ 2
    let N := ∑ a, ‖p a‖ ^ 2
    let R := (∑ i : Fin 6, (x i.castSucc - y) * A i) / N
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - z i)
    (∑ a, ⟪Q (p a), q a⟫) ^ 2 ≤ N * (∑ a, ‖q a‖ ^ 2) *
      (0.0472 + 0.0182 * (R + 0.587)) := by
  intro y r κ z A N R Q
  obtain ⟨-, hz, hz'⟩ := self_g_fifteen_q_four_axes hx ha hs hX h₆ hl hd hv'
    (show 0 ≤ κ by unfold κ; norm_num) (by unfold κ; norm_num)
  change ∑ i, z i = 7 at hz
  change spread z ≤ 0.234 at hz'
  have hc : ∑ i, (1 - z i) = 0 := by simp [sum_sub_distrib, hz]
  have hc' : ∑ i, (1 - z i) ^ 2 ≤ 1.638 := by
    simp_rw [sub_sq_comm (1 : ℝ)]
    unfold spread at hz'
    linarith only [hz']
  have hA : ∑ i, A i = N := by
    unfold A N
    rw [sum_comm]
    exact sum_congr rfl fun a _ => (self_g_eighteen_slice e (hp a) (hm a) x).1
  obtain ⟨hr, -, -, -, -, hν⟩ := self_g_eighteen_average hs (hx _) hl hv hv'
    (show ∀ i, 0 ≤ A i from fun _ => sum_nonneg fun _ _ => by positivity)
  rw [hA] at hν
  have hr' (i : Fin 6) : |x i.castSucc - y| ≤ 0.587 := by
    refine (hr i).trans (mul_le_of_le_one_right (by norm_num) ?_)
    exact Real.sqrt_le_one.mpr ((div_le_one (by norm_num : (0 : ℝ) < 0.059)).mpr hv')
  have he (i : Fin 6) : 1 - z i.castSucc =
      -(1 - x k) / 6 - (1 + κ) * (x i.castSucc - y) := by
    simp only [z, r, ite_eq_right (Fin.castSucc_ne_last i)]
    unfold y
    ring
  have h₇ : 1 - z k = 1 - x k := by simp [z, r]
  have hw : (∑ a, ‖(sphericalHarmonic 6 4).starProjection (Q (p a))‖ ^ 2) ≤
      (0.0472 + 0.0182 * (R + 0.587)) * N := by
    refine (sum_le_sum fun a _ => self_g_eighteen_raising e (hp a) (hm a)
      (hx _) hl hr' _ hc hc' h₇ he).trans (le_of_eq ?_)
    rw [sum_comm]
    refine Eq.trans ?_ hν
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  refine (sq_sum_inner_quadraticOp_le (fun i => sphereMul 6 (e i))
    (fun i => 1 - z i) p hq).trans ?_
  exact (mul_le_mul_of_nonneg_right hw (sum_nonneg fun a _ => sq_nonneg ‖q a‖)).trans
    (le_of_eq (by ring))

end HarmonicMap
