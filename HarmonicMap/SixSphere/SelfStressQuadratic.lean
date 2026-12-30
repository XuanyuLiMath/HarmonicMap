module

public import HarmonicMap.SixSphere.SelfStressAxis
public import HarmonicMap.SixSphere.SelfStressLinear
public import HarmonicMap.SixSphere.SelfZAxis
public import HarmonicMap.SixSphere.SelfAxisUpper
import HarmonicMap.SixSphere.EvenSums

/-!
# Quadratic diagonal cost of the stress trial

III.1.16, `main.tex` lines 8235–8261. Sum the column estimates
with nonnegative weights. The second weighted moment gives the spread
term, while the axis error is charged just once.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem stress_sum_cost {x N Q J : Fin 7 → ℝ} {M β a b R : ℝ}
    (hM : 0 < M) (hR : 0 ≤ R) (hN : ∀ i, 0 ≤ N i) (hT : ∑ i, N i ≤ M)
    (h : ∀ i, M * (β * (Q i + 2 * J i) - β * (a + b * x i)) ≤ R) :
    β * ((∑ i, N i * Q i) + 2 * ∑ i, N i * J i) ≤
      β * (a * (∑ i, N i) + b * ∑ i, x i * N i) + R := by
  have h' (i) : β * (N i * Q i) + β * 2 * (N i * J i) -
      (β * a * N i + β * b * (x i * N i)) ≤ R / M * N i := by
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀' hM).mpr (h i)) (hN i)]
  have hh := sum_le_sum (s := univ) fun i _ => h' i
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hh
  have he := mul_le_mul_of_nonneg_left hT (div_nonneg hR hM.le)
  rw [div_mul_cancel₀ _ hM.ne'] at he
  linarith only [hh, he]

/-- Sum the three diagonal contributions including the bound for the current. -/
theorem self_stress_quadratic {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hx : ∀ i, 0 < x i) {τ β M A B Cq Cu : ℝ}
    (hrow : (β = 0.425 ∧ M = 0.0076 ∧ A = 0.051 ∧ B = 0.117 ∧ Cq = 0.012 ∧ Cu = 0.15) ∨
        (β = 0.48 ∧ M = 0.0037 ∧ A = 0.028 ∧ B = 0.065 ∧ Cq = 0.007 ∧ Cu = 0.082))
    (hT : correctionMass τ x ≤ M) :
    let D := sixHarmonics u x
    let N := fun i => x i * (sevenTest τ x).p i ^ 2
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    let H : ℝ := 49 / 9
    let a := 5.5 + 5 * (1 - D.s) + H * (1 / 7 + D.t / 2)
      + 2 * D.t * (7 * D.q 2 + 4 * (1 + 6 * D.eStar) / 9 - 32 * D.q 2 / 9)
    let b := (5 + 5 * H - 2) * D.s / 7
    β * ((∑ i, N i * (5.5 + 5 * Y i + H * G i)) + 2 * ∑ i, N i * J i) ≤
      β * (a * correctionMass τ x + b * (7 * τ ^ 2 * spread x)) +
      D.t * (A * D.eStar + B * √(D.eStar * D.q 2) + Cq * D.q 2 + Cu * D.U) := by
  intro D N Y G J H a b
  obtain ⟨hβ, hM, ha, hb, hc, hu'⟩ :
      0 ≤ β ∧ 0 < M ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ Cq ∧ 0 ≤ Cu := by
    rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> norm_num
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hq2 := hq 2
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hn (i) : 0 ≤ N i := mul_nonneg (hx i).le (sq_nonneg _)
  have hN : (∑ i, x i * N i) = 7 * τ ^ 2 * spread x :=
    (self_stress_moments hx (frame_weights hF hs).2.2 τ).2.2
  rw [← hN]
  refine stress_sum_cost hM (by positivity) hn hT fun i => ?_
  obtain ⟨hy, hj⟩ := self_z_axis hu hF ht hA i
  have hg := self_axis_upper hu hharm hF i
  have hi := self_stress_axis (x := x) hu ht (e.norm_eq_one i) hrow
  dsimp only at hy hj hg hi
  change (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ) ≤
    1 / 7 + D.t / 2 + 5 * (D.s * x i) / 7 + _ - _ at hg
  have hm : 0 ≤ β * M := by positivity
  change Y i ≤ D.s * x i / 7 + (1 - D.s) at hy
  change J i ≤ -(D.s * x i) / 7 + D.t *
    (7 * D.q 2 + 4 * D.R₀ / 9 - 32 * D.q 2 / 9) at hj
  have hR : D.R₀ = 1 + 6 * D.eStar := rfl
  rw [hR] at hj
  unfold a b H G Y J
  unfold Y at hy
  unfold J at hj
  linarith only [mul_le_mul_of_nonneg_left hy hm, mul_le_mul_of_nonneg_left hj hm,
    mul_le_mul_of_nonneg_left hg hm, hi]

end HarmonicMap
