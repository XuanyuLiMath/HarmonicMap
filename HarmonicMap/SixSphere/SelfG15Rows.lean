module

public import HarmonicMap.SixSphere.SelfG12Rows
import HarmonicMap.SixSphere.EvenSums
import Mathlib.Algebra.BigOperators.Fin

/-!
# Projected axis costs for the second localized trial

III.1.23, `main.tex` lines 9583–9600. The linear term uses the full
seventh-axis coefficient .07. For the quadratic part multiply all
entries by 5/7, apply the estimate at .05 and cancel the square.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

private theorem g_fifteen_axis (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (i : Fin 7) :
    let D := sixHarmonics u x
    let E := 20 / 7 * D.eStar + 6.60 * √(D.eStar * D.q 2) + 0.63 * D.q 2 + 8.4 * D.U
    (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ) ≤
      1 / 7 + D.t / 2 + 5 * (D.s * x i) / 7 + D.t * E := by
  intro D E
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  obtain ⟨ω, hw, hw', -, h₁, h₃⟩ := self_axis_products (x := x) hu ht (e.norm_eq_one i)
  have h := self_stress_axis_scalar (show 0 ≤ D.eStar from div_nonneg (sq_nonneg _) ht0.le)
    (hq 2) (show 0 ≤ D.U from tsum_nonneg fun j => hq (2 * j + 4)) hw hw' h₁
    (h₃ 0.40 (by norm_num) (by norm_num))
  refine (self_axis_upper hu hharm hF i).trans ?_
  rw [add_sub_assoc]
  refine add_le_add le_rfl ((div_le_iff₀' ht0).mp ?_)
  rw [sub_div, mul_div_assoc, mul_div_assoc]
  exact h

/-- The two costs for (ZA) with the linear stress on the first six columns removed. -/
theorem self_g_fifteen_rows (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {p : Fin 7 → ℝ} (hp : ∀ i, 2.28 * (x i * p i) ≤ 0.028)
    (hS : ∑ i, x i * p i = 0.07 * x (Fin.last 6)) (hl : p (Fin.last 6) = 0.07) :
    let D := sixHarmonics u x
    let k : ℝ := 251 / 171
    let ρ := 2.25 * 0.43 * k
    let H := 2.25 * k ^ 2
    let δ := 4.5 * k - 5
    let L := fun i => x i * p i
    let N := fun i => x i * p i ^ 2
    let S := ∑ i, L i
    let T := ∑ i, N i
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    let E := 20 / 7 * D.eStar + 6.60 * √(D.eStar * D.q 2) + 0.63 * D.q 2 + 8.4 * D.U
    let A := 1 / 7 + D.t / 2 + D.t * E
    let B := 5.5 + 5 * (1 - D.s) + H * A + δ * D.t * (4 * D.R₀ / 9 + 31 * D.q 2 / 9)
    let C := (5 + 5 * H - δ) * D.s / 7
    let X := ∑ i, x i * L i
    let Z := ∑ i : Fin 6, L i.castSucc * G i.castSucc
    0.8 * ((∑ i, L i * (0.57 * (5.5 + 5 * Y i) + ρ * G i)) - ρ * Z) ≤
      0.8 * (0.57 * 5.5 * S + ρ * S * (A + 5 * (D.s * x (Fin.last 6)) / 7)) +
        2.28 * (D.s / 7 * X) + 0.028 * (1 - D.s) ∧
      (∑ i, N i * (5.5 + 5 * Y i + H * G i)) + δ * (∑ i, N i * J i) ≤
        B * T + C * (∑ i, (L i) ^ 2) := by
  intro D k ρ H δ L N S T Y G J E A B C X Z
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hg (i) : G i ≤ A + 5 * (D.s * x i) / 7 := by
    unfold A
    rw [add_right_comm]
    exact g_fifteen_axis hu hharm hF hs ht i
  constructor
  · have hres : ∑ i, (Y i - D.s * x i / 7) = 1 - D.s :=
      self_centered_axis_residual hu f hsum D.s
    have hy (i) : 2.28 * (L i * Y i) ≤ 2.28 * (D.s / 7) * (x i * L i) +
        0.028 * (Y i - D.s * x i / 7) := by
      have hr : 0 ≤ Y i - D.s * x i / 7 := sub_nonneg.mpr (self_centered_axis_mass hu hF hA i)
      have hp' : 2.28 * L i ≤ 0.028 := hp i
      linarith only [mul_le_mul_of_nonneg_right hp' hr]
    have hys := sum_le_sum (s := univ) fun i _ => hy i
    simp only [sum_add_distrib, ← mul_sum, hres] at hys
    have hlast : L (Fin.last 6) = S := by rw [show S = _ from hS]; unfold L; rw [hl, mul_comm]
    have he : ∑ i, L i * G i = Z + S * G (Fin.last 6) := by
      rw [Fin.sum_univ_castSucc, hlast]
    have hlin : (∑ i, L i * (0.57 * (5.5 + 5 * Y i) + ρ * G i)) =
        0.57 * 5.5 * S + 0.57 * 5 * ∑ i, L i * Y i + ρ * ∑ i, L i * G i := by
      simp only [S, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hS0 : 0 ≤ S := (mul_nonneg (by norm_num) (hx _)).trans hS.ge
    have hg' := mul_le_mul_of_nonneg_left (hg (Fin.last 6))
      (mul_nonneg (show 0 ≤ ρ by norm_num [ρ, k]) hS0)
    rw [hlin, he]
    unfold X
    linarith only [hg', hys]
  · let p' := fun i => 5 / 7 * p i
    have hp' (i) : 2.28 * (x i * p' i) ≤ 0.028 := by
      unfold p'
      linarith only [hp i]
    have hS' : ∑ i, x i * p' i = 0.05 * x (Fin.last 6) := by
      simp only [p', mul_left_comm _ (5 / 7 : ℝ), ← mul_sum, hS]
      ring
    have hl' : p' (Fin.last 6) = 0.05 := by unfold p'; rw [hl]; norm_num
    have h := (self_g_twelve_rows hu hharm hF hs ht hA hp' hS' hl').2
    change (∑ i, x i * p' i ^ 2 * (5.5 + 5 * Y i + H * G i)) +
        δ * (∑ i, x i * p' i ^ 2 * J i) ≤
        B * (∑ i, x i * p' i ^ 2) + C * (∑ i, (x i * p' i) ^ 2) at h
    have hn (i) : x i * p' i ^ 2 = (5 / 7) ^ 2 * N i := by unfold p' N; ring
    have hL (i) : (x i * p' i) ^ 2 = (5 / 7) ^ 2 * (L i) ^ 2 := by unfold p' L; ring
    simp only [hn, hL, mul_assoc ((5 / 7 : ℝ) ^ 2), ← mul_sum] at h
    unfold T
    linarith only [h]

end HarmonicMap
