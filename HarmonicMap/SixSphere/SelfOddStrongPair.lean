module

public import HarmonicMap.SixSphere.SelfOddStrongRaise
public import HarmonicMap.SixSphere.SelfOddStrongField
public import HarmonicMap.SixSphere.SelfOddStrongYoung
public import HarmonicMap.SixSphere.SelfOddStrongBasis
public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The first strong pairing at odd angular degrees

III.3B.3, `main.tex` lines 12261–12293. Use (SN1) once on the full
input and once on the component perpendicular to the six angular-one
cubics. The extra cost is confined to a subspace on which lowering in
the seventh direction vanishes.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem odd_strong_collect {p x y w s : Fin 7 → ℝ} {k u v : Fin 6 → ℝ}
    (hp : ∀ i, 2 * p i ≤ x i / 48 + (1 / 36.87 - 1 / 48) * y i +
      48 * w i - (48 - 36.87) * s i)
    (hx : (∑ i, x i) ≤ ∑ i, k i * u i)
    (hy : (∑ i, y i) ≤ ∑ i, k i * v i) :
    2 * (∑ i, p i) ≤ (∑ i, (k i / 48 * u i + (1 / 36.87 - 1 / 48) * k i * v i)) +
      48 * (∑ i, w i) - (48 - 36.87) * (∑ i, s i) := by
  have hr := sum_le_sum (s := univ) fun r _ => hp r
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum,
    ← mul_sum, ← mul_sum, ← mul_sum] at hr
  apply hr.trans
  refine sub_le_sub (add_le_add ?_ le_rfl) le_rfl
  have hc : (∑ i, (k i / 48 * u i + (1 / 36.87 - 1 / 48) * k i * v i)) =
      (∑ i, k i * u i) / 48 + (1 / 36.87 - 1 / 48) * (∑ i, k i * v i) := by
    rw [sum_div, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hc]
  exact add_le_add (div_le_div_of_nonneg_right hx (by norm_num))
    (mul_le_mul_of_nonneg_left hy (by norm_num))

/-- The two costs of the degree-three to degree-five interaction. -/
theorem self_odd_strong_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {U : Fin 6 → 𝓛}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (horth : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (V W : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3)
    (hz : V (Fin.last 6) = 0) (hW : ∀ i, W i ∈ sphericalHarmonic 6 5)
    (J : Submodule ℝ 𝓛) [J.HasOrthogonalProjection]
    (hJ : J ≤ sphericalHarmonic 6 5) (hL : ∀ ψ ∈ J, dirStep 6 4 (e (Fin.last 6)) ψ = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    let h := 16 * 13 / (9 : ℝ)
    let K := fun i => G * (4 * 11.5 ^ 2 / 147 + 72 * v +
      2 / 3 * h ^ 2 * (v / 6 + δ i ^ 2 / 7))
    let F := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (16 * 13 / 9)
    let a := fun i j => ⟪U j, V i⟫
    let R := fun i => V i - ∑ j, a i j • U j
    let C := fun i : Fin 6 => K i / 48 * ‖V i.castSucc‖ ^ 2 +
      (1 / 36.87 - 1 / 48) * K i * ‖R i.castSucc‖ ^ 2
    2 * (∑ r, ⟪F V r, W r⟫) ≤ (∑ i, C i) +
      48 * selfOddMass W - (48 - 36.87) * (∑ r, ‖J.starProjection (W r)‖ ^ 2) := by
  intro ℓ v δ G h K F a R C
  let H := sphericalHarmonic 6 5
  have hR (i) : R i ∈ sphericalHarmonic 6 3 :=
    (self_odd_strong_basis e hU hu horth (hV i)).1
  have hr : R (Fin.last 6) = 0 := by
    simp only [R, a, hz, inner_zero_right, zero_smul, sum_const_zero, sub_zero]
  have hP (r) : 2 * ⟪F V r, W r⟫ ≤ ‖H.starProjection (F V r)‖ ^ 2 / 48 +
      (1 / 36.87 - 1 / 48) * ‖H.starProjection (F R r)‖ ^ 2 +
      48 * ‖W r‖ ^ 2 - (48 - 36.87) * ‖J.starProjection (W r)‖ ^ 2 := by
    refine self_odd_strong_young H J hJ (F V r) (F R r) (W r) (hW r) (fun ψ hψ => ?_)
    exact self_odd_strong_field e hU hu (Matrix.diagonal (selfREWeight δ)) (selfREArray δ)
      (16 * 13 / 9) V a r (hJ hψ) (hL ψ hψ)
  exact odd_strong_collect (k := K) (u := fun i => ‖V i.castSucc‖ ^ 2)
    (v := fun i => ‖R i.castSucc‖ ^ 2) (p := fun r => ⟪F V r, W r⟫)
    (w := fun r => ‖W r‖ ^ 2) (s := fun r => ‖J.starProjection (W r)‖ ^ 2)
    (x := fun r => ‖H.starProjection (F V r)‖ ^ 2)
    (y := fun r => ‖H.starProjection (F R r)‖ ^ 2) hP
    (self_odd_strong_raise e hs hl hv' V hV hz) (self_odd_strong_raise e hs hl hv' R hR hr)

end HarmonicMap
