module

public import HarmonicMap.SixSphere.SelfOddStrongDiagonal
public import HarmonicMap.SixSphere.SelfOddStrongPair
public import HarmonicMap.SixSphere.SelfFlipDegree
import Mathlib.Tactic.Linarith

/-!
# The strong reserve on degrees three and five

III.3B.3, `main.tex` lines 12261–12308. Keep the row and column
indices distinct in the cubic coefficient and charge the smaller
denominator only on the angular-five projection of degree five.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem odd_strong_five {v N S X Y Z B : ℝ} (hv : v < 0.059)
    (hn : 0 ≤ N) (hs : S ≤ N)
    (hx : X + Z + B ≤ 18 * Y) {p : ℝ}
    (hp : 2 * p ≤ Z + 48 * N - (48 - 36.87) * S) :
    B + 18.8 * (N - S) + 30 * S ≤ 18 * Y + (68.72 - 31.1 * v) * N - X - 2 * p := by
  linarith only [hx, hp, hn, hs, mul_le_mul_of_nonneg_right hv.le hn]

private theorem odd_six_sum (X Y : Fin 7 → ℝ) (C B : Fin 6 → ℝ)
    (hx : X (Fin.last 6) = 0) (hy : Y (Fin.last 6) = 0)
    (hr : ∀ i : Fin 6, X i.castSucc + C i + B i ≤ 18 * Y i.castSucc) :
    (∑ r, X r) + (∑ i, C i) + (∑ i, B i) ≤ 18 * ∑ r, Y r := by
  have ht := sum_le_sum (s := univ) fun i _ => hr i
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at ht
  rw [Fin.sum_univ_castSucc X, Fin.sum_univ_castSucc Y, hx, hy, add_zero, add_zero]
  exact ht

/-- **(RE6)** before completing the square against the cubic source. -/
theorem self_re_six (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm₀ : 0 ≤ m)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    {U : Fin 6 → 𝓛}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (horth : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (V W : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3)
    (hz : V (Fin.last 6) = 0) (hW : ∀ i, W i ∈ sphericalHarmonic 6 5)
    (ho : ∀ i, T (V i) = V i)
    (J : Submodule ℝ 𝓛) [J.HasOrthogonalProjection]
    (hJ : J ≤ sphericalHarmonic 6 5) (hL : ∀ ψ ∈ J, dirStep 6 4 (e (Fin.last 6)) ψ = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let F := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (16 * 13 / 9)
    let a := fun i j => ⟪U j, V i⟫
    let R := fun i => V i - ∑ j, a i j • U j
    let d := 15.36 - 12.9 * v
    let D := 16.70 - 20.1 * m - 37.7 * v
    let B := fun i : Fin 6 => (∑ j, (d + 38 / 13 * δ j - 3.44 * δ i ^ 2) *
      a i.castSucc j ^ 2) + D * ‖R i.castSucc‖ ^ 2
    let S := ∑ r, ‖J.starProjection (W r)‖ ^ 2
    (∑ i, B i) + 18.8 * (selfOddMass W - S) + 30 * S ≤
      18 * selfOddMass V + (68.72 - 31.1 * v) * selfOddMass W -
        (∑ r, ⟪Q (V r), V r⟫) - 2 * (∑ r, ⟪F V r, W r⟫) := by
  intro ℓ v δ Q F a R d D B S
  let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
  let h := 16 * 13 / (9 : ℝ)
  let K := fun i => G * (4 * 11.5 ^ 2 / 147 + 72 * v +
      2 / 3 * h ^ 2 * (v / 6 + δ i ^ 2 / 7))
  let C := fun i : Fin 6 => K i / 48 * ‖V i.castSucc‖ ^ 2 +
      (1 / 36.87 - 1 / 48) * K i * ‖R i.castSucc‖ ^ 2
  have hp := self_odd_strong_pair e hs hl hv' hU hu horth V W hV hz hW J hJ hL
  have hn : 0 ≤ selfOddMass W := sum_nonneg fun _ _ => sq_nonneg _
  have hS : S ≤ selfOddMass W := sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (J.norm_starProjection_apply_le (W i)) 2
  refine odd_strong_five (X := ∑ r, ⟪Q (V r), V r⟫) (Y := selfOddMass V)
    (p := ∑ r, ⟪F V r, W r⟫) hv' hn hS (Z := ∑ i, C i) ?_ hp
  refine odd_six_sum (fun r => ⟪Q (V r), V r⟫) (fun r => ‖V r‖ ^ 2) C B
    (by rw [hz, inner_zero_right]) (by rw [hz, norm_zero]; norm_num) (fun i => ?_)
  have hd := fun j => (self_flip_degree e hT h₀ hm j).2.2
  obtain ⟨h₁, h₂, hb, hδ, -⟩ := self_re_spread hs hl hv'
  have hv₂ : m ^ 2 < 0.059 := hv.symm.trans_lt hv'
  rw [hv] at h₂ hb
  unfold C B K d D
  rw [show v = m ^ 2 from hv]
  exact self_odd_strong_diagonal e h₀ hd h₁ hm₀ hv₂ h₂ hb hU hu horth
    (hV i.castSucc) (ho i.castSucc) (hδ i) (hb i)

end HarmonicMap
