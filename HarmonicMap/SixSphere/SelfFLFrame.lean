module

public import HarmonicMap.SixSphere.SelfFLBound
public import HarmonicMap.Defs.SelfWSPenalty
public import HarmonicMap.SixSphere.SelfWDFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matching the scalar terms to the same frame

III.6A.2 of `main.tex`. The angular estimates and (RE11)
use the same weak moments, including their signs. The argument
C is the scalar correction in the strong spherical penalty.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "ν" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem fl_frame_weak (B μ : ℝ) :
    selfWRSixR B (10 * (μ + 0.2 * B)) =
      (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857 := by
  unfold selfWRSixR
  rw [show 10 * (μ + 0.2 * B) / 10 - 0.2 * B = μ by ring]

/-- The scalar part of the lower bound on the original moment frame. -/
theorem self_fl_frame (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α x : Fin 7 → ℝ) (C : ℝ) :
    let s := firstHarmonicMass u
    let ℓ := x (Fin.last 6)
    let l := α (Fin.last 6) ^ 2
    let w := spread x - (1 - ℓ) ^ 2 / 6
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let bS := ‖S₀‖
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂ν)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := P B₀
    let v := P (sphereAverage u) + (0.2 : ℝ) • b
    let m₀ := ‖sphereAverage u‖
    let M := fun i => ⟪sphereAverage u, f i⟫
    let D := fun i => ⟪B₀, f i⟫
    let μ := M (Fin.last 6)
    let B := D (Fin.last 6)
    let X := ‖b‖
    let Y := ‖v‖
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let p := 52 * bS / 6.85
    let L := 10 * l
    let V := μ + 0.2 * B
    let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let g := 20 * X ^ 2 + 280 * Y ^ 2
    let m := Real.sqrt w
    let δ₁ := 0.08 * (R + L)
    let a := g + (0.05 + 0.19 * p ^ 2) + δ₁
    let t := a / (1 - m)
    let d := 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ₁
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
    let J := 62.5 * l / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
      l * (1.7 * X + 56.5 * Y) ^ 2 / 24
    let K := l * R / (693 * 0.84) * (3.1 * X + 255 * Y) ^ 2
    let W₀ := 10 * V
    let μy := W₀ / 10 - 0.2 * B
    let hy := 0.69 * B - 3.5 * (W₀ / 10)
    let Ky := 0.45 * B + 1.5 * (W₀ / 10)
    let Uv := hy * μy + Ky * B / 14
    let Ub := (21 / 8 * hy * B + Ky * (μy + B)) / 14 - Uv / 5
    let Py := selfREPenalty ℓ w 1.644 8.5 (selfWeakMoment M) (selfWeakMoment D)
    let σ := 12 * X ^ 2 + 160 * Y ^ 2
    let H := 396203 / 5600 - 9226893 / 409600 * Real.pi
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let A := (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * bS ^ 2
    let C₀ := (0.34 + 0.544 * Real.sqrt (R * L)) * bS ^ 2
    let S := (4.138 + selfFEValue d) * X ^ 2 + 140.147 * Y ^ 2 - 0.722 * ⟪b, v⟫ - 0.065 * ‖j‖ ^ 2
    let T := l * (1.14 - 9.15 * l + 4.39 * ε - 17 * Y ^ 2 - 0.31 * R) +
      J - K - (0.60 + 0.152 * R ^ 2) * ‖j‖ ^ 2 - 0.30 * χ * X ^ 2
    let U := 62.5 * ⟪Ub • b + Uv • v, j⟫
    let Z := σ / (1 + 0.53 * σ) * (Real.sqrt 0.8 * |B| + Real.sqrt 0.83 * |W₀ / 10|) ^ 2
    let γ := 12.48 - max (40 * m - 6.72) 0
    let Ps := selfREPenalty ℓ w (γ * (1 - m)) 13.25 (selfStrongMoment M) (selfStrongMoment D)
    0 < s → s ≤ 1 → (1 - s) / s ≤ 0.044 →
    0 ≤ ℓ → ℓ ≤ 0.10 → l = s * ℓ → 0 ≤ ε → ε ≤ 0.01465 + 0.040 * ℓ →
    0 ≤ w → w ≤ 0.059 →
    (0.15 * ‖B₀‖ ^ 2 + 6.5 * m₀ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l →
    R ≤ 1 ∧ selfWRSixR B W₀ = R ∧ selfWSScale u e f α = a ∧
    0.01 ≤ d ∧ d ≤ a ∧ 0 < a ∧ 0 < t ∧ 0 < γ ∧ γ ≤ 12.48 ∧
    selfFLValue b v bS B μ m₀ l ℓ w C Ps ≤
      -H - 40 * ε ^ 2 / M₀ - 1.30 * Q * (ε / M₀) ^ 2 + A - C₀ + S + T +
        (0.005 * B ^ 2 + 17 * V ^ 2 - U - Z) + l * (0.15 + 0.57 * l + 16.5 * m₀ ^ 2) +
        t * (-C + Ps + Py) - 0.0165 * t * l := by
  intro s ℓ l w M₀ ρ₀ S₀ bS ε n B₀ P b v m₀ M D μ B X Y j p L V R g m δ₁ a t d χ J K
    W₀ μy hy Ky Uv Ub Py σ H Q A C₀ S T U Z γ Ps hs hs' hw₀ hℓ hℓ' hl he he' hw hw' h₄
  have hR : selfWRSixR B W₀ = R := fl_frame_weak B μ
  have hr : R ≤ 1 := by
    rw [← hR]
    have hb := self_wd_frame f B₀ (sphereAverage u) (p := p) (α := α (Fin.last 6)) h₄
    refine le_trans ?_ (hb.trans ?_)
    · exact le_add_of_nonneg_left (by positivity)
    exact (sub_le_self _ (by positivity)).trans
      ((min_le_left _ _).trans (sub_le_self _ (by positivity)))
  have ha : selfWSScale u e f α = a := by
    change g + (0.05 + 0.19 * p ^ 2) + 0.08 * (selfWRSixR B W₀ + L) = a
    exact congrArg (fun y => g + (0.05 + 0.19 * p ^ 2) + 0.08 * (y + L)) hR
  obtain ⟨hd, hd', h₁, ht, hγ, hγ'⟩ := self_fl_parameters
    (g := g) (R := R) (L := L) (by unfold g; positivity)
    (by unfold R; positivity) (by unfold L l; positivity) hw hw' p
  exact ⟨hr, hR, ha, hd, hd', h₁, ht, hγ, hγ',
    self_fl_bound M D b v hs hs' hw₀ hℓ hℓ' hl he he' hw hw' hr bS m₀ C Ps⟩

end HarmonicMap
