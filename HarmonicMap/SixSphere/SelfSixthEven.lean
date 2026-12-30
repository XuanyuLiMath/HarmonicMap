module

public import HarmonicMap.SixSphere.SelfHighBound
public import HarmonicMap.SixSphere.SelfHighRows
public import HarmonicMap.SixSphere.SelfSixthAdjacent
public import HarmonicMap.SixSphere.SelfSixthPayments
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# Even-degree comparison on the smaller axis range

III.1.9, `main.tex` lines 6776–6797. Use the extra room from X ≤ 2.19
to cover the variance cost on the entire higher-degree tail.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem sixth_payment {B q P Q U A c₄ c₆ S b d T G : ℝ}
    (hq : 0 ≤ q) (hp : P - Q + 0.471 * d ≤ B) (hg : G * b = 0.40 * G + 0.471)
    (hh : c₄ + c₆ + S ≤ -G * b * d * U + T) (ha : -(P * q + c₄ + c₆ + S) ≤ A) :
    -(B * q) ≤ Q * q + (-G * 0.40 * d * U + T) + A - 0.471 * d * (q + U) := by
  linarith only [mul_le_mul_of_nonneg_right hp hq, hh, ha, congrArg (· * d * U) hg]

private theorem sixth_high {H d X : ℝ} (hX : X ≤ 2.19) (hd : 0 ≤ d)
    (hd' : d ≤ 0.47) (hH : 0.3818 ≤ H) :
    let β : ℝ := 0.30
    let γ : ℝ := 0.02
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let b := 0.40 + 0.471 / G
    let HC := fun j : ℕ =>
      let Λ := sphericalEigenvalue 6 j
      let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
        + L * (36.25 + 12.5 / nuDegree j)
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - b * d)
        + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
        - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    12 * H + 4.319 - 0.943 * d ≤ HC 4 ∧
      42 * H + 6.49 - 0.943 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.20 * sphericalEigenvalue 6 j ≤ HC j := by
  intro β γ a h₀ T Q G L J b HC
  let HC₀ := fun j : ℕ =>
    let Λ := sphericalEigenvalue 6 j
    let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - 0.40 * d)
      + J + L * (36.25 + 100 / nuDegree j - 85 * 2.6 / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
  have hG : 0 < G := by norm_num [G, β, γ, a, h₀, T]
  have hg : G * b = 0.40 * G + 0.471 := by
    unfold b
    rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_comm G]
  have hl : 0.409 ≤ L * (85 * 2.6 / 8 - 85 * X / 8) := by
    dsimp only [L, β, a]
    linarith only [hX]
  have hh (j : ℕ) : HC₀ j + 0.409 - 0.471 * d ≤ HC j := by
    dsimp only [HC₀, HC]
    linarith only [hl, congrArg (· * d) hg]
  obtain ⟨h4, h6, h8⟩ := (self_short_high_rows 0.30 0.02 (H := H) (le_refl 2.6)
    hd (hd'.trans (by norm_num))).1 rfl rfl hH
  refine ⟨le_trans ?_ (hh 4), le_trans ?_ (hh 6), fun j hj => le_trans ?_ (hh j)⟩
  · change _ ≤ HC₀ 4 at h4
    linarith only [h4]
  · change _ ≤ HC₀ 6 at h6
    linarith only [h6]
  · have h : 0.20 * sphericalEigenvalue 6 j ≤ HC₀ j := h8 j hj
    linarith only [h, hd']

/-- The even tail and quadratic part with the full variance cost subtracted. -/
theorem self_sixth_even {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    (hd : spread x ≤ 0.47) {H : ℝ} (hH : 0.3818 + 0.03356 * spread x ≤ H) :
    let β : ℝ := 0.30
    let γ : ℝ := 0.02
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * D.θ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    let cost := fun α : ℝ => QC α * D.q 2 + (-G * 0.40 * d * D.U + ∑' i, tail (2 * i + 4))
      + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
    let B := max (10 * H - 5.65 + 101.5 * (0.098 * d + 0.036) /
      (12 * H + 3.50 - 0.95 * d) + 0.471 * d) 0
    (-(B * D.q 2)) ≤ cost 0.55 - 0.471 * d * (D.q 2 + D.U) := by
  intro β γ D d a h₀ T Q G L J Dm QC A tail cost B
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨-, -, -, hθ, -⟩ := degree_coupling hu hF hs ht
  have hq : 0 ≤ D.q 2 := (even_degree_identity (x := x) hu hs ht).2.2.2.1 2
  have hG : 0 < G := by norm_num [G, T, h₀, a, β, γ]
  have hJ : 0 ≤ J := by norm_num [J, h₀, a, β]
  have hL : 0 ≤ L := by norm_num [L, a, β]
  obtain ⟨h4, h6, h46, h2⟩ := self_sixth_payments hX hd0 hd hθ hH
  obtain ⟨hc4, hc6, hc8⟩ := sixth_high hX hd0 hd
    (le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hd0)) hH)
  have ha := self_sixth_adjacent hu hharm hF hs ht hX h4 h6
  have hh := self_high_bound hu hharm hF hs ht hG.le hJ hL (γ := γ)
    (by norm_num [γ]) (by norm_num [γ]) H (0.40 + 0.471 / G) _ _ 0.20
    (h46.trans hc4) (le_trans (sub_add_cancel _ (1 : ℝ)).le hc6) hc8
  have hg : G * (0.40 + 0.471 / G) = 0.40 * G + 0.471 := by
    rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_comm G]
  exact sixth_payment hq h2 hg hh ha

end HarmonicMap
