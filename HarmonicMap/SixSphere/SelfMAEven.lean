module

public import HarmonicMap.SixSphere.SelfHighBound
public import HarmonicMap.SixSphere.SelfABAdjacent
public import HarmonicMap.SixSphere.SpreadBasic

/-!
# The even terms in the mean estimate

III.1.12, `main.tex` lines 7283–7294. Repeat comparison B with the
increased variance cost. Charge the higher degrees before applying
the adjacent estimates, retaining the degree-two contribution even
when the quadratic mass vanishes.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The coefficient of the quadratic mass in (MA) costs at most `0.14`. -/
theorem self_ma_budget {d H θ q : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.335)
    (hH : 0.6094 ≤ H) (hH' : H ≤ 0.6975) (hq : 0 ≤ q) (hθ : 0.07 * q ≤ θ * q) :
    -(0.14 * q) ≤ (7.935 - 10 * H + 1.82 * θ - 0.63 * d -
      166.5 * (0.098 * d + 0.036) / (12 * H + 3.38 - 0.83 * d)) * q := by
  have hp : 0 < 12 * H + 3.38 - 0.83 * 0.335 := by linarith only [hH]
  have h : 166.5 * (0.098 * d + 0.036) / (12 * H + 3.38 - 0.83 * d) ≤
      7.935 - 10 * H + 1.82 * 0.07 - 0.63 * 0.335 + 0.14 := by
    apply le_trans (div_le_div_of_nonneg_left (by linarith only [hd]) hp
      (by linarith only [hd']))
    rw [div_le_iff₀ hp]
    linarith only [hH', hd', mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH')]
  linarith only [hθ, mul_le_mul_of_nonneg_right h hq, mul_le_mul_of_nonneg_right hd' hq]

private theorem ma_collect {q Q U A c₄ c₆ S b d T G H X θ h : ℝ}
    (hq : 0 ≤ q) (hX : X ≤ 2.19) (hθ : 0 ≤ θ) (h4 : 10.41 < h)
    (hQ : 7.935 - 10 * H + 4.34 * θ ≤ Q) (hg : G * b = 0.265 * G + 0.63)
    (hh : c₄ + c₆ + S ≤ -G * b * d * U + T)
    (ha : -(166.5 / h * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) * q
      + c₄ + c₆ + S) ≤ A) :
    (7.935 - 10 * H + 1.82 * θ - 0.63 * d - 166.5 * (0.098 * d + 0.036) / h) * q ≤
      Q * q + (-G * 0.265 * d * U + T) + A - 0.63 * d * (q + U) := by
  have hc : 166.5 / h * (0.146 + 0.056 * (X - 2)) ≤ 2.52 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [h4])]
    linarith only [hX, h4]
  rw [mul_add, ← mul_assoc, div_mul_eq_mul_div] at ha
  linarith only [mul_le_mul_of_nonneg_right hQ hq, hh, ha, congrArg (· * d * U) hg,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hθ hq)]

private theorem ma_tail {H d X Λ t ν : ℝ} (hH : 0.6094 ≤ H) (hd : d ≤ 0.335)
    (hX : X ≤ 2.19) (hΛ : 104 ≤ Λ) (ht : t ≤ 1) (hν : 0 < ν) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let G := 0.36 + 3 * γ / 11 + β * (2.5 * (2.25 * (1 - a) ^ 2) - h₀)
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let b := 0.265 + 0.63 / G
    let Z := 0.4 * Λ + 2.1 - 13 / 44 * (0.44 + 2 * γ) * (Λ - 24) + 8 * G + J
      + L * (36.25 + 12.5 / ν)
    0.25 * Λ ≤ H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - b * d)
      + J + L * (36.25 + 100 / ν - 85 * X / 8) - t * Z := by
  intro β γ a h₀ G L J b Z
  have hν' : 0 ≤ 12.5 / ν := by positivity
  have hZ : 0 ≤ Z := by
    dsimp only [Z, G, L, J, h₀, a, β, γ]
    linarith only [hΛ, hν']
  have h := mul_le_of_le_one_left hZ ht
  dsimp only [Z, b, G, L, J, h₀, a, β, γ] at h ⊢
  rw [show 100 / ν = 8 * (12.5 / ν) by ring]
  linarith only [h, hX, hd, hΛ, hν',
    mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ Λ - 24 by linarith only [hΛ])]

/-- Row B with the variance cost corresponding to `σ = 3.5` in (MA). -/
theorem self_ma_even {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 2.19)
    (hd : spread x ≤ 0.335) {H : ℝ} (hH : 0.6094 ≤ H) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
    let D := sixHarmonics u x
    let d := spread x
    let a : ℝ := 0.58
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
    let cost := fun α : ℝ => QC α * D.q 2 + (-G * 0.265 * d * D.U + ∑' i, tail (2 * i + 4))
      + (∑' i, A (2 * i + 2) * D.N (2 * i + 2))
    (7.935 - 10 * H + 1.82 * D.θ - 0.63 * d
      - 166.5 * (0.098 * d + 0.036) / (12 * H + 3.38 - 0.83 * d)) * D.q 2 ≤
      cost 0.56 - 0.63 * d * (D.q 2 + D.U) := by
  intro β γ D d a h₀ T Q G L J Dm QC A tail cost
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨-, -, -, hθ, -⟩ := degree_coupling hu hF hs ht
  have hq : 0 ≤ D.q 2 := (even_degree_identity (x := x) hu hs ht).2.2.2.1 2
  have hG : 0 < G := by norm_num [G, T, h₀, a, β, γ]
  have hJ : 0 ≤ J := by norm_num [J, h₀, a, β]
  have hL : 0 ≤ L := by norm_num [L, a, β]
  let h₄ := 12 * H + 3.38 - 0.83 * d
  let h₆ := 42 * H + 5.01 - 0.83 * d
  have h4 : 10.41 < h₄ := by unfold h₄ d; linarith only [hH, hd]
  have h6 : 0 < h₆ := by unfold h₆ d; linarith only [hH, hd]
  have h46 : 32.5 / h₆ ≤ 1.08 := by
    rw [div_le_iff₀ h6]
    unfold h₆ d
    linarith only [hH, hd]
  have ha := self_b_adjacent hu hharm hF hs ht hX (lt_trans (by norm_num) h4) h6
  have hg : G * (0.265 + 0.63 / G) = 0.265 * G + 0.63 := by
    rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_comm G]
  have hQ : 7.935 - 10 * H + 4.34 * D.θ ≤ QC 0.56 := by
    dsimp only [QC, Dm, G, T, J, L, h₀, a, γ, β]
    linarith only [hX, hθ]
  refine ma_collect hq hX hθ h4 hQ hg ?_ ha
  refine self_high_bound hu hharm hF hs ht hG.le hJ hL (γ := γ)
    (by norm_num [γ]) (by norm_num [γ]) H (0.265 + 0.63 / G) (h₄ + 32.5 / h₆) (h₆ + 1)
    0.25 ?_ ?_ ?_
  · apply le_trans (add_le_add_right h46 h₄)
    norm_num [h₄, d, G, L, J, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    unfold d at hd0
    linarith only [hd0, hX]
  · norm_num [h₆, d, G, L, J, T, h₀, a, β, γ, sphericalEigenvalue, nuDegree]
    unfold d at hd0
    linarith only [hd0, hX]
  · intro j hj
    refine ma_tail hH hd hX ?_ ?_ ?_
    · have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
      unfold sphericalEigenvalue
      push_cast
      linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · unfold nuDegree
      positivity

end HarmonicMap
