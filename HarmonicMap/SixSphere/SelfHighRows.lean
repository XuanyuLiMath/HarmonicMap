module

public import HarmonicMap.Defs.SixSphereComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# III.1.8. High even degree coefficients in rows I and II

For the first three columns of the table, retain the full (HC) multiplier at
degrees four and six. Above those degrees replace the factor `2j/(2j+7)` by
one and discard the resulting nonnegative term `87.5 L₀/νⱼ`.
-/

public section

namespace HarmonicMap

private theorem high_lambda (j : ℕ) (hj : 8 ≤ j) : 24 ≤ sphericalEigenvalue 6 j := by
  have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
  rw [sphericalEigenvalue]
  push_cast
  linarith only [hj', sq_nonneg (j : ℝ)]

private theorem high_lower (j : ℕ) (hj : 8 ≤ j) {G L J γ : ℝ}
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hγ' : γ ≤ 0.08)
    (H d X : ℝ) :
    let Λ := sphericalEigenvalue 6 j
    let Q := 0.44 + 2 * γ
    let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    H * (Λ - 24) + (0.3 + γ) * (Λ - 6) - 0.4 * G * d - L * 85 * X / 8
        - 0.4 * Λ - 2.1 + 13 / 44 * Q * (Λ - 24) ≤
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - 0.40 * d)
        + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
        - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z := by
  intro Λ Q Z
  have hΛ : 24 ≤ Λ := high_lambda j hj
  have hν : 0 < nuDegree j := by unfold nuDegree; positivity
  have hZ : 0 ≤ Z := by
    have hprod : 0 ≤ L * (36.25 + 12.5 / nuDegree j) := by positivity
    unfold Z Q
    linarith only [hΛ, hG, hJ, hprod,
      mul_nonneg (sub_nonneg.mpr hγ') (sub_nonneg.mpr hΛ)]
  have hfrac : 2 * (j : ℝ) / (2 * (j : ℝ) + 7) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h := mul_le_of_le_one_left hZ hfrac
  have hpos : 0 ≤ L * (1 / nuDegree j) := by positivity
  unfold Z at h ⊢
  rw [show 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) by ring] at h ⊢
  rw [show 100 / nuDegree j = 100 * (1 / nuDegree j) by ring]
  linarith only [h, hpos]

/-- III.1.8, (HC) in the initial spread range, with `b₄′ = 0.40`. The
last bound in each row holds at every degree at least eight. -/
theorem self_high_rows (β γ : ℝ) {H d X : ℝ} (hX : X ≤ 2.963)
    (hd : 0 ≤ d) (hd' : d ≤ 1.51) :
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let HC := fun j : ℕ =>
      let Λ := sphericalEigenvalue 6 j
      let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
        + L * (36.25 + 12.5 / nuDegree j)
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - 0.40 * d)
        + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
        - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    (β = 0.30 → γ = 0.02 → 0.3818 ≤ H →
      12 * H + 3.54 - 0.242 * d ≤ HC 4 ∧
      42 * H + 5.72 - 0.242 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.443 * sphericalEigenvalue 6 j - 21.4 ≤ HC j) ∧
    (β = 0.42 → γ = 0.08 → 1.4 * 0.3818 ≤ H →
      12 * H + 5.80 - 0.29 * d ≤ HC 4 ∧
      42 * H + 10.16 - 0.29 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.69 * sphericalEigenvalue 6 j - 27.6 ≤ HC j) := by
  intro a h₀ T₀ Q G L J HC
  have htail (hG : 0 ≤ G) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hγ' : γ ≤ 0.08)
      (j : ℕ) (hj : 8 ≤ j) :
      let Λ := sphericalEigenvalue 6 j
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) - 0.4 * G * d - L * 85 * X / 8
        - 0.4 * Λ - 2.1 + 13 / 44 * Q * (Λ - 24) ≤ HC j :=
    high_lower j hj hG hL hJ hγ' H d X
  constructor <;> rintro rfl rfl hH <;> refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | intro j hj
      apply le_trans _ (htail (by norm_num [G, T₀, h₀, a]) (by norm_num [L, a])
        (by norm_num [J, h₀, a]) (by norm_num) j hj)
      dsimp only [G, L, T₀, h₀, a, Q]
      have hΛ := high_lambda j hj
      linarith only [hX, hd', hΛ, mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hΛ)]
    | norm_num [HC, G, L, J, Q, T₀, h₀, a, sphericalEigenvalue, nuDegree]
      linarith only [hd, hX]

/-- III.1.9, the high-degree inputs for (28) and the later β = .47 row.
Use (EM2) with .40 and retain only the part of the tail that pays (26). -/
theorem self_short_high_rows (β γ : ℝ) {H d X : ℝ} (hX : X ≤ 2.6)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let HC := fun j : ℕ =>
      let Λ := sphericalEigenvalue 6 j
      let Z := 0.4 * Λ + 2.1 - 13 / 44 * Q * (Λ - 24) + 8 * G + J
        + L * (36.25 + 12.5 / nuDegree j)
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) + G * (8 - 0.40 * d)
        + J + L * (36.25 + 100 / nuDegree j - 85 * X / 8)
        - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z
    (β = 0.30 → γ = 0.02 → 0.3818 ≤ H →
      12 * H + 3.91 - 0.472 * d ≤ HC 4 ∧
      42 * H + 6.09 - 0.472 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.20 * sphericalEigenvalue 6 j ≤ HC j) ∧
    (β = 0.42 → γ = 0.08 → 0.53452 ≤ H →
      12 * H + 6.33 - 0.56 * d ≤ HC 4 ∧
      42 * H + 10.68 - 0.56 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.30 * sphericalEigenvalue 6 j ≤ HC j) ∧
    (β = 0.47 → γ = 0.08 → X ≤ 2.32 → 0.5981 ≤ H →
      12 * H + 6.91 - 0.590 * d ≤ HC 4 ∧
      42 * H + 11.1 - 0.590 * d ≤ HC 6 ∧
      ∀ j : ℕ, 8 ≤ j → 0.30 * sphericalEigenvalue 6 j ≤ HC j) := by
  intro a h₀ T₀ Q G L J HC
  have htail (hG : 0 ≤ G) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hγ' : γ ≤ 0.08)
      (j : ℕ) (hj : 8 ≤ j) :
      let Λ := sphericalEigenvalue 6 j
      H * (Λ - 24) + (0.3 + γ) * (Λ - 6) - 0.4 * G * d - L * 85 * X / 8
        - 0.4 * Λ - 2.1 + 13 / 44 * Q * (Λ - 24) ≤ HC j :=
    high_lower j hj hG hL hJ hγ' H d X
  have hbig (j : ℕ) (hj : 8 ≤ j) : 104 ≤ sphericalEigenvalue 6 j := by
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    unfold sphericalEigenvalue
    push_cast
    linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  refine ⟨?_, ?_, ?_⟩
  all_goals rintro rfl rfl
  case' refine_3 => intro hX
  all_goals intro hH; refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | intro j hj
      apply le_trans _ (htail (by norm_num [G, T₀, h₀, a]) (by norm_num [L, a])
        (by norm_num [J, h₀, a]) (by norm_num) j hj)
      dsimp only [G, L, T₀, h₀, a, Q]
      have hΛ := high_lambda j hj
      linarith only [hX, hd', hbig j hj, mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hΛ)]
    | norm_num [HC, G, L, J, Q, T₀, h₀, a, sphericalEigenvalue, nuDegree]
      linarith only [hd, hX]

end HarmonicMap
