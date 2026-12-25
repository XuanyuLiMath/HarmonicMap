module

public import HarmonicMap.SixSphere.CoreEven
public import HarmonicMap.SixSphere.StressScalar
public import HarmonicMap.SixSphere.LengthMoments
public import HarmonicMap.SixSphere.EightColumns

/-!
# The even degrees for the stress test

`main.tex` lines 2160–2268. With the numbers of the test with a diagonal correction, the terms of
degree two, four, six and at least eight pay for the mixed terms and for the costs of the mean, of
the projection and of the variance, for both weights `β = .28` and `β = .39`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The term of degree four of the core inequality. -/
theorem Core.tail_four (K : Core) (cost : ℕ → ℝ) :
    K.tail cost 4 = (12 * K.H + 9 + 8 * K.G + K.JStar + 38.75 * K.L₀) * K.D.q 4
      - (14.94 + 8 * K.G + K.JStar + 36.5625 * K.L₀) * K.D.M 4 - 5 * K.L₀ * cost 4 := by
  have h1 : sphericalEigenvalue 6 4 = 36 := by norm_num [sphericalEigenvalue]
  have h2 : nuDegree 4 = 40 := by norm_num [nuDegree]
  rw [Core.tail, Comparison.Wj, h1, h2]
  ring

/-- The term of degree six of the core inequality. -/
theorem Core.tail_six (K : Core) (cost : ℕ → ℝ) :
    K.tail cost 6 = (42 * K.H + 18 + 8 * K.G + K.JStar + (36.25 + 100 / 70) * K.L₀) * K.D.q 6
      - (23.04 + 8 * K.G + K.JStar + (36.25 + 12.5 / 70) * K.L₀) * K.D.M 6
      - 5 * K.L₀ * cost 6 := by
  have h1 : sphericalEigenvalue 6 6 = 66 := by norm_num [sphericalEigenvalue]
  have h2 : nuDegree 6 = 70 := by norm_num [nuDegree]
  rw [Core.tail, Comparison.Wj, h1, h2]
  ring

/-- The terms of degree `j ≥ 8`: a lower bound without the mass `M_j`. -/
theorem Core.tail_ge_of_eight (K : Core) (cost : ℕ → ℝ) {j : ℕ} (hj : 8 ≤ j) (hG : 0 ≤ K.G)
    (hJ : 0 ≤ K.JStar) (hL : 0 ≤ K.L₀) (hq : 0 ≤ K.D.q j) (hM : K.D.M j ≤ K.D.q j)
    (hc : cost j ≤ 17 / 8 * K.D.x 0 * K.D.q j) :
    (K.H * (sphericalEigenvalue 6 j - 24) + 0.03 * sphericalEigenvalue 6 j - 7.02
      - 85 / 8 * K.D.x 0 * K.L₀) * K.D.q j ≤ K.tail cost j := by
  have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : 104 ≤ sphericalEigenvalue 6 j := by
    rw [sphericalEigenvalue]; push_cast; nlinarith
  have hν : 0 < nuDegree j := by rw [nuDegree]; positivity
  have h1 : 0 ≤ K.L₀ * (1 / nuDegree j) := mul_nonneg hL (one_div_nonneg.mpr hν.le)
  have h2 : 0 ≤ 0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
      + 8 * K.G + K.JStar + K.L₀ * (36.25 + 12.5 * (1 / nuDegree j)) := by linarith
  have h3 := mul_le_mul_of_nonneg_left hM h2
  have h4 := mul_le_mul_of_nonneg_left hc hL
  have h5 := mul_nonneg h1 hq
  have e1 : 100 / nuDegree j = 100 * (1 / nuDegree j) := by ring
  have e2 : 12.5 / nuDegree j = 12.5 * (1 / nuDegree j) := by ring
  rw [Core.tail, Comparison.Wj, e1, e2]
  generalize 1 / nuDegree j = n at *
  linarith

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- The inputs on the masses and the contraction costs of even degree `j ≥ 4`, divided by `t`. -/
theorem even_inputs (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (∀ i : ℕ, contractionCost u (2 * i + 4) / (linkEnergy u - 6)
      ≤ 17 / 8 * x 0 * (sixHarmonics u x).q (2 * i + 4)) ∧
    contractionCost u 4 / (linkEnergy u - 6)
      ≤ (0.20 * x 0 + 5.90 * (sixHarmonics u x).θ₄) * (sixHarmonics u x).q 4 ∧
    0 ≤ (sixHarmonics u x).θ₄ ∧
    (sixHarmonics u x).M 4 ≤ 8 / 15 * (1 - (sixHarmonics u x).θ₄) * (sixHarmonics u x).q 4 ∧
    (sixHarmonics u x).M 6 ≤ 12 / 19 * (sixHarmonics u x).q 6 ∧
    (∀ j, 2 ≤ j → (sixHarmonics u x).M j ≤ (sixHarmonics u x).q j) := by
  have ht0 : 0 < linkEnergy u - 6 := by linarith
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := exterior_product_estimates hu hharm hF hs ht
  obtain ⟨-, hM, -, -, -⟩ := degree_coupling hu hF hs ht
  obtain ⟨hq, -⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hM4 := hM 4 (by norm_num)
  norm_num at hM4
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [sixHarmonics_q (by omega), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h8 i) ht0.le
  · rw [sixHarmonics_q (by norm_num), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h7 ht0.le
  · by_cases h0 : (sixHarmonics u x).q 4 = 0
    · exact (show (sixHarmonics u x).θ₄ = 0 from ite_eq_left h0).ge
    · have hp : 0 < (sixHarmonics u x).q 4 := lt_of_le_of_ne (hq 4) (Ne.symm h0)
      have h1 : (sixHarmonics u x).θ₄
          = 1 - 15 * (sixHarmonics u x).M 4 / (8 * (sixHarmonics u x).q 4) := ite_eq_right h0
      rw [h1, sub_nonneg, div_le_one (by positivity)]
      linarith
  · by_cases h0 : (sixHarmonics u x).q 4 = 0
    · rw [h0] at hM4 ⊢
      linarith
    · have h1 : (sixHarmonics u x).θ₄
          = 1 - 15 * (sixHarmonics u x).M 4 / (8 * (sixHarmonics u x).q 4) := ite_eq_right h0
      rw [h1]
      refine le_of_eq ?_
      field_simp
      ring
  · have h1 := hM 6 (by norm_num)
    norm_num at h1
    exact h1
  · refine (hM j hj).trans (mul_le_of_le_one_left (hq j) ?_)
    rw [div_le_one (by positivity)]
    linarith

/-- Degree four in real numbers: the terms with `θ₄` have the good sign. -/
theorem degree_four_ge {H G J L X θ q M c n : ℝ} (hq : 0 ≤ q) (hL : 0 ≤ L) (hθ : 0 ≤ θ)
    (hM : M ≤ 8 / 15 * (1 - θ) * q) (hc : c ≤ (0.20 * X + 5.90 * θ) * q)
    (hb : 29.5 * L ≤ 8 / 15 * (14.94 + 8 * G + J + 36.5625 * L))
    (hn : n ≤ 12 * H + 9 + 8 * G + J + 38.75 * L
      - 8 / 15 * (14.94 + 8 * G + J + 36.5625 * L) - L * X) :
    n * q ≤ (12 * H + 9 + 8 * G + J + 38.75 * L) * q
      - (14.94 + 8 * G + J + 36.5625 * L) * M - 5 * L * c := by
  have h1 := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ 14.94 + 8 * G + J + 36.5625 * L)
  have h2 := mul_le_mul_of_nonneg_left hc hL
  have h3 := mul_le_mul_of_nonneg_right hn hq
  have h4 : 0 ≤ (8 / 15 * (14.94 + 8 * G + J + 36.5625 * L) - 29.5 * L) * (θ * q) :=
    mul_nonneg (by linarith) (mul_nonneg hθ hq)
  linarith

/-- Degree six in real numbers. -/
theorem degree_six_ge {H G J L X q M c n : ℝ} (hq : 0 ≤ q) (hL : 0 ≤ L)
    (hM : M ≤ 12 / 19 * q) (hc : c ≤ 17 / 8 * X * q)
    (hb : 0 ≤ 23.04 + 8 * G + J + (36.25 + 12.5 / 70) * L)
    (hn : n ≤ 42 * H + 18 + 8 * G + J + (36.25 + 100 / 70) * L
      - 12 / 19 * (23.04 + 8 * G + J + (36.25 + 12.5 / 70) * L) - 85 / 8 * X * L) :
    n * q ≤ (42 * H + 18 + 8 * G + J + (36.25 + 100 / 70) * L) * q
      - (23.04 + 8 * G + J + (36.25 + 12.5 / 70) * L) * M - 5 * L * c := by
  have h1 := mul_le_mul_of_nonneg_left hM hb
  have h2 := mul_le_mul_of_nonneg_left hc hL
  have h3 := mul_le_mul_of_nonneg_right hn hq
  linarith

/-- `θ ≥ θ₀` when the spread is small and `q_2 ≠ 0`. -/
theorem theta_ge (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {r : ℝ} (hr : 0 ≤ r)
    (hd : spread x ≤ 6 * r ^ 2) (hq : (sixHarmonics u x).q 2 ≠ 0) :
    1 - 5 * r ≤ (sixHarmonics u x).θ := by
  have h1 := (degree_coupling hu hF hs ht).2.2.2.2 hq
  have h2 : √(spread x / 6) ≤ r := by
    rw [Real.sqrt_le_left hr]
    linarith
  linarith

/-- The two rows of numbers in the comparison of the stress test: the weight `β`, the ranges of
`G`, `H` and `d`, and the weights of the mixed terms. -/
inductive StressRow : (β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch : ℝ) → Prop
  /-- The first weight, for `d < .20`. -/
  | first {G H d : ℝ} (hG : 0.595 ≤ G) (hG' : G ≤ 0.6285) (hH : 0.3868 ≤ H) (hH' : H ≤ 0.422)
      (hd : d ≤ 0.20) : StressRow 0.28 G H d 10.45 8.7 0.65 19 4.06 0.087 0.1826 0.483
  /-- The second weight, for `d < .1176`. -/
  | second {G H d : ℝ} (hG : 0.6873 ≤ G) (hG' : G ≤ 0.7339) (hH : 0.5388 ≤ H) (hH' : H ≤ 0.583)
      (hd : d ≤ 0.1176) : StressRow 0.39 G H d 11.95 11.5 0.83 25.5 9.5 0.30 0.14 0.461

namespace StressRow

variable {β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch : ℝ}

/-- The common ranges of the two rows. -/
theorem ranges (h : StressRow β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch) :
    0 < β ∧ β ≤ 0.39 ∧ 0 ≤ G ∧ 0.3868 ≤ H ∧ 0 ≤ r₂ ∧ 0 ≤ h₄ ∧ 0 ≤ g₄ ∧ 0 ≤ h₆ ∧ 0 ≤ r₆ ∧ 0 ≤ r := by
  cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The costs of the mean, of the projection and of the variance. -/
theorem cost_le (h : StressRow β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch) (hd : 0 ≤ d) {V : ℝ}
    (hV : V ≤ 0.017 * d) : 1.12 * d + β * 0.685 + 0.078 * β + 21 * G * V ≤ ch := by
  have h1 : G * V ≤ G * (0.017 * d) := mul_le_mul_of_nonneg_left hV h.ranges.2.2.1
  cases h with
  | first hG hG' _ _ hd' =>
    have h2 : G * (0.017 * d) ≤ 0.6285 * (0.017 * d) :=
      mul_le_mul_of_nonneg_right hG' (by linarith)
    linarith
  | second hG hG' _ _ hd' =>
    have h2 : G * (0.017 * d) ≤ 0.7339 * (0.017 * d) :=
      mul_le_mul_of_nonneg_right hG' (by linarith)
    linarith

/-- Degree four of the stress test. -/
theorem four (h : StressRow β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch) {X c : ℝ} (hX : X ≤ 1.95)
    (hc : c ≤ ch) : g₄ + h₄ + c ≤ 12 * H + 9 + 8 * G + 2.346624 * β + 38.75 * (0.37632 * β)
      - 8 / 15 * (14.94 + 8 * G + 2.346624 * β + 36.5625 * (0.37632 * β)) - 0.37632 * β * X := by
  cases h
  · linarith
  · linarith

/-- Degree six of the stress test. -/
theorem six (h : StressRow β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch) {X c : ℝ} (hX : X ≤ 1.95)
    (hc : c ≤ ch) : 1 + h₆ + c ≤ 42 * H + 18 + 8 * G + 2.346624 * β
      + (36.25 + 100 / 70) * (0.37632 * β) - 12 / 19 * (23.04 + 8 * G + 2.346624 * β
        + (36.25 + 12.5 / 70) * (0.37632 * β)) - 85 / 8 * X * (0.37632 * β) := by
  cases h
  · linarith
  · linarith

/-- The degrees at least eight of the stress test. -/
theorem eight (h : StressRow β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch) {X l l' c : ℝ} (hX : X ≤ 1.95)
    (hc : c ≤ ch) (hl : 104 ≤ l) (hl' : l' ≤ l) :
    0.047 * l + r₆ + c ≤ H * (l - 24) + 0.03 * l - 7.02 - 85 / 8 * X * (0.37632 * β) ∧
      0.047 * l + 0.047 * l' + c
        ≤ H * (l - 24) + 0.03 * l - 7.02 - 85 / 8 * X * (0.37632 * β) := by
  cases h with
  | first _ _ hH _ _ =>
    have h1 : 0.3868 * (l - 24) ≤ H * (l - 24) := mul_le_mul_of_nonneg_right hH (by linarith)
    constructor
    · linarith
    · linarith
  | second _ _ hH _ _ =>
    have h1 : 0.5388 * (l - 24) ≤ H * (l - 24) := mul_le_mul_of_nonneg_right hH (by linarith)
    constructor
    · linarith
    · linarith

/-- Degree two of the stress test (`main.tex` lines 2160–2185). -/
theorem two (h : StressRow β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch) {X θ : ℝ} (hX : X ≤ 1.95)
    (hθ₀ : θ₀ ≤ θ) :
    r₂ * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ)
      ≤ 2.4 - 10 * H + 8 * G + 2.346624 * β
          + 0.37632 * β * (36.25 + 100 / 18 - 5 * X / 3)
        - 4 / 11 * (1 - θ) * (9 + 8 * G + 2.346624 * β + 0.37632 * β * (36.25 + 12.5 / 18))
        - (1.2 * G + 4 * (2.346624 * β) / 9 - 5 * (0.37632 * β) / 9
          + 14 / 9 * (7.58976 * β - 3 * β)) * θ
        - (1.12 * d + 0.685 * β + 0.078 * β) - 0.048 * β := by
  cases h with
  | first hG _ _ hH hd =>
    have h1 : 0 ≤ (G - 0.595) * θ := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1.95 - X) * θ := mul_nonneg (by linarith) (by linarith)
    linarith
  | second hG _ _ hH hd =>
    have h1 : 0 ≤ (G - 0.6873) * θ := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1.95 - X) * θ := mul_nonneg (by linarith) (by linarith)
    linarith

/-- The coefficients of the mixed terms of the stress test, with `cA = 16 G + 52.5 L₀ + 2 J_*`. -/
theorem mixed (h : StressRow β G H d r₂ h₄ g₄ h₆ r₆ θ₀ r ch) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : X ≤ 1.95) :
    (-2.16 - 16 * G - 52.5 * (0.37632 * β) - 2 * (2.346624 * β)) ^ 2 ≤ 4 * r₂ * h₄ ∧
    ((2.52 - 16 * G - 52.5 * (0.37632 * β) - 2 * (2.346624 * β)) * (X / 4)) ^ 2
      ≤ 4 * g₄ * h₆ ∧
    ((8.64 - 16 * G - 52.5 * (0.37632 * β) - 2 * (2.346624 * β)) * (X / 4)) ^ 2
      ≤ 4 * 1 * r₆ ∧
    16.2 ≤ 16 * G + 52.5 * (0.37632 * β) + 2 * (2.346624 * β) ∧
    16 * G + 52.5 * (0.37632 * β) + 2 * (2.346624 * β) ≤ 21.28 := by
  -- the square of a product with `X / 4 ≤ .4875`
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ((-a) * (X / 4)) ^ 2 ≤ (b * 0.4875) ^ 2 := by
    intro a b ha hab
    have h1 : a * (X / 4) ≤ b * 0.4875 :=
      mul_le_mul hab (by linarith) (by linarith) (ha.trans hab)
    have h2 : 0 ≤ a * (X / 4) := mul_nonneg ha (by linarith)
    calc ((-a) * (X / 4)) ^ 2 = (a * (X / 4)) ^ 2 := by ring
      _ ≤ (b * 0.4875) ^ 2 := pow_le_pow_left₀ h2 h1 2
  cases h with
  | first hG0 hG _ _ _ =>
    refine ⟨?_, ?_, ?_, by linarith, by linarith⟩
    · have h1 : (2.16 + 16 * G + 52.5 * (0.37632 * 0.28) + 2 * (2.346624 * 0.28)) ^ 2
          ≤ 19.06209 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (19.06209 : ℝ) ^ 2 ≤ 4 * 10.45 * 8.7 := by norm_num
      linarith
    · have h1 := key (a := 16 * G + 52.5 * (0.37632 * 0.28) + 2 * (2.346624 * 0.28) - 2.52)
        (b := 14.3821) (by linarith) (by linarith)
      have h2 : (14.3821 * 0.4875 : ℝ) ^ 2 ≤ 4 * 0.65 * 19 := by norm_num
      have h3 : 2.52 - 16 * G - 52.5 * (0.37632 * 0.28) - 2 * (2.346624 * 0.28)
          = -(16 * G + 52.5 * (0.37632 * 0.28) + 2 * (2.346624 * 0.28) - 2.52) := by ring
      rw [h3]; exact h1.trans h2
    · have h1 := key (a := 16 * G + 52.5 * (0.37632 * 0.28) + 2 * (2.346624 * 0.28) - 8.64)
        (b := 8.2621) (by linarith) (by linarith)
      have h2 : (8.2621 * 0.4875 : ℝ) ^ 2 ≤ 4 * 1 * 4.06 := by norm_num
      have h3 : 8.64 - 16 * G - 52.5 * (0.37632 * 0.28) - 2 * (2.346624 * 0.28)
          = -(16 * G + 52.5 * (0.37632 * 0.28) + 2 * (2.346624 * 0.28) - 8.64) := by ring
      rw [h3]; exact h1.trans h2
  | second hG0 hG _ _ _ =>
    refine ⟨?_, ?_, ?_, by linarith, by linarith⟩
    · have h1 : (2.16 + 16 * G + 52.5 * (0.37632 * 0.39) + 2 * (2.346624 * 0.39)) ^ 2
          ≤ 23.43793 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (23.43793 : ℝ) ^ 2 ≤ 4 * 11.95 * 11.5 := by norm_num
      linarith
    · have h1 := key (a := 16 * G + 52.5 * (0.37632 * 0.39) + 2 * (2.346624 * 0.39) - 2.52)
        (b := 18.758) (by linarith) (by linarith)
      have h2 : (18.758 * 0.4875 : ℝ) ^ 2 ≤ 4 * 0.83 * 25.5 := by norm_num
      have h3 : 2.52 - 16 * G - 52.5 * (0.37632 * 0.39) - 2 * (2.346624 * 0.39)
          = -(16 * G + 52.5 * (0.37632 * 0.39) + 2 * (2.346624 * 0.39) - 2.52) := by ring
      rw [h3]; exact h1.trans h2
    · have h1 := key (a := 16 * G + 52.5 * (0.37632 * 0.39) + 2 * (2.346624 * 0.39) - 8.64)
        (b := 12.638) (by linarith) (by linarith)
      have h2 : (12.638 * 0.4875 : ℝ) ^ 2 ≤ 4 * 1 * 9.5 := by norm_num
      have h3 : 8.64 - 16 * G - 52.5 * (0.37632 * 0.39) - 2 * (2.346624 * 0.39)
          = -(16 * G + 52.5 * (0.37632 * 0.39) + 2 * (2.346624 * 0.39) - 8.64) := by ring
      rw [h3]; exact h1.trans h2

end StressRow

/-- The stress core falls into one of the two rows. -/
theorem exists_stressRow (hu : IsSmoothLink 6 k u) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) {β : ℝ}
    (hβ : β = 0.28 ∨ β = 0.39 ∧ spread x < 0.1176) :
    ∃ r₂ h₄ g₄ h₆ r₆ θ₀ r ch, StressRow β (stressCore β (sixHarmonics u x)).G
      (stressCore β (sixHarmonics u x)).H (spread x) r₂ h₄ g₄ h₆ r₆ θ₀ r ch := by
  have hd : spread x < 0.20 := h13.spread_lt
  have hgap : 8 * (1 - (sixHarmonics u x).B - (sixHarmonics u x).s)
      ≤ (sixHarmonics u x).t + 6 * (sixHarmonics u x).B := by
    have h := (energy_splitting hu).2.1
    change 8 * (1 - ‖sphereAverage u‖ ^ 2 - firstHarmonicMass u)
      ≤ (linkEnergy u - 6) + 6 * ‖sphereAverage u‖ ^ 2
    linarith
  obtain ⟨g1, g2⟩ := stress_G_H_bounds (D := sixHarmonics u x) h1 h13 hgap
  rcases hβ with rfl | ⟨rfl, h3⟩
  · exact ⟨_, _, _, _, _, _, _, _, .first g1.1 g1.2.1 g1.2.2.1 g1.2.2.2 hd.le⟩
  · obtain ⟨g3, g4, g5, g6⟩ := g2 h3.le
    exact ⟨_, _, _, _, _, _, _, _, .second g3 g4 g5 g6 h3.le⟩

/-- `Q_2` and the coefficients `A_j` for the stress core. -/
theorem stressCore_costs (β : ℝ) (D : SixHarmonics) :
    (stressCore β D).Q₂ = 2.4 - 10 * (stressCore β D).H + 8 * (stressCore β D).G + 2.346624 * β
      + 0.37632 * β * (36.25 + 100 / 18 - 5 * D.x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 8 * (stressCore β D).G + 2.346624 * β
        + 0.37632 * β * (36.25 + 12.5 / 18))
      - (1.2 * (stressCore β D).G + 4 * (2.346624 * β) / 9 - 5 * (0.37632 * β) / 9
        + 14 / 9 * (7.58976 * β - 3 * β)) * D.θ ∧
    ∀ j, (stressCore β D).A j = 0.18 * (cDegree j - 22) - 16 * (stressCore β D).G
      - 52.5 * (0.37632 * β) - 2 * (2.346624 * β) := by
  obtain ⟨-, -, hL, hJ, -, -, -, hDm, -⟩ := stressCore_fields β D
  have eDm' : (stressCore β D).P.Dm' = 3 * β := rfl
  have hν2 : nuDegree 2 = 18 := by norm_num [nuDegree]
  constructor
  · rw [Core.Q₂, hL, hJ, hDm, eDm', Comparison.Wj, hν2]
    rfl
  · intro j
    rw [Core.A, hL, hJ]

/-- The terms of degree at least four of the stress test pay for `c` and for the mixed terms. -/
theorem stress_tails (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hX : x 0 ≤ 1.95) {β r₂ h₄ g₄ h₆ r₆ θ₀ r ch c : ℝ}
    (h : StressRow β (stressCore β (sixHarmonics u x)).G (stressCore β (sixHarmonics u x)).H
      (spread x) r₂ h₄ g₄ h₆ r₆ θ₀ r ch) (hc : c ≤ ch) :
    (g₄ + h₄ + c) * (sixHarmonics u x).q 4 ≤ (stressCore β (sixHarmonics u x)).tail
        (fun j => contractionCost u j / (linkEnergy u - 6)) 4 ∧
      (1 + h₆ + c) * (sixHarmonics u x).q 6 ≤ (stressCore β (sixHarmonics u x)).tail
        (fun j => contractionCost u j / (linkEnergy u - 6)) 6 ∧
      ∀ (i : ℕ) (l' : ℝ), l' ≤ sphericalEigenvalue 6 (2 * i + 8) →
        (0.047 * sphericalEigenvalue 6 (2 * i + 8) + r₆ + c) * (sixHarmonics u x).q (2 * i + 8)
          ≤ (stressCore β (sixHarmonics u x)).tail
            (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 8) ∧
        (0.047 * sphericalEigenvalue 6 (2 * i + 8) + 0.047 * l' + c)
            * (sixHarmonics u x).q (2 * i + 8)
          ≤ (stressCore β (sixHarmonics u x)).tail
            (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 8) := by
  obtain ⟨hq, -⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := even_inputs hu hharm hF hs ht
  obtain ⟨-, -, hL, hJ, -⟩ := stressCore_fields β (sixHarmonics u x)
  obtain ⟨b1, b2, b3, -⟩ := h.ranges
  refine ⟨?_, ?_, fun i l' hl' => ?_⟩
  · rw [Core.tail_four, hL, hJ]
    exact degree_four_ge (X := x 0) (hq 4) (by linarith) c3 c4 c2 (by linarith) (h.four hX hc)
  · rw [Core.tail_six, hL, hJ]
    exact degree_six_ge (X := x 0) (hq 6) (by linarith) c5 (c1 1) (by linarith) (h.six hX hc)
  · have hl : 104 ≤ sphericalEigenvalue 6 (2 * i + 8) := by
      rw [sphericalEigenvalue]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have h2 := (stressCore β (sixHarmonics u x)).tail_ge_of_eight
      (fun j => contractionCost u j / (linkEnergy u - 6)) (j := 2 * i + 8) (by omega) b3
      (by rw [hJ]; linarith) (by rw [hL]; linarith) (hq _) (c6 _ (by omega)) (c1 (i + 2))
    rw [hL] at h2
    obtain ⟨h3, h4⟩ := h.eight hX hc hl hl'
    exact ⟨(mul_le_mul_of_nonneg_right h3 (hq _)).trans h2,
      (mul_le_mul_of_nonneg_right h4 (hq _)).trans h2⟩

/-- `|A_j| ≤ .19 λ_j` for the even degrees `j ≥ 8`. -/
theorem abs_mixed_le {S A : ℝ} {i : ℕ} (hS : 16.2 ≤ S) (hS' : S ≤ 21.28)
    (hA : A = 0.18 * (cDegree (2 * i + 8) - 22) - S) :
    |A| ≤ 0.19 * sphericalEigenvalue 6 (2 * i + 8) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [hA, cDegree, sphericalEigenvalue, abs_le]
  push_cast
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (2 * (i : ℝ) + 8 - 15.5)]

/-- **The even degrees of the stress test**: with the mixed terms and all costs they are
nonnegative. -/
theorem stress_even_nonneg (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (h1 : (sixScalars u x).InitialBounds) (h13 : (sixScalars u x).ReducedBounds) {β : ℝ}
    (hβ : β = 0.28 ∨ β = 0.39 ∧ spread x < 0.1176) :
    0 ≤ ((stressCore β (sixHarmonics u x)).Q₂ - ((stressCore β (sixHarmonics u x)).P.Vc
          + β * (stressCore β (sixHarmonics u x)).P.cE + (stressCore β (sixHarmonics u x)).P.CZ)
          - 0.048 * β) * (sixHarmonics u x).q 2
      - ((stressCore β (sixHarmonics u x)).P.Vc
          + β * (stressCore β (sixHarmonics u x)).P.cE + (stressCore β (sixHarmonics u x)).P.CZ
          + 21 * (stressCore β (sixHarmonics u x)).G * lengthVariance x 1) * (sixHarmonics u x).U
      + (∑' i : ℕ, (stressCore β (sixHarmonics u x)).tail
          (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4))
      + ∑' i : ℕ, (stressCore β (sixHarmonics u x)).A (2 * i + 2)
          * (sixHarmonics u x).N (2 * i + 2) := by
  have hs : 0 < firstHarmonicMass u := lt_trans (by norm_num) h1.s_gt
  have ht0 : 0 < linkEnergy u - 6 := h1.t_pos
  have ht : 6 < linkEnergy u := by linarith
  have hx : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hX : x 0 ≤ 1.95 := (show x 0 < 1.95 from h13.X_lt).le
  have hd : spread x < 0.20 := h13.spread_lt
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hV : lengthVariance x 1 ≤ 0.017 * spread x :=
    (lengthVariance_le hx h1.sum_x (fun i => (hF.antitone (Fin.zero_le i)).trans
      (hX.trans (by norm_num))) (by linarith)).2.1 1 (by norm_num) le_rfl hd.le
  obtain ⟨r₂, h₄, g₄, h₆, r₆, θ₀, r, ch, h⟩ := exists_stressRow hu h1 h13 hβ
  obtain ⟨-, -, -, -, b1, b2, b3, b4, b5, b6⟩ := h.ranges
  obtain ⟨m1, m2, m3, m4, m5⟩ := h.mixed (hx 0) hX
  obtain ⟨eQ, eA⟩ := stressCore_costs β (sixHarmonics u x)
  have hcost := h.cost_le hd0 hV
  obtain ⟨t4, t6, t8⟩ := stress_tails hu hharm hF hs ht hX h hcost
  have hc2 : cDegree 2 = 10 := by norm_num [cDegree]
  have hc4 : cDegree 4 = 36 := by norm_num [cDegree]
  have hc6 : cDegree 6 = 70 := by norm_num [cDegree]
  refine core_even_nonneg hu hharm hF hs ht (K := stressCore β (sixHarmonics u x)) rfl
    (g₆ := 1) (κ := 0.047) b1 b2 b3 b4 zero_le_one b5 (by norm_num) (fun h0 => ?_) t4 t6
    (t8 0 0 (by norm_num [sphericalEigenvalue])).1 (fun i => (t8 (i + 1) _ ?_).2) ?_ ?_ ?_
    (fun i => ?_)
  · have hθ : θ₀ ≤ (sixHarmonics u x).θ := by
      cases h
      · have := theta_ge hu hF hs ht (r := 0.1826) (by norm_num) (by linarith) h0
        linarith
      · have := theta_ge hu hF hs ht (r := 0.14) (by norm_num) (by linarith) h0
        linarith
    have eV : (stressCore β (sixHarmonics u x)).P.Vc = 1.12 * spread x := rfl
    have eE : (stressCore β (sixHarmonics u x)).P.cE = 0.685 := rfl
    have eZ : (stressCore β (sixHarmonics u x)).P.CZ = 0.078 * β := rfl
    have eX : (sixHarmonics u x).x 0 = x 0 := rfl
    rw [eQ, eV, eE, eZ, eX]
    exact (h.two hX hθ).trans (le_of_eq (by ring))
  · rw [sphericalEigenvalue, sphericalEigenvalue]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  · rw [eA, hc2]
    refine (le_of_eq ?_).trans m1
    ring
  · rw [eA, hc4]
    refine (le_of_eq ?_).trans m2
    ring
  · rw [eA, hc6]
    refine (le_of_eq ?_).trans m3
    ring
  · have h2 := abs_mixed_le (A := (stressCore β (sixHarmonics u x)).A (2 * i + 8)) (i := i) m4 m5
      (by rw [eA]; ring)
    have h3 : 0 ≤ sphericalEigenvalue 6 (2 * i + 8) := by
      rw [sphericalEigenvalue]; push_cast
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have h4 := mul_le_mul h2 (by linarith : x 0 / 4 ≤ 0.4875) (by linarith [hx 0])
      (mul_nonneg (by norm_num) h3)
    linarith

end HarmonicMap
