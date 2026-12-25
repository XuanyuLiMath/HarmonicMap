module

public import HarmonicMap.Defs.ComparisonCore

/-!
# Scalar identities and inequalities for the comparison (E.12)

`main.tex` lines 1404–1595. Identities (E.GD)–(E.11) between the coefficients of a test, and the
elementary inequalities used to collect the terms. All statements are about real numbers.
-/

@[expose] public section

namespace HarmonicMap

namespace TestCoeffs

variable (T : TestCoeffs)

/-- `1 + w - τ z = D_p / (D_c s)`. -/
theorem reciprocal_eq {s t : ℝ} (hs : 0 < s) (hr : 2 ≤ T.r) :
    1 + (1 - s) / s - T.τ * (t / s) = T.Dp t / (T.Dc * s) := by
  have hD : T.Dc ≠ 0 := by
    have : 0 < T.Dc := by rw [Dc]; linarith
    exact this.ne'
  rw [τ, Dp]
  field_simp
  ring

/-- The square of the multiple of `P` (`main.tex` lines 1424–1431). -/
theorem square_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 2 ≤ T.r) (hab : T.a + T.b = 1)
    (hD : T.Dp t ≠ 0) :
    T.C₁ ^ 2 * s / (T.Dp t * t) - (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) / t
      = T.α / (1 + (1 - s) / s - T.τ * (t / s)) - T.Ds / (t / s)
        - (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) * ((1 - s) / s / (t / s)) := by
  have hDc : T.Dc ≠ 0 := by
    have : 0 < T.Dc := by rw [Dc]; linarith
    exact this.ne'
  rw [T.reciprocal_eq hs hr]
  have h1 : (T.C₁ ^ 2 + T.Ds * T.Dc) = (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) * T.Dc := by
    rw [Ds, div_mul_cancel₀ _ hDc, C₁, Dc, show T.b = 1 - T.a by linarith]
    ring
  have h2 : T.Dp t = T.Dc - (4 + (T.r - 6)) * t := rfl
  have h3 : T.α / (T.Dp t / (T.Dc * s))
      = (4 + (T.r - 6)) * T.C₁ ^ 2 * s / (T.Dc * T.Dp t) := by
    rw [α]
    field_simp
  rw [h3]
  have h4 : T.C₁ ^ 2 * s / (T.Dp t * t) - (4 + (T.r - 6)) * T.C₁ ^ 2 * s / (T.Dc * T.Dp t)
      = T.C₁ ^ 2 * s / (T.Dc * t) := by
    have h5 : (4 + (T.r - 6)) * t = T.Dc - T.Dp t := by rw [h2]; ring
    have h6 : T.C₁ ^ 2 * s / (T.Dp t * t) - (4 + (T.r - 6)) * T.C₁ ^ 2 * s / (T.Dc * T.Dp t)
        = T.C₁ ^ 2 * s * (T.Dc - (4 + (T.r - 6)) * t) / (T.Dc * T.Dp t * t) := by
      field_simp
    rw [h6, h5]
    field_simp
    ring
  have h7 : T.C₁ ^ 2 * s / (T.Dc * t)
      = (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) * s / t - T.Ds * s / t := by
    rw [eq_sub_iff_add_eq, div_add_div _ _ (by positivity) ht.ne', div_eq_div_iff (by positivity)
      ht.ne']
    linear_combination s * t ^ 2 * h1
  have h8 : T.Ds / (t / s) = T.Ds * s / t := by field_simp
  have h9 : (1 - s) / s / (t / s) = (1 - s) / t := by field_simp
  rw [h8, h9]
  have h10 : (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) * ((1 - s) / t)
      = (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) / t
        - (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) * s / t := by ring
  rw [h10]
  linarith

/-- (E.GD) (`main.tex` lines 1433–1470): the trace of the linear part after both identities (E.D)
are inserted. `U`, `Λ`, `p`, `R` and `J` are the transposition excess, the current loss, the
exterior mass, the current defect and the exterior defect. -/
theorem trace_linear_eq {s t d kE U Λ p R J : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 2 ≤ T.r)
    (hab : T.a + T.b = 1) (hD : T.Dp t ≠ 0)
    (hR : R = t + 6 * (1 - s) ^ 2 + 21 / 4 * (s ^ 2 * d) + 75 / 2 * s * (1 - s) - 25 / 4 * p
      - 3 * Λ - 25 / 4 * U)
    (hΛ : Λ = s * t * kE - s * t + J) :
    -(T.a ^ 2 * (12.25 + 0.25 * (T.r - 1)) + T.a ^ 2 * (T.r - 1) * (U + Λ - 5.25 * p) / s
        + 4.5 * T.a * T.b * (6 - Λ / s) + 2.25 * T.b ^ 2 * (t + 6 + 2.5 * (t * kE))) / t
        + T.C₁ ^ 2 * s / (T.Dp t * t)
      = T.α / (1 + (1 - s) / s - T.τ * (t / s)) - T.Ds / (t / s)
        - T.L * ((1 - s) / s / (t / s)) - 3.5 * T.b₂
        - T.T₀ * (d / (t / s) * (1 + (1 - s) / s) - (1 + d / (t / s) / s - kE))
        - T.A' * (0.8 * (1 + (1 - s) / s + 6 * (t / s) * ((1 - s) / s / (t / s)) ^ 2)
          + 4.2 * (d / (t / s)))
        + (T.A' * (31.25 * p + 0.8 * R) + T.h₀ * J) / (s * t) := by
  have h1 := T.square_eq hs ht hr hab hD
  have hU : U = 4 / 25 * (t + 6 * (1 - s) ^ 2 + 21 / 4 * (s ^ 2 * d) + 75 / 2 * s * (1 - s)
      - 25 / 4 * p - 3 * Λ - R) := by linarith
  have h2 : T.α / (1 + (1 - s) / s - T.τ * (t / s)) - T.Ds / (t / s)
      = T.C₁ ^ 2 * s / (T.Dp t * t) - (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) / t
        + (13.5 + 0.25 * (T.r - 6) * T.a ^ 2) * ((1 - s) / s / (t / s)) := by linarith
  rw [h2]
  generalize T.C₁ ^ 2 * s / (T.Dp t * t) = Z
  rw [hU, hΛ, L, T₀, h₀, b₂, A', show T.b = 1 - T.a by linarith]
  field_simp
  ring

/-- The collection of terms in (E.11): `x = w / z` and `d = m z`. -/
theorem collect_eq {z m x kδ ρ₀ ρ₁ q e : ℝ} :
    T.α * q - T.Ds / z - T.L * x - 3.5 * T.b₂ - T.T₀ * (m * (1 + z * x) - kδ)
        - T.A' * (0.8 * (1 + z * x + 6 * z * x ^ 2) + 4.2 * m) + e
      = (T.α * ρ₀ - T.Ds / z - T.L / 18 - 3.5 * T.b₂ - 0.8 * T.A' * (1 + 2 * z / 27))
        - (4.2 * T.A' + T.T₀ * (1 + z / 18)) * m
        + ((T.L + 0.8 * T.A' * z + 4.8 * T.A' * (z * x + z / 18) + T.T₀ * (m * z)) / 18
          + T.α * ρ₁) * (1 - 18 * x)
        + T.T₀ * kδ + e + T.α * (q - ρ₀ - ρ₁ * (1 - 18 * x)) := by
  ring

/-- The mean and the square in the coefficient of `P` (`main.tex` lines 1472–1500), from
`∫ (u · ū)² ≤ s F + (1 - s) B`. -/
theorem mean_square_ge {s t B c D F Y j jZ : ℝ} (hs : 0 < s) (ht : 0 < t) (hD : D ≠ 0)
    (hr : 1 ≤ T.r) (hY : Y ≤ s * F + (1 - s) * B) :
    B * (2 * c * (T.Pc * T.C₁ / D) - 6.25 * c ^ 2 * (1 + T.r * ((1 - s) / s))
          + T.Pc ^ 2 * c ^ 2 * (t / s) * (B / t) / D)
        - T.Yc * c ^ 2 * F - 2 * c * T.Yc * (T.a * j + jZ)
      ≤ (T.C₁ * s + T.Pc * c * B) ^ 2 / (D * s) - T.C₁ ^ 2 * s / D
        - c ^ 2 / s * (6.25 * (B + (T.r - 1) * Y))
        - 2 * c * (6.25 * ((T.r - 1) * (T.a * j + jZ))) := by
  have h1 : (T.C₁ * s + T.Pc * c * B) ^ 2 / (D * s) - T.C₁ ^ 2 * s / D
      = B * (2 * c * (T.Pc * T.C₁ / D) + T.Pc ^ 2 * c ^ 2 * (t / s) * (B / t) / D) := by
    field_simp
    ring
  have h2 : 0 ≤ c ^ 2 / s * (6.25 * ((T.r - 1) * (s * F + (1 - s) * B - Y))) :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num)
      (mul_nonneg (by linarith) (by linarith)))
  have h3 : c ^ 2 / s * (6.25 * ((T.r - 1) * (s * F + (1 - s) * B - Y)))
      = 6.25 * (T.r - 1) * c ^ 2 * F + c ^ 2 / s * (6.25 * ((T.r - 1) * ((1 - s) * B - Y))) := by
    field_simp
    ring
  have h4 : c ^ 2 / s * (6.25 * (B + (T.r - 1) * Y))
      = 6.25 * c ^ 2 * (1 + T.r * ((1 - s) / s)) * B
        - c ^ 2 / s * (6.25 * ((T.r - 1) * ((1 - s) * B - Y))) := by
    field_simp
    ring
  rw [h1, h4, Yc]
  linarith

end TestCoeffs

/-- The tangent line of the reciprocal at `u₀` (`main.tex` lines 1455–1466). -/
theorem reciprocal_ge_tangent {u₀ z w τ : ℝ} (hu1 : u₀ < 1) (hz : 0 < z)
    (hD : 0 < 1 + w - τ * z) :
    (1 - 2 * u₀ + (τ - 1 / 18) * z) / (1 - u₀) ^ 2
        + z / (18 * (1 - u₀) ^ 2) * (1 - 18 * (w / z)) ≤ 1 / (1 + w - τ * z) := by
  have h1 : 0 < 1 - u₀ := by linarith
  have h2 : (1 - 2 * u₀ + (τ - 1 / 18) * z) / (1 - u₀) ^ 2
      + z / (18 * (1 - u₀) ^ 2) * (1 - 18 * (w / z))
      = (1 - 2 * u₀ + (τ * z - w)) / (1 - u₀) ^ 2 := by
    field_simp
    ring
  rw [h2, div_le_div_iff₀ (by positivity) hD]
  linarith [sq_nonneg (τ * z - w - u₀)]

/-- The exact value of the reciprocal as a function of `1 - 18 w / z`. -/
theorem reciprocal_eq_exact {z w τ : ℝ} (hz : 0 < z) (hD : 0 < 1 + w - τ * z)
    (h1 : 0 < 1 - (τ - 1 / 18) * z) :
    1 / (1 - (τ - 1 / 18) * z)
        + 1 / (1 + w - τ * z) * z / (18 * (1 - (τ - 1 / 18) * z)) * (1 - 18 * (w / z))
      = 1 / (1 + w - τ * z) := by
  have h2 : 1 / (1 + w - τ * z) * z / (18 * (1 - (τ - 1 / 18) * z)) * (1 - 18 * (w / z))
      = (z / 18 - w) / ((1 + w - τ * z) * (1 - (τ - 1 / 18) * z)) := by
    field_simp
  rw [h2, div_add_div _ _ h1.ne' (by positivity), div_eq_div_iff (by positivity) hD.ne']
  ring

/-- Splitting four series over the even degrees after the degrees zero and two. -/
theorem tsum_split_degrees {f₁ f₂ f₃ f₄ g a : ℕ → ℝ} (h₁ : Summable f₁) (h₂ : Summable f₂)
    (h₃ : Summable f₃) (h₄ : Summable f₄) (ha : Summable a) {c₂ c₃ c₄ : ℝ}
    (h : ∀ i, f₁ i + c₂ * f₂ i + c₃ * f₃ i + c₄ * f₄ i = g i + a i) :
    (∑' i, f₁ i) + c₂ * (∑' i, f₂ i) + c₃ * (∑' i, f₃ i) + c₄ * (∑' i, f₄ i)
      = g 0 + g 1 + a 0 + (∑' i, g (i + 2)) + ∑' i, a (i + 1) := by
  have h5 : Summable fun i => f₁ i + c₂ * f₂ i + c₃ * f₃ i + c₄ * f₄ i :=
    ((h₁.add (h₂.mul_left c₂)).add (h₃.mul_left c₃)).add (h₄.mul_left c₄)
  have hg : Summable g := by
    have h6 := h5.sub ha
    refine h6.congr fun i => ?_
    rw [h i]; ring
  have e1 : (∑' i, f₁ i) + c₂ * (∑' i, f₂ i) + c₃ * (∑' i, f₃ i) + c₄ * (∑' i, f₄ i)
      = ∑' i, (g i + a i) := by
    simp only [← h]
    rw [((h₁.add (h₂.mul_left c₂)).add (h₃.mul_left c₃)).tsum_add (h₄.mul_left c₄),
      (h₁.add (h₂.mul_left c₂)).tsum_add (h₃.mul_left c₃), h₁.tsum_add (h₂.mul_left c₂),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rw [e1, hg.tsum_add ha, ← hg.sum_add_tsum_nat_add 2, ← ha.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

/-- The degree-two exterior terms (`main.tex` lines 1504–1515). -/
theorem degree_two_exterior_le {L₀ J X θn n U' dp dm W₂ Dm' : ℝ} (hL : 0 ≤ L₀)
    (hLJ : 2.5 * L₀ ≤ J) (hD : Dm' ≤ (110 * L₀ + 5 * J) / 7)
    (h1 : 9 * (W₂ + dm) = 2 * θn + U' + 7 * dm - 11 * dp) (h2 : U' ≤ X * n)
    (h3 : W₂ ≤ 4 / 9 * θn - 2 / 7 * dm) (h4 : dm ≤ 14 / 9 * θn) :
    5 * L₀ * (5 / 18 * U' + 11 / 18 * dp + 28 / 9 * dm) + J * (W₂ + dm)
      ≤ 5 / 3 * L₀ * X * n + (4 / 9 * J - 5 / 9 * L₀) * θn
        + 14 / 9 * ((110 * L₀ + 5 * J) / 7 - Dm') * θn + Dm' * dm := by
  have k1 := mul_nonneg hL (sub_nonneg.mpr h2)
  have k2 := mul_nonneg (sub_nonneg.mpr hLJ) (sub_nonneg.mpr h3)
  have k3 := mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr h4)
  have e : dp = (2 * θn + U' + 7 * dm - 9 * (W₂ + dm)) / 11 := by linarith
  rw [e]
  linarith

/-- The quadratic form in the slopes (`main.tex` lines 1517–1535 and 2110–2120). -/
theorem slope_form_nonneg {A : Fin 7 → ℝ} {g D Z : Fin 7 → ℝ} {k₁ k₂ Amin ω' Q CZ P₀ T₀ : ℝ}
    (hA : 0 < Amin) (hω : 0 ≤ ω') (hAi : ∀ i, Amin ≤ A i) (hQ : (1 + ω') * k₁ ^ 2 / Amin ≤ Q)
    (hZ : (∑ i, Z i ^ 2) / 7 ≤ T₀ * P₀) (hP₀ : 0 ≤ P₀)
    (h : (∀ i, Z i = 0) ∧ 0 ≤ CZ ∨ 0 < ω' ∧ (1 + 1 / ω') * k₂ ^ 2 * T₀ / Amin ≤ CZ) :
    0 ≤ (∑ i, (A i * g i ^ 2 + 2 * g i * (k₁ * D i + k₂ * Z i))) / 7
      + Q * ((∑ i, D i ^ 2) / 7) + CZ * P₀ := by
  have key : ∀ i, -((k₁ * D i + k₂ * Z i) ^ 2 / Amin)
      ≤ A i * g i ^ 2 + 2 * g i * (k₁ * D i + k₂ * Z i) := fun i => by
    have h1 := mul_le_mul_of_nonneg_right (hAi i) (sq_nonneg (g i))
    have h2 : 0 ≤ Amin * (g i + (k₁ * D i + k₂ * Z i) / Amin) ^ 2 :=
      mul_nonneg hA.le (sq_nonneg _)
    have h3 : Amin * (g i + (k₁ * D i + k₂ * Z i) / Amin) ^ 2
        = Amin * g i ^ 2 + 2 * g i * (k₁ * D i + k₂ * Z i)
          + (k₁ * D i + k₂ * Z i) ^ 2 / Amin := by
      field_simp
      ring
    linarith
  have hD0 : 0 ≤ (∑ i, D i ^ 2) / 7 := by positivity
  rcases h with ⟨hZ0, hCZ⟩ | ⟨hω0, hCZ⟩
  · have h1 : -(k₁ ^ 2 / Amin * ∑ i, D i ^ 2)
        ≤ ∑ i, (A i * g i ^ 2 + 2 * g i * (k₁ * D i + k₂ * Z i)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => (le_of_eq ?_).trans (key i)
      rw [hZ0 i]; ring
    have h2 : k₁ ^ 2 / Amin ≤ Q := le_trans (by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (by positivity) (by linarith)) hQ
    have h3 := mul_le_mul_of_nonneg_right h2 hD0
    have h4 := mul_nonneg hCZ hP₀
    linarith
  · have h1 : -((1 + ω') * k₁ ^ 2 / Amin * (∑ i, D i ^ 2)
          + (1 + 1 / ω') * k₂ ^ 2 / Amin * ∑ i, Z i ^ 2)
        ≤ ∑ i, (A i * g i ^ 2 + 2 * g i * (k₁ * D i + k₂ * Z i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => le_trans (neg_le_neg ?_) (key i)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hA.le
      have h5 : 0 ≤ (ω' * (k₁ * D i) - k₂ * Z i) ^ 2 / ω' := by positivity
      have h6 : (ω' * (k₁ * D i) - k₂ * Z i) ^ 2 / ω'
          = (1 + ω') * k₁ ^ 2 * D i ^ 2 + (1 + 1 / ω') * k₂ ^ 2 * Z i ^ 2
            - (k₁ * D i + k₂ * Z i) ^ 2 := by
        field_simp
        ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right hQ hD0
    have h3 := mul_le_mul_of_nonneg_left hZ
      (by positivity : 0 ≤ (1 + 1 / ω') * k₂ ^ 2 / Amin)
    have h4 := mul_le_mul_of_nonneg_right hCZ hP₀
    have h5 : (1 + 1 / ω') * k₂ ^ 2 / Amin * (T₀ * P₀)
        = (1 + 1 / ω') * k₂ ^ 2 * T₀ / Amin * P₀ := by ring
    linarith

/-- (E.D1): the projection cost (`main.tex` lines 1537–1547). `P₁` is the mass of the first harmonic
of `V · p` and `PP` its total mass. -/
theorem projection_cost_ge {D₀ DH DF P₁ PP a₁ a₂ : ℝ} (h0 : 0 ≤ P₁) (h1 : P₁ ≤ PP) (hD : DH ≤ DF)
    (h2 : PP ≤ a₁) (h3 : P₁ ≤ a₂) :
    (DF - D₀) * P₁ + (DH - D₀) * (PP - P₁)
      ≤ max 0 (DH - D₀) * a₁ + max 0 (DF - max D₀ DH) * a₂ := by
  rcases le_total D₀ DH with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right h, max_eq_right (sub_nonneg.mpr hD)]
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h)
    have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hD)
    linarith
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left h, zero_mul, zero_add]
    have h4 : (DH - D₀) * (PP - P₁) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr h1)
    have h5 : (DF - D₀) * P₁ ≤ max 0 (DF - D₀) * P₁ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) h0
    have h6 := mul_le_mul_of_nonneg_left h3 (le_max_left 0 (DF - D₀))
    linarith

/-- `x ≤ (p + q) / 2` if `x² ≤ p q` with `p, q ≥ 0`. -/
theorem le_half_add_of_sq_le {x p q : ℝ} (h : x ^ 2 ≤ p * q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    x ≤ (p + q) / 2 :=
  (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (p - q)] : x ^ 2 ≤ ((p + q) / 2) ^ 2)
    (by positivity)).2

end HarmonicMap
