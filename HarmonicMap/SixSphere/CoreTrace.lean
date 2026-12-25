module

public import HarmonicMap.SixSphere.CoreScalar

/-!
# The trace of a test as a comparison, in real numbers

`main.tex` lines 1408–1535 and 2055–2120. The exact trace of a test with a diagonal correction, the
identities (E.D), and the elementary inequalities for the mean, the exterior square and the
correction are combined. All quantities of the link enter as real numbers.
-/

@[expose] public section

namespace HarmonicMap

variable (T : TestCoeffs)

/-- The linear terms of the adjustment `ℓ f` in terms of slopes (`main.tex` lines 1517–1523). -/
theorem TestCoeffs.slope_eq (F P U Z : ℝ) :
    12.25 * T.r * (T.a * (F + P) + (U + Z)) - 14 * (T.r - 1) * (T.a * P + Z)
        + 15.75 * (T.b * P + T.kZ * Z) + T.c * T.Pc * F
      = T.Tf * F + T.K₁ * (F + P) + 12.25 * T.r * U + T.KZ * Z := by
  rw [TestCoeffs.Tf, TestCoeffs.K₁, TestCoeffs.KZ, TestCoeffs.Pc]
  ring

/-- The lower bound for minus the trace of a test. The names are those of `main.tex`: `Rd` is the
reduced trace of the linear part, `YB = ∫ (u · ū)²`, `F = ∫ f²`, `EF = ∫ |∇u|² f²`,
`P = ∫ f (u - ū) · V`, `U = ∫ f ū · V_Z`, `Z = ∫ f (u - ū) · V_Z`, `j` and `jZ` are the pairings of
`(u · ū) u` with `V` and `V_Z` divided by `√s`, `Wr` is the exterior mass of the test function and
`Ov` the reserve of the odd part, `Sp = ∑ p_i ∫ (u · V e_i)²`, and `kδ = δ_φ`. -/
theorem core_trace_scalar {s t B d kE UA LA pA R J Rd dS Sp Wr Ov evW PP p2 YB F EF P U Z j jZ x6 η
    cD cE Df ρ₀ ρ₁ tr : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 2 ≤ T.r) (ha : 0 ≤ T.a)
    (hab : T.a + T.b = 1) (hD : T.Dp t ≠ 0)
    (hR : R = t + 6 * (1 - s) ^ 2 + 21 / 4 * (s ^ 2 * d) + 75 / 2 * s * (1 - s) - 25 / 4 * pA
      - 3 * LA - 25 / 4 * UA)
    (hLA : LA = s * t * kE - s * t + J)
    (hRd : Rd = T.a ^ 2 * (12.25 + 0.25 * (T.r - 1))
        + T.a ^ 2 * (T.r - 1) * (UA + LA - 5.25 * pA) / s + 4.5 * T.a * T.b * (6 - LA / s)
        + 2.25 * T.b ^ 2 * (t + 6 + 2.5 * (t * kE)) + dS + 2 * T.a * (T.r - 1) * Sp
        - 5 * T.ρ * η * (t * kE) - 5.25 * (T.r - 1) * (Wr - T.a ^ 2 * pA / s))
    (htr : tr = Rd + T.c ^ 2 / s * (6.25 * (B + (T.r - 1) * YB))
        + 2 * T.c * (6.25 * ((T.r - 1) * (T.a * j + jZ)))
        - (T.C₁ * s + T.Pc * T.c * B) ^ 2 / (T.Dp t * s)
        + T.ℓ ^ 2 * (12.25 * T.r * F - (T.r - 2) * EF)
        - 2 * T.ℓ * (12.25 * T.r * (T.a * (F + P) + (U + Z)) - 14 * (T.r - 1) * (T.a * P + Z)
          + 15.75 * (T.b * P + T.kZ * Z) + T.c * T.Pc * F))
    (hrec : ρ₀ + ρ₁ * (1 - 18 * ((1 - s) / s / (t / s)))
      ≤ 1 / (1 + (1 - s) / s - T.τ * (t / s)))
    (hY : YB ≤ s * F + (1 - s) * B) (hDf : 12.25 * T.r * F - (T.r - 2) * EF ≤ Df * F)
    (hSp : η * (s * d - (1 - x6) * (1 - s)) ≤ -Sp)
    (hW : 6.25 * T.a ^ 2 * (T.r - 1) * evW / s + 5.25 * (T.r - 1) * Ov - cD * PP - cE * p2
      ≤ 5.25 * (T.r - 1) * Wr + T.a ^ 2 * (T.r - 1) * pA / s) :
    t * ((T.α * ρ₀ - T.Ds / (t / s) - T.L / 18 - 3.5 * T.b₂ - 0.8 * T.A' * (1 + 2 * (t / s) / 27))
          - (4.2 * T.A' + T.T₀ * (1 + t / s / 18)) * (d / (t / s))
          + ((T.L + 0.8 * T.A' * (t / s) + 4.8 * T.A' * ((1 - s) / s + t / s / 18) + T.T₀ * d) / 18
            + T.α * ρ₁) * (1 - 18 * ((1 - s) / s / (t / s)))
          + T.T₀ * (1 + d / (t / s) / s - kE))
        + T.A' * (31.25 * evW + 0.8 * R) / s + T.h₀ * J / s
        + (5.25 * (T.r - 1) * Ov - cD * PP - cE * p2 - dS)
        + t * η * (5 * T.ρ * kE + 2 * T.a * (T.r - 1)
            * (d / (t / s) - (1 - x6) * ((1 - s) / s / (t / s))))
        + B * (2 * T.c * (T.Pc * T.C₁ / T.Dp t) - 6.25 * T.c ^ 2 * (1 + T.r * ((1 - s) / s))
            + T.Pc ^ 2 * T.c ^ 2 * (t / s) * (B / t) / T.Dp t)
        - T.Yc * T.c ^ 2 * F - 2 * T.c * T.Yc * (T.a * j + jZ)
        + ((2 * T.Tf * T.ℓ - Df * T.ℓ ^ 2) * F + 2 * T.ℓ * T.K₁ * (F + P)
          + 24.5 * T.ℓ * T.r * U + 2 * T.ℓ * T.KZ * Z)
      ≤ -tr := by
  have hz : t / s ≠ 0 := (div_pos ht hs).ne'
  have h1 := T.trace_linear_eq hs ht hr hab hD hR hLA
  have h2 := T.collect_eq (z := t / s) (m := d / (t / s)) (x := (1 - s) / s / (t / s))
    (kδ := 1 + d / (t / s) / s - kE) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
    (q := 1 / (1 + (1 - s) / s - T.τ * (t / s)))
    (e := (T.A' * (31.25 * pA + 0.8 * R) + T.h₀ * J) / (s * t))
  have e1 : t / s * ((1 - s) / s / (t / s)) = (1 - s) / s := by field_simp
  have e2 : d / (t / s) * (t / s) = d := by field_simp
  rw [e1, e2] at h2
  have hα : 0 ≤ T.α := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 := mul_nonneg hα (sub_nonneg.mpr hrec)
  -- minus the linear part, multiplied by `t`
  obtain ⟨X, hX⟩ : ∃ X, X = (T.α * ρ₀ - T.Ds / (t / s) - T.L / 18 - 3.5 * T.b₂
        - 0.8 * T.A' * (1 + 2 * (t / s) / 27))
      - (4.2 * T.A' + T.T₀ * (1 + t / s / 18)) * (d / (t / s))
      + ((T.L + 0.8 * T.A' * (t / s) + 4.8 * T.A' * ((1 - s) / s + t / s / 18) + T.T₀ * d) / 18
        + T.α * ρ₁) * (1 - 18 * ((1 - s) / s / (t / s)))
      + T.T₀ * (1 + d / (t / s) / s - kE) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = T.a ^ 2 * (12.25 + 0.25 * (T.r - 1))
      + T.a ^ 2 * (T.r - 1) * (UA + LA - 5.25 * pA) / s + 4.5 * T.a * T.b * (6 - LA / s)
      + 2.25 * T.b ^ 2 * (t + 6 + 2.5 * (t * kE)) := ⟨_, rfl⟩
  rw [← hW0] at h1
  have h4 : X + (T.A' * (31.25 * pA + 0.8 * R) + T.h₀ * J) / (s * t)
      ≤ -W0 / t + T.C₁ ^ 2 * s / (T.Dp t * t) := by
    rw [h1, div_eq_mul_one_div T.α]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 ht.le
  have e3 : t * (X + (T.A' * (31.25 * pA + 0.8 * R) + T.h₀ * J) / (s * t))
      = t * X + T.A' * (31.25 * pA + 0.8 * R) / s + T.h₀ * J / s := by
    field_simp
    ring
  have e4 : t * (-W0 / t + T.C₁ ^ 2 * s / (T.Dp t * t)) = -W0 + T.C₁ ^ 2 * s / T.Dp t := by
    field_simp
  rw [e3, e4] at h5
  -- the mean
  have h6 := T.mean_square_ge (c := T.c) (j := j) (jZ := jZ) hs ht hD (by linarith) hY
  -- the correction
  have h7 := mul_le_mul_of_nonneg_left hSp
    (mul_nonneg (mul_nonneg zero_le_two ha) (by linarith : (0 : ℝ) ≤ T.r - 1))
  have e5 : t * (d / (t / s) - (1 - x6) * ((1 - s) / s / (t / s)))
      = s * d - (1 - x6) * (1 - s) := by field_simp
  have h8 := mul_le_mul_of_nonneg_left hDf (sq_nonneg T.ℓ)
  rw [T.slope_eq] at htr
  have e6 : T.A' * (31.25 * pA + 0.8 * R) / s
      = 6.25 * T.a ^ 2 * (T.r - 1) * pA / s + 0.8 * T.A' * R / s := by
    rw [TestCoeffs.A']; ring
  have e7 : T.A' * (31.25 * evW + 0.8 * R) / s
      = 6.25 * T.a ^ 2 * (T.r - 1) * evW / s + 0.8 * T.A' * R / s := by
    rw [TestCoeffs.A']; ring
  have e8 : t * η * (5 * T.ρ * kE + 2 * T.a * (T.r - 1)
        * (d / (t / s) - (1 - x6) * ((1 - s) / s / (t / s))))
      = 5 * T.ρ * η * (t * kE) + 2 * T.a * (T.r - 1) * (η * (s * d - (1 - x6) * (1 - s))) := by
    rw [← e5]; ring
  rw [e6] at h5
  rw [e7, e8, htr, hRd, ← hW0]
  generalize T.C₁ ^ 2 * s / T.Dp t = G₁ at *
  generalize (T.C₁ * s + T.Pc * T.c * B) ^ 2 / (T.Dp t * s) = G₂ at *
  have e9 : 5.25 * (T.r - 1) * (Wr - T.a ^ 2 * pA / s)
      = 5.25 * (T.r - 1) * Wr - 5.25 * (T.a ^ 2 * (T.r - 1) * pA / s) := by ring
  have e10 : 6.25 * T.a ^ 2 * (T.r - 1) * pA / s = 6.25 * (T.a ^ 2 * (T.r - 1) * pA / s) := by ring
  rw [e9]
  rw [e10] at h5
  linarith

end HarmonicMap
