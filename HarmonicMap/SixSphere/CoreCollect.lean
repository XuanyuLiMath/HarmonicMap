module

public import HarmonicMap.SixSphere.CoreScalar

/-!
# Collecting the terms of the comparison, in real numbers

`main.tex` lines 1504–1595. The estimates (E.AP), (E.PE), (E.PD), (E.EM2), (E.ID) and the bounds for
the mean, for degree two, for the slopes and for the projections are added with their multipliers.
All quantities of the link enter as real numbers.
-/

@[expose] public section

namespace HarmonicMap

/-- The absorption of the mean (`main.tex` lines 1568–1675 and 2077–2108). `X₁`, `X₂`, `X₃` are the
pairings of the mean in `sq_mean_harmonic_pairing_le`, `sq_mean_pairing_le` and
`sq_mean_linear_pairing_le`, `P₀ = ‖p - ū‖²`, `ρt = t R₀` and `r = 1 / √s`. -/
theorem mean_absorption {B P₀ s r κ σ ρt v L W Y CQ V Vc Tp X₁ X₂ X₃ : ℝ} (hB : 0 ≤ B)
    (hP : 0 ≤ P₀) (hs : 0 < s) (hr : r ^ 2 = 1 / s) (hκ : 0 < κ) (hσ : 0 < σ)
    (hρ : 0 < ρt) (hW : 0 ≤ W) (hY : 0 ≤ Y) (hCQ : 0 ≤ CQ) (hV : 0 ≤ V) (hTp : 0 ≤ Tp)
    (hPv : 8 * P₀ ≤ ρt * v) (h1 : X₁ ^ 2 ≤ B * P₀ * (s * CQ)) (h2 : X₂ ^ 2 ≤ V * (B * P₀))
    (h3 : X₃ ^ 2 ≤ B * P₀ * (Tp / 7)) (hVc : (W * √V + Y * √(Tp / (7 * s))) ^ 2 ≤ 4 * σ * Vc) :
    L * (r * X₁) + W * X₂ + Y * (r * X₃)
      ≤ κ * ρt * B + L ^ 2 * v / (32 * κ) * CQ + σ * B + Vc * P₀ := by
  have hBP : 0 ≤ B * P₀ := mul_nonneg hB hP
  -- the pairing with `(V · u) u`
  have k1 : L * (r * X₁) ≤ κ * ρt * B + L ^ 2 * v / (32 * κ) * CQ := by
    have e1 : (L * (r * X₁)) ^ 2 ≤ (2 * κ * ρt * B) * (L ^ 2 * CQ * P₀ / (2 * κ * ρt)) := by
      have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg L) (sq_nonneg r))
      have h5 : L ^ 2 * r ^ 2 * (B * P₀ * (s * CQ)) = L ^ 2 * B * P₀ * CQ := by
        rw [hr]; field_simp
      have h6 : (2 * κ * ρt * B) * (L ^ 2 * CQ * P₀ / (2 * κ * ρt)) = L ^ 2 * B * P₀ * CQ := by
        field_simp
      rw [h6, ← h5]
      calc (L * (r * X₁)) ^ 2 = L ^ 2 * r ^ 2 * X₁ ^ 2 := by ring
        _ ≤ _ := h4
    have e2 := le_half_add_of_sq_le e1 (by positivity) (by positivity)
    have e3 : L ^ 2 * CQ * P₀ / (2 * κ * ρt) ≤ 2 * (L ^ 2 * v / (32 * κ) * CQ) := by
      rw [div_le_iff₀ (by positivity)]
      have h7 := mul_le_mul_of_nonneg_left hPv (mul_nonneg (sq_nonneg L) hCQ)
      have h8 : 2 * (L ^ 2 * v / (32 * κ) * CQ) * (2 * κ * ρt) = L ^ 2 * CQ * (ρt * v) / 8 := by
        field_simp
        ring
      rw [h8]
      linarith
    linarith
  -- the pairings with the variance and with the correction
  obtain ⟨b, hb0, hb⟩ : ∃ b, 0 ≤ b ∧ b ^ 2 = B * P₀ := ⟨√(B * P₀), Real.sqrt_nonneg _,
    Real.sq_sqrt hBP⟩
  have k2 : X₂ ≤ √V * b := by
    refine (abs_le_of_sq_le_sq' (a := X₂) (b := √V * b) ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hV, hb]
    exact h2
  have k3 : r * X₃ ≤ √(Tp / (7 * s)) * b := by
    refine (abs_le_of_sq_le_sq' (a := r * X₃) (b := √(Tp / (7 * s)) * b) ?_ (by positivity)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hb, hr]
    have h4 := mul_le_mul_of_nonneg_left h3 (one_div_nonneg.mpr hs.le)
    refine h4.trans (le_of_eq ?_)
    field_simp
  have k4 : W * X₂ + Y * (r * X₃) ≤ (W * √V + Y * √(Tp / (7 * s))) * b := by
    have h4 := mul_le_mul_of_nonneg_left k2 hW
    have h5 := mul_le_mul_of_nonneg_left k3 hY
    linarith
  have k5 : (W * √V + Y * √(Tp / (7 * s))) * b ≤ σ * B + Vc * P₀ := by
    have h4 : ((W * √V + Y * √(Tp / (7 * s))) * b) ^ 2 ≤ (2 * σ * B) * (2 * Vc * P₀) := by
      rw [mul_pow, hb]
      have h5 := mul_le_mul_of_nonneg_right hVc hBP
      linarith
    have hVc0 : 0 ≤ Vc := by
      have h6 := (sq_nonneg _).trans hVc
      exact nonneg_of_mul_nonneg_right h6 (by positivity)
    have h7 := le_half_add_of_sq_le h4 (by positivity) (by positivity)
    linarith
  linarith

/-- The terms of degree two (`main.tex` lines 1619–1627): `Q_2 q_2` after (E.PE2), (E.CT). -/
theorem collect_degree_two {G H L₀ J Dm Dm' Q₂ θ X n2 M2 D2 W2 dm : ℝ}
    (eQ₂ : Q₂ = 2.4 - 10 * H + 8 * G + J + L₀ * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 8 * G + J + L₀ * (36.25 + 12.5 / 18))
      - (1.2 * G + 4 * J / 9 - 5 * L₀ / 9 + 14 / 9 * (Dm - Dm')) * θ)
    (hM2 : M2 = 4 / 11 * (n2 - θ * n2))
    (h7 : 5 * L₀ * D2 + J * (W2 + dm) ≤ 5 / 3 * L₀ * X * n2 + (4 / 9 * J - 5 / 9 * L₀) * (θ * n2)
      + 14 / 9 * (Dm - Dm') * (θ * n2) + Dm' * dm) :
    Q₂ * n2 - Dm' * dm ≤ ((-10 * H + 2.4 + 8 * G + J + L₀ * (36.25 + 100 / 18)) * n2
        - (9 + 8 * G + J + L₀ * (36.25 + 12.5 / 18)) * M2 - 5 * L₀ * D2)
      - 1.2 * G * (θ * n2) - J * (W2 + dm) := by
  subst eQ₂ hM2
  linear_combination h7

/-- The series and the exterior and angular estimates (`main.tex` lines 1604–1675). `g₀`, `g₁`, `a₀`
are the terms of the degrees zero and two and of the pair `(0, 2)`. -/
theorem collect_series {t G H L₀ J B μ N0 w PP P1 Q φ₁ pω ω₂ ω₃ kδ PE Y₃ Y₄ S₁ S₃ S₄ S₅ S₆ g₀ g₁ a₀
    rO wz : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L₀) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (h2 : Q + 8 * S₃ - 14 * φ₁ ≤ t * kδ) (h3 : PE - 26.25 * PP ≤ Y₃)
    (h4 : S₃ - B + 2 * N0 - w - (PP - P1) ≤ Y₄) (h5 : φ₁ = μ ^ 2 * B + 2 * μ * pω + ω₂)
    (h15 : 14 * ω₂ ≤ ω₃)
    (h6 : t * S₁ + L₀ * PE + (8 * G + J) * S₃ + H * S₄ = g₀ + g₁ + a₀ + t * S₅ + t * S₆)
    (h11 : t * wz = t * rO + S₄) :
    G * Q - 14 * (G * B) - 28 * G * μ * pω - G * ω₃ + g₀ + g₁ + a₀ + t * S₅ + t * S₆
        + H * (t * rO) - 26.25 * L₀ * PP - J * B + 2 * J * N0 - J * w - J * (PP - P1)
      ≤ G * (t * kδ) + H * (t * wz) + t * S₁ + L₀ * Y₃ + J * Y₄ := by
  have k2 := mul_le_mul_of_nonneg_left h2 hG
  have k3 := mul_le_mul_of_nonneg_left h3 hL
  have k4 := mul_le_mul_of_nonneg_left h4 hJ
  have k5 : 0 ≤ G * (B * (1 - μ ^ 2)) :=
    mul_nonneg hG (mul_nonneg hB (by nlinarith))
  have k15 := mul_le_mul_of_nonneg_left h15 hG
  subst h5
  linear_combination k2 + k3 + k4 + 14 * k5 + k15 - h6 - H * h11

/-- The projections and the slopes (`main.tex` lines 1517–1547): the terms in the mass `PP` of
`V · p` and in the mass `P1` of its first harmonic. -/
theorem collect_projections {G L₀ J Dm' DF DH D₀ E₁ C cD β CZ P₀ PP P1 Q F gD Sf dm pc : ℝ}
    (hC : 0 < C) (paid : 0 ≤ G / C - E₁) (eDH : DH = 26.25 * L₀ + J)
    (eD₀ : D₀ = G / C - E₁ - β * cD) (hdm : dm = P1 - 2 * gD + F)
    (h8 : 0 ≤ (Sf - 35 * L₀ * F - Dm' * F + 2 * Dm' * gD) + (DF - 26.25 * L₀ - Dm') * P1 + CZ * P₀)
    (h9 : (DF - D₀) * P1 + (DH - D₀) * (PP - P1) ≤ pc) (h17 : PP ≤ C * Q) :
    E₁ * (C * Q) - pc - CZ * P₀
      ≤ G * Q - 26.25 * L₀ * PP - J * (PP - P1) - β * cD * PP - 35 * L₀ * F + Sf - Dm' * dm := by
  have k17 : (G / C - E₁) * PP ≤ G * Q - E₁ * (C * Q) := by
    refine (mul_le_mul_of_nonneg_left h17 paid).trans (le_of_eq ?_)
    rw [sub_mul]
    congr 1
    field_simp
  generalize G / C = g at *
  subst eDH eD₀ hdm
  linear_combination k17 + h8 + h9

/-- The collection of all terms. `Y₃ = (31.25 ‖p ∧ v‖² + .8 ℛ) / s`, `Y₄ = 𝒥 / (18 s)`, `S₁`, `PE`,
`S₃`, `S₄` are the series over the even degrees in (E.B1), (E.PE), `∫ φ² |p|²` and `1 - 18 w / z`,
`S₅`, `S₆` those of the degrees at least four and of the pairs in the result; `F = ∑ g_i² / 7`,
`gD = ∑ g_i D_i / 7`, `Sf` is the quadratic form in the slopes without its terms in `D_-'`, and `mB`
the coefficient of the mean in the trace. -/
theorem core_collect {t G H L₀ J Lc W Dm Dm' DF DH D₀ E₁ C cD cE CZ Vc κ σ β μ B P₀ p2 n2 q2 U θ X
    V₁ R₀ N0 M2 D2 W2 dm PP P1 Q φ₁ pω ω₂ kδ PE Y₃ Y₄ S₁ S₃ S₄ S₅ S₆ F gD Sf jV jZ rO wz pc mB
    mc Q₂ : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L₀) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hC : 0 < C) (paid : 0 ≤ G / C - E₁)
    (eDH : DH = 26.25 * L₀ + J) (eD₀ : D₀ = G / C - E₁ - β * cD)
    (eQ₂ : Q₂ = 2.4 - 10 * H + 8 * G + J + L₀ * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 8 * G + J + L₀ * (36.25 + 12.5 / 18))
      - (1.2 * G + 4 * J / 9 - 5 * L₀ / 9 + 14 / 9 * (Dm - Dm')) * θ)
    (emc : mc * B = (-24 * H - 1.8 - 6 * G + 61.25 * L₀) * B + mB - Lc * B)
    (h2 : Q + 8 * S₃ - 14 * φ₁ ≤ t * kδ) (h3 : PE - 26.25 * PP ≤ Y₃)
    (h4 : S₃ - B + 2 * N0 - W2 - dm - (PP - P1) ≤ Y₄)
    (h5 : φ₁ = μ ^ 2 * B + 2 * μ * pω + ω₂)
    (h15 : 14 * ω₂ ≤ t * (1.2 * θ * q2 + 21 * V₁ * U))
    (h6 : t * S₁ + L₀ * PE + (8 * G + J) * S₃ + H * S₄
      = ((-24 * H - 1.8 + 8 * G + J + 61.25 * L₀) * B - 35 * L₀ * F)
        + ((-10 * H + 2.4 + 8 * G + J + L₀ * (36.25 + 100 / 18)) * n2
          - (9 + 8 * G + J + L₀ * (36.25 + 12.5 / 18)) * M2 - 5 * L₀ * D2)
        + -((W + 2 * J) * N0) + t * S₅ + t * S₆)
    (hM2 : M2 = 4 / 11 * (n2 - θ * n2)) (hn2 : n2 = t * q2)
    (h7 : 5 * L₀ * D2 + J * (W2 + dm) ≤ 5 / 3 * L₀ * X * n2 + (4 / 9 * J - 5 / 9 * L₀) * (θ * n2)
      + 14 / 9 * (Dm - Dm') * (θ * n2) + Dm' * dm)
    (hdm : dm = P1 - 2 * gD + F)
    (h8 : 0 ≤ (Sf - 35 * L₀ * F - Dm' * F + 2 * Dm' * gD) + (DF - 26.25 * L₀ - Dm') * P1 + CZ * P₀)
    (h9 : (DF - D₀) * P1 + (DH - D₀) * (PP - P1) ≤ t * pc)
    (h16 : Lc * (jV - B) + 28 * G * μ * pω + W * N0 + jZ
      ≤ κ * (t * R₀) * B + E₁ * (C * Q) + σ * B + Vc * P₀)
    (h17 : PP ≤ C * Q) (h11 : t * wz = t * rO + S₄) (hp2 : p2 = B + P₀) (hP₀ : P₀ = t * (q2 + U)) :
    mc * B - κ * (t * R₀) * B - σ * B - β * cE * B - t * pc
        - (Vc + β * cE + CZ) * (t * (q2 + U)) + Q₂ * (t * q2) - 21 * G * V₁ * (t * U)
        + t * S₅ + t * S₆ + H * (t * rO)
      ≤ G * (t * kδ) + H * (t * wz) + t * S₁ + L₀ * Y₃ + J * Y₄ - β * cD * PP - β * cE * p2
        + mB - Lc * jV - jZ + Sf := by
  have a1 := collect_series (N0 := N0) (P1 := P1) (w := W2 + dm) hG hL hJ hB hμ0 hμ1 h2 h3
    (by linarith : S₃ - B + 2 * N0 - (W2 + dm) - (PP - P1) ≤ Y₄) h5 h15 h6 h11
  have a2 := collect_degree_two eQ₂ hM2 h7
  have a3 := collect_projections hC paid eDH eD₀ hdm h8 h9 h17
  generalize ((-10 * H + 2.4 + 8 * G + J + L₀ * (36.25 + 100 / 18)) * n2
    - (9 + 8 * G + J + L₀ * (36.25 + 12.5 / 18)) * M2 - 5 * L₀ * D2) = g₁ at *
  clear eQ₂ h7 h8 h9 h6 eD₀ eDH hM2 h2 h3 h4 h5 h15 h17 hdm
  rw [emc, ← hP₀, ← hn2, hp2]
  have e1 : G * (t * (1.2 * θ * q2 + 21 * V₁ * U))
      = 1.2 * G * (θ * n2) + 21 * G * V₁ * (t * U) := by
    rw [hn2]; ring
  rw [e1] at a1
  linarith

/-- The final comparison of the collected terms with the trace, in real numbers. `Xd` is the reserve
of the odd part minus the diagonal terms, `Yd` the bracket with the weight `η`, `mt` the bracket of
the mean in the trace, `M` the part of (E.B1) that is linear in `m`, and `R₁`, `R₂` the exterior
quotients. -/
theorem core_final {t β η ρ G H L₀ J Lc T₀ A' h₀ Yc a c BS F₀ F₁ m M d₀ X kδ kE wz rO S₁ R₁ R₂ Xd Yd
    PP p2 cD cE mB mt F jV jZ sl AA tr S total : ℝ} (eG : G = 0.36 + β * (T₀ - 5 * ρ * η))
    (eH : H = β * BS + 0.36 * d₀ / 18) (eL : L₀ = β * A') (eJ : J = 18 * β * h₀)
    (eLc : Lc = 2 * Yc * β * a * c) (eB : mB = β * mt)
    (hcol : AA + H * (t * rO) ≤ G * (t * kδ) + H * (t * wz) + t * S₁ + L₀ * R₁ + J * (R₂ / 18)
      - β * cD * PP - β * cE * p2 + mB - Lc * jV - 2 * β * c * Yc * jZ
      + β * (sl - Yc * c ^ 2 * F))
    (htr : β * (t * (F₀ - F₁ * m + BS * wz + T₀ * kδ) + A' * R₁ + h₀ * R₂
        + (Xd - cD * PP - cE * p2) + t * η * (5 * ρ * kE + Yd) + mt - Yc * c ^ 2 * F
        - 2 * c * Yc * (a * jV + jZ) + sl) ≤ β * -tr)
    (hS : t * S = t * (-0.66 + M * m + 0.02 * d₀ * wz - (0.10 + 0.13 * (X - 1)) * rO + 0.36 * kδ
      + S₁))
    (hT : t * total = t * (β * F₀ - 0.66 + (M - β * F₁) * m)
      + (H - 0.10 - 0.13 * (X - 1)) * (t * rO) + AA) :
    t * total + β * Xd + t * (β * η * (5 * ρ * (kE + kδ) + Yd)) ≤ t * S - β * tr := by
  rw [hS, hT]
  subst eG eH eL eJ eLc eB
  linear_combination hcol + htr

end HarmonicMap
