E={'CoreCollect':[('''  rw [e1] at a1
  linarith

end HarmonicMap''','''  rw [e1] at a1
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

end HarmonicMap''')]}
