module

public import HarmonicMap.Defs.SelfNL

/-!
# Signed scalar projections

III.7B.6 of `main.tex`. The polarizations in both orders are
priced together before taking the absolute value.
-/

open Set

@[expose] public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- A closed interval containing all four corner products. -/
def selfNNRange (a b c d l u : ℝ) : Prop :=
  a * c ∈ Icc l u ∧ a * d ∈ Icc l u ∧ b * c ∈ Icc l u ∧ b * d ∈ Icc l u

/-- A trace product including its angular weight. -/
noncomputable def selfNNProduct (p q : 𝓡) : ℝ :=
  Real.sqrt 5 / 6 * selfNJDot p q

/-- The scalar projection after the constant mean correction has been removed. -/
noncomputable def selfNNMode (x y z : ℝ) (r s u₁ u₂ v₁ v₂ : 𝓡)
    (X V Y B Z W : ℝ) : ℝ :=
  (0.84 * x + selfNNProduct r u₁) * X ^ 2 +
    (0.84 * y + selfNNProduct r u₂ + selfNNProduct s u₁) * Y +
    (0.84 * z + selfNNProduct s u₂) * V ^ 2 + selfNNProduct r v₁ * B +
    (selfNNProduct r v₂ + selfNNProduct s v₁) * Z + selfNNProduct s v₂ * W

/-- The two signed coefficients and the error estimate from (FI14). -/
def selfNNEstimate (p X V Y H l u m n c d e f : ℝ) : Prop :=
  ∃ a b E : ℝ, a ∈ Icc l u ∧ b ∈ Icc m n ∧ H = a * X ^ 2 + b * Y + E ∧
    |E| ≤ p * (c * X ^ 2 + d * X * V) + (e + f * p) * V ^ 2

end HarmonicMap
