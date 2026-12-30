module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two remaining degree-one comparisons

III.4G.1–2, (WH13) through (WH17) of `main.tex`. The variable x
is squared height. The Boolean parameter is true for odd parity.
-/

@[expose] public section

namespace HarmonicMap

/-- The upper bound on the squared weak coefficient in the dual norm. -/
noncomputable def selfWGRho (x : ℝ) : ℝ := 0.086 - 0.11 * x + 0.159 * x ^ 2

/-- The polynomial upper bound on the coefficient of R in (WH10). -/
noncomputable def selfWGD (odd : Bool) (x : ℝ) : ℝ :=
  2.70 + 1.6 * x ^ 2 + (if odd then 5.65 - 1.7 * x else 5.5 - 2 * x)

/-- The coefficient of the squared axial amplitude in (WH10). -/
noncomputable def selfWGG (odd : Bool) (x : ℝ) : ℝ :=
  x * (if odd then 17.45 + (42.1 + 5.2 * x) * (1 - x)
    else 10.2 + (52.6 + 6.5 * x) * (1 - x))

/-- The two alternatives of the positive part in (WH16) after clearing denominators. -/
def selfWGHeight (odd : Bool) (x τ L H : ℝ) : Prop :=
  let F := (H - L) * L - 44.88 * (1 - x)
  0 < L - selfWGD odd x ∧ 0 ≤ F ∧
    L * τ ^ 2 * x * (46 - 16 * x) ^ 2 ≤
      4 * (L - selfWGD odd x) * (10 * F - L * (selfWGG odd x - 1.63 * L))

/-- The two polynomial tests in (WH17) for an entire row of the even table. -/
def selfWGSeventeen (C a L k A X Y : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u →
    let N := (15.375 + 10 * u) * (1 + k * u) - 10
    let K := A / 24 * u * (1 + k * u)
    0 ≤ (C - 2 + (a + L * k / 5.5) * u) * N - K ∧
    0 ≤ (1 + u) * ((C + a * u) * N - K) - N * (X - 0.999 * L * (1 + u)) ^ 2 / (4 * Y)

/-- Charge of the strong first harmonic in (WH13) after splitting the off-diagonal. -/
noncomputable def selfWGFirst (x R l s p τ : ℝ) : ℝ :=
  max 2 (108 * (1 + τ) * p * (l * x + selfWGRho x * R) / (1 + s))

end HarmonicMap
