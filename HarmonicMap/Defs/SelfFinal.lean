module

public import HarmonicMap.Defs.SelfFE

/-!
# The final quadratic form

III.8 of `main.tex`: the coefficients in (8.4), (8.6) and (8.10), and the auxiliary inequality
(8.2). The piecewise functions of the paper enter through parameters: `c` and `d` for the two
prices `c(p)` and `C_L`, `c₁`, `c₂` for the column of the table after (FI11), `τ` for
`1 + .43 min(p, .75)`, `q` for `min(g, .70)`, `f` for the value of the function in (FE2), and `N`
for the maximum in the last line of (8.9).
-/

@[expose] public section

namespace HarmonicMap

/-- The parameter `a` in (8.3). -/
noncomputable def selfPA (p g R L : ℝ) : ℝ := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)

/-- The lower parameter `t_-` in (8.3). -/
noncomputable def selfPS (p g R L : ℝ) : ℝ := (1 + 0.28 * p + 0.04 * p ^ 2) * selfPA p g R L

/-- The lower bound `Z` in (8.4). -/
noncomputable def selfPZ (p g R L : ℝ) : ℝ :=
  13.24 - 3.78 * p ^ 2 + (5.57 + 3.27 * p) * g - (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * L

/-- The constant term `K` in (8.10). -/
noncomputable def selfPK (p g R L c d c₁ c₂ τ q : ℝ) : ℝ :=
  let δ := 0.05 + 0.19 * p ^ 2
  0.00840 - 0.000036 * L - 0.00114 * p ^ 2 - 0.000128 * g * p ^ 2 +
    0.01735 * p ^ 2 * (7.763 - 4.88 * p - 0.468 * p ^ 2 - 0.272 * R - 0.357 * L + 0.228 * q -
      0.309 * g * p ^ 2) +
    0.1276 * L - 0.0858 * L ^ 2 - 0.031 * R * L - selfPA p g R L * (c + d * L) -
    0.00165 * (τ * selfPA p g R L) * L +
    (c₁ * g * R + c₂ * (R * (δ + 0.08 * L + 0.202 * p * (g + δ + 0.08 * L)) +
      0.08 * (1 + 0.202 * p) * (0.66 * R - 0.1089)) + 0.0039 * R * L * (g + δ + 0.08 * L))

/-- The coefficient `I` of `X²` in (8.10). -/
noncomputable def selfPI (p g R L q f N : ℝ) : ℝ :=
  3.752 - 3.113 * p - 1.762 * p ^ 2 + 1.189 * g - 0.239 * R + (0.296 + 0.281 * selfPA p g R L) * L +
    f + q * (0.285 + 0.070 * p + 0.28 * p ^ 2) - N

/-- The coefficient `J` of `V²` in (8.10). -/
noncomputable def selfPJ (p g R L : ℝ) : ℝ :=
  122.20 - 15.95 * p - 6.65 * p ^ 2 - 11.17 * R - 18.88 * L - 11.18 * R * L - 3.46 * g

/-- The coefficient `D_-` in (8.10). -/
noncomputable def selfPMinus (p g R L : ℝ) : ℝ :=
  4.993 + 5.412 * p + 5.39 * p ^ 2 + 3.72 * R + 0.179 * L + 0.272 * R * L - 1.848 * g

/-- The coefficient `D_+` in (8.10). -/
noncomputable def selfPPlus (p g R L : ℝ) : ℝ :=
  1.295 + 0.91 * p - 2.19 * p ^ 2 - 2.87 * R + 1.56 * L + 0.272 * R * L + 3.41 * g

/-- The first entry of the column in III.8.3. -/
noncomputable def selfPBZero (p a T X V Y : ℝ) : ℝ :=
  (31.1 + 5.5 * p) * X ^ 2 - 62.5 * Y + (4.4 + 15.2 * p) * X * V + 26 * V ^ 2 + 0.102 * T -
    0.116 * p ^ 2 * a + 0.008

/-- The second entry of the column in III.8.3. -/
noncomputable def selfPBOne (p T X V Y : ℝ) : ℝ :=
  (-2.3 + 1.1 * p) * X ^ 2 - 12.5 * Y + (2.8 + 3.3 * p) * X * V + 5 * V ^ 2 + 1.120 * T

/-- The inverse form of the matrix in III.8.3, after the elimination (8.7). -/
noncomputable def selfPInverse (Z s x y : ℝ) : ℝ :=
  let D := Z + 46.4 + 7.12 * s
  let k := 32.66 / D
  (x + k * y) ^ 2 / (4 * (Z + 22.87 - 32.66 * k)) + y ^ 2 / (4 * D)

/-- The three scalar inverse costs in (8.6). -/
noncomputable def selfPScalar (p g Z T : ℝ) : ℝ :=
  (1.448 * T + 0.187 * g) ^ 2 / (4 * (Z + 38.72 * T)) +
    (0.134 * g) ^ 2 / (4 * (18.5 + 38.72 * g)) +
    ((1.094 + 0.117 * p) * g + 0.148 * p * T) ^ 2 / (4 * (47.25 + 11.68 * g))

/-- The bound `𝒯` in (8.6) for all inverse costs. -/
noncomputable def selfPCost (p g R L τ X V Y : ℝ) : ℝ :=
  let a := selfPA p g R L
  selfPInverse (selfPZ p g R L) (selfPS p g R L) (selfPBZero p a (τ * a) X V Y)
      (selfPBOne p (τ * a) X V Y) +
    selfPScalar p g (selfPZ p g R L) (τ * a) - 0.0253 * selfPS p g R L +
    (0.000893 + 0.000868 * p) * g

/-- The right side of the necessary inequality (8.11). -/
noncomputable def selfPForm (p g R L c d c₁ c₂ τ q f N X V Y : ℝ) : ℝ :=
  selfPK p g R L c d c₁ c₂ τ q - selfPCost p g R L τ X V Y +
    selfPI p g R L q f N * X ^ 2 + selfPJ p g R L * V ^ 2 -
    selfPMinus p g R L * (X * V - Y) / 2 - selfPPlus p g R L * (X * V + Y) / 2

/-- The quantity `B₁` in (8.2). -/
noncomputable def selfPB (p R L X V Y : ℝ) : ℝ :=
  -0.03394 + 0.545 * ((0.28064 - 0.0365 * p) * p) ^ 2 + 0.0024 * L +
    (0.0241 + 0.0104 * L) * R + (0.35175 + 0.04068 * L) * X ^ 2 + 6.45 * V ^ 2 - 2.58 * Y

/-- The form in (8.11) plus `k B₁`, with the inverse costs at fixed dual variables. -/
noncomputable def selfPLinear (p g R L c d c₁ c₂ τ q f N k X₂ W V₂ Y U V e₁ e₂ e₃ : ℝ) : ℝ :=
  let a := selfPA p g R L
  let Z := selfPZ p g R L
  let s := selfPS p g R L
  let T := τ * a
  selfPK p g R L c d c₁ c₂ τ q + 0.0253 * s - (0.000893 + 0.000868 * p) * g +
    selfPI p g R L q f N * X₂ + selfPJ p g R L * V₂ - selfPMinus p g R L * (W - Y) / 2 -
    selfPPlus p g R L * (W + Y) / 2 +
    k * (-0.03394 + 0.545 * ((0.28064 - 0.0365 * p) * p) ^ 2 + 0.0024 * L +
      (0.0241 + 0.0104 * L) * R + (0.35175 + 0.04068 * L) * X₂ + 6.45 * V₂ - 2.58 * Y) -
    (((1.448 * T + 0.187 * g) * e₁ - (Z + 38.72 * T) * e₁ ^ 2) +
      (0.134 * g * e₂ - (18.5 + 38.72 * g) * e₂ ^ 2) +
      (((1.094 + 0.117 * p) * g + 0.148 * p * T) * e₃ - (47.25 + 11.68 * g) * e₃ ^ 2)) -
    (((31.1 + 5.5 * p) * X₂ - 62.5 * Y + (4.4 + 15.2 * p) * W + 26 * V₂ + 0.102 * T -
        0.116 * p ^ 2 * a + 0.008) * U +
      ((-2.3 + 1.1 * p) * X₂ - 12.5 * Y + (2.8 + 3.3 * p) * W + 5 * V₂ + 1.120 * T) * V -
      ((Z + 22.87) * U ^ 2 - 65.32 * (U * V) + (Z + 46.4 + 7.12 * s) * V ^ 2))

/-- The ranges of the parameters that hold for every link in the second alternative of
`isometry_or_og_self`, together with `B₁ ≤ 0` in (8.2). The bound for `R` comes from (FR4) and
`r ≥ .114 g`; it is stronger than (8.5). -/
def selfPRange (p g R L X V Y : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ X ∧ 0 ≤ V ∧ |Y| ≤ X * V ∧ g = 20 * X ^ 2 + 280 * V ^ 2 ∧ g ≤ 5 / 3 ∧
    0 ≤ R ∧ 0 ≤ L ∧ L ≤ 1 ∧ R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * L - 0.114 * g ∧
    selfPB p R L X V Y ≤ 0

/-- The admissible values of `c(p)`, of the price that replaces `C_L` in III.8.5, and of `c₁`, `c₂`
in the table after (FI11). -/
def selfPChoice (p g c d c₁ c₂ : ℝ) : Prop :=
  ((p ≤ 0.315 ∧ c = 0.1311) ∨ (0.315 ≤ p ∧ p ≤ 0.90 ∧ c = 0.172 - 0.130 * p) ∨
      (0.90 ≤ p ∧ c = 0.109 - 0.060 * p)) ∧
    ((p ≤ 0.75 ∧ d = 0.0039 + 0.0127 * p) ∨ (0.75 ≤ p ∧ d = 0.013)) ∧
    ((g ≤ 0.50 ∧ c₁ = 0.046 ∧ c₂ = 0.090) ∨ (g ≤ 1 ∧ c₁ = 0.048 ∧ c₂ = 0.066) ∨
      (g ≤ 5 / 3 ∧ c₁ = 0.044 ∧ c₂ = 0.052))

/-- The necessary inequality (8.11) for all admissible values of the piecewise functions. -/
def selfPNecessary (p g R L X V Y : ℝ) : Prop :=
  ∀ c d c₁ c₂ : ℝ, selfPChoice p g c d c₁ c₂ →
    selfPForm p g R L c d c₁ c₂ (1 + 0.43 * min p 0.75) (min g 0.70)
      (selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.012 * (R + L)))
      (max (0.144 - 0.12 * p) (0.050 + 0.455 * p - 0.305 * p * min g 1)) X V Y ≤ 0

end HarmonicMap
