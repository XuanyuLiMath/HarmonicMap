module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The finite list of real inequalities for the five-sphere

`main.tex` chapters I.3 and I.4. A stable nonconstant link `u : S⁵ → S⁵` gives finitely many real
numbers and inequalities; the rest of the proof of `pr:five` uses only these. With
`c = 1 - |ū|²`, `w = u - ū - Aξ` and diagonal frames `A e_i = √(c σ_i) b_i`, `σ₀ ≤ ⋯ ≤ σ₅`:

* `r = E / c - 5`, `ρ = ‖w‖² / c`, `η = |ū|² / c`, `ω = (|ū|² - ∫ ⟨ū, u⟩²) / c`, which is
  `(1 - ν) η` in the paper (no division by `|ū|²`);
* `a i = ‖Z_i‖² / c`, `t i = H(W_{b_i}) / c`;
* `p i = ‖w^{[i]}‖² / c` (the paper's `ρ_i`) and `g i = (‖∇w^{[i]}‖² - 12 ‖w^{[i]}‖²) / c` (the
  paper's `f_i`), so that `∑ g i = r - 7 ρ` is the paper's `f`;
* `y = ‖Π₁(x w)‖² / c` with `x = ⟨ξ, e₀⟩`.

Indices start at `0`, so `σ 0` is the paper's `σ = σ_1`.
-/

@[expose] public section

namespace HarmonicMap

/-- The inequalities that a stable link `S⁵ → S⁵` imposes on its normalized energies
(`main.tex`, `eq:rangefive`, `eq:totals`, the two Gram matrices of `lem:gram`, `eq:diagfive`,
`1 - ν ≥ c p₅ / 6` and `lem:moment`). -/
structure FiveSphereData (r ρ η ω y : ℝ) (σ a t p g : Fin 6 → ℝ) : Prop where
  /-- `η = |ū|² / c ≥ 0`. -/
  eta_nonneg : 0 ≤ η
  /-- `y` is a squared norm. -/
  y_nonneg : 0 ≤ y
  /-- The squared singular values divided by `c`. -/
  sigma_nonneg : ∀ i, 0 ≤ σ i
  /-- The singular values are increasing. -/
  sigma_mono : Monotone σ
  /-- `a i` is a squared norm. -/
  a_nonneg : ∀ i, 0 ≤ a i
  /-- Stability for the field `W_{b_i}`. -/
  t_nonneg : ∀ i, 0 ≤ t i
  /-- `p i` is a squared norm. -/
  p_nonneg : ∀ i, 0 ≤ p i
  /-- The spectral gap `λ₂ = 12` for `w^{[i]}`. -/
  g_nonneg : ∀ i, 0 ≤ g i
  /-- `eq:rangefive`: the trace of `AᵗA`. -/
  sum_sigma : ∑ i, σ i = 6 * (1 - ρ)
  /-- The components of `w`. -/
  sum_p : ∑ i, p i = ρ
  /-- `eq:rangefive`: `f = r - 7 ρ`. -/
  sum_g : ∑ i, g i = r - 7 * ρ
  /-- `eq:totals`: `∑ a_i = N₀`. -/
  sum_a : ∑ i, a i = 5 + r
  /-- `eq:totals`: `∑ t_i = H₀ - 16 (1 - ν) η`. -/
  sum_t : ∑ i, t i = 5 - 3 * r - 16 * ω
  /-- The Gram determinant of `Z_i, W_{b_i}` for `H / c`. -/
  gram_jacobi : ∀ i, 25 / 36 * (1 + η) * σ i ≤ a i * t i
  /-- The Gram determinant of `ξ_i, b_i · u` for `|∇u|² dμ / c`, with `K_i = N₀ / 4 - a_i / 2` and
  `T_i = 5 σ_i / 6 + 12 ρ_i + f_i`. -/
  gram_energy : ∀ i, 25 / 36 * (1 + η) * σ i
    ≤ ((5 + r) / 4 - a i / 2) * (5 / 6 * σ i + 12 * p i + g i)
  /-- `eq:diagfive`, from `eq:single`. -/
  t_le : ∀ i, t i ≤ 11 / 6 * σ i + 32 * p i + 3 * g i - (1 + r)
  /-- `1 - ν ≥ c (σ_1 + ⋯ + σ_5) / 6`, multiplied by `η / c`. -/
  omega_ge : η * ∑ i : Fin 5, σ i.castSucc ≤ 6 * (1 + η) * ω
  /-- `lem:moment`, first claim. -/
  y_le : 36 * y ≤ a 0
  /-- `lem:moment`, `eq:momentfive`, with `M₀` replaced by the sum it bounds in `eq:reserve`. -/
  moment : 1 + 6 / 25 * ρ - σ 0 - 12 / 5 * (r - 7 * ρ) - √(2 * σ 0 * (r - 7 * ρ))
      - √(252 / 5 * (1 - ρ)
          * min ((r - 7 * ρ) / 9) ((∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ)) / 59))
    ≤ 24 * (89 / 50 * y + √(2 * η * y / 3))

/-- `A_τ(N)` of `lem:gram` with `τ = z² / 2`. -/
noncomputable def gramCoeff (z N : ℝ) : ℝ :=
  (11 + 5 * (z ^ 2 / 2)) / 6 - 25 * (1 + z) ^ 2 / (18 * N)

end HarmonicMap
