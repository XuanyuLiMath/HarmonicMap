module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.Defs.SixSphere
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Harmonic components of a link `u : S⁶ → S^k` weighted by `ζ = 1 - |V|²`

`main.tex` lines 1346–1374. With `u_j = Π_j u`, `n_j = ‖u_j‖²`, `V = A ξ / √s` and `ζ = 1 - |V|²`:

* `q_j = n_j / t`, `M_j = ∫ ζ |u_j|² / t` and `N_j = ∫ ζ u_j · u_{j+2} / t`, with `u_1` replaced
  by `0`;
* `k_e = ∫ |∇u|² ζ / t` and `δ_φ = 1 + m / s - k_e`;
* `θ` is defined by `M_2 = 4 (1 - θ) q_2 / 11`, and `θ = 0` if `q_2 = 0`;
* `U = ∑ q_j` over even `j ≥ 4`, `v_* = (8 q_2 + 30 U) / R₀` and `r_o = ∑ (λ_j - 24) q_j` over odd
  `j ≥ 5`.

The numbers form the structure `SixHarmonics`, so that the comparison (E.12) is a formula in real
numbers.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `Π_j g`, the degree-`j` component of a scalar function `g` on `S^d` as an element of `L²`
(`0` if `g` is not square integrable). `harmonicComponentSq d j g` is its squared norm. -/
noncomputable def harmonicProj (d j : ℕ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) :
    Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  classical
  exact
    if h : MemLp g 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) then
      (sphericalHarmonic d j).starProjection (h.toLp g)
    else 0

section Link

variable {k : ℕ} (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))

/-- `u_j = Π_j u`, the degree-`j` component of a link, coordinate by coordinate. -/
noncomputable def harmonicPart (j : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => WithLp.toLp 2 fun α => harmonicProj 6 j (fun η => u η α) ξ

/-- `n_j = ‖Π_j u‖²` (`main.tex` line 894). -/
noncomputable def degreeMass (j : ℕ) : ℝ :=
  ∑ α, harmonicComponentSq 6 j fun ξ => u ξ α

/-- `ζ = 1 - |V|²` (`main.tex` line 1354). -/
noncomputable def lengthDefect (ξ : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  1 - ‖normalizedHarmonic u ξ‖ ^ 2

/-- `∫ ζ |u_j|²`. -/
noncomputable def weightedMass (j : ℕ) : ℝ :=
  ∫ ξ, lengthDefect u ξ * ‖harmonicPart u j ξ‖ ^ 2
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `∫ ζ u_j · u_{j+2}`. -/
noncomputable def weightedPair (j : ℕ) : ℝ :=
  ∫ ξ, lengthDefect u ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

end Link

/-- The scalars of a link `S⁶ → S^k` that enter the comparison (E.12). -/
structure SixHarmonics extends SixScalars where
  /-- `q_j = n_j / t`, and `q_1 = 0`. -/
  q : ℕ → ℝ
  /-- `M_j = ∫ ζ |u_j|² / t`, and `M_1 = 0`. -/
  M : ℕ → ℝ
  /-- `N_j = ∫ ζ u_j · u_{j+2} / t`, and `N_1 = 0`. -/
  N : ℕ → ℝ
  /-- `k_e = ∫ |∇u|² ζ / t`. -/
  kE : ℝ

namespace SixHarmonics

variable (D : SixHarmonics)

/-- `θ`, the weighted average of the `x_i` in (E.Q) at degree two: `M_2 = 4 (1 - θ) q_2 / 11`, and
`θ = 0` if `q_2 = 0` (`main.tex` lines 1368–1369). -/
noncomputable def θ : ℝ := by
  classical
  exact if D.q 2 = 0 then 0 else 1 - 11 * D.M 2 / (4 * D.q 2)

/-- `θ_4`: `M_4 = (8/15) (1 - θ_4) q_4`, and `θ_4 = 0` if `q_4 = 0` (`main.tex` line 2202). -/
noncomputable def θ₄ : ℝ := by
  classical
  exact if D.q 4 = 0 then 0 else 1 - 15 * D.M 4 / (8 * D.q 4)

/-- `U = ∑ q_j` over even `j ≥ 4`. -/
noncomputable def U : ℝ := ∑' i : ℕ, D.q (2 * i + 4)

/-- `v_* = (8 q_2 + 30 U) / R₀`. -/
noncomputable def vStar : ℝ := (8 * D.q 2 + 30 * D.U) / D.R₀

/-- `r_o = ∑ (λ_j - 24) q_j` over odd `j ≥ 5`. -/
noncomputable def rOdd : ℝ :=
  ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 5) - 24) * D.q (2 * i + 5)

/-- `δ_φ = 1 + m / s - k_e`. -/
noncomputable def deltaPhi : ℝ := 1 + D.m / D.s - D.kE

end SixHarmonics

/-- The numbers of `SixHarmonics` for a link `u : S⁶ → S^k`. -/
noncomputable def sixHarmonics {k : ℕ}
    (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))) (x : Fin 7 → ℝ) :
    SixHarmonics where
  toSixScalars := sixScalars u x
  q := fun j => if j = 1 then 0 else degreeMass u j / (linkEnergy u - 6)
  M := fun j => if j = 1 then 0 else weightedMass u j / (linkEnergy u - 6)
  N := fun j => if j = 1 then 0 else weightedPair u j / (linkEnergy u - 6)
  kE := (∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) / (linkEnergy u - 6)

end HarmonicMap
