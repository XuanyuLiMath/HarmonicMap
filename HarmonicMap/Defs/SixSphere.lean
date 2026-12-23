module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics

/-!
# The scalars of a link `u : S⁶ → S^k`

`main.tex` Part II, lines 852–867 and chapter II.1. For `A = 7 ∫ u ξᵗ`, `v = A ξ`:

* `s = ∫ |v|²` (`firstHarmonicMass`), `B = |ū|²`, `E = ∫ |∇u|²` (`linkEnergy`), `t = E - 6`;
* `x_i` are the eigenvalues of `AᵗA / s` in decreasing order, for an orthonormal eigenbasis `e` of
  the source (`IsSingularFrame`). Indices start at `0`, so `x 0` is the paper's `X = x_1` and `x 6`
  is `x_7`. The paper's singular values are `α_i`, with `l_i = α_i² = s x_i`.

The bounds (E.1), (E.13) and (E.17), which are passed from chapter to chapter, only involve these
scalars. They are the predicates `InitialBounds`, `ReducedBounds` and `SpreadBounds`.
Terminating decimals denote rationals, as in the paper.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `E = ∫ |∇u|²`, the energy of a link for the normalized measure. -/
noncomputable def linkEnergy (u : E → F) : ℝ :=
  ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure E)

/-- `s = ‖Π₁ u‖² = ∫ |A ξ|²`, the mass of the first harmonic. -/
noncomputable def firstHarmonicMass (u : E → F) : ℝ :=
  ∫ ξ, ‖firstHarmonic u (ξ : E)‖ ^ 2 ∂(sphereMeasure E)

/-- `V = A ξ / √s`, the normalized first harmonic (`main.tex` line 1291). -/
noncomputable def normalizedHarmonic (u : E → F) : E →L[ℝ] F :=
  (√(firstHarmonicMass u))⁻¹ • firstHarmonic u

end General

/-- `e` is an orthonormal basis of `ℝ⁷` with `⟨A e_i, A e_j⟩ = s x_i δ_ij`, and `x` is decreasing.
This is the source half of the paper's singular bases of the rectangular matrix `A`
(`main.tex` lines 853–856 and 896–898). -/
structure IsSingularFrame {k : ℕ}
    (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (x : Fin 7 → ℝ) : Prop where
  /-- `e` diagonalizes `AᵗA`, with eigenvalues `l_i = s x_i`. -/
  inner_firstHarmonic : ∀ i j, ⟪firstHarmonic u (e i), firstHarmonic u (e j)⟫
    = if i = j then firstHarmonicMass u * x i else 0
  /-- The eigenvalues are in decreasing order. -/
  antitone : Antitone x

/-- The variance `d = (1/7) ∑ (x_i - 1)²` of the normalized eigenvalues (`main.tex` line 858). -/
noncomputable def spread (x : Fin 7 → ℝ) : ℝ :=
  (∑ i, (x i - 1) ^ 2) / 7

/-- `A_* = 21 d / (9 + 23 d)` (`main.tex` line 1371). -/
noncomputable def spreadGain (x : Fin 7 → ℝ) : ℝ :=
  21 * spread x / (9 + 23 * spread x)

/-- The average `⟨f⟩ = ∑_{i < j} (x_i - x_j)² / (49 d) f(x_i, x_j)` over pairs of axes. For
`∑ x_i = 7` and `d > 0` the weights have sum one; for `d = 0` the value is `0`
(`main.tex` line 3051). -/
noncomputable def pairAverage (x : Fin 7 → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 / (49 * spread x) * f (x i) (x j)

/-- `R = ⟨4 x_i x_j / (x_i + x_j)²⟩`, with `R = 1` for `d = 0` (`main.tex` lines 2121–2127). -/
noncomputable def pairRatio (x : Fin 7 → ℝ) : ℝ := by
  classical
  exact if spread x = 0 then 1 else pairAverage x fun a b => 4 * a * b / (a + b) ^ 2

/-- The scalars of a link `S⁶ → S^k` on which the bounds (E.1), (E.13) and (E.17) depend. -/
structure SixScalars where
  /-- `s = ‖Π₁ u‖²`. -/
  s : ℝ
  /-- `B = |ū|²`. -/
  B : ℝ
  /-- `t = E - 6`. -/
  t : ℝ
  /-- The eigenvalues of `AᵗA / s`. -/
  x : Fin 7 → ℝ

namespace SixScalars

variable (D : SixScalars)

/-- `z = t / s`. -/
noncomputable def z : ℝ := D.t / D.s

/-- `w = (1 - s) / s`. -/
noncomputable def w : ℝ := (1 - D.s) / D.s

/-- `e_* = B / t`. -/
noncomputable def eStar : ℝ := D.B / D.t

/-- `R₀ = 1 + 6 e_*`. -/
noncomputable def R₀ : ℝ := 1 + 6 * D.eStar

/-- `Z₀ = (t + 6 B) / s = z R₀`. -/
noncomputable def Z₀ : ℝ := (D.t + 6 * D.B) / D.s

/-- `m = d / z`. -/
noncomputable def m : ℝ := spread D.x / D.z

/-- The bounds (E.1) of chapter II.1 (`main.tex` lines 900–908), together with the elementary
relations `B ≥ 0`, `s + B ≤ 1`, `x_i ≥ 0`, `∑ x_i = 7`. Here `l_i = s x_i` and `E = t + 6`. -/
structure InitialBounds : Prop where
  /-- `B = |ū|² ≥ 0`. -/
  B_nonneg : 0 ≤ D.B
  /-- Parseval for `|u| = 1`, degrees zero and one. -/
  s_add_B_le : D.s + D.B ≤ 1
  /-- `x_i` is an eigenvalue of `AᵗA / s`. -/
  x_nonneg : ∀ i, 0 ≤ D.x i
  /-- `tr AᵗA = 7 s`. -/
  sum_x : ∑ i, D.x i = 7
  /-- `t = E - 6 > 0`. -/
  t_pos : 0 < D.t
  /-- `B / t < .13`. -/
  eStar_lt : D.eStar < 0.13
  /-- `r = E / (1 - B) - 6 < 4/3`. -/
  r_lt : (D.t + 6) / (1 - D.B) - 6 < 4 / 3
  /-- `l_1 < .2943 E`. -/
  l_zero_lt : D.s * D.x 0 < 0.2943 * (D.t + 6)
  /-- `l_1 + l_2 < .55 E`. -/
  l_prefix_lt : D.s * D.x 0 + D.s * D.x 1 < 0.55 * (D.t + 6)
  /-- `s > .759`. -/
  s_gt : 0.759 < D.s
  /-- `w < .318`. -/
  w_lt : D.w < 0.318
  /-- `Z₀ < 1.6`. -/
  Z₀_lt : D.Z₀ < 1.6
  /-- `X < 2.6`. -/
  X_lt : D.x 0 < 2.6
  /-- `d < 1.35`. -/
  spread_lt : spread D.x < 1.35

/-- The bounds (E.13) of chapter II.4 (`main.tex` lines 1680–1684). -/
structure ReducedBounds : Prop where
  /-- `z < .32`. -/
  z_lt : D.z < 0.32
  /-- `d < .20`. -/
  spread_lt : spread D.x < 0.20
  /-- `M² = z e_* = B / s < .0036`. -/
  mean_lt : D.B / D.s < 0.0036
  /-- `w < .0463`. -/
  w_lt : D.w < 0.0463
  /-- `X < 1.95`. -/
  X_lt : D.x 0 < 1.95

/-- The bounds (E.17) of chapter II.5 (`main.tex` lines 1923–1926). -/
structure SpreadBounds : Prop where
  /-- `d < .1176`. -/
  spread_lt : spread D.x < 0.1176
  /-- `.16 < x_i`. -/
  lt_x : ∀ i, 0.16 < D.x i
  /-- `x_i < 1.84`. -/
  x_lt : ∀ i, D.x i < 1.84
  /-- `Z₀ < .16`. -/
  Z₀_lt : D.Z₀ < 0.16
  /-- `w < .0236`. -/
  w_lt : D.w < 0.0236

variable {D}

/-- `z = t / s > 0` under (E.1). -/
theorem InitialBounds.z_pos (h : D.InitialBounds) : 0 < D.z :=
  div_pos h.t_pos (lt_trans (by norm_num) h.s_gt)

/-- `z ≤ Z₀`, since `B ≥ 0`. -/
theorem InitialBounds.z_lt_of_Z₀_lt (h : D.InitialBounds) {c : ℝ} (hc : D.Z₀ < c) : D.z < c := by
  have hs : 0 < D.s := lt_trans (by norm_num) h.s_gt
  refine lt_of_le_of_lt ?_ hc
  exact div_le_div_of_nonneg_right (by linarith [h.B_nonneg]) hs.le

end SixScalars

/-- The scalars `s, B, t, x` of a link `u : S⁶ → S^k`, with `x` from an `IsSingularFrame`. -/
noncomputable def sixScalars {k : ℕ}
    (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))) (x : Fin 7 → ℝ) :
    SixScalars where
  s := firstHarmonicMass u
  B := ‖sphereAverage u‖ ^ 2
  t := linkEnergy u - 6
  x := x

end HarmonicMap
