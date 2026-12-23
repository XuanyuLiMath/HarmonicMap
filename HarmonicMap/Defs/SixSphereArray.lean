module

public import HarmonicMap.Defs.SixSphere
public import HarmonicMap.Defs.ConformalField
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Arrays of variations and the reduced trace

`main.tex` chapters II.2 and II.A.1. For a target-valued function `f` on the sphere and a linear map
`L : ℝ^{d+1} → ℝ^{k+1}` the paper uses the arrays `Y_f = (u · f) I - f uᵗ` and `C_L = du Lᵗ`.
Applied to a constant target vector `b`, the array `Y_f + C_L` is the field `arrayColumn u f L b`
along `u`, which is perpendicular to `u`. The paper's `Y_u` is `P = I - u uᵗ`.

* `reducedTrace r h u f L` is `H^{[r]}(Y_f + C_L)`, that is `H(Y_f + C_L)` minus
  `(k - r) ∫ (|∇q|² + (h - |∇u|²) q²)`,
  `q = u · f` (`main.tex` lines 1220–1223).
* All tests of Part II are arrays `W = Y_{F - χ u} + (∂u) Lᵗ` of the shape of lines 1215–1217, and
  they form one family, `TestCoeffs`: `F = (a + p) V + c ū / √s`, `L = (b + k_Z p) A / √s` and
  `χ = χ₀ + ℓ (V · ū)`, where `p` acts diagonally in the singular frame of the source. The constant
  `χ₀` is determined by the other coefficients.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

section Array

variable {d k : ℕ}

/-- The column `(Y_f + C_L) b = (u · f) b - (u · b) f + du(Lᵗ b)` of the array `Y_f + C_L`
(`main.tex` lines 1214–1220 and 2633–2634). -/
noncomputable def arrayColumn
    (u f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => ⟪u ξ, f ξ⟫ • b - ⟪u ξ, b⟫ • f ξ + conformalField u (L.adjoint b) ξ

/-- The scalar form `∫ (|∇q|² + (h - |∇u|²) q²)` that is subtracted in the reduced trace
(`main.tex` line 1222). -/
noncomputable def scalarJacobiForm (h : ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (q : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  ∫ ξ, (gradNormSq (homExt q) ξ + (h - gradNormSq (homExt u) ξ) * q ξ ^ 2)
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))

/-- The reduced trace `H^{[r]}(Y_f + C_L)` (`main.tex` lines 1220–1223): the sum of `H` over the
columns at the `k + 1` coordinate vectors of the target, minus `k - r` copies of the scalar form on
`q = u · f`. For `r = k` it is the full trace. -/
noncomputable def reducedTrace (r h : ℝ)
    (u f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  (∑ α, shiftedJacobiForm h u (arrayColumn u f L (EuclideanSpace.single α 1)))
    - ((k : ℝ) - r) * scalarJacobiForm h u fun ξ => ⟪u ξ, f ξ⟫

/-- The density `⟨u ∧ du, f ∧ dL⟩ = ∑_i ((u · f) (∂_i u · L e_i) - (u · L e_i) (∂_i u · f))` of the
pairing between `C_L` and `Y_f` in (E.A2) (`main.tex` lines 2663–2668). -/
noncomputable def currentPairing
    (u f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ i, (⟪u ξ, f ξ⟫ * ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫
    - ⟪u ξ, L (EuclideanSpace.single i 1)⟫
      * ⟪conformalField u (EuclideanSpace.single i 1) ξ, f ξ⟫)

end Array

/-- The coefficients of the test arrays of Part II. -/
structure TestCoeffs where
  /-- The trace dimension, `7` for eight retained columns and `6` for seven. -/
  r : ℝ
  /-- The weight of the rotation field. -/
  a : ℝ
  /-- The weight of the derivative field. -/
  b : ℝ
  /-- The weight of the mean. -/
  c : ℝ
  /-- The weight of the linear adjustment `V · ū`. -/
  ℓ : ℝ
  /-- The ratio `k_Z` between the diagonal corrections of the two fields. -/
  kZ : ℝ
  /-- The diagonal correction `p_i`; the paper's `Z` has entries `Z_i = α_i p_i`. -/
  p : Fin 7 → ℝ

namespace TestCoeffs

variable (T : TestCoeffs)

/-- `D_c = 13.5 + .25 ε`, `ε = r - 6` (`main.tex` line 1408). -/
noncomputable def Dc : ℝ := 13.5 + 0.25 * (T.r - 6)

/-- `P_c = r h`, `h = 25/4`. -/
noncomputable def Pc : ℝ := 6.25 * T.r

/-- `Y_c = (r - 1) h`. -/
noncomputable def Yc : ℝ := 6.25 * (T.r - 1)

/-- `C₁ = 13.5 + .25 ε a` (`main.tex` line 1423). -/
noncomputable def C₁ : ℝ := 13.5 + 0.25 * (T.r - 6) * T.a

/-- `D_p = D_c - (4 + ε) t = H^{[r]}(P)` (`main.tex` line 1423). -/
noncomputable def Dp (t : ℝ) : ℝ := T.Dc - (4 + (T.r - 6)) * t

/-- `χ₀ = (C₁ s + P_c c B) / (D_p √s)`: (E.10) for `r = 7`, line 1995 with `a = .56`, and line 2318
for `r = 6`. -/
noncomputable def χ₀ (D : SixScalars) : ℝ :=
  (T.C₁ * D.s + T.Pc * T.c * D.B) / (T.Dp D.t * √D.s)

/-- The unadjusted tests of II.3: no diagonal correction, `a + b = 1`, `c > 0`, and `r = 6` or
`r = 7` (`main.tex` lines 1406–1408). -/
structure IsPlain : Prop where
  /-- Eight or seven retained columns. -/
  r_eq : T.r = 6 ∨ T.r = 7
  /-- `a + b = 1`. -/
  add_eq : T.a + T.b = 1
  /-- `c > 0`. -/
  c_pos : 0 < T.c
  /-- No diagonal correction. -/
  p_eq : T.p = 0

end TestCoeffs

/-- The test (E.10) of chapter II.2: `r = 7`, `a = b = .5`, `c = 1.55`, `ℓ = 1`. -/
noncomputable def firstTest : TestCoeffs where
  r := 7
  a := 0.5
  b := 0.5
  c := 1.55
  ℓ := 1
  kZ := 0
  p := 0

/-- The test (E.10) has no diagonal correction. -/
theorem firstTest_isPlain : firstTest.IsPlain where
  r_eq := Or.inr rfl
  add_eq := by norm_num [firstTest]
  c_pos := by norm_num [firstTest]
  p_eq := rfl

/-- The test of chapter II.5 (`main.tex` lines 1930–1956): `r = 7`, `a = .56`, `b = .44`,
`k_Z = 79/42` and `p_i = η (1 / x_i - 1)` with `η = .08 min(x_7, .16)`. For `x_7 = 0` all `p_i`
vanish. -/
noncomputable def stressTest (x : Fin 7 → ℝ) : TestCoeffs where
  r := 7
  a := 0.56
  b := 0.44
  c := 1.55
  ℓ := 1
  kZ := 79 / 42
  p := fun i => 0.08 * min (x 6) 0.16 * (1 / x i - 1)

/-- The tests of chapter II.6 (`main.tex` lines 2309–2324): `r = 6`, `a = .60`, `b = .40`,
`k_Z = 14/9` and `p_i = τ (1 / x_i - 1)`. -/
noncomputable def sevenTest (τ : ℝ) (x : Fin 7 → ℝ) : TestCoeffs where
  r := 6
  a := 0.60
  b := 0.40
  c := 1.55
  ℓ := 1
  kZ := 14 / 9
  p := fun i => τ * (1 / x i - 1)

section Test

variable {k : ℕ}

/-- The diagonal map `e_i ↦ m_i e_i` of the source. -/
noncomputable def sourceDiag (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
    (m : Fin 7 → ℝ) : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  ∑ i, m i • (innerSL ℝ (e i)).smulRight (e i)

/-- The function `F - χ u` of `W = Y_{F - χ u} + (∂u) Lᵗ`, for `F = (aA + Z) ξ / √s + c ū / √s` and
`χ = χ₀ + ℓ (V · ū)` (`main.tex` lines 1214–1217, 1292–1296 and 2313–2321). -/
noncomputable def testField (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (x : Fin 7 → ℝ) (T : TestCoeffs) :
    EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => normalizedHarmonic u (sourceDiag e (fun i => T.a + T.p i) ξ)
    + (T.c / √(firstHarmonicMass u)) • sphereAverage u
    - (T.χ₀ (sixScalars u x) + T.ℓ * ⟪normalizedHarmonic u ξ, sphereAverage u⟫) • u ξ

/-- The matrix `L = (b A + k_Z Z) / √s` of `W = Y_{F - χ u} + (∂u) Lᵗ`. -/
noncomputable def testMatrix (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (T : TestCoeffs) :
    EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (normalizedHarmonic u).comp (sourceDiag e fun i => T.b + T.kZ * T.p i)

/-- `H^{[r]}(W)` for the test array `W` with coefficients `T` and shift `h = 25/4`. The array
`T_full` of II.3, with the subtraction of `Y_{Zξ} + k_Z C_Z` in II.5 and II.7, is `-√s W`. -/
noncomputable def testTrace (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (x : Fin 7 → ℝ)
    (T : TestCoeffs) : ℝ :=
  reducedTrace (d := 6) T.r (hShift 6) u (testField u e x T) (testMatrix u e T)

end Test

end HarmonicMap
