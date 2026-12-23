module

public import P2.DefsComparisonCore

/-!
# The core of the eight-column test with a diagonal correction (II.5)

`main.tex` lines 1930–2288. The test of chapter II.5 is the array `stressTest x` with the diagonal
correction, compared through the core inequality (E.12) of `Defs/StressCore.lean` with the constants
`stressParams`. The weight `β` of the trace is `0.28` for the first row and `0.39` for the second.
`stressCore β D` bundles the test, the constants and the scalars `D` of a link.

The reciprocal `1 / (1 + w - τ z)` is replaced here by its tangent line at `u₀ = 0`, so that
`ρ₀ = 1 + δ_z z` and `ρ₁ = z / 18` (`δ_z = 61/198` for this test); this makes the trace a
polynomial, which is enough for the two rows. The remaining constants are read off `main.tex` lines
1987–2288: the projection weight `κ = 36 β`, the variance weight `σ = 5`, `V_c = 1.12 d`, the cross
weights `c_D = 1.25`, `c_E = 0.685`, the first-harmonic weight `D_F = 16.3 β`, the slope weight
`C_Z = 0.078 β`, the inverse-moment constant `C = 0.082`, the correction scale `η = 0.08 min(x_7, .16)`,
and the linear bound `D_f = 70` with `D_-' = 3 β`.
-/

@[expose] public section

namespace HarmonicMap

/-- The constants of the core inequality for the eight-column test with a diagonal correction
(`main.tex` lines 1987–2288). The reciprocal is linearised at `u₀ = 0`, so `ρ₀ = 1 + δ_z z` with
`δ_z = 61/198` and `ρ₁ = z / 18`. The weight `β` is `0.28` or `0.39`. -/
noncomputable def stressParams (β : ℝ) (D : SixHarmonics) : CoreParams where
  β := β
  ρ₀ := 1 + 61 / 198 * D.z
  ρ₁ := D.z / 18
  σ := 5
  κ := 36 * β
  C := 0.082
  Dm' := 3 * β
  Df := 70
  η := 0.08 * min (D.x 6) 0.16
  cD := 1.25
  cE := 0.685
  DF := 16.3 * β
  CZ := 0.078 * β
  Vc := 1.12 * spread D.x

/-- The test, the constants and the scalars of a link for the eight-column test with a diagonal
correction (`main.tex` lines 1930–2288). -/
noncomputable def stressCore (β : ℝ) (D : SixHarmonics) : Core :=
  ⟨stressTest D.x, stressParams β D, D⟩

end HarmonicMap
