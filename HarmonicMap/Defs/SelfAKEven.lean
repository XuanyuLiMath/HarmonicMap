module

public import HarmonicMap.Defs.SelfAK

/-!
# Even first-mode terms after taking the mean

III.5A.3 of `main.tex`. The radius is r. The mean matrix v is not normalized.
The trace deviation H is measured from h₀.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The diagonal potential on the symmetric coefficient. -/
noncomputable def selfAKV (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  let k := 1 + 0.10 * x
  let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
  let D := r * (39.6812 - 9.8865 * x)
  let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
  (-6) * lam - D + 0.75 * V₀

/-- The lower bound (5A.3) in units of the radius. -/
noncomputable def selfAKEvenTerms (v S N : 𝕄) (h p t : ℝ) : ℝ :=
  let M := (Real.sqrt 24 / 4) • ((54 : ℝ) • v)
  let m := fun A D : 𝕄 => (A * M * Dᵀ).trace
  (54 - 0.005 * 54 ^ 2) * ‖v‖ ^ 2 +
    t * (0.27 * (v * Sᵀ).trace - 0.0335 * ‖S‖ ^ 2) +
    ((1 + 0.002 * t) * m S S + 2 * (1 - t / 600) * m N S + m N N - 0.216 * m S v -
      54 * h * ((1 + 0.005 * t) * (v * Sᵀ).trace - 0.54 * ‖v‖ ^ 2) -
      0.684 * p ^ 2 * (‖S‖ ^ 2 + ‖N‖ ^ 2 + h ^ 2))

/-- Diagonal terms of (W7) with (5A.3) added. -/
noncomputable def selfAKEvenRaw (v S N : 𝕄) (h p r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  let k := 1 + 0.10 * x
  let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
  let D := r * (39.6812 - 9.8865 * x)
  let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
  let Vₙ := (-4) * lam - D + V₀
  let t := r * (26.775 + 3.519 * x - 0.14025 * x ^ 2)
  selfAKV r * ‖S‖ ^ 2 + Vₙ * ‖N‖ ^ 2 - D * h ^ 2 + r * selfAKEvenTerms v S N h p t

/-- The three remaining potentials in (AK2), including the negative part of each E. -/
noncomputable def selfAKEvenBound (R N : 𝕄) (H p r : ℝ) : ℝ :=
  let s := r ^ 2
  let x := 1 - s
  let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
  let C := 26.67 + 37.27 * s + 2.72 * s * x - (29.795 + q) * r - 9.887 * r ^ 3
  let Cₙ := 38.98 + 43.33 * s + 3.58 * s * x -
    (29.795 + 8.24 * p + 0.684 * p ^ 2) * r - 9.887 * r ^ 3
  C * ‖R‖ ^ 2 + Cₙ * ‖N‖ ^ 2 - (50.2 + 13.5 * s) * (‖R‖ ^ 2 + ‖N‖ ^ 2 + H ^ 2)

/-- The integrand in (4A.4), excluding the constant cost. -/
noncomputable def selfAKTraceTerm (H h₀ p r : ℝ) : ℝ :=
  let s := r ^ 2
  let x := 1 - s
  let D := r * (39.6812 - 9.8865 * x)
  (50.2 + 13.5 * s - D - 3.075 * r + 0.684 * (1 - p ^ 2) * r) * H ^ 2 +
    2 * 9.8865 * h₀ * (r * x * H)

/-- The coefficient of the squared norm of the mean before absorbing the mixed term. -/
noncomputable def selfAKMeanTerm (h p r : ℝ) : ℝ :=
  let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
  39.42 * r + selfAKV r + 0.2365 * V₀ - 0.594 * 54 * (r * h) -
    (0.784 * r + 0.002 * V₀) * (6.364 * p) - 0.684 * p ^ 2 * r

/-- Half the mixed term involving the symmetric deviation, up to zero-mean terms. -/
noncomputable def selfAKMixedTerm (v R : 𝕄) (h₀ r : ℝ) : ℝ :=
  let M := (Real.sqrt 24 / 4) • ((54 : ℝ) • v)
  let w := (0.005 - 0.0025 * 54 * h₀) • v +
    (0.002 : ℝ) • (v * M - ((v * M).trace / 6) • (1 : 𝕄))
  let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
  (selfAKV r + 0.0965 * V₀) * (v * Rᵀ).trace + V₀ * (w * Rᵀ).trace

/-- Terms annihilated by the radius-weighted mean constraints. -/
noncomputable def selfAKCenteredTerm (v R : 𝕄) (H h₀ p r : ℝ) : ℝ :=
  let M := (Real.sqrt 24 / 4) • ((54 : ℝ) • v)
  1.784 * (r * (v * M * Rᵀ).trace) - (54 * h₀ + 1.368 * p ^ 2) * (r * (v * Rᵀ).trace) -
    2 * (39.6812 + 0.684 * p ^ 2) * h₀ * (r * H)

end HarmonicMap
