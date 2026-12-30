module

public import HarmonicMap.Defs.SelfNG
public import HarmonicMap.Defs.SelfLF
public import HarmonicMap.Defs.SelfLC

/-!
# The high products with the derivative on the shift

III.7B.5 of `main.tex`. Each pair gives the coefficients
of a radial polynomial and its weighted derivative. The
factor −t on the latter is common to all rows.
-/

@[expose] public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The dual coefficient of H on the two vector inputs. -/
noncomputable def selfNJH (B V t : ℝ) : ℝ :=
  (43 + 83.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) * B + (40 + 112 * t ^ 2) * V

/-- The dual coefficient of A on the two vector inputs. -/
noncomputable def selfNJA (B V t : ℝ) : ℝ :=
  selfLCNu t * ((85 - 59.5 * t ^ 2 - 54 * (t ^ 2) ^ 2) * B + (88 - 112 * t ^ 2) * V)

/-- The hY row of (EV13). -/
noncomputable def selfNJHY (B V t : ℝ) : ℝ × ℝ :=
  (selfLFU B V t + selfNJH B V t,
    2 * selfLFD B V t)

/-- The RY row of (EV13). -/
noncomputable def selfNJRY (B V t : ℝ) : ℝ × ℝ :=
  ((1 + selfLCNu t) * selfLFU B V t + 12 * selfLFM B V t + 7 * selfNJH B V t +
      selfNJA B V t,
    (14 - 2 * selfLCNu t) * selfLFD B V t)

/-- The RA row of (EV13). -/
noncomputable def selfNJRA (B V t : ℝ) : ℝ × ℝ :=
  (selfLFU B V t - selfNJH B V t + selfLCNu t / 45 * (selfLFU B V t + 20 * selfLFM B V t) +
      1 / 5 * selfNJA B V t,
    (-2 - 2 / 5 * selfLCNu t) * selfLFD B V t)

/-- The RN row of (EV13). -/
noncomputable def selfNJRN (B V t : ℝ) : ℝ × ℝ :=
  (selfLFU B V t - 3 * selfLFM B V t + 2 * selfNJH B V t -
      selfLCNu t / 9 * (selfLFU B V t + 5 * selfLFM B V t) - 2 / 3 * selfNJA B V t,
    (4 + 4 / 3 * selfLCNu t) * selfLFD B V t)

/-- The NY row of (EV13). -/
noncomputable def selfNJNY (B V t : ℝ) : ℝ × ℝ :=
  (selfLFU B V t + 4 * selfLFM B V t + 5 * selfNJH B V t,
    10 * selfLFD B V t)

/-- The NN row of (EV13). -/
noncomputable def selfNJNN (B V t : ℝ) : ℝ × ℝ :=
  (selfLFU B V t - selfLFM B V t,
    0)

/-- The three columns for a pair with coefficients c, d in III.7B.5. -/
noncomputable def selfNJWeights (p : ℝ × ℝ) (t : ℝ) : 𝓡 :=
  let x := t ^ 2
  let d := 2 * x * (1 - x) * p.2
  (p.1, Real.sqrt (147 / 4) * ((x - 1 / 7) * p.1 - d),
    Real.sqrt (99099 / 128) * ((x ^ 2 - 6 / 11 * x + 1 / 33) * p.1 - (2 * x - 6 / 11) * d))

/-- Contract a row of projected products with a row of signed coefficients. -/
noncomputable def selfNJDot (x y : 𝓡) : ℝ :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

end HarmonicMap
