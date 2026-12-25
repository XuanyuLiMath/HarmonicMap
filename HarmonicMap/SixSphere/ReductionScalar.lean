module

public import HarmonicMap.Defs.SixSphere

/-!
# II.4: the scalar inequalities behind the reduced bounds

`main.tex` lines 1677–1917 (II.4) and the certificates of (E.14)–(E.16). These are the real-number
facts that close the reduced comparison once the geometric and spectral estimates have produced the
lower bound of the test sum. They are pure inequalities in the variables

* `z` (`= t / s`), `d` (`= spread x`), `T` (`= .308 A_* d`, the spread gain), `E` (an auxiliary
  even-degree cost), and `y` (`= z e_*`).

The constants are those of the three rows A, B, C of the reduced argument.
-/

@[expose] public section

namespace HarmonicMap

/-- Lower bounds for the spread-gain term `.308 A_* d = .308 (21 d / (9 + 23 d)) d`
(`main.tex` line 1371 for `A_*`). On `d ≥ .4` it is at least `.142142 d`; on `d ≥ .2` at least
`.0951104 d`; on `d ≤ .2` at least `.4755 d²`. The bridge uses `.308 · .4615 = .142142`,
`.308 · .3088 = .0951104` and `.4755 · (9 + 23 d) ≤ 6.468` for `d ≤ .2`. -/
theorem reduced_gain_lower (x : Fin 7 → ℝ) (hd : 0 ≤ spread x) :
    (0.4 ≤ spread x → 0.142142 * spread x ≤ 0.308 * spreadGain x * spread x) ∧
      (0.2 ≤ spread x → 0.0951104 * spread x ≤ 0.308 * spreadGain x * spread x) ∧
      (spread x ≤ 0.2 → 0.4755 * spread x ^ 2 ≤ 0.308 * spreadGain x * spread x) := by
  have hden : (0 : ℝ) < 9 + 23 * spread x := by linarith
  refine ⟨fun h4 => ?_, fun h2 => ?_, fun hle => ?_⟩
  · have hsg : (0.4615 : ℝ) ≤ spreadGain x := by
      rw [spreadGain, le_div_iff₀ hden]; linarith
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hsg)]
  · have hsg : (0.3088 : ℝ) ≤ spreadGain x := by
      rw [spreadGain, le_div_iff₀ hden]; linarith
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hsg)]
  · have hform : 0.308 * spreadGain x * spread x = 6.468 * spread x ^ 2 / (9 + 23 * spread x) := by
      rw [spreadGain]; field_simp; ring
    rw [hform, le_div_iff₀ hden]
    nlinarith [mul_nonneg (sq_nonneg (spread x)) (show (0 : ℝ) ≤ 2.1885 - 10.9365 * spread x by
      linarith)]

/-- Row A/B exclusion on large spread: for `0 < z`, `.4 ≤ d ≤ 1.35`, `.142142 d ≤ T` and the two
admissible values of the even cost `E`, the reduced lower bound with projection `P = .0337 + .0278
z` is strictly positive (`main.tex` lines 1719–1724, row A). -/
theorem reducedRowA_pos_spread {z d T E : ℝ} (hz : 0 < z) (hd : 0.4 ≤ d) (hd' : d ≤ 1.35)
    (hT : 0.142142 * d ≤ T)
    (hE : E = 0 ∨ E = (1.1482 * z + 2.9481 * d - 1.4673) / 8) :
    0 < 0.55486 * z ^ 2 - 0.2440 * z - 0.01841 + 0.155625 * d + T - 0.0376875 * (d * z)
      - z * (0.0337 + 0.0278 * z) - z * E := by
  rcases hE with rfl | rfl
  · nlinarith [sq_nonneg (z - 0.35), mul_nonneg hz.le (by linarith : (0 : ℝ) ≤ 1.35 - d), hT, hz,
      hd]
  · nlinarith [sq_nonneg (z - 0.15 - 0.53 * d),
      mul_nonneg (by linarith : (0 : ℝ) ≤ d - 0.4) (by linarith : (0 : ℝ) ≤ 1.35 - d),
      mul_nonneg hz.le (by linarith : (0 : ℝ) ≤ d), hT, hz, hd]

/-- Row A exclusion on large energy: for `.72 ≤ z ≤ 1.6`, `0 ≤ d ≤ .4`, `0 ≤ T` and the two values
of `E`, the reduced lower bound with `P = .0337 + .0278 z` is strictly positive (`main.tex` lines
1719–1724, row A). -/
theorem reducedRowA_pos_energy {z d T E : ℝ} (hz : 0.72 ≤ z) (hz' : z ≤ 1.6) (hd : 0 ≤ d)
    (hd' : d ≤ 0.4) (hT : 0 ≤ T)
    (hE : E = 0 ∨ E = (1.1482 * z + 2.9481 * d - 1.4673) / 8) :
    0 < 0.55486 * z ^ 2 - 0.2440 * z - 0.01841 + 0.155625 * d + T - 0.0376875 * (d * z)
      - z * (0.0337 + 0.0278 * z) - z * E := by
  rcases hE with rfl | rfl
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z) (by linarith : (0 : ℝ) ≤ z - 0.72),
      mul_nonneg hd (by linarith : (0 : ℝ) ≤ 1.6 - z), hT, hz, hd']
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z) (by linarith : (0 : ℝ) ≤ z - 0.72),
      mul_nonneg (by linarith : (0 : ℝ) ≤ z - 0.72) (by linarith : (0 : ℝ) ≤ 0.4 - d), hT, hz, hd]

/-- Row B exclusion on large spread: for `0 < z`, `.2 ≤ d ≤ .4`, `.0951104 d ≤ T` and the two values
of `E`, the reduced lower bound with `P = .0196 z` is strictly positive (`main.tex` lines 1719–1724,
row B). -/
theorem reducedRowB_pos_spread {z d T E : ℝ} (hz : 0 < z) (hd : 0.2 ≤ d) (hd' : d ≤ 0.4)
    (hT : 0.0951104 * d ≤ T)
    (hE : E = 0 ∨ E = (1.1482 * z + 2.9481 * d - 1.4673) / 8) :
    0 < 0.55486 * z ^ 2 - 0.2440 * z - 0.01841 + 0.155625 * d + T - 0.0376875 * (d * z)
      - z * (0.0196 * z) - z * E := by
  rcases hE with rfl | rfl
  · nlinarith [sq_nonneg (z - 0.232 - 0.035 * d),
      mul_nonneg hz.le (by linarith : (0 : ℝ) ≤ 0.4 - d),
      mul_nonneg (by linarith : (0 : ℝ) ≤ d - 0.2) (by linarith : (0 : ℝ) ≤ 0.4 - d), hT, hz, hd]
  · nlinarith [sq_nonneg (z - 0.2 - 0.25 * d),
      mul_nonneg hz.le (by linarith : (0 : ℝ) ≤ 0.4 - d),
      mul_nonneg (by linarith : (0 : ℝ) ≤ d - 0.2) (by linarith : (0 : ℝ) ≤ 0.4 - d), hT, hz, hd]

/-- Row B exclusion on large energy: for `.54 ≤ z ≤ .72`, `0 ≤ d ≤ .2`, `0 ≤ T` and the two values
of `E`, the reduced lower bound with `P = .0196 z` is strictly positive (`main.tex` lines 1719–1724,
row B). -/
theorem reducedRowB_pos_energy {z d T E : ℝ} (hz : 0.54 ≤ z) (hz' : z ≤ 0.72) (hd : 0 ≤ d)
    (hd' : d ≤ 0.2) (hT : 0 ≤ T)
    (hE : E = 0 ∨ E = (1.1482 * z + 2.9481 * d - 1.4673) / 8) :
    0 < 0.55486 * z ^ 2 - 0.2440 * z - 0.01841 + 0.155625 * d + T - 0.0376875 * (d * z)
      - z * (0.0196 * z) - z * E := by
  rcases hE with rfl | rfl
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z) (by linarith : (0 : ℝ) ≤ z - 0.54),
      mul_nonneg hd (by linarith : (0 : ℝ) ≤ 1.6 - z), hT, hz, hd']
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z) (by linarith : (0 : ℝ) ≤ z - 0.54),
      mul_nonneg (by linarith : (0 : ℝ) ≤ z - 0.54) (by linarith : (0 : ℝ) ≤ 0.2 - d), hT, hz, hd]

/-- Row C, first conclusion `z < .32`. From the reduced inequality `hS ≤ 0` with `.4755 d² ≤ T`,
`0 ≤ d`, `0 < z ≤ .54`, `0 ≤ y` (`y = z e_*`), the value `z ≥ .32` would make the left side strictly
positive (`main.tex` lines 1905–1914, row C). -/
theorem reducedRowC_z_lt {z d T y : ℝ} (hd : 0 ≤ d) (hz : 0 < z) (hz' : z ≤ 0.54)
    (hy : 0 ≤ y) (hT : 0.4755 * d ^ 2 ≤ T)
    (hS : 0.73981 * z ^ 2 - 0.10534 * z - 0.02455 - 0.0765 * d + T - 0.04359 * (d * z)
      - 0.0283 * z ^ 2 + 11 * y ≤ 0) :
    z < 0.32 := by
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonneg hz.le (by linarith : (0 : ℝ) ≤ z - 0.32), sq_nonneg (d - 0.11),
    mul_nonneg hd (by linarith : (0 : ℝ) ≤ 0.54 - z), hT, hy, hS, hd]

/-- Row C, second conclusion `z e_* < .0036`. From the same inequality `hS ≤ 0` the even cost `y`
is at most `.0036` (`main.tex` lines 1828–1833, row C). -/
theorem reducedRowC_mean_lt {z d T y : ℝ} (hd : 0 ≤ d) (hz' : z ≤ 0.54)
    (hT : 0.4755 * d ^ 2 ≤ T)
    (hS : 0.73981 * z ^ 2 - 0.10534 * z - 0.02455 - 0.0765 * d + T - 0.04359 * (d * z)
      - 0.0283 * z ^ 2 + 11 * y ≤ 0) :
    y < 0.0036 := by
  nlinarith [sq_nonneg (z - 0.074), sq_nonneg (d - 0.11),
    mul_nonneg hd (by linarith : (0 : ℝ) ≤ 0.54 - z), hT, hS, hz', hd]

/-- The reciprocal-weight bound for `r_φ`. For `β ∈ {3/10, 2/5}`, `0 < μ ≤ 1` and `1/μ ≤ α ≤
1.1402`, with `G = .36 + 1.06125 β`, `L = 58.125 β`, `W = 11.16 + 32.73 β`, the weight `(28 G μ + L
α) / (2 W)` lies in `[.85, 1]` (`main.tex` lines 1705–1706 and 1752–1755). -/
theorem reduced_rphi_bounds {β μ α : ℝ} (hβ : β = 3 / 10 ∨ β = 2 / 5) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hα0 : 1 / μ ≤ α) (hα1 : α ≤ 1.1402) :
    0.85 ≤ (28 * (0.36 + 1.06125 * β) * μ + 58.125 * β * α) / (2 * (11.16 + 32.73 * β))
      ∧ (28 * (0.36 + 1.06125 * β) * μ + 58.125 * β * α) / (2 * (11.16 + 32.73 * β)) ≤ 1 := by
  have hαμ : 1 ≤ α * μ := by rw [div_le_iff₀ hμ0] at hα0; linarith
  rcases hβ with rfl | rfl
  · have hW : (0 : ℝ) < 2 * (11.16 + 32.73 * (3 / 10)) := by norm_num
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hW]
      nlinarith [sq_nonneg (μ - 0.94), mul_nonneg (by norm_num : (0 : ℝ) ≤ 17.4375)
        (by linarith : (0 : ℝ) ≤ α * μ - 1), hμ0, hμ1]
    · rw [div_le_iff₀ hW]
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 17.4375) (by linarith : (0 : ℝ) ≤ 1.1402 - α),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 18.9945) (by linarith : (0 : ℝ) ≤ 1 - μ), hμ0, hμ1]
  · have hW : (0 : ℝ) < 2 * (11.16 + 32.73 * (2 / 5)) := by norm_num
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hW]
      nlinarith [sq_nonneg (μ - 0.94), mul_nonneg (by norm_num : (0 : ℝ) ≤ 23.25)
        (by linarith : (0 : ℝ) ≤ α * μ - 1), hμ0, hμ1]
    · rw [div_le_iff₀ hW]
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 23.25) (by linarith : (0 : ℝ) ≤ 1.1402 - α),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 21.966) (by linarith : (0 : ℝ) ≤ 1 - μ), hμ0, hμ1]

end HarmonicMap
