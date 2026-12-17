module

public import HarmonicMap.FiveSphere.Gram
public import HarmonicMap.FiveSphere.RootSum
public import HarmonicMap.FiveSphere.Rounding

/-!
# The bounds computed by the box test

`main.tex` lines 689–777: for data whose parameters `(r, σ, f / r)` lie in the box, the numbers
computed by `FiveBox.sums`, `FiveSums.massAll`, `FiveSums.massRest` and `FiveBox.loss` bound the
corresponding real quantities.
-/

@[expose] public section

namespace HarmonicMap

/-- The lists `p`, `v` are increasing and bound the partial sums of `σ` from below. -/
structure FiveSums.Below (P : FiveSums) (σ : Fin 6 → ℝ) : Prop where
  /-- bound for the first entry -/
  p1 : (P.p1 : ℝ) ≤ boxUnit * σ 0
  /-- bound for the first two entries -/
  p2 : (P.p2 : ℝ) ≤ boxUnit * (σ 0 + σ 1)
  /-- bound for the first three entries -/
  p3 : (P.p3 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2)
  /-- bound for the first four entries -/
  p4 : (P.p4 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3)
  /-- bound for the first five entries -/
  p5 : (P.p5 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4)
  /-- bound for all entries -/
  p6 : (P.p6 : ℝ) ≤ boxUnit * (σ 0 + σ 1 + σ 2 + σ 3 + σ 4 + σ 5)
  /-- the list `p` increases -/
  p_mono : P.p1 ≤ P.p2 ∧ P.p2 ≤ P.p3 ∧ P.p3 ≤ P.p4 ∧ P.p4 ≤ P.p5 ∧ P.p5 ≤ P.p6
  /-- bound for the second entry -/
  v1 : (P.v1 : ℝ) ≤ boxUnit * σ 1
  /-- bound for entries two and three -/
  v2 : (P.v2 : ℝ) ≤ boxUnit * (σ 1 + σ 2)
  /-- bound for entries two to four -/
  v3 : (P.v3 : ℝ) ≤ boxUnit * (σ 1 + σ 2 + σ 3)
  /-- bound for entries two to five -/
  v4 : (P.v4 : ℝ) ≤ boxUnit * (σ 1 + σ 2 + σ 3 + σ 4)
  /-- bound for entries two to six -/
  v5 : (P.v5 : ℝ) ≤ boxUnit * (σ 1 + σ 2 + σ 3 + σ 4 + σ 5)
  /-- the list `v` increases -/
  v_mono : P.v1 ≤ P.v2 ∧ P.v2 ≤ P.v3 ∧ P.v3 ≤ P.v4 ∧ P.v4 ≤ P.v5

namespace FiveSphereData

variable {r ρ η ω y : ℝ} {σ a t p g : Fin 6 → ℝ} {X : FiveBox} {s : ℕ}

/-- `R ≤ ρ` (`main.tex` line 696). -/
theorem rhoLo_le (h : FiveSphereData r ρ η ω y σ a t p g) (hX : X.Mem r (σ 0) (r - 7 * ρ)) :
    (X.rhoLo : ℝ) ≤ boxUnit * ρ := by
  sorry

/-- `f ≤ F_*` (`main.tex` line 696). -/
theorem le_fHi (h : FiveSphereData r ρ η ω y σ a t p g) (hX : X.Mem r (σ 0) (r - 7 * ρ)) :
    boxUnit * (r - 7 * ρ) ≤ X.fHi := by
  sorry

/-- `ρ ≤ r (1 - j) / 7 ≤ S` at the right end of the `r`-interval. -/
theorem rho_le_rhoHi (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) : boxUnit * ρ ≤ X.rhoHi X.b := by
  sorry

/-- `M₀` is at most its bound at the right end of the `r`-interval (`main.tex` lines 707–709). -/
theorem reserve_le_box (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    boxUnit * (∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ))
      ≤ (X.reserve X.b : ℝ) - (boxUnit + s) := by
  sorry

/-- The rows with the total expense bound `σ_1 + ⋯ + σ_i` (`main.tex` lines 713–728). -/
theorem totalRow_le (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) {i : ℕ} (hi : i ≤ 6) :
    (X.totalRow i : ℝ) ≤ boxUnit * ∑ j : Fin 6 with j.val < i, σ j := by
  sorry

/-- The rows with the expense `M₀` bound `σ_2 + ⋯ + σ_{i+1}` (`main.tex` lines 718–728). -/
theorem restRow_le (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) {i : ℕ} (hi : i ≤ 5) :
    (X.restRow s i : ℝ) ≤ boxUnit * ∑ j : Fin 5 with j.val < i, σ j.succ := by
  sorry

/-- The two lists of the test bound the partial sums (`main.tex` lines 724–728). -/
theorem sums_below (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    (X.sums s).Below σ := by
  sorry

/-- No partial sum exceeds the average bound (`main.tex` lines 729–731). -/
theorem tooLarge_eq_false (h : FiveSphereData r ρ η ω y σ a t p g)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) {P : FiveSums} (hP : P.Below σ) :
    P.tooLarge X.u (boxUnit - X.rhoLo) = false := by
  sorry

/-- `𝓑(p) ≤ (25 / 36) (∑ √σ_i)²` (`main.tex` lines 669–687). -/
theorem massAll_le (h : FiveSphereData r ρ η ω y σ a t p g) {P : FiveSums} (hP : P.Below σ) :
    (P.massAll : ℝ) ≤ boxUnit * (25 / 36 * (∑ i, √(σ i)) ^ 2) := by
  sorry

/-- `𝓑(v) ≤ (25 / 36) (∑_{i ≥ 2} √σ_i)²` (`main.tex` lines 669–687). -/
theorem massRest_le (h : FiveSphereData r ρ η ω y σ a t p g) {P : FiveSums} (hP : P.Below σ) :
    (P.massRest : ℝ) ≤ boxUnit * (25 / 36 * (∑ i : Fin 5, √(σ i.succ)) ^ 2) := by
  sorry

/-- The quantities subtracted in `eq:momentfive` are at most `loss` (`main.tex` lines 756–760). -/
theorem le_loss (h : FiveSphereData r ρ η ω y σ a t p g) (hr : 0 < r)
    (hX : X.Mem r (σ 0) (r - 7 * ρ)) (hs : (s : ℝ) ≤ boxUnit * t 0) :
    boxUnit * (σ 0 + 12 / 5 * (r - 7 * ρ) + √(2 * σ 0 * (r - 7 * ρ))
      + √(252 / 5 * (1 - ρ)
          * min ((r - 7 * ρ) / 9) ((∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ)) / 59)))
      ≤ X.loss s := by
  sorry

end FiveSphereData

end HarmonicMap
