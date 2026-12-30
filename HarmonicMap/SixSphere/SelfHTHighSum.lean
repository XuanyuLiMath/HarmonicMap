module

public import HarmonicMap.SixSphere.SelfHTHighRow
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the high potential in (HT)

III.5B.2 of `main.tex`. Sum only the three convergent angular
series. Place each of the exceptional costs at its own degree.
-/

public section

namespace HarmonicMap

/-- Angular degree four has index zero in each of the three series. -/
theorem self_ht_high_sum {M C P L : ℕ → ℝ} {r K₀ Y E R : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hk : K₀ ≤ 7.114) (hm : ∀ n, 0 ≤ M n)
    (hpl : ∀ n, P n + L n ≤ M n) (hl : ∀ n, 0 ≤ L n)
    (hc : ∀ n, C n = M n + ((n : ℝ) + 7) * L n - ((n : ℝ) + 5) * P n)
    (hM : HasSum M Y) (hC : HasSum C R)
    (hE : HasSum (fun n : ℕ => ((n : ℝ) + 4) * (n + 8) * M n) E) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    let K := 114.3 - 171.5 * r + 143 * s
    (K + 72.4 * s) * Y + (12 * lam * L 0 + 100 * r * M 0) + 160 * r * M 1 ≤
      A * (E - 5 * Y) + lam * (R - 5 * Y) - (D₀ + Real.sqrt 20 * K₀ * r + 17.43) * Y := by
  intro s x k lam A D₀ K
  have h₄ := hasSum_ite_eq (0 : ℕ) (12 * lam * L 0 + 100 * r * M 0)
  have h₅ := hasSum_ite_eq (1 : ℕ) (160 * r * M 1)
  have hu := ((hM.mul_left (K + 72.4 * s)).add h₄).add h₅
  have hw := (((hE.sub (hM.mul_left 5)).mul_left A).add
    ((hC.sub (hM.mul_left 5)).mul_left lam)).sub
      (hM.mul_left (D₀ + Real.sqrt 20 * K₀ * r + 17.43))
  refine hasSum_le ?_ hu hw
  intro n
  have h := self_ht_high_row (i := n + 4) (by omega) hr hr' hk (hm n) (hpl n) (hl n)
    (by push_cast; linarith only [hc n] : C n = M n +
      (((n + 4 : ℕ) : ℝ) + 3) * L n - (((n + 4 : ℕ) : ℝ) + 1) * P n)
  dsimp only at h ⊢
  change (K + 72.4 * s) * M n +
    (if n + 4 = 4 then 12 * lam * L n + 100 * r * M n else 0) +
    (if n + 4 = 5 then 160 * r * M n else 0) ≤
    A * ((((n + 4 : ℕ) : ℝ) * (((n + 4 : ℕ) : ℝ) + 4) - 5) * M n) +
    lam * (C n - 5 * M n) - (D₀ + Real.sqrt 20 * K₀ * r + 17.43) * M n at h
  simp only [show n + 4 = 4 ↔ n = 0 by omega, show n + 4 = 5 ↔ n = 1 by omega] at h
  push_cast at h
  split_ifs at h ⊢ <;> first | omega | (subst_vars; linarith only [h])

end HarmonicMap
