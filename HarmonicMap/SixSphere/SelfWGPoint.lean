module

public import HarmonicMap.SixSphere.SelfWGThirteen
public import HarmonicMap.SixSphere.SelfWGOperator
public import HarmonicMap.SixSphere.SelfWGPair
public import HarmonicMap.SixSphere.SelfWGEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The signed first-mode pairing with constant strong charge

III.4G.1–3 of `main.tex`. All parity weights are eliminated at the same pair of
opposite heights. The two scalar mean inputs may be absolute values.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- (WH13) and (FI27) together, without auxiliary splitting parameters. -/
theorem self_wg_point {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B D : Fin 6 → V) (E O : V) (j : 𝔽) (x r R l p P s J g t a w e f : ℝ)
    (hx : 0 ≤ x) (hr : 0 < r) (he : r ^ 2 = 1 - x) (hR : 0 ≤ R) (hl : 0 ≤ l)
    (hl' : l ≤ 0.1) (hp : p ^ 2 ≤ 1)
    (hb : P + R + 1.63 * l ≤ 1 - 0.429 * p ^ 2)
    (hs : 0 ≤ s) (hsp : s ≤ 5.13 * P) (hsg : s ≤ 0.60 * g)
    (hj : ‖j‖ ^ 2 / 0.1104 ≤ min P (1.44 * s))
    (hJ : J ^ 2 ≤ min (selfWJA r * s) (selfWJB r * P))
    (ha : a ^ 2 = l * x) (hw : w ^ 2 ≤ selfWGRho x * R) :
    let L := 10 * l
    let W := 15.375 - 10 / (1 + 5.5 * P)
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let h := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    let U := (62.5 * (a - w) * ⟪E + O, ∑ i, (j i : ℝ) • B i⟫ +
      62.5 * (-a - w) * ⟪O - E, ∑ i, (j i : ℝ) • D i⟫) / 2
    let F := (22.875 + (selfWHOnePhi (1 - x) - 28.65) + 3.65 * s - selfWDHO x s +
      5.23 * s + 8.88 * (A - s)) * ‖E‖ ^ 2 +
      (40.225 + 6 * s - selfWDHE x + 12 * t - 14 * s) * ‖O‖ ^ 2
    A ≤ t →
    8.62 * r * p * (‖E‖ ^ 2 + ‖O‖ ^ 2) +
      (selfWHTenD false x R l * ‖E‖ ^ 2 + selfWHTenD true x R l * ‖O‖ ^ 2 +
        2 * selfWHTenK x R l * ‖E‖ * ‖O‖) +
      (J / Real.sqrt 6 * e * ‖E‖ + J / Real.sqrt 6 * f * ‖O‖) + U ≤
    F + ((W + 6 * s) * e ^ 2 + 36 * s * f ^ 2) +
      h * (((∑ i, ‖B i‖ ^ 2) + ∑ i, ‖D i‖ ^ 2) / 2) := by
  intro L W A h U F ht
  have hx' : x ≤ 1 := by linarith only [he, sq_nonneg r]
  have hL : 0 ≤ L := by unfold L; positivity
  have hL' : L ≤ 1 := by unfold L; linarith only [hl']
  have hl₀ : l ≤ 0.1 * L := by unfold L; linarith only
  have hg : 0 ≤ g := by linarith only [hs, hsg]
  have hj₀ : 0 ≤ ‖j‖ ^ 2 / 0.1104 := by positivity
  have hjP := (le_min_iff.mp hj).1
  have hP := hj₀.trans hjP
  have hj' : ‖j‖ ^ 2 ≤ 0.1104 * P := by
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num)).mp hjP
  have h₀ : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2 := by linarith only [hb, sq_nonneg p]
  have h₁ : P + R + 0.44 * L ≤ 1 - 0.429 * p ^ 2 + 0.277 * L := by
    unfold L
    linarith only [hb]
  have h₂ : J ^ 2 ≤ 7090 * s := by
    refine (le_min_iff.mp hJ).1.trans (mul_le_mul_of_nonneg_right ?_ hs)
    linarith only [(self_wj_two hr.le hx he).1]
  obtain ⟨τ, υ, hτ, hυ, hτυ, hE, hO⟩ :=
    self_wg_thirteen hx he hR hl hl' h₀ hs hj₀ hj hr hsp hJ
  obtain ⟨hh, hc, ho⟩ := self_wg_operator E O x R l ‖j‖ a w s τ υ P L p g hx hx' ha hw hs
    hτ hυ hτυ hP hR hl hl₀ hL hL' hp hg hsg hj' h₁
  have hu := self_wg_pair B D E O j a w _ _ hh hc ho
  exact self_wg_envelope x r R l p P s _ J g L t τ υ ‖E‖ ‖O‖ e f U _ hx' hR hL hg hP hs
    hsg hsp h₂ ht hτ hυ hτυ hE hO hu

end HarmonicMap
