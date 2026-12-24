module

public import HarmonicMap.Analysis.HarmonicLadder
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Ladder norm bounds for `d = 6`

`main.tex` II.B.4.  For the coordinate-multiplication ladder on `L²(S⁶)` (`HarmonicLadder 6`), the
raising and lowering parts of `x φ` satisfy, in low degrees, the sharp bounds
`(j+1)(j+5)/((2j+5)(2j+7))` (lowering) and `(j+2)(j+6)/((2j+7)(2j+9))` (raising).  The coupling
estimate (E.1.4) bounds `⟨w, x P⟩²` by the degree-three/four tail of `w` and the degree-two tail of
`P`.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap.HarmonicLadder

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {H : ℕ → Submodule ℝ 𝓗}
  {m : 𝓗 →L[ℝ] 𝓗}

/-- The energy identity for given parts, `d = 6`. -/
theorem identity6 (hm : HarmonicLadder 6 H m) {l : ℕ} {φ p q : 𝓗} (hφ : φ ∈ H (l + 1))
    (hp : p ∈ H (l + 2)) (hq : q ∈ H l) (hpq : m φ = p + q) :
    (2 * (l : ℝ) + 9) * ‖p‖ ^ 2 = ‖φ‖ ^ 2 + (2 * (l : ℝ) + 5) * ‖q‖ ^ 2 := by
  obtain ⟨p', hp', q', hq', h1, h2⟩ := hm.succ l φ hφ
  obtain ⟨rfl, rfl⟩ := hm.parts_unique (by omega) hp hq hp' hq' (hpq ▸ h1)
  push_cast at h2
  linarith

/-- Lowering bound on degree one: `‖down φ‖² ≤ (1/7) ‖φ‖²`. -/
theorem down_six_0 (hm : HarmonicLadder 6 H m) {φ p q : 𝓗} (hp : p ∈ H 2) (hq : q ∈ H 0)
    (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 1 / 7 * ‖φ‖ ^ 2 := by
  refine sq_le_of_adjoint (n := ‖m q‖) (by norm_num) ?_ ?_
  · have h1 : ⟪m φ, q⟫ = ‖q‖ ^ 2 := by
      rw [hpq, inner_add_left, hm.inner_eq_zero hp hq (by norm_num), zero_add,
        real_inner_self_eq_norm_sq]
    rw [← h1, hm.symm]
    exact real_inner_le_norm _ _
  · have := (hm.zero q hq).2
    push_cast at this
    linarith

/-- Raising bound on degree one: `‖up φ‖² ≤ (4/21) ‖φ‖²`. -/
theorem up_six_0 (hm : HarmonicLadder 6 H m) {φ p q : 𝓗} (hφ : φ ∈ H 1) (hp : p ∈ H 2)
    (hq : q ∈ H 0) (hpq : m φ = p + q) : ‖p‖ ^ 2 ≤ 4 / 21 * ‖φ‖ ^ 2 := by
  have h1 := hm.identity6 (l := 0) hφ hp hq hpq
  have h2 := hm.down_six_0 hp hq hpq
  push_cast at h1
  linarith

/-- Lowering bound on degree two: `‖down φ‖² ≤ (4/21) ‖φ‖²`. -/
theorem down_six_1 (hm : HarmonicLadder 6 H m) {φ p q : 𝓗} (hφ : φ ∈ H 2) (hp : p ∈ H 3)
    (hq : q ∈ H 1) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 4 / 21 * ‖φ‖ ^ 2 := by
  obtain ⟨p', hp', q', hq', h1, -⟩ := hm.succ 0 q hq
  refine sq_le_of_adjoint (n := ‖p'‖) (by norm_num) ?_ (hm.up_six_0 hq hp' hq' h1)
  have h2 : ⟪m φ, q⟫ = ‖q‖ ^ 2 := by
    rw [hpq, inner_add_left, hm.inner_eq_zero hp hq (by norm_num), zero_add,
      real_inner_self_eq_norm_sq]
  rw [← h2, hm.symm, h1, inner_add_right, hm.inner_eq_zero hφ hq' (by norm_num), add_zero]
  exact real_inner_le_norm _ _

/-- Raising bound on degree two: `‖up φ‖² ≤ (7/33) ‖φ‖²`. -/
theorem up_six_1 (hm : HarmonicLadder 6 H m) {φ p q : 𝓗} (hφ : φ ∈ H 2) (hp : p ∈ H 3)
    (hq : q ∈ H 1) (hpq : m φ = p + q) : ‖p‖ ^ 2 ≤ 7 / 33 * ‖φ‖ ^ 2 := by
  have h1 := hm.identity6 (l := 1) hφ hp hq hpq
  have h2 := hm.down_six_1 hφ hp hq hpq
  push_cast at h1
  linarith

/-- Lowering bound on degree three: `‖down φ‖² ≤ (7/33) ‖φ‖²`. -/
theorem down_six_2 (hm : HarmonicLadder 6 H m) {φ p q : 𝓗} (hφ : φ ∈ H 3) (hp : p ∈ H 4)
    (hq : q ∈ H 2) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 7 / 33 * ‖φ‖ ^ 2 := by
  obtain ⟨p', hp', q', hq', h1, -⟩ := hm.succ 1 q hq
  refine sq_le_of_adjoint (n := ‖p'‖) (by norm_num) ?_ (hm.up_six_1 hq hp' hq' h1)
  have h2 : ⟪m φ, q⟫ = ‖q‖ ^ 2 := by
    rw [hpq, inner_add_left, hm.inner_eq_zero hp hq (by norm_num), zero_add,
      real_inner_self_eq_norm_sq]
  rw [← h2, hm.symm, h1, inner_add_right, hm.inner_eq_zero hφ hq' (by norm_num), add_zero]
  exact real_inner_le_norm _ _

/-- Raising bound on degree three: `‖up φ‖² ≤ (32/143) ‖φ‖²`. -/
theorem up_six_2 (hm : HarmonicLadder 6 H m) {φ p q : 𝓗} (hφ : φ ∈ H 3) (hp : p ∈ H 4)
    (hq : q ∈ H 2) (hpq : m φ = p + q) : ‖p‖ ^ 2 ≤ 32 / 143 * ‖φ‖ ^ 2 := by
  have h1 := hm.identity6 (l := 2) hφ hp hq hpq
  have h2 := hm.down_six_2 hφ hp hq hpq
  push_cast at h1
  linarith

set_option linter.unusedVariables false in
/-- The scalar core of the coupling estimate (E.1.4). -/
theorem coupling_scalar {Q r a β ω ω' : ℝ} (hQ : 0 ≤ Q) (hr : 0 ≤ r) (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hω' : 0 ≤ ω') (hQ2 : Q ^ 2 ≤ 7 / 33 * ω ^ 2) (hr2 : r ^ 2 ≤ 32 / 143 * ω ^ 2) :
    (Q * a + r * β + ω' * β) ^ 2
      ≤ (18 * ω ^ 2 + 44 * ω' ^ 2) * (3 / 1400 * (8 * a ^ 2 + 30 * β ^ 2)) := by
  -- `T = c₁ a² + c₂ β²` with `c₁ = 54/175`, `c₂ = 288/385`.
  set T : ℝ := 54 / 175 * a ^ 2 + 288 / 385 * β ^ 2 with hT
  have hω2 : 0 ≤ ω ^ 2 := sq_nonneg ω
  have hTnn : 0 ≤ T := by rw [hT]; positivity
  -- Step 1: `(Qa + rβ)² ≤ ω² T` (Cauchy–Schwarz).
  have hK2 : (Q * a + r * β) ^ 2 ≤ ω ^ 2 * T := by
    have hcauchy : (54 / 175 : ℝ) * (288 / 385) * (Q * a + r * β) ^ 2
        ≤ (Q ^ 2 * (288 / 385) + r ^ 2 * (54 / 175)) * T := by
      rw [hT]
      nlinarith [sq_nonneg (Q * (288 / 385) * β - r * (54 / 175) * a)]
    have hQr : Q ^ 2 * (288 / 385) + r ^ 2 * (54 / 175)
        ≤ (54 / 175 : ℝ) * (288 / 385) * ω ^ 2 := by nlinarith [hQ2, hr2]
    nlinarith [mul_le_mul_of_nonneg_right hQr hTnn, hcauchy, hTnn]
  -- Step 2: AM–GM for the cross term `2(Qa+rβ)(ω'β)`.
  have hA : (0 : ℝ) ≤ 44 * ω' ^ 2 * T / 18 := by positivity
  have hB : (0 : ℝ) ≤ 18 * ω ^ 2 * β ^ 2 / 44 := by positivity
  have hcross : 2 * (Q * a + r * β) * (ω' * β)
      ≤ 44 * ω' ^ 2 * T / 18 + 18 * ω ^ 2 * β ^ 2 / 44 := by
    by_cases hu : (Q * a + r * β) * (ω' * β) ≤ 0
    · nlinarith [hu, hA, hB]
    · rw [not_le] at hu
      have hu2 : ((Q * a + r * β) * (ω' * β)) ^ 2
          ≤ (44 * ω' ^ 2 * T / 18) * (18 * ω ^ 2 * β ^ 2 / 44) := by
        nlinarith [mul_le_mul_of_nonneg_right hK2 (show (0 : ℝ) ≤ ω' ^ 2 * β ^ 2 by positivity)]
      have hpos : (0 : ℝ) < 44 * ω' ^ 2 * T / 18 + 18 * ω ^ 2 * β ^ 2 / 44
          + 2 * ((Q * a + r * β) * (ω' * β)) := by linarith
      nlinarith [sq_nonneg (44 * ω' ^ 2 * T / 18 - 18 * ω ^ 2 * β ^ 2 / 44), hu2, hpos, hu, hA, hB]
  -- Step 3: the gap of the constants.
  have hgap : T / 18 + β ^ 2 / 44 ≤ 3 / 1400 * (8 * a ^ 2 + 30 * β ^ 2) := by
    rw [hT]; nlinarith [sq_nonneg a, sq_nonneg β]
  -- combine.
  have hsum : (Q * a + r * β + ω' * β) ^ 2 ≤ (18 * ω ^ 2 + 44 * ω' ^ 2) * (T / 18 + β ^ 2 / 44) := by
    have h1 : (Q * a + r * β + ω' * β) ^ 2
        = (Q * a + r * β) ^ 2 + 2 * (Q * a + r * β) * (ω' * β) + (ω' * β) ^ 2 := by ring
    rw [h1]
    nlinarith [hK2, hcross]
  calc (Q * a + r * β + ω' * β) ^ 2
      ≤ (18 * ω ^ 2 + 44 * ω' ^ 2) * (T / 18 + β ^ 2 / 44) := hsum
    _ ≤ (18 * ω ^ 2 + 44 * ω' ^ 2) * (3 / 1400 * (8 * a ^ 2 + 30 * β ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hgap
        positivity

variable [∀ j, (H j).HasOrthogonalProjection]

/-- **The coupling estimate (E.1.4)**: `⟨w, x P⟩²` is bounded by the degree-three/four tail of `w`
and the degree-two tail of `P`, for `w` orthogonal to degree one. -/
theorem coupling_le (hm : HarmonicLadder 6 H m) {w P : 𝓗} (h1 : ∀ φ ∈ H 1, ⟪φ, w⟫ = 0) :
    ⟪w, m P⟫ ^ 2
      ≤ (18 * ‖(H 3).starProjection w‖ ^ 2
          + 44 * (‖w‖ ^ 2 - ‖(H 3).starProjection w‖ ^ 2))
        * (3 / 1400 * (8 * ‖(H 2).starProjection P‖ ^ 2
          + 30 * (‖P‖ ^ 2 - ‖(H 2).starProjection P‖ ^ 2))) := by
  set w3 := (H 3).starProjection w with hw3
  set w' := w - w3 with hw'd
  set P2 := (H 2).starProjection P with hP2
  set P' := P - P2 with hP'd
  have hw3mem : w3 ∈ H 3 := (H 3).starProjection_apply_mem w
  have hP2mem : P2 ∈ H 2 := (H 2).starProjection_apply_mem P
  have hwsum : w = w3 + w' := by rw [hw'd]; abel
  have hPsum : P = P2 + P' := by rw [hP'd]; abel
  -- `w'` is orthogonal to degrees three and one.
  have hw'3 : ∀ x ∈ H 3, ⟪w', x⟫ = (0 : ℝ) := fun x hx =>
    (H 3).starProjection_inner_eq_zero w x hx
  have hw'1 : ∀ x ∈ H 1, ⟪w', x⟫ = (0 : ℝ) := fun x hx => by
    rw [hw'd, inner_sub_left, real_inner_comm, h1 x hx, hm.inner_eq_zero hw3mem hx (by norm_num),
      sub_zero]
  -- `P'` is orthogonal to degree two.
  have hP'2 : ∀ x ∈ H 2, ⟪x, P'⟫ = (0 : ℝ) := fun x hx => by
    rw [hP'd, real_inner_comm]; exact (H 2).starProjection_inner_eq_zero P x hx
  -- the parts of `x w₃` and `x P₂`.
  obtain ⟨r, hr, q, hq, hmw3, -⟩ := hm.succ 2 w3 hw3mem
  obtain ⟨P3, hP3, P1, hP1, hmP2, -⟩ := hm.succ 1 P2 hP2mem
  -- the key identity.
  have heq : ⟪w, m P⟫ = ⟪q, P2⟫ + ⟪r, P'⟫ + ⟪w', m P'⟫ := by
    rw [← hm.symm w P, hwsum, map_add, inner_add_left, hmw3, inner_add_left]
    -- ⟪r, P⟫ + ⟪q, P⟫ + ⟪m w', P⟫
    rw [hPsum, inner_add_right, hm.inner_eq_zero hr hP2mem (by norm_num), zero_add]
    rw [inner_add_right, hP'2 q hq, add_zero]
    rw [hm.symm w' (P2 + P'), map_add, hmP2, inner_add_right, inner_add_right,
      hw'3 P3 hP3, hw'1 P1 hP1]
    ring
  -- norm bounds on the three pieces.
  have hqr := hm.down_six_2 hw3mem hr hq hmw3
  have hrr := hm.up_six_2 hw3mem hr hq hmw3
  have hbound : |⟪w, m P⟫| ≤ ‖q‖ * ‖P2‖ + ‖r‖ * ‖P'‖ + ‖w'‖ * ‖P'‖ := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
    · exact abs_real_inner_le_norm _ _
    · exact abs_real_inner_le_norm _ _
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hm.norm_le P') (norm_nonneg _))
  -- orthogonal decompositions of the norms.
  have hw3w' : ⟪w3, w'⟫ = (0 : ℝ) := by rw [real_inner_comm]; exact hw'3 w3 hw3mem
  have hwnorm : ‖w'‖ ^ 2 = ‖w‖ ^ 2 - ‖w3‖ ^ 2 := by
    have hpy : ‖w‖ ^ 2 = ‖w3‖ ^ 2 + ‖w'‖ ^ 2 := by
      conv_lhs => rw [hwsum]
      rw [norm_add_sq_real, hw3w']; ring
    linarith
  have hPnorm : ‖P'‖ ^ 2 = ‖P‖ ^ 2 - ‖P2‖ ^ 2 := by
    have hpy : ‖P‖ ^ 2 = ‖P2‖ ^ 2 + ‖P'‖ ^ 2 := by
      conv_lhs => rw [hPsum]
      rw [norm_add_sq_real, hP'2 P2 hP2mem]; ring
    linarith
  -- apply the scalar core.
  have hsq : ⟪w, m P⟫ ^ 2 ≤ (‖q‖ * ‖P2‖ + ‖r‖ * ‖P'‖ + ‖w'‖ * ‖P'‖) ^ 2 := by
    rw [← sq_abs ⟪w, m P⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
  refine hsq.trans ?_
  rw [← hwnorm, ← hPnorm]
  exact coupling_scalar (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hqr hrr

end HarmonicMap.HarmonicLadder
