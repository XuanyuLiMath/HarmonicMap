module

public import HarmonicMap.SixSphere.SelfMultiplierBounds
public import HarmonicMap.SixSphere.SelfWJBand
public import HarmonicMap.SixSphere.SelfWJParseval
import Mathlib.Tactic.Linarith

/-!
# Six low angular pairings and the high diagonal

III.4E.1 of `main.tex`. The quadratic multiplier changes degree
by at most two and preserves parity. Apply this to the actual
orthogonal remainder after removing degrees zero through three.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem wj_expand {E : Type*} [Sub E] (D : E → E → ℝ)
    (h : ∀ a b c, D a (b - c) = D a b - D a c) (hs : ∀ a b, D a b = D b a)
    (y a b c d e : E)
    (hab : D a b = 0) (hbc : D b c = 0)
    (ha : D a (y - a - b - c) = 0)
    (hb : D b (y - a - b - c - d) = 0)
    (hc : D c (y - a - b - c - e) = 0) :
    D y y = D (y - a - b - c) (y - a - b - c) +
      (D a a + D b b + D c c + 2 * D a c + 2 * D b d + 2 * D c e) := by
  have h' (p q t : E) : D (p - q) t = D p t - D q t := by rw [hs, h, hs t p, hs t q]
  simp only [h, h'] at ha hb hc ⊢
  rw [hs y a, hs y b, hs y c, hs b a, hs c a, hs c b]
  rw [hs b a] at hb
  rw [hs c a, hs c b] at hc
  linarith only [hab, hbc, ha, hb, hc]

/-- The exact angular decomposition before charging the low degrees. -/
theorem self_wj_decomposition (T : 𝕄) (y : 𝓛) :
    let D := fun (φ ψ : 𝓛) =>
      ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ
    let X := fun i => (sphericalHarmonic 5 i).starProjection y
    let Y := y - X 0
    let R := Y - X 1 - X 2 - X 3
    D Y Y = D R R + (D (X 1) (X 1) + D (X 2) (X 2) + D (X 3) (X 3) +
      2 * D (X 1) (X 3) + 2 * D (X 2) (X 4) + 2 * D (X 3) (X 5)) := by
  intro D X Y R
  have hx (i) : X i ∈ sphericalHarmonic 5 i := Submodule.starProjection_apply_mem _ _
  have he (a b : 𝓛) : D a b = ⟪(self_multiplier_memLp T a).toLp _, b⟫ :=
    (inner_eq_integral_of_aeeq _ _ (self_multiplier_memLp T a).coeFn_toLp
      Filter.EventuallyEq.rfl).symm
  have hp (j i : ℕ) (hi : 4 ≤ i) (hj : j < 4 ∨ j = i) :
      (sphericalHarmonic 5 j).starProjection (R - X i) = 0 := by
    have hr : (sphericalHarmonic 5 j).starProjection R = if j < 4 then 0 else X j :=
      self_wj_residual y j
    rw [map_sub, hr]
    rcases hj with h | rfl
    · have hz : (sphericalHarmonic 5 j).starProjection (X i) = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
        exact fun χ hχ => sphericalHarmonic_orthogonalFamily 5
          (show j ≠ i by omega) ⟨χ, hχ⟩ ⟨X i, hx i⟩
      rw [ite_eq_left h, hz, sub_self]
    · rw [ite_eq_right (by omega), Submodule.starProjection_eq_self_iff.mpr (hx _), sub_self]
  refine wj_expand D ?_ ?_ Y (X 1) (X 2) (X 3) (X 4) (X 5)
    (self_multiplier_gap T (hx 1) (hx 2) (by decide) (by decide) (by decide))
    (self_multiplier_gap T (hx 2) (hx 3) (by decide) (by decide) (by decide)) ?_ ?_ ?_
  · intro a b c
    rw [he, he, he, inner_sub_right]
  · intro a b
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => mul_right_comm _ _ _
  · apply self_wj_band T 1 (hx 1) R
    intro j hj
    exact (self_wj_residual y j).trans (ite_eq_left (by omega))
  · exact self_wj_band T 2 (hx 2) (R - X 4) fun j hj => hp j 4 (by decide) (by omega)
  · exact self_wj_band T 3 (hx 3) (R - X 5) fun j hj => hp j 5 (by decide) (by omega)

end HarmonicMap
