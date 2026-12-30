module

public import HarmonicMap.SixSphere.SelfHDOriginal
import Mathlib.Tactic.Linarith

/-!
# Integrating the two angular inequalities

III.5B and III.5H of `main.tex`. Combine the two parities before integrating the
trial, spread and high-mode terms. Both correction integrals vanish.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Collect one copy of each signed pairing and each reserve. -/
theorem self_hd_both {A B C D H H' X X' Y Y' T T' J J' S S' R R' τ a : ℝ}
    (h : A + 0 * (19 + 41 * τ) * C + H + 11 * X + 2.13 * Y ≤
      T + J + 0 * (36 * a) * C + τ * S + R)
    (h' : B + 1 * (19 + 41 * τ) * D + H' + 11 * X' + 2.13 * Y' ≤
      T' + J' + 1 * (36 * a) * D + τ * S' + R') :
    A + B + (19 + 41 * τ) * D + (H + H') + 11 * (X + X') + 2.13 * (Y' + Y) ≤
      T + T' + (J + J') + 36 * a * D + τ * (S + S') + (R + R') := by
  linarith only [h, h']

/-- The terms in the strong comparison, grouped as in (AW2)–(AW3). -/
theorem self_hd_integrate {ν : Measure ℝ}
    {L L' N H X X' Y Y' T J S S' R R' : ℝ → ℝ} {τ a : ℝ}
    (iL : Integrable L ν) (iL' : Integrable L' ν) (iN : Integrable N ν)
    (iH : Integrable H ν) (iX : Integrable X ν) (iX' : Integrable X' ν)
    (iY : Integrable Y ν) (iY' : Integrable Y' ν)
    (iT : Integrable T ν) (iJ : Integrable J ν)
    (iS : Integrable S ν) (iS' : Integrable S' ν)
    (iR : Integrable R ν) (iR' : Integrable R' ν)
    (hR : (∫ t, R t ∂ν) = 0) (hR' : (∫ t, R' t ∂ν) = 0)
    (h : ∀ᵐ t ∂ν, L t + L' t + (19 + 41 * τ) * N t + H t + 11 * (X t + X' t) +
        2.13 * (Y' t + Y t) ≤
      T t + J t + 36 * a * N t + τ * (S t + S' t) + (R t + R' t)) :
    (∫ t, L t ∂ν) + (∫ t, L' t ∂ν) + (19 + 41 * τ) * (∫ t, N t ∂ν) + (∫ t, H t ∂ν) +
        11 * ((∫ t, X t ∂ν) + ∫ t, X' t ∂ν) + 2.13 * ((∫ t, Y' t ∂ν) + ∫ t, Y t ∂ν) ≤
      (∫ t, T t ∂ν) + (∫ t, J t ∂ν) + 36 * a * (∫ t, N t ∂ν) +
        τ * ((∫ t, S t ∂ν) + ∫ t, S' t ∂ν) := by
  have iA := (iL.add iL').add (iN.const_mul (19 + 41 * τ))
  have iB := (iA.add iH).add ((iX.add iX').const_mul 11)
  have iC := (iT.add iJ).add (iN.const_mul (36 * a))
  have iD := iC.add ((iS.add iS').const_mul τ)
  have he := integral_mono_ae (iB.add ((iY'.add iY).const_mul 2.13)) (iD.add (iR.add iR')) h
  rw [integral_add' iB ((iY'.add iY).const_mul 2.13),
    integral_add' (iA.add iH) ((iX.add iX').const_mul 11), integral_add' iA iH,
    integral_add' (iL.add iL') (iN.const_mul (19 + 41 * τ)), integral_add' iL iL',
    integral_add' iD (iR.add iR'), integral_add' iR iR', hR, hR', add_zero, add_zero,
    integral_add' iC ((iS.add iS').const_mul τ),
    integral_add' (iT.add iJ) (iN.const_mul (36 * a)), integral_add' iT iJ] at he
  simp only [integral_const_mul, integral_add' iX iX', integral_add' iY' iY,
    integral_add' iS iS'] at he
  exact he

/-- Remove the two reflected remainders and restore the original strong terms. -/
theorem self_hd_reassemble {A B C E F G H I J K L M N U V W X : ℝ}
    (h : A + B + C + H + 11 * I + J ≤ K + L + M + N)
    (ht : E = K) (hj : F = U + V + L) (hh : G = H) (hx : W = X + 11 * I) :
    U + V + A + B + C + J - X ≤ E + F - G - W + M + N := by
  linarith only [h, ht, hj, hh, hx]

end HarmonicMap
