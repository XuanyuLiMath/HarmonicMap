module

public import HarmonicMap.SixSphere.SelfOCFiveRight
public import HarmonicMap.SixSphere.SelfOCFiveTrace
public import HarmonicMap.SixSphere.SelfOCFiveCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The centered directional estimate

III.5E.2 of `main.tex`. Only the trace is centered here.
The remaining two rows retain their full norms as in III.5F.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_five_shift (a F : 𝔽) (S N : 𝕄) (H k t : ℝ) :
    selfOCFiveForm a F S N H - t * selfOCFiveForm a F 0 0 k =
      selfOCFiveForm a F S N (H - k * t) := by
  simp only [selfOCFiveForm, map_zero, LinearMap.zero_apply, inner_zero_right]
  ring

/-- The pointwise comparison after the two explicit trace corrections. -/
theorem self_oc_five_point (b v F : 𝔽) (O E : 𝕄) {x y Y : Fin 6 → 𝓛}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun _ => F k)
    (hy : ∀ k, ⇑(y k) =ᵐ[σ] fun η => Matrix.toEuclideanLin O (η : 𝔽) k)
    (hY : ∀ k, ⇑(Y k) =ᵐ[σ] fun η => Matrix.toEuclideanLin E (η : 𝔽) k)
    {t r : ℝ} (ht : r ^ 2 = 1 - t ^ 2) {K : ℝ}
    (hk : t * K = t * selfAKTrace E - (1 - t ^ 2) * selfAKTrace O)
    (c : ℝ) {q h n : ℝ} (hq : 0 < q) (hh : 0 < h) (hn : 0 < n) :
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := selfOCFiveMB r • b + selfOCFiveMV r • v
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let D := g / 4 * (1 / q + max (1 / h) (1 / n))
    let A := 5 / 36 * (‖selfOCFiveSB t r O E‖ ^ 2 / 20 + ‖selfOCFiveSV t r O E‖ ^ 2 / 280)
    let B := 1 / 12 * (‖selfOCFiveNB t r O E‖ ^ 2 / 20 + ‖selfOCFiveNV t r O E‖ ^ 2 / 280)
    let C := (selfOHB r * selfAKTrace O - 10 * t * (19 - 6 * r ^ 2) * K -
        487 * c * t) ^ 2 / 720 + (selfOHV r * selfAKTrace O - 160 * t * K +
        1155 * c * t) ^ 2 / 10080
    let Z := t * selfOCFiveForm b F 0 0 (487 * c) + t * selfOCFiveForm v F 0 0 (-1155 * c)
    |selfPairRight 0 t 0 J M (selfPairDOne b v t) (selfPairD b v t) (selfPairP b v t) x y Y -
      Z| ≤ q * A + n * B + h * C + D * ‖F‖ ^ 2 := by
  intro J M g D A B C Z
  obtain ⟨htb, htv⟩ := self_oc_five_trace O E ht hk
  have hs := self_oc_five_rows O E t (selfWJCoeffB r + selfOCFiveMB r) (selfOCFiveMB r)
    (selfOCFiveGB t) (13 + 6 * t ^ 2)
  have hs' := self_oc_five_rows O E t (selfWJCoeffV r + selfOCFiveMV r) (selfOCFiveMV r)
    (selfOCFiveGV t) 16
  unfold J M Z
  rw [self_oc_five_right b v F O E hx hy hY, add_sub_add_comm, oc_five_shift, oc_five_shift,
    htb, htv, show -1155 * c * t = -(1155 * c * t) by ring, sub_neg_eq_add]
  exact self_oc_five_cost b v F _ _ _ _ _ _ hs hs' hq hh hn

end HarmonicMap
