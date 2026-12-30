module

public import HarmonicMap.SixSphere.SelfOddStrongSums
public import HarmonicMap.SixSphere.SelfOddStrongSource
public import HarmonicMap.SixSphere.SelfOddStrongShift
public import HarmonicMap.SixSphere.SelfOddCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Completing the strong cubic in (RE12)

III.3B.3, `main.tex` lines 12325–12370. Pay for the angular-three
source from its own reserve. Translate the other six coordinates by the
diagonal contribution and keep the resulting linear term.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem odd_complete_combine {A L Z R B X Y : ℝ}
    (h₁ : X ≤ Y + Z + R) (h₂ : L - B ≤ A - Y) :
    L - (R + B) ≤ A + Z - X := by linarith only [h₁, h₂]

/-- The cubic reserve with its signed diagonal translation. -/
theorem self_odd_strong_complete {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V P : Fin 7 → E) (U F : Fin 6 → E) (hz : V (Fin.last 6) = 0)
    {a δ : Fin 6 → ℝ} {l m : ℝ} (hm : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (hs : ∑ i, δ i = 0) (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (ha : ∀ i, a i ^ 2 = (7 - l) / 6 + δ i) (ht : ∀ i, |δ i| < 0.587)
    (c k : ℝ) :
    let v := m ^ 2
    let S := ∑ i, a i
    let t := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - t)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let d := 15.36 - 12.9 * v
    let D := 16.70 - 20.1 * m - 37.7 * v
    let Di := fun i => d + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let A := fun i j => ⟪U j, V i⟫
    let R := fun i => V i - ∑ j, A i j • U j
    let T := fun i j : Fin 6 => A i.castSucc j - (if i = j then c * k * a i else 0)
    let C := (∑ i, ‖F i‖ ^ 2) / D +
      c ^ 2 * (2 * k * (11.5 * (7 - l) + 31.5 * v) -
        k ^ 2 * (d * (7 - l) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - l) / 6 + η)))
    (∀ i : Fin 6, P i.castSucc = (c * b i) • U i + F i) →
    (∀ i j, ⟪U j, F i⟫ = 0) →
    11.68 * (∑ i, ∑ j, T i j ^ 2) + (∑ i, 2 * c * (k * Di i * a i - b i) * T i i) - C ≤
      (∑ i : Fin 6, ((∑ j, (d + 38 / 13 * δ j - 3.44 * δ i ^ 2) * A i.castSucc j ^ 2) +
        D * ‖R i.castSucc‖ ^ 2)) - 2 * (∑ r, ⟪P r, V r⟫) := by
  intro v S t b η d D Di A R T C hp ho
  have hm' : m ≤ 0.243 := le_of_sq_le_sq (by linarith only [hv]) (by norm_num)
  have hD : 0 < D := (self_odd_costs hm hm' (sq_nonneg m) hv (ht 0) (ht 0)).2.2.2.2.1
  have hd (i j) : 11.68 ≤ d + 38 / 13 * δ j - 3.44 * δ i ^ 2 :=
    (self_odd_costs hm hm' (sq_nonneg m) hv (ht i) (ht j)).2.2.2.1.le
  have h₁ := self_odd_strong_source V P U F b c hD hz hp ho
  have h₂ := self_odd_strong_shift d c k δ a b (fun i => A i.castSucc) hd
  obtain ⟨h₃, h₄⟩ := self_odd_strong_sums hs hδ ha
  change (∑ i, a i * b i) = _ at h₃
  change (∑ i, Di i * a i ^ 2) = _ at h₄
  change 11.68 * (∑ i, ∑ j, T i j ^ 2) + (∑ i, 2 * c * (k * Di i * a i - b i) * T i i) -
    c ^ 2 * (2 * k * (∑ i, a i * b i) - k ^ 2 * (∑ i, Di i * a i ^ 2)) ≤ _ at h₂
  rw [h₃, h₄] at h₂
  rw [sum_add_distrib]
  exact odd_complete_combine h₁ h₂

end HarmonicMap
