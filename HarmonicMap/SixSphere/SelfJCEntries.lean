module

public import HarmonicMap.SixSphere.SelfJCInterval
public import HarmonicMap.SixSphere.SelfJCScalar
import Mathlib.Tactic.Linarith

/-!
# Cost coefficients in the matched frame

III.2B.2, `main.tex` lines 11062–11088. Convert (G16) to the
reciprocal estimate needed for the scalar inequality and apply
it separately to each strong axis.
-/

public section

namespace HarmonicMap

/-- All six diagonal coefficients satisfy the bound in (JC). -/
theorem self_jc_entries {s : ℝ} {α x : Fin 7 → ℝ}
    (hs : 0.938 < s) (hs' : s ≤ 1) (hx : ∑ i, x i = 7)
    (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ^ 2 = s * x i)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hd : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hd' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (1 - s) / s + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) +
      0.060 * x (Fin.last 6) < 0.044) (i : Fin 6) :
    let C := 12.23929 + 38.407 * (1 - s) + 0.20028 * s + 0.13215 * s * x (Fin.last 6)
    C + 5.725 * α i.castSucc ^ 2 - (76.25 / 7) * α i.castSucc ≤ 9.14 := by
  intro C
  let d := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
  let l := x (Fin.last 6)
  have hs₀ : 0 < s := by linarith only [hs]
  have h₁ : (1 - s) / s < 0.044 - 0.29 * d - 0.060 * l := by
    unfold d l
    linarith only [hw]
  have h₂ : 1 ≤ s * (1.044 - 0.29 * Real.sqrt d ^ 2 - 0.060 * l) := by
    rw [Real.sq_sqrt (show 0 ≤ d from hd)]
    linarith only [(div_lt_iff₀ hs₀).mp h₁]
  have h₃ : Real.sqrt d ≤ 0.243 := by
    nlinarith only [show d < 0.059 from hd', Real.sq_sqrt (show 0 ≤ d from hd)]
  obtain ⟨h₄, h₅⟩ := self_jc_interval hx hl hl' i
  have h := self_jc_scalar hs hs' hl hl' (Real.sqrt_nonneg d) h₃ h₂ h₄ h₅
  rw [← hα', Real.sqrt_sq (hα _)] at h
  unfold C
  rw [hα']
  linarith only [h, hα' i.castSucc]

end HarmonicMap
