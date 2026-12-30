module

public import HarmonicMap.SixSphere.SelfLQLowering
public import HarmonicMap.SixSphere.SelfLQRaising
public import HarmonicMap.SixSphere.SelfLQTangential
public import HarmonicMap.SixSphere.SelfLQInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# All inverse parameters of (FI2)

III.7B.1 of `main.tex`. The nonisometric frame supplies
the spread, moment and width bounds needed here. The
diagonal deduction uses the positive part specified in
(FI1).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Joint inverse conditions on the three angular columns at the values used in (FI18). -/
theorem self_lq_table {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hg : 0 ≤ g)
    (hg' : g < 5 / 3) (hm : m < 0.243) :
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    selfLQBlock (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
      (selfLQY p g δ c) (selfLQAY p g δ c) 2 ∧
    selfLQBlock (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
      (selfLQZ p g δ c) (selfLQAZ p g δ c) 2 ∧
    selfLQBlock (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
      (selfLQZ p g δ c) (selfLQAZ p g δ c) 8 := by
  intro δ c
  have hc : c ≤ 3 := max_le (by linarith only [hm]) (by norm_num)
  have hd : 0 ≤ δ := by unfold δ; linarith only [sq_nonneg p]
  have hd' : δ ≤ 0.30 := by unfold δ; nlinarith only [hp, hp']
  have hg₁ : g ≤ 8.6 := by linarith only [hg']
  exact ⟨self_lq_lowering hp hp'.le hg hg₁ hd hd' hc,
    self_lq_raising hp hp'.le hg hg₁ hd hd' hc,
    self_lq_tangential hp hp'.le hg hg₁ hd hd' hc⟩

end HarmonicMap
