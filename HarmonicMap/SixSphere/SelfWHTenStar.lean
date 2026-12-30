module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.Defs.SelfWRFour
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The mixed coefficient in (WH10)

III.4F.3 of `main.tex`. The cleared dual norm comparison has
degree twelve. Use the two unscaled weak coordinates b and μ.
-/

public section

namespace HarmonicMap

/-- The dual bound for the mixed form after clearing both positive denominators. -/
theorem self_wh_ten_star (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let s := 1 - x
    let d := 6 * (10 * s + 2)
    let e := 6 * (6 * s + 1)
    let L := fun b Y => (d * e) * selfWRFourC b Y x +
      s * (d + e) * selfAWU 0 x * selfAWC 0 b Y x +
      (d * e) * (s / 8) * selfAWU 6 x * selfAWC 6 b Y x
    0.03857 * (L 1 2 ^ 2 / 0.15 + L 0 10 ^ 2 / 6.5) ≤
      (d * e) ^ 2 * (46 - 16 * x) ^ 2 := by
  intro s d e L
  have hs := sub_nonneg.mpr hx'
  have hb : L 1 2 =
      (3772441832832 + 5054706196032 * x - 24935782328424 * x ^ 2
          + 21544472685060 * x ^ 3 - 4909822993875 * x ^ 4
          - 390046732875 * x ^ 5 - 1888818750 * x ^ 6) /
          45920000 := by
    unfold L d e s selfWRFourC selfWRFourB selfWRFourMoment selfAWU selfWRU selfAWC selfWRSixA
    ring
  have hm : L 0 10 =
      (-38541096399168 + 98355466898832 * x - 86855072573124 * x ^ 2
          + 29618731009710 * x ^ 3 - 2367378472125 * x ^ 4
          - 280495245375 * x ^ 5 - 1888818750 * x ^ 6) /
          22960000 := by
    unfold L d e s selfWRFourC selfWRFourB selfWRFourMoment selfAWU selfWRU selfAWC selfWRSixA
    ring
  rw [← sub_nonneg]
  have he : (d * e) ^ 2 * (46 - 16 * x) ^ 2 -
      0.03857 * (L 1 2 ^ 2 / 0.15 + L 0 10 ^ 2 / 6.5) =
      2415471 + (87322063767839485499310661632 * (1 - x) ^ 12 +
        1224674219904994695724875214848 * x * (1 - x) ^ 11 +
        4415379611355688089913985932800 * x ^ 2 * (1 - x) ^ 10 +
        7422116396415746452669540207872 * x ^ 3 * (1 - x) ^ 9 +
        7569096780339876678382374482016 * x ^ 4 * (1 - x) ^ 8 +
        6607025448834150998363137668000 * x ^ 5 * (1 - x) ^ 7 +
        5996741778085573700882041332408 * x ^ 6 * (1 - x) ^ 6 +
        4345836941032906469664860349840 * x ^ 7 * (1 - x) ^ 5 +
        1985695276327582835466624165957 * x ^ 8 * (1 - x) ^ 4 +
        524066184111018428444092041606 * x ^ 9 * (1 - x) ^ 3 +
        73893615171071252952324719853 * x ^ 10 * (1 - x) ^ 2 +
        4409981334158057496648000000 * x ^ 11 * (1 - x) +
        62176881792000000000 * x ^ 12) /
        97901440000000000000 := by
    rw [hb, hm]
    unfold d e s
    ring
  rw [he]
  positivity

end HarmonicMap
