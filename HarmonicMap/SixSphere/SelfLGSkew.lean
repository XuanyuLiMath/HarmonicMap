module

public import HarmonicMap.Defs.SelfLG
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The skew potential in (EV2)

III.6B.1 and III.6C.1 of `main.tex`. The degree-twenty-four Bernstein
coefficients are given with the binomial factor included. The
smallest normalized coefficient is at index 24.
-/

public section

namespace HarmonicMap

/-- The skew row of (EV2) after applying (6B.1). -/
theorem self_lg_skew {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfLGPrice (-1) 2 (-1) 2 240 r + 0.12 * selfLGL (1 - r ^ 2) ≤
      selfLGSkew (1 - r ^ 2) := by
  have hs := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  unfold selfLGPrice selfLGPotential selfLGC selfLGPrime selfLGL selfLGSkew
    selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV
  convert (show (0 : ℝ) ≤
      (115515540330000 * (1 - r) ^ 24 +
        3391635488280000 * r * (1 - r) ^ 23 +
        45034618973499600 * r ^ 2 * (1 - r) ^ 22 +
        366099125032447800 * r ^ 3 * (1 - r) ^ 21 +
        2065270832376894463 * r ^ 4 * (1 - r) ^ 20 +
        8654366849818749260 * r ^ 5 * (1 - r) ^ 19 +
        28093225145374889626 * r ^ 6 * (1 - r) ^ 18 +
        72633475924798704828 * r ^ 7 * (1 - r) ^ 17 +
        152457097139720132535 * r ^ 8 * (1 - r) ^ 16 +
        263317427951314346160 * r ^ 9 * (1 - r) ^ 15 +
        377825923547125144164 * r ^ 10 * (1 - r) ^ 14 +
        453499087453019815464 * r ^ 11 * (1 - r) ^ 13 +
        457672802016810604251 * r ^ 12 * (1 - r) ^ 12 +
        389954912845147750052 * r ^ 13 * (1 - r) ^ 11 +
        281569776274708320634 * r ^ 14 * (1 - r) ^ 10 +
        172935559591960528508 * r ^ 15 * (1 - r) ^ 9 +
        90630729184021773585 * r ^ 16 * (1 - r) ^ 8 +
        40545102312421763688 * r ^ 17 * (1 - r) ^ 7 +
        15381362993580260424 * r ^ 18 * (1 - r) ^ 6 +
        4852566150180588120 * r ^ 19 * (1 - r) ^ 5 +
        1225045716961350054 * r ^ 20 * (1 - r) ^ 4 +
        231901210502703672 * r ^ 21 * (1 - r) ^ 3 +
        29492788169572240 * r ^ 22 * (1 - r) ^ 2 +
        2019513943446032 * r ^ 23 * (1 - r) +
        34790266352008 * r ^ 24) /
        2688000000000 by positivity) using 1
  ring

end HarmonicMap
