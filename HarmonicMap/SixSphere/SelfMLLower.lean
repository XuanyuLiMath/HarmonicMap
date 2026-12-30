module

public import HarmonicMap.Defs.SelfML
import Mathlib.Tactic.NormNum

/-!
# Seven lower interval checks for (FI29)

III.7C.3 of `main.tex`. The scale is 12800000000 times
the binomial coefficient at each index. Both endpoint quadratics
are tested before rounding any of the five coefficients.
-/

public section

namespace HarmonicMap

/-- Both endpoint tests at index 0 on the lower interval. -/
theorem self_ml_lower_0 :
    selfMLCert 12800000000 12800000000 0
      (-23040000000) 512000000000 5956300800000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 1 on the lower interval. -/
theorem self_ml_lower_1 :
    selfMLCert 76800000000 71520000000 21331200000
      (-104096000000) (-3158400000000) 46899006720000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 2 on the lower interval. -/
theorem self_ml_lower_2 :
    selfMLCert 192000000000 165600000000 99405680000
      (-174880000000) (-8017880000000) 133492704000000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 3 on the lower interval. -/
theorem self_ml_lower_3 :
    selfMLCert 256000000000 203200000000 186717168000
      (-119360000000) 1015796000000 186598396800000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 4 on the lower interval. -/
theorem self_ml_lower_4 :
    selfMLCert 192000000000 139200000000 177003070200
      (-4160000000) 13287419400000 138484521600000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 5 on the lower interval. -/
theorem self_ml_lower_5 :
    selfMLCert 76800000000 50400000000 84816524870
      32480000000 10319930800000 52387440000000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 6 on the lower interval. -/
theorem self_ml_lower_6 :
    selfMLCert 12800000000 7520000000 16248870033
      11104000000 2395787400000 7951317120000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

end HarmonicMap
