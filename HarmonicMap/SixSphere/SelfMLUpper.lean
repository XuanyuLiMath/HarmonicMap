module

public import HarmonicMap.Defs.SelfML
import Mathlib.Tactic.NormNum

/-!
# Seven upper interval checks for (FI29)

III.7C.3 of `main.tex`. The scale is 12800000000 times
the binomial coefficient at each index. Both endpoint quadratics
are tested before rounding any of the five coefficients.
-/

public section

namespace HarmonicMap

/-- Both endpoint tests at index 0 on the upper interval. -/
theorem self_ml_upper_0 :
    selfMLCert 12800000000 7520000000 16248870033
      11104000000 2395787400000 7951317120000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 1 on the upper interval. -/
theorem self_ml_upper_1 :
    selfMLCert 76800000000 40800000000 107865061830
      94560000000 17692282800000 43879190400000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 2 on the upper interval. -/
theorem self_ml_upper_2 :
    selfMLCert 192000000000 91200000000 293352037200
      306240000000 50934443400000 97326057600000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 3 on the upper interval. -/
theorem self_ml_upper_3 :
    selfMLCert 256000000000 107200000000 418698264000
      501440000000 73005588000000 110903356800000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 4 on the upper interval. -/
theorem self_ml_upper_4 :
    selfMLCert 192000000000 69600000000 329484240000
      445920000000 55022040000000 68275872000000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 5 on the upper interval. -/
theorem self_ml_upper_5 :
    selfMLCert 76800000000 23520000000 133992000000
      206304000000 20678400000000 21457854720000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

/-- Both endpoint tests at index 6 on the upper interval. -/
theorem self_ml_upper_6 :
    selfMLCert 12800000000 3200000000 21408000000
      39040000000 3024000000000 2687155200000 := by
  norm_num [selfMLCert, selfMLTest, min_def, max_def]

end HarmonicMap
