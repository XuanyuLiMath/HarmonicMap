module

public import HarmonicMap.Defs.SelfMY

/-!
# Radius polynomials of the low source

III.7B.2 of `main.tex`. The lowering rows D omit the factor
1 / √120. Both Y and H omit √5 / 6. The scalar part of the
lowering source is the difference of Y and h₀ times H.
-/

@[expose] public section

namespace HarmonicMap

/-- Polynomial for the b coefficient of the raising source, before scaling. -/
noncomputable def selfMYAB (r : ℝ) : ℝ :=
  26215931 / 100000 + 137546902531 / 320000000 * r - 22778284327 / 80000000 * r ^ 2 -
    18913170981399 / 32000000000 * r ^ 3 - 16327698233 / 80000000 * r ^ 4 +
    1072358623 / 156250000 * r ^ 5 + 35633139 / 80000000 * r ^ 6 -
    260525527 / 640000000 * r ^ 7 + 352869 / 80000000 * r ^ 8 -
    1473470801 / 40000000000 * r ^ 9 - 3042303 / 160000000000 * r ^ 11

/-- Polynomial for the v coefficient of the raising source, before scaling. -/
noncomputable def selfMYAV (r : ℝ) : ℝ :=
  52676 / 625 + 224851999 / 500000 * r - 1489370861 / 6400000 * r ^ 2 -
    4636374657 / 128000000 * r ^ 3 - 2202425191 / 32000000 * r ^ 4 +
    3664818571 / 3200000000 * r ^ 5 - 18454299 / 32000000 * r ^ 6 +
    3307354539 / 16000000000 * r ^ 7 - 162129 / 6400000 * r ^ 8 +
    67467917 / 16000000000 * r ^ 9 + 104907 / 8000000000 * r ^ 11

/-- Polynomial for the b coefficient of the tangential source, before scaling. -/
noncomputable def selfMYNB (r : ℝ) : ℝ :=
  9246769 / 20000 - 69168001531 / 64000000 * r - 7157135537 / 64000000 * r ^ 2 +
    7930453809399 / 6400000000 * r ^ 3 - 21700644151 / 64000000 * r ^ 4 -
    19059559061 / 1000000000 * r ^ 5 + 5289873 / 12800000 * r ^ 6 +
    113886247 / 128000000 * r ^ 7 - 352869 / 64000000 * r ^ 8 +
    833930801 / 8000000000 * r ^ 9 + 3042303 / 32000000000 * r ^ 11

/-- Polynomial for the v coefficient of the tangential source, before scaling. -/
noncomputable def selfMYNV (r : ℝ) : ℝ :=
  27784 / 125 + 25682377 / 200000 * r + 302512589 / 5120000 * r ^ 2 +
    3525069 / 5120000 * r ^ 3 - 2909228921 / 25600000 * r ^ 4 -
    1656479371 / 640000000 * r ^ 5 + 1328091 / 25600000 * r ^ 6 -
    2696986539 / 3200000000 * r ^ 7 + 162129 / 5120000 * r ^ 8 -
    67467917 / 3200000000 * r ^ 9 - 104907 / 1600000000 * r ^ 11

/-- Polynomial for the b coefficient of the symmetric lowering source, before scaling. -/
noncomputable def selfMYDB (r : ℝ) : ℝ :=
  -16706421 / 20000 + 140133010779 / 64000000 * r + 3258591849 / 2000000 * r ^ 2 -
    12707585904591 / 6400000000 * r ^ 3 - 312067603 / 1000000 * r ^ 4 -
    7162840197 / 125000000 * r ^ 5 - 504339 / 2000000 * r ^ 6 +
    1174612977 / 128000000 * r ^ 7 + 2087722791 / 8000000000 * r ^ 9 -
    27380727 / 32000000000 * r ^ 11

/-- Polynomial for the v coefficient of the symmetric lowering source, before scaling. -/
noncomputable def selfMYDV (r : ℝ) : ℝ :=
  -76956 / 125 - 279159759 / 100000 * r + 41115363 / 40000 * r ^ 2 +
    201358863 / 1024000 * r ^ 3 + 10381373 / 200000 * r ^ 4 -
    15216773661 / 640000000 * r ^ 5 + 17391 / 100000 * r ^ 6 +
    15117358851 / 3200000000 * r ^ 7 + 607211253 / 3200000000 * r ^ 9 +
    944163 / 1600000000 * r ^ 11

/-- Polynomial for the b coefficient of the scalar lowering source, before scaling. -/
noncomputable def selfMYYB (r : ℝ) : ℝ :=
  3072 / 25 + 684 / 5 * r ^ 2 - 324 * r ^ 4

/-- Polynomial for the v coefficient of the scalar lowering source, before scaling. -/
noncomputable def selfMYYV (_r : ℝ) : ℝ :=
  168 / 5

/-- Polynomial for the b coefficient of the trace correction source, before scaling. -/
noncomputable def selfMYHB (r : ℝ) : ℝ :=
  96891 / 400 - 967479 / 40000 * r ^ 2 - 6028787 / 20000 * r ^ 4 + 16269 / 40000 * r ^ 6

/-- Polynomial for the v coefficient of the trace correction source, before scaling. -/
noncomputable def selfMYHV (r : ℝ) : ℝ :=
  312 / 5 + 9027 / 800 * r ^ 2 - 334883 / 4000 * r ^ 4 - 561 / 2000 * r ^ 6

end HarmonicMap
