module

public import HarmonicMap.Defs.SelfNH

/-!
# Radius polynomials for the product calculation

III.7B.5 of `main.tex`. For each product use the monic
radial multiplier and its weighted derivative together.
For the last seven entries omit the denominator √6 on
the symmetric and skew inputs.
-/

@[expose] public section

namespace HarmonicMap

/-- Product HY on b at radial degree 0, before normalization. -/
noncomputable def selfNHHYB0 (r : ℝ) : ℝ :=
  188091 / 400 - 15447479 / 40000 * r ^ 2 - 3868787 / 20000 * r ^ 4 + 16269 / 40000 * r ^ 6

/-- Product HY on b at radial degree 2, before normalization. -/
noncomputable def selfNHHYB2 (r : ℝ) : ℝ :=
  564273 / 1400 - 122814287 / 140000 * r ^ 2 + 89706909 / 280000 * r ^ 4 +
    5942579 / 35000 * r ^ 6 - 16269 / 40000 * r ^ 8

/-- Product HY on b at radial degree 4, before normalization. -/
noncomputable def selfNHHYB4 (r : ℝ) : ℝ :=
  62697 / 275 - 80994779 / 82500 * r ^ 2 + 407754527 / 330000 * r ^ 4 -
    149394317 / 440000 * r ^ 6 - 2920619 / 20000 * r ^ 8 + 16269 / 40000 * r ^ 10

/-- Product HY on v at radial degree 0, before normalization. -/
noncomputable def selfNHHYV0 (r : ℝ) : ℝ :=
  1272 / 5 - 170173 / 800 * r ^ 2 - 334883 / 4000 * r ^ 4 - 561 / 2000 * r ^ 6

/-- Product HY on v at radial degree 2, before normalization. -/
noncomputable def selfNHHYV2 (r : ℝ) : ℝ :=
  7632 / 35 - 1402039 / 2800 * r ^ 2 + 5738757 / 28000 * r ^ 4 + 2337449 / 28000 * r ^ 6 +
    561 / 2000 * r ^ 8

/-- Product HY on v at radial degree 4, before normalization. -/
noncomputable def selfNHHYV4 (r : ℝ) : ℝ :=
  6784 / 55 - 934333 / 1650 * r ^ 2 + 3070256 / 4125 * r ^ 4 - 9639371 / 44000 * r ^ 6 -
    333251 / 4000 * r ^ 8 - 561 / 2000 * r ^ 10

/-- Product NN on b at radial degree 0, before normalization. -/
noncomputable def selfNHNNB0 (r : ℝ) : ℝ :=
  115891 / 400 - 20757 / 400 * r - 7787479 / 40000 * r ^ 2 + 1887 / 400 * r ^ 3 -
    4948787 / 20000 * r ^ 4 + 16269 / 40000 * r ^ 6

/-- Product NN on b at radial degree 2, before normalization. -/
noncomputable def selfNHNNB2 (r : ℝ) : ℝ :=
  347673 / 1400 - 62271 / 1400 * r - 9132041 / 20000 * r ^ 2 + 156621 / 2800 * r ^ 3 -
    4873091 / 280000 * r ^ 4 - 1887 / 400 * r ^ 5 + 8672579 / 35000 * r ^ 6 -
    16269 / 40000 * r ^ 8

/-- Product NN on b at radial degree 4, before normalization. -/
noncomputable def selfNHNNB4 (r : ℝ) : ℝ :=
  115891 / 825 - 629 / 25 * r - 42554779 / 82500 * r ^ 2 + 21386 / 275 * r ^ 3 +
    149469527 / 330000 * r ^ 4 - 258519 / 4400 * r ^ 5 + 72785683 / 440000 * r ^ 6 +
    1887 / 400 * r ^ 7 - 4960619 / 20000 * r ^ 8 + 16269 / 40000 * r ^ 10

/-- Product NN on v at radial degree 0, before normalization. -/
noncomputable def selfNHNNV0 (r : ℝ) : ℝ :=
  512 / 5 + 9537 / 32 * r - 80573 / 800 * r ^ 2 - 867 / 32 * r ^ 3 - 334883 / 4000 * r ^ 4 -
    561 / 2000 * r ^ 6

/-- Product NN on v at radial degree 2, before normalization. -/
noncomputable def selfNHNNV2 (r : ℝ) : ℝ :=
  3072 / 35 + 28611 / 112 * r - 528439 / 2800 * r ^ 2 - 71961 / 224 * r ^ 3 +
    810757 / 28000 * r ^ 4 + 867 / 32 * r ^ 5 + 2337449 / 28000 * r ^ 6 + 561 / 2000 * r ^ 8

/-- Product NN on v at radial degree 4, before normalization. -/
noncomputable def selfNHNNV4 (r : ℝ) : ℝ :=
  8192 / 165 + 289 / 2 * r - 326333 / 1650 * r ^ 2 - 4913 / 11 * r ^ 3 + 859256 / 4125 * r ^ 4 +
    118779 / 352 * r ^ 5 + 920629 / 44000 * r ^ 6 - 867 / 32 * r ^ 7 - 333251 / 4000 * r ^ 8 -
    561 / 2000 * r ^ 10

/-- Product NY on b at radial degree 0, before normalization. -/
noncomputable def selfNHNYB0 (r : ℝ) : ℝ :=
  476891 / 400 + 20757 / 100 * r - 46087479 / 40000 * r ^ 2 - 1887 / 100 * r ^ 3 +
    451213 / 20000 * r ^ 4 + 16269 / 40000 * r ^ 6

/-- Product NY on b at radial degree 2, before normalization. -/
noncomputable def selfNHNYB2 (r : ℝ) : ℝ :=
  1430673 / 1400 + 62271 / 350 * r - 358374287 / 140000 * r ^ 2 - 156621 / 700 * r ^ 3 +
    66860987 / 40000 * r ^ 4 + 1887 / 100 * r ^ 5 - 4977421 / 35000 * r ^ 6 -
    16269 / 40000 * r ^ 8

/-- Product NY on b at radial degree 4, before normalization. -/
noncomputable def selfNHNYB4 (r : ℝ) : ℝ :=
  476891 / 825 + 2516 / 25 * r - 78251593 / 27500 * r ^ 2 - 85544 / 275 * r ^ 3 +
    1440894527 / 330000 * r ^ 4 + 258519 / 1100 * r ^ 5 - 1038114317 / 440000 * r ^ 6 -
    1887 / 100 * r ^ 7 + 5239381 / 20000 * r ^ 8 + 16269 / 40000 * r ^ 10

/-- Product NY on v at radial degree 0, before normalization. -/
noncomputable def selfNHNYV0 (r : ℝ) : ℝ :=
  4312 / 5 - 9537 / 8 * r - 528573 / 800 * r ^ 2 + 867 / 8 * r ^ 3 - 334883 / 4000 * r ^ 4 -
    561 / 2000 * r ^ 6

/-- Product NY on v at radial degree 2, before normalization. -/
noncomputable def selfNHNYV2 (r : ℝ) : ℝ :=
  3696 / 5 - 28611 / 28 * r - 4896439 / 2800 * r ^ 2 + 71961 / 56 * r ^ 3 +
    25450757 / 28000 * r ^ 4 - 867 / 8 * r ^ 5 + 2337449 / 28000 * r ^ 6 + 561 / 2000 * r ^ 8

/-- Product NY on v at radial degree 4, before normalization. -/
noncomputable def selfNHNYV4 (r : ℝ) : ℝ :=
  6272 / 15 - 578 * r - 1122111 / 550 * r ^ 2 + 19652 / 11 * r ^ 3 + 11914256 / 4125 * r ^ 4 -
    118779 / 88 * r ^ 5 - 51879371 / 44000 * r ^ 6 + 867 / 8 * r ^ 7 - 333251 / 4000 * r ^ 8 -
    561 / 2000 * r ^ 10

/-- Product RA on b at radial degree 0, before normalization. -/
noncomputable def selfNHRAB0 (r : ℝ) : ℝ :=
  43691 / 400 + 106872931 / 320000000 * r + 115915437 / 16000000 * r ^ 2 +
    421105370601 / 32000000000 * r ^ 3 - 24280643561 / 80000000 * r ^ 4 -
    10988396641 / 1250000000 * r ^ 5 + 36804507 / 80000000 * r ^ 6 +
    470055593 / 640000000 * r ^ 7 + 352869 / 80000000 * r ^ 8 +
    1353969199 / 40000000000 * r ^ 9 - 3042303 / 160000000000 * r ^ 11

/-- Product RA on b at radial degree 2, before normalization. -/
noncomputable def selfNHRAB2 (r : ℝ) : ℝ :=
  131073 / 1400 + 320618793 / 1120000000 * r - 1512993689 / 56000000 * r ^ 2 +
    1995916745953 / 112000000000 * r ^ 3 - 205740901661 / 560000000 * r ^ 4 -
    34136419951323 / 1120000000000 * r ^ 5 + 183625331969 / 560000000 * r ^ 6 +
    501235962137 / 40000000000 * r ^ 7 - 51102867 / 112000000 * r ^ 8 -
    502065333487 / 560000000000 * r ^ 9 - 352869 / 80000000 * r ^ 10 -
    4923915139 / 112000000000 * r ^ 11 + 3042303 / 160000000000 * r ^ 13

/-- Product RA on b at radial degree 4, before normalization. -/
noncomputable def selfNHRAB4 (r : ℝ) : ℝ :=
  43691 / 825 + 9715721 / 60000000 * r - 493001521 / 11000000 * r ^ 2 +
    349682923767 / 22000000000 * r ^ 3 - 3567302351 / 10312500 * r ^ 4 -
    67387921435877 / 1320000000000 * r ^ 5 + 120356387343 / 176000000 * r ^ 6 +
    266089407403469 / 5280000000000 * r ^ 7 - 61982813863 / 176000000 * r ^ 8 -
    2696406735589 / 165000000000 * r ^ 9 + 36291243 / 80000000 * r ^ 10 +
    84217872109 / 80000000000 * r ^ 11 + 352869 / 80000000 * r ^ 12 +
    2162915491 / 40000000000 * r ^ 13 - 3042303 / 160000000000 * r ^ 15

/-- Product RA on v at radial degree 0, before normalization. -/
noncomputable def selfNHRAV0 (r : ℝ) : ℝ :=
  -248 / 5 - 570911 / 500000 * r - 62243817 / 1280000 * r ^ 2 + 47318871 / 5120000 * r ^ 3 -
    459774299 / 6400000 * r ^ 4 - 5809920629 / 3200000000 * r ^ 5 - 3755487 / 6400000 * r ^ 6 +
    722266539 / 16000000000 * r ^ 7 - 162129 / 6400000 * r ^ 8 +
    67467917 / 16000000000 * r ^ 9 + 104907 / 8000000000 * r ^ 11

/-- Product RA on v at radial degree 2, before normalization. -/
noncomputable def selfNHRAV2 (r : ℝ) : ℝ :=
  -1488 / 35 - 1712733 / 1750000 * r + 322196549 / 4480000 * r ^ 2 +
    6654156541 / 448000000 * r ^ 3 - 3447312199 / 44800000 * r ^ 4 -
    385492973199 / 22400000000 * r ^ 5 + 3195887171 / 44800000 * r ^ 6 +
    274305589249 / 112000000000 * r ^ 7 + 5063127 / 8960000 * r ^ 8 -
    1635122271 / 112000000000 * r ^ 9 + 162129 / 6400000 * r ^ 10 -
    94203307 / 22400000000 * r ^ 11 - 104907 / 8000000000 * r ^ 13

/-- Product RA on v at radial degree 4, before normalization. -/
noncomputable def selfNHRAV4 (r : ℝ) : ℝ :=
  -3968 / 165 - 51901 / 93750 * r + 124660061 / 880000 * r ^ 2 + 1281535701 / 88000000 * r ^ 3 -
    774809261 / 3300000 * r ^ 4 - 120019544077 / 3300000000 * r ^ 5 +
    2584829917 / 14080000 * r ^ 6 + 4504298937153 / 176000000000 * r ^ 7 -
    999658837 / 14080000 * r ^ 8 - 319944378197 / 105600000000 * r ^ 9 -
    3519663 / 6400000 * r ^ 10 - 47492577 / 3200000000 * r ^ 11 - 162129 / 6400000 * r ^ 12 +
    67162733 / 16000000000 * r ^ 13 + 104907 / 8000000000 * r ^ 15

/-- Product RN on b at radial degree 0, before normalization. -/
noncomputable def selfNHRNB0 (r : ℝ) : ℝ :=
  260291 / 400 - 10345235131 / 64000000 * r - 7561300317 / 12800000 * r ^ 2 -
    165951758601 / 6400000000 * r ^ 3 - 8758622839 / 64000000 * r ^ 4 +
    33119815939 / 1000000000 * r ^ 5 + 21763893 / 64000000 * r ^ 6 -
    373167833 / 128000000 * r ^ 7 - 352869 / 64000000 * r ^ 8 -
    1051029199 / 8000000000 * r ^ 9 + 3042303 / 32000000000 * r ^ 11

/-- Product RN on b at radial degree 2, before normalization. -/
noncomputable def selfNHRNB2 (r : ℝ) : ℝ :=
  780873 / 1400 - 4433672199 / 32000000 * r - 58646092951 / 44800000 * r ^ 2 +
    2609639580047 / 22400000000 * r ^ 3 + 301693774061 / 448000000 * r ^ 4 +
    2781868350189 / 32000000000 * r ^ 5 + 39936943231 / 448000000 * r ^ 6 -
    2575300989959 / 56000000000 * r ^ 7 - 30892893 / 89600000 * r ^ 8 +
    385252383487 / 112000000000 * r ^ 9 + 352869 / 64000000 * r ^ 10 +
    3698691139 / 22400000000 * r ^ 11 - 3042303 / 32000000000 * r ^ 13

/-- Product RN on b at radial degree 4, before normalization. -/
noncomputable def selfNHRNB4 (r : ℝ) : ℝ :=
  260291 / 825 - 940475921 / 12000000 * r - 12795345439 / 8800000 * r ^ 2 +
    832538420233 / 4400000000 * r ^ 3 + 67271227979 / 33000000 * r ^ 4 -
    3853392319123 / 264000000000 * r ^ 5 - 121273895583 / 140800000 * r ^ 6 -
    164556142063469 / 1056000000000 * r ^ 7 - 5822191097 / 140800000 * r ^ 8 +
    486426696241 / 8250000000 * r ^ 9 + 22277157 / 64000000 * r ^ 10 -
    63188022109 / 16000000000 * r ^ 11 - 352869 / 64000000 * r ^ 12 -
    1590695491 / 8000000000 * r ^ 13 + 3042303 / 32000000000 * r ^ 15

/-- Product RN on v at radial degree 0, before normalization. -/
noncomputable def selfNHRNV0 (r : ℝ) : ℝ :=
  2032 / 5 + 89618441 / 100000 * r - 255822423 / 1024000 * r ^ 2 -
    2821538943 / 25600000 * r ^ 3 - 504688741 / 5120000 * r ^ 4 +
    4660013429 / 640000000 * r ^ 5 + 524127 / 5120000 * r ^ 6 - 973594539 / 3200000000 * r ^ 7 +
    162129 / 5120000 * r ^ 8 - 67467917 / 3200000000 * r ^ 9 - 104907 / 1600000000 * r ^ 11

/-- Product RN on v at radial degree 2, before normalization. -/
noncomputable def selfNHRNV2 (r : ℝ) : ℝ :=
  12192 / 35 + 268855323 / 350000 * r - 2682756869 / 3584000 * r ^ 2 -
    18098375321 / 17920000 * r ^ 3 + 10513172359 / 35840000 * r ^ 4 +
    617471654799 / 4480000000 * r ^ 5 + 3535965949 / 35840000 * r ^ 6 -
    213358549249 / 22400000000 * r ^ 7 - 539223 / 7168000 * r ^ 8 +
    4399730271 / 22400000000 * r ^ 9 - 162129 / 5120000 * r ^ 10 +
    94203307 / 4480000000 * r ^ 11 + 104907 / 1600000000 * r ^ 13

/-- Product RN on v at radial degree 4, before normalization. -/
noncomputable def selfNHRNV4 (r : ℝ) : ℝ :=
  32512 / 165 + 8147131 / 18750 * r - 632499741 / 704000 * r ^ 2 -
    24376872917 / 17600000 * r ^ 3 + 3073417901 / 2640000 * r ^ 4 +
    745609514077 / 660000000 * r ^ 5 - 4082067613 / 11264000 * r ^ 6 -
    5863654297153 / 35200000000 * r ^ 7 - 1111819499 / 11264000 * r ^ 8 +
    243910477397 / 21120000000 * r ^ 9 + 288303 / 5120000 * r ^ 10 -
    60219423 / 640000000 * r ^ 11 + 162129 / 5120000 * r ^ 12 - 67162733 / 3200000000 * r ^ 13 -
    104907 / 1600000000 * r ^ 15

/-- Product RY on b at radial degree 0, before normalization. -/
noncomputable def selfNHRYB0 (r : ℝ) : ℝ :=
  621291 / 400 + 47415349179 / 64000000 * r - 61407479 / 40000 * r ^ 2 -
    522218352591 / 6400000000 * r ^ 3 + 2611213 / 20000 * r ^ 4 -
    33892946019 / 250000000 * r ^ 5 + 16269 / 40000 * r ^ 6 + 1905194097 / 128000000 * r ^ 7 +
    4915162791 / 8000000000 * r ^ 9 - 27380727 / 32000000000 * r ^ 11

/-- Product RY on b at radial degree 2, before normalization. -/
noncomputable def selfNHRYB2 (r : ℝ) : ℝ :=
  1863873 / 1400 + 142246047537 / 224000000 * r - 68022041 / 20000 * r ^ 2 -
    17392021110423 / 22400000000 * r ^ 3 + 657186909 / 280000 * r ^ 4 -
    18710783561907 / 224000000000 * r ^ 5 - 10437421 / 35000 * r ^ 6 +
    9177447734631 / 56000000000 * r ^ 7 - 16269 / 40000 * r ^ 8 -
    245011028769 / 16000000000 * r ^ 9 - 14909860251 / 22400000000 * r ^ 11 +
    27380727 / 32000000000 * r ^ 13

/-- Product RY on b at radial degree 4, before normalization. -/
noncomputable def selfNHRYB4 (r : ℝ) : ℝ :=
  18827 / 25 + 1436828763 / 4000000 * r - 311634779 / 82500 * r ^ 2 -
    4695605942097 / 4400000000 * r ^ 3 + 1957464527 / 330000 * r ^ 4 +
    57543945732369 / 88000000000 * r ^ 5 - 1482474317 / 440000 * r ^ 6 +
    7785063590037 / 32000000000 * r ^ 7 + 9319381 / 20000 * r ^ 8 -
    2083620601767 / 11000000000 * r ^ 9 + 16269 / 40000 * r ^ 10 +
    253244448981 / 16000000000 * r ^ 11 + 5732959419 / 8000000000 * r ^ 13 -
    27380727 / 32000000000 * r ^ 15

/-- Product RY on v at radial degree 0, before normalization. -/
noncomputable def selfNHRYV0 (r : ℝ) : ℝ :=
  5832 / 5 - 354091419 / 100000 * r - 707773 / 800 * r ^ 2 + 8356358007 / 25600000 * r ^ 3 -
    334883 / 4000 * r ^ 4 - 24691512861 / 640000000 * r ^ 5 - 561 / 2000 * r ^ 6 +
    12532270851 / 3200000000 * r ^ 7 + 607211253 / 3200000000 * r ^ 9 +
    944163 / 1600000000 * r ^ 11

/-- Product RY on v at radial degree 2, before normalization. -/
noncomputable def selfNHRYV2 (r : ℝ) : ℝ :=
  34992 / 35 - 1062274257 / 350000 * r - 6643639 / 2800 * r ^ 2 +
    68985738081 / 17920000 * r ^ 3 + 35306757 / 28000 * r ^ 4 -
    1754125117191 / 4480000000 * r ^ 5 + 2337449 / 28000 * r ^ 6 +
    1006021343241 / 22400000000 * r ^ 7 + 561 / 2000 * r ^ 8 -
    81066692439 / 22400000000 * r ^ 9 - 847829763 / 4480000000 * r ^ 11 -
    944163 / 1600000000 * r ^ 13

/-- Product RY on v at radial degree 4, before normalization. -/
noncomputable def selfNHRYV4 (r : ℝ) : ℝ :=
  31104 / 55 - 10730043 / 6250 * r - 4582333 / 1650 * r ^ 2 + 94173914493 / 17600000 * r ^ 3 +
    16336256 / 4125 * r ^ 4 - 910565892231 / 220000000 * r ^ 5 - 72999371 / 44000 * r ^ 6 +
    15941219074377 / 35200000000 * r ^ 7 - 333251 / 4000 * r ^ 8 -
    351561928191 / 7040000000 * r ^ 9 - 561 / 2000 * r ^ 10 + 2157654807 / 640000000 * r ^ 11 +
    604464597 / 3200000000 * r ^ 13 + 944163 / 1600000000 * r ^ 15

/-- Low mean coefficient HBB from (7B.5), before normalization. -/
noncomputable def selfNHHBB (r : ℝ) : ℝ :=
  -233823 / 16000 + 851037 / 8000 * r + 1991235611 / 4800000 * r ^ 2 - 2334219 / 16000 * r ^ 3 -
    6623015773 / 9600000 * r ^ 4 + 39627 / 3200 * r ^ 5 + 6975467 / 25000 * r ^ 6 -
    113883 / 640000 * r ^ 8

/-- Low mean coefficient HBV from (7B.5), before normalization. -/
noncomputable def selfNHHBV (r : ℝ) : ℝ :=
  -54247 / 800 - 1789029 / 3200 * r + 233643577 / 480000 * r ^ 2 + 5332203 / 6400 * r ^ 3 -
    145849959 / 320000 * r ^ 4 - 18207 / 256 * r ^ 5 + 11711929 / 320000 * r ^ 6 +
    3927 / 32000 * r ^ 8

/-- Low mean coefficient HVV from (7B.5), before normalization. -/
noncomputable def selfNHHVV (r : ℝ) : ℝ :=
  -148 / 5 - 9537 / 32 * r + 367427 / 4800 * r ^ 2 + 867 / 32 * r ^ 3 - 334883 / 24000 * r ^ 4 -
    187 / 4000 * r ^ 6

/-- Low mean coefficient NBV from (7B.5), before normalization. -/
noncomputable def selfNHNBV (r : ℝ) : ℝ :=
  -51243 / 400 + 2121141 / 1600 * r + 7241493 / 80000 * r ^ 2 - 5392587 / 3200 * r ^ 3 -
    2169857 / 32000 * r ^ 4 + 18207 / 128 * r ^ 5 + 7001127 / 32000 * r ^ 6 +
    11781 / 16000 * r ^ 8

/-- Low mean coefficient RBB from (7B.5), before normalization. -/
noncomputable def selfNHRBB (r : ℝ) : ℝ :=
  5842131 / 8000 - 1511504389 / 800000 * r ^ 2 + 1331904227 / 1600000 * r ^ 4 +
    5570151 / 12500 * r ^ 6 - 341649 / 320000 * r ^ 8

/-- Low mean coefficient RBV from (7B.5), before normalization. -/
noncomputable def selfNHRBV (r : ℝ) : ℝ :=
  272379 / 400 - 111044423 / 80000 * r ^ 2 + 57810123 / 160000 * r ^ 4 +
    35135787 / 160000 * r ^ 6 + 11781 / 16000 * r ^ 8

/-- Low mean coefficient RVV from (7B.5), before normalization. -/
noncomputable def selfNHRVV (r : ℝ) : ℝ :=
  792 / 5 - 170173 / 800 * r ^ 2 - 334883 / 4000 * r ^ 4 - 561 / 2000 * r ^ 6

end HarmonicMap
