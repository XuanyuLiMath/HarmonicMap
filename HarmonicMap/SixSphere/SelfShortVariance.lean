module

public import HarmonicMap.SixSphere.LengthVarianceConvex
public import HarmonicMap.SixSphere.SelfLengthVarianceCertificates

/-!
# Shorter length-variance estimates

III.1.9, `main.tex` lines 6605–6607, 6659 and 6704. Use the certificate from
III.1.8 at radius 0.82 with the smaller upper bound on the axes. At 0.872
and 1 use the method of II.C.2. The powers in each Bernstein identity below
are those of the two nonnegative linear distances to the interval endpoints,
scaled to have integral coefficients. Concavity in the spread then gives the
whole range up to 0.75.
-/

open MeasureTheory

public section

namespace HarmonicMap

private theorem short_cert_middle_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 0.872 (-0.744 + 0.03 * 0) 0.065 0.001855
      (0.0031 * 0) (49343 / 18147600 + (-0.01043) * 0)
      (0.04088 + (-0.01133) * 0) 0.00393 0.0386 0 φ := by
  unfold lengthCertificate
  rcases le_total φ 1 with h2 | h2
  · have hv : 0 ≤ 1 - φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (1479906252851 * (1 - φ) ^ 14 + 150051487532362 * φ * (1 - φ) ^ 13 +
        657967968624036 * φ ^ 2 * (1 - φ) ^ 12 + 2873326034091560 * φ ^ 3 * (1 - φ) ^ 11 +
        1788138632686750 * φ ^ 4 * (1 - φ) ^ 10 + 134433655128492 * φ ^ 5 * (1 - φ) ^ 9 +
        381103598344744 * φ ^ 6 * (1 - φ) ^ 8 + 127665581110815392 * φ ^ 7 * (1 - φ) ^ 7 +
        602596726996317735 * φ ^ 8 * (1 - φ) ^ 6 + 1026086054312953450 * φ ^ 9 * (1 - φ) ^ 5 +
        763432816709212316 * φ ^ 10 * (1 - φ) ^ 4 + 229414053068015832 * φ ^ 11 * (1 - φ) ^ 3 +
        24470239457098656 * φ ^ 12 * (1 - φ) ^ 2)
        / 181476000000000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h2]
  have hv : 0 ≤ 13 - 8 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
    (24470239457098656 * (φ - 1) ^ 2 * (13 - 8 * φ) ^ 12 +
      2670287089967311176 * (φ - 1) ^ 3 * (13 - 8 * φ) ^ 11 +
      127995823378577397044 * (φ - 1) ^ 4 * (13 - 8 * φ) ^ 10 +
      3518323320373849444590 * (φ - 1) ^ 5 * (13 - 8 * φ) ^ 9 +
      60651854171205733499745 * (φ - 1) ^ 6 * (13 - 8 * φ) ^ 8 +
      674748579020135112923936 * (φ - 1) ^ 7 * (13 - 8 * φ) ^ 7 +
      4919898325956633499151436 * (φ - 1) ^ 8 * (13 - 8 * φ) ^ 6 +
      27274655756713691992677504 * (φ - 1) ^ 9 * (13 - 8 * φ) ^ 5 +
      196215280500650872324351520 * (φ - 1) ^ 10 * (13 - 8 * φ) ^ 4 +
      1839865502690782082665512960 * (φ - 1) ^ 11 * (13 - 8 * φ) ^ 3 +
      12279366791593787441427611904 * (φ - 1) ^ 12 * (13 - 8 * φ) ^ 2 +
      44703251262884110567636353024 * (φ - 1) ^ 13 * (13 - 8 * φ) +
      67599663886234530562061961216 * (φ - 1) ^ 14)
      / 44305664062500000000000000 by positivity) ?_
  ring

private theorem short_cert_middle_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 0.872 (-0.744 + 0.03 * 0.75) 0.065 0.001855
      (0.0031 * 0.75) (49343 / 18147600 + (-0.01043) * 0.75)
      (0.04088 + (-0.01133) * 0.75) 0.00393 0.0386 0.75 φ := by
  unfold lengthCertificate
  rcases le_total φ 1 with h2 | h2
  · have hv : 0 ≤ 1 - φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (156932647324843 * (1 - φ) ^ 14 + 3200429268940826 * φ * (1 - φ) ^ 13 +
        17302438825905363 * φ ^ 2 * (1 - φ) ^ 12 + 62819428277367580 * φ ^ 3 * (1 - φ) ^ 11 +
        93742998297961025 * φ ^ 4 * (1 - φ) ^ 10 + 91408852153938306 * φ ^ 5 * (1 - φ) ^ 9 +
        58359420961753337 * φ ^ 6 * (1 - φ) ^ 8 + 1086163052225720536 * φ ^ 7 * (1 - φ) ^ 7 +
        4983558811981764405 * φ ^ 8 * (1 - φ) ^ 6 + 8405865229489311950 * φ ^ 9 * (1 - φ) ^ 5 +
        6207337468310499613 * φ ^ 10 * (1 - φ) ^ 4 + 1848242367409336236 * φ ^ 11 * (1 - φ) ^ 3 +
        194550885348521823 * φ ^ 12 * (1 - φ) ^ 2 + 1442613289346550 * φ ^ 13 * (1 - φ) +
        172804540231575 * φ ^ 14)
        / 1451808000000000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h2]
  have hv : 0 ≤ 13 - 8 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
    (6912181609263 * (13 - 8 * φ) ^ 14 + 969494395016556 * (φ - 1) * (13 - 8 * φ) ^ 13 +
      252092997137464110 * (φ - 1) ^ 2 * (13 - 8 * φ) ^ 12 +
      22833147531669973992 * (φ - 1) ^ 3 * (13 - 8 * φ) ^ 11 +
      1020036053057684214850 * (φ - 1) ^ 4 * (13 - 8 * φ) ^ 10 +
      26506342322662431920688 * (φ - 1) ^ 5 * (13 - 8 * φ) ^ 9 +
      423184263623340171517176 * (φ - 1) ^ 6 * (13 - 8 * φ) ^ 8 +
      4050019063412984820363520 * (φ - 1) ^ 7 * (13 - 8 * φ) ^ 7 +
      19624500864016322047391712 * (φ - 1) ^ 8 * (13 - 8 * φ) ^ 6 +
      14471276171054339229864960 * (φ - 1) ^ 9 * (13 - 8 * φ) ^ 5 +
      75668281257505144787567872 * (φ - 1) ^ 10 * (13 - 8 * φ) ^ 4 +
      7073705879251215690206183424 * (φ - 1) ^ 11 * (13 - 8 * φ) ^ 3 +
      72224592605667594562332395520 * (φ - 1) ^ 12 * (13 - 8 * φ) ^ 2 +
      304679676129783150130874155008 * (φ - 1) ^ 13 * (13 - 8 * φ) +
      491958499392336300906966958080 * (φ - 1) ^ 14)
      / 354445312500000000000000000 by positivity) ?_
  ring

private theorem short_cert_middle {d φ : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.75)
    (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 0.872 (-0.744 + 0.03 * d) 0.065 0.001855
      (0.0031 * d) (49343 / 18147600 + (-0.01043) * d)
      (0.04088 + (-0.01133) * d) 0.00393 0.0386 d φ :=
  lengthCertificate_nonneg_of_endpoints (d0 := 0) (d1 := 0.75) (by norm_num) (by norm_num)
    (by norm_num) hd hd' (short_cert_middle_left h0 h1) (short_cert_middle_right h0 h1)

private theorem short_cert_one_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 1 (-1 + 0.055 * 0) 0.08 0.00694
      (0.011 * 0) (5899 / 583200 + (-0.008) * 0)
      (-0.002 + (-0.0189) * 0) (-0.0178) 0.0644 0 φ := by
  unfold lengthCertificate
  rcases le_total φ (2 / 5) with h2 | h2
  · have hv : 0 ≤ 2 - 5 * φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (37898462 * (2 - 5 * φ) ^ 14 + 3469372340 * φ * (2 - 5 * φ) ^ 13 +
        125651855295 * φ ^ 2 * (2 - 5 * φ) ^ 12 + 2623953195700 * φ ^ 3 * (2 - 5 * φ) ^ 11 +
        36222299884138 * φ ^ 4 * (2 - 5 * φ) ^ 10 + 351945347181900 * φ ^ 5 * (2 - 5 * φ) ^ 9 +
        2476682606747839 * φ ^ 6 * (2 - 5 * φ) ^ 8 + 12714518967773560 * φ ^ 7 * (2 - 5 * φ) ^ 7 +
        47140963579532634 * φ ^ 8 * (2 - 5 * φ) ^ 6 + 122720592705033020 * φ ^ 9 * (2 - 5 * φ) ^ 5 +
        212521989687999725 * φ ^ 10 * (2 - 5 * φ) ^ 4 +
        220633238146024500 * φ ^ 11 * (2 - 5 * φ) ^ 3 +
        107908023925338750 * φ ^ 12 * (2 - 5 * φ) ^ 2 + 9496730913862500 * φ ^ 13 * (2 - 5 * φ) +
        4462824920203125 * φ ^ 14)
        / 3265920000000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h3 | h3
  · have hu : 0 ≤ 5 * φ - 2 := by linarith only [h2]
    have hv : 0 ≤ 1 - φ := by linarith only [h3]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (440772831625000 * (1 - φ) ^ 14 + 1678486723025000 * (5 * φ - 2) * (1 - φ) ^ 13 +
        24862142652491250 * (5 * φ - 2) ^ 2 * (1 - φ) ^ 12 +
        62953115939556000 * (5 * φ - 2) ^ 3 * (1 - φ) ^ 11 +
        74707828815056925 * (5 * φ - 2) ^ 4 * (1 - φ) ^ 10 +
        52170753164483610 * (5 * φ - 2) ^ 5 * (1 - φ) ^ 9 +
        23399127222411927 * (5 * φ - 2) ^ 6 * (1 - φ) ^ 8 +
        6965222559684648 * (5 * φ - 2) ^ 7 * (1 - φ) ^ 7 +
        1376313815124171 * (5 * φ - 2) ^ 8 * (1 - φ) ^ 6 +
        175454701665890 * (5 * φ - 2) ^ 9 * (1 - φ) ^ 5 +
        13527860024299 * (5 * φ - 2) ^ 10 * (1 - φ) ^ 4 +
        557229535164 * (5 * φ - 2) ^ 11 * (1 - φ) ^ 3 +
        9471211740 * (5 * φ - 2) ^ 12 * (1 - φ) ^ 2)
        / 94164702187500000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h3]
  have hv : 0 ≤ 13 - 8 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
    (17048181132 * (φ - 1) ^ 2 * (13 - 8 * φ) ^ 12 +
      1669754896380 * (φ - 1) ^ 3 * (13 - 8 * φ) ^ 11 +
      67465588586267 * (φ - 1) ^ 4 * (13 - 8 * φ) ^ 10 +
      1400067070590240 * (φ - 1) ^ 5 * (13 - 8 * φ) ^ 9 +
      14901962402596080 * (φ - 1) ^ 6 * (13 - 8 * φ) ^ 8 +
      95758703863281032 * (φ - 1) ^ 7 * (13 - 8 * φ) ^ 7 +
      2318972456364680445 * (φ - 1) ^ 8 * (13 - 8 * φ) ^ 6 +
      72232737670584314232 * (φ - 1) ^ 9 * (13 - 8 * φ) ^ 5 +
      1192762729675250568020 * (φ - 1) ^ 10 * (13 - 8 * φ) ^ 4 +
      11345418490273216721040 * (φ - 1) ^ 11 * (13 - 8 * φ) ^ 3 +
      64038559313137039696908 * (φ - 1) ^ 12 * (13 - 8 * φ) ^ 2 +
      201169535622150996386640 * (φ - 1) ^ 13 * (13 - 8 * φ) +
      272661117785944036791768 * (φ - 1) ^ 14)
      / 77865600585937500000 by positivity) ?_
  ring

private theorem short_cert_one_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 1 (-1 + 0.055 * 0.75) 0.08 0.00694
      (0.011 * 0.75) (5899 / 583200 + (-0.008) * 0.75)
      (-0.002 + (-0.0189) * 0.75) (-0.0178) 0.0644 0.75 φ := by
  unfold lengthCertificate
  rcases le_total φ (2 / 5) with h2 | h2
  · have hv : 0 ≤ 2 - 5 * φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (4132988461 * (2 - 5 * φ) ^ 14 + 314358798670 * φ * (2 - 5 * φ) ^ 13 +
        10538196962013 * φ ^ 2 * (2 - 5 * φ) ^ 12 + 211205085689780 * φ ^ 3 * (2 - 5 * φ) ^ 11 +
        2847750387116285 * φ ^ 4 * (2 - 5 * φ) ^ 10 + 27362412355199250 * φ ^ 5 * (2 - 5 * φ) ^ 9 +
        192862898877857573 * φ ^ 6 * (2 - 5 * φ) ^ 8 +
        1008916463010552920 * φ ^ 7 * (2 - 5 * φ) ^ 7 +
        3913453671368253663 * φ ^ 8 * (2 - 5 * φ) ^ 6 +
        11125160955942587890 * φ ^ 9 * (2 - 5 * φ) ^ 5 +
        22673826662918600575 * φ ^ 10 * (2 - 5 * φ) ^ 4 +
        32040640621558096500 * φ ^ 11 * (2 - 5 * φ) ^ 3 +
        29941189966969824375 * φ ^ 12 * (2 - 5 * φ) ^ 2 +
        17212802902286568750 * φ ^ 13 * (2 - 5 * φ) + 5031177185171109375 * φ ^ 14)
        / 104509440000000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h3 | h3
  · have hu : 0 ≤ 5 * φ - 2 := by linarith only [h2]
    have hv : 0 ≤ 1 - φ := by linarith only [h3]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (496906388658875000 * (1 - φ) ^ 14 + 928299846199300000 * (5 * φ - 2) * (1 - φ) ^ 13 +
        1382926428743782500 * (5 * φ - 2) ^ 2 * (1 - φ) ^ 12 +
        2124738715035792000 * (5 * φ - 2) ^ 3 * (1 - φ) ^ 11 +
        2303703751037852850 * (5 * φ - 2) ^ 4 * (1 - φ) ^ 10 +
        1594274060383850520 * (5 * φ - 2) ^ 5 * (1 - φ) ^ 9 +
        717931045168153539 * (5 * φ - 2) ^ 6 * (1 - φ) ^ 8 +
        214223404948205736 * (5 * φ - 2) ^ 7 * (1 - φ) ^ 7 +
        42204548196799272 * (5 * φ - 2) ^ 8 * (1 - φ) ^ 6 +
        5324109329461480 * (5 * φ - 2) ^ 9 * (1 - φ) ^ 5 +
        402225253686110 * (5 * φ - 2) ^ 10 * (1 - φ) ^ 4 +
        16222533858072 * (5 * φ - 2) ^ 11 * (1 - φ) ^ 3 +
        329908096422 * (5 * φ - 2) ^ 12 * (1 - φ) ^ 2 + 7582494240 * (5 * φ - 2) ^ 13 * (1 - φ) +
        250129539 * (5 * φ - 2) ^ 14)
        / 3013270470000000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h3]
  have hv : 0 ≤ 13 - 8 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
    (20260492659 * (13 - 8 * φ) ^ 14 + 3609262598958 * (φ - 1) * (13 - 8 * φ) ^ 13 +
      348736602256191 * (φ - 1) ^ 2 * (13 - 8 * φ) ^ 12 +
      19299800737374012 * (φ - 1) ^ 3 * (13 - 8 * φ) ^ 11 +
      633102741906012989 * (φ - 1) ^ 4 * (13 - 8 * φ) ^ 10 +
      12472341679201606974 * (φ - 1) ^ 5 * (13 - 8 * φ) ^ 9 +
      140976773507406043713 * (φ - 1) ^ 6 * (13 - 8 * φ) ^ 8 +
      814399593158496397376 * (φ - 1) ^ 7 * (13 - 8 * φ) ^ 7 +
      5795778939154486606032 * (φ - 1) ^ 8 * (13 - 8 * φ) ^ 6 +
      192918194618591110267104 * (φ - 1) ^ 9 * (13 - 8 * φ) ^ 5 +
      3777215204308950991468016 * (φ - 1) ^ 10 * (13 - 8 * φ) ^ 4 +
      39253144488802843158792192 * (φ - 1) ^ 11 * (13 - 8 * φ) ^ 3 +
      232682242424605238726976384 * (φ - 1) ^ 12 * (13 - 8 * φ) ^ 2 +
      752806562088857997665714688 * (φ - 1) ^ 13 * (13 - 8 * φ) +
      1039816829447504641883655936 * (φ - 1) ^ 14)
      / 311462402343750000000000 by positivity) ?_
  ring

private theorem short_cert_one {d φ : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.75)
    (h0 : 0 ≤ φ) (h1 : φ ≤ 13 / 8) :
    0 ≤ lengthCertificate 1 (-1 + 0.055 * d) 0.08 0.00694
      (0.011 * d) (5899 / 583200 + (-0.008) * d)
      (-0.002 + (-0.0189) * d) (-0.0178) 0.0644 d φ :=
  lengthCertificate_nonneg_of_endpoints (d0 := 0) (d1 := 0.75) (by norm_num) (by norm_num)
    (by norm_num) hd hd' (short_cert_one_left h0 h1) (short_cert_one_right h0 h1)

private theorem short_integrals {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.6) (hd : spread x ≤ 0.75) :
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 0.82 * firstLength x ξ - (-0.64 + 0.02 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.020 * spread x) ∧
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 0.872 * firstLength x ξ - (-0.744 + 0.03 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.0165 * spread x) ∧
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - (-1 + 0.055 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.0151 * spread x) := by
  have hdnn : 0 ≤ spread x := by unfold spread; positivity
  have hp1 : ∀ i, -1 ≤ x i - 1 := fun i => by linarith only [hx i]
  have hb : ∀ i, x i - 1 ≤ 1.6 := fun i => by linarith only [hX i]
  obtain ⟨-, hA3u, hA4u⟩ := power_sums_bounds hp1 hb
  have hsp : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by unfold spread; field_simp
  have hxa : ∀ i, x i ≤ (13 / 8) ^ 2 := fun i => by linarith only [hX i]
  rw [hsp] at hA3u hA4u
  have h2 := mul_nonneg hdnn (sub_nonneg.mpr hd)
  ring_nf at hA3u hA4u h2
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 13 / 8) (by norm_num) hxa
      (ε := 0.04) (lam := 0.000525) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => self_variance_cert_low hdnn (by linarith only [hd]) hφ0
        (hφa.trans (by norm_num)))) ?_
    rw [hsp]
    ring_nf
    linarith only [hA3u, hA4u, hdnn, h2]
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 13 / 8) (by norm_num) hxa
      (ε := 0.065) (lam := 0.001855) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => short_cert_middle hdnn hd hφ0 hφa)) ?_
    rw [hsp]
    ring_nf
    linarith only [hA3u, hA4u, hdnn, h2]
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 13 / 8) (by norm_num) hxa
      (ε := 0.08) (lam := 0.00694) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => short_cert_one hdnn hd hφ0 hφa)) ?_
    rw [hsp]
    ring_nf
    linarith only [hA3u, hA4u, hdnn, h2]

/-- The short-range bounds used in III.1.9, all valid up to spread 0.75. -/
theorem self_short_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.6) (hd : spread x ≤ 0.75) :
    (∀ r, 0.82 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.0207 * spread x) ∧
    (∀ r, 0.845 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.019 * spread x) ∧
    (∀ r, 0.872 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.0165 * spread x) ∧
    lengthVariance x 1 ≤ 0.0151 * spread x := by
  obtain ⟨hL, hM, hR⟩ := short_integrals hx hsum hX hd
  have hdnn : 0 ≤ spread x := by unfold spread; positivity
  have hi : ∀ r, 0.872 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.0165 * spread x := by
    intro r hr hr'
    let θ := (r - 0.872) / 0.128
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
    have hθ1 : θ ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.128)).mpr
      (by linarith only [hr'])
    have hrq : r = (1 - θ) * 0.872 + θ * 1 := by dsimp [θ]; ring
    have hint := lengthVariance_le_interpolate x (r0 := 0.872) (r1 := 1)
      (c0 := -0.744 + 0.03 * spread x) (c1 := -1 + 0.055 * spread x) hθ0 hθ1 hrq
    have hl := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hθ1)
    have hu := mul_le_mul_of_nonneg_left hR hθ0
    linarith only [hint, hl, hu, mul_nonneg hθ0 hdnn]
  have hlo (r : ℝ) (hr : 0.82 ≤ r) (hr' : r ≤ 0.872) :
      lengthVariance x r ≤ 0.0207 * spread x ∧
      (0.845 ≤ r → lengthVariance x r ≤ 0.019 * spread x) := by
    let θ := (r - 0.82) / 0.052
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
    have hθ1 : θ ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.052)).mpr
      (by linarith only [hr'])
    have hrq : r = (1 - θ) * 0.82 + θ * 0.872 := by dsimp [θ]; ring
    have hint := lengthVariance_le_interpolate x (r0 := 0.82) (r1 := 0.872)
      (c0 := -0.64 + 0.02 * spread x) (c1 := -0.744 + 0.03 * spread x) hθ0 hθ1 hrq
    have hl := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hθ1)
    have hu := mul_le_mul_of_nonneg_left hM hθ0
    constructor
    · linarith only [hint, hl, hu, mul_nonneg hθ0 hdnn, hdnn]
    intro h
    have hθ : 0.48 ≤ θ := (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.052)).mpr
      (by linarith only [h])
    linarith only [hint, hl, hu, mul_le_mul_of_nonneg_right hθ hdnn, hdnn]
  refine ⟨?_, ?_, hi, ?_⟩
  · intro r hr hr'
    rcases le_total r 0.872 with hm | hm
    · exact (hlo r hr hm).1
    linarith only [hi r hm hr', hdnn]
  · intro r hr hr'
    rcases le_total r 0.872 with hm | hm
    · exact (hlo r (by linarith only [hr]) hm).2 hr
    linarith only [hi r hm hr', hdnn]
  · have h := lengthVariance_le_interpolate x (r := 1) (θ := 1) (r0 := 0.872) (r1 := 1)
      (c0 := -0.744 + 0.03 * spread x) (c1 := -1 + 0.055 * spread x)
      (by norm_num) (by norm_num) (by ring)
    linarith only [h, hR]

end HarmonicMap
