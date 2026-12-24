module

public import HarmonicMap.SixSphere.LengthCertificateCore

/-!
# Length-variance certificate, row `r = 1`, small spread

Nonnegativity of the certificate `(C)` of `main.tex` (lines 3573–3726) for the first test constant
`r = 1` on the spread range `0 ≤ d ≤ 1/5` and `0 ≤ φ ≤ 3/2`. The two endpoint lemmas `d = 0` and
`d = 1/5` are exact Bernstein (positive-coefficient) certificates; the general case follows by
concavity in `d`.
-/

@[expose] public section

namespace HarmonicMap

/-- The certificate for the row `r = 1`, small spread, at `d = 0` on `[0, 3/2]`. -/
private theorem lengthCertificate_one_small_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 1 (-1 + 0 * 0) (1 / 8) (567 / 50000)
      (11 / 1000 * 0) (203 / 12500 + (-1 / 200) * 0)
      (-13 / 1000 + (-1 / 100) * 0) (-1 / 250) (19 / 250) 0 φ := by
  unfold lengthCertificate
  rcases le_total φ 1 with h | h
  · have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (φ - 1) ^ 2 * (83 * (1 - φ) ^ 12 + 101162 * φ * (1 - φ) ^ 11 +
          673991 * φ ^ 2 * (1 - φ) ^ 10 + 2727468 * φ ^ 3 * (1 - φ) ^ 9 +
          6072638 * φ ^ 4 * (1 - φ) ^ 8 + 8428996 * φ ^ 5 * (1 - φ) ^ 7 +
          6190634 * φ ^ 6 * (1 - φ) ^ 6 + 5625072 * φ ^ 7 * (1 - φ) ^ 5 +
          26383683 * φ ^ 8 * (1 - φ) ^ 4 + 49983698 * φ ^ 9 * (1 - φ) ^ 3 +
          34773743 * φ ^ 10 * (1 - φ) ^ 2 + 6754212 * φ ^ 11 * (1 - φ) + 498636 * φ ^ 12)
          / 12800000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 3 - 2 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (φ - 1) ^ 2 * (498636 * (3 - 2 * φ) ^ 12 + 11196684 * (φ - 1) * (3 - 2 * φ) ^ 11 +
        108074531 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 10 + 611791492 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 9 +
        2662985712 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 8 +
        12525195744 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 7 +
        62285944268 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 6 +
        247087614032 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 5 +
        682941914864 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 4 +
        1258305949824 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 3 +
        1478273735744 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 2 +
        1004989323520 * (φ - 1) ^ 11 * (3 - 2 * φ) + 301722886400 * (φ - 1) ^ 12)
        / 12800000 by positivity) ?_
  ring


/-- The certificate for the row `r = 1`, small spread, at `d = 1/5` on `[0, 3/2]`. -/
private theorem lengthCertificate_one_small_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 1 (-1 + 0 * (1 / 5)) (1 / 8) (567 / 50000)
      (11 / 1000 * (1 / 5)) (203 / 12500 + (-1 / 200) * (1 / 5))
      (-13 / 1000 + (-1 / 100) * (1 / 5)) (-1 / 250) (19 / 250) (1 / 5) φ := by
  unfold lengthCertificate
  rcases le_total φ 1 with h | h
  · have hv : 0 ≤ 1 - φ := by linarith
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (93545 * (1 - φ) ^ 14 + 3809630 * φ * (1 - φ) ^ 13 + 24825356 * φ ^ 2 * (1 - φ) ^ 12 +
          97303512 * φ ^ 3 * (1 - φ) ^ 11 + 219962616 * φ ^ 4 * (1 - φ) ^ 10 +
          312902960 * φ ^ 5 * (1 - φ) ^ 9 + 238265855 * φ ^ 6 * (1 - φ) ^ 8 +
          132378552 * φ ^ 7 * (1 - φ) ^ 7 + 542052549 * φ ^ 8 * (1 - φ) ^ 6 +
          1091802542 * φ ^ 9 * (1 - φ) ^ 5 + 757482190 * φ ^ 10 * (1 - φ) ^ 4 +
          125253200 * φ ^ 11 * (1 - φ) ^ 3 + 5216346 * φ ^ 12 * (1 - φ) ^ 2 +
          231012 * φ ^ 13 * (1 - φ) + 102951 * φ ^ 14)
          / 320000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith
  have hv : 0 ≤ 3 - 2 * φ := by linarith
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (102951 * (3 - 2 * φ) ^ 14 + 4092930 * (φ - 1) * (3 - 2 * φ) ^ 13 +
        80523747 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 12 + 912167260 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 11 +
        6286131481 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 10 +
        27322584604 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 9 +
        82122124680 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 8 +
        253014477408 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 7 +
        1156101325100 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 6 +
        4997163841744 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 5 +
        14888905793904 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 4 +
        28770513728640 * (φ - 1) ^ 11 * (3 - 2 * φ) ^ 3 +
        34809333489728 * (φ - 1) ^ 12 * (3 - 2 * φ) ^ 2 +
        24109336725760 * (φ - 1) ^ 13 * (3 - 2 * φ) + 7326628753664 * (φ - 1) ^ 14)
        / 320000000 by positivity) ?_
  ring


/-- The certificate for the row `r = 1` is nonnegative for `0 ≤ d ≤ 1/5` and `0 ≤ φ ≤ 3/2`. -/
theorem lengthCertificate_one_small {d φ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 5)
    (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 1 (-1 + 0 * d) (1 / 8) (567 / 50000) (11 / 1000 * d)
      (203 / 12500 + (-1 / 200) * d) (-13 / 1000 + (-1 / 100) * d) (-1 / 250) (19 / 250) d φ :=
  lengthCertificate_nonneg_of_endpoints (d0 := 0) (d1 := 1 / 5) (by norm_num) (by norm_num)
    (by norm_num) hd0 hd1 (lengthCertificate_one_small_left h0 h1)
    (lengthCertificate_one_small_right h0 h1)

end HarmonicMap
