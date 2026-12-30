module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Three homogeneous inequalities in (WR6)

III.4B.3, `main.tex` lines 14266–14308. Use the exact coefficients
in the shifted variable and complete squares between adjacent
monomials with rational multipliers inside the positive margins.
-/

public section

namespace HarmonicMap

/-- Nonnegativity of the low quartic. -/
theorem self_wr_six_quartic (b z : ℝ) :
    0 ≤ 26904460769908497758539 / 5886738239782400000000 * b ^ 4 +
      131232928570500189087 / 21406320871936000000 * b ^ 3 * z +
      8838241055344534111961 / 2825634355095552000000 * b ^ 2 * z ^ 2 +
      4327739322928823 /
        2374961635200000 * b * z ^ 3 + 40473748511557 / 49944046152000 * z ^ 4 := by
  linarith only [sq_nonneg (b ^ 2), sq_nonneg (b * z), sq_nonneg (z ^ 2),
    sq_nonneg (b ^ 2 + 0.68 * b * z), sq_nonneg (b * z + 0.88 * z ^ 2)]

/-- Nonnegativity of the projected difference at zero. -/
theorem self_wr_six_sextic_zero (b z : ℝ) :
    0 ≤ 95823632275575193897590351413346069100201 /
        8895477716355769528057868800000000000000 * b ^ 6 +
      688353152809833824951972027300978569327 / 88954777163557695280578688000000000000 * b ^ 5 * z +
      335105097859975170092007147410488718801 /
        30940792056889633141070848000000000000 * b ^ 4 * z ^ 2 +
      1705497815982596115274873537608334659277 /
        213491465192538468673388851200000000000 * b ^ 3 * z ^ 3 +
      6311656289033958129716059980011942443741 /
        2049518065848369299264532971520000000000 * b ^ 2 * z ^ 4 +
      6761126698911434678098120315736057573 / 3941380895862248652431794176000000000 * b * z ^ 5 +
      1423994685787353913331093575633693 / 2332178044888904528066150400000000 * z ^ 6 := by
  linarith only [sq_nonneg (b ^ 3), sq_nonneg (b ^ 2 * z),
    sq_nonneg (b * z ^ 2), sq_nonneg (z ^ 3),
    sq_nonneg (b ^ 3 + 0.36 * b ^ 2 * z),
    sq_nonneg (b ^ 2 * z + 0.43 * b * z ^ 2),
    sq_nonneg (b * z ^ 2 + 0.65 * z ^ 3)]

/-- Nonnegativity of the projected difference at one. -/
theorem self_wr_six_sextic_one (b z : ℝ) :
    0 ≤ 58254264617122540353673592858471351865001 /
        8895477716355769528057868800000000000000 * b ^ 6 +
      1040796876879817689591045970608353106607 /
        88954777163557695280578688000000000000 * b ^ 5 * z +
      9130799242967707920633508204960457332423 /
        711638217308461562244629504000000000000 * b ^ 4 * z ^ 2 +
      1384734156888737049931036079488038603277 /
        213491465192538468673388851200000000000 * b ^ 3 * z ^ 3 +
      5623097464435160514538501952124071275741 /
        2049518065848369299264532971520000000000 * b ^ 2 * z ^ 4 +
      6777422414039590213039129520315772773 / 3941380895862248652431794176000000000 * b * z ^ 5 +
      1423970721771983000765388817662493 / 2332178044888904528066150400000000 * z ^ 6 := by
  linarith only [sq_nonneg (b ^ 3), sq_nonneg (b ^ 2 * z),
    sq_nonneg (b * z ^ 2), sq_nonneg (z ^ 3),
    sq_nonneg (b ^ 3 + 0.90 * b ^ 2 * z),
    sq_nonneg (b ^ 2 * z + 0.43 * b * z ^ 2),
    sq_nonneg (b * z ^ 2 + 0.65 * z ^ 3)]

end HarmonicMap
