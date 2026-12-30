module

public import HarmonicMap.Defs.SelfHB

/-!
# The odd pair from angular degree one to two

III.5E.1 of `main.tex`. The weights are affine in the squared
radius. Order three denotes the tangential complement. The degree
twenty bounds include the binomial factors in (5E.1).
-/

@[expose] public section

namespace HarmonicMap

/-- Squared Frobenius bound for one direction, with the common weight suppressed. -/
noncomputable def selfOCThreeBlock (p : ℕ) (r u m h : ℝ) : ℝ :=
  let n := (p : ℝ) * (p + 3 : ℝ)
  let A := 1.29 - 0.35 * r ^ 2
  let N := 1.07 - 0.32 * r ^ 2
  let H := 1 + 0.60 * r ^ 2
  let a := (18 - n) / 96 * (u - h) ^ 2
  let b := n / 240 * (u - 3 * m + 2 * h) ^ 2
  let c := if p = 1 then (10 - n) / 40 * (u - m) ^ 2 else 0
  let d := (10 - n) / 1440 * (u + 12 * m + 7 * h) ^ 2
  let e := if p = 1 then (u + 4 * m + 5 * h) ^ 2 / 60 else 0
  let f := if p = 0 then 5 / 36 * (u + h) ^ 2 else 0
  if 2 < p then 5 * N * (u - m) ^ 2 / 24 else A * a + N * (b + c) + d + e + H * f

/-- The shifted entries in the first direction of (OC3). -/
noncomputable def selfOCThreeB (p : ℕ) (r : ℝ) : ℝ :=
  let s := r ^ 2
  let u := 289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3
  let m := 51.8925 * r - 4.7175 * r ^ 3
  selfOCThreeBlock p r u m (-76 + 246 * s - 75 * s ^ 2)

/-- The shifted entries in the second direction of (OC3). -/
noncomputable def selfOCThreeV (p : ℕ) (r : ℝ) : ℝ :=
  let s := r ^ 2
  let u := 102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
  let m := (-298.03125) * r + 27.09375 * r ^ 3
  selfOCThreeBlock p r u m (-64 + 168 * s)

/-- Upper coefficients bᵢ in (5E.1), for all four orders. -/
noncomputable def selfOCThreeCapB (r : ℝ) : ℝ :=
  (1 - r) ^ 10 *
    (2090 * r ^ 2 * (1 - r) ^ 8 +
      35340 * r ^ 3 * (1 - r) ^ 7 +
      295545 * r ^ 4 * (1 - r) ^ 6 +
      1519392 * r ^ 5 * (1 - r) ^ 5 +
      5465160 * r ^ 6 * (1 - r) ^ 4 +
      14341200 * r ^ 7 * (1 - r) ^ 3 +
      28721160 * r ^ 8 * (1 - r) ^ 2 +
      44677360 * r ^ 9 * (1 - r) +
      54503020 * r ^ 10) +
  r ^ 10 *
    (52403520 * r * (1 - r) ^ 9 +
      39806520 * r ^ 2 * (1 - r) ^ 8 +
      23566080 * r ^ 3 * (1 - r) ^ 7 +
      10736520 * r ^ 4 * (1 - r) ^ 6 +
      3736464 * r ^ 5 * (1 - r) ^ 5 +
      1002915 * r ^ 6 * (1 - r) ^ 4 +
      224580 * r ^ 7 * (1 - r) ^ 3 +
      59470 * r ^ 8 * (1 - r) ^ 2 +
      11880 * r ^ 9 * (1 - r) +
      1109 * r ^ 10)

/-- Upper coefficients vᵢ in (5E.1), for all four orders. -/
noncomputable def selfOCThreeCapV (r : ℝ) : ℝ :=
  (1 - r) ^ 10 *
    (190 * r ^ 2 * (1 - r) ^ 8 +
      1140 * r ^ 3 * (1 - r) ^ 7 +
      9690 * r ^ 4 * (1 - r) ^ 6 +
      46512 * r ^ 5 * (1 - r) ^ 5 +
      193800 * r ^ 6 * (1 - r) ^ 4 +
      620160 * r ^ 7 * (1 - r) ^ 3 +
      1637610 * r ^ 8 * (1 - r) ^ 2 +
      3023280 * r ^ 9 * (1 - r) +
      4803656 * r ^ 10) +
  r ^ 10 *
    (5710640 * r * (1 - r) ^ 9 +
      5668650 * r ^ 2 * (1 - r) ^ 8 +
      4418640 * r ^ 3 * (1 - r) ^ 7 +
      2751960 * r ^ 4 * (1 - r) ^ 6 +
      1348848 * r ^ 5 * (1 - r) ^ 5 +
      503880 * r ^ 6 * (1 - r) ^ 4 +
      141360 * r ^ 7 * (1 - r) ^ 3 +
      27550 * r ^ 8 * (1 - r) ^ 2 +
      3380 * r ^ 9 * (1 - r) +
      197 * r ^ 10)

/-- The available polynomial after the derivative cost in (OC3). -/
noncomputable def selfOCThreePrice (r : ℝ) : ℝ :=
  let s := r ^ 2
  (2.2 + 3.15 * s) * (4 * selfOCY r -
    8.85 * s * (1 - s) * ((19 - 6 * s) ^ 2 / 20 + 0.915))

end HarmonicMap
