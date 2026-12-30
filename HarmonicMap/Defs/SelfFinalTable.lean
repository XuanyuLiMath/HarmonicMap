module

public import HarmonicMap.Defs.SelfFinalPoly

/-!
# The data of the last finite check

III.8.5 and III.8.6 of `main.tex`: the rectangles in `(p, g)`, the four edges `L = 0, 1`,
`R = 0, R̄`, the multipliers (8.12), the vector (8.15) and the test at one index. The test
is (8.17) with the weaker conditions that the proof needs: `0 < B_*`, a non-strict discriminant, and
nonnegative `T`, `t_-`, `g`. The line that replaces the chord of the function in (FE2) has decimal
coefficients; the test `finalChord` checks that it lies below that function.

The coefficients are written once, for any type with `+`, `-`, `*` and the image `κ` of `ℚ`. They
are used for `PairPoly` in the finite check and for `ℝ` in the proof of its correctness.
-/

@[expose] public section

namespace HarmonicMap

/-- One rectangle and one edge, with the affine formulas for the piecewise functions on it. -/
structure FinalBox where
  /-- left end for `p` -/
  p₀ : ℚ
  /-- right end for `p` -/
  p₁ : ℚ
  /-- left end for `g` -/
  g₀ : ℚ
  /-- right end for `g` -/
  g₁ : ℚ
  /-- the price `c(p)` is `c₀ + c₁ p` -/
  c₀ : ℚ
  /-- slope of `c(p)` -/
  c₁ : ℚ
  /-- the price `C_L` is `d₀ + d₁ p` -/
  d₀ : ℚ
  /-- slope of `C_L` -/
  d₁ : ℚ
  /-- first entry of the column after (FI11) -/
  e₁ : ℚ
  /-- second entry of the column after (FI11) -/
  e₂ : ℚ
  /-- the ratio `T / a` is `t₀ + t₁ p` -/
  t₀ : ℚ
  /-- slope of `T / a` -/
  t₁ : ℚ
  /-- `min(g, .70)` is `q₀ + q₁ g` -/
  q₀ : ℚ
  /-- slope of `min(g, .70)` -/
  q₁ : ℚ
  /-- `min(g, 1)` is `h₀ + h₁ g` -/
  h₀ : ℚ
  /-- slope of `min(g, 1)` -/
  h₁ : ℚ
  /-- `R̄ + .22 L + .114 g` is `b₀ + b₁ p` -/
  b₀ : ℚ
  /-- slope of `R̄` in `p` -/
  b₁ : ℚ
  /-- the value of `L` -/
  L : ℚ
  /-- `0` on the edge `R = 0` and `1` on the edge `R = R̄` -/
  r : ℚ
  /-- the multiplier in (8.12) -/
  k : ℚ
  /-- the chord below the function in (FE2) is `f₀ + f₁ z` -/
  f₀ : ℚ
  /-- slope of the chord -/
  f₁ : ℚ

/-- Lines below the function in (FE2), in units `10⁻⁵` and `10⁻³`. The order is that of
`finalBox`: four edges for each of the six intervals in `g`, for each of the five in `p`. -/
def finalChords : List (Int × Int) :=
  [(-183618, 35515), (-130704, 21609), (-129968, 21403), (-116716, 18598),
   (-99240, 15125), (-82554, 12343), (-81325, 12155), (-66760, 10293),
   (-30447, 6729), (-23406, 5947), (-22558, 5862), (-15906, 5266),
   (8650, 3550), (12337, 3333), (12337, 3333), (12338, 3333),
   (27129, 2442), (32600, 2185), (33485, 2145), (38005, 1952),
   (51431, 1409), (52955, 1354), (53368, 1339), (54568, 1299),
   (-160444, 28331), (-124956, 20148), (-123909, 19889), (-108913, 17275),
   (-90692, 13583), (-75517, 11323), (-73884, 11088), (-58376, 9340),
   (-27017, 6314), (-19747, 5590), (-18625, 5483), (-11858, 4930),
   (12337, 3333), (12337, 3333), (12337, 3333), (12338, 3333),
   (29522, 2322), (35005, 2077), (35995, 2033), (40527, 1848),
   (52262, 1377), (53766, 1325), (54240, 1308), (55428, 1270),
   (-129516, 20780), (-115146, 18124), (-113066, 17784), (-96774, 15013),
   (-79668, 11642), (-63619, 9763), (-60904, 9458), (-45608, 8023),
   (-20467, 5603), (-13256, 4997), (-11670, 4867), (-5253, 4411),
   (12337, 3333), (12338, 3333), (12568, 3317), (15610, 3117),
   (33529, 2129), (38658, 1917), (39956, 1864), (44084, 1707),
   (53848, 1317), (55298, 1270), (55890, 1250), (56963, 1218),
   (-112562, 17757), (-96081, 14923), (-92663, 14247), (-81387, 12431),
   (-60824, 9501), (-40942, 7632), (-35923, 7202), (-28814, 6527),
   (-11996, 4909), (-3559, 4307), (-1042, 4137), (6072, 3696),
   (12338, 3333), (15814, 3107), (17581, 2998), (21019, 2801),
   (40067, 1862), (45445, 1657), (47000, 1600), (47000, 1600),
   (55754, 1256), (57208, 1212), (57953, 1189), (59016, 1159),
   (-97931, 15337), (-83248, 12779), (-77910, 11989), (-63207, 10129),
   (-40960, 7644), (-29959, 6670), (-27953, 6432), (-23610, 5974),
   (-3555, 4314), (5928, 3709), (9294, 3508), (12337, 3333),
   (15457, 3131), (20204, 2851), (22406, 2728), (26161, 2532),
   (45988, 1637), (47000, 1600), (47000, 1600), (47000, 1600),
   (57364, 1208), (58854, 1165), (59742, 1139), (60783, 1111)]

/-- The ends of the intervals in `p`. -/
def finalP : ℕ → ℚ
  | 0 => 0
  | 1 => 63 / 200
  | 2 => 1 / 2
  | 3 => 3 / 4
  | 4 => 9 / 10
  | _ => 1

/-- The ends of the intervals in `g`. -/
def finalG : ℕ → ℚ
  | 0 => 0
  | 1 => 3 / 25
  | 2 => 3 / 10
  | 3 => 1 / 2
  | 4 => 7 / 10
  | 5 => 1
  | _ => 5 / 3

/-- The multipliers (8.12). -/
def finalK (i j : ℕ) (L : ℚ) : ℚ :=
  match i with
  | 0 | 1 => if Nat.ble j 2 then L else (1 + L) / 2
  | 2 => if Nat.ble j 1 then L else if Nat.ble j 2 then (1 + L) / 2 else 1 + L / 2
  | 3 => if Nat.ble j 1 then 1 else 33 / 20
  | _ => 3

/-- The rectangle `i, j` on the edge `L = l`, `R = r R̄`. -/
def finalBox (i j l r : ℕ) : FinalBox where
  p₀ := finalP i
  p₁ := finalP (i + 1)
  g₀ := finalG j
  g₁ := finalG (j + 1)
  c₀ := match i with | 0 => 1311 / 10000 | 4 => 109 / 1000 | _ => 172 / 1000
  c₁ := match i with | 0 => 0 | 4 => -60 / 1000 | _ => -130 / 1000
  d₀ := if Nat.ble i 2 then 39 / 10000 else 13 / 1000
  d₁ := if Nat.ble i 2 then 127 / 10000 else 0
  e₁ := if Nat.ble j 2 then 46 / 1000 else if Nat.ble j 4 then 48 / 1000 else 44 / 1000
  e₂ := if Nat.ble j 2 then 90 / 1000 else if Nat.ble j 4 then 66 / 1000 else 52 / 1000
  t₀ := if Nat.ble i 2 then 1 else 1 + 43 / 100 * (3 / 4)
  t₁ := if Nat.ble i 2 then 43 / 100 else 0
  q₀ := if Nat.ble j 3 then 0 else 7 / 10
  q₁ := if Nat.ble j 3 then 1 else 0
  h₀ := if Nat.ble j 4 then 0 else 1
  h₁ := if Nat.ble j 4 then 1 else 0
  b₀ := if Nat.ble i 0 then 954 / 1000 else 954 / 1000 + 28 / 100 * (63 / 200)
  b₁ := if Nat.ble i 0 then 0 else -28 / 100
  L := l
  r := r
  k := finalK i j l
  f₀ := ((finalChords.getD (24 * i + 4 * j + 2 * l + r) (0, 0)).1 : ℚ) / 100000
  f₁ := ((finalChords.getD (24 * i + 4 * j + 2 * l + r) (0, 0)).2 : ℚ) / 1000

namespace FinalBox

variable {α : Type} [Add α] [Sub α] [Mul α] (κ : ℚ → α) (X : FinalBox) (p g : α)

/-- The value of `R` on the edge. -/
def genR : α :=
  κ X.r * (κ X.b₀ + κ X.b₁ * p - κ (22 / 100 * X.L) - κ (114 / 1000) * g)

/-- `δ = .05 + .19 p²`. -/
def genD : α := κ (5 / 100) + κ (19 / 100) * (p * p)

/-- The parameter `a`. -/
def genA : α := g + genD κ p + κ (8 / 100) * (X.genR κ p g + κ X.L)

/-- The upper parameter `T`. -/
def genT : α := (κ X.t₀ + κ X.t₁ * p) * X.genA κ p g

/-- The lower parameter `t_-`. -/
def genS : α := (κ 1 + κ (28 / 100) * p + κ (4 / 100) * (p * p)) * X.genA κ p g

/-- The lower bound `Z`. -/
def genZ : α :=
  κ (1324 / 100) - κ (378 / 100) * (p * p) + (κ (557 / 100) + κ (327 / 100) * p) * g -
    (κ (1033 / 100) - κ (26 / 100) * p) * X.genR κ p g -
    (κ (472 / 100 * X.L) - κ (126 / 100 * X.L) * p)

/-- The argument of the function in (FE2). -/
def genF : α :=
  κ (12 / 1000) + κ (22 / 100) * g + κ (4 / 100) * (p * p) +
    κ (12 / 1000) * (X.genR κ p g + κ X.L)

/-- The constant term `K`. -/
def genK : α :=
  let y := p * p
  let R := X.genR κ p g
  let l := κ X.L
  let q := κ X.q₀ + κ X.q₁ * g
  let e := genD κ p + κ (8 / 100) * l
  κ (840 / 100000) - κ (36 / 1000000) * l - κ (114 / 100000) * y - κ (128 / 1000000) * (g * y) +
    κ (1735 / 100000) * (y * (κ (7763 / 1000) - κ (488 / 100) * p - κ (468 / 1000) * y -
      κ (272 / 1000) * R - κ (357 / 1000) * l + κ (228 / 1000) * q - κ (309 / 1000) * (g * y))) +
    κ (1276 / 10000) * l - κ (858 / 10000) * (l * l) - κ (31 / 1000) * (R * l) -
    X.genA κ p g * (κ X.c₀ + κ X.c₁ * p + (κ X.d₀ + κ X.d₁ * p) * l) -
    κ (165 / 100000) * (X.genT κ p g * l) +
    (κ X.e₁ * (g * R) + κ X.e₂ * (R * (e + κ (202 / 1000) * (p * (g + e))) +
      (κ (8 / 100) + κ (1616 / 100000) * p) * (κ (66 / 100) * R - κ (1089 / 10000))) +
      κ (39 / 10000) * (R * l * (g + e)))

/-- The polynomial `P` in (8.14). -/
def genP : α :=
  let n := (κ (28064 / 100000) - κ (365 / 10000) * p) * p
  let R := X.genR κ p g
  X.genK κ p g + κ X.k * (κ (545 / 1000) * (n * n) - κ (3394 / 100000) + κ (24 / 10000 * X.L) +
    κ (241 / 10000 + 104 / 10000 * X.L) * R) + κ (253 / 10000) * X.genS κ p g -
    (κ (893 / 1000000) + κ (868 / 1000000) * p) * g

/-- The coefficient `I` without the maximum, with the chord for the function in (FE2). -/
def genI : α :=
  let y := p * p
  κ (3752 / 1000) - κ (3113 / 1000) * p - κ (1762 / 1000) * y + κ (1189 / 1000) * g -
    κ (239 / 1000) * X.genR κ p g + (κ (296 / 1000) + κ (281 / 1000) * X.genA κ p g) * κ X.L +
    (κ X.f₀ + κ X.f₁ * X.genF κ p g) +
    (κ X.q₀ + κ X.q₁ * g) * (κ (285 / 1000) + κ (70 / 1000) * p + κ (28 / 100) * y)

/-- The first entry of the maximum in the last line of (8.9). -/
def genN₁ : α := κ (144 / 1000) - κ (12 / 100) * p

/-- The second entry of the maximum. -/
def genN₂ : α :=
  κ (50 / 1000) + κ (455 / 1000) * p - κ (305 / 1000) * (p * (κ X.h₀ + κ X.h₁ * g))

/-- The coefficient `J`. -/
def genJ : α :=
  let R := X.genR κ p g
  κ (12220 / 100) - κ (1595 / 100) * p - κ (665 / 100) * (p * p) - κ (1117 / 100) * R -
    κ (1888 / 100 * X.L) - κ (1118 / 100 * X.L) * R - κ (346 / 100) * g

/-- The coefficient `D_-`. -/
def genMinus : α :=
  let R := X.genR κ p g
  κ (4993 / 1000) + κ (5412 / 1000) * p + κ (539 / 100) * (p * p) + κ (372 / 100) * R +
    κ (179 / 1000 * X.L) + κ (272 / 1000 * X.L) * R - κ (1848 / 1000) * g

/-- The coefficient `D_+`. -/
def genPlus : α :=
  let R := X.genR κ p g
  κ (1295 / 1000) + κ (91 / 100) * p - κ (219 / 100) * (p * p) - κ (287 / 100) * R +
    κ (156 / 100 * X.L) + κ (272 / 1000 * X.L) * R + κ (341 / 100) * g

/-- The coefficients `A₁`, `A₂` in (8.14), where `n` is an entry of the maximum. -/
def genAA (n : α) : α :=
  κ 20 * X.genP κ p g + g * (X.genI κ p g - n + κ (X.k * (35175 / 100000 + 4068 / 100000 * X.L)))

/-- The coefficient `B` in (8.14). -/
def genBB : α := κ 280 * X.genP κ p g + g * (X.genJ κ p g + κ (645 / 100 * X.k))

/-- The coefficient `C_-` in (8.14). -/
def genCMinus : α := g * (X.genMinus κ p g - κ (258 / 100 * X.k))

/-- The coefficient `C_+` in (8.14). -/
def genCPlus : α := g * (X.genPlus κ p g + κ (258 / 100 * X.k))

/-- The source `S` in (8.14). -/
def genSS : α :=
  (κ (1094 / 1000) + κ (117 / 1000) * p) * g + κ (148 / 1000) * (p * X.genT κ p g)

/-- The product `p² a`. -/
def genW : α := p * p * X.genA κ p g

end FinalBox

/-- The bilinear form `𝒬` before (8.16). Here `D` and `M` are the diagonal entries. -/
def finalQ (D M x₀ x₁ y₀ y₁ : ℚ) : ℚ :=
  (D * (x₀ * y₀) + 3266 / 100 * (x₀ * y₁ + x₁ * y₀) + M * (x₁ * y₁)) /
    (4 * (M * D - 3266 / 100 * (3266 / 100)))

/-- The conditions in (8.17) on `A_*`, `B_*`, `C_*` at one index, for the sign `σ`, in the weaker
form `0 < B_*` and `C_*² ≤ 4 B_* (A_* - .002)`. -/
def finalSign (p g Z T s w E A B C σ : ℚ) : Bool :=
  let D := Z + 464 / 10 + 712 / 100 * s
  let M := Z + 2287 / 100
  let h := 102 / 1000 * T - 116 / 1000 * w + 8 / 1000
  let k := 112 / 100 * T
  let a₀ := 20 * h + g * (311 / 10 + 55 / 10 * p)
  let a₁ := 20 * k + g * (11 / 10 * p - 23 / 10)
  let b₀ := g * (44 / 10 + 152 / 10 * p - 625 / 10 * σ)
  let b₁ := g * (28 / 10 + 33 / 10 * p - 125 / 10 * σ)
  let c₀ := 280 * h + 26 * g
  let c₁ := 280 * k + 5 * g
  let A' := A - 20 * E - finalQ D M a₀ a₁ a₀ a₁ / 20
  let B' := B - 280 * E - finalQ D M b₀ b₁ b₀ b₁ / 20 - finalQ D M c₀ c₁ c₀ c₁ / 280
  let C' := C + finalQ D M a₀ a₁ b₀ b₁ / 10
  decide (0 < B') && (decide (C' ≤ 0) && decide (2 / 1000 ≤ A') ||
    decide (C' * C' ≤ 4 * B' * (A' - 2 / 1000)))

/-- The three scalar inverse costs at one index. -/
def finalE (g Z T U : ℚ) : ℚ :=
  (1448 / 1000 * T + 187 / 1000 * g) * (1448 / 1000 * T + 187 / 1000 * g) /
      (4 * (Z + 3872 / 100 * T)) +
    134 / 1000 * g * (134 / 1000 * g) / (4 * (185 / 10 + 3872 / 100 * g)) +
    U * U / (4 * (4725 / 100 + 1168 / 100 * g))

/-- The chord is below all the affine functions in (FE2) at `z`. -/
def finalChord (X : FinalBox) (z : ℚ) : Bool :=
  let c := X.f₀ + X.f₁ * z
  decide (c ≤ 65 * (z - 1 / 100) - 154 / 100) && decide (c ≤ 26 * (z - 2 / 100) - 89 / 100) &&
    decide (c ≤ 114 / 7 * (z - 4 / 100) - 37 / 100) &&
    decide (c ≤ 68 / 10 * (z - 75 / 1000) + 20 / 100) &&
    decide (c ≤ 10 / 3 * (z - 125 / 1000) + 54 / 100) &&
    decide (c ≤ 16 / 10 * (z - 20 / 100) + 79 / 100) &&
    decide (c ≤ 72 / 100 * (z - 35 / 100) + 103 / 100) &&
    decide (c ≤ 35 / 100 * (z - 60 / 100) + 121 / 100) && decide (c ≤ 135 / 100)

/-- All tests at the index `(i, j)`; the arguments are the polynomials of (8.15). -/
def finalIndex (X : FinalBox) (i j : ℕ) (Z T s w U A₁ A₂ B Cm Cp F : PairPoly) : Bool :=
  let P := bernFour X.p₀ X.p₁ i
  let G := bernTwo X.g₀ X.g₁ j
  let v := fun q : PairPoly => rowsDot P G q.rows
  let p := v PairPoly.varP
  let g := v PairPoly.varG
  let E := finalE g (v Z) (v T) (v U)
  let A := if v A₁ ≤ v A₂ then v A₁ else v A₂
  decide (0 < v Z) && decide (0 ≤ v T) && decide (0 ≤ v s) && decide (0 ≤ g) &&
    decide (3266 / 100 * (3266 / 100) < (v Z + 2287 / 100) * (v Z + 464 / 10 + 712 / 100 * v s)) &&
    finalChord X (v F) &&
    finalSign p g (v Z) (v T) (v s) (v w) E A (v B) (v Cm) (-1) &&
    finalSign p g (v Z) (v T) (v s) (v w) E A (v B) (v Cp) 1

/-- The degree condition and all tests on one rectangle and one edge. -/
def finalEdge (X : FinalBox) : Bool :=
  let c := PairPoly.const
  let p := PairPoly.varP
  let g := PairPoly.varG
  let Z := X.genZ c p g
  let T := X.genT c p g
  let s := X.genS c p g
  let w := X.genW c p g
  let U := X.genSS c p g
  let A₁ := X.genAA c p g (FinalBox.genN₁ c p)
  let A₂ := X.genAA c p g (X.genN₂ c p g)
  let B := X.genBB c p g
  let Cm := X.genCMinus c p g
  let Cp := X.genCPlus c p g
  let F := X.genF c p g
  Z.degOk && T.degOk && s.degOk && w.degOk && U.degOk && A₁.degOk && A₂.degOk && B.degOk &&
    Cm.degOk && Cp.degOk && F.degOk &&
    (List.range 5).all fun i => (List.range 3).all fun j =>
      finalIndex X i j Z T s w U A₁ A₂ B Cm Cp F

/-- All four edges of one rectangle. -/
def finalRect (i j : ℕ) : Bool :=
  finalEdge (finalBox i j 0 0) && finalEdge (finalBox i j 0 1) && finalEdge (finalBox i j 1 0) &&
    finalEdge (finalBox i j 1 1)

end HarmonicMap
