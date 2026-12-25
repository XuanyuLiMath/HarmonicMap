# II.B.3 — `exterior_product_estimates` (main.tex 3127–3295)

**Verdict: the statement is TRUE exactly as written in `HarmonicMap/SixSphere/ExteriorProducts.lean`. No hypothesis is missing, no change needed.**
It also holds for every `k : ℕ` (no `k ≥ 6`), and most of it needs less than is assumed (see §1.2). Every constant of the paper checks (§4).

The route below never uses eigenvalues of `𝒯`, adjoint images, limits to zero axes, or summability of the series in (E.PE).

---------------------------------------------------------------------------------------------------
(Labels: `Q1`–`Q9` are the nine conjuncts; lemmas are `A*`, `B*`, `T*`, `D*`, `E*`, `F*`, `G*`.)

## 1. Statement and notation

### 1.1 Target (nine conjuncts, `s = firstHarmonicMass u`, `t = linkEnergy u - 6`, `D = sixHarmonics u x`)

```lean
theorem exterior_product_estimates {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (currentDefect u = (linkEnergy u - 6) + 6 * (1 - firstHarmonicMass u) ^ 2                    -- Q1
      + 21 / 4 * (firstHarmonicMass u ^ 2 * spread x)
      + 75 / 2 * firstHarmonicMass u * (1 - firstHarmonicMass u)
      - 25 / 4 * wedgeMass u - 3 * currentLoss u - 25 / 4 * transposeExcess u) ∧
    (currentLoss u = firstHarmonicMass u * (linkEnergy u - 6) * (sixHarmonics u x).kE            -- Q2
      - firstHarmonicMass u * (linkEnergy u - 6) + wedgeDefect u) ∧
    ((∑' i : ℕ, ((36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)                         -- Q3
        - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
        - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)))
      - 26.25 * evenContractionMass u
      ≤ (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u) ∧
    (9 * (loweredWedgeMass u + loweredMass u 2)                                                   -- Q4
      = 2 * (sixHarmonics u x).θ * degreeMass u 2 + transposeMass u 2 + 7 * loweredMass u 2
        - 11 * raisedMass u 2) ∧
    (loweredWedgeMass u
      ≤ 4 / 9 * (sixHarmonics u x).θ * degreeMass u 2 - 2 / 7 * loweredMass u 2) ∧                -- Q5
    (loweredMass u 2 ≤ 4 / 3 * (sixHarmonics u x).θ * degreeMass u 2) ∧                          -- Q6
    (contractionCost u 4 ≤ (0.20 * x 0 + 5.90 * (sixHarmonics u x).θ₄) * degreeMass u 4) ∧        -- Q7
    (∀ i : ℕ, contractionCost u (2 * i + 4) ≤ 17 / 8 * x 0 * degreeMass u (2 * i + 4)) ∧          -- Q8
    ((∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ - sphereAverage u‖ ^ 2                    -- Q9
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
      - loweredWedgeMass u - loweredMass u 2
      - (evenContractionMass u - firstHarmonicMass (evenContraction u))
      ≤ wedgeDefect u / (18 * firstHarmonicMass u))
```

### 1.2 Dictionary

`A = firstHarmonic u`, `v ξ = A ξ`, `V = normalizedHarmonic u = (√s)⁻¹ • A`, so `v = √s V`. `𝔼 n = EuclideanSpace ℝ (Fin (n+1))`,
`𝓛 n = Lp ℝ 2 (sphereMeasure (𝔼 n))`, `ε_α = EuclideanSpace.single α 1` in the target, `H_j = sphericalHarmonic 6 j`, `M_a = sphereMul 6 a`.

| paper | Lean |
|---|---|
| `u_j` | the classes `φ_α = harmonicProj 6 j (fun ξ => u ξ α) ∈ H_j` (`harmonicPart u j ξ α` is `φ_α ξ`) |
| `n_j`, `M'_j`, `N'_j`, `U'_j` | `degreeMass u j = ∑_α ‖φ_α‖²`, `weightedMass u j`, `weightedPair u j`, `transposeMass u j` |
| `‖d_j^+‖²`, `‖d_j^-‖²` | `raisedMass u j`, `loweredMass u j` (`0` for `j = 0`) |
| `W_2^-`, `D'_j` | `loweredWedgeMass u`, `contractionCost u j` |
| `ℛ, 𝒥, p_A, L_A, U_A` | `currentDefect, wedgeDefect, wedgeMass, currentLoss, transposeExcess` |
| `D_A` | `s² * spread x` |
| `p`, `‖V·p‖²`, `‖p∧v‖²` | `evenPart u`, `evenContractionMass u`, `evenWedgeMass u` (with `v`, not `V`: it is `s ‖p∧V‖²`) |
| `X` | `x 0` |

Which hypotheses are really used: Q1, Q2: only `IsSmoothLink` (+ `hF`, `hs`; `t ≠ 0` in Q2). Q3: `hu`, `hharm`, `hs`. Q4–Q8: only `hs`, `hF` (and `t ≠ 0` for `θ`): they are
statements about arbitrary classes `φ_α ∈ H_j`. Q9: `hu`, `hs`.

---------------------------------------------------------------------------------------------------
## 2. The mathematics

### 2.1 One array for everything

For a vector `a` put `D^m(a) φ = Π_m(⟨ξ,a⟩ φ)`. For a family `G = (G_α)` in `L²` put
```
t^m_{βα} = D^m(Vᵗ ε_β) G_α              ( = Π_m(V_β G_α) )
w^m_{αβ} = (t^m_{βα} - t^m_{αβ}) / √2   ( = Π_m((G ∧ V)_{αβ}) )
c^m      = ∑_α t^m_{αα}                 ( = Π_m(V · G) )
```
Write `T = ∑ ‖t_{βα}‖²`, `X = ∑ ⟨t_{βα}, t_{αβ}⟩`. Pure algebra: `∑_{αβ} ⟨w_{αβ}, w'_{αβ}⟩ = ∑⟨t_{βα},t'_{βα}⟩ - ∑⟨t_{βα},t'_{αβ}⟩`; in particular `W := ∑‖w‖² = T - X`, `T + X = 2T - W`.
All quantities of the chapter are such numbers with `G = u_j`:
`loweredWedgeMass = W^{1}(u_2)`, `raisedMass u j = ‖c^{j+1}(u_j)‖²`, `loweredMass u j = ‖c^{j-1}(u_j)‖²`.

Also `h_a := ∑_α (V e_a)_α G_α` (`= Π_j` of the coordinate `a` of `Vᵗu`); then `c^m = ∑_a D^m(e_a) h_a`, `X^m = ∑_{i,b} ⟨D^m(e_b) h_i, D^m(e_i) h_b⟩`, `U' = ∑_a ‖h_a‖²`.

### 2.2 Facts for `G_α ∈ H_{l+1}` (degree `j = l+1`), upper step `l+2`, lower step `l`

* (F0) `∑_β ‖Vᵗε_β‖² = 7 ∫|Vξ|² = 7`.
* (F1) ladder (`ladder_split`, valid for every direction `a`): `(2l+9) T⁺ = 7 n + (2l+5) T⁻`.
* (F2) `T⁺ + T⁻ = ∫ |V|² |u_j|² = n - M'`. With (F1): **`(4l+14) T⁻ = (2l+2) n - (2l+9) M'`**.
* (F3) coordinates commute: `‖c⁺‖² + ‖c⁻‖² = X⁺ + X⁻`. Hence **`W⁺ + W⁻ + d⁺ + d⁻ = n - M'`**.
* (F4) `vector_ladder` for `h`: `(2l+7)(d⁻ - X⁻) = U' + (2l+5) d⁻ - (2l+9) d⁺`. Hence **`(2l+7)(W⁻ + d⁻) = (2l+7) T⁻ + U' + (2l+5) d⁻ - (2l+9) d⁺`**.

(`d^± = ‖c^±‖²`.) (F2)–(F4) give by `field_simp; ring`, with `j = l+1`, `ν = (j+1)(j+4)`:
**`(2j+7)/(j+1) W⁺ + (2j+3)/(j+4) W⁻ = (2+20/ν) n - (2+2.5/ν) M' - D'_j`** (F5).
Degree 0: `7⟨M_a φ, M_b ψ⟩ = ⟨a,b⟩⟨φ,ψ⟩` gives `T = n`, `X = d⁺ = U'/7`, `M' = 0`, `D'_0 = U'`, `W⁺ = n - U'/7`; (F3), (F5) hold with `W⁻ = d⁻ = 0`.

### 2.3 Frame inequalities (this is the only place where `hF` enters Q4–Q8)

`F_i := V e_i` satisfy `⟨F_i,F_j⟩ = x_i δ_ij`, `x_i ≥ 0`. With `f_i := (√x_i)⁻¹ F_i` (zero if `x_i = 0`: junk value `(√0)⁻¹ = 0` is exactly what is wanted),
`z_{iα} := D(e_i) G_α`, `g_ij := ∑_α f_j(α) z_{iα}`:
```
c = ∑_i √x_i g_ii,   T = ∑_i x_i ∑_α ‖z_iα‖² ≥ ∑_ij x_i ‖g_ij‖²  (Bessel),   X = ∑_ij √x_i √x_j ⟨g_ij, g_ji⟩.
```
* (I1) `d ≤ 7 T` (Cauchy on the diagonal).
* (I2) `T + X ≥ ½ ∑_ij ‖√x_i g_ij + √x_j g_ji‖² ≥ 2 ∑ x_i ‖g_ii‖² ≥ (2/7) d`, i.e. **`2 d ≤ 7 (2T - W)`**.
* (I3) degree 2 → 1: **`d ≤ 6 T`**. Put `C_ijk = D⁰(e_k) g_ij`. For `φ ∈ H_2`: `D⁰(a)D¹(b)φ = D⁰(b)D¹(a)φ` and `∑_i D⁰(e_i)D¹(e_i)φ = Π_0 φ = 0`; so `C_ijk = C_kji`, `∑_i C_iji = 0`.
  For `ψ ∈ H_1`, `‖ψ‖² = 7 ∑_k ‖D⁰(e_k)ψ‖²`. So it suffices that `∑_k ‖∑_i √x_i C_iik‖² ≤ 6 ∑_ijk x_i ‖C_ijk‖²`.
  Fix `k`, `q = √x_k`, `a_i = √x_i`, `t_i = ‖C_iik‖`, `τ_i = ‖C_iki‖` (`i ≠ k`), `T₀ = ‖C_kkk‖ ≤ ∑_{i≠k} τ_i`. Real lemma (A7):
  `(q T₀ + ∑_{i≠k} a_i t_i)² ≤ 6 [∑_{i≠k} (a_i²+q²) t_i² + q² T₀² + ∑_{i≠k} a_i² τ_i²]`.
  The right side uses the triples `(i,i,k), (k,i,i)` (`i ≠ k`) and `(i,k,i)` (all `i`), which are disjoint for all `k`, and `‖C_kii‖ = ‖C_iik‖`.
  Proof of the real lemma, `q > 0`: `r_i = q²/(a_i²+q²)`, `ρ = ∑ r_i`. (1) `q²T₀² ≤ ρ (q²T₀² + ∑a_i²τ_i²)`: clear if `ρ ≥ 1`; if `ρ < 1` then all `r_i ≤ ρ < 1`, so `a_i ≠ 0`,
  `q²/a_i² = r_i/(1-r_i) ≤ r_i/(1-ρ)`, and `T₀² ≤ (∑τ_i)² ≤ (∑ q²/a_i²)(∑ a_i²τ_i²/q²) ≤ ρ/(1-ρ) · ∑a_i²τ_i²/q²`. (2) `(∑a_i t_i)² ≤ (∑(1-r_i)) ∑(a_i²+q²)t_i²`, `∑(1-r_i) = 6-ρ`. (3) `p² ≤ ρL`, `r² ≤ cK` imply `(p+r)² ≤ (ρ+c)(L+K)`.
  **No positive-axes case and no continuity argument is needed.**
* (I4) `U' = ∑_i x_i ‖∑_α f_i(α)G_α‖² ≤ x_0 n` (Bessel, `x` antitone).
* (I5) for `j ≥ 2`: `(2j+7)/(j+1) d⁺ + (2j+3)/(j+4) d⁻ ≤ U'`. With `f = c⁺ ∈ H_{j+1}`, `g = c⁻ ∈ H_{j-1}`, `A = (2j+7)/(j+1)`, `B = (2j+3)/(j+4)`:
  `0 ≤ ∑_a ‖h_a - A D^j(e_a) f - B D^j(e_a) g‖² = U' - A d⁺ - B d⁻`, because `∑_a⟨h_a, D^j(e_a)f⟩ = ⟨c⁺,f⟩`, `∑‖D^j(e_a)f‖² = ‖f‖²/A`, `∑‖D^j(e_a)g‖² = ‖g‖²/B`, `∑⟨D^j(e_a)f, D^j(e_a)g⟩ = ⟨f,g⟩ = 0`.

### 2.4 Q4–Q8

`θ n_2 = n_2 - 11 M'_2/4` and `θ₄ n_4 = n_4 - 15 M'_4/8`, also when `n = 0` (then all `φ_α = 0`, `M' = 0`). So `T_2⁻ = 2θn_2/9` (`18T = 4n - 11M'`) and `T_4⁻ = 4θ₄n_4/13` (`26 T = 8n - 15M'`).
* Q4 is (F4) with `l = 1`: `9(W+d) = 9T + U' + 7d⁻ - 11d⁺`.
* Q5 = (I2): `W ≤ 2T - (2/7)d`. Q6 = (I3): `d ≤ 6T = (4/3)θn_2`.
* Q7: `W⁻ ≥ 0` in (F4), `l = 3`: `15 d⁺ ≤ 13T + U' - 2d⁻`; (I1) `d⁻ ≤ 7T`; `D'_4 = U'/8 + (9/8)d⁺ + (11/4)d⁻ ≤ .2U' + .3θ₄n + 2.6·(28/13)θ₄n = .2U' + 5.9 θ₄ n`; (I4).
* Q8, `j = 2i+4`: `(j-1)/(j+4) ≤ (j+6)/(j+1)`, so by (I5) `D'_j ≤ (5/ν + (j+6)/(j+1)) U' ≤ (17/8)U'` (`9j²+5j-164 ≥ 0`, **equality at `j = 4`**); (I4).

### 2.5 Q3 without any series

Let `G_j = u_j`, and for `j = 2i`: `B_i = w^{j+1}(u_j)`, `B'_{i+1} = w^{j+1}(u_{j+2})`, `c_i = c^{j+1}(u_j)`, `c'_{i+1} = c^{j+1}(u_{j+2})`.
* Cross terms (only degree `j+1` is shared by `ξ u_j` and `ξ u_{j+2}`): `N'_j = -(∑_{αβ}⟨B_i, B'_{i+1}⟩ + ⟨c_i, c'_{i+1}⟩)`.
* With (F3), (F5) the `i`-th term of the series equals
  `31.25 ‖B_i + B'_{i+1}‖² + 5 ‖(2i+6) B_i - (2i+1) B'_{i+1}‖²/((2i+1)(2i+6)) + 26.25 ‖c_i + c'_{i+1}‖² + (β_i - β_{i+1})`,
  `β_i = (26.25 + 5(4i+3)/(2i+4)) W⁻_{2i} + 26.25 d⁻_{2i} ≥ 0`, `β_0 = 0`.
* Telescoping: for every `N`, `∑_{i<N} term_i ≤ 31.25 S1 + 5 S2 + 26.25 S3`, and Bessel's inequality (finite `N`!) gives
  `S1 ≤ ‖p∧V‖² = evenWedgeMass/s`, `S3 ≤ evenContractionMass`, `(25/4) s S2 ≤ currentDefect`.
* If the series is summable, `Summable.tsum_le_of_sum_range_le`; if not, `∑' = 0` and the claim is `-26.25·(≥0) ≤ (≥0)/s`. **So summability is never proved.**

`(25/4) s S2 ≤ currentDefect` (per component `(α,β)`): the form is `ω = u∧du - (5/2) u∧dv + (3/2) v∧dv` (since `-v∧dv - (5/2)(u-v)∧dv` equals the last two).
For smooth `y` on `S⁶`: `2∫∑_i ω_i ∂_i y - ∫|∇y|² ≤ ∫∑_i ω_i²`. Key formula, `y ∈ H_{l+1}`, `w` smooth (Leibniz + Green three times):
```
2∫ w ⟨∇⟨ξ,a⟩, ∇y⟩ = (6+λ_{l+1}) ∫ w⟨ξ,a⟩y - ∫⟨∇w, ∇(⟨ξ,a⟩y)⟩
  ∫ w ⟨∇⟨ξ,a⟩, ∇y⟩ = (l+6)⟨D^{l+1}(a) Π_l w, y⟩ - (l+1)⟨D^{l+1}(a) Π_{l+2} w, y⟩.
```
Take `l = 2i`. The `u∧du` part pairs to `0` (`integral_wedgePairing_comm` with a constant). The `v∧dv` part pairs to `0` because `Π_{2i} v = 0`. The `u∧dv` part gives `-(5/2)√s ⟨Z_i, y⟩`, `Z_i = (2i+6)B_i - (2i+1)B'_{i+1}`.
Choose `y = ∑_{i<N} -(5/2)√s Z_i/λ_{2i+1}`.

### 2.6 Q1, Q2 (pointwise expansion, then nine integrals)

`⟨a∧b, c∧e⟩ = (a·c)(b·e) - (a·e)(b·c)`. At `ξ`: `U_i = ∂_i u`, `V_i = ∂_i v = A e_i - ξ_i v`, `q = u·v`. Then `|u|=1`, `u·U_i = 0`, `∑ξ_iU_i = 0`,
`∑_i (w·V_i)(w'·V_i) = Aᵗw·Aᵗw' - (w·v)(w'·v)`, `∑|V_i|² = 7s - |v|²`, `∑U_i·V_i = currentPairing u u A`, `∑⟨u∧U_i, v∧V_i⟩ = currentPairing u (A·) A`.
```
|ω|²      = |∇u|² + (25/4)(7s - |v|² - |Aᵗu|² + q²) + (9/4)(7s|v|² - |Aᵗv|²)
            - 5 cp(u,u) + 3 cp(u,A) - (15/2)(7s q - Aᵗu·Aᵗv)
J-density = |∇u|²|v|² + 7s - 7|v|² - |Aᵗu|² + 7q² - 2 q ∑U_i·V_i
```
Integrals: `∫|∇u|²=E`, `∫|v|²=s`, `∫q=s`, `∫q²=s-p_A`, `∫|Aᵗu|²=U_A+s`, `∫|Aᵗv|²=∫Aᵗu·Aᵗv=κ=s²(d+1)`, `∫cp(u,u)=6s`, `∫cp(u,A)=6s-L_A`,
`2∫q∑U_i·A e_i = ∫cp(u,A) + 7∫q² - ∫|Aᵗu|²` (`two_mul_integral_inner_mul_trace`).
Q1 is then `ring`; `J = ∫|∇u|²|v|² - ∫cp(u,A)`, and `s t k_E = sE - ∫|∇u|²|v|²` gives Q2.

### 2.7 Q9

For each pair let `g = (u∧v)_{αβ}`, `g₁ = ((p-ū)∧v)_{αβ}`. `∫g = 0`. For `k ≠ 1`: `Π_k g₁ = Π_k g` (`k` odd) or `0` (`k` even), because `(p∧v)(ξ) = ½((u∧v)(ξ) - (u∧v)(-ξ))` and `(ū∧v)` is linear.
So `18(‖Π_k g₁‖² - [k=1]‖Π_1g₁‖²) ≤ (λ_k-6)‖Π_k g‖²` for every `k` (`k=0`: both `0`; `k=1`: `0≤0`; `k=2`: `0 ≤ 8‖·‖²`; `k≥3`: `λ_k ≥ 24`). Summing (`hasSum_le`) and over `(α,β)`:
`18(∫|(p-ū)∧v|² - ∑‖Π_1g₁‖²) ≤ ∫|d(u∧v)|² - 6∫|u∧v|² ≤ 𝒥`. Finally `∑‖Π_1 g₁‖² = s W_2⁻`, `|(p-ū)∧V|² = |V|²|p-ū|² - (V·(p-ū))²`,
`∫(V·(p-ū))² - ‖c^1(u_2)‖² = ∫(V·p)² - ‖Π_1(V·p)‖²` (the difference `V·ū` lies in `H_1`).

---------------------------------------------------------------------------------------------------
## 3. Lemmas

New files (all with `module`, `@[expose] public section`, the two local notations `𝔼`, `𝓛` as in `Sphere/CurrentOperator.lean`):

| file | group | depends on |
|---|---|---|
| `HarmonicMap/LinearAlgebra/VectorArrays.lean` | A (abstract Hilbert space, real numbers) | Mathlib only |
| `HarmonicMap/Defs/DirStep.lean` | definitions | `Defs/CurrentOperator`, `Defs/SixSphereExterior` |
| `HarmonicMap/Sphere/DirStep.lean` | B | existing `Sphere/*` |
| `HarmonicMap/Link/TensorStep.lean` | T | A, B |
| `HarmonicMap/SixSphere/ExteriorDegree.lean` | D: Q4–Q8 | A, B, T |
| `HarmonicMap/SixSphere/ExteriorCurrent.lean` | E: Q3 | B, T, D1 |
| `HarmonicMap/SixSphere/NormalizedFrame.lean` | D3 | existing files only |
| `HarmonicMap/SixSphere/ExteriorIdentities.lean` | F: Q1, Q2 | D3 (F1 is proved here; put F1 at the top or in `Calculus/Bivector.lean` so that G can import it) |
| `HarmonicMap/SixSphere/ExteriorTail.lean` | G: Q9 | B, T, F1 |
| `HarmonicMap/SixSphere/ExteriorProducts.lean` | assembly | all |

**Parallel start:** A, B, D3, F1 are independent of each other; the rest of F needs only D3 and F1. Then T. Then D, E, G in parallel (E needs D1 only, G needs F1 only).

### Definitions (`Defs/DirStep.lean`, not frozen)
```lean
variable {d k : ℕ}
/-- `φ ↦ Π_m(⟨ξ, a⟩ φ)`; `degreeStep d m b` is the case `a = e_b`. -/
noncomputable def dirStep (d m : ℕ) (a : 𝔼 d) : 𝓛 d →L[ℝ] 𝓛 d :=
  (sphericalHarmonic d m).starProjection ∘L sphereMul d a
/-- `Π_m(V_β G_α)`. -/
noncomputable def tensorStep (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (β α : Fin (k + 1)) : 𝓛 d := dirStep d m (V.adjoint (EuclideanSpace.single β 1)) (G α)
/-- `Π_m((G ∧ V)_p)`. -/
noncomputable def wedgeStep (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) : 𝓛 d :=
  (√2)⁻¹ • (tensorStep m V G p.2 p.1 - tensorStep m V G p.1 p.2)
/-- `Π_m(V · G)`. -/
noncomputable def contractStep (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d) : 𝓛 d :=
  ∑ α, tensorStep m V G α α
/-- The classes `Π_j u_α`. -/
noncomputable def componentClass (j : ℕ) (u : (𝔼 d) → 𝔼 k) (α : Fin (k + 1)) : 𝓛 d :=
  harmonicProj d j fun ξ => u ξ α
-- for u : 𝔼 6 → 𝔼 k, V = normalizedHarmonic u:
noncomputable def raisedWedge (u) (j : ℕ) : ℝ := ∑ p, ‖wedgeStep (j + 1) (normalizedHarmonic u) (componentClass j u) p‖ ^ 2
noncomputable def loweredWedge (u) (j : ℕ) : ℝ :=
  if j = 0 then 0 else ∑ p, ‖wedgeStep (j - 1) (normalizedHarmonic u) (componentClass j u) p‖ ^ 2
/-- `T⁻` for degree `l + 1`. -/
noncomputable def loweredTensor (u) (l : ℕ) : ℝ :=
  ∑ β, ∑ α, ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2
```

### Group A — `VectorArrays.lean` (`𝓗` a real inner product space; `ι κ` finite, `DecidableEq ι`)
Common hypothesis `hF : ∀ i j, ∑ β, F i β * F j β = if i = j then x i else 0`, `hx : ∀ i, 0 ≤ x i`, `F : ι → κ → ℝ`.

* **A1** `sum_inner_sum_smul (hF) (z w : ι → 𝓗) : ∑ β, ⟪∑ i, F i β • z i, ∑ i, F i β • w i⟫ = ∑ i, x i * ⟪z i, w i⟫`. `sum_inner, inner_sum, real_inner_smul_*`, `Finset.sum_comm` twice, `hF`, `Finset.sum_ite_eq`. 20 lines.
* **A2** `bessel_rows (hF) (hx) (z : κ → 𝓗) : ∑ j, ‖∑ β, ((√(x j))⁻¹ * F j β) • z β‖ ^ 2 ≤ ∑ β, ‖z β‖ ^ 2`.
  Let `f j β = (√(x j))⁻¹ * F j β`, `g j` the inner sum. `f` satisfies `hF` with `x' j = if x j = 0 then 0 else 1`. `0 ≤ ∑_β ‖z β - ∑_j f j β • g j‖² = ∑‖z‖² - 2∑‖g‖² + ∑ x' j ‖g j‖²` (A1 for the last term) and `x' ≤ 1`. 45 lines.
* **A3** `frame_array (hF) (hx) (z : ι → κ → 𝓗)`: with `y β α = ∑ i, F i β • z i α` and `g i j = ∑ α, ((√(x j))⁻¹ * F j α) • z i α`,
  (a) `∑ α, y α α = ∑ i, √(x i) • g i i`; (b) `∑ β, ∑ α, ‖y β α‖^2 = ∑ i, x i * ∑ α, ‖z i α‖^2`; (c) `∑ β, ∑ α, ⟪y β α, y α β⟫ = ∑ i, ∑ j, √(x i) * √(x j) * ⟪g i j, g j i⟫`; (d) `∑ i, ∑ j, x i * ‖g i j‖^2 ≤ ∑ i, x i * ∑ α, ‖z i α‖^2`.
  First: `√(x j) • g i j = ∑ α, F j α • z i α` (if `x j = 0` then `∑β F j β² = 0`, so `F j = 0`: `Finset.sum_eq_zero_iff_of_nonneg`). (b) is A1 for each `α`; (d) is A2 for each `i`. 80 lines; state as four theorems if convenient.
* **A4** `normSq_sum_sqrt_le (hx) (t : ι → 𝓗) : ‖∑ i, √(x i) • t i‖ ^ 2 ≤ Fintype.card ι * ∑ i, x i * ‖t i‖ ^ 2`. `norm_sum_le`, `sq_sum_le_card_mul_sum_sq`, `Real.sq_sqrt`. 12 lines.
* **A5** `trace_frame_le (hF) (hx) (z)`: `‖∑ α, y α α‖^2 ≤ card ι * ∑ β, ∑ α, ‖y β α‖^2` **and** `2 * ‖∑ α, y α α‖^2 ≤ card ι * (∑ β, ∑ α, ‖y β α‖^2 + ∑ β, ∑ α, ⟪y β α, y α β⟫)`.
  First: A3(a), A4, `Finset.single_le_sum` (diagonal ≤ all), A3(d),(b). Second: `∑_ij (x_i‖g_ij‖² + √x_i√x_j⟨g_ij,g_ji⟩) = ½∑_ij ‖√x_i g_ij + √x_j g_ji‖²` (`Finset.sum_comm` on half of the first sum), drop `i ≠ j`. 60 lines.
* **A6** `sum_inner_wedge (t t' : κ → κ → 𝓗)`: `∑ p : κ × κ, ⟪(√2)⁻¹ • (t p.2 p.1 - t p.1 p.2), (√2)⁻¹ • (t' p.2 p.1 - t' p.1 p.2)⟫ = ∑ β, ∑ α, ⟪t β α, t' β α⟫ - ∑ β, ∑ α, ⟪t β α, t' α β⟫`. `Fintype.sum_prod_type`, `Finset.sum_comm`, `(√2)⁻¹*(√2)⁻¹ = 1/2`. 25 lines.
* **A7** (real numbers)
  ```lean
  theorem sq_add_sum_le {ι : Type*} (s : Finset ι) {q T : ℝ} {a t τ : ι → ℝ} (hT0 : 0 ≤ T)
      (hτ : ∀ i ∈ s, 0 ≤ τ i) (hT : T ≤ ∑ i ∈ s, τ i) :
      (q * T + ∑ i ∈ s, a i * t i) ^ 2 ≤ s.card * (∑ i ∈ s, (a i ^ 2 + q ^ 2) * t i ^ 2 + q ^ 2 * T ^ 2
        + ∑ i ∈ s, a i ^ 2 * τ i ^ 2)
  ```
  Proof in §2.3. Tools: `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` (three uses; the last one over `Fin 2` with `![p, r]`, `![ρ, c]`, `![L, K]`), `Finset.single_le_sum`, `sq_sum_le_card_mul_sum_sq` for `q = 0`. 70 lines.
* **A8**
  ```lean
  theorem normSq_trace_le {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) {C : Fin 7 → Fin 7 → Fin 7 → 𝓗}
      (hsymm : ∀ i j k, C i j k = C k j i) (htr : ∀ j, ∑ i, C i j i = 0) :
      ∑ k, ‖∑ i, √(x i) • C i i k‖ ^ 2 ≤ 6 * ∑ i, ∑ j, ∑ k, x i * ‖C i j k‖ ^ 2
  ```
  (i) index lemma for `F ≥ 0` on `Fin 7 × Fin 7 × Fin 7`: `∑ k, (∑ i ∈ univ.erase k, (F i i k + F k i i) + ∑ i, F i k i) ≤ ∑ i, ∑ j, ∑ k, F i j k`: write the left side as `∑ijk (if i=j ∧ i≠k then F else 0) + (if j=k ∧ i≠k ..) + (if i=k ..)`; the three conditions exclude each other. (35 lines, separate lemma `sum_three_diagonals_le`; do not `decide` or expand 343 terms.)
  (ii) for fixed `k`: triangle inequality, `C k k k = -∑_{i≠k} C i k i`, A7 with `s = univ.erase k` (`card = 6`), `q = √(x k)`, `a = √(x ·)`; `x k ‖C i i k‖² = x k ‖C k i i‖²` by `hsymm`. 45 lines.

### Group B — `Sphere/DirStep.lean` (general `d`; imports `Sphere/CurrentOperator`, `Link/DegreeMass` for smoothness helpers if needed)

* **B1** `dirStep_single : dirStep d m (EuclideanSpace.single b 1) = degreeStep d m b := rfl`; `dirStep_mem (m a φ) : dirStep d m a φ ∈ sphericalHarmonic d m`; `exists_clm_dirStep (m φ) : ∃ T : (𝔼 d) →L[ℝ] 𝓛 d, ∀ a, T a = dirStep d m a φ` (from `sphereMul_add`, `sphereMul_smul`, `LinearMap.toContinuousLinearMap`);
  `dirStep_eq_sum (b : OrthonormalBasis ι ℝ (𝔼 d)) (m a φ) : dirStep d m a φ = ∑ i, ⟪b i, a⟫ • dirStep d m (b i) φ` (`b.sum_repr'`). 35 lines.
* **B2** `inner_dirStep_left (m a φ) (hψ : ψ ∈ sphericalHarmonic d m) : ⟪dirStep d m a φ, ψ⟫ = ⟪φ, sphereMul d a ψ⟫` (copy of `inner_degreeStep_left`). 8 lines.
* **B3** for `hφ : φ ∈ sphericalHarmonic d (l + 1)`: `sphereMul d a φ = dirStep d (l+2) a φ + dirStep d l a φ` ∧ `(2*(l:ℝ)+d+3) * ‖dirStep d (l+2) a φ‖^2 = ‖a‖^2*‖φ‖^2 + (2*(l:ℝ)+d-1) * ‖dirStep d l a φ‖^2`.
  This is `ladder_split (H := sphericalHarmonic d) (m := sphereMul d) sphereMul_smul (fun a ha => sphere_harmonicLadder ha) l a hφ` (`Analysis/LadderSplit.lean`). 10 lines.
* **B4** `inner_sphereMul_dirStep` (`φ ψ` of degree `l+1`): `⟪sphereMul d a φ, sphereMul d b ψ⟫ = ⟪dirStep d (l+2) a φ, dirStep d (l+2) b ψ⟫ + ⟪dirStep d l a φ, dirStep d l b ψ⟫` (`ladder_split_inner`), and `inner_sphereMul_comm (a b φ ψ) : ⟪sphereMul d a φ, sphereMul d b ψ⟫ = ⟪sphereMul d b φ, sphereMul d a ψ⟫` (any `φ ψ`; `sphereMul_symm`, `sphereMul_comm`). 20 lines.
* **B5** degree zero, `φ ψ ∈ sphericalHarmonic d 0`: `sphereMul d a φ = dirStep d 1 a φ` ∧ `((d:ℝ)+1) * ⟪sphereMul d a φ, sphereMul d b ψ⟫ = ⟪a, b⟫ * ⟪φ, ψ⟫`.
  First part: `sphereMul_mem_of_zero` for the unit vector `a/‖a‖`. Second: `φ =ᵐ c`, `ψ =ᵐ c'` (`exists_harmonicPoly_of_mem`, `evalPoly_homogeneous_zero_const`), `inner_eq_integral_of_aeeq`, `sphere_inner_moment`. 40 lines.
* **B6** cross terms, `φ ∈ H_l`, `ψ ∈ H_{l+2}`: `⟪dirStep d (l+1) a φ, dirStep d (l+1) b ψ⟫ = ⟪sphereMul d a φ, sphereMul d b ψ⟫`.
  By B3 (at `l+1`) `sphereMul b ψ = dirStep (l+3) b ψ + dirStep (l+1) b ψ`; `⟪sphereMul a φ, dirStep (l+3) b ψ⟫ = ⟪φ, sphereMul a (·)⟫ = 0` by B3 at `l+2` and orthogonality (`(sphere_harmonicLadder _).orthogonal`); then B2. Works for `l = 0`. 25 lines.
* **B7** neighbours, every `Φ : 𝓛 d`: `dirStep d (l+1) a Φ = dirStep d (l+1) a ((sphericalHarmonic d l).starProjection Φ) + dirStep d (l+1) a ((sphericalHarmonic d (l+2)).starProjection Φ)`.
  Both sides lie in `H_{l+1}`; test with `ψ ∈ H_{l+1}`: B2, B3, `Submodule.inner_starProjection_left_eq_right`, orthogonality. Do it in an abstract Hilbert space with submodules `H_l, H_{l+1}, H_{l+2}` if `rw` on `Lp` is slow. 35 lines.
* **B8** sums over a basis `b : OrthonormalBasis ι ℝ (𝔼 d)`, `φ ∈ H_{l+1}`: `(2*(l:ℝ)+d+1) * ∑ i, ‖dirStep d l (b i) φ‖^2 = (l+1)*‖φ‖^2` and `(2*(l:ℝ)+d+1) * ∑ i, ‖dirStep d (l+2) (b i) φ‖^2 = (l+d)*‖φ‖^2`. `sum_normSq_apply_orthonormalBasis` with B1 and `EuclideanSpace.basisFun`, then `sum_normSq_degreeStep`. 15 lines.
* **B9** second step, `φ ∈ H_{l+2}`: `dirStep d l a (dirStep d (l+1) b φ) = dirStep d l b (dirStep d (l+1) a φ)` and `∑ i, dirStep d l (b i) (dirStep d (l+1) (b i) φ) = 0`.
  `dirStep l a (dirStep (l+3) b φ) = 0` (B3 + orthogonality), so both equal `Π_l(ξ_a ξ_b φ)`; `sphereMul_comm`. Trace: `∑ i, sphereMul (b i) (sphereMul (b i) φ) = φ` for any orthonormal basis (copy the proof of `sum_sphereMul_sphereMul` with `b.sum_sq_inner_left`), and `Π_l φ = 0`. 50 lines.
* **B10** (I5):
  ```lean
  theorem sum_normSq_ge_steps (l : ℕ) {h : Fin (d + 1) → 𝓛 d} (hh : ∀ a, h a ∈ sphericalHarmonic d (l + 2)) :
      (2 * (l : ℝ) + d + 5) / (l + 3) * ‖∑ a, degreeStep d (l + 3) a (h a)‖ ^ 2
        + (2 * (l : ℝ) + d + 1) / (l + d) * ‖∑ a, degreeStep d (l + 1) a (h a)‖ ^ 2 ≤ ∑ a, ‖h a‖ ^ 2
  ```
  (`hd : 0 < d` or state for `d = 6`; for `d = 6`, `j = l+2` these are `(2j+7)/(j+1)`, `(2j+3)/(j+4)`.) §2.3 (I5): `inner_degreeStep_left`, `sum_normSq_degreeStep` (at `l+2` for `f ∈ H_{l+3}`, at `l` for `g ∈ H_{l+1}`), B6 for the cross term, `sum_sphereMul_sphereMul`. After computing the four sums put `‖f‖²`, `‖g‖²` into real variables. 70 lines.
* **B11** parity: for `g : (𝔼 d) → ℝ`, `ContDiffOn ℝ ∞ (homExt g) {0}ᶜ`: `harmonicProj d j (fun ξ => g (-ξ)) = (-1:ℝ)^j • harmonicProj d j (fun ξ => g ξ)`.
  Both in `H_j`; pair with `φ ∈ H_j` having polynomial `P`: `inner_harmonicProj_eq_integral`; `P(-x) = (-1)^j P(x)` from `MvPolynomial.IsHomogeneous.eval_smul` with `c = -1`; `sphere_integral_eq_zero_of_odd` for `x ↦ P x * g (-x) - P (-x) * g x`. (`homExt (g ∘ neg) = homExt g ∘ neg`.) 50 lines.
* **B12** `harmonicProj_inner_linear (a : 𝔼 d) {j} (hj : j ≠ 1) : harmonicProj d j (fun ξ => ⟪(ξ : 𝔼 d), a⟫) = 0`. `exists_linear_mem a` (`Sphere/QuadraticMoment.lean`), `harmonicProj_of_ae_eq`, orthogonality of degrees. 15 lines.
* **B13** additivity: if `f =ᵐ Φ`, `g =ᵐ Ψ` then `harmonicProj d j (fun ξ => a * f ξ + b * g ξ) = a • harmonicProj d j f + b • harmonicProj d j g`. `harmonicProj_of_ae_eq`, `Lp.coeFn_add`, `Lp.coeFn_smul`. 15 lines.

### Group T — `Link/TensorStep.lean`

* **T1** (representation) for `V : (𝔼 d) →L[ℝ] 𝔼 k`, `g : sphere (0:𝔼 d) 1 → 𝔼 k`, `hG : ∀ α, (fun ξ => g ξ α) =ᵐ[sphereMeasure (𝔼 d)] G α`:
  `harmonicProj d m (fun ξ => bivector (g ξ) (V ξ) p) = wedgeStep m V G p` and `harmonicProj d m (fun ξ => ⟪V ξ, g ξ⟫) = contractStep m V G`.
  `(V ξ) β = ⟪ξ, V.adjoint (single β 1)⟫`; `coeFn_sphereMul`; `harmonicProj_of_ae_eq`; `map_sum/map_sub/map_smul`. Model: `harmonicProj_inner_degreePart`. 60 lines.
* **T2** `integral_normSq_clm_mul (V) (G G' : Fin (k+1) → 𝓛 d) : ∫ ξ, ‖V ξ‖^2 * ∑ α, G α ξ * G' α ξ ∂_ = ∑ β, ∑ α, ⟪sphereMul d (V.adjoint (single β 1)) (G α), sphereMul d (V.adjoint (single β 1)) (G' α)⟫`, with integrability of the left integrand (`L2.integrable_inner`, finite sums), and `∫ ∑ α, G α ξ * G' α ξ = ∑ α, ⟪G α, G' α⟫`. `∑_β ⟪ξ, Vᵗε_β⟫² = ‖V ξ‖²`. 45 lines.
* **T3** array identities for `G_α ∈ H_{l+1}` (sums over `β α`; `tm := tensorStep m V G`):
  (i) `(2*(l:ℝ)+d+3) * ∑∑ ‖t^{l+2}‖^2 = (∑ β, ‖V.adjoint (single β 1)‖^2) * ∑ α, ‖G α‖^2 + (2*(l:ℝ)+d-1) * ∑∑ ‖t^l‖^2` (B3);
  (ii) `∑∑‖t^{l+2}‖² + ∑∑‖t^l‖² = ∑ β, ∑ α, ‖sphereMul d (Vᵗε_β) (G α)‖²` (B4);
  (iii) `‖contractStep (l+2)‖² + ‖contractStep l‖² = ∑∑⟪t^{l+2} β α, t^{l+2} α β⟫ + ∑∑⟪t^l β α, t^l α β⟫` (B4 both parts). 50 lines.
* **T4** the source form: with `h a := ∑ α, (V (single a 1)) α • G α`: `contractStep m V G = ∑ a, degreeStep d m a (h a)`, `∑ β, ∑ α, ⟪tensorStep m V G β α, tensorStep m V G α β⟫ = ∑ i, ∑ b, ⟪degreeStep d m b (h i), degreeStep d m i (h b)⟫` (B1 with `basisFun`; finite sums only), and for `G_α ∈ H_{l+1}` by `vector_ladder l`:
  `(2*(l:ℝ)+d+1) * (‖contractStep l V G‖^2 - ∑∑⟪t^l β α, t^l α β⟫) = ∑ a, ‖h a‖^2 + (2*(l:ℝ)+d-1)*‖contractStep l V G‖^2 - (2*(l:ℝ)+d+3)*‖contractStep (l+2) V G‖^2`. 60 lines.
* **T5** cross version, `G_α ∈ H_l`, `G'_α ∈ H_{l+2}`: `∑∑⟪t^{l+1}(G) β α, t^{l+1}(G') β α⟫ = ∑ p, ⟪wedgeStep (l+1) V G p, wedgeStep (l+1) V G' p⟫ + ⟪contractStep (l+1) V G, contractStep (l+1) V G'⟫` (A6, B6, `inner_sphereMul_comm`). 25 lines.
* **T6** linearity in `G`: `tensorStep/wedgeStep/contractStep m V (G + G') = … + …` and `c • G`; and `wedgeStep m (c • V) G = c • wedgeStep m V G`. `simp [map_add, map_smul, smul_add]` + `module`. 20 lines.
* **T7** link quantities (`u : 𝔼 6 → 𝔼 k`, no smoothness needed; `V = normalizedHarmonic u`, `G_j = componentClass j u`):
  `raisedMass u j = ‖contractStep (j+1) V G_j‖^2`; `loweredMass u (l+1) = ‖contractStep l V G_{l+1}‖^2`; `loweredWedgeMass u = loweredWedge u 2`; `degreeMass u j = ∑ α, ‖G_j α‖^2` (`harmonicComponentSq_eq_normSq`);
  `hs → ∑ β, ‖V.adjoint (single β 1)‖^2 = 7` (`sum_normSq_adjoint_eq_sphere_integral`, `firstHarmonicMass`);
  `hs → transposeMass u j = ∑ a, ‖∑ α, (V (b a)) α • G_j α‖^2` for every orthonormal basis `b` of the source (`‖Aᵗw‖² = ∑_a ⟪w, A (b a)⟫²`, `A = √s • V`). 80 lines, split in two theorems.
* **T8** `weightedMass u j = degreeMass u j - ∑ β, ∑ α, ‖sphereMul 6 (Vᵗε_β) (G_j α)‖^2` and
  `weightedPair u j = -(∑ p, ⟪wedgeStep (j+1) V G_j p, wedgeStep (j+1) V G_{j+2} p⟫ + ⟪contractStep (j+1) V G_j, contractStep (j+1) V G_{j+2}⟫)`. T2, orthogonality of `H_j`, `H_{j+2}`, T5. 40 lines.

### Group D — `SixSphere/ExteriorDegree.lean` (Q4–Q8)

* **D1** `degree_balance (hs) (j : ℕ)`:
  `raisedWedge u j + raisedMass u j + loweredWedge u j + loweredMass u j = degreeMass u j - weightedMass u j` ∧
  `(2*(j:ℝ)+7)/(j+1) * raisedWedge u j + (2*(j:ℝ)+3)/(j+4) * loweredWedge u j = (2 + 20/nuDegree j) * degreeMass u j - (2 + 2.5/nuDegree j) * weightedMass u j - contractionCost u j`.
  `j = l+1`: D2 + T3(iii) + A6, then generalize the seven numbers and `field_simp; ring`. `j = 0`: B5, §2.2 last line. 80 lines (two lemmas).
* **D2** `degree_lowered (hs) (l : ℕ)`: `(4*(l:ℝ)+14) * loweredTensor u l = (2*l+2) * degreeMass u (l+1) - (2*l+9) * weightedMass u (l+1)` ∧
  `(2*(l:ℝ)+7) * (loweredWedge u (l+1) + loweredMass u (l+1)) = (2*l+7) * loweredTensor u l + transposeMass u (l+1) + (2*l+5) * loweredMass u (l+1) - (2*l+9) * raisedMass u (l+1)`. T3(i),(ii), T4, T7, T8, A6; `linarith` after `push_cast`. 45 lines. (Prove D2 before D1.)
* **D3** `normalized_frame (hF) (hs)`: `(∀ i j, ⟪V (e i), V (e j)⟫ = if i = j then x i else 0) ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7`. `hF.inner_firstHarmonic`, `(√s)⁻¹*(√s)⁻¹*(s*x) = x`; sum: `integral_normSq_clm (d := 6) (firstHarmonic u) e`. 25 lines. Put it in its own small file `SixSphere/NormalizedFrame.lean`, because F5 needs `∑ x = 7`; it is useful for II.B.1, II.B.2, II.B.4 too.
* **D4** `lowered_frame_bounds (hF) (hs) (l)`: `loweredMass u (l+1) ≤ 7 * loweredTensor u l` ∧ `2 * loweredMass u (l+1) ≤ 7 * (2 * loweredTensor u l - loweredWedge u (l+1))`. A5 with `F i β = (V (e i)) β`, `z i α = dirStep 6 l (e i) (G α)`; `tensorStep l V G β α = ∑ i, F i β • z i α` (B1); A6. 40 lines.
* **D5** `transposeMass_le (hF) (hs) (j) : transposeMass u j ≤ x 0 * degreeMass u j`. T7 with `b = e`: `‖∑ α, F i α • G α‖² = x i ‖∑ α, ((√(x i))⁻¹ F i α) • G α‖²`, `hF.antitone (Fin.zero_le i)`, A2. 30 lines.
* **D6** `lowered_two_le (hF) (hs) : loweredMass u 2 ≤ 6 * loweredTensor u 1`. §2.3 (I3): A3(a),(b),(d), `g i j = dirStep 6 1 (e i) φ_j` with `φ_j = ∑ α, ((√(x j))⁻¹ * F j α) • componentClass 2 u α ∈ H_2`, `C i j k = dirStep 6 0 (e k) (g i j)`, B9, B8 (`l = 0`: `7 * ∑ k ‖dirStep 6 0 (e k) ψ‖² = ‖ψ‖²`), A8. 65 lines.
* **D7** `theta_mul (ht) `: `(sixHarmonics u x).θ * degreeMass u 2 = degreeMass u 2 - 11/4 * weightedMass u 2` ∧ `(sixHarmonics u x).θ₄ * degreeMass u 4 = degreeMass u 4 - 15/8 * weightedMass u 4`. `sixHarmonics` with `if j = 1` false by `decide`; case `q = 0`: `degreeMass = 0` → every class is `0` → `weightedMass = 0` by T8. 40 lines.
* **D8** (Q4, Q5, Q6) from D2 (`l = 1`), D4, D6, D7: `linarith`. 25 lines.
* **D9** (Q7) D2 (`l = 3`), D4, D5, D7, `0 ≤ loweredWedge`; unfold `contractionCost u 4`, `norm_num`, then `nlinarith`/`linarith` with `transposeMass ≤ x 0 * n`. 25 lines.
* **D10** (Q8) `j = 2i+4 = l+2`, `l = 2i+2`: B10 with `h a = ∑ α, (V (single a 1)) α • G α` (T4, T7), D5, `0 ≤ raisedMass, loweredMass, transposeMass`; the scalar inequality `5/((j+1)(j+4)) + (j+6)/(j+1) ≤ 17/8`: `div_add_div _ _`, `div_le_div_iff₀`, `nlinarith`. 45 lines.

### Group E — `SixSphere/ExteriorCurrent.lean` (Q3)

* **E1** `gradInner_mul_left_sphere` (scalar smooth `f g h`, `ξ` on the sphere): `gradInner (homExt fun ζ => f ζ * g ζ) (homExt h) ξ = f ξ * gradInner (homExt g) (homExt h) ξ + g ξ * gradInner (homExt f) (homExt h) ξ`. `HasFDerivAt.fun_mul`, as in `energy_split` of `Sphere/EnergyProduct.lean`. 25 lines.
* **E2** the key formula of §2.5:
  ```lean
  theorem integral_mul_gradInner_inner {w : (𝔼 6) → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a : 𝔼 6) {l : ℕ}
      {P : MvPolynomial (Fin 7) ℝ} (hP : P.IsHomogeneous (l + 1))
      (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) {ψ : 𝓛 6} (hψ : ψ ∈ sphericalHarmonic 6 (l + 1))
      (hψP : ψ =ᵐ[sphereMeasure (𝔼 6)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 6) i) P) :
      ∫ ξ, w ξ * gradInner (homExt fun x => ⟪x, a⟫) (homExt fun x => MvPolynomial.eval (fun i => x i) P) ξ ∂(sphereMeasure (𝔼 6))
        = (l + 6) * ⟪dirStep 6 (l + 1) a (harmonicProj 6 l fun ξ => w ξ), ψ⟫
          - (l + 1) * ⟪dirStep 6 (l + 1) a (harmonicProj 6 (l + 2) fun ξ => w ξ), ψ⟫
  ```
  Split: **E2a** for smooth `w v y`: `2∫ w⟨∇v,∇y⟩ = ∫⟨∇v,∇(w y)⟩ + ∫⟨∇y,∇(w v)⟩ - ∫⟨∇w,∇(v y)⟩` (E1, `gradInner_comm`; 35 lines). **E2b**: `sphere_green_identity` with `laplacian_homExt_linear` (`6`), `laplacian_homExt_harmonicPoly` (`λ_{l+1}`); for the last term `⟪x,a⟫ P = G + ‖x‖² Q` (`exists_inner_mul_harmonicPoly a hP hP'`), so on the sphere `v y = G + Q` (use the argument of `gradNormSq_homExt_congr` for `gradInner`), Green for `G` and `Q` separately (`λ_{l+2}`, `λ_l`). (55 lines.) **E2c**: `∫ w G = ⟪Π_{l+2} w, sphereMul a ψ⟫`, `∫ w Q = ⟪Π_l w, sphereMul a ψ⟫` (`exists_mem_of_harmonicPoly`, `inner_harmonicProj_eq_integral`, `sphereMul a ψ = γ + θ` a.e., orthogonality), then B2. (35 lines.) Coefficients: `6 + λ_{l+1} - λ_{l+2} = -2(l+1)`, `6 + λ_{l+1} - λ_l = 2(l+6)`.
* **E3** test function: for `ψ : ℕ → 𝓛 6`, `ψ i ∈ sphericalHarmonic 6 (2*i+1)`, and `N`, `∃ y, ContDiffOn ℝ ∞ (homExt y) {0}ᶜ ∧ (∫ gradNormSq (homExt y) = ∑ i ∈ range N, sphericalEigenvalue 6 (2*i+1) * ‖ψ i‖^2) ∧ ∀ w a, ContDiffOn … → ∫ ξ, w ξ * gradInner (homExt fun x => ⟪x, a⟫) (homExt y) ξ = ∑ i ∈ range N, ((2*i+6) * ⟪dirStep 6 (2*i+1) a (harmonicProj 6 (2*i) w), ψ i⟫ - (2*i+1) * ⟪dirStep 6 (2*i+1) a (harmonicProj 6 (2*i+2) w), ψ i⟫)`.
  Choose polynomials `P i` (`exists_harmonicPoly_of_mem`), `y = fun x => ∑ i ∈ range N, eval P_i x`; `gradInner` linear in finite sums; energy: `sphere_green_identity` + `harmonicPoly_integral_orthogonal`. 70 lines.
* **E4** one-form Bessel: for continuous-on-`{0}ᶜ` `ω : Fin 7 → 𝔼 6 → ℝ` and smooth `y`: `2 * ∫ ∑ i, ω i ξ * fderiv ℝ (homExt y) ξ (single i 1) - ∫ gradNormSq (homExt y) ξ ≤ ∫ ∑ i, ω i ξ ^ 2`. Pointwise square; `gradNormSq` in the standard basis (`sum_normSq_apply_orthonormalBasis`). 30 lines.
* **E5** component pairing. For `p = (α, β)`, `ω i ξ = (bivector (u ξ) (U_i ξ) - bivector (A ξ) (V_i ξ) - (5/2) • bivector (u ξ - A ξ) (V_i ξ)) p` and `y`, `ψ` as in E3:
  `∫ ∑ i, ω i ξ * fderiv ℝ (homExt y) ξ (single i 1) = -(5/2) * √s * ∑ i ∈ range N, ⟪(2*i+6) • wedgeStep (2*i+1) V G_{2i} p - (2*i+1) • wedgeStep (2*i+1) V G_{2i+2} p, ψ i⟫`.
  Pointwise `√2 ω = [u_α∂u_β - u_β∂u_α] - (5/2)[u_α∂v_β - u_β∂v_α] + (3/2)[v_α∂v_β - v_β∂v_α]`, `v_β = ⟪·, Aᵗε_β⟫`, `Aᵗε_β = √s • Vᵗε_β`. First bracket: `wedgePairing u (fun _ => ε_α) (fun x => y x • ε_β)`, integral `0` by `integral_wedgePairing_comm hu hharm` (the other side has a constant). Second: E3 with `w = u_α`. Third: E3 with `w = v_α` and B12 (`2i ≠ 1`, `2i+2 ≠ 1`). 100 lines; split the pointwise part off.
* **E6** `current_bessel (N) : 25/4 * s * ∑ i ∈ range N, (∑ p, ‖Z i p‖^2) / ((2*i+1)*(2*i+6)) ≤ currentDefect u`, `Z i p` the vector in E5. For each `p`: E4, E5 with `ψ i = (-(5/2)*√s/((2*i+1)*(2*i+6))) • Z i p`; sum over `p` (`EuclideanSpace.real_norm_sq_eq`, `integral_finsetSum`). 60 lines.
* **E7** (put it in `Link/TensorStep.lean`, group G needs it too) even part. `componentClass (2*i) (evenPart u) = componentClass (2*i) u`, `componentClass (2*i+1) (evenPart u) = 0` (B11, B13); smoothness of `evenPart u`. 30 lines.
* **E8** `even_bessel (hs) (N)`: `s * ∑ i ∈ range N, ∑ p, ‖B_i p + B'_{i+1} p‖^2 ≤ evenWedgeMass u` and `∑ i ∈ range N, ‖c_i + c'_{i+1}‖^2 ≤ evenContractionMass u`.
  T1 for `g = evenPart u`, B7, T6, E7 give `harmonicProj 6 (2i+1)` of the components; Bessel: `sphere_l2_parseval` with `sum_le_hasSum` on the image of `range N` under `i ↦ 2i+1`. 65 lines.
* **E9** `series_term (hs) (i)`: the identity of §2.5 for the `i`-th term, with `β i := (26.25 + 5*(4*i+3)/(2*i+4)) * loweredWedge u (2*i) + 26.25 * loweredMass u (2*i)`. D1 at `2i`, T8; `norm_add_sq_real`, `norm_sub_sq_real`, `Finset.sum_add_distrib`; note `loweredWedge u (2*(i+1))` unfolds to degree step `2*i+1`. After `generalize` of the sums `field_simp; ring`. 60 lines.
* **E10** Q3. `Finset.sum_range_sub'` for `β`, E6, E8, E9; `by_cases Summable`; `Summable.tsum_le_of_sum_range_le`, `tsum_eq_zero_of_not_summable`. 40 lines.

### Group F — `SixSphere/ExteriorIdentities.lean` (Q1, Q2)

* **F1** `inner_bivector (a b c e : 𝔼 k) : ⟪bivector a b, bivector c e⟫ = ⟪a,c⟫*⟪b,e⟫ - ⟪a,e⟫*⟪b,c⟫`; `bivector_sub_left`, `bivector_smul_right`. `PiLp.inner_apply`, `Fintype.sum_prod_type`, `Finset.sum_mul_sum`, `Real.mul_self_sqrt`. 35 lines. (Used by G as well.)
* **F2** `sum_inner_conformalField_linear (A) (w w' : 𝔼 k) (hξ)`: `∑ i, ⟪w, V_i⟫*⟪w', V_i⟫ = ⟪A.adjoint w, A.adjoint w'⟫ - ⟪w, A ξ⟫*⟪w', A ξ⟫` and `∑ i, ‖V_i‖^2 = ∑ i, ‖A (single i 1)‖^2 - ‖A ξ‖^2`, `V_i = conformalField (fun η => A η) (single i 1) ξ` (`conformalField_clm`). 40 lines.
* **F3** `currentDefect` density of §2.6: first `‖P - S - (5/2:ℝ) • (Q - S)‖^2 = ⟪P,P⟫ + 25/4*⟪Q,Q⟫ + 9/4*⟪S,S⟫ - 5*⟪P,Q⟫ + 3*⟪P,S⟫ - 15/2*⟪Q,S⟫`, then F1, F2, `inner_conformalField_eq_zero`, `wedgePairing_clm` (with `f = u` and `f = A`), `gradNormSq_homExt_eq_sum_conformalField`. 70 lines.
* **F4** `wedgeDefect` density of §2.6 (same tools). 55 lines.
* **F5** the integrals: `∫ ‖A.adjoint (A ξ)‖^2 = s^2 * (spread x + 1)` and `∫ ⟪A.adjoint (u ξ), A.adjoint (A ξ)⟫ =` the same: `integral_normSq_clm (d := 6) (k := 6) (A.adjoint ∘L A) e`, `integral_inner_clm hu hharm (A ∘L A.adjoint ∘L A) e`, `A.adjoint (A (e i)) = (s * x i) • e i`, D3's `∑ x = 7`; `∫ ⟪u, A ξ⟫ = s`; `∫ ⟪u, A ξ⟫^2 = s - wedgeMass u`; `∫ currentPairing u u A = 6*s` (`integral_currentPairing_self`); `∫ currentPairing u (A ·) A = 6*s - currentLoss u` (density identity `∑ ⟪u∧U_i, v∧V_i⟫ = currentPairing`). 75 lines.
* **F6** Q1: `integral_add/sub/const_mul` with integrability from `integrable_inner_field`, `integrable_currentPairing`, `continuousOn_gradNormSq`; `ring`. 45 lines.
* **F7** Q2: F4, `two_mul_integral_inner_mul_trace hu.contDiffOn A` (its sum has `A e_i` instead of `V_i`; equal because `∑ ξ_i U_i = 0`, or use `wedgePairing_clm`), `kE` unfolded (`lengthDefect`, `‖V ξ‖^2 = ‖A ξ‖^2 / s`), `mul_div_cancel₀` with `t ≠ 0`. 45 lines.

F uses `hharm` only through the signature of `integral_inner_clm`; that is fine.

### Group G — `SixSphere/ExteriorTail.lean` (Q9)

* **G1** abstract: `x - y ∈ K → ‖x‖^2 - ‖K.starProjection x‖^2 = ‖y‖^2 - ‖K.starProjection y‖^2`. 12 lines.
* **G2** `firstHarmonicMass h = harmonicComponentSq 6 1 h` for smooth scalar `h`. `firstHarmonic_apply`, `harmonicComponentSq_one`, `sphere_inner_moment`. 25 lines.
* **G3** `∫ ⟪V ξ, evenPart u ξ - ū⟫^2 = loweredMass u 2 + evenContractionMass u - firstHarmonicMass (evenContraction u)`. G1 with `K = H_1` (the difference is the linear form `⟪V ξ, ū⟫`), G2, T1, B7 (`l = 0`), `Π_0 (p - ū) = 0` (`exists_harmonicProj_zero`, `∫ evenPart u = ū`), `Π_2 (p - ū) = Π_2 u` (E7). 60 lines.
* **G4** same for the wedge: `∑ p, harmonicComponentSq 6 1 (fun ξ => bivector (evenPart u ξ - ū) (A ξ) p) = s * loweredWedgeMass u`. 40 lines.
* **G5** scalar gap: for smooth `g, g₁` with `∫ g = 0` and `∀ k ≠ 1, harmonicProj 6 k g₁ = if Odd k then harmonicProj 6 k g else 0`: `18 * (∫ g₁^2 - harmonicComponentSq 6 1 g₁) ≤ ∫ gradNormSq (homExt g) - 6 * ∫ g^2`. `hasSum_le` on `sphere_l2_parseval`, `sphere_dirichlet_parseval`, `hasSum_ite_eq`; §2.7. 55 lines.
* **G6** the hypotheses of G5 for `g = (u∧v)_p`, `g₁ = ((p-ū)∧v)_p` (mean: `sphere_integral_inner_mul_inner`, symmetry of `A Aᵗ`; projections: B11, B12, B13). 50 lines.
* **G7** `∑ p, ∫ gradNormSq (homExt g_p) = ∫ ∑ i, ‖bivector (U_i ξ) (A ξ) + bivector (u ξ) (V_i ξ)‖^2` (product rule) and `wedgeDefect u ≥ ∑ p, (∫ gradNormSq (homExt g_p) - 6 ∫ g_p^2)`. 45 lines.
* **G8** Q9: sum G5 over `p`, G4, `‖a ∧ V‖² = ‖V‖²‖a‖² - ⟪V,a⟫²` (F1), G3, `div_le_div`/`le_div_iff₀` with `18 s > 0`. 35 lines.

### Assembly — `ExteriorProducts.lean`: `⟨Q1, Q2, Q3, D8…, D9, D10, Q9⟩`, 25 lines.

Totals: about 64 lemmas, about 2900 lines (definitions 40, A 390, B 390, T 380, D 420, E 600, F 365, G 320, assembly 25). No lemma above 120 lines.

---------------------------------------------------------------------------------------------------
## 4. Numerical checks (scripts in `p2/py/II.B.3/`)

1. `sph.py` + `t1.py`, exact rational arithmetic, polynomial maps `u : S⁶ → ℝ^{k+1}`, `k+1 ∈ {2,3,8}`, degrees 0–6, ranks of `A` from 2 to 7 (zero axes included), random harmonic components. **Exact equality** verified for (F1)–(F5) at every degree `j ≤ 6` including `j = 0`, Q4, `T_2⁻ = 2θn/9`, `T_4⁻ = 4θ₄n/13`,
   the whole decomposition `∑ term_i - 26.25‖V·p‖² = ∑(31.25‖B+B'‖² + 5‖·‖²/((j+1)(j+6)))` (which includes the formula for `N'_j`), and `‖Π_{≥3}(V∧p')‖² = ∫φ²|p'|² - W_2⁻ - d_- - ‖Π_{≥3}(V·p)‖²`. Inequalities (I1), (I2), (I4), (I5), Q5–Q8 and Q3 (with `u∧du` removed, which is legitimate since it pairs to zero) hold; ratios left/right of Q5: up to .50, Q6: up to .17, Q7: up to .28.
2. `t2.py`: Q1, Q2 (both sides, explicit `7×7` bivectors and finite differences, 1-D quadrature) and Q9 for Möbius maps `c = .1, .3, .6` and two other `SO(6)`-equivariant unit maps: Q1 agrees to `2·10⁻⁹`, Q2 to `10⁻¹⁰`; Q9 holds with factor ≥ 8 to spare. (These maps are not harmonic; Q1, Q2, Q9 do not use harmonicity.)
3. `t3.py`: formula E2 exact for `l = 0,…,4`, ten random cases. `t5.py`: pairing E5 and the component Bessel bound E6 exact for `N = 2`, three random cases.
4. `t4.py`: sharp constant in A7 has supremum exactly 6 (200000 samples; 3.857 at equal axes), no violation in 100000 random instances; A8 in random instances; `D'_j ≤ (17/8)U'_j`: equality at `j = 4`, margin .34 at `j = 6`; Q7 constants are exactly `1/5` and `59/10`; (F5), the term identity and the square identity of §2.5 as rational identities.

**Every constant of the paper in 3127–3295 checks.** The only tight ones are `17/8` (at `j = 4`), `.20` and `5.90` (exact), and the factor 6 in (E.CT) (only in a limit of degenerate axes).

---------------------------------------------------------------------------------------------------
## 5. Risks and differences between definitions and paper

* `evenWedgeMass`, `wedgeMass`, `wedgeDefect`, `currentDefect` use `v = A ξ`; `raisedMass`, `loweredMass`, `loweredWedgeMass`, `evenContraction` use `V = v/√s`. Factor `s` between them (E8, G4).
* `conformalField (fun η => A η) e_i ξ = A e_i - ξ_i A ξ`, while `currentPairing` contains `A e_i`; `wedgePairing_clm` is the bridge. `gradNormSq` is computed in `stdOrthonormalBasis`, the definitions of this chapter in `EuclideanSpace.single i 1`: use `gradNormSq_homExt_eq_sum_conformalField` or `sum_normSq_apply_orthonormalBasis`.
* `harmonicProj 6 j` takes a function on the sphere subtype. `harmonicPart u j ξ α` is by definition the value of the class, so `hG` in T1 is `Filter.EventuallyEq.rfl`.
* `𝔼 6` is `EuclideanSpace ℝ (Fin (6 + 1))`; the statement has `Fin 7`. Existing files pass `(d := 6)` explicitly; do the same (`integral_normSq_clm (d := 6)`).
* `contractionCost u 0` has the coefficient `(0 - 1)·7/4 < 0` for `raisedMass u 0`; it is right (`D'_0 = U'_0`).
* `(4*(l:ℝ)+…)` casts: `((6 : ℕ) : ℝ)` appears after specializing `d`; `push_cast` first.
* `rw`/unification on `Lp` is slow (project memory): keep groups A and the ends of B7, B10, T4, D6, E9 in an abstract Hilbert space or replace sums by real variables with `generalize` before `field_simp; ring`; use term proofs `(h1.trans h2)` instead of `rw` chains.
* Highest risk: E5 (100 lines, three brackets), then D6 and E2. E can be started before D is finished: it only uses the statement D1.
* II.B.1, II.B.2 and II.B.4 can reuse B1–B13, T2, T7, T8, D3 (the exact formulas (E.L), (E.Q) in any direction `a` are B3 and D2's first line). If another planner introduces an operator like `dirStep`, keep one definition.

## 9. Status (2026-12-24, second half of the day)
Finished: groups A (`VectorArrays`), B1–B8, B11–B13 (`DirStep`, `ProjectionParity`), T1–T6 (`TensorStep`), T7 (`Work_T7`), T8 (`Work_T8`), D2 and D7 (`ThetaIdentity`), F (`ExteriorDensity`, `ExteriorIdentities`), B7 (`dirStep_eq_neighbours` in `ExteriorTail`).
Group D prover: first turn `Work_T7`, `Work_T8` into the final file `TensorLink`; then B9, B10 (file `DirStepSums`), D1, D4 (partial proof in `ZD45`), D5, D6, D8, D9, D10 in `ExteriorDegree`.
Group E prover: E1–E4 first (no T needed), then E5–E10, files `ExteriorTest` (E1–E4) and `ExteriorCurrent`. E7 is `harmonicProj_evenPart` in `ProjectionParity`.
The orchestrator writes group G (`ExteriorTail`) and the assembly (`ExteriorProducts`).
