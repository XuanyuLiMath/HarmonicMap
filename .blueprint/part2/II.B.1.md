# Plan II.B.1 — `degree_coupling`

Target file: `D:/27621/lean/HarmonicMap/HarmonicMap/SixSphere/DegreeCoupling.lean`. Paper: main.tex 2883–2996, 1354–1372.
**No Lean was run for this plan.** Code below is a guide; names marked ✔ were found by grep in the repository or in Mathlib.

## 0. Target and verdict

```lean
theorem degree_coupling {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (∀ j, 2 ≤ j → |(sixHarmonics u x).N j|
      ≤ x 0 / 4 * √((sixHarmonics u x).q j * (sixHarmonics u x).q (j + 2))) ∧
    (∀ j, 2 ≤ j → (sixHarmonics u x).M j
      ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * (sixHarmonics u x).q j) ∧
    (sixHarmonics u x).N 2 ^ 2 ≤ (sixHarmonics u x).q 2 * (sixHarmonics u x).q 4
      * (0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * (sixHarmonics u x).θ) ∧
    0 ≤ (sixHarmonics u x).θ ∧
    ((sixHarmonics u x).q 2 ≠ 0 → 1 - 5 * √(spread x / 6) ≤ (sixHarmonics u x).θ)
```

**Verdict: TRUE exactly as stated.** Do not change the statement.
`hu` is **not used** by the proof (`harmonicProj` is `0` for a function that is not in L², and everything below still holds). Keep it and
write `set_option linter.unusedVariables false in` in front of the theorem, as was done in `SixSphere/StrainScalar.lean` (FILL.md, "Remarks").
`hs` gives `∑ x_i = 7`, `x_i ≥ 0` and the formula for `ζ`; `ht` gives `t > 0`; `hF.antitone` gives `x_i ≤ x 0`.

## 1. Translation

* `𝔼 d = EuclideanSpace ℝ (Fin (d+1))`, `𝓛 d = Lp ℝ 2 (sphereMeasure (𝔼 d))`, `H_j = sphericalHarmonic d j`, `P_j = (H_j).starProjection`.
* `y_i = ⟪ξ, e i⟫` (frame coordinates, NOT the standard coordinates), `S_i = sphereMul d (e i)` = multiplication by `y_i`.
  `degreeStep` uses the standard basis, so it is not used here; use `P_l (S_i φ)` directly.
* `X = x 0`, `D = spread x = (∑ (x_i-1)²)/7`, `t = linkEnergy u - 6`, `c_i = 1 - x_i`. On the sphere `lengthDefect u ξ = ζ = ∑ c_i y_i²`.
* `T = ∑ c_i S_i²` (multiplication by ζ). For the target coordinate α put `φ_j α = harmonicProj 6 j (fun η => u η α) ∈ H_j`.
  `t q_j = a_j = ∑_α ‖φ_j α‖²`, `t M_j = ∑_α ⟪T φ_j α, φ_j α⟫`, `t N_j = ∑_α ⟪T φ_j α, φ_{j+2} α⟫`.
* `W_i = ∑_α ‖P_1 S_i φ_2 α‖²`. The paper's `ω_{i,2}` is `(9/2) W_i / a_2`; `θ a_2 = (9/2) ∑ x_i W_i = a_2 - (11/4) t M_2`.

## 2. The argument (departs from the paper: no Jacobi polynomials, no moments of order 6 or 8, no tensors)

**(I) One identity.** For any real `c`, `f = ∑ c_i y_i²`, `φ ∈ H_j`, `w = f φ`:
`∑_i (λ_i - λ_j + 4) ‖P_i w‖² = 4 ∑_k c_k² ‖S_k φ‖²`.                                                           (*)
Proof. `|∇f|² = 4 (∑ c_k² y_k² - f²)` on the sphere; `∫|∇(fφ)|² = -∫ f² φ Δφ + ∫ |∇f|² φ² = λ_j ∫ w² + ∫ |∇f|² φ²`; Dirichlet Parseval
gives `∑ λ_i ‖P_i w‖²` for the left side and `∑ ‖P_i w‖² = ∫ w²`.
Only `i ∈ {j-2, j, j+2}` contribute. With `A = ‖P_{j+2} w‖²`, `B = ‖P_j w‖²`, `C = ‖P_{j-2} w‖²` (`C = 0` for `j < 2`) and `λ_j = j(j+d-1)`:
`(2j+d+3) A + 2 B = (2j+d-5) C + 2 ∑ c_k² ‖S_k φ‖²`.                                                          (**)

**(II) (E.PL).** Let `a ≤ c_i ≤ b`. From `(c_k - a)(b - c_k) ≥ 0` and `∑ ‖S_k φ‖² = ‖φ‖²`, `∑ c_k ‖S_k φ‖² = ⟪P_j w, φ⟫`:
`2 ∑ c_k² ‖S_k φ‖² ≤ 2(a+b)⟪P_j w, φ⟫ - 2ab‖φ‖² ≤ 2 B + ½ (b-a)² ‖φ‖²` (square of `P_j w - ((a+b)/2) φ`).
So `(2j+d+3) A ≤ (2j+d-5) C + ½ (b-a)² ‖φ‖²`. Claim `A ≤ (b-a)²/16 ‖φ‖²` for all `j`, by induction `j → j+2`: `P_{j-2} T` on `H_j` is the
adjoint of `P_j T` on `H_{j-2}`, so `C ≤ (b-a)²/16 ‖φ‖²`, and `(2j+d-5)/16 + 1/2 = (2j+d+3)/16` **exactly**. For `j = 0, 1`: `C = 0` and
`1/2 ≤ (2j+d+3)/16` because `d ≥ 5`. Here `a = 1 - X`, `b = 1`, `b - a = X`. No nested projections are needed.

**(III) (E.Q).** The ladder identity gives for `φ ∈ H_{l+1}`: `(2l+d+3) ‖S_i φ‖² = ‖φ‖² + (4l+2d+2) ‖P_l S_i φ‖²`, hence
`(2l+d+1) ∑_i ‖P_l S_i φ‖² = (l+1) ‖φ‖²`, and, with `∑ c_i = 0`, `(2l+d+3) ⟪Tφ, φ⟫ = (4l+2d+2) ∑ c_i ‖P_l S_i φ‖²`.
`c_i ≤ 1` gives, for `d = 6`, `(2l+9) ⟪Tφ,φ⟫ ≤ 2(l+1) ‖φ‖²`, i.e. `M_j ≤ 2j q_j/(2j+7)`. At `j = 2` this is `M_2 ≤ 4 q_2/11`, i.e. `θ ≥ 0`.

**(IV) (E.27).** `N_2² t² ≤ A a_4` with `A = ∑_α ‖P_4 T φ_2 α‖²` (Cauchy). Sum (**) with `j = 2`, `d = 6`: `13 A + 2 B = 5 C + 2 ∑ c_k² ‖S_k φ‖²`, and
`11 ∑_k c_k² ∑_α ‖S_k φ‖² = 7 D n + 18 ∑ c_k² W_k` (`n = a_2`). Then
 * `C ≤ ∑ x_i W_i`: `r = P_0 Tφ` is constant, `‖r‖² = ∑ c_i ⟪S_i φ, S_i r⟫ = -∑ x_i ⟪P_1 S_i φ, S_i r⟫` (as `∑⟪S_iφ,S_ir⟫ = ⟪φ,r⟫ = 0`),
   `7‖S_i r‖² = ‖r‖²`, `∑ x_i = 7`, so by `-⟪p,q⟫ ≤ ½(‖p‖²+‖q‖²)`: `‖r‖² ≤ ½ ∑ x_i ‖P_1 S_i φ‖² + ½ ‖r‖²`.
 * `B ≥ μ² n` with `μ = (4/11)(1-θ)`: `0 ≤ ∑ ‖P_2 Tφ - μφ‖²` and `∑⟪Tφ,φ⟫ = μ n`.
 * `c_i² = (1-x_i)² ≤ 1 + (X-2) x_i` on `[0,X]`, so `∑ c_i² W_i ≤ ∑ W_i + (X-2) ∑ x_i W_i`, `∑ W_i = (2/9) n`.
 Result: `A/n ≤ (14/143) D + (10/117) θ + (8/143)(1 + (X-2)θ) - (32/1573)(1-θ)²`, which is `≤ .098 D + .036 + (.146 + .056(X-2)) θ`.

**(V) `θ ≥ 1 - κ`, `κ = 5√(D/6)`.** Equivalent to `∑ c_i ‖P_1 S_i φ‖² ≤ κ ∑ ‖P_1 S_i φ‖²` for `φ ∈ H_2`. With `o = 1 ∈ H_0` and `G_ik = ⟪S_i φ, S_k o⟫`
(`= ∫ φ y_i y_k`): `‖P_1 S_i φ‖² = 7 ∑_k G_ik²`, `G` is symmetric (`S_i S_k = S_k S_i`), `∑ G_ii = ⟪φ,o⟫ = 0`. The rest is a matrix inequality:
off the diagonal `(c_i+c_k)/2 ≤ κ`; on the diagonal `42 (∑ c_i t_i²)² ≤ 25 (∑c_i²)(∑t_i²)²` for `∑c = ∑t = 0`, which is Cauchy–Schwarz for the two
7×7 matrices `a_ik = δ_ik c_i - (c_i+c_k)/7` and `b_ik = t_i t_k - (S/6)(δ_ik - 1/7)`, `S = ∑ t²`:
`∑ab = ∑c_i t_i²`, `∑a² = (5/7)∑c²`, `∑b² = (5/6)S²`. (`25 ∑c² = 42 κ²` holds with equality.)

## 3. Lemmas

Files and order (→ = needs). Groups A, B, C are independent of each other and can be written in parallel; Q14/Q18 use M2.

| file | lemmas | lines |
|---|---|---|
| `HarmonicMap/Defs/QuadraticOp.lean` (new) | D1 | 25 |
| A `HarmonicMap/LinearAlgebra/SymmTraceFree.lean` (new) | M1 → M2 | 110 |
| B `HarmonicMap/Analysis/QuadraticLadder.lean` (new, abstract Hilbert space) | Q0–Q18 | 420 |
| C `HarmonicMap/Sphere/QuadraticEnergy.lean` (new) | S1–S6 | 310 |
| `HarmonicMap/SixSphere/DegreeCoupling.lean` | G1–G5, target | 230 |

All files: `module`, `public import …`, `@[expose] public section`, `namespace HarmonicMap`, `open scoped RealInnerProductSpace`. Add the new files to
`HarmonicMap.lean`. Do NOT append to `Sphere/EnergyProduct.lean`: `Ladder.lean` and most of `Link/` import it, so everything would be rebuilt.
Everything that can be abstract is abstract, because `rw`/unification on `Lp` is slow; instantiate `H := sphericalHarmonic 6`,
`m := fun i => sphereMul 6 (e i)` only once, with a term.

### D1 (Defs/QuadraticOp.lean; import `HarmonicMap.Defs.HarmonicLadder`)
```lean
/-- `∑_i c_i m_i²`; for `m_i` = multiplication by `⟨ξ, e_i⟩` this is multiplication by `∑ c_i ⟨ξ, e_i⟩²`. -/
noncomputable def quadraticOp {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [Fintype ι]
    (m : ι → 𝓗 →L[ℝ] 𝓗) (c : ι → ℝ) : 𝓗 →L[ℝ] 𝓗 := ∑ i, c i • (m i ∘L m i)
```

### Group A
**M1** (60 lines)
```lean
theorem sq_sum_mul_sq_le_of_sum_zero {c t : Fin 7 → ℝ} (hc : ∑ i, c i = 0) (ht : ∑ i, t i = 0) :
    42 * (∑ i, c i * t i ^ 2) ^ 2 ≤ 25 * (∑ i, c i ^ 2) * (∑ i, t i ^ 2) ^ 2
```
`S := ∑ t i^2`, `a i k := (if i = k then c i else 0) - (c i + c k)/7`, `b i k := t i * t k - (if i = k then S/6 else 0) + S/42`.
`double_cauchy_schwarz a b` ✔ (`LinearAlgebra/TangentialMatrix.lean`). Pointwise (`by_cases h : i = k`; `subst`; `simp [h]`; `ring`):
 * `a i k * b i k = (if i = k then c i * t i^2 - 2/21*S*c i else 0) - (c i*t i)*t k/7 - t i*(c k*t k)/7 - S/294*(c i + c k)`
 * `a i k ^2 = (if i = k then 3/7*c i^2 else 0) + (c i^2 + 2*(c i*c k) + c k^2)/49`
 * `b i k ^2 = (if i = k then -(S/3)*t i^2 + S^2/36 - S^2/126 else 0) + t i^2*t k^2 + S/21*(t i*t k) + S^2/1764`
Sum with `Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ,
Fintype.card_fin`, `hc`, `ht`: get `∑∑ab = ∑ c t²`, `∑∑a² = 5/7 ∑c²`, `∑∑b² = 5/6 S²`. Then `linarith` (`42·(5/7)(5/6) = 25`).

**M2** (45 lines) → M1
```lean
theorem sum_weight_mul_sq_le {c : Fin 7 → ℝ} {G : Fin 7 → Fin 7 → ℝ} (hc : ∑ i, c i = 0)
    (hG : ∀ i k, G i k = G k i) (htr : ∑ i, G i i = 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : 25 * ∑ i, c i ^ 2 ≤ 42 * κ ^ 2) :
    ∑ i, c i * ∑ k, G i k ^ 2 ≤ κ * ∑ i, ∑ k, G i k ^ 2
```
1. Diagonal, `t i := G i i`, `S = ∑ t²`: `(∑ c t²)² ≤ (κ S)²` from M1 and `mul_le_mul_of_nonneg_right h (sq_nonneg S)`; `(abs_le_of_sq_le_sq' _ (by positivity)).2` ✔ gives `∑ c t² ≤ κ S`.
2. For `i ≠ k`: `c i + c k ≤ 2κ`, from `(c i + c k)² ≤ 2(c i² + c k²) ≤ 2∑c² ≤ (84/25)κ² ≤ (2κ)²`; `c i² + c k² ≤ ∑ c²` is `Finset.add_le_sum` (additive form of
   `Finset.mul_le_prod` ✔: args `(∀ i ∈ s, 0 ≤ f i) (i ∈ s) (k ∈ s) (i ≠ k)`).
3. `∑_i∑_k c_i G_ik² = ∑_i∑_k c_k G_ik²` (`Finset.sum_comm`, `hG`). So `2(κ∑∑G² - ∑∑c_iG²) = ∑_i∑_k (2κ - c_i - c_k) G_ik²
   ≥ ∑_i∑_k (if i = k then 2(κ - c_i) G_ii² else 0) = 2(κ S - ∑ c t²) ≥ 0` (termwise `Finset.sum_le_sum`, `split_ifs`).

### Group B (abstract). Variables
```lean
variable {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [Fintype ι]
  {H : ℕ → Submodule ℝ 𝓗} [∀ j, (H j).HasOrthogonalProjection] {d : ℕ} {m : ι → 𝓗 →L[ℝ] 𝓗}
```
Imports: `HarmonicMap.Defs.QuadraticOp`, `HarmonicMap.Analysis.HarmonicLadder`, `HarmonicMap.Analysis.LadderSplit`, `HarmonicMap.LinearAlgebra.SymmTraceFree`,
Mathlib `InfiniteSum` basics. Fields of `HarmonicLadder` ✔: `orthogonal, symm, norm_le, zero, succ`. Helpers ✔: `HarmonicLadder.inner_eq_zero hm hφ hψ (hij : i ≠ j)`,
`HarmonicLadder.norm_sq_add hm hij hp hq`, `HarmonicLadder.sq_le_of_adjoint`, `starProjection_add_of_orthogonal`. Standing hypotheses, written out in each lemma:
`(hm : ∀ i, HarmonicLadder d H (m i))`, `(hsum : ∀ φ, ∑ i, m i (m i φ) = φ)`.

**Q0** (3) `theorem inner_starProjection_of_mem {K : Submodule ℝ 𝓗} [K.HasOrthogonalProjection] {r : 𝓗} (hr : r ∈ K) (w : 𝓗) : ⟪r, K.starProjection w⟫ = ⟪r, w⟫`
 — `rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hr]` ✔.

**Q1** (4) `theorem quadraticOp_apply (m) (c) (φ) : quadraticOp m c φ = ∑ i, c i • m i (m i φ)` — `simp only [quadraticOp, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]`
 (the short names `sum_apply`, `smul_apply` are the ones used in this repository, e.g. `Link/ArrayCurrent.lean`).

**Q2** (15)
```lean
theorem inner_quadraticOp (hm : ∀ i, HarmonicLadder d H (m i)) (c : ι → ℝ) (φ ψ : 𝓗) :
    ⟪quadraticOp m c φ, ψ⟫ = ∑ i, c i * ⟪m i φ, m i ψ⟫
theorem quadraticOp_symm (hm …) (c) (φ ψ) : ⟪quadraticOp m c φ, ψ⟫ = ⟪φ, quadraticOp m c ψ⟫
```
Q1, `sum_inner`, `real_inner_smul_left`, `(hm i).symm`. Second: both sides by the first and `real_inner_comm`.

**Q3** (14)
```lean
theorem HarmonicLadder.normSq_map {n : 𝓗 →L[ℝ] 𝓗} (hn : HarmonicLadder d H n) (l : ℕ) {φ : 𝓗} (hφ : φ ∈ H (l + 1)) :
    (2 * (l : ℝ) + d + 3) * ‖n φ‖ ^ 2 = ‖φ‖ ^ 2 + (4 * (l : ℝ) + 2 * d + 2) * ‖(H l).starProjection (n φ)‖ ^ 2 := by
  obtain ⟨p, hp, q, hq, hpq, h⟩ := hn.succ l φ hφ
  have h2 : (H l).starProjection (n φ) = q := by
    rw [hpq, add_comm]
    exact starProjection_add_of_orthogonal (hn.orthogonal l (l + 2) (by omega)) hq hp
  have h3 : ‖n φ‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by rw [hpq]; exact hn.norm_sq_add (by omega) hp hq
  rw [h2, h3]; linear_combination h
```

**Q4** (8) `theorem sum_normSq_map (hm …) (hsum …) (φ) : ∑ i, ‖m i φ‖ ^ 2 = ‖φ‖ ^ 2` — `‖m i φ‖² = ⟪φ, m i (m i φ)⟫` by `real_inner_self_eq_norm_sq`, `(hm i).symm`; `← inner_sum`, `hsum`.

**Q5** (12) `theorem sum_normSq_step (hm …) (hsum …) (hcard : Fintype.card ι = d + 1) (l) (hφ : φ ∈ H (l+1)) : (2*(l:ℝ)+d+1) * ∑ i, ‖(H l).starProjection (m i φ)‖^2 = (l+1) * ‖φ‖^2`
 — sum Q3 over `i` (`Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_const`, `Finset.card_univ`, `hcard`, `push_cast`), use Q4: `(2l+d+3)N = (d+1)N + (4l+2d+2)Σ`; `linear_combination (1/2)*…`.

**Q6** (12) (E.Q) `theorem inner_quadraticOp_self (hm …) (c) (l) (hφ : φ ∈ H (l+1)) :
 (2*(l:ℝ)+d+3) * ⟪quadraticOp m c φ, φ⟫ = (∑ i, c i) * ‖φ‖^2 + (4*(l:ℝ)+2*d+2) * ∑ i, c i * ‖(H l).starProjection (m i φ)‖^2` — Q2, `real_inner_self_eq_norm_sq`, termwise `linear_combination c i * (hm i).normSq_map l hφ`.

**Q7** (25)
```lean
theorem HarmonicLadder.inner_map_map_eq_zero {n : 𝓗 →L[ℝ] 𝓗} (hn : HarmonicLadder d H n) {i j : ℕ} (h0 : i ≠ j) (h1 : i ≠ j + 2)
    (h2 : j ≠ i + 2) {φ ψ : 𝓗} (hφ : φ ∈ H i) (hψ : ψ ∈ H j) : ⟪n φ, n ψ⟫ = 0
```
`rcases i with _ | i <;> rcases j with _ | j`. `(0,0)`: `absurd rfl h0`. `(0,j+1)`: `(hn.zero φ hφ).1 : n φ ∈ H 1`, `hn.succ j ψ hψ` gives `p ∈ H (j+2)`, `q ∈ H j`; `inner_add_right`, `hn.inner_eq_zero … (by omega)` twice.
`(i+1,0)`: the same after `real_inner_comm`. `(i+1,j+1)`: four terms, all `by omega`.

**Q8** (10) `theorem starProjection_quadraticOp_eq_zero (hm …) (c) {i j} (hφ : φ ∈ H j) (h0 : i ≠ j) (h1 : i ≠ j+2) (h2 : j ≠ i+2) : (H i).starProjection (quadraticOp m c φ) = 0`
 — `Submodule.starProjection_apply_eq_zero_iff.mpr` ✔, `Submodule.mem_orthogonal`; for `χ ∈ H i`: `real_inner_comm`, Q2, every term is `0` by Q7 (with `i, j` exchanged).

**Q9** (25) and **Q10** (20): identity (**)
```lean
theorem quadraticOp_energy_succ (hm …) {c : ι → ℝ} (l : ℕ) {φ : 𝓗} (hφ : φ ∈ H (l + 2))
    (hE : HasSum (fun i => (sphericalEigenvalue d i - sphericalEigenvalue d (l + 2) + 4)
      * ‖(H i).starProjection (quadraticOp m c φ)‖ ^ 2) (4 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2)) :
    (2 * (l : ℝ) + d + 7) * ‖(H (l + 2 + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
        + 2 * ‖(H (l + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
      = (2 * (l : ℝ) + d - 1) * ‖(H l).starProjection (quadraticOp m c φ)‖ ^ 2 + 2 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2
theorem quadraticOp_energy_low (hm …) {c} {j : ℕ} (hj : j < 2) (hφ : φ ∈ H j) (hE : … with j …) :
    (2 * (j : ℝ) + d + 3) * ‖(H (j + 2)).starProjection (quadraticOp m c φ)‖ ^ 2
        + 2 * ‖(H j).starProjection (quadraticOp m c φ)‖ ^ 2 = 2 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2
```
Q9: terms outside `s = {l, l+2, l+2+2}` vanish by Q8 (`simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi`, three `by omega`);
`(hasSum_sum_of_ne_finset_zero h0).unique hE`; expand with `Finset.sum_insert` (non-membership: `simp` or `omega`), `Finset.sum_singleton`;
`simp only [sphericalEigenvalue]`, `push_cast`; `linear_combination (1/2) * h1`. (Check: `λ_l - λ_{l+2} + 4 = -2(2l+d-1)`, `λ_{l+4} - λ_{l+2} + 4 = 2(2l+d+7)`.)
Q10: the same with `s = {j, j+2}` (`Finset.sum_pair (by omega)`); `λ_{j+2} - λ_j + 4 = 2(2j+d+3)`.

**Q11** (25)
```lean
theorem two_mul_sum_sq_le (hm …) (hsum …) {c : ι → ℝ} {a b : ℝ} (ha : ∀ i, a ≤ c i) (hb : ∀ i, c i ≤ b) {j : ℕ} {φ : 𝓗} (hφ : φ ∈ H j) :
    2 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2 ≤ 2 * ‖(H j).starProjection (quadraticOp m c φ)‖ ^ 2 + (b - a) ^ 2 / 2 * ‖φ‖ ^ 2
```
`h1`: `∑ c² N_k ≤ (a+b) ∑ c N_k - a b ∑ N_k` (termwise `nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (ha k)) (sub_nonneg.2 (hb k))) (sq_nonneg ‖m k φ‖)]`), `∑ N_k = ‖φ‖²` (Q4).
`h2`: `⟪(H j).starProjection (T φ), φ⟫ = ∑ c_k N_k` (`real_inner_comm`, Q0, Q2). `h3`: `0 ≤ ‖P_jTφ - ((a+b)/2) • φ‖²` expanded by `norm_sub_sq_real, real_inner_smul_right, norm_smul`. `nlinarith`/`linarith`.

**Q12** (60) (E.PL) for every `d ≥ 5` (the condition is sharp: for `d = 4`, `j = 0` the bound is false)
```lean
theorem normSq_quadraticOp_up_le (hd : 5 ≤ d) (hm …) (hsum …) {c : ι → ℝ} {a b : ℝ} (ha …) (hb …)
    (hE : ∀ j, ∀ φ ∈ H j, HasSum (fun i => (sphericalEigenvalue d i - sphericalEigenvalue d j + 4)
      * ‖(H i).starProjection (quadraticOp m c φ)‖ ^ 2) (4 * ∑ k, c k ^ 2 * ‖m k φ‖ ^ 2)) (j : ℕ) :
    ∀ φ ∈ H j, ‖(H (j + 2)).starProjection (quadraticOp m c φ)‖ ^ 2 ≤ (b - a) ^ 2 / 16 * ‖φ‖ ^ 2
```
First `low : ∀ j < 2, …` from Q10 + Q11: `(2j+d+3) A ≤ (b-a)²/2 N ≤ (2j+d+3)((b-a)²/16 N)`; cancel with `le_of_mul_le_mul_left _ (by positivity)`; hint `0 ≤ (2j+d-5)·((b-a)² N)`.
Then `induction j using Nat.twoStepInduction with | zero | one | more l ih _` ✔. Step: `r := (H l).starProjection (T φ) ∈ H l`;
`‖r‖² = ⟪r, Tφ⟫ = ⟪φ, T r⟫ = ⟪φ, (H (l+2)).starProjection (T r)⟫ ≤ ‖φ‖ ‖(H (l+2)).starProjection (T r)‖` (Q0 twice, `quadraticOp_symm`, `real_inner_le_norm`);
`HarmonicLadder.sq_le_of_adjoint (C := (b-a)^2/16)` with `ih r hr` gives `‖r‖² ≤ (b-a)²/16 ‖φ‖²`; Q9 + Q11 and `(2l+d-1) ≥ 0`; cancel `2l+d+7`. (Set the norms squared to real variables first, then `nlinarith` is linear.)

**Q13** (40)
```lean
theorem normSq_quadraticOp_zero_le (hm …) (hsum …) (hcard : Fintype.card ι = d + 1) {c : ι → ℝ} (hc : ∑ i, c i = 0) (h1 : ∀ i, c i ≤ 1)
    {φ : 𝓗} (hφ : φ ∈ H 2) :
    ‖(H 0).starProjection (quadraticOp m c φ)‖ ^ 2 ≤ ∑ i, (1 - c i) * ‖(H 1).starProjection (m i φ)‖ ^ 2
```
`r := (H 0).starProjection (T φ)`. e1 `‖r‖² = ∑ c_i ⟪m i φ, m i r⟫` (Q0, `real_inner_comm`, Q2). e2 `∑ ⟪m i φ, m i r⟫ = ⟪φ, r⟫ = 0` ((hm i).symm, `← inner_sum`, hsum, orthogonality 2 ≠ 0; for this one needs some `i`: take it from `hcard`,
e.g. `Fintype.card_pos_iff`, or add the argument `(ho : ∀ i j, i ≠ j → ∀ φ ∈ H i, ∀ ψ ∈ H j, ⟪φ, ψ⟫ = 0)`). e3 `m i r ∈ H 1` and `(d+1)‖m i r‖² = ‖r‖²` (`(hm i).zero r hr`), `⟪m i φ, m i r⟫ = ⟪(H 1).starProjection (m i φ), m i r⟫`.
e4 `-⟪p, q⟫ ≤ (‖p‖²+‖q‖²)/2` (from `norm_add_sq_real`). Then `‖r‖² = -∑ (1-c_i)⟪…⟫ ≤ ½∑(1-c_i)‖P_1 m_i φ‖² + ½∑(1-c_i)‖m_i r‖²`, and `∑ (1-c_i)‖m_i r‖² = ‖r‖²` because `∑(1-c_i) = d+1`.

**Q14** (25) → M2. Here `ι = Fin 7`, `d` arbitrary.
```lean
theorem sum_weight_normSq_step_le {m : Fin 7 → 𝓗 →L[ℝ] 𝓗} (hm : ∀ i, HarmonicLadder d H (m i)) (hsum …)
    (hcomm : ∀ i k φ, m i (m k φ) = m k (m i φ)) {o : 𝓗} (ho : o ∈ H 0)
    (h1 : ∀ χ, ‖(H 1).starProjection χ‖ ^ 2 = 7 * ∑ k, ⟪χ, m k o⟫ ^ 2) {φ : 𝓗} (hφ : φ ∈ H 2) {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (h : 25 * ∑ i, c i ^ 2 ≤ 42 * κ ^ 2) :
    ∑ i, c i * ‖(H 1).starProjection (m i φ)‖ ^ 2 ≤ κ * ∑ i, ‖(H 1).starProjection (m i φ)‖ ^ 2
```
`G i k := ⟪m i φ, m k o⟫`. Symmetric: `= ⟪φ, m i (m k o)⟫ = ⟪φ, m k (m i o)⟫ = ⟪m k φ, m i o⟫`. Trace: `⟪φ, ∑ m i (m i o)⟫ = ⟪φ, o⟫ = 0`. `simp only [h1]`, M2 times `7` (`Finset.mul_sum`, `linarith`).

**Q15** (20) Cauchy for a family
```lean
theorem sq_sum_inner_quadraticOp_le {κ : Type*} [Fintype κ] (m) (c) {j : ℕ} (φ : κ → 𝓗) {ψ : κ → 𝓗} (hψ : ∀ α, ψ α ∈ H j) :
    (∑ α, ⟪quadraticOp m c (φ α), ψ α⟫) ^ 2 ≤ (∑ α, ‖(H j).starProjection (quadraticOp m c (φ α))‖ ^ 2) * ∑ α, ‖ψ α‖ ^ 2
```
`⟪Tφ,ψ⟫ = ⟪P_jTφ,ψ⟫` (Q0 + `real_inner_comm`); `|∑⟪p,ψ⟫| ≤ ∑‖p‖‖ψ‖` (`Finset.abs_sum_le_sum_abs`, `abs_real_inner_le_norm`), `sq_le_sq'`/`sq_abs`, `Finset.sum_mul_sq_le_sq_mul_sq` ✔.

**Q16** (25) scalar lemma, real numbers only (minimal margin `.000399 n`, at `θ = D = 0`)
```lean
theorem degree_four_scalar {n A B C M T S₀ S₁ S₂ D X θ : ℝ} (hn : 0 ≤ n) (hD : 0 ≤ D) (hX : 0 ≤ X) (hθ : 0 ≤ θ)
    (h1 : 13 * A + 2 * B = 5 * C + 2 * T) (hT : 11 * T = 7 * D * n + 18 * S₂) (hC : C ≤ S₁)
    (hB : ∀ μ : ℝ, 2 * μ * M - μ ^ 2 * n ≤ B) (hM : 11 * M = 18 * (S₀ - S₁)) (h0 : 9 * S₀ = 2 * n)
    (hS1 : θ * n = 9 / 2 * S₁) (h2 : S₂ ≤ S₀ + (X - 2) * S₁) :
    A ≤ n * (0.098 * D + 0.036 + (0.146 + 0.056 * (X - 2)) * θ)
```
`S₀ = 2/9*n`, `S₁ = 2/9*(θ*n)`, `M = 4/11*(1-θ)*n` (linear); `subst`/`rw`; `have := hB (4/11*(1-θ))`; then
`nlinarith [mul_nonneg hn hθ, mul_nonneg (mul_nonneg hn hθ) hX, mul_nonneg hn hD, mul_nonneg hn (sq_nonneg θ)]` — linear in the monomials `n, nθ, nθX, nD, nθ²`. Coefficients of RHS − LHS:
`nD: 7/71500`, `n: 157/393250`, `nθ: 139669/7078500`, `nθX: 1/17875`, `nθ²: 32/1573`; all positive.

**Q17** (70) → Q3, Q5, Q6, Q9, Q13, Q16. `ι = Fin 7`, `d = 6`.
```lean
theorem sum_normSq_degree_four_le {m : Fin 7 → 𝓗 →L[ℝ] 𝓗} (hm : ∀ i, HarmonicLadder 6 H (m i)) (hsum …) {x : Fin 7 → ℝ} {X : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hxX : ∀ i, x i ≤ X) (hx7 : ∑ i, x i = 7)
    (hE : ∀ φ ∈ H 2, HasSum (fun i => (sphericalEigenvalue 6 i - sphericalEigenvalue 6 2 + 4)
      * ‖(H i).starProjection (quadraticOp m (fun i => 1 - x i) φ)‖ ^ 2) (4 * ∑ k, (1 - x k) ^ 2 * ‖m k φ‖ ^ 2))
    {κ : Type*} [Fintype κ] {φ : κ → 𝓗} (hφ : ∀ α, φ α ∈ H 2) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ * ∑ α, ‖φ α‖ ^ 2 = 9 / 2 * ∑ i, x i * ∑ α, ‖(H 1).starProjection (m i (φ α))‖ ^ 2) :
    ∑ α, ‖(H 4).starProjection (quadraticOp m (fun i => 1 - x i) (φ α))‖ ^ 2
      ≤ (∑ α, ‖φ α‖ ^ 2) * (0.098 * ((∑ i, (x i - 1) ^ 2) / 7) + 0.036 + (0.146 + 0.056 * (X - 2)) * θ)
```
Apply Q16 with `n = ∑‖φα‖²`, `A, B, C = ∑_α ‖P_4, P_2, P_0 Tφα‖²`, `M = ∑_α⟪Tφα, φα⟫`, `T = ∑_α∑_k (1-x_k)²‖m_kφα‖²`, `S₀ = ∑ W_i`, `S₁ = ∑ x_iW_i`, `S₂ = ∑ (1-x_i)²W_i`. Its hypotheses, each for one `α`, then `Finset.sum_…` over `α` (`Finset.sum_comm`):
h1 = Q9 with `l = 0` (`H (0+2+2)` is `H 4` by `rfl`; `norm_num at`); hT from Q3 with `l = 1` (`11‖m_kφ‖² = ‖φ‖² + 18‖P_1m_kφ‖²`) times `(1-x_k)²`; hC = Q13; hB from `0 ≤ ‖P_2Tφ - μ•φ‖²` and Q0; hM = Q6 with `l = 1`, `∑(1-x_i) = 0`;
h0 = Q5 with `l = 1`; h2 termwise `(1-x_i)² ≤ 1 + (X-2)x_i` (`nlinarith [mul_nonneg (hx0 i) (sub_nonneg.2 (hxX i))]`) times `W_i ≥ 0`. If the double sums are awkward, write the per-`α` facts as a separate 30-line lemma.

**Q18** (60) → Q5, Q6, Q12, Q14, Q15, Q17. The abstract form of the chapter; the only lemma that is instantiated.
```lean
theorem ladder_coupling {m : Fin 7 → 𝓗 →L[ℝ] 𝓗} (hm : ∀ i, HarmonicLadder 6 H (m i)) (hsum …) (hcomm …) {o : 𝓗} (ho : o ∈ H 0) (h1 … as in Q14)
    {x : Fin 7 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxX : ∀ i, x i ≤ x 0) (hx7 : ∑ i, x i = 7)
    (hE : ∀ j, ∀ φ ∈ H j, HasSum (… c = fun i => 1 - x i, d = 6 …))
    {κ : Type*} [Fintype κ] {φ : ℕ → κ → 𝓗} (hφ : ∀ j α, φ j α ∈ H j) {a M N : ℕ → ℝ} (ha : ∀ j, a j = ∑ α, ‖φ j α‖ ^ 2)
    (hM : ∀ j, M j = ∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ j α), φ j α⟫)
    (hN : ∀ j, N j = ∑ α, ⟪quadraticOp m (fun i => 1 - x i) (φ j α), φ (j + 2) α⟫) :
    (∀ j, N j ^ 2 ≤ (x 0 / 4) ^ 2 * (a j * a (j + 2))) ∧ (∀ l : ℕ, (2 * (l : ℝ) + 9) * M (l + 1) ≤ 2 * ((l : ℝ) + 1) * a (l + 1)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ * a 2 = a 2 - 11 / 4 * M 2 → N 2 ^ 2 ≤ a 2 * a 4 *
      (0.098 * ((∑ i, (x i - 1) ^ 2) / 7) + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * θ)) ∧
    (1 - 5 * √((∑ i, (x i - 1) ^ 2) / 7 / 6)) * a 2 ≤ a 2 - 11 / 4 * M 2
```
Part 1: Q15 and Q12 with `a := 1 - x 0`, `b := 1` (`b - a = x 0`), summed over `α`. Part 2: Q6, Q5 and `1 - x_i ≤ 1`: `(2l+9)⟪Tφ,φ⟫ = (4l+14)∑(1-x_i)w_i ≤ (4l+14)∑w_i = 2(l+1)‖φ‖²`.
Part 3: Q15 with `j = 4`, Q17; its `hθ`: `11 M_2 = 18 ∑(1-x_i)W_i`, `9∑W_i = 2a_2` give `a_2 - 11/4 M_2 = 9/2 ∑ x_iW_i`. Part 4: Q14 with `κ = 5√(D/6)`, `κ² = 25D/6` (`Real.sq_sqrt`), `∑(1-x_i)² = 7D`; so `11/4 M_2 = 9/2∑(1-x_i)W_i ≤ κ·9/2∑W_i = κ a_2`.

### Group C (`Sphere/QuadraticEnergy.lean`; imports `Analysis.QuadraticLadder`, `Sphere.Ladder`, `Sphere.CurrentOperator`, `Sphere.QuadraticMoment`, `Calculus.LinearHomExt`, `LinearAlgebra.OrthonormalTrace`)
`variable {d : ℕ} (e : OrthonormalBasis (Fin (d+1)) ℝ (𝔼 d)) (c : Fin (d+1) → ℝ)`; local notations `𝔼`, `𝓛` as in `Sphere/LadderPolar.lean`.

**S1** (25) `theorem coeFn_quadraticOp (φ : 𝓛 d) : ⇑(quadraticOp (fun i => sphereMul d (e i)) c φ) =ᵐ[sphereMeasure (𝔼 d)] fun ξ => (∑ i, c i * ⟪(ξ : 𝔼 d), e i⟫ ^ 2) * φ ξ`
 — copy the proof of `sum_sphereMul_sphereMul` ✔ (`Sphere/LadderPolar.lean`): Q1, `Lp.coeFn_finsetSum`, `ae_all_iff`, `Lp.coeFn_smul`, `coeFn_sphereMul` ✔ twice, `← Finset.sum_mul`.
 Corollary `sum_sphereMul_basis : ∑ i, sphereMul d (e i) (sphereMul d (e i) φ) = φ`: S1 with `c = 1`, `e.sum_sq_inner_left` ✔, `‖ξ‖ = 1`.

**S2** (45) for `ξ ∈ sphere 0 1`:
`gradNormSq (homExt fun ζ : 𝔼 d => ∑ i, c i * ⟪ζ, e i⟫ ^ 2) ξ = 4 * (∑ i, c i ^ 2 * ⟪ξ, e i⟫ ^ 2 - (∑ i, c i * ⟪ξ, e i⟫ ^ 2) ^ 2)`
 — `homExt f = fun x => ∑ i, c i * (homExt (fun ζ => ⟪ζ, e i⟫) x)^2` is `rfl`. `fderiv ℝ (homExt fun ζ => ⟪ζ, e i⟫) ξ v = ⟪v, e i⟫ - ⟪ξ, v⟫*⟪ξ, e i⟫`: `conformalField_clm (innerSL ℝ (e i)) v hξ` ✔ after `funext` with `innerSL_apply_apply, real_inner_comm` (the private
 `fderiv_homExt_inner_apply` in `EnergyProduct.lean` is the same statement). So `Df(e k) = 2 y_k (c_k - f(ξ))` (`e.inner_eq_ite`). `sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ _) e (fderiv ℝ _ ξ)` ✔ moves the sum to the frame `e`;
 `∑_k 4y_k²(c_k - f)² = 4(∑c_k²y_k² - 2f·f + f²·1)` with `∑ y_k² = 1`.

**S3** (110) for `hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ`, `f ζ := ∑ i, c i * ⟪ζ, e i⟫^2`:
`∫ gradNormSq (homExt fun ζ => f ζ * g ζ) ξ = -(∫ f ξ ^ 2 * (g ξ * Δ (homExt g) ξ)) + ∫ 4 * (∑ i, c i ^ 2 * ⟪ξ, e i⟫ ^ 2 - f ξ ^ 2) * g ξ ^ 2`
 — copy `sphere_energy_inner_mul` ✔ (`Sphere/EnergyProduct.lean`, lines 90–180) with `⟪ζ, e⟫` replaced by `f ζ` and `hkeyA` by S2; copy the private lemma `energy_split` (25 lines) as `private`. Smoothness of `homExt f`: `contDiffOn_homExt_of_contDiffOn` ✔ of `ContDiff.sum`.

**S4** (90) identity (*):
```lean
theorem hasSum_quadraticOp {j : ℕ} {φ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d j) :
    HasSum (fun i => (sphericalEigenvalue d i - sphericalEigenvalue d j + 4)
      * ‖(sphericalHarmonic d i).starProjection (quadraticOp (fun i => sphereMul d (e i)) c φ)‖ ^ 2)
      (4 * ∑ k, c k ^ 2 * ‖sphereMul d (e k) φ‖ ^ 2)
```
 `exists_harmonicPoly_of_mem hφ` ✔ gives `P`; `p x := eval (fun i => x i) P`, smooth by `contDiffOn_homExt_evalPoly` ✔; `g ζ := f ζ * p ζ`. The class `T φ` is a.e. `g` (S1 and `hφP`), so by `harmonicProj_of_ae_eq` ✔ and `harmonicComponentSq_eq_normSq` ✔ the squared norms are `harmonicComponentSq d i g`.
 `(sphere_dirichlet_parseval d g sg).add ((sphere_l2_parseval d g sg).mul_left (4 - λ_j))` ✔. Value: S3, `laplacian_homExt_harmonicPoly d j P hP hP' ξ ξ.2` ✔ (`Δ = -λ_j p`), combine all integrals into one (`integral_neg, integral_add, integral_const_mul`; integrable by `integrable_sphere_of_continuous` ✔), pointwise `ring`: integrand `= 4 ∑ c_k² y_k² p²`.
 `‖S_k φ‖² = ∫ y_k² p²` by `inner_eq_integral_of_aeeq` ✔ with `coeFn_sphereMul`.

**S5** (35) `theorem exists_one_normSq_proj_one : ∃ o ∈ sphericalHarmonic d 0, ∀ χ : 𝓛 d, ‖(sphericalHarmonic d 1).starProjection χ‖ ^ 2 = ((d : ℝ) + 1) * ∑ k, ⟪χ, sphereMul d (e k) o⟫ ^ 2`
 — `o` from `exists_mem_of_harmonicPoly (P := 1) (MvPolynomial.isHomogeneous_one _ _) (by simp)` ✔ (as in `sphere_inner_sq_mul_inner_sq`); `norm_sq_proj_one χ` ✔ (`‖orthogonalProjectionOnto χ‖ = ‖starProjection χ‖` is `rfl`); `(e.sum_sq_inner_left _).symm`; `⟪∫ χ•ξ, e k⟫ = ∫ χ ⟪ξ, e k⟫ = ⟪χ, S_k o⟫`
 (`integral_inner`, integrability copied from lines 136–145 of `QuadraticMoment.lean`).

**S6** (5) commutation: `sphereMul_comm (e i) (e k) φ` ✔ is already general.

### Group G (`SixSphere/DegreeCoupling.lean`)
**G1** (30) `theorem lengthDefect_eq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) {ξ} (hξ : ‖ξ‖ = 1) : lengthDefect u ξ = ∑ i, (1 - x i) * ⟪ξ, e i⟫ ^ 2`
 — `firstHarmonic u ξ = ∑ ⟪e i, ξ⟫ • firstHarmonic u (e i)` (`e.sum_repr'` ✔); `‖·‖²` through `sum_inner, inner_sum, hF.inner_firstHarmonic, Finset.sum_ite_eq` is `s ∑ x_i ⟪e i, ξ⟫²`; `normalizedHarmonic = (√s)⁻¹ • A`, `Real.sq_sqrt hs.le`; `1 = ∑ ⟪ξ, e i⟫²`.
**G2** (20) `theorem frame_weights (hF) (hs) : (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ x 0) ∧ ∑ i, x i = 7` — `s x_i = ‖A e_i‖²`; `hF.antitone (Fin.zero_le i)`; `integral_normSq_clm (d := 6) (firstHarmonic u) e` ✔ as in `SixSphere/InitialBounds.lean`, lines 171–178.
**G3** (40) `theorem integral_lengthDefect_inner (hF) (hs) (i j) : ∫ ξ, lengthDefect u ξ * ⟪harmonicPart u i ξ, harmonicPart u j ξ⟫ ∂(sphereMeasure _) = ∑ α, ⟪quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - x i) (harmonicProj 6 i fun η => u η α), harmonicProj 6 j fun η => u η α⟫`
 — right side by `inner_eq_integral_of_aeeq _ _ (coeFn_quadraticOp …) Filter.EventuallyEq.rfl`; integrable by `(L2.integrable_inner _ _).congr`; `← integral_finsetSum`; pointwise for every `ξ`: G1, `harmonicPart`, `PiLp.inner_apply`, `Finset.mul_sum`, `ring`.
 `weightedPair u j` is this with `(j, j+2)`; `weightedMass u j` with `(j, j)` after `real_inner_self_eq_norm_sq`.
**G4** (5) `degreeMass u j = ∑ α, ‖harmonicProj 6 j (fun η => u η α)‖ ^ 2` — `unfold degreeMass; simp only [harmonicComponentSq_eq_normSq]`.
**G5** (60) real numbers only: from the conclusion of Q18 with `a, M, N`, `t > 0`, `x 0 ≥ 0`, `a j ≥ 0`, and `D : SixHarmonics` with `D.q j = a j / t`, `D.M j = M j / t`, `D.N j = N j / t` for `j ≠ 1`, deduce the five claims.
 1: `D.N j ^2 ≤ (x 0/4)^2*(D.q j*D.q (j+2))` (divide by `t²`), `Real.abs_le_sqrt` ✔, `Real.sqrt_mul (sq_nonneg _)`, `Real.sqrt_sq`. 2: `j = l+1`, `div_mul_eq_mul_div`, `div_le_div_iff_of_pos_right`.
 θ: `by_cases h : D.q 2 = 0`. If `0`: `D.θ = 0` (`simp [SixHarmonics.θ, h]`), claim 3 follows from claim 1 squared (both sides `0`), claim 4 trivial, claim 5 vacuous. If not: `D.θ = 1 - 11*D.M 2/(4*D.q 2)`, so `θ * a 2 = a 2 - 11/4 * M 2` (`field_simp`); `θ ≥ 0` from part 2 with `l = 1` (`11 M_2 ≤ 4 a_2`);
 claim 3 = part 3 divided by `t²`; claim 5 = part 4 divided by `a 2 > 0`.
**Target** (30): `obtain ⟨o, ho, h1⟩ := exists_one_normSq_proj_one (d := 6) e`; apply Q18 as a term with `H := sphericalHarmonic 6`, `hm i := sphere_harmonicLadder (e.norm_eq_one i)` ✔, `hsum := sum_sphereMul_basis e`, `hcomm`, `hE := fun j φ hφ => hasSum_quadraticOp e _ hφ`, `hφ j α := harmonicProj_mem 6 j _` ✔; G5 with `(sixHarmonics u x).q j = degreeMass u j / (linkEnergy u - 6)` for `j ≠ 1` (`rfl` up to the `if`: `simp [sixHarmonics, hj]`). `spread x` unfolds to `(∑ (x i - 1)^2)/7`.

Optional, not needed here, cheap (25 lines, abstract): `‖P_l m φ‖² ≤ (l+1)(l+5)/((2l+5)(2l+7)) ‖φ‖²` for `φ ∈ H (l+1)`, `d = 6`, by the same adjoint induction from `hm.succ`. It gives the constants `4/21` (II.2) and `7/33` (II.6).

## 4. Numerical checks (all exact fractions unless stated; scripts in `…/scratchpad/p2/py/II.B.1/`: sph.py, t1–t5.py)
* Identity (**), (*) and the ladder identities Q3, Q5: 27 random cases, dimensions `n = 3, 4, 5, 6, 7`, degrees 0–5, random rational `c`, random harmonic polynomials: exact equality.
* Q8 (only degrees `j-2, j, j+2`), Q11, the step `(2j+d+3)A ≤ (2j+d-5)C + ½(b-a)²N`, Q12: 34 cases on `S⁶`, `j ≤ 5`: true. Largest `16A/((b-a)²N)` seen: 0.726 at random; by the paper's Jacobi formula the supremum over projections of rank 1–6 and degrees up to about 140 is 0.9996, limit 1.
  Q12 needs `d ≥ 5`: for `d = 4`, `j = 0`, `c = (1,1,0,0,0)` it is false; for `d = 5`, `j = 0`, `c = (1,1,1,0,0,0)` equality.
* Degree two on `S⁶`, 60 random families of 1–3 trace-free tensors with random decreasing `x ≥ 0`, `∑x = 7`: `‖P_1S_iφ‖² = 7∑_kG_ik²`, `∑_i‖P_1S_iφ‖² = 2/9‖φ‖²`, `11‖S_iφ‖² = ‖φ‖²+18‖P_1S_iφ‖²`, `M = 18/11 ∑c_iW_i`, `C ≤ ∑x_iW_i`, `B ≥ M²/n`, `U_2 ≤ 1+(X-2)θ`, (E.27), `θ ≥ 0`, `θ ≥ 1-5√(d/6)`: all true.
* M1: the three double sums exact in 4000 cases; maximal ratio 1, attained at `c = t = (6,-1,…,-1)`. M2: 3000 random cases true. Equality in claim 5: `T = diag(-1,…,-1,6)`, `x = (1.1,…,1.1,.4)`: `θ = 1/2 = 1 - 5√(d/6)`.
* Q16: 20000 random points with `A` at its largest admissible value: minimal margin `.0003992·n`.
* G1 with a rational Householder frame: exact.
* Paper constants: the eighth-moment formula `(14d+4W+16U_2+8Z)/143`, `2W/63`, `(16/121)[(U_2+Z)/2 - W/7]`, `W ≤ 7min(d,θ)`, `U_2 ≤ 1+(X-2)θ`, `.098, .106, .056, .020`, and (E.Q4) ⇒ (E.27) are all correct ((E.Q4) ⇒ (E.27) with margin exactly 0 in both coefficients). No constant of the paper fails.

## 5. Margins
(E.PL): 0 in the limit `j → ∞` (constant 1/4 sharp); the induction step is an equality of coefficients. (E.Q): 0 (attained for `θ_j = 0`). (E.27): `≥ .000399 q_2 q_4`, at `θ = d = 0`. `θ ≥ 1-5√(d/6)`: 0 (attained). Do not round anything in Q12, M1, M2, Q14.

## 6. Risks
1. `Lp` elaboration (S1, S4, S5, G3, target). Keep Q18 abstract; instantiate by a term; if `rw` is slow in S4, first generalize the class: `obtain ⟨w, hw⟩ : ∃ w, w = quadraticOp … φ := ⟨_, rfl⟩`.
2. `Fin 7` against `Fin (6+1)`, `((6 : ℕ) : ℝ)` against `6`: give `(d := 6)` explicitly and `push_cast`/`norm_num at` before `linarith`. Indices `0+2+2`, `1+1` against `4`, `2`: use `show`/`exact`, not `rw`.
3. Mathlib names at this pin: `…_finsetSum` (not `…_finset_sum`), `ite_eq_left/ite_eq_right` are used in the repository.
4. In Q13 the orthogonality of `H 2` and `H 0` comes from some `hm i`; `ι` must be nonempty (from `hcard`).
5. Differences from the paper: `x` is indexed from 0 (`X = x 0`); `q, M, N` are set to 0 at `j = 1` (irrelevant, `j ≥ 2` and `j + 2 ≠ 1`); `θ = 0` if `q_2 = 0`; `θ` is defined through `M_2`, so the paper's `θ = ∑ x_iω_{i,2}` is the lemma `θ a_2 = 9/2 ∑x_iW_i`; `d` of the paper is `spread x`, while `d` in groups B, C is the dimension of the sphere.
6. For FILL.md: departures = no Jacobi polynomials, no sixth/eighth moments, no tensors; the `1/4` bound is proved for every `d ≥ 5` and arbitrary real weights (`(max-min)/4`).
7. Section variables: an instance variable that a lemma does not use (`[∀ j, (H j).HasOrthogonalProjection]`, `[Fintype ι]`) gives a linter warning. Introduce the projection instance only after Q2, Q4, Q7, or write `omit … in`. (The build must have 0 warnings.)
8. In Q14/Q18 the constant is the numeral `7`; S5 gives `((6 : ℕ) : ℝ) + 1`: convert once with `norm_num`.
9. M1: the three pointwise formulas were checked exactly for random `c, t` (not using `∑c = ∑t = 0`), 300 cases × 49 entries. The recursion for the optional constant `j(j+4)/((2j+3)(2j+5))` was checked for `j < 200`.
