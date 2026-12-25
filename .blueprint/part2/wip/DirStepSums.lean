module

public import P2.DirStep

/-!
# Second directional steps and the lowered contraction bound

`main.tex` II.B.3 (lines 3127–3295). The second application of the directional step `Π_l(ξ_a ·)`
commutes on a degree-`l+2` field, and its trace over an orthonormal frame vanishes (from the
completeness `∑_b ξ_b (ξ_b φ) = φ`). The squared raised and lowered contractions of a degree-`l+2`
family are bounded by the sum of the squared source norms (the Bessel inequality of the array).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d k : ℕ}

/-- The projection onto degree `l` annihilates a field of degree `m ≠ l`. -/
private theorem starProjection_harmonic_eq_zero {l m : ℕ} (hlm : l ≠ m) {φ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d m) : (sphericalHarmonic d l).starProjection φ = 0 := by
  have ho := (sphere_harmonicLadder (d := d)
    (e := EuclideanSpace.single (0 : Fin (d + 1)) 1) (by simp)).orthogonal
  have hperp : φ ∈ (sphericalHarmonic d l)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun ψ hψ => ho l m hlm ψ hψ φ hφ
  exact Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using hperp)

/-- The directional step `Π_l(ξ_a ·)` annihilates a degree-`l+3` field. -/
private theorem dirStep_gap_zero {l : ℕ} (a b : 𝔼 d) (φ : 𝓛 d) :
    dirStep d l a (dirStep d (l + 3) b φ) = 0 := by
  have hmem : dirStep d (l + 3) b φ ∈ sphericalHarmonic d (l + 3) := dirStep_mem (l + 3) b φ
  have hexp := (sphereMul_eq_dirStep_add (l := l + 2) a hmem).1
  rw [dirStep, ContinuousLinearMap.comp_apply, hexp, map_add,
    starProjection_harmonic_eq_zero (by omega)
      (dirStep_mem (l + 4) a (dirStep d (l + 3) b φ)),
    starProjection_harmonic_eq_zero (by omega)
      (dirStep_mem (l + 2) a (dirStep d (l + 3) b φ)), add_zero]

/-- The two directional multiplications commute inside the degree-`l` step. -/
private theorem dirStep_sphereMul_comm {l : ℕ} (a b : 𝔼 d) (φ : 𝓛 d) :
    dirStep d l a (sphereMul d b φ) = dirStep d l b (sphereMul d a φ) := by
  change (sphericalHarmonic d l).starProjection (sphereMul d a (sphereMul d b φ))
    = (sphericalHarmonic d l).starProjection (sphereMul d b (sphereMul d a φ))
  rw [sphereMul_comm]

/-- `∑_i ⟨ξ, b i⟩ (⟨ξ, b i⟩ φ) = φ` for any orthonormal basis `b` of the source. -/
theorem sum_sphereMul_sphereMul_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (𝔼 d))
    (φ : 𝓛 d) : ∑ i, sphereMul d (b i) (sphereMul d (b i) φ) = φ := by
  refine Lp.ext ?_
  have h2 : ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), ∀ i,
      sphereMul d (b i) (sphereMul d (b i) φ) ξ = ⟪(ξ : 𝔼 d), b i⟫ ^ 2 * φ ξ :=
    ae_all_iff.mpr fun i => by
      filter_upwards [coeFn_sphereMul d (b i) (sphereMul d (b i) φ),
        coeFn_sphereMul d (b i) φ] with ξ h3 h4
      rw [h3, h4]; ring
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      fun i => sphereMul d (b i) (sphereMul d (b i) φ), h2] with ξ h3 h4
  have h5 : ∑ i, (⟪(ξ : 𝔼 d), b i⟫ : ℝ) ^ 2 = 1 := by
    rw [b.sum_sq_inner_left (ξ : 𝔼 d), mem_sphere_zero_iff_norm.mp ξ.2]; norm_num
  rw [h3, Finset.sum_apply, Finset.sum_congr rfl fun i _ => h4 i, ← Finset.sum_mul, h5, one_mul]

/-- **B9.** The second directional step commutes on a degree-`l+2` field. -/
theorem dirStep_second_comm {l : ℕ} (a b : 𝔼 d) {φ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 2)) :
    dirStep d l a (dirStep d (l + 1) b φ) = dirStep d l b (dirStep d (l + 1) a φ) := by
  have hb : dirStep d (l + 1) b φ = sphereMul d b φ - dirStep d (l + 3) b φ := by
    have h := (sphereMul_eq_dirStep_add (l := l + 1) b hφ).1
    rw [h]; abel
  have ha : dirStep d (l + 1) a φ = sphereMul d a φ - dirStep d (l + 3) a φ := by
    have h := (sphereMul_eq_dirStep_add (l := l + 1) a hφ).1
    rw [h]; abel
  rw [hb, ha, map_sub, map_sub, dirStep_gap_zero, dirStep_gap_zero, sub_zero, sub_zero]
  exact dirStep_sphereMul_comm a b φ

/-- **B9.** The trace of the second directional step over an orthonormal frame vanishes on a
degree-`l+2` field. -/
theorem sum_dirStep_second {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (𝔼 d)) {l : ℕ}
    {φ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d (l + 2)) :
    ∑ i, dirStep d l (b i) (dirStep d (l + 1) (b i) φ) = 0 := by
  have hterm : ∀ i, dirStep d l (b i) (dirStep d (l + 1) (b i) φ)
      = (sphericalHarmonic d l).starProjection
          (sphereMul d (b i) (sphereMul d (b i) φ)) := fun i => by
    have hbi : dirStep d (l + 1) (b i) φ = sphereMul d (b i) φ - dirStep d (l + 3) (b i) φ := by
      have h := (sphereMul_eq_dirStep_add (l := l + 1) (b i) hφ).1
      rw [h]; abel
    rw [hbi, map_sub, dirStep_gap_zero, sub_zero]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, sum_sphereMul_sphereMul_basis b φ,
    starProjection_harmonic_eq_zero (by omega) hφ]

/-- Expansion of the squared norm of a linear combination of three vectors. -/
private theorem normSq_test {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (A B : ℝ) (h u v : 𝓗) :
    ‖h - A • u - B • v‖ ^ 2 = ‖h‖ ^ 2 + A ^ 2 * ‖u‖ ^ 2 + B ^ 2 * ‖v‖ ^ 2
      - 2 * A * ⟪h, u⟫ - 2 * B * ⟪h, v⟫ + 2 * A * B * ⟪u, v⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq h,
    ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u h, real_inner_comm v h, real_inner_comm v u]
  ring

/-- The abstract Bessel inequality: if two vectors `f, g` satisfy the array identities for a
family `h` with diagonal `df, dg`, then `A ‖f‖² + B ‖g‖²` is bounded by `∑ ‖h a‖²`. -/
private theorem bessel_two {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {n : Type*} [Fintype n] (A B : ℝ) (h df dg : n → 𝓗) (f g : 𝓗)
    (hS1 : ∑ a, (⟪h a, df a⟫ : ℝ) = ‖f‖ ^ 2) (hS2 : ∑ a, (⟪h a, dg a⟫ : ℝ) = ‖g‖ ^ 2)
    (hS5 : ∑ a, (⟪df a, dg a⟫ : ℝ) = 0) (hAS3 : A * ∑ a, ‖df a‖ ^ 2 = ‖f‖ ^ 2)
    (hBS4 : B * ∑ a, ‖dg a‖ ^ 2 = ‖g‖ ^ 2) :
    A * ‖f‖ ^ 2 + B * ‖g‖ ^ 2 ≤ ∑ a, ‖h a‖ ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ a, ‖h a - A • df a - B • dg a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hfinal : (∑ a, ‖h a - A • df a - B • dg a‖ ^ 2)
      = (∑ a, ‖h a‖ ^ 2) - A * ‖f‖ ^ 2 - B * ‖g‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun a _ => normSq_test A B (h a) (df a) (dg a)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS1, hS2, hS5]
    rw [pow_two A, pow_two B, mul_assoc, mul_assoc, hAS3, hBS4]; ring
  linarith [hnn, hfinal]

/-- The diagonal pairing `∑_a ⟨h a, Π_{l+2} ξ_a f⟩ = ‖f‖²` when `∑_a ξ_a (h a) = f + g` with
`f ⟂ g` (abstract in `f, g`, so that the heavy manipulations are on atomic fields). -/
private theorem sum_inner_h_step {d : ℕ} (l : ℕ) {h : Fin (d + 1) → 𝓛 d} {f g : 𝓛 d}
    (hh : ∀ a, h a ∈ sphericalHarmonic d (l + 2))
    (hsum : ∑ a, sphereMul d (EuclideanSpace.single a 1) (h a) = f + g) (hfg : (⟪f, g⟫ : ℝ) = 0) :
    ∑ a, (⟪h a, degreeStep d (l + 2) a f⟫ : ℝ) = ‖f‖ ^ 2 := by
  have e : ∀ a, (⟪h a, degreeStep d (l + 2) a f⟫ : ℝ)
      = ⟪f, sphereMul d (EuclideanSpace.single a 1) (h a)⟫ := fun a => by
    rw [real_inner_comm, inner_degreeStep_left a f (hh a)]
  calc ∑ a, (⟪h a, degreeStep d (l + 2) a f⟫ : ℝ)
      = ∑ a, (⟪f, sphereMul d (EuclideanSpace.single a 1) (h a)⟫ : ℝ) :=
        Finset.sum_congr rfl fun a _ => e a
    _ = ⟪f, ∑ a, sphereMul d (EuclideanSpace.single a 1) (h a)⟫ :=
        (inner_sum Finset.univ (fun a => sphereMul d (EuclideanSpace.single a 1) (h a)) f).symm
    _ = ⟪f, f + g⟫ := by rw [hsum]
    _ = ‖f‖ ^ 2 := by rw [inner_add_right, hfg, add_zero, real_inner_self_eq_norm_sq]

/-- `∑_a ξ_a (Π_{l+2} ξ_a g) = g - ∑_a ξ_a (Π_l ξ_a g)` for a degree-`l+1` field `g`. -/
private theorem sum_sphereMul_degreeStep_two {d : ℕ} (l : ℕ) {g : 𝓛 d}
    (hg : g ∈ sphericalHarmonic d (l + 1)) :
    ∑ a, sphereMul d (EuclideanSpace.single a 1) (degreeStep d (l + 2) a g)
      = g - ∑ a, sphereMul d (EuclideanSpace.single a 1) (degreeStep d l a g) := by
  have hgterm : ∀ a, sphereMul d (EuclideanSpace.single a 1) (degreeStep d (l + 2) a g)
      = sphereMul d (EuclideanSpace.single a 1) (sphereMul d (EuclideanSpace.single a 1) g)
        - sphereMul d (EuclideanSpace.single a 1) (degreeStep d l a g) := fun a => by
    have hdg : degreeStep d (l + 2) a g
        = sphereMul d (EuclideanSpace.single a 1) g - degreeStep d l a g := by
      have h := (sphereMul_eq_dirStep_add (l := l) (EuclideanSpace.single a 1) hg).1
      rw [dirStep_single, dirStep_single] at h
      rw [h]; abel
    rw [hdg, map_sub]
  rw [Finset.sum_congr rfl fun a _ => hgterm a, Finset.sum_sub_distrib, sum_sphereMul_sphereMul g]

/-- A degree-`l+3` field is orthogonal to `ξ_a z` for any degree-`l` field `z`. -/
private theorem inner_f_sphereMul_low_zero {d : ℕ} (l : ℕ) {f : 𝓛 d}
    (hf : f ∈ sphericalHarmonic d (l + 3)) (a : Fin (d + 1)) {z : 𝓛 d}
    (hz : z ∈ sphericalHarmonic d l) :
    (⟪f, sphereMul d (EuclideanSpace.single a 1) z⟫ : ℝ) = 0 := by
  have ho := (sphere_harmonicLadder (d := d)
    (e := EuclideanSpace.single (0 : Fin (d + 1)) 1) (by simp)).orthogonal
  rw [← sphereMul_symm]
  have he : sphereMul d (EuclideanSpace.single a 1) f
      = degreeStep d (l + 4) a f + degreeStep d (l + 2) a f := by
    have h := (sphereMul_eq_dirStep_add (l := l + 2) (EuclideanSpace.single a 1) hf).1
    rw [dirStep_single, dirStep_single] at h
    exact h
  rw [he, inner_add_left, ho (l + 4) l (by omega) _ (degreeStep_mem (l + 4) a f) _ hz,
    ho (l + 2) l (by omega) _ (degreeStep_mem (l + 2) a f) _ hz, add_zero]

/-- The cross pairing `∑_a ⟨Π_{l+2} ξ_a f, Π_{l+2} ξ_a g⟩ = 0` for `f` of degree `l+3`, `g` of
degree `l+1` (abstract in `f, g`). -/
private theorem sum_inner_cross_zero {d : ℕ} (l : ℕ) {f g : 𝓛 d}
    (hf : f ∈ sphericalHarmonic d (l + 3)) (hg : g ∈ sphericalHarmonic d (l + 1))
    (hfg : (⟪f, g⟫ : ℝ) = 0) :
    ∑ a, (⟪degreeStep d (l + 2) a f, degreeStep d (l + 2) a g⟫ : ℝ) = 0 := by
  have step1 : ∑ a, (⟪degreeStep d (l + 2) a f, degreeStep d (l + 2) a g⟫ : ℝ)
      = ⟪f, ∑ a, sphereMul d (EuclideanSpace.single a 1) (degreeStep d (l + 2) a g)⟫ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun a _ => inner_degreeStep_left a f (degreeStep_mem (l + 2) a g)
  rw [step1, sum_sphereMul_degreeStep_two l hg, inner_sub_right, hfg, inner_sum,
    Finset.sum_congr rfl fun a _ => inner_f_sphereMul_low_zero l hf a (degreeStep_mem l a g),
    Finset.sum_const_zero, sub_zero]

/-- **B9 (I5).** For a degree-`l+2` family `h`, the weighted squared raised and lowered contractions
`∑_a Π_{l+3} ξ_a (h a)` and `∑_a Π_{l+1} ξ_a (h a)` are bounded by the sum of the squared source
norms (the Bessel inequality of the array). -/
theorem sum_normSq_ge_steps (hd : 0 < d) (l : ℕ) {h : Fin (d + 1) → 𝓛 d}
    (hh : ∀ a, h a ∈ sphericalHarmonic d (l + 2)) :
    (2 * (l : ℝ) + d + 5) / (l + 3) * ‖∑ a, degreeStep d (l + 3) a (h a)‖ ^ 2
      + (2 * (l : ℝ) + d + 1) / (l + d) * ‖∑ a, degreeStep d (l + 1) a (h a)‖ ^ 2
      ≤ ∑ a, ‖h a‖ ^ 2 := by
  obtain ⟨f, hfdef⟩ : ∃ f, ∑ a, degreeStep d (l + 3) a (h a) = f := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, ∑ a, degreeStep d (l + 1) a (h a) = g := ⟨_, rfl⟩
  rw [hfdef, hgdef]
  have hf : f ∈ sphericalHarmonic d (l + 3) := by
    rw [← hfdef]; exact Submodule.sum_mem _ fun a _ => degreeStep_mem (l + 3) a (h a)
  have hg : g ∈ sphericalHarmonic d (l + 1) := by
    rw [← hgdef]; exact Submodule.sum_mem _ fun a _ => degreeStep_mem (l + 1) a (h a)
  have ho := (sphere_harmonicLadder (d := d)
    (e := EuclideanSpace.single (0 : Fin (d + 1)) 1) (by simp)).orthogonal
  have hfg : (⟪f, g⟫ : ℝ) = 0 := ho (l + 3) (l + 1) (by omega) f hf g hg
  have hgf : (⟪g, f⟫ : ℝ) = 0 := ho (l + 1) (l + 3) (by omega) g hg f hf
  have hsplit : ∀ a, sphereMul d (EuclideanSpace.single a 1) (h a)
      = degreeStep d (l + 3) a (h a) + degreeStep d (l + 1) a (h a) := fun a => by
    have h := (sphereMul_eq_dirStep_add (l := l + 1) (EuclideanSpace.single a 1) (hh a)).1
    rw [dirStep_single, dirStep_single] at h
    exact h
  have hsum : ∑ a, sphereMul d (EuclideanSpace.single a 1) (h a) = f + g := by
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib, hfdef, hgdef]
  have hS1 := sum_inner_h_step l hh hsum hfg
  have hS2 := sum_inner_h_step l hh (hsum.trans (add_comm f g)) hgf
  have hS5 := sum_inner_cross_zero l hf hg hfg
  have hS3raw : (2 * (l : ℝ) + d + 5) * (∑ a, ‖degreeStep d (l + 2) a f‖ ^ 2)
      = ((l : ℝ) + 3) * ‖f‖ ^ 2 := by
    have h := (sum_normSq_degreeStep (l + 2) hf).1
    push_cast at h
    linear_combination h
  have hS4raw : (2 * (l : ℝ) + d + 1) * (∑ a, ‖degreeStep d (l + 2) a g‖ ^ 2)
      = ((l : ℝ) + d) * ‖g‖ ^ 2 := (sum_normSq_degreeStep l hg).2
  have hl3 : ((l : ℝ) + 3) ≠ 0 := by positivity
  have hldpos : (0 : ℝ) < (l : ℝ) + d := by
    have h1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h2 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    linarith
  have hld : ((l : ℝ) + d) ≠ 0 := hldpos.ne'
  have hAS3 : (2 * (l : ℝ) + d + 5) / (l + 3) * (∑ a, ‖degreeStep d (l + 2) a f‖ ^ 2)
      = ‖f‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hl3]
    linear_combination hS3raw
  have hBS4 : (2 * (l : ℝ) + d + 1) / (l + d) * (∑ a, ‖degreeStep d (l + 2) a g‖ ^ 2)
      = ‖g‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hld]
    linear_combination hS4raw
  exact bessel_two _ _ (fun a => h a) (fun a => degreeStep d (l + 2) a f)
    (fun a => degreeStep d (l + 2) a g) f g hS1 hS2 hS5 hAS3 hBS4

end HarmonicMap
