module

public import HarmonicMap.Link.JacobiBilin
public import HarmonicMap.Link.Stress
public import HarmonicMap.Sphere.Defect

/-!
# The energy bound of `pr:low` for `d = k = 4`

`main.tex` lines 411–435. For a stable link `u : S⁴ → S⁴` put `c = 1 - |ū|²`, `E = ∫ |∇u|²`,
`s = ∫ |v|²`, `v = firstHarmonic u = A ξ`. Pair the fields `C_α = Z_{Aᵗ b_α}` with
`W_α = W_{b_α}` over an orthonormal target basis: `H(C, W) = s`, `H(C) = ‖C‖² / 4` and
`0 ≤ H(W) ≤ 9 c - 2 E`. Cauchy–Schwarz for `H`, the summed stress identity and
`16 s² ≤ E ∫ |∇u|² |v|²` leave a polynomial inequality that forces `E ≤ 4 c`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The polynomial inequality closing `pr:low` for `d = 4` (`main.tex` lines 425–434). Here
`N = ‖C‖²`, `M = ∫ |∇u|² |v|²` and `H = H(W)`. -/
theorem energy_le_of_pairing_d4 {c s E N M H : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hsc : s ≤ c)
    (hdef : 6 * (c - s) ≤ E - 4 * c) (hH0 : 0 ≤ H) (hH : H ≤ 9 * c - 2 * E) (hN : 0 ≤ N)
    (hstress : 2 * N + 3 * M = 5 * s * E) (hCS : (4 * s) ^ 2 ≤ E * M)
    (hJ : s ^ 2 ≤ N / 4 * H) : E ≤ 4 * c := by
  -- `x = E - 4c ≥ 0`, `y = c - s ≥ 0`, `6 y ≤ x`, `x ≤ c / 2`
  have hE : 4 * c ≤ E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hspos : 0 < s := by nlinarith
  -- `E N ≤ (5 s E² - 48 s²) / 2`
  have h1 : 2 * (E * N) ≤ 5 * s * E ^ 2 - 48 * s ^ 2 := by nlinarith
  have hEN : 0 ≤ E * N := by positivity
  have hK : 0 ≤ 9 * c - 2 * E := hH0.trans hH
  have h2 : 4 * (s ^ 2 * E) ≤ (E * N) * (9 * c - 2 * E) := by
    have := mul_le_mul_of_nonneg_left hJ hEpos.le
    have h3 : (E * N) * H ≤ (E * N) * (9 * c - 2 * E) := mul_le_mul_of_nonneg_left hH hEN
    nlinarith
  have h4 : 8 * (s * E) ≤ (5 * E ^ 2 - 48 * s) * (9 * c - 2 * E) := by
    have h5 : 2 * ((E * N) * (9 * c - 2 * E)) ≤ (5 * s * E ^ 2 - 48 * s ^ 2) * (9 * c - 2 * E) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hK]
    have h6 : s * (8 * (s * E)) ≤ s * ((5 * E ^ 2 - 48 * s) * (9 * c - 2 * E)) := by nlinarith
    exact le_of_mul_le_mul_left h6 hspos
  by_contra hcon
  rw [not_le] at hcon
  -- use `c ≤ 1` to homogenize, then `s ≥ c - (E - 4 c) / 6`
  have h7 : c * (5 * E ^ 2 * (9 * c - 2 * E)) ≤ 5 * E ^ 2 * (9 * c - 2 * E) := by
    have : 0 ≤ 5 * E ^ 2 * (9 * c - 2 * E) := by positivity
    nlinarith
  have h8 : c * s * (48 * (9 * c - 2 * E) + 8 * E) ≤ 5 * E ^ 2 * (9 * c - 2 * E) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]
  have hs6 : c - (E - 4 * c) / 6 ≤ s := by linarith
  have h9 : c * (c - (E - 4 * c) / 6) * (48 * (9 * c - 2 * E) + 8 * E)
      ≤ c * s * (48 * (9 * c - 2 * E) + 8 * E) := by
    have : 0 ≤ 48 * (9 * c - 2 * E) + 8 * E := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs6 hc.le) this
  obtain ⟨x, hx⟩ : ∃ x, x = E - 4 * c := ⟨_, rfl⟩
  have hEx : E = 4 * c + x := by linarith
  have hx0 : 0 < x := by linarith
  subst hEx
  have h10 : 0 < 56 / 3 * (c ^ 2 * x) + 269 / 3 * (c * x ^ 2) + 10 * x ^ 3 := by positivity
  nlinarith [h8.trans' h9]

/-- The pairing inequality `s² ≤ H(C) H(W)` for `d = k = 4`, with `H(C) = ‖C‖² / 4`. -/
theorem sq_integral_normSq_firstHarmonic_le_pairing_d4
    {u : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)} (hu : IsStableLink 4 4 u)
    (b : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5))) :
    (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5)))) ^ 2
      ≤ (∑ α, ∫ ξ, ‖conformalField u
            (ContinuousLinearMap.adjoint (firstHarmonic u) (b α)) ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5)))) / 4
        * ∑ α, shiftedJacobiForm (hShift 4) u (linkTestField u (b α)) := by
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  have hsh : hShift 4 = (9 / 4 : ℝ) := by
    rw [hShift]
    norm_num
  have hWv : ∀ α, IsLinkVariation u (linkTestField u (b α)) := fun α =>
    linkTestField_isLinkVariation (d := 4) (k := 4) u hs (b α)
  have hCv : ∀ α, IsLinkVariation u
      (conformalField u (ContinuousLinearMap.adjoint (firstHarmonic u) (b α))) := fun α =>
    conformalField_isLinkVariation (d := 4) (k := 4) hs _
  have hJ := sq_sum_shiftedJacobiBilin_le (d := 4) (k := 4) hs.contDiffOn hu.stable hCv hWv
  -- `H(C_α, W_α) = |Aᵗ b_α|² / 5`, since `(h - d + 2) d / (d + 1) = 1 / 5`.
  have hpair : ∀ α, shiftedJacobiBilin (hShift 4) u
      (conformalField u (ContinuousLinearMap.adjoint (firstHarmonic u) (b α)))
      (linkTestField u (b α))
      = 1 / 5 * ‖ContinuousLinearMap.adjoint (firstHarmonic u) (b α)‖ ^ 2 := fun α => by
    rw [shiftedJacobiBilin_conformalField_linkTestField (d := 4) (k := 4) (by norm_num) hs hh,
      hsh, ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    norm_num
  -- `H(C_α) = ‖C_α‖² / 4`.
  have hself : ∀ α, shiftedJacobiForm (hShift 4) u
      (conformalField u (ContinuousLinearMap.adjoint (firstHarmonic u) (b α)))
      = 1 / 4 * ∫ ξ, ‖conformalField u
          (ContinuousLinearMap.adjoint (firstHarmonic u) (b α)) ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5))) := fun α => by
    rw [← shiftedJacobiBilin_self,
      shiftedJacobiBilin_conformalField (d := 4) (k := 4) hs hh _ _ (hCv α), hsh]
    simp only [real_inner_self_eq_norm_sq]
    norm_num
  have htr := sum_normSq_adjoint_eq_sphere_integral (d := 4) (k := 4) (firstHarmonic u) b
  simp only [hpair, hself, ← Finset.mul_sum] at hJ
  rw [htr] at hJ
  push_cast at hJ
  convert hJ using 2 <;> ring

/-- `pr:low`, `d = k = 4`: `E ≤ 4 (1 - |ū|²)` for a stable link with `|ū| < 1`. -/
theorem energy_le_four_c_d4 {u : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hu : IsStableLink 4 4 u) (hc : 0 < 1 - ‖sphereAverage u‖ ^ 2) :
    ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5)))
      ≤ 4 * (1 - ‖sphereAverage u‖ ^ 2) := by
  set b : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
    EuclideanSpace.basisFun (Fin 5) ℝ with hb
  have hs := hu.toIsSmoothLink
  have hh := hu.harmonic
  have hsh : hShift 4 = (9 / 4 : ℝ) := by
    rw [hShift]
    norm_num
  -- `eq:defect`
  have h1 := energy_defect_ge 4 u hs.contDiffOn
  have h2 := sphere_pythagoras 4 u hs.contDiffOn
  have h3 := sphere_integral_normSq_one 4 4 u hs
  have h0 : 0 ≤ ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5))) := integral_nonneg fun _ => by positivity
  rw [h3] at h1 h2
  push_cast at h1
  -- `eq:all`
  have hid := shiftedJacobiForm_sum_orthonormalBasis (d := 4) (k := 4) u hs hh (hShift 4) b
  have hnu := sphere_integral_inner_average_sq_le (d := 4) (k := 4) u hs
  have hnn : (0 : ℝ) ≤ ∑ α, shiftedJacobiForm (hShift 4) u (linkTestField u (b α)) :=
    Finset.sum_nonneg fun α _ => hu.stable _ (linkTestField_isLinkVariation u hs (b α))
  -- pairing, summed stress identity, weighted Cauchy–Schwarz
  have hJ := sq_integral_normSq_firstHarmonic_le_pairing_d4 hu b
  have hst := conformalField_stress_sum (d := 4) (k := 4) hs hh (firstHarmonic u) b
  rw [sum_normSq_adjoint_eq_sphere_integral (d := 4) (k := 4) (firstHarmonic u) b] at hst
  have hCS := sq_integral_normSq_firstHarmonic_le (d := 4) (k := 4) hs hh
  have hN : 0 ≤ ∑ α, ∫ ξ, ‖conformalField u
      (ContinuousLinearMap.adjoint (firstHarmonic u) (b α)) ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5))) :=
    Finset.sum_nonneg fun α _ => integral_nonneg fun _ => by positivity
  have hB : 0 ≤ ‖sphereAverage u‖ ^ 2 := by positivity
  rw [hsh] at hid hJ hnn
  push_cast at hid hst hCS
  set s := ∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5)))
  set E := ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5)))
  have h2' : 1 - ‖sphereAverage u‖ ^ 2 = s + ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5))) := h2
  exact energy_le_of_pairing_d4 (s := s)
    (M := ∫ ξ, gradNormSq (homExt u) ξ * ‖firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 5)))) hc (by linarith) (by linarith) (by linarith)
    hnn (by linarith) hN (by linarith [hst]) (by linarith [hCS]) hJ

end HarmonicMap
