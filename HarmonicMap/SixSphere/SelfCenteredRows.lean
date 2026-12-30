module

public import HarmonicMap.SixSphere.SelfCenteredRow
public import HarmonicMap.SixSphere.SelfCenteredAxis
public import HarmonicMap.SixSphere.SelfZAxis
public import HarmonicMap.SixSphere.SelfAxisUpper
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeParity

/-!
# Summing the signed diagonal comparison

III.1.14, `main.tex` lines 7899–7929. The residuals of the projected
axis masses have total exactly the mass outside degree one.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

/-- The residual target masses sum to the mass outside degree one. -/
theorem self_centered_axis_residual (hu : IsSmoothLink 6 6 u) (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (s : ℝ) :
    ∑ i, ((∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ) - s * x i / 7) = 1 - s := by
  have hi (i : Fin 7) : Integrable (fun ξ : sphere (0 : 𝔼) 1 => ⟪u ξ, f i⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_inner_const hu.contDiffOn (f i)).pow 2)
  have hu' (ξ : sphere (0 : 𝔼) 1) : ∑ i, ⟪u ξ, f i⟫ ^ 2 = (1 : ℝ) := by
    rw [f.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere _ ξ.2), one_pow]
  rw [Finset.sum_sub_distrib, ← integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_div,
    ← Finset.mul_sum, hsum]
  simp_rw [hu']
  simp

/-- Diagonal rows of the centered comparison, before charging the lower-order terms. -/
theorem self_centered_rows (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {p : Fin 7 → ℝ} (hp : ∀ i, -0.026 ≤ p i) (hp' : ∀ i, p i ≤ 0.10)
    (hl : ∀ i, x i * p i < 0 → 1 ≤ firstHarmonicMass u * x i)
    {m : ℝ} (hm : ∀ i, x i * p i ≤ m) (hS : ∑ i, x i * p i = 0) :
    let D := sixHarmonics u x
    let k : ℝ := 391 / 261
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let L := fun i => x i * p i
    let N := fun i => x i * p i ^ 2
    let M := fun i => max (-L i) 0
    let δ := 4.5 * k - 5
    let c := 4 * (0.58 + ρ) / 7
    let T := ∑ i, N i
    let a' := fun i => max (0.4 * (2 * ρ * L i + H * N i)) 0
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    (∑ i, a' i * (-13.8 * degreeMass (g i) 1 + 31.2 * degreeMass (g i) 3)) +
      0.308 * D.s * (∑ i, M i * (x i - 1)) -
      (0.308 * (1 - D.s) + 0.567 * D.t) * (∑ i, M i) +
      c * (∑ i, (1 - D.s * x i) * L i) - 2.32 * m * (1 - D.s) -
      D.s * (2.489 * T + 11.42 / 7 * (∑ i, x i * N i)) -
      (4.489 * (1 - D.s) + 1.011 * D.t +
        0.4 * δ * D.t * (7 * D.q 2 + 4 * D.R₀ / 9 - 32 * D.q 2 / 9)) * T ≤
      0.4 * (-(2 * ∑ i, L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
        (∑ i, N i * (5.5 + 5 * Y i + H * G i)) - δ * (∑ i, N i * J i)) +
      12.18 * 0.69 * (∑ i, max (L i) 0 * (degreeMass (g i) 1 + degreeMass (g i) 3)) := by
  intro D k ρ H L N M δ c T a' g Y G J
  let R := 13.5 * (1 + k) / 7
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  have hres : ∑ i, (Y i - D.s * x i / 7) = 1 - D.s :=
    self_centered_axis_residual hu f hsum D.s
  have hrow (i : Fin 7) :
      a' i * (-13.8 * degreeMass (g i) 1 + 31.2 * degreeMass (g i) 3) +
        (0.308 * D.s * (M i * (x i - 1)) - (0.308 * (1 - D.s) + 0.567 * D.t) * M i) +
        c * ((1 - D.s * x i) * L i) - (0.8 * R + 0.4 * ρ * D.t) * L i -
        2.32 * m * (Y i - D.s * x i / 7) -
        D.s * (2.489 * N i + 11.42 / 7 * (x i * N i)) -
        (4.489 * (1 - D.s) + 1.011 * D.t +
          0.4 * δ * D.t * (7 * D.q 2 + 4 * D.R₀ / 9 - 32 * D.q 2 / 9)) * N i ≤
      0.4 * (-(2 * (L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i))) -
        N i * (5.5 + 5 * Y i + H * G i) - δ * (N i * J i)) +
        12.18 * 0.69 * (max (L i) 0 * (degreeMass (g i) 1 + degreeMass (g i) 3)) := by
    have hi : 0 ≤ L i → N i ≤ 0.10 * L i := by
      intro h
      rw [show N i = p i * L i by unfold L N; ring]
      exact mul_le_mul_of_nonneg_right (hp' i) h
    have hj : L i < 0 → N i ≤ 0.026 * (-L i) := by
      intro h
      rw [show N i = -p i * (-L i) by unfold L N; ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hp i]) (neg_nonneg.mpr h.le)
    obtain ⟨hY, hJ⟩ := self_z_axis hu hF ht hA i
    rw [show 0.308 * D.s * (M i * (x i - 1)) -
        (0.308 * (1 - D.s) + 0.567 * D.t) * M i =
        M i * (0.308 * D.s * (x i - 1) - 0.308 * (1 - D.s) - 0.567 * D.t) by ring,
      ← mul_assoc (2 : ℝ) (L i), ← mul_assoc (12.18 * 0.69 : ℝ)]
    exact self_centered_row (q := D.q 2) (E := D.eStar) hs.le (hx i)
      (sub_nonneg.mpr ht.le) (mul_nonneg (hx i) (sq_nonneg (p i))) hi hj (hl i) (hm i)
      (degreeMass_nonneg (g i) 1) (degreeMass_nonneg (g i) 3)
      (self_centered_axis hu hF hA i) (self_axis_upper hu hharm hF i)
      (self_centered_axis_mass hu hF hA i) hY hJ
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  change ∑ i, L i = 0 at hS
  unfold T
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, hS, mul_zero, sub_zero] at h hres ⊢
  linarith only [h, congrArg (fun a => 2.32 * m * a) hres]

end HarmonicMap
