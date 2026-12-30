module

public import HarmonicMap.SixSphere.SelfZSlope

/-!
# The projected trace with the diagonal, mean and linear variations

III.1.13, `main.tex` lines 7588–7600 and 7678–7726. Optimize the
constant and linear multiples of the projection simultaneously. The
extra shift keeps the signed sum S of the variation.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

private theorem z_columns (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (T : TestCoeffs) (a b : ℝ) :
    let V := normalizedHarmonic u
    let W := corrMap u e T
    ∑ i, ⟪firstHarmonic u (e i), (a • V + b • W) (e i)⟫ =
      (7 * a + b * ∑ i, x i * T.p i) * √(firstHarmonicMass u) := by
  intro V W
  have hi (i : Fin 7) : ⟪firstHarmonic u (e i), V (e i)⟫ =
      √(firstHarmonicMass u) * x i := by
    unfold V
    rw [normalizedHarmonic, smul_apply, real_inner_smul_right, hF.inner_firstHarmonic i i,
      ite_eq_left rfl, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt]
  have hw (i : Fin 7) : W (e i) = T.p i • V (e i) := by
    change V (sourceDiag e T.p (e i)) = _
    rw [sourceDiag_apply_basis, map_smul]
  rw [add_mul, mul_assoc b, Finset.sum_mul, Finset.mul_sum]
  have he : 7 * a * √(firstHarmonicMass u) =
      ∑ i, x i * (a * √(firstHarmonicMass u)) := by
    rw [← Finset.sum_mul, (normalized_frame hF hs).2.2, mul_assoc]
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_apply, smul_apply, smul_apply, hw, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hi]
  ring

private theorem z_linear_bound (hu : IsStableLink 6 6 u) {D : ℝ}
    (hD : IsLinearBound u 6 D) (g : 𝔼) :
    reducedTrace (d := 6) 6 (hShift 6) u (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) 0
      ≤ D * (‖g‖ ^ 2 / 7) := by
  rw [reducedTrace_inner_smul hu.toIsSmoothLink hu.harmonic]
  refine (hD g).trans_eq ?_
  have h := sphere_inner_moment 6 g g
  rw [real_inner_self_eq_norm_sq] at h
  norm_num only [Nat.cast_ofNat, show (6 : ℝ) + 1 = 7 by norm_num] at h
  simp_rw [sq] at h ⊢
  rw [h]

private theorem z_variation_opt {A D p q B H : ℝ} (hp : 0 < p) (hD : 0 < D)
    (hu : H ≤ D * (q / 7))
    (h : 0 ≤ A + p * (B / p) ^ 2 - 2 * (B / p) * B
      - 2 * (1 / D) * (q / 7) + (1 / D) ^ 2 * H) :
    0 ≤ A - B ^ 2 / p - q / (7 * D) := by
  have he : A - B ^ 2 / p - q / (7 * D) =
      A + p * (B / p) ^ 2 - 2 * (B / p) * B
      - 2 * (1 / D) * (q / 7) + (1 / D) ^ 2 * (D * (q / 7)) := by
    field_simp
    ring
  rw [he]
  exact h.trans (by gcongr)

/-- (FM) and (MR) for the corrected array. Both the centered slope and
the extra mean pairing are retained with their signs. -/
theorem self_z_mean_linear (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : linkEnergy u - 6 < 1.8)
    {D : ℝ} (hD : 0 < D) (hlin : IsLinearBound u 6 D) (T : TestCoeffs) (hb : T.b = 1 - T.a)
    (c : ℝ) :
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let V := normalizedHarmonic u
    let W := corrMap u e T
    let L := T.a • V + W
    let M := T.b • V + T.kZ • W
    let S := ∑ i, x i * T.p i
    let r := 13.5 * (1 + T.kZ) / 7
    let v := sphereAverage u
    let B := ‖v‖ ^ 2
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂μ
    let J := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ
    let w := (70 * T.a - 15.75 * T.b + 37.5 * c) • V.adjoint v +
      (3.5 * T.a + 15.75 * T.b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let g := w + ((73.5 : ℝ) • W.adjoint v + (3.5 + 15.75 * T.kZ) • Z)
    0 ≤ reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => L ξ) M
      + 2 * (c / √s) * (31.25 * (T.a * j + J)) + (c / √s) ^ 2 * (6.25 * (B + 5 * Y))
      - (13.5 * √s + 37.5 * (c / √s) * B + r * √s * S) ^ 2 / (13.5 - 4 * t)
      - ‖g‖ ^ 2 / (7 * D) := by
  intro s t V W L M S r v B Y j J w Z g
  let p := 13.5 - 4 * t
  let F := 13.5 * √s + 37.5 * (c / √s) * B + r * √s * S
  have hp : 0 < p := by dsimp only [p, t]; linarith
  have h := self_variation_trace hu e L M (c / √s) (F / p) (1 / D) g
  have h₁ := z_columns hF hs T T.a 1
  dsimp only at h₁
  rw [one_smul, one_mul] at h₁
  have h₂ := z_columns hF hs T T.b T.kZ
  have hsum : 13.5 / 7 * ((∑ i, ⟪firstHarmonic u (e i), L (e i)⟫)
        + ∑ i, ⟪firstHarmonic u (e i), M (e i)⟫) + 37.5 * (c / √s) * B = F := by
    rw [h₁, h₂]
    dsimp only [F, r, S, s]
    rw [hb]
    ring
  have hj : (∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, L ξ⟫ ∂μ) = T.a * j + J := by
    have cu : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ :=
      continuous_sphere_restrict hu.contDiffOn.continuousOn
    have ci (A : 𝔼 →L[ℝ] 𝔼) :
        Integrable (fun ξ : sphere (0 : 𝔼) 1 => ⟪u ξ, v⟫ * ⟪u ξ, A ξ⟫) μ :=
      integrable_sphere_of_continuous 6 _ ((cu.inner continuous_const).mul
        (cu.inner (A.continuous.comp continuous_subtype_val)))
    dsimp only [j, J]
    rw [← integral_const_mul, ← integral_add ((ci V).const_mul _) (ci W)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [L, add_apply, smul_apply, inner_add_right, real_inner_smul_right]
    ring
  dsimp only at h
  rw [hsum, hj, self_z_slope hu.toIsSmoothLink hu.harmonic hs T.a T.b c T.kZ W g] at h
  erw [show (⟪g, g⟫ : ℝ) = ‖g‖ ^ 2 from real_inner_self_eq_norm_sq _] at h
  exact z_variation_opt (B := F) hp hD (z_linear_bound hu hlin g) h

end HarmonicMap
