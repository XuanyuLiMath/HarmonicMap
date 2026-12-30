module

public import HarmonicMap.SixSphere.SelfDiagonal
public import HarmonicMap.SixSphere.SelfPlainTrace

/-!
# The unadjusted diagonal comparison

III.1.7, `main.tex` lines 5853–5887. Minimize in the scalar shift and
take an exact difference of reciprocals at the reference value `1/18`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem self_reciprocal {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ht' : t < 1.8) (hz : t / s < 2.323) :
    let z := t / s
    let x := (1 - s) / t
    let g := t / (1 - 8 * t / 27)
    let d₀ := 13.5 * s / (13.5 - 4 * t)
    (13.5 * s - 27 * d₀ * s + (13.5 - 4 * t) * d₀ ^ 2) / (s * t) =
      13.5 * x - (4 / (1 - 13 * z / 54) + (4 * g / (1 - 13 * z / 54)) / 18 *
        (1 - 18 * x)) := by
  dsimp only
  have h₁ : 0 < 13.5 - 4 * t := by linarith
  have h₄ : 0 < 54 * s - 13 * t := by
    rw [div_lt_iff₀ hs] at hz
    linarith
  have h₅ : 0 < 27 - 8 * t := by linarith
  rw [show 1 - 13 * (t / s) / 54 = (54 * s - 13 * t) / (54 * s) by field_simp,
    show 1 - 8 * t / 27 = (27 - 8 * t) / 27 by ring]
  have hc : 4 / ((54 * s - 13 * t) / (54 * s)) +
      4 * (t / ((27 - 8 * t) / 27)) / ((54 * s - 13 * t) / (54 * s)) / 18 *
        (1 - 18 * ((1 - s) / t)) = 54 * s / (13.5 - 4 * t) := by
    rw [show 13.5 - 4 * t = (27 - 8 * t) / 2 by ring]
    set p := 27 - 8 * t with hp
    set q := 54 * s - 13 * t with hq
    field_simp
    rw [hp, hq]
    ring
  rw [hc]
  field_simp
  ring

private theorem self_trace_remainder {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (a b₂ h₀ d k p R J : ℝ) :
    let z := t / s
    let x := (1 - s) / t
    let m := d / z
    let K := s * t * k
    let δ := 1 + m / s - k
    (b₂ * (s * t + 2.5 * K) - h₀ * (K - s * t)
      + a ^ 2 * (0.8 * (t + 6 * (1 - s) ^ 2) + 4.2 * (s ^ 2 * d)
        + 30 * s * (1 - s) - 5 * p - 0.8 * R) - h₀ * J - 26.25 * (a ^ 2 * p)) / (s * t) =
      3.5 * b₂ + (2.5 * b₂ - h₀) * (m * (1 + z * x) - δ) +
        a ^ 2 * (0.8 * (1 + z * x + 6 * z * x ^ 2) + 4.2 * m + 30 * x) -
        (a ^ 2 * (31.25 * p + 0.8 * R) + h₀ * J) / (s * t) := by
  dsimp only
  field_simp
  ring

private theorem self_collect_gd {z x d m δ a b₂ T g C : ℝ} (hd : d = m * z) :
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * z * (x + 1 / 18) + T * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    F₀ - F₁ * m + B * (1 - 18 * x) + T * δ + C =
      -(13.5 * x - (4 / (1 - 13 * z / 54) +
        (4 * g / (1 - 13 * z / 54)) / 18 * (1 - 18 * x)) +
        (3.5 * b₂ + T * (m * (1 + z * x) - δ) +
        a ^ 2 * (0.8 * (1 + z * x + 6 * z * x ^ 2) + 4.2 * m + 30 * x) - C)) := by
  dsimp only
  rw [hd]
  ring

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}

private theorem self_scaled_wedge (hu : IsSmoothLink 6 6 u) (a : ℝ) :
    (∫ ξ, (‖(a • firstHarmonic u) ξ‖ ^ 2 - ⟪u ξ, (a • firstHarmonic u) ξ⟫ ^ 2) ∂μ) =
      a ^ 2 * wedgeMass u := by
  rw [wedgeMass, ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ξ
  have hξ := ξ.2
  simp only [smul_apply, norm_smul, Real.norm_eq_abs,
    real_inner_smul_right, mul_pow, sq_abs, normSq_bivector,
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)]
  ring

/-- **III.1.7, (GD)**. The comparison at zero diagonal correction, with the
exact reciprocal term in the slope and all three exterior costs retained. -/
theorem self_gd (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    {a : ℝ} (ha : 0 < a) (hc : 0 ≤ 4.5 * (20 / 9 - (1 - a) / a) - 5) :
    let D := sixHarmonics u x
    let r := (1 - D.s) / D.t
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let g := D.t / (1 - 8 * D.t / 27)
    let F₀ := 4 / (1 - 13 * D.z / 54) - L / 18 - 3.5 * b₂
      - 0.8 * a ^ 2 * (1 + 2 * D.z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + D.z / 18)
    let B := (L + 0.8 * a ^ 2 * D.z + 4.8 * a ^ 2 * D.z * (r + 1 / 18) + T * spread x
      + 4 * g / (1 - 13 * D.z / 54)) / 18
    let C := (a ^ 2 * (31.25 * wedgeMass u + 0.8 * currentDefect u) + h₀ * wedgeDefect u)
      / (D.s * D.t)
    F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi + C ≤ 0 := by
  intro D r h₀ b₂ T L g F₀ F₁ B C
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  have hz0 : 0 < D.z := div_pos ht0 hs0
  have hd : spread x = D.m * D.z := (div_mul_cancel₀ _ hz0.ne').symm
  erw [self_collect_gd (x := r) (δ := D.deltaPhi) (a := a) (b₂ := b₂) (T := T)
    (g := g) (C := C) hd, neg_nonpos]
  erw [← self_reciprocal hs0 ht0 ht' hz,
    ← self_trace_remainder hs0 ht0 a b₂ h₀ (spread x) D.kE
      (wedgeMass u) (currentDefect u) (wedgeDefect u), ← add_div]
  apply div_nonneg _ (mul_pos hs0 ht0).le
  have h := self_diagonal_inequality hu hF hs ht (Z := 0) (z := fun _ => 0) hA
    (by simp) ha hc (13.5 * D.s / (13.5 - 4 * D.t))
  simp only [zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    add_zero, self_scaled_wedge hu.toIsSmoothLink] at h
  convert h using 1
  dsimp only [D, sixHarmonics, sixScalars, b₂, h₀]
  ring

private theorem self_shift_eq {H Q s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht' : t < 1.8)
    (h : s * H = 13.5 * s + Q) :
    let d₀ := 13.5 * s / (13.5 - 4 * t)
    (13.5 * s - 27 * d₀ * s + (13.5 - 4 * t) * d₀ ^ 2) / (s * t) + Q / (s * t) =
      (H - 13.5 ^ 2 * s / (13.5 - 4 * t)) / t := by
  have hp : 0 < 13.5 - 4 * t := by linarith
  have : Q = s * H - 13.5 * s := by linarith
  dsimp only
  rw [this]
  field_simp
  ring

/-- Equality in the zero-correction trace reduction, needed to quantify the
gain from the projected mean and the extra linear harmonic in (MR) and (FM). -/
theorem self_gd_eq (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    (a : ℝ) :
    let D := sixHarmonics u x
    let r := (1 - D.s) / D.t
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let g := D.t / (1 - 8 * D.t / 27)
    let F₀ := 4 / (1 - 13 * D.z / 54) - L / 18 - 3.5 * b₂
      - 0.8 * a ^ 2 * (1 + 2 * D.z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + D.z / 18)
    let B := (L + 0.8 * a ^ 2 * D.z + 4.8 * a ^ 2 * D.z * (r + 1 / 18) + T * spread x
      + 4 * g / (1 - 13 * D.z / 54)) / 18
    let C := (a ^ 2 * (31.25 * wedgeMass u + 0.8 * currentDefect u) + h₀ * wedgeDefect u)
      / (D.s * D.t)
    let V := normalizedHarmonic u
    F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi + C =
      -((reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => (a • V) ξ) ((1 - a) • V)
        - 13.5 ^ 2 * D.s / (13.5 - 4 * D.t)) / D.t) := by
  intro D r h₀ b₂ T L g F₀ F₁ B C V
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  have hz0 : 0 < D.z := div_pos ht0 hs0
  have hd : spread x = D.m * D.z := (div_mul_cancel₀ _ hz0.ne').symm
  erw [self_collect_gd (x := r) (δ := D.deltaPhi) (a := a) (b₂ := b₂) (T := T)
    (g := g) (C := C) hd]
  erw [← self_reciprocal hs0 ht0 ht' hz,
    ← self_trace_remainder hs0 ht0 a b₂ h₀ (spread x) D.kE
      (wedgeMass u) (currentDefect u) (wedgeDefect u)]
  exact congrArg Neg.neg (self_shift_eq hs0 ht0 ht' (self_plain_trace_eq hu hharm hF hs ht a))

end HarmonicMap
