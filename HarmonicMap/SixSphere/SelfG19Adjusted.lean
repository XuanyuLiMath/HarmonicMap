module

public import HarmonicMap.SixSphere.SelfZFM
public import HarmonicMap.SixSphere.SelfZTrace
public import HarmonicMap.SixSphere.SelfZShift
public import HarmonicMap.SixSphere.SelfG19GC

/-!
# Second localized comparison

III.1.27, `main.tex` lines 10253–10307. Use the improved first-six
ratio for the odd rotation term and retain the localized gain.
-/

open MeasureTheory Metric Finset
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The localized version of (GC), with both the mean and linear variations. -/
theorem self_g_nineteen_adjusted {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (hz' : (sixHarmonics u x).z ≤ 0.388)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    (hlin : IsLinearBound u 6 61.5)
    (p₀ : Fin 7 → ℝ)
    (hc : ∀ i : Fin 6, p₀ i.castSucc =
      -(3 * 0.30 / (110 * 0.40 * (2.25 * 0.43 * (251 / 171)))) *
        (x i.castSucc - (7 - x (Fin.last 6)) / 6) / x i.castSucc) :
    let U : TestCoeffs := ⟨6, 0.57, 0.43, 1.82, 1, 251 / 171, p₀⟩
    let Df : ℝ := 61.5
    let c : ℝ := 1.82
    let a := U.a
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
    let b := U.b
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂μ
    let p := 13.5 - 4 * D.t
    let d₀ := 13.5 * D.s / p
    let MR := 2 * c * (37.5 * d₀ * D.B - 31.25 * a * √D.s * j)
      - c ^ 2 * (6.25 * (D.B + 5 * Y - 225 * D.B ^ 2 / p))
    let w := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
      (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let W := corrMap u e U
    let S := ∑ i, x i * U.p i
    let R := 13.5 * (1 + U.kZ) / 7
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - v⟫ : ℝ)).adjoint (1 : ℝ)
    let w' := w + ((73.5 : ℝ) • W.adjoint v + (3.5 + 15.75 * U.kZ) • Z)
    let FM := ‖w'‖ ^ 2 / (7 * Df * D.t)
    let MZ := 2 * c * (37.5 * R * D.s * S * D.B / p -
      31.25 * √D.s * ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
    let Yᵢ := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let Gᵢ := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Bᵢ := fun i => a * (5.5 + 5 * Yᵢ i) + U.ρ * Gᵢ i
    let Qᵢ := fun i => 5.5 + 5 * Yᵢ i + 2.25 * U.kZ ^ 2 * Gᵢ i
    let I := (4.5 * U.kZ - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ)
    let ZA := 2 * (R * d₀ * S - ∑ i, x i * U.p i * Bᵢ i) -
      (∑ i, x i * U.p i ^ 2 * Qᵢ i) - I + R ^ 2 * D.s * S ^ 2 / p
    let P := fun A : 𝔼 →L[ℝ] 𝔼 => ∫ ξ, (‖A ξ‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2) ∂μ
    let ZP := P (a • V + W) - P (a • V)
    let gain := MR / (D.s * D.t) + FM + MZ / (D.s * D.t) + (ZA + 26.25 * ZP) / D.t
    let y := (7 - x (Fin.last 6)) / 6
    let r₆ := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r₆ i) * ⟪ξ, e i⟫ ^ 2
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let w₆ := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w₆ i h ^ 2
    let b₆ := fun i h => w₆ i h / Real.sqrt A
    let P₆ := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b₆ i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P₆ j i)), P₆ (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let ρ : ℝ := 2.25 * 0.43 * (251 / 171)
    let G₆ := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Z₆ := -(2 * 0.40 * ρ) / D.t * (∑ i : Fin 6, x i.castSucc * p₀ i.castSucc * G₆ i.castSucc)
    let v₆ := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let V₆ := 0.893 * (7 * |N' 0| / (9 * D.t) +
      Real.sqrt (v₆ / 0.059) * (∑' i, F (2 * i + 2))) +
      0.0675 * (1 - 2.51 * v₆) * v₆ + 0.032 * D.eStar
    let H := 0.4 * B + 0.36 * spread x / 18
    let G₀ := 0.36 + 0.4 * T
    let rₑ := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4)
    let J := fun j => 0.3 * (sphericalEigenvalue 6 j - 6) * D.q j
      + (13 / 44 * 0.44 * (sphericalEigenvalue 6 j - 24) - 0.4 * sphericalEigenvalue 6 j
        - 2.1) * D.M j + 9 / 22 * 0.44 * (cDegree j - 22) * D.N j
    let K := fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * M j) +
      9 / 22 * ((cDegree j - 22) * N j)
    0.4 * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - 0.4 * F₁) * D.m +
      H * (rₑ - 10 * D.q 2 - 24 * D.eStar) + (H - 0.5166) * D.rOdd +
      G₀ * D.deltaPhi + 0.4 * (C + gain) + (∑' i, J (2 * i)) + 0.30 * (∑' i, K (2 * i)) +
      0.30 * (13 / 11 * (v₆ / D.z)) +
      ((0.0515 + 0.43 * (1 - 2.51 * v₆ - 0.8518)) * v₆ + 0.0185 * x (Fin.last 6)) / D.z ≤
      0.66 + Z₆ + V₆ := by
  intro U Df c a D r h₀ b₂ T L g F₀ F₁ B C b V v Y j p d₀ MR w W S R Z w' FM MZ Yᵢ Gᵢ Bᵢ Qᵢ I
    ZA P ZP gain y r₆ ζ M N w₆ A b₆ P₆ N' F ρ G₆ Z₆ v₆ V₆ H G₀ rₑ J K
  have hDf : 0 < Df := by norm_num [Df]
  have hb : U.b = 1 - U.a := by norm_num [U]
  have hk : 2.25 * (U.a * U.kZ + U.b) = 5 * U.a := by norm_num [U]
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hp : 0 < p := by
    change 0 < 13.5 - 4 * (linkEnergy u - 6)
    linarith
  let H₀ := reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => (a • V) ξ) (b • V)
  have hgain : gain ≤ (H₀ - 13.5 ^ 2 * D.s / p) / D.t :=
    self_z_shift (H := H₀) (B := D.B) (Z := ‖w'‖ ^ 2) (Y := Y) (j := j)
      (a := a) (c := c) (r := R) (S := S) (I := I) (P := ZP)
      (J := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ)
      (L := ∑ i, x i * U.p i * Bᵢ i) (Q := ∑ i, x i * U.p i ^ 2 * Qᵢ i) hs ht0 hp hDf
      (self_z_trace_change hu.toIsSmoothLink hu.harmonic hF hs hA U hk)
      (self_z_mean_linear hu hF hs ht' hDf hlin U hb c)
  have he : F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi + C =
      -((H₀ - 13.5 ^ 2 * D.s / p) / D.t) := by
    dsimp only [H₀, b]
    rw [hb]
    exact self_gd_eq hu.toIsSmoothLink hu.harmonic hF hs ht ht' hz a
  have hgd : F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi
      + (C + gain) ≤ 0 := by
    rw [← add_assoc, he]
    linarith only [hgain]
  exact self_g_nineteen_gc hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' hz' p₀ hc
    (F₀ := F₀) (F₁ := F₁) (B₀ := B) (T := T) (C := C + gain) hgd

end HarmonicMap
