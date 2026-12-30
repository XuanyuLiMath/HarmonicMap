module

public import HarmonicMap.SixSphere.SelfRotationSNThree
public import HarmonicMap.SixSphere.SelfG18Adjacent
public import HarmonicMap.SixSphere.SelfG18Normalize
public import HarmonicMap.SixSphere.SelfG18DiagonalFrame
public import HarmonicMap.SixSphere.SelfG18EMOdd
public import HarmonicMap.SixSphere.SelfG18Target
public import HarmonicMap.Defs.SixSphereComparison
import HarmonicMap.SixSphere.SelfG15QFour

/-!
# Degree two in the refined localized inequality

III.1.26, `main.tex` lines 10158–10240. Transfer the two signed
pairings to the chosen target frame and normalize the mixed gains.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "μ" => sphereMeasure 𝔼

local notation "𝓛" => Lp ℝ 2 μ

private theorem coefficient_lower {θ X H q : ℝ} (hX : X ≤ 1.754) (hq : 0 ≤ q) (hθq : 0 ≤ θ * q) :
    let G : ℝ := 0.672741
    let a : ℝ := 0.57
    let L₀ := 0.4 * a ^ 2
    let JStar := 18 * 0.4 * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * 0.3 - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * θ
    (7.028 - 10 * H + 6.08 * θ) * q ≤ QC * q := by
  intro G a L₀ JStar D' QC
  unfold QC D' JStar L₀ G a
  linarith only [hq, hθq, mul_le_mul_of_nonneg_right hX hq]

private theorem divide_pair {x y z k t : ℝ} (h : x = y + k * z) :
    x / t = y / t + k * (z / t) := by rw [h, add_div, mul_div_assoc]

private theorem rotation_factor (n t : ℝ) :
    (4 * ((2 : ℕ) : ℝ) + 14) * n / (18 * t) = 22 / 18 * (n / t) := by
  push_cast
  ring

/-- The two angular coefficients with the savings from (EM2) and the mixed mean. -/
theorem self_g_eighteen_degree_two {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (h₆ : 0.563 ≤ x 5) (hX : x 0 ≤ 1.754) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hz : (sixHarmonics u x).z ≤ 0.388)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hm : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ))
    (hv₀ : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    {H : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572 - 0.096 * (0.388 - (sixHarmonics u x).z)) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let G : ℝ := 0.672741
    let a : ℝ := 0.57
    let L₀ := 0.4 * a ^ 2
    let JStar := 18 * 0.4 * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * 0.3 - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let B := Real.sqrt (v / 0.059)
    let O := fun i => (2 : ℝ)⁻¹ • (P 2 i - S (P 2 i))
    let Mmix := ∑ i, ‖O i‖ ^ 2
    let Vmix := 9 / 2 * ∑ a, ∑ i, x i * ‖dirStep 6 1 (e i) (O a)‖ ^ 2
    (0.55 + 2.41 * x (Fin.last 6)) * (D.q 2 - Mmix / D.t) +
      (4.41 - 2.19 * B + 2.84 * x (Fin.last 6)) * (Mmix / D.t) -
      (0.200 * Mmix + 1.2 * G * Vmix) / D.t ≤
      (QC + 0.061047 * (4 / 11) * (1 - D.θ) - 0.416) * D.q 2 +
      0.30 * (13 / 44) * ((sphericalEigenvalue 6 2 - 24) * M 2) + (12 * H + 5.1) * D.q 4 +
      ((0.18 * (cDegree 2 - 22) - 21.182886) * D.N 2 +
        (9 / 22) * 0.30 * (cDegree 2 - 22) * N 2 - 0.893 * B * F 2) := by
  intro y r ζ D M N w A b P N' F G a L₀ JStar D' QC v B O Mmix Vmix
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hq : 0 ≤ D.q 2 := div_nonneg (degreeMass_nonneg u 2) ht0.le
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  obtain ⟨hw, hw₇, hw', hA, -⟩ := self_rotation_norm hsum hF.antitone (hx _)
    (hl.trans (by norm_num)) (le_trans (by norm_num) h₆) (hX.trans (by norm_num))
  obtain ⟨-, hb, hb₇, -, hb', -⟩ := self_rotation_array w hw hw₇
  have had := self_g_eighteen_adjacent e hS h₀ hm hx hF.antitone hsum hX h₆ hl hd hv₀ hv
    (p := P 2) (q := P 4) (fun _ => harmonicProj_mem _ _ _) (fun _ => harmonicProj_mem _ _ _)
    hb hb' hb₇ hH hH' hz (self_rotation_edge_bound hsum (hl.trans (by norm_num))
      (hv.trans (by norm_num)) hw hw₇ hw' hA)
  have hmass (j : ℕ) (hj : j ≠ 1) : (∑ i, ‖P j i‖ ^ 2) = D.t * D.q j := by
    rw [show D.q j = degreeMass u j / D.t from ite_eq_right hj, mul_div_cancel₀ _ ht0.ne']
    exact self_rotation_mass hu f j
  let κ : ℝ := 12 * (9 / 22) * 0.30 / (2.16 + 21.182886)
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) (fun i => 1 - (x i + κ * r i))
  have hQ : (∑ i, ⟪Q (P 2 i), P 4 i⟫) / D.t = D.N 2 + κ * N 2 := by
    exact divide_pair ((self_g_eighteen_target_pair hu f 2 4 Q).trans
      (self_g_fifteen_q_four_pair hF hs r κ).symm)
  let W := fun c : Fin 7 → ℝ => 9 / 2 * ∑ a, ∑ i, c i * ‖dirStep 6 1 (e i) (P 2 a)‖ ^ 2
  have hm₂ : (4 / 11 * W (fun i => -r i)) / D.t = M 2 := by
    have h := self_g_eighteen_diagonal_frame hu e f hsum
    simp only [real_inner_self_eq_norm_sq] at h
    exact congrArg (· / D.t) h.symm
  have hW : W x = D.θ * (D.t * D.q 2) := self_g_eighteen_weight hu hF hs ht f
  have hθq : 0 ≤ D.θ * D.q 2 := by
    have hp : 0 ≤ W x := mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _))
    rw [hW, mul_left_comm] at hp
    exact nonneg_of_mul_nonneg_right hp ht0
  have hqc : (7.028 - 10 * H + 6.08 * D.θ) * D.q 2 ≤ QC * D.q 2 :=
    coefficient_lower hX hq hθq
  have hf : F 2 = 22 / 18 * (|N' 2| / D.t) := rotation_factor _ _
  rw [hf, show cDegree 2 = 10 by norm_num [cDegree],
    show sphericalEigenvalue 6 2 = 14 by norm_num [sphericalEigenvalue]]
  exact self_g_eighteen_normalize ht0 (hmass 2 (by decide)) (hmass 4 (by decide))
    hW hQ hm₂ hqc had

end HarmonicMap
