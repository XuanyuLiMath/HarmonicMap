module

public import HarmonicMap.Defs.SelfOS
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein estimates for the skew and symmetric potentials

III.5F.1–2 of `main.tex`. For (ON) use the whole radius
interval. The two tests for (5F.4) meet at one third.
-/

public section

namespace HarmonicMap

/-- Lower bound on the skew potential in (ON). -/
theorem self_on {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1.39 ≤ selfONPotential (t) := by
  have h := sub_nonneg.mpr ht'
  apply sub_nonneg.mp
  have he : selfONPotential (t) - (1.39) =
      (419226276330000 * (1 - t) ^ 12 +
        4735535289120000 * t * (1 - t) ^ 11 +
        22524307111079600 * t ^ 2 * (1 - t) ^ 10 +
        58966086877772600 * t ^ 3 * (1 - t) ^ 9 +
        91902353668219663 * t ^ 4 * (1 - t) ^ 8 +
        85001678119449704 * t ^ 5 * (1 - t) ^ 7 +
        44497166815061420 * t ^ 6 * (1 - t) ^ 6 +
        19174743800441264 * t ^ 7 * (1 - t) ^ 5 +
        24320409361275982 * t ^ 8 * (1 - t) ^ 4 +
        27582510387696376 * t ^ 9 * (1 - t) ^ 3 +
        14864717881276480 * t ^ 10 * (1 - t) ^ 2 +
        3068022788821936 * t ^ 11 * (1 - t) +
        652282352008 * t ^ 12) / 89600000000000 := by
    unfold selfONPotential selfONZ selfONZ' selfONEta selfONB selfONV
      selfOSB selfOSNu
    ring
  rw [he]
  positivity

private theorem os_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    -2.33 ≤ selfOSPotential (t / 3) := by
  have h := sub_nonneg.mpr ht'
  apply sub_nonneg.mp
  have he : selfOSPotential (t / 3) - (-2.33) =
      (12061522256076990000 * (1 - t) ^ 12 +
        115275493968693480000 * t * (1 - t) ^ 11 +
        492072925488879940200 * t ^ 2 * (1 - t) ^ 10 +
        1233423652460248602000 * t ^ 3 * (1 - t) ^ 9 +
        2005474936800062106909 * t ^ 4 * (1 - t) ^ 8 +
        2201133033255782887272 * t ^ 5 * (1 - t) ^ 7 +
        1639494228998788603164 * t ^ 6 * (1 - t) ^ 6 +
        806212988410498371576 * t ^ 7 * (1 - t) ^ 5 +
        241580036384137139706 * t ^ 8 * (1 - t) ^ 4 +
        35257781765637694728 * t ^ 9 * (1 - t) ^ 3 +
        566817980950285536 * t ^ 10 * (1 - t) ^ 2 +
        73345915650035184 * t ^ 11 * (1 - t) +
        125827867545053144 * t ^ 12) / 2267481600000000000 := by
    unfold selfOSPotential selfOSU selfOSU' selfOSPhi selfOSM selfOSCB selfOSCV
      selfOSB selfOSNu
    ring
  rw [he]
  positivity

private theorem os_right {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    -2.28 ≤ selfOSPotential ((1 + 2 * t) / 3) := by
  have h := sub_nonneg.mpr ht'
  apply sub_nonneg.mp
  have he : selfOSPotential ((1 + 2 * t) / 3) - (-2.28) =
      (1556723443131643 * (1 - t) ^ 12 +
        377827805040230352 * t * (1 - t) ^ 11 +
        8085688191582548442 * t ^ 2 * (1 - t) ^ 10 +
        54477335339126693712 * t ^ 3 * (1 - t) ^ 9 +
        187910115135625882701 * t ^ 4 * (1 - t) ^ 8 +
        391396524149422064160 * t ^ 5 * (1 - t) ^ 7 +
        529524712157440571820 * t ^ 6 * (1 - t) ^ 6 +
        480419098751458257696 * t ^ 7 * (1 - t) ^ 5 +
        294555789576472924629 * t ^ 8 * (1 - t) ^ 4 +
        120950908873944434064 * t ^ 9 * (1 - t) ^ 3 +
        32717783721904866810 * t ^ 10 * (1 - t) ^ 2 +
        5787468825868317456 * t ^ 11 * (1 - t) +
        613518202062595683 * t ^ 12) / 283435200000000000 := by
    unfold selfOSPotential selfOSU selfOSU' selfOSPhi selfOSM selfOSCB selfOSCV
      selfOSB selfOSNu
    ring
  rw [he]
  positivity

/-- The pointwise part of (5F.4). -/
theorem self_os_lower {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    -2.44 < selfOSPotential r := by
  rcases le_total r (1 / 3) with h | h
  · have h₀ := os_left (show 0 ≤ 3 * r by positivity) (by linarith)
    rw [show 3 * r / 3 = r by ring] at h₀
    linarith only [h₀]
  · have h₁ := os_right (show 0 ≤ (3 * r - 1) / 2 by linarith) (by linarith)
    rw [show (1 + 2 * ((3 * r - 1) / 2)) / 3 = r by ring] at h₁
    linarith only [h₁]

end HarmonicMap
