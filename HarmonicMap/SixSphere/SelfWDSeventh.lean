module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0.1, 0.448]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

private theorem wd_seventh_even_0 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDK false r - 0.414 * (selfWDA false r + 0) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1369910742950439453125 * v ^ 9 +
      85719043020812988281250 * u * v ^ 8 +
      636039131867603759765625 * u ^ 2 * v ^ 7 +
      2166764256093023437500000 * u ^ 3 * v ^ 6 +
      4271445627256785820312500 * u ^ 4 * v ^ 5 +
      5289411828717778597500000 * u ^ 5 * v ^ 4 +
      4202274929877945004350000 * u ^ 6 * v ^ 3 +
      2089338909974638469184000 * u ^ 7 * v ^ 2 +
      594006969867491471568000 * u ^ 8 * v +
      73902531806523002984000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 571088308486059054)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_seventh_even_1 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ 1.568 * selfWDA false r - selfWDK false r := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      12249584832763671875000 * v ^ 9 +
      109557520284667968750000 * u * v ^ 8 +
      435725347938193359375000 * u ^ 2 * v ^ 7 +
      1011715398063562500000000 * u ^ 3 * v ^ 6 +
      1511818249930977187500000 * u ^ 4 * v ^ 5 +
      1508167351767018180000000 * u ^ 5 * v ^ 4 +
      1004679814008960238800000 * u ^ 6 * v ^ 3 +
      431101662868766860032000 * u ^ 7 * v ^ 2 +
      108170892720331973664000 * u ^ 8 * v +
      12101956447210922432000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 95181384747676509)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_seventh_even_2 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 8 + 3.26 +
        0 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      14169219095104217529296875 * v ^ 9 +
      126705821934591064453125000 * u * v ^ 8 +
      500961442690302905273437500 * u ^ 2 * v ^ 7 +
      1146913130141574703125000000 * u ^ 3 * v ^ 6 +
      1672659010443516243281250000 * u ^ 4 * v ^ 5 +
      1609144728169903414275000000 * u ^ 5 * v ^ 4 +
      1019913504239074829868000000 * u ^ 6 * v ^ 3 +
      410283907235185110373560000 * u ^ 7 * v ^ 2 +
      94982094226310247379507200 * u ^ 8 * v +
      9637159810619423631683584 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 114217661697211810800)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_seventh_even_3 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 8 + 3.26 +
        0.10 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      11717502477680206298828125 * v ^ 9 +
      104039140726153869628906250 * u * v ^ 8 +
      406496983752934301757812500 * u ^ 2 * v ^ 7 +
      913661200376919523437500000 * u ^ 3 * v ^ 6 +
      1296742423947046521718750000 * u ^ 4 * v ^ 5 +
      1199966515191046482612500000 * u ^ 5 * v ^ 4 +
      720182069391932110036000000 * u ^ 6 * v ^ 3 +
      268432061003929118318120000 * u ^ 7 * v ^ 2 +
      55815884942083694648934400 * u ^ 8 * v +
      4855611889609374398957568 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 95181384747676509000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_seventh_even_4 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDA false r - 0.705 * 0 - 0 -
      0 * (0 - 1.63 * 0) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      32438223457336425781250 * v ^ 9 +
      321951544509887695312500 * u * v ^ 8 +
      1408315086437072753906250 * u ^ 2 * v ^ 7 +
      3568915357224609375000000 * u ^ 3 * v ^ 6 +
      5780916432774111328125000 * u ^ 4 * v ^ 5 +
      6212485242339639375000000 * u ^ 5 * v ^ 4 +
      4432562311062264487500000 * u ^ 6 * v ^ 3 +
      2025974387862755472000000 * u ^ 7 * v ^ 2 +
      538575531277939044000000 * u ^ 8 * v +
      63481053071832122000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 285544154243029527)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_seventh_even_5 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDA false r - 0.705 * 0 - 0 -
      0.10 * (0 - 1.63 * 0) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      32438223457336425781250 * v ^ 9 +
      321951544509887695312500 * u * v ^ 8 +
      1408315086437072753906250 * u ^ 2 * v ^ 7 +
      3568915357224609375000000 * u ^ 3 * v ^ 6 +
      5780916432774111328125000 * u ^ 4 * v ^ 5 +
      6212485242339639375000000 * u ^ 5 * v ^ 4 +
      4432562311062264487500000 * u ^ 6 * v ^ 3 +
      2025974387862755472000000 * u ^ 7 * v ^ 2 +
      538575531277939044000000 * u ^ 8 * v +
      63481053071832122000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 285544154243029527)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.1, 0.448] in even parity. -/
theorem self_wd_seventh_even (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    selfWDTest false r 0 0 8 3.26 0 := by
  refine ⟨wd_seventh_even_0 r hl hr, wd_seventh_even_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_seventh_even_2 r hl hr
    · exact wd_seventh_even_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_seventh_even_4 r hl hr
    · exact wd_seventh_even_5 r hl hr

private theorem wd_seventh_odd_0 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDK true r - 0.414 * (selfWDA true r + 0) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      2689957472229003906250 * v ^ 9 +
      67840730046752929687500 * u * v ^ 8 +
      445464450893239746093750 * u ^ 2 * v ^ 7 +
      1444126627721847656250000 * u ^ 3 * v ^ 6 +
      2770020283262999179687500 * u ^ 4 * v ^ 5 +
      3369442499464683232500000 * u ^ 5 * v ^ 4 +
      2641956612271382215950000 * u ^ 6 * v ^ 3 +
      1299563896396830505008000 * u ^ 7 * v ^ 2 +
      365951370725621510916000 * u ^ 8 * v +
      45108920995357333108000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 285544154243029527)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_seventh_odd_1 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ 1.568 * selfWDA true r - selfWDK true r := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      15034929174804687500000 * v ^ 9 +
      144370654166015625000000 * u * v ^ 8 +
      614241711628945312500000 * u ^ 2 * v ^ 7 +
      1520930104605187500000000 * u ^ 3 * v ^ 6 +
      2417027210509655625000000 * u ^ 4 * v ^ 5 +
      2558224433797807320000000 * u ^ 5 * v ^ 4 +
      1804605271177312951200000 * u ^ 6 * v ^ 3 +
      818752218810201101568000 * u ^ 7 * v ^ 2 +
      216989823714805129536000 * u ^ 8 * v +
      25621534826312159168000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 95181384747676509)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_seventh_odd_2 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 8 + 32.6 +
        0 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      3557283924205780029296875 * v ^ 9 +
      31879167502886352539062500 * u * v ^ 8 +
      126250795917480578613281250 * u ^ 2 * v ^ 7 +
      288940163625186597656250000 * u ^ 3 * v ^ 6 +
      419672773533361348359375000 * u ^ 4 * v ^ 5 +
      399702436932022993931250000 * u ^ 5 * v ^ 4 +
      248525039539906163714250000 * u ^ 6 * v ^ 3 +
      96695835881992458688110000 * u ^ 7 * v ^ 2 +
      21165315864087604126963200 * u ^ 8 * v +
      1953484051775827227003904 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 28554415424302952700)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_seventh_odd_3 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 8 + 32.6 +
        0.10 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      5888385036022186279296875 * v ^ 9 +
      52447796497266998291015625 * u * v ^ 8 +
      205652428748112011718750000 * u ^ 2 * v ^ 7 +
      463594109477008792968750000 * u ^ 3 * v ^ 6 +
      658663413986587643437500000 * u ^ 4 * v ^ 5 +
      607850136622829659631250000 * u ^ 5 * v ^ 4 +
      361259605492391998894500000 * u ^ 6 * v ^ 3 +
      131548663964705012501940000 * u ^ 7 * v ^ 2 +
      25986638934321724684492800 * u ^ 8 * v +
      2009610870693501899580416 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 47590692373838254500)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_seventh_odd_4 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDA true r - 0.705 * 0 - 0 -
      0 * (0 - 1.63 * 0) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      41416590118408203125000 * v ^ 9 +
      434101120056152343750000 * u * v ^ 8 +
      1982833263240966796875000 * u ^ 2 * v ^ 7 +
      5205300642580078125000000 * u ^ 3 * v ^ 6 +
      8683797153199277343750000 * u ^ 4 * v ^ 5 +
      9570290988611876250000000 * u ^ 5 * v ^ 4 +
      6980738670540139575000000 * u ^ 6 * v ^ 3 +
      3254610531046303128000000 * u ^ 7 * v ^ 2 +
      881213901100551906000000 * u ^ 8 * v +
      105696295904933978000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 285544154243029527)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_seventh_odd_5 (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    0 ≤ selfWDA true r - 0.705 * 0 - 0 -
      0.10 * (0 - 1.63 * 0) := by
  let u := r - 0.1
  let v := 0.448 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      41416590118408203125000 * v ^ 9 +
      434101120056152343750000 * u * v ^ 8 +
      1982833263240966796875000 * u ^ 2 * v ^ 7 +
      5205300642580078125000000 * u ^ 3 * v ^ 6 +
      8683797153199277343750000 * u ^ 4 * v ^ 5 +
      9570290988611876250000000 * u ^ 5 * v ^ 4 +
      6980738670540139575000000 * u ^ 6 * v ^ 3 +
      3254610531046303128000000 * u ^ 7 * v ^ 2 +
      881213901100551906000000 * u ^ 8 * v +
      105696295904933978000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 285544154243029527)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.1, 0.448] in odd parity. -/
theorem self_wd_seventh_odd (r : ℝ) (hl : 0.1 ≤ r) (hr : r ≤ 0.448) :
    selfWDTest true r 0 0 8 32.6 0 := by
  refine ⟨wd_seventh_odd_0 r hl hr, wd_seventh_odd_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_seventh_odd_2 r hl hr
    · exact wd_seventh_odd_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_seventh_odd_4 r hl hr
    · exact wd_seventh_odd_5 r hl hr

end HarmonicMap
