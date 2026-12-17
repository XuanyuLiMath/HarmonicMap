module

public import HarmonicMap.FiveSphere.BoxCheck.Part1
public import HarmonicMap.FiveSphere.BoxCheck.Part2
public import HarmonicMap.FiveSphere.BoxCheck.Part3
public import HarmonicMap.FiveSphere.BoxCheck.Part4

/-!
# The finite box check, evaluated by the kernel

`main.tex` lines 799–822. The 3446 boxes of the subdivision are checked in 109 pieces.
-/

@[expose] public section

namespace HarmonicMap

/-- **The finite evaluation** of `main.tex` lines 799–822: the subdivision rejects every box. -/
theorem FiveBox.clear_root : FiveBox.clear 30 FiveBox.root = true :=
  (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves
  clear_part1 (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves clear_part2 (clear_of_halves (clear_of_halves clear_part3 clear_part4)
  clear_part5)) (clear_of_halves clear_part6 clear_part7)) (clear_of_halves (clear_of_halves
  (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves clear_part8 clear_part9)
  (clear_of_halves clear_part10 (clear_of_halves (clear_of_halves clear_part11 clear_part12)
  clear_part13))) (clear_of_halves clear_part14 clear_part15)) (clear_of_halves (clear_of_halves
  clear_part16 clear_part17) (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves clear_part18 clear_part19) (clear_of_halves clear_part20 clear_part21))
  clear_part22) (clear_of_halves (clear_of_halves (clear_of_halves clear_part23 clear_part24)
  clear_part25) (clear_of_halves (clear_of_halves clear_part26 clear_part27) clear_part28)))
  clear_part29))) clear_part30) (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves (clear_of_halves clear_part31 (clear_of_halves clear_part32 clear_part33))
  clear_part34) clear_part35) (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves clear_part36 clear_part37) clear_part38) (clear_of_halves (clear_of_halves
  (clear_of_halves clear_part39 clear_part40) clear_part41) (clear_of_halves (clear_of_halves
  clear_part42 clear_part43) clear_part44))) clear_part45) (clear_of_halves (clear_of_halves
  clear_part46 (clear_of_halves clear_part47 clear_part48)) clear_part49))) clear_part50)))
  clear_part51) clear_part52)) clear_part53) (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves clear_part54 (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves (clear_of_halves clear_part55 clear_part56) clear_part57) (clear_of_halves
  (clear_of_halves (clear_of_halves clear_part58 clear_part59) (clear_of_halves clear_part60
  clear_part61)) clear_part62)) (clear_of_halves clear_part63 (clear_of_halves (clear_of_halves
  (clear_of_halves clear_part64 clear_part65) clear_part66) clear_part67))) clear_part68))
  (clear_of_halves clear_part69 (clear_of_halves (clear_of_halves (clear_of_halves clear_part70
  clear_part71) clear_part72) clear_part73))) clear_part74) (clear_of_halves (clear_of_halves
  (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves (clear_of_halves clear_part75 clear_part76) (clear_of_halves clear_part77
  clear_part78)) clear_part79) (clear_of_halves (clear_of_halves (clear_of_halves clear_part80
  clear_part81) (clear_of_halves clear_part82 clear_part83)) clear_part84)) (clear_of_halves
  (clear_of_halves (clear_of_halves (clear_of_halves clear_part85 clear_part86) clear_part87)
  clear_part88) clear_part89)) clear_part90) (clear_of_halves (clear_of_halves (clear_of_halves
  (clear_of_halves (clear_of_halves clear_part91 clear_part92) clear_part93) clear_part94)
  clear_part95) clear_part96)) clear_part97) clear_part98)) clear_part99) clear_part100)
  clear_part101) clear_part102) clear_part103)) (clear_of_halves (clear_of_halves clear_part104
  (clear_of_halves (clear_of_halves clear_part105 clear_part106) clear_part107)) clear_part108))
  clear_part109)

end HarmonicMap
