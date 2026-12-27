import Conjectures.GaussianBeal.QuarticEleven.Part000
import Conjectures.GaussianBeal.QuarticEleven.Part001
import Conjectures.GaussianBeal.QuarticEleven.Part002
import Conjectures.GaussianBeal.QuarticEleven.Part003
import Conjectures.GaussianBeal.QuarticEleven.Part004
import Conjectures.GaussianBeal.QuarticEleven.Part005
import Conjectures.GaussianBeal.QuarticEleven.Part006
import Conjectures.GaussianBeal.QuarticEleven.Part007
import Conjectures.GaussianBeal.QuarticEleven.Part008
import Conjectures.GaussianBeal.QuarticEleven.Part009
import Conjectures.GaussianBeal.QuarticEleven.Part010
import Conjectures.GaussianBeal.QuarticEleven.Part011
import Conjectures.GaussianBeal.QuarticEleven.Part012
import Conjectures.GaussianBeal.QuarticEleven.Part013
import Conjectures.GaussianBeal.QuarticEleven.Part014
import Conjectures.GaussianBeal.QuarticEleven.Part015
import Conjectures.GaussianBeal.QuarticEleven.Part016
import Conjectures.GaussianBeal.QuarticEleven.Part017
import Conjectures.GaussianBeal.QuarticEleven.Part018
import Conjectures.GaussianBeal.QuarticEleven.Part019
import Conjectures.GaussianBeal.QuarticEleven.Part020
import Conjectures.GaussianBeal.QuarticEleven.Part021
import Conjectures.GaussianBeal.QuarticEleven.Part022
import Conjectures.GaussianBeal.QuarticEleven.Part023
import Conjectures.GaussianBeal.QuarticEleven.Part024
import Conjectures.GaussianBeal.QuarticEleven.Part025
import Conjectures.GaussianBeal.QuarticEleven.Part026
import Conjectures.GaussianBeal.QuarticEleven.Part027
import Conjectures.GaussianBeal.QuarticEleven.Part028
import Conjectures.GaussianBeal.QuarticEleven.Part029
import Conjectures.GaussianBeal.QuarticEleven.Part030
import Conjectures.GaussianBeal.QuarticEleven.Part031
import Conjectures.GaussianBeal.QuarticEleven.Part032
import Conjectures.GaussianBeal.QuarticEleven.Part033
import Conjectures.GaussianBeal.QuarticEleven.Part034
import Conjectures.GaussianBeal.QuarticEleven.Part035
import Conjectures.GaussianBeal.QuarticEleven.Part036
import Conjectures.GaussianBeal.QuarticEleven.Part037
import Conjectures.GaussianBeal.QuarticEleven.Part038
import Conjectures.GaussianBeal.QuarticEleven.Part039
import Conjectures.GaussianBeal.QuarticEleven.Part040
import Conjectures.GaussianBeal.QuarticEleven.Part041
import Conjectures.GaussianBeal.QuarticEleven.Part042
import Conjectures.GaussianBeal.QuarticEleven.Part043
import Conjectures.GaussianBeal.QuarticEleven.Part044
import Conjectures.GaussianBeal.QuarticEleven.Part045
import Conjectures.GaussianBeal.QuarticEleven.Part046
import Conjectures.GaussianBeal.QuarticEleven.Part047
import Conjectures.GaussianBeal.QuarticEleven.Part048
import Conjectures.GaussianBeal.QuarticEleven.Part049
import Conjectures.GaussianBeal.QuarticEleven.Part050
import Conjectures.GaussianBeal.QuarticEleven.Part051
import Conjectures.GaussianBeal.QuarticEleven.Part052
import Conjectures.GaussianBeal.QuarticEleven.Part053
import Conjectures.GaussianBeal.QuarticEleven.Part054
import Conjectures.GaussianBeal.QuarticEleven.Part055
import Conjectures.GaussianBeal.QuarticEleven.Part056
import Conjectures.GaussianBeal.QuarticEleven.Part057
import Conjectures.GaussianBeal.QuarticEleven.Part058
import Conjectures.GaussianBeal.QuarticEleven.Part059
import Conjectures.GaussianBeal.QuarticEleven.Part060
import Conjectures.GaussianBeal.QuarticEleven.Part061
import Conjectures.GaussianBeal.QuarticEleven.Part062
import Conjectures.GaussianBeal.QuarticEleven.Part063

namespace GQ11.Rows

set_option maxRecDepth 65000 in
set_option maxHeartbeats 8000000 in
theorem spanAll : Span 0 832 :=
  (join 0 412 832 (join 0 215 412 (join 0 110 215 (join 0 49 110 (join 0 33 49 (join 0 20 33 block0 block1) (join 33 40 49 block2 block3)) (join 49 74 110 (join 49 60 74 block4 block5) (join 74 95 110 block6 block7))) (join 110 166 215 (join 110 136 166 (join 110 120 136 block8 block9) (join 136 156 166 block10 block11)) (join 166 182 215 (join 166 176 182 block12 block13) (join 182 194 215 block14 block15)))) (join 215 313 412 (join 215 258 313 (join 215 234 258 (join 215 228 234 block16 block17) (join 234 242 258 block18 block19)) (join 258 290 313 (join 258 274 290 block20 block21) (join 290 301 313 block22 block23))) (join 313 359 412 (join 313 339 359 (join 313 328 339 block24 block25) (join 339 351 359 block26 block27)) (join 359 376 412 (join 359 367 376 block28 block29) (join 376 395 412 block30 block31))))) (join 412 631 832 (join 412 521 631 (join 412 447 521 (join 412 426 447 (join 412 419 426 block32 block33) (join 426 436 447 block34 block35)) (join 447 483 521 (join 447 462 483 block36 block37) (join 483 501 521 block38 block39))) (join 521 571 631 (join 521 540 571 (join 521 532 540 block40 block41) (join 540 550 571 block42 block43)) (join 571 597 631 (join 571 586 597 block44 block45) (join 597 613 631 block46 block47)))) (join 631 735 832 (join 631 687 735 (join 631 664 687 (join 631 647 664 block48 block49) (join 664 679 687 block50 block51)) (join 687 708 735 (join 687 697 708 block52 block53) (join 708 726 735 block54 block55))) (join 735 782 832 (join 735 763 782 (join 735 745 763 block56 block57) (join 763 768 782 block58 block59)) (join 782 807 832 (join 782 797 807 block60 block61) (join 807 823 832 block62 block63))))))

theorem exclude (c : G) (f : Form) (p q : G) (h0 : 2 ≤ N c) (h1 : N c ≤ 1024)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (hc : Canon f) (h : Hit c f p q) : False := by
  obtain ⟨i,hl,hm⟩ := Candidates.complete c f p q h0 h1 hr hi hc h
  have hc' : Candidates.count = 832 := by decide +kernel
  rw [hc'] at hl
  exact spanAll i (Nat.zero_le i) hl c f p q hm h

end GQ11.Rows
