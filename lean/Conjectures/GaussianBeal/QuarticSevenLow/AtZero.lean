import Conjectures.GaussianBeal.QuarticSevenLow.AtZero0
import Conjectures.GaussianBeal.QuarticSevenLow.AtZero1
import Conjectures.GaussianBeal.QuarticSevenLow.AtZero2
import Conjectures.GaussianBeal.QuarticSevenLow.AtZero3
import Conjectures.GaussianBeal.QuarticSevenLow.AtZero4
import Conjectures.GaussianBeal.QuarticSevenLow.AtZero5
import Conjectures.GaussianBeal.QuarticSevenLow.AtZero6

namespace GQ7L.AtZero

theorem exclude (c : G) (f : Form) (p q : G) (h0 : 2 ≤ N c) (h1 : N c ≤ 31238)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (ha : f.a = 0)
    (hb : Reg f.b) (_hd : Rep f.d (2*f.b)) (h : Hit c f p q) : False := by
  have hlist : bases.all pass = true := by
    simp only [bases, List.all_cons, List.all_nil, Bool.and_true,
      pass0, pass1, pass2, pass3, pass4, pass6, pass7, pass8, pass9, pass12, pass13, pass14, pass15, pass17, pass18]
  exact exclude_with (List.all_eq_true.mp hlist) c f p q h0 h1 hr hi ha hb h

end GQ7L.AtZero
