import Conjectures.GaussianBeal.QuarticSevenHigh.Zero

namespace GQ7H.AtZero

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass0 : pass base0 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass1 : pass base1 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass2 : pass base2 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass3 : pass base3 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass4 : pass base4 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass6 : pass base6 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass7 : pass base7 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass8 : pass base8 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass9 : pass base9 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass10 : pass base10 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass12 : pass base12 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass13 : pass base13 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass14 : pass base14 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass15 : pass base15 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass17 : pass base17 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass18 : pass base18 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem pass19 : pass base19 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem exclude (c : G) (f : Form) (p q : G) (h0 : 2 ≤ N c) (h1 : N c ≤ 93000)
    (hLo : 31238 < N c) (_hpar : 2 ∣ N c → N c ≤ 47000 ∧ ¬4 ∣ N c)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (ha : f.a = 0)
    (hb : Reg f.b) (_hd : Rep f.d (2*f.b)) (h : Hit c f p q) : False := by
  have hlist : bases.all pass = true := by
    simp only [bases, List.all_cons, List.all_nil, Bool.and_true,
      pass0, pass1, pass2, pass3, pass4, pass6, pass7, pass8, pass9, pass10, pass12, pass13, pass14, pass15, pass17, pass18, pass19]
  exact exclude_with (List.all_eq_true.mp hlist) c f p q h0 h1 hLo hr hi ha hb h

end GQ7H.AtZero
