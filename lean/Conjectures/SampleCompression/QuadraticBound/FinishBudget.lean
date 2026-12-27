import Conjectures.SampleCompression.QuadraticBound.RecordCount
import Conjectures.SampleCompression.QuadraticBound.Reduction

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Finish

open Real Finset RecordCount

def theta (d L m : ℝ) := d*L/m
def gamma (d L : ℝ) := d^2/L^8
def variance (C d L m : ℝ) := C * L^3 * theta d L m ^ 2

def fee (C d L t N : ℝ) :=
  C * ((d + L^2 * (1 + t^510 + N/t^220)) / t^880 + N*L^2/t^1013)

def bits (C L t : ℝ) := 6*C^2*t^1883*L + 2*C^4*t^1846*L^2

structure Scale (C d L t R m N : ℝ) : Prop where
  constant : 4096 ≤ C
  large : (4*C)^6 ≤ L
  room : 1000*C^4*L^12 ≤ t
  root : d = t^1000
  tpos : 1 ≤ t
  log_le : log d ≤ L
  low : 1 ≤ R
  high : R ≤ C*L
  width : d^2/R^((1:ℝ)/10) ≤ m
  size : 1 ≤ N
  aux : N ≤ C*t^1003

namespace Scale
variable {C d L t R m N : ℝ} (h : Scale C d L t R m N)
include h

lemma c1 : 1 ≤ C := le_trans (by norm_num) h.constant
lemma l1 : 1 ≤ L := (one_le_pow₀ (by linarith only [h.c1] : 1 ≤ 4*C)).trans h.large
lemma d1 : 1 ≤ d := h.root.symm ▸ one_le_pow₀ h.tpos
lemma cp : 0 < C := zero_lt_one.trans_le h.c1
lemma lp : 0 < L := zero_lt_one.trans_le h.l1
lemma tp : 0 < t := zero_lt_one.trans_le h.tpos
lemma dp : 0 < d := zero_lt_one.trans_le h.d1
lemma rp : 0 < R := zero_lt_one.trans_le h.low
lemma mp : 0 < m := (div_pos (pow_pos h.dp _) (rpow_pos_of_pos h.rp _)).trans_le h.width
lemma np : 0 < N := zero_lt_one.trans_le h.size

lemma room_for {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 12) :
    1000 * C^i * L^j ≤ t := by
  have hc := h.cp
  have hl := h.lp
  refine le_trans ?_ h.room
  gcongr
  · exact h.c1
  · exact h.l1

lemma cm : 1000*C ≤ t := by simpa using h.room_for (i := 1) (j := 0) (by decide) (by decide)
lemma lm : 1000*L ≤ t := by simpa using h.room_for (i := 0) (j := 1) (by decide) (by decide)
lemma cm2 : 1000*C^2*L ≤ t := by
  simpa using h.room_for (i := 2) (j := 1) (by decide) (by decide)
lemma t6 : 6 < t := by linarith only [h.cm,h.c1]
lemma td : t ≤ d := by
  rw [h.root]
  exact le_self_pow₀ h.tpos (by decide)

section Counts
variable {A B I : Type*} {n : ℕ} {w : Word A B n}

set_option maxRecDepth 16000 in
theorem early_count (r : Account C d L (t^290) (t^880) m w) :
    skeletons w ≤ 2*C^2*t^710*L := by
  have h0 : 1 ≤ C^2*t^710*L :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.c1) (one_le_pow₀ h.tpos)) h.l1
  have h1 := r.skeleton_cost h.cp.le (pow_pos h.tp _)
  rw [h.root] at h1
  apply le_of_mul_le_mul_right _ (pow_pos h.tp 290)
  linarith only [h1, mul_le_mul_of_nonneg_right h0 (pow_pos h.tp 290).le]

theorem segment_count (r : Account C d L (t^290) (t^880) m w) :
    segments w ≤ 6*t^880 := by
  have h1 : 2*C^2*t^710*L ≤ t^880 := by
    have h2 : 2*C^2*L ≤ t := by linarith only [h.cm2,h.tp]
    calc
      _ = 2*C^2*L * t^710 := by ring
      _ ≤ t * t^710 := mul_le_mul_of_nonneg_right h2 (pow_pos h.tp _).le
      _ = t^711 := by ring
      _ ≤ _ := pow_le_pow_right₀ h.tpos (by decide)
  linarith only [h.early_count r, r.count (pow_pos h.tp _).le, h1,
    (one_le_pow₀ (n := 880) h.tpos)]

set_option maxRecDepth 16000 in
theorem below_cap (r : Account C d L (t^290) (t^880) m w) :
    segments w < d^3 := by
  apply lt_of_le_of_lt (h.segment_count r)
  rw [h.root, ← pow_mul t 1000 3]
  have aux (p q : ℕ) (hpq : p + 1 ≤ q) : 6*t^p < t^q := by
    calc
      6*t^p < t*t^p := mul_lt_mul_of_pos_right h.t6 (pow_pos h.tp p)
      _ = t^(p+1) := (pow_succ' _ _).symm
      _ ≤ t^q := pow_le_pow_right₀ h.tpos hpq
  generalize hp : (880 : ℕ) = p
  generalize hq : (1000*3 : ℕ) = q
  exact aux p q (by omega)

theorem permanent (r : Account C d L (t^290) (t^880) m w) :
    ((∑ j, r.added j : ℕ) : ℝ) ≤ 2*C^2*m :=
  r.permanent h.cp.le h.dp h.lp h.mp.le

theorem histories [Fintype A] [Fintype B] [Fintype I] (hn : 0 < (n : ℝ))
    (ha : 2 * (n : ℝ) * Fintype.card A ≤ exp (C*N*L))
    (hb : (Fintype.card B : ℝ) ≤ exp (C*t^133*N*L))
    (record : I → Word A B n) (inj : Function.Injective record)
    (r : ∀ i, Account C d L (t^290) (t^880) m (record i)) :
    (Fintype.card I : ℝ) ≤ exp (1 + bits C L t) := by
  have hc := h.cp
  have hl := h.lp
  have ht := h.tp
  have hn' := h.np
  apply cardinal hn ha hb record inj
  intro i
  unfold bits
  apply add_le_add
  · calc
      _ ≤ 6*t^880*(C*N*L) :=
        mul_le_mul_of_nonneg_right (h.segment_count (r i)) (by positivity)
      _ ≤ 6*t^880*(C*(C*t^1003)*L) := by gcongr; exact h.aux
      _ = _ := by ring
  · calc
      _ ≤ 2*C^2*t^710*L*(C*t^133*N*L) :=
        mul_le_mul_of_nonneg_right (h.early_count (r i)) (by positivity)
      _ ≤ 2*C^2*t^710*L*(C*t^133*(C*t^1003)*L) := by gcongr; exact h.aux
      _ = _ := by ring

end Counts

lemma tenth : (R ^ ((1:ℝ)/10)) ^ 10 = R := by
  rw [← rpow_mul_natCast h.rp.le]
  norm_num

lemma tenth_square : 4*C*(R ^ ((1:ℝ)/10)) ^ 2 ≤ L := by
  have hc := h.cp
  have hl := h.lp
  apply (pow_le_pow_iff_left₀ (by positivity) hl.le (by decide : 5 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, show (2:ℕ)*5 = 10 from rfl, h.tenth]
  calc
    _ ≤ (4*C)^5*(C*L) := mul_le_mul_of_nonneg_left h.high (by positivity)
    _ ≤ (4*C)^6 * L := by
      have e := mul_le_mul_of_nonneg_left (by linarith : C ≤ 4*C)
        (show 0 ≤ (4*C)^5*L by positivity)
      linarith only [e]
    _ ≤ L * L := mul_le_mul_of_nonneg_right h.large hl.le
    _ ≤ L^5 := by rw [← sq]; exact pow_le_pow_right₀ h.l1 (by decide)

lemma theta_sq : 4*C*d^2*(theta d L m)^2 ≤ L^3 := by
  have hc := h.cp
  have hl := h.lp
  have hd := h.dp
  have hm := h.mp
  have hr := h.rp
  have h1 : d^2/m ≤ R^((1:ℝ)/10) := by
    rw [div_le_iff₀ hm, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp h.width
  calc
    _ = 4*C*(d^2/m)^2 * L^2 := by unfold theta; ring
    _ ≤ 4*C*(R^((1:ℝ)/10))^2 * L^2 := by gcongr
    _ ≤ L * L^2 := mul_le_mul_of_nonneg_right h.tenth_square (sq_nonneg _)
    _ = _ := by ring

lemma scaled_variance : gamma d L ^ 2 * variance C d L m ≤ d^2/(4*L^10) := by
  have hl := h.lp
  unfold gamma variance
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h.theta_sq (sq_nonneg d)]

lemma jump : gamma d L * (C * (1/d^20) * L * theta d L m) ≤ 1 := by
  have hd := h.dp
  have hl := h.lp
  have hm := h.mp
  have hc := h.cp
  have ll : L ≤ d := (by linarith only [h.lm,h.lp] : L ≤ t).trans h.td
  have cc : C ≤ d := (by linarith only [h.cm,h.cp] : C ≤ t).trans h.td
  have sm : 1 ≤ m := by
    have hw : R^((1:ℝ)/10) ≤ R := rpow_le_self_of_one_le h.low (by norm_num)
    have hg : R ≤ d^2 := h.high.trans ((mul_le_mul cc ll hl.le hd.le).trans_eq (sq d).symm)
    exact le_trans ((one_le_div (rpow_pos_of_pos h.rp _)).mpr (hw.trans hg)) h.width
  unfold gamma theta
  field_simp
  calc
    C ≤ d := cc
    _ ≤ d^17 := le_self_pow₀ h.d1 (by decide)
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 6) h.l1) sm)
        (pow_pos hd 17).le
      linarith only [hx]

lemma history_slack : 1 + bits C L t + 3*log d ≤ d^2/(4*L^10) := by
  have hl := h.lp
  have ht := h.tp
  have hd := h.dp
  have room (i j k : ℕ) (hi : i ≤ 4) (hj : j ≤ 12) (hk : k + 1 ≤ 2000) :
      1000 * C^i * L^j * t^k ≤ d^2 := by
    rw [h.root, ← pow_mul]
    apply (mul_le_mul_of_nonneg_right (h.room_for hi hj) (pow_pos ht k).le).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.tpos hk
  have h0 := room 0 10 0 (by decide) (by decide) (by decide)
  have h1 := room 2 11 1883 (by decide) (by decide) (by decide)
  have h2 := room 4 12 1846 (by decide) (by decide) (by decide)
  have h3 := room 0 11 0 (by decide) (by decide) (by decide)
  rw [le_div_iff₀ (by positivity)]
  unfold bits
  linarith only [h0,h1,h2,h3,sq_nonneg d,
    mul_le_mul_of_nonneg_right h.log_le (pow_pos hl 10).le]

theorem uniform_cost {q : ℝ} (hq : q ≤ exp (1 + bits C L t)) :
    q * exp (gamma d L ^ 2 * variance C d L m - gamma d L * (1/L^2)) ≤ 1/d^3 := by
  have hl := h.lp
  have hd := h.dp
  apply (mul_le_mul_of_nonneg_right hq (exp_pos _).le).trans
  have e : 1/d^3 = exp (-(3*log d)) := by
    rw [exp_neg, show (3:ℝ)*log d = log (d^3) by rw [log_pow]; norm_num,
      exp_log (by positivity), one_div]
  rw [e, ← exp_add, exp_le_exp]
  have g : gamma d L * (1/L^2) = 4 * (d^2/(4*L^10)) := by
    unfold gamma
    field_simp
  linarith only [g,h.scaled_variance,h.history_slack,
    (show 0 ≤ d^2/(4*L^10) by positivity)]

lemma fee_nonneg : 0 ≤ fee C d L t N := by
  have ht := h.tp
  have hc := h.cp
  have hd := h.dp
  have hn := h.np
  unfold fee
  positivity

set_option maxRecDepth 16000 in
theorem total_fee : 6*t^880 * fee C d L t N ≤ 30*C*d := by
  have ht := h.tp
  have hc := h.cp
  have hl := h.lp
  have h0 : L^2 ≤ t := by
    have h0 := h.room_for (i := 0) (j := 2) (by decide) (by decide)
    linarith only [h0,ht]
  have h1 : L^2*t^510 ≤ d := by
    have h510 : 0 < t^510 := pow_pos ht _
    apply (mul_le_mul_of_nonneg_right h0 h510.le).trans
    rw [← pow_succ', h.root]
    exact pow_le_pow_right₀ h.tpos (by decide)
  have h2 : N*L^2 ≤ t^1004 := by
    have h2 : C*L^2 ≤ t := by
      have hh := h.room_for (i := 1) (j := 2) (by decide) (by decide)
      linarith only [hh,ht]
    calc
      _ ≤ C*t^1003*L^2 := mul_le_mul_of_nonneg_right h.aux (sq_nonneg L)
      _ = C*L^2 * t^1003 := by ring
      _ ≤ t * t^1003 := mul_le_mul_of_nonneg_right h2 (pow_pos ht _).le
      _ = _ := by ring
  have h3 : L^2 * (N/t^220) ≤ d := by
    rw [← mul_div_assoc, mul_comm, div_le_iff₀ (by positivity), h.root, ← pow_add]
    exact h2.trans (pow_le_pow_right₀ h.tpos (by decide))
  have h4 : t^880 * (N*L^2/t^1013) ≤ d := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), h.root, ← pow_add]
    refine (mul_le_mul_of_nonneg_left h2 (pow_pos ht _).le).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h.tpos (by decide)
  have he : 6*t^880 * fee C d L t N = 6*C *
      (d + L^2 * (1 + t^510 + N/t^220) + t^880 * (N*L^2/t^1013)) := by
    unfold fee
    field_simp
  rw [he, show 30*C*d = 6*C * (5*d) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [h0,h.td,h1,h3,h4]) (by positivity)

lemma outside : N/d^6 ≤ d := by
  have ht := h.tp
  have hd := h.dp
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ C*t^1003 := h.aux
    _ ≤ t*t^1003 := mul_le_mul_of_nonneg_right (by linarith only [h.cm,ht]) (pow_pos ht _).le
    _ ≤ d*d^6 := by
      rw [← pow_succ', h.root, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ h.tpos (by decide)

lemma exception : (100*C^2*d*L)*(3/d^3) < d := by
  have hd := h.dp
  have ht := h.tp
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have hc : 300*C^2*L < d :=
    (by linarith only [h.cm2,ht] : 300*C^2*L < t).trans_le h.td
  have hb := (mul_lt_mul_of_pos_right hc hd).trans_le
    (show d*d ≤ d^4 by rw [← sq]; exact pow_le_pow_right₀ h.d1 (by decide))
  linarith only [hb]

lemma log_low : 1 ≤ log (exp 1*R) := by
  rw [log_mul (exp_pos _).ne' h.rp.ne', log_exp]
  exact le_add_of_nonneg_right (log_nonneg h.low)

lemma log_high : log (exp 1*R) ≤ 2*L := by
  have hc : C ≤ L := le_trans (by linarith only [h.cp] : C ≤ 4*C)
    ((le_self_pow₀ (by linarith only [h.c1] : 1 ≤ 4*C) (by decide : 6 ≠ 0)).trans h.large)
  have hi := log_le_log h.rp h.high
  rw [log_mul h.cp.ne' h.lp.ne'] at hi
  rw [log_mul (exp_pos _).ne' h.rp.ne', log_exp]
  linarith only [hi,hc,log_le_sub_one_of_pos h.cp,log_le_sub_one_of_pos h.lp]

lemma ratio {n : ℝ} (hn : n ≤ C*d^2*R) : n ≤ C*R^2*m := by
  have hc := h.cp
  have hm := h.mp
  have hr := h.rp
  have hw : R^((1:ℝ)/10) ≤ R := rpow_le_self_of_one_le h.low (by norm_num)
  have h1 : d^2 ≤ m*R :=
    ((div_le_iff₀ (by positivity)).mp h.width).trans
      (mul_le_mul_of_nonneg_left hw hm.le)
  exact hn.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc.le)
    hr.le).trans_eq (by ring))

lemma initial {n s : ℝ} (hn : n ≤ C*d^2*R) (hs : 0 < s) (share : N*m ≤ s*n) :
    C*d*log (exp 1*(N/s)) ≤ 3*C^2*d*log (exp 1*R) := by
  have hc := h.cp
  have hd := h.dp
  have hm := h.mp
  have hr := h.rp
  have hl := h.log_low
  have hb : N/s ≤ C*R^2 := by
    apply (div_le_iff₀ hs).mpr
    apply le_of_mul_le_mul_right _ hm
    linarith only [share, mul_le_mul_of_nonneg_left (h.ratio hn) hs.le]
  have he := log_le_log (mul_pos (exp_pos 1) (div_pos h.np hs))
    (mul_le_mul_of_nonneg_left hb (exp_pos 1).le)
  rw [log_mul (exp_pos _).ne' (by positivity : C*R^2 ≠ 0), log_exp,
    log_mul hc.ne' (by positivity), log_pow] at he
  have lx : 1 + log R = log (exp 1*R) := by
    rw [log_mul (exp_pos _).ne' hr.ne', log_exp]
  have hx : log (exp 1*(N/s)) ≤ 3*C*log (exp 1*R) := by
    norm_num at he
    have h1 := mul_le_mul_of_nonneg_right h.c1 (zero_le_one.trans hl)
    have h2 := mul_le_mul_of_nonneg_left hl hc.le
    linarith only [he,lx,h1,h2,log_le_sub_one_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hx (mul_pos hc hd).le).trans_eq (by ring)

lemma recovered_width {n s M w : ℝ} (hn : n ≤ C*d^2*R)
    (hM : N = 1100*M) (lower : t^1003 ≤ M)
    (ceil : s*n ≤ N*m + n) (raw : M*w ≤ M*(2*m) + s*(2*n)) : w ≤ 2204*m := by
  have hc := h.cp
  have hl := h.lp
  have ht := h.tp
  have hm := h.mp
  have hr := h.rp
  have hp : 0 < M := (pow_pos ht _).trans_le lower
  have h1 : C*R^2 ≤ M := by
    calc
      _ ≤ C*(C*L)^2 := by gcongr; exact h.high
      _ = C^3*L^2 := by ring
      _ ≤ t := by
        have hh := h.room_for (i := 3) (j := 2) (by decide) (by decide)
        linarith only [hh,ht]
      _ ≤ t^1003 := le_self_pow₀ h.tpos (by decide)
      _ ≤ M := lower
  have h2 : n ≤ M*m := (h.ratio hn).trans (mul_le_mul_of_nonneg_right h1 hm.le)
  apply le_of_mul_le_mul_left _ hp
  linarith only [raw, ceil, h2, congrArg (fun x : ℝ => x*m) hM]

end Scale

end SampleCompression.Finish
end
