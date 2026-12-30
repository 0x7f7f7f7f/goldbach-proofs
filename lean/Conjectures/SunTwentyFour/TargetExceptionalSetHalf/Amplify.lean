import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Budget
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Large

open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun

variable {P R Y D t : ℕ} {W : ℝ}

theorem in_box (L a b Y : ℕ) : rect L a b Y Y ⊆ range (Y+1) ×ˢ range (Y+1) :=
  product_subset_product (filter_subset ..) (filter_subset ..)

lemma Scale.short_bound (s : Scale t P R Y D W) : D ≤ Y^2 :=
  le_trans (Nat.le_mul_of_pos_right _ (pow_pos s.rp 5)) s.cut

private lemma mix_sq {q : ℕ} [NeZero q] (f l e b : ZMod q → ℂ)
    (h : ∀ x, b x = l x + e x) :
    mass (mix b f) ≤ 2*mass (mix l f) + 2*mass (mix e f) := by
  have ha (x : ZMod q) : mix b f x = mix l f x + mix e f x := by
    simp only [mix,h,add_mul,sum_add_distrib]
  unfold mass
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [ha]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖mix l f x‖ - ‖mix e f x‖)]

def many (t : ℕ) (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (q : ℕ) [NeZero q] : ZMod q → ℂ :=
  (walk S)^[t] (raw q B)

private lemma per_arc (b : Budget t P W) (s : Scale t P R Y D W)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 R)
    {L : ℕ} (hl : 1 ≤ L) (hL : 6*577 ∣ L) (i j : ℕ) (q : ℕ) [NeZero q]
    (hq : q ≤ D) (hc : q.Coprime L) (l e : ZMod q → ℂ)
    (hi : ∀ x, classSum q (reps S t) (R^t) x = l x + e x)
    (hm : ∀ x, ‖l x‖ ≤ (R:ℝ)^2 * (∑ i ∈ Icc 1 (R^t), ‖reps S t i‖) / q) :
    mass (many t S (rect L i j Y Y) q) ≤
      (2*W*D*((R:ℝ)^2*R^t)^2*(Y:ℝ)^2) * (1 / (xvRad q:ℝ)) +
      (2*W*(Y:ℝ)^4) * mass e := by
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) b.big
  have hr : (0:ℝ) < R := by exact_mod_cast s.rp
  have hq' := hq.trans s.du
  have ht := hq.trans s.short_bound
  unfold many
  rw [words hs]
  refine (mix_sq _ l e _ hi).trans (add_le_add ?_ ?_)
  · have hk : ∀ x, ‖l x‖ ≤ (R:ℝ)^2*R^t / q := fun x => (hm x).trans (by
      gcongr
      exact reps_total hs t)
    refine (mul_le_mul_of_nonneg_left
      (b.low q L Y i j hq' s.yp hl hL hc ht _ (by positivity) l hk) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hrad : (0:ℝ) < xvRad q := by exact_mod_cast xvRad_pos q
    calc
      _ ≤ 2*(W*((D:ℝ)/xvRad q)*((R:ℝ)^2*R^t)^2*(Y:ℝ)^2) := by gcongr
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left
      (b.high q Y hq' s.yp (hc.of_dvd_right hL) ht _ (in_box L i j Y) e)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    ring

private lemma rep_error (b : Budget t P W) (s : Scale t P R Y D W)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 R) :
    4 * ((R^t:ℕ):ℝ) * (1 + Real.log D) * (∑ i ∈ Icc 1 (R^t), ‖reps S t i‖^2) / R ≤
      4*W^2*((R:ℝ)^t)^2 / R := by
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) b.big
  have hd : 0 < (D:ℝ) := by exact_mod_cast s.dp
  have hlog := (add_le_add_right (Real.log_le_log hd (Nat.cast_le.mpr s.du)) (1:ℝ)).trans b.harm
  rw [Nat.cast_pow]
  calc
    _ ≤ 4*(R:ℝ)^t * W * (W * (R:ℝ)^t) / R := by
      gcongr
      exact b.reps R s.rp s.ru S hs
    _ = _ := by ring

private lemma many_bound (b : Budget t P W) (s : Scale t P R Y D W)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 R)
    {L : ℕ} (hl : 1 ≤ L) (hL : 6*577 ∣ L) (i j : ℕ) :
    spend D L (many t S (rect L i j Y Y)) ≤
      W^4*((R:ℝ)^t)^2*(Y:ℝ)^4 / R := by
  obtain ⟨l,e,hi,hm,he⟩ := large D R (R^t) s.dp s.rp s.len (reps S t)
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) b.big
  have hr : 0 < (R:ℝ) := by exact_mod_cast s.rp
  let A := 2*W*D*((R:ℝ)^2*R^t)^2*(Y:ℝ)^2
  let B := 2*W*(Y:ℝ)^4
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hsum : spend D L (many t S (rect L i j Y Y)) ≤
      A * W + B * (4*W^2*((R:ℝ)^t)^2 / R) := by
    refine le_trans (b:=∑ q ∈ Icc 1 D, (A * (1 / (xvRad q:ℝ)) + B * cash q e)) ?_ ?_
    · apply sum_le_sum
      intro q hq
      let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
      rw [cash_eq,cash_eq]
      split
      · next hc => exact per_arc b s hs hl hL i j q (mem_Icc.mp hq).2 hc _ _ (hi q) (hm q)
      · exact add_nonneg (by positivity) (mul_nonneg hb (mass_nn _))
    · rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (b.rad D s.dp s.du) ha)
        (mul_le_mul_of_nonneg_left (he.trans (rep_error b s hs)) hb)
  have hc : (D:ℝ)*(R:ℝ)^5 ≤ (Y:ℝ)^2 := by exact_mod_cast s.cut
  have hw' : 2*W^2 + 8*W^3 ≤ W^4 := by
    have h : 2+8*W ≤ W^2 := by nlinarith [b.big]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg W)]
  refine hsum.trans ((le_div_iff₀ hr).mpr ?_)
  calc
    _ = 2*W^2*((R:ℝ)^t)^2*(Y:ℝ)^2*((D:ℝ)*(R:ℝ)^5) +
        8*W^3*((R:ℝ)^t)^2*(Y:ℝ)^4 := by unfold A B; field_simp; ring
    _ ≤ 2*W^2*((R:ℝ)^t)^2*(Y:ℝ)^2*((Y:ℝ)^2) +
        8*W^3*((R:ℝ)^t)^2*(Y:ℝ)^4 := by gcongr
    _ = (2*W^2+8*W^3)*((R:ℝ)^t)^2*(Y:ℝ)^4 := by ring
    _ ≤ _ := by gcongr

private lemma summed (k : ℕ) (T : ℝ) (hT : 0 < T) (S : Finset ℕ) (L : ℕ)
    (B : Finset (ℕ×ℕ)) :
    spend D L (walks S B) ≤
      T * spend D L (boxes B) + spend D L (many (k+1) S B) / T^k := by
  unfold spend
  rw [mul_sum,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  by_cases hc : q.Coprime L
  · simp only [ite_eq_left hc,cash_eq]
    exact interpolate S T hT (raw q B) k
  · simp [hc]

private lemma ratio (k : ℕ) (R Y : ℝ) (hw : 100 ≤ W) (hr : 0 < R)
    (hs : W^(100*(k+1)) ≤ R) :
    R^2/W^30 * (W*(Y^2*Y^2+Y^4)) +
      (W^4*(R^(k+1))^2*Y^4/R)/(R^2/W^30)^k ≤ R^2*Y^4/W^26 := by
  have hw' : 0 < W := by linarith
  have h : W^(30*k+33) ≤ R := le_trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ W) (by omega : 30*k+33 ≤ 100*(k+1))) hs
  rw [pow_add,pow_mul] at h
  have h1 : 3 ≤ W^3 := by exact (by norm_num : (3:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hw 3)
  calc
    _ = R^2*Y^4/W^29 * (2 + ((W^30)^k*W^33)/R) := by
      rw [pow_succ R k,div_pow,←pow_mul R 2 k,Nat.mul_comm 2 k,pow_mul R k 2]
      field_simp
      ring
    _ ≤ R^2*Y^4/W^29 * (2+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl ((div_le_one hr).mpr h)
    _ ≤ R^2*Y^4/W^29 * W^3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

theorem amplified (b : Budget t P W) (s : Scale t P R Y D W) (ht : 1 ≤ t)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 R)
    {L : ℕ} (hl : 1 ≤ L) (hL : 6*577 ∣ L) (i j : ℕ) :
    spend D L (walks S (rect L i j Y Y)) ≤ (R:ℝ)^2*(Y:ℝ)^4/W^26 := by
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) b.big
  have hr : 0 < (R:ℝ) := by exact_mod_cast s.rp
  have hm := many_bound b s hs hl hL i j
  have hraw := b.raw D L Y _ s.dp s.du hL s.yp s.yu (in_box L i j Y)
  have hd := (show (D:ℝ) ≤ (Y:ℝ)^2 by exact_mod_cast s.short_bound)
  obtain _|k := t
  · omega
  refine (summed k ((R:ℝ)^2/W^30) (by positivity) S L _).trans ?_
  refine le_trans ?_ (ratio k R Y b.big hr s.gain)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hraw.trans (by gcongr)) (by positivity))
    (div_le_div_of_nonneg_right hm (by positivity))
