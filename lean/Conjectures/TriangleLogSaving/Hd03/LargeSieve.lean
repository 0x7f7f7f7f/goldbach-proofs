import Conjectures.TriangleLogSaving.Hd03.Quadratic
import Mathlib.Tactic.GCongr
import Conjectures.TriangleLogSaving.Hd03.Factors

-- BoxLarge
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

variable {ι : Type} [Fintype ι]

theorem large_sieve {A H : ℝ} {Z V B : ℕ} {χ : ι → ℕ → ℂ} (hχ : CharacterFamily B χ)
    (ha : 0 ≤ A) (hh : 0 ≤ H) (hv : 0 < V) (hb : 1 ≤ B) {T : Finset ℕ}
    (ht : T ⊆ rough Z (interval A H)) :
    (∑ i, ‖∑ n ∈ T, χ i n‖^2) ≤
    (T.card:ℝ) * (H / gain (smooth Z V) + ((V:ℝ) * (1 + log V))^2 * (B:ℝ)^8) := by
  let S := smooth Z V
  let G := gain S
  let R := ((V:ℝ) * (1 + log V))^2
  have hg : 1 ≤ G := gain_smooth_one Z V hv
  have hg' : 0 < G := zero_lt_one.trans_le hg
  have hr : 0 ≤ R := sq_nonneg _
  have h := dual_le (interval A H) T (ht.trans (filter_subset _ _))
    (sieve V (coef S)) χ (H*G) (R*(B:ℝ)^4) G
    (mul_nonneg hh hg'.le) (by positivity) (sieve_nonneg _ _)
    (fun _ hn => sieve_rough hv (mem_rough.mp (ht hn)).2) (gram_bound ha hh hb hχ)
  have hc : (Fintype.card ι:ℝ) ≤ (B:ℝ)^4 := by exact_mod_cast hχ.card_le
  have hu : R * (B:ℝ)^4 * Fintype.card ι ≤ G^2 * (R * (B:ℝ)^8) := by
    calc
      _ ≤ R * (B:ℝ)^4 * (B:ℝ)^4 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = R * (B:ℝ)^8 := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hg)
  apply (mul_le_mul_iff_right₀ (pow_pos hg' 2)).mp
  refine h.trans ?_
  change (T.card:ℝ) * _ ≤ G^2 * (T.card * (H/G + R * (B:ℝ)^8))
  rw [mul_left_comm,mul_add (G^2),show G^2 * (H/G) = H*G by field_simp]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (by positivity)

theorem large_sieve_card {A H : ℝ} {Z V B : ℕ} (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hv : 0 < V) (hb : 1 ≤ B) {T : Finset ℕ} (ht : T ⊆ rough Z (interval A H)) :
    (T.card:ℝ) ≤ H / gain (smooth Z V) + ((V:ℝ) * (1 + log V))^2 * (B:ℝ)^8 := by
  let χ : Unit → ℕ → ℂ := fun _ _ => 1
  have hs : CharacterFamily B χ :=
    ⟨by simpa using (one_le_pow₀ hb : 1 ≤ B^4),
      by intro i n; simp [χ],fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have h := large_sieve hs ha hh hv hb ht
  have hg := gain_smooth_one Z V hv
  by_cases h0 : T.card = 0
  · rw [h0,Nat.cast_zero]
    have hp := zero_lt_one.trans_le hg
    positivity
  have hp : (0:ℝ) < T.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  apply (mul_le_mul_iff_right₀ hp).mp
  simpa [χ,sq] using h

theorem smooth_full (V : ℕ) : smooth V V = Icc 1 V := by
  refine filter_true_of_mem ?_
  intro n hn p _ hd
  obtain ⟨hn,hu⟩ := mem_Icc.mp hn
  exact (Nat.le_of_dvd hn hd).trans hu

theorem primes_rough {V : ℕ} {A H : ℝ} (h : (V:ℝ) < A) :
    primes (interval A H) ⊆ rough V (interval A H) := by
  intro n hn
  obtain ⟨hm,hp⟩ := mem_primes.mp hn
  refine mem_rough.mpr ⟨hm,fun p hq hd => ?_⟩
  rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
  exact_mod_cast (h.trans_le (mem_interval.mp hm).1)

end HD03.Box
end
end

-- BoxRate
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

def tail (V B : ℕ) := ((V:ℝ) * (1 + log V))^2 * (B:ℝ)^8

theorem tail_bound {Y V B M : ℕ} {A L : ℝ} (hy : (100000:ℝ) ≤ Y)
    (hm : 0 < M) (hv : 0 < V) (hl : 0 ≤ L)
    (h1 : log V ≤ (Y:ℝ)^2) (h2 : L ≤ (Y:ℝ)^2)
    (h3 : (Y:ℝ)^10 * (V:ℝ)^2 * (B:ℝ)^8 * M ≤ A) :
    tail V B * L ≤ 0.0001 * (A / M) := by
  have hlog : 0 ≤ log V := log_nonneg (by exact_mod_cast hv)
  have hY : (1:ℝ) ≤ Y := by linarith
  have hu : 1 + log V ≤ (Y:ℝ)^3 := by
    have h : (2:ℝ) * (Y:ℝ)^2 ≤ (Y:ℝ)^3 := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ Y)
        (sq_nonneg _)).trans_eq (mul_comm _ _)
    linarith [one_le_pow₀ (n := 2) hY]
  have he : (Y:ℝ)^8 ≤ 0.0001 * (Y:ℝ)^10 := by
    rw [show (10:ℕ) = 2+8 by decide,pow_add,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hm)]
  calc
    _ ≤ ((V:ℝ) * (Y:ℝ)^3)^2 * (B:ℝ)^8 * (Y:ℝ)^2 * M := by
      unfold tail
      gcongr
    _ = (Y:ℝ)^8 * (V:ℝ)^2 * (B:ℝ)^8 * M := by ring
    _ ≤ (0.0001 * (Y:ℝ)^10) * (V:ℝ)^2 * (B:ℝ)^8 * M := by gcongr
    _ = 0.0001 * ((Y:ℝ)^10 * (V:ℝ)^2 * (B:ℝ)^8 * M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)

theorem rate_bound {H L G R : ℝ} (hh : 0 ≤ H) (hl : 0 < L) (hg : 0 < G)
    (hR : R * L ≤ 0.0001 * H) {c : ℝ} (hc : L ≤ c * G) :
    H / G + R ≤ (c + 0.0001) * H / L := by
  rw [le_div_iff₀ hl,add_mul]
  have hd : H / G * L ≤ c * H :=
    (mul_le_mul_of_nonneg_left hc (div_nonneg hh hg.le)).trans_eq (by field_simp)
  linarith only [hR,hd]

theorem power_gt {r s : ℝ} {n : ℕ} (hr : 1 < r) (hn : n ≠ 0) (h : r^n ≤ s) : 1 < s :=
  (one_lt_pow₀ hr hn).trans_le h

theorem prime_rate {J : ℝ} {Y : ℕ} (hy : (1000000000:ℝ) ≤ Y)
    (hl : (Y:ℝ)^186750000 ≤ J) (hu : J ≤ (Y:ℝ)^188250000) :
    let V := Y^93250000
    let M := Y^100000
    let B := Y^10000
    (J/M) / gain (smooth V V) + tail V B ≤ 2.02 * (J/M) / log J := by
  intro V M B
  have hY : (1:ℝ) < Y := by linarith
  have hY' : 0 < Y := by exact_mod_cast (show (0:ℝ) < Y by linarith)
  have hV : 0 < V := pow_pos hY' _
  have hM : 0 < M := pow_pos hY' _
  have hJ : 1 < J := power_gt hY (by decide : 186750000 ≠ 0) hl
  have hJ' : 0 < J := zero_lt_one.trans hJ
  have hlg : 0 < log Y := log_pos hY
  have hv : log V = 93250000 * log Y := by
    unfold V
    rw [Nat.cast_pow,log_pow]
    norm_num
  have hj : log J ≤ 188250000 * log Y := by
    have h := log_le_log hJ' hu
    rw [log_pow] at h
    norm_num at h
    exact h
  have hly : log Y ≤ (Y:ℝ) := (log_le_sub_one_of_pos (by positivity)).trans
    (sub_le_self _ zero_le_one)
  have hly' : (188250000:ℝ) * log Y ≤ (Y:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) hly hlg.le (by positivity)
  have hs : (Y:ℝ)^10 * (V:ℝ)^2 * (B:ℝ)^8 * M ≤ J := by
    unfold V B M
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact (pow_le_pow_right₀ hY.le (by decide : 10+93250000*2+10000*8+100000 ≤ 186750000)).trans hl
  have hT := tail_bound (by linarith : (100000:ℝ) ≤ Y) hM hV (log_pos hJ).le
    (by linarith only [hv,hly',hlg]) (hj.trans hly') hs
  have hg : 1 ≤ gain (smooth V V) := gain_smooth_one _ _ hV
  have hg' : log V ≤ gain (smooth V V) := by rw [smooth_full]; exact gain_full_lower hV
  have hl' : log J ≤ 2.0199 * gain (smooth V V) := by linarith only [hj,hv,hg',hlg]
  have hr := rate_bound (show (0:ℝ) ≤ J / M by positivity) (log_pos hJ)
    (zero_lt_one.trans_le hg) hT hl'
  rw [show (2.0199:ℝ) + 0.0001 = 2.02 by norm_num] at hr
  exact hr

end HD03.Box
end
end

-- BoxGain
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

def span (X : ℝ) (i : ℕ) := band X (lead i) (lead (i+1))

def charge (i : ℕ) : ℝ := (cap i:ℝ)/1000 - 1 + 0.000000001

theorem charge_nonneg {i : ℕ} (hi : i ∈ range 256) : 0 ≤ charge i := by
  unfold charge
  linarith [cap_lower hi]

theorem span_cover {p : ℕ} {X : ℝ} (hp : p.Prime) (hl : X < log p)
    (hu : log p ≤ 2.15 * X) : ∃ i ∈ range 256, p ∈ span X i := by
  have h : ∀ k : ℕ, log p ≤ lead k * X → ∃ i ∈ range k, p ∈ span X i := by
    intro k
    induction k with
    | zero =>
      intro h
      simp [lead] at h
      exact (hl.not_ge h).elim
    | succ k ih =>
      intro h
      by_cases h' : log p ≤ lead k * X
      · obtain ⟨i,hi,hp'⟩ := ih h'
        exact ⟨i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),hp'⟩
      · exact ⟨k,mem_range.mpr (Nat.lt_succ_self _),mem_band.mpr ⟨hp,lt_of_not_ge h',h⟩⟩
  exact h _ (by rw [show lead 256 = 2.15 by norm_num [lead]]; exact hu)

def lost (V p : ℕ) := gain ((Icc 1 V).filter (p ∣ ·))

theorem lost_nonneg (V p : ℕ) : 0 ≤ lost V p := by
  unfold lost gain
  exact sum_nonneg fun _ _ => by positivity

theorem lost_bound {V : ℕ} (hv : 0 < V) {X : ℝ} (hx : GoodLog X)
    (hu : log V ≤ 2.15 * X) {i : ℕ} (hi : i ∈ range 256)
    {p : ℕ} (hp : p ∈ span X i) :
    lost V p ≤ charge i * (log p / p) := by
  obtain ⟨hpp,hpl,_⟩ := mem_band.mp hp
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hpp.pos
  have hv' : (0:ℝ) < V := Nat.cast_pos.mpr hv
  have hx' : 0 < X := by linarith [hx.big]
  have hl := (lead_bounds hi).1
  have hu' : lead i ≤ 2.15 := by
    have := (lead_bounds hi).2
    rw [lead_step] at this
    linarith
  have ha : gain (Icc 1 (V/p)) ≤ 1 + (2.15 - lead i) * X := by
    by_cases h : V/p = 0
    · have h' := mul_nonneg (sub_nonneg.mpr hu') hx'.le
      simp [h,gain]
      linarith
    have hm : ((V/p:ℕ):ℝ) ≤ (V:ℝ) / p := (le_div_iff₀ hp').mpr
      (by exact_mod_cast Nat.div_mul_le_self V p)
    have hq := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hm
    rw [log_div hv'.ne' hp'.ne'] at hq
    exact (gain_full_upper _).trans (by linarith)
  have hc := mul_le_mul_of_nonneg_right (cap_bound i) hx'.le
  have hd := mul_le_mul_of_nonneg_right hl hx'.le
  have hr : 1 + (2.15 - lead i) * X ≤ charge i * (lead i * X) := by
    unfold charge
    linarith only [hx.big,hc,hd]
  rw [← mul_div_assoc,le_div_iff₀ hp',mul_comm (lost V p)]
  exact (div_gain hpp.pos (Subset.refl (Icc 1 V))).trans
    (ha.trans (hr.trans (mul_le_mul_of_nonneg_left hpl.le (charge_nonneg hi))))

theorem all_loss {V : ℕ} (hv : 0 < V) {X : ℝ} (hx : GoodLog X)
    (hu : log V ≤ 2.15 * X) :
    (∑ i ∈ range 256, ∑ p ∈ span X i, lost V p) ≤ 0.499 * X := by
  have hx' : 0 ≤ X := by linarith [hx.big]
  calc
    _ ≤ ∑ i ∈ range 256, charge i * ((23/5120 + 0.000000001)*X) := by
      refine sum_le_sum fun i hi => ?_
      have hb := lead_bounds hi
      have ht := (hx.band (lead i) (lead (i+1)) (by linarith [hb.1])
        (by rw [lead_step]; linarith) (by linarith [hb.2])).2
      rw [show lead (i+1) - lead i = 23/5120 by rw [lead_step];ring] at ht
      refine (sum_le_sum fun p hp => lost_bound hv hx hu hi hp).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ht (charge_nonneg hi)
    _ ≤ _ := by
      have h : (∑ i ∈ range 256, (cap i:ℝ)) = 367055 := by exact_mod_cast sum_cap
      rw [← sum_mul]
      simp only [charge,sum_add_distrib,sum_sub_distrib,← sum_div,h,sum_const,card_range,nsmul_eq_mul]
      push_cast
      linarith

theorem gain_loss {Z V : ℕ} (hz : 0 < Z) (hu : log V ≤ 2.15 * log Z) :
    gain (Icc 1 V) ≤ gain (smooth Z V) +
      ∑ i ∈ range 256, ∑ p ∈ span (log Z) i, lost V p := by
  let H := fun (i n : ℕ) => ∑ p ∈ span (log Z) i, if p ∣ n then (n:ℝ)⁻¹ else 0
  have he (i : ℕ) : (∑ p ∈ span (log Z) i, lost V p) =
      ∑ n ∈ Icc 1 V, H i n := by
    simp only [H,lost,gain,sum_filter]
    rw [sum_comm]
  simp_rw [he]
  rw [sum_comm (s := range 256),smooth,gain,gain,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hnonneg (i : ℕ) : 0 ≤ H i n := by
    exact sum_nonneg fun p _ => by split <;> positivity
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ => hnonneg i)
  · rename_i h
    push Not at h
    obtain ⟨p,hp,hpn,hpz⟩ := h
    have hl := log_lt_log (Nat.cast_pos.mpr hz) (Nat.cast_lt.mpr hpz)
    have hu' := log_le_log (Nat.cast_pos.mpr hp.pos)
      (Nat.cast_le.mpr ((Nat.le_of_dvd (mem_Icc.mp hn).1 hpn).trans (mem_Icc.mp hn).2))
    obtain ⟨i,hi,hpi⟩ := span_cover hp hl (hu'.trans hu)
    rw [zero_add]
    refine le_trans ?_ (single_le_sum (fun i _ => hnonneg i) hi)
    unfold H
    have ht := single_le_sum (f := fun x => if x ∣ n then (n:ℝ)⁻¹ else 0)
      (fun _ _ => by split <;> positivity) hpi
    rw [ite_eq_left hpn] at ht
    exact ht

theorem rough_gain {Z V : ℕ} (hz : 0 < Z) (hv : 0 < V) (hx : GoodLog (log Z))
    (hl : 2.14999 * log Z ≤ log V) (hu : log V ≤ 2.15 * log Z) :
    1.6505 * log Z ≤ gain (smooth Z V) := by
  linarith only [hx.big,hl,gain_loss hz hu, all_loss hv hx hu,gain_full_lower hv]

end HD03.Box
end
end

-- BoxRoughRate
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

set_option maxRecDepth 4096 in
theorem logs_rough {A : ℝ} {Z : ℕ} (hz : 0 < Z) (ha : 0 < A)
    (hl : (Z:ℝ)^432 ≤ A^100) (hu : A^100 ≤ (Z:ℝ)^434) :
    4.32 * log Z ≤ log A ∧ log A ≤ 4.34 * log Z := by
  have h := log_le_log (pow_pos (Nat.cast_pos.mpr hz) 432) hl
  have h' := log_le_log (pow_pos ha 100) hu
  rw [log_pow,log_pow] at h h'
  push_cast at h h'
  constructor <;> linarith only [h,h']

theorem a_large {Y : ℕ} {A : ℝ} (ha : 0 < A) (hy : (1:ℝ) ≤ Y)
    (hl : (↑(Y^187500001 : ℕ):ℝ)^432 ≤ A^100) :
    (Y:ℝ)^810000000 ≤ A := by
  rw [Nat.cast_pow,← pow_mul] at hl
  apply (pow_le_pow_iff_left₀ (by positivity) ha.le (by decide : 100 ≠ 0)).mp
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hy (by decide : 810000000*100 ≤ 187500001*432)).trans hl

theorem rough_rate {Y : ℕ} {A : ℝ} (hy : (1000000000:ℝ) ≤ Y)
    (ha : 0 < A) (hl : (↑(Y^187500001 : ℕ):ℝ)^432 ≤ A^100)
    (hx : GoodLog (log (↑(Y^187500001 : ℕ):ℝ))) :
    let V := Y^403125000
    let M := Y^100000
    let B := Y^10000
    let Z := Y^187500001
    (A/M) / gain (smooth Z V) + tail V B ≤ (A/M) / (1.65 * log Z) := by
  intro V M B Z
  have hY : (1:ℝ) < Y := by linarith
  have hY' : 0 < Y := by exact_mod_cast (show (0:ℝ) < Y by linarith)
  have hV : 0 < V := pow_pos hY' _
  have hM : 0 < M := pow_pos hY' _
  have hZ : 0 < Z := pow_pos hY' _
  have hlg : 0 < log Y := log_pos hY
  have hv : log V = 403125000 * log Y := by
    unfold V
    rw [Nat.cast_pow,log_pow]
    norm_num
  have hz : log Z = 187500001 * log Y := by
    unfold Z
    rw [Nat.cast_pow,log_pow]
    norm_num
  have hz' : 0 < log Z := by linarith only [hz,hlg]
  have hly : log Y ≤ (Y:ℝ) := (log_le_sub_one_of_pos (by positivity)).trans
    (sub_le_self _ zero_le_one)
  have hly' : log V ≤ (Y:ℝ)^2 := by
    rw [hv,sq]
    exact mul_le_mul (by linarith) hly hlg.le (by positivity)
  have hs : (Y:ℝ)^10 * (V:ℝ)^2 * (B:ℝ)^8 * M ≤ A := by
    unfold V B M
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact (pow_le_pow_right₀ hY.le (by decide : 10+403125000*2+10000*8+100000 ≤ 810000000)).trans (a_large ha hY.le hl)
  have hT := tail_bound (by linarith : (100000:ℝ) ≤ Y) hM hV hz'.le
    hly' (by linarith only [hz,hv,hlg,hly']) hs
  have hg := rough_gain hZ hV hx (by linarith only [hv,hz,hlg]) (by linarith only [hv,hz,hlg])
  have hg' : 0 < gain (smooth Z V) := by linarith only [hg,hz']
  have hl' : log Z ≤ 0.60595 * gain (smooth Z V) := by linarith only [hg,hz']
  have hH : (0:ℝ) ≤ A / M := by positivity
  have hr := rate_bound hH hz' hg' hT hl'
  refine hr.trans ?_
  rw [div_le_div_iff₀ hz' (by positivity)]
  linarith only [mul_nonneg hH hz'.le]

end HD03.Box
end
end

-- BoxUpper
section
open Finset Real Filter
open scoped Classical
noncomputable section
namespace HD03.Box

structure Stage (Y : ℕ) : Prop where
  big : (1000000000 : ℝ) ≤ Y
  good : ∀ X : ℝ, log Y ≤ X → GoodLog X

theorem stage_eventually : ∀ᶠ Y : ℕ in atTop, Stage Y := by
  obtain ⟨r,h⟩ := goodLog_eventually.exists_forall_of_atTop
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (1000000000:ℝ)),
    (tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop r)] with Y hY hr
  exact ⟨hY,fun X hx => h X ((show r ≤ log Y from hr).trans hx)⟩

theorem Stage.one {Y : ℕ} (s : Stage Y) : (1:ℝ) < Y := by linarith [s.big]

theorem Stage.pos {Y : ℕ} (s : Stage Y) : 0 < Y :=
  (Nat.cast_pos (α := ℝ)).mp (zero_lt_one.trans s.one)

theorem Stage.ok {Y : ℕ} (s : Stage Y) {X : ℝ} (h : (Y:ℝ) ≤ X) :
    GoodLog (log X) := s.good _ (log_le_log (Nat.cast_pos.mpr s.pos) h)

theorem base_pow {y : ℝ} (hy : 1 ≤ y) {n : ℕ} (hn : n ≠ 0) : y ≤ y^n :=
  le_self_pow₀ hy hn

theorem Stage.z_ok {Y : ℕ} (s : Stage Y) :
    GoodLog (log (↑(Y^187500001 : ℕ):ℝ)) := by
  apply s.ok
  rw [Nat.cast_pow]
  exact base_pow s.one.le (by decide)

structure Sifted (B : ℕ) (T : Finset ℕ) (U : ℝ) : Prop where
  card : (T.card:ℝ) ≤ U
  bound : ∀ {ι : Type} [Fintype ι] {χ : ι → ℕ → ℂ}, CharacterFamily B χ →
    (∑ i, ‖∑ n ∈ T, χ i n‖^2) ≤ (T.card:ℝ) * U

theorem sift {A H U : ℝ} {Z V B : ℕ} {T : Finset ℕ} (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hv : 0 < V) (hb : 1 ≤ B) (ht : T ⊆ rough Z (interval A H))
    (hr : H / gain (smooth Z V) + tail V B ≤ U) :
    Sifted B T U := by
  refine ⟨(large_sieve_card ha hh hv hb ht).trans hr,?_⟩
  intro ι _ χ hχ
  exact (large_sieve hχ ha hh hv hb ht).trans
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

theorem Stage.lower_prime {Y : ℕ} (s : Stage Y) {J : ℝ} (hl : (Y:ℝ)^186750000 ≤ J) :
    (Y:ℝ) ≤ J := (base_pow s.one.le (by decide : 186750000 ≠ 0)).trans hl

theorem power_lt {x y : ℝ} {m n : ℕ} (hx : 1 < x) (h : m < n) (hl : x^n ≤ y) : x^m < y :=
  (pow_lt_pow_right₀ hx h).trans_le hl

theorem power_nat_lt (y m n : ℕ) {J : ℝ} (hy : (1:ℝ) < y)
    (h : m < n) (hl : (y:ℝ)^n ≤ J) : (↑(y^m:ℕ):ℝ) < J := by
  rw [Nat.cast_pow]
  exact power_lt hy h hl

theorem Stage.prime {Y : ℕ} (s : Stage Y) {J : ℝ}
    (hl : (Y:ℝ)^186750000 ≤ J) (hu : J ≤ (Y:ℝ)^188250000) (i : ℕ) :
    let M := Y^100000
    Sifted (Y^10000) (primes (bin J M i)) (2.02 * (J/M) / log J) := by
  intro M
  have hj := (zero_lt_one.trans s.one).trans_le (s.lower_prime hl)
  have hv := power_nat_lt Y 93250000 186750000 s.one (by decide) hl
  have h := hv.trans_le (le_add_of_nonneg_right (show (0:ℝ) ≤ (i:ℝ)*(J/M) by positivity))
  exact sift (by positivity) (by positivity) (pow_pos s.pos _) (pow_pos s.pos _)
    (primes_rough h) (prime_rate s.big hl hu)

theorem Stage.rough {Y : ℕ} (s : Stage Y) {A : ℝ} (ha : 0 < A)
    (hl : (↑(Y^187500001 : ℕ):ℝ)^432 ≤ A^100) (i : ℕ) :
    let M := Y^100000
    let Z := Y^187500001
    Sifted (Y^10000) (Box.rough Z (bin A M i)) ((A/M) / (1.65 * log Z)) := by
  intro M Z
  have hb : 0 ≤ A + i * (A / M) := by positivity
  exact sift hb (by positivity) (pow_pos s.pos _) (pow_pos s.pos _)
    (Subset.refl _) (rough_rate s.big ha hl s.z_ok)

end HD03.Box
end
end
