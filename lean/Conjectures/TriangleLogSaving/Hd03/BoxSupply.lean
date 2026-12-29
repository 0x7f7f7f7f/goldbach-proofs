import Conjectures.TriangleLogSaving.Hd03.UpperSieve
import Mathlib.Tactic.GCongr
import Conjectures.TriangleLogSaving.Hd03.Sieving
import Conjectures.TriangleLogSaving.Hd03.LargeSieve

-- BoxTriple
section
open Finset Real
open ArithmeticFunction (cardFactors cardFactors_apply_prime cardFactors_mul)
open scoped Classical
noncomputable section
namespace HD03.Box

def stair (i : ℕ) := (0.232:ℝ) + (i:ℝ) * (19 / 4500)
def ledge (i : ℕ) := (1 - stair (i+1)) / 2

def pre (A : ℝ) (i : ℕ) := band (log A) (stair i) (stair (i+1))
def mid (A : ℝ) (i : ℕ) := band (log A) (stair (i+1)) (ledge i)
def nest (A : ℝ) (i p : ℕ) := liftP (mid A i) fun q => lastP A (p*q)
def triple (A : ℝ) (i : ℕ) := liftP (pre A i) (nest A i)
def third (A : ℝ) := (range 23).biUnion (triple A)

variable {A : ℝ} {Z i p q r : ℕ}

theorem stair_step (i : ℕ) : stair (i+1) = stair i + 19/4500 := by
  unfold stair
  push_cast
  ring

theorem stair_bounds (hi : i ∈ range 23) :
    0.232 ≤ stair i ∧ stair i ≤ stair (i+1) ∧ stair (i+1) ≤ ledge i ∧ ledge i ≤ 1/2 := by
  have hl : (i:ℝ) ≤ 22 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  unfold ledge
  rw [stair_step]
  unfold stair
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) i]
  · refine ⟨by linarith,by linarith,?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) i]

theorem ledge_gap (hi : i ∈ range 23) :
    ledge i - stair (i+1) = (19/3000:ℝ) * (↑(23-i:ℕ):ℝ) := by
  have h : i ≤ 23 := (mem_range.mp hi).le
  rw [Nat.cast_sub h]
  unfold ledge stair
  push_cast
  ring

theorem three_product (h : Region A Z) (hi : i ∈ range 23) (hp : p ∈ pre A i)
    (hq : q ∈ mid A i) (hr : r ∈ lastP A (p*q)) :
    r.Prime ∧ p*(q*r) ∈ interval A A ∧ p ≤ q ∧ q ≤ r ∧ Z < p := by
  obtain ⟨hp',hpl,hpu⟩ := mem_band.mp hp
  obtain ⟨hq',hql,hqu⟩ := mem_band.mp hq
  obtain ⟨hr',hm⟩ := mem_last (Nat.mul_pos hp'.pos hq'.pos) hr
  have hz := h.above hp' ((mul_le_mul_of_nonneg_right (stair_bounds hi).1
    h.nice.pos.le).trans hpl.le)
  rw [Nat.mul_assoc] at hm
  refine ⟨hr',hm,nat_log_le hp'.pos hq'.pos (hpu.trans hql.le),?_,hz⟩
  have hh := (h.nice.log_mem h.apos hm).1
  have h1 : (0:ℝ) < p := Nat.cast_pos.mpr hp'.pos
  have h2 : (0:ℝ) < q := Nat.cast_pos.mpr hq'.pos
  have h3 : (0:ℝ) < r := Nat.cast_pos.mpr hr'.pos
  rw [Nat.cast_mul,Nat.cast_mul,log_mul h1.ne' (mul_pos h2 h3).ne',log_mul h2.ne' h3.ne'] at hh
  unfold ledge at hqu
  exact nat_log_le hq'.pos hr'.pos (by linarith only [hh,hpu,hqu])

theorem ordered_inner (h : Region A Z) (hi : i ∈ range 23) (hp : p ∈ pre A i)
    (hq : q ∈ mid A i) (hr : r ∈ lastP A (p*q)) : Least q r := by
  obtain ⟨hr',_,_,hqr,_⟩ := three_product h hi hp hq hr
  exact least_prime hr' hqr

theorem ordered_outer (h : Region A Z) (hi : i ∈ range 23) (hp : p ∈ pre A i)
    {n : ℕ} (hn : n ∈ nest A i p) : Least p n := by
  obtain ⟨q,hq,r,hr,rfl⟩ := mem_lift.mp hn
  obtain ⟨hr',_,hpq,hqr,_⟩ := three_product h hi hp hq hr
  exact (least_prime (mem_band.mp hq).1 hpq).mul (least_prime hr' (hpq.trans hqr))

theorem tertiary (h : Region A Z) (hi : i ∈ range 23) :
    Layer A Z 3 (triple A i) ∧ ∀ n ∈ triple A i, Leading (log A) stair i n := by
  have hf : ∀ n ∈ triple A i, n ∈ rough Z (interval A A) ∧
      cardFactors n = 3 ∧ Leading (log A) stair i n := by
    intro n hn
    obtain ⟨p,hp,m,hm,rfl⟩ := mem_lift.mp hn
    have hp' := (mem_band.mp hp).1
    have hl := (least_prime hp' le_rfl).mul (ordered_outer h hi hp hm)
    obtain ⟨q,hq,r,hr,rfl⟩ := mem_lift.mp hm
    have hq' := (mem_band.mp hq).1
    obtain ⟨hr',hx,_,_,hz⟩ := three_product h hi hp hq hr
    refine ⟨mem_rough.mpr ⟨hx,fun t ht hd => hz.trans_le (hl t ht hd)⟩,?_,
      p,hp,dvd_mul_right _ _,hl⟩
    rw [cardFactors_mul hp'.ne_zero (Nat.mul_ne_zero hq'.ne_zero hr'.ne_zero),
      cardFactors_mul hq'.ne_zero hr'.ne_zero,cardFactors_apply_prime hp',
      cardFactors_apply_prime hq',cardFactors_apply_prime hr']
  exact ⟨⟨fun _ hn => (hf _ hn).1,fun n hn => (hf n hn).2.1⟩,fun n hn => (hf n hn).2.2⟩

theorem third_layer (h : Region A Z) : Layer A Z 3 (third A) :=
  layer_union fun _ hi => (tertiary h hi).1

theorem triple_card (h : Region A Z) (hi : i ∈ range 23) :
    ((triple A i).card:ℝ) =
    ∑ p ∈ pre A i, ∑ q ∈ mid A i, ((lastP A (p*q)).card:ℝ) := by
  have hp0 : ∀ p ∈ pre A i, p.Prime := fun _ hp => (mem_band.mp hp).1
  have hq0 : ∀ q ∈ mid A i, q.Prime := fun _ hq => (mem_band.mp hq).1
  rw [triple,card_lift hp0 (fun _ hp _ hn => ordered_outer h hi hp hn)]
  refine sum_congr rfl fun p hp => ?_
  exact card_lift hq0 (fun _ hq _ hr => ordered_inner h hi hp hq hr)

end HD03.Box
end
end

-- BoxCubic
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

variable {A : ℝ} {Z i : ℕ}

def cubic (A : ℝ) (i : ℕ) :=
  ∑ p ∈ pre A i, log p * ∑ q ∈ mid A i, log q * ∑ r ∈ lastP A (p*q), log r

theorem cubic_lower (h : Region A Z) (hi : i ∈ range 23) :
    0.999999 * A * ((19/4500-0.000000001) * log A) *
      ((19/3000-0.000000001) * (↑(23-i:ℕ):ℝ) * log A) ≤ cubic A i := by
  obtain ⟨h0,h1,h2,h3⟩ := stair_bounds hi
  have ha := h.apos
  have hl := h.nice.pos
  have hp := (h.nice.band (stair i) (stair (i+1))
    (by linarith) h1 (by linarith)).1
  rw [show stair (i+1)-stair i = 19/4500 by rw [stair_step];ring] at hp
  have hq := (h.nice.band (stair (i+1)) (ledge i) (by linarith) h2
    (by linarith)).1
  rw [ledge_gap hi] at hq
  have hq' : (19/3000-0.000000001) * (↑(23-i:ℕ):ℝ) * log A ≤
      bandSum (log A) (stair (i+1)) (ledge i) := by
    have hi' : 1 ≤ (↑(23-i:ℕ):ℝ) := by
      have := mem_range.mp hi
      exact_mod_cast (show 1 ≤ 23-i by omega)
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hl.le) hq
  have hu : 0 ≤ (19/4500-0.000000001:ℝ) := by norm_num
  have hv : 0 ≤ (19/3000-0.000000001:ℝ) := by norm_num
  have hw : 0 ≤ bandSum (log A) (stair i) (stair (i+1)) :=
    (mul_nonneg hu hl.le).trans hp
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq'
    (mul_nonneg (mul_nonneg hv (Nat.cast_nonneg _)) hl.le)
    (mul_nonneg (by positivity) hw)).trans ?_
  rw [bandSum,bandSum,mul_sum (a := 0.999999 * A),sum_mul,cubic]
  refine sum_le_sum fun p hp' => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q hq'' => ?_
  obtain ⟨hpp,_,hpu⟩ := mem_band.mp hp'
  obtain ⟨hqq,_,hqu⟩ := mem_band.mp hq''
  have ht : log (↑(p*q:ℕ):ℝ) ≤ 0.9 * log A := by
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr hpp.pos).ne' (Nat.cast_pos.mpr hqq.pos).ne']
    have hz : stair (i+1) ≤ 1/3 := by unfold ledge at h2; linarith
    unfold ledge at hqu
    linarith only [hpu,hqu,mul_le_mul_of_nonneg_right hz hl.le,hl]
  have hs := last_sum h (Nat.mul_pos hpp.pos hqq.pos) ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (log_nonneg (by exact_mod_cast hqq.pos)))
    (log_nonneg (by exact_mod_cast hpp.pos)))
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem cubic_upper (h : Region A Z) (hi : i ∈ range 23) :
    27 * cubic A i ≤ ((triple A i).card:ℝ) * tall (log A)^3 := by
  rw [cubic,triple_card h hi,mul_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum,mul_sum,sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [mul_sum,mul_sum,mul_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr',hm,_⟩ := three_product h hi hp hq hr
  have hp' := (mem_band.mp hp).1
  have hq' := (mem_band.mp hq).1
  have hh := (h.nice.log_mem h.apos hm).2
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (Nat.cast_pos.mpr hp'.pos).ne'
    (mul_pos (Nat.cast_pos.mpr hq'.pos) (Nat.cast_pos.mpr hr'.pos)).ne',
    log_mul (Nat.cast_pos.mpr hq'.pos).ne' (Nat.cast_pos.mpr hr'.pos).ne',← add_assoc] at hh
  rw [← mul_assoc,← mul_assoc]
  exact triple_log_bound (log_nonneg (by exact_mod_cast hp'.pos))
    (log_nonneg (by exact_mod_cast hq'.pos)) (log_nonneg (by exact_mod_cast hr'.pos)) hh

theorem triple_count (h : Region A Z) (hi : i ∈ range 23) :
    0.0007219 * (↑(23-i:ℕ):ℝ) * A ≤ ((triple A i).card:ℝ) * log A := by
  have hh := (mul_le_mul_of_nonneg_left (cubic_lower h hi) (by norm_num : (0:ℝ) ≤ 27)).trans
    (cubic_upper h hi)
  apply (mul_le_mul_iff_left₀ (pow_pos h.nice.pos 2)).mp
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (23-i) : (0:ℝ) ≤ _) h.apos.le)
    (sq_nonneg (log A))
  unfold tall at hh
  linarith only [hh,hn]

theorem third_count (h : Region A Z) : 0.1992 * A ≤ ((third A).card:ℝ) * log A := by
  have he : Monotone stair := by
    intro i j hij
    unfold stair
    gcongr
  have hc := by_first h.nice.pos.le he (m := 23) (S := triple A)
    (fun _ hi => (tertiary h hi).2)
  have ht := sum_le_sum (fun i hi => triple_count h hi)
  have hu : (∑ i ∈ range 23, (23-i:ℕ)) = 276 := by decide
  rw [← sum_mul,← mul_sum,← Nat.cast_sum,hu,← sum_mul,← hc] at ht
  push_cast at ht
  unfold third
  linarith only [ht,h.apos]

end HD03.Box
end
end

-- BoxSupply
section
open Finset Real Filter
open scoped Classical
noncomputable section
namespace HD03.Box

theorem count_rough {A : ℝ} {Z : ℕ} (h : Region A Z) :
    0.550 * A ≤ ((rough Z (interval A A)).card:ℝ) * log Z := by
  have hn := mul_le_mul_of_nonneg_right
    (combine h.basic (second_layer h) (third_layer h)) h.nice.pos.le
  have hu := mul_le_mul_of_nonneg_left h.high
    (Nat.cast_nonneg (rough Z (interval A A)).card : (0:ℝ) ≤ _)
  linarith only [h.apos,count_one h.apos h.nice,second_count h,third_count h,hn,hu]

theorem select_primes {J : ℝ} {M : ℕ} (h : GoodLog (log J)) (hj : 0 < J) (hm : 0 < M)
    (hu : ∀ i : ℕ, ((primes (bin J M i)).card:ℝ) ≤ 2.02 * (J/M) / log J) :
    (M:ℝ)/200 ≤ ((primeBins J M).card:ℝ) := by
  have hl := h.pos
  let v := fun i => ((primes (bin J M i)).card:ℝ)
  have hs : (∑ i ∈ range M, v i) = ((primes (interval J J)).card:ℝ) :=
    bin_mass hj.le hm Nat.Prime
  rw [primeBins,show (M:ℝ)/200 = (1/200:ℝ)*M by ring]
  simp only [mul_div_assoc (0.99:ℝ)]
  refine many_good M v (s := 2.02) (by norm_num) (by positivity) ?_ ?_
  · rw [hs,← mul_div_assoc,div_le_iff₀ hl]
    have hM : (0:ℝ) < M := Nat.cast_pos.mpr hm
    rw [mul_assoc _ (M:ℝ),mul_div_cancel₀ _ hM.ne']
    linarith only [hj,count_one hj h]
  · intro i _
    simpa only [mul_div_assoc (2.02:ℝ)] using hu i

theorem select_rough {A : ℝ} {Z M : ℕ} (h : Region A Z) (hm : 0 < M)
    (hu : ∀ i : ℕ, ((rough Z (bin A M i)).card:ℝ) ≤ (A/M) / (1.65 * log Z)) :
    0.51 * M ≤ ((roughBins Z A M).card:ℝ) := by
  have hl : 0 < log Z := by linarith only [h.high,h.nice.pos]
  have ha := h.apos
  let v := fun i => ((rough Z (bin A M i)).card:ℝ)
  have hs : (∑ i ∈ range M, v i) = ((rough Z (interval A A)).card:ℝ) :=
    bin_mass ha.le hm (Rough Z)
  rw [roughBins]
  simp only [mul_div_assoc (0.81:ℝ)]
  refine many_good M v (s := 1) (by norm_num) (by positivity) ?_ ?_
  · rw [hs,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hM : (0:ℝ) < M := Nat.cast_pos.mpr hm
    rw [mul_assoc _ (M:ℝ),mul_div_cancel₀ _ hM.ne']
    linarith only [ha,count_rough h]
  · intro i _
    rw [one_mul]
    exact hu i

theorem Stage.bounds {Y : ℕ} (s : Stage Y) :
    Bounds Y (Y^187500001) (Y^10000) (Y^100000) := by
  have hm : 0 < Y^100000 := pow_pos s.pos _
  have hz : 0 < Y^187500001 := pow_pos s.pos _
  constructor
  · intro J hl hu
    have hj := s.lower_prime hl
    exact select_primes (s.ok hj) ((Nat.cast_pos.mpr s.pos).trans_le hj) hm
      (fun i => (s.prime hl hu i).card)
  · intro A ha hl hu
    have hh := logs_rough hz ha hl hu
    have hh' := (base_pow s.one.le (by decide : 810000000 ≠ 0)).trans (a_large ha s.one.le hl)
    exact select_rough ⟨ha,hz,hh.1,hh.2,s.ok hh'⟩ hm (fun i => (s.rough ha hl i).card)
  · intro ι _ χ hχ J hl hu i _
    exact (s.prime hl hu i).bound hχ
  · intro ι _ χ hχ A ha hl _ i _
    exact (s.rough ha hl i).bound hχ

theorem supply : ∀ᶠ Y : ℕ in atTop, Bounds Y (Y^187500001) (Y^10000) (Y^100000) :=
  stage_eventually.mono fun _ s => s.bounds

end HD03.Box
end
end
