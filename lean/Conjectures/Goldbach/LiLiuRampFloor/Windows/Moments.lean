import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Wheel
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Smoothing
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Density
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Layers
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Powers

section

/-! A restricted second moment on the reflected progression.
Every term in the diagonal keeps its sign. -/

open Finset ArithmeticFunction CentralRamp.Hybrid CentralRamp.Explicit

namespace CentralRamp.Wheel30
noncomputable section

def oddRows (y : ℝ) := (Icc 1 ⌊y⌋₊).filter Odd

def oddWeight (y : ℝ) := ∑ d ∈ oddRows y, |lam y d|

theorem oddWeight_bound {y : ℝ} (hy : 1 ≤ y) :
    oddWeight y ≤ (y + Real.log y)/2 := by
  have h0 := zero_le_one.trans hy
  have hs : oddRows y ⊆ Icc 1 ⌊y⌋₊ := filter_subset _ _
  have ht := odd_log_sum_le (Nat.floor_le h0) hy hs
    (fun d hd => Nat.not_even_iff_odd.mpr (mem_filter.mp hd).2)
  have h : oddWeight y ≤ ∑ d ∈ oddRows y, (Real.log y - Real.log d) := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨h1,hu⟩ := mem_Icc.mp (hs hd)
    have hlog := sub_nonneg.mpr (Real.log_le_log
      (by exact_mod_cast h1 : 0 < (d:ℝ)) ((Nat.le_floor_iff h0).mp hu))
    have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    rw [lam,abs_mul,abs_of_nonneg hlog]
    exact mul_le_of_le_one_left hlog hm
  linarith only [h,ht]

theorem only_odd {n : ℕ} (hn : Odd n) (y : ℝ) :
    divisorSum y n = ∑ d ∈ oddRows y, if d ∣ n then lam y d else 0 := by
  rw [divisorSum,oddRows,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ n
  · rw [ite_eq_left (hn.of_dvd_nat hd)]
  · simp [hd]

theorem expand {x n : ℕ} (y : ℝ) :
    (if keep x n then divisorSum y n ^ 2 else 0) =
    ∑ i ∈ oddRows y ×ˢ oddRows y,
      if i.1.lcm i.2 ∣ n ∧ keep x n then lam y i.1 * lam y i.2 else 0 := by
  by_cases h : keep x n
  · rw [ite_eq_left h,only_odd (Nat.odd_iff.mpr h.1),pow_two,sum_mul,sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;>
      simp [Nat.lcm_dvd_iff,hd,he,h]
  · simp [h]

theorem square_wheel {x : ℕ} (hx : good x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (y : ℝ) :
    (∑ n ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (keep x), divisorSum y n ^ 2) ≤
      (b-a)*V y + 28/15*oddWeight y ^ 2 := by
  let I := oddRows y
  let J := Ioc ⌊a⌋₊ ⌊b⌋₊
  let w := fun (i : ℕ × ℕ) (n : ℕ) =>
    if i.1.lcm i.2 ∣ n ∧ keep x n then lam y i.1 * lam y i.2 else 0
  rw [sum_filter]
  calc
    _ = ∑ n ∈ J, ∑ i ∈ I ×ˢ I, w i n := sum_congr rfl fun _ _ => expand y
    _ = ∑ i ∈ I ×ˢ I, ∑ n ∈ J, w i n := sum_comm
    _ ≤ _ := by
      rw [sum_product, V, oddWeight, pow_two, sum_mul]
      simp only [mul_sum,I,oddRows]
      rw [← sum_add_distrib]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      have ho := ((mem_filter.mp hd).2.mul (mem_filter.mp he).2).of_dvd_nat
        (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
      refine (count_row hx ho ha hab (lam y d * lam y e)).trans_eq ?_
      rw [abs_mul]

theorem for_primes {X : ℕ} {a b : ℝ} {s : Finset ℕ} (hx : good X) (he : Even X)
    (hab : a ≤ b) (hb : b ≤ X)
    (hp : ∀ p ∈ s, p.Prime ∧ 5 < p ∧ a < (p:ℝ) ∧ (p:ℝ) < b) :
    ∑ p ∈ s, short X (X-p)^2 ≤
      (b-a)*V (root X) + 28/15*oddWeight (root X)^2 := by
  have h := square_wheel hx (sub_nonneg.mpr hb) (sub_le_sub_left hab (X:ℝ)) (root X)
  rw [show ((X:ℝ)-a) - (X-b) = b-a by ring] at h
  have hpx (p : ℕ) (hm : p ∈ s) : p < X := by
    exact_mod_cast ((hp p hm).2.2.2.trans_le hb)
  refine le_trans (sum_le_sum_of_injOn (fun p => X-p) ?_ ?_ ?_
    (fun _ _ _ => sq_nonneg _)) h
  · intro p hp' q hq' hsub
    have := hpx p hp'
    have := hpx q hq'
    dsimp only at hsub
    omega
  · intro m hm
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hm
    obtain ⟨hp1,hp5,hpa,hpb⟩ := hp p hp'
    have hle := hpx p hp'
    refine mem_filter.mpr ⟨?_,?_⟩
    · rw [mem_Ioc, Nat.floor_lt (sub_nonneg.mpr hb),
        Nat.le_floor_iff (by linarith),Nat.cast_sub hle.le]
      constructor <;> linarith
    · have hu := Nat.even_iff.mp he
      have h2 := hp1.eq_two_or_odd
      have h3 : ¬ 3 ∣ p := fun hd => by
        rcases (Nat.dvd_prime hp1).mp hd with h|h <;> omega
      have h5 : ¬ 5 ∣ p := fun hd => by
        rcases (Nat.dvd_prime hp1).mp hd with h|h <;> omega
      have ho := h2.resolve_left (by omega)
      unfold keep
      omega
  · intro p hp'
    have := hpx p hp'
    rw [eq_short (by omega : 0 < X) (by omega : 0 < X-p)]

end
end CentralRamp.Wheel30

end

section

/-! Endpoint counts with either convention when an endpoint is integral.
Combine rows before estimating a first or a second moment. -/

open Finset CentralRamp.Hybrid

namespace CentralRamp.Wheel30
noncomputable section

def aligns (A : ℕ) (a : ℝ) := (A:ℝ) ≤ a ∧ a ≤ A+1

theorem aligns.div {A l : ℕ} {a : ℝ} (ha : aligns A a) (hl : 0 < l) :
    aligns (A/l) (a/l) := by
  have hlr : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have h1 : ((A/l:ℕ):ℝ)*l ≤ A := by exact_mod_cast Nat.div_mul_le_self A l
  have h2 : (A:ℝ)+1 ≤ (((A/l:ℕ):ℝ)+1)*l := by
    exact_mod_cast Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hl).mp
      (show A/l < A/l+1 by omega))
  exact ⟨(le_div_iff₀ hlr).mpr (h1.trans ha.1), (div_le_iff₀ hlr).mpr (ha.2.trans h2)⟩

theorem aligns.offset_bounds {x l A : ℕ} {a : ℝ} (ha : aligns A a) (hx : good x)
    (hl : Odd l) :
    (rate l:ℝ)*(a/l) ≤ 30*tally x l (A/l) + offset x l + rate l ∧
    30*(tally x l (A/l):ℝ) + offset x l + rate l ≤ (rate l:ℝ)*(a/l) + 56 := by
  have hs := ha.div hl.pos
  obtain ⟨h₁,h₂⟩ := tally_bounds hx hl (A/l)
  have hr := Nat.cast_nonneg (α := ℝ) (rate l)
  have h1 : (rate l:ℝ)*((A/l:ℕ):ℝ) ≤ 30*tally x l (A/l) + offset x l := by exact_mod_cast h₁
  have h2 : 30*(tally x l (A/l):ℝ) + offset x l + rate l ≤
      (rate l:ℝ)*((A/l:ℕ):ℝ) + 56 := by exact_mod_cast h₂
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_left hs.2 hr]
  · linarith only [h2,mul_le_mul_of_nonneg_left hs.1 hr]

def counts (S : Finset ℕ) (w : ℝ) : Prop :=
  ∀ l : ℕ, Odd l → ∀ c : ℝ,
    |(∑ n ∈ S, if l ∣ n then c else 0) - w*(4/15*(c/g l))| ≤ (28/15)*|c|

theorem has_counts {x A B : ℕ} {a b : ℝ} (hx : good x)
    (ha : aligns A a) (hb : aligns B b) (hab : A ≤ B) :
    counts ((Ioc A B).filter (keep x)) (b-a) := by
  intro l hl c
  have hl' : 0 < l := hl.pos
  have hlr : (0:ℝ) < l := Nat.cast_pos.mpr hl'
  have h := sum_Ioc_consecutive (fun n : ℕ => if l ∣ n ∧ keep x n then c else 0)
    (Nat.zero_le A) hab
  have eq (n : ℕ) : Ioc 0 n = Icc 1 n := by
    ext i
    simp only [mem_Ioc,mem_Icc]
    omega
  have heq (k : ℕ) :
      (∑ n ∈ Icc 1 k, if l ∣ n ∧ keep x n then c else 0) =
        (tally x l (k/l):ℝ) * c := by
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using weighted_before x hl' (k:ℝ) c
  rw [eq,eq,heq,heq] at h
  have hsum :
      (∑ n ∈ (Ioc A B).filter (keep x), if l ∣ n then c else 0) =
        ((tally x l (B/l):ℝ)-tally x l (A/l))*c := by
    rw [sum_filter,sub_mul,← h,add_sub_cancel_left]
    refine sum_congr rfl fun n _ => ?_
    by_cases hk : keep x n <;> simp [hk]
  have hd : |(tally x l (B/l):ℝ)-tally x l (A/l) - (b/l-a/l)*rate l/30| ≤ 28/15 := by
    obtain ⟨ha₁,ha₂⟩ := ha.offset_bounds hx hl
    obtain ⟨hb₁,hb₂⟩ := hb.offset_bounds hx hl
    rw [abs_le]
    constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂]
  have he : (b/(l:ℝ)-a/l) * (rate l:ℝ)/30*c = (b-a)*(4/15*(c/g l)) := by
    unfold rate g
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [hsum,← he,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

theorem counts.size {S : Finset ℕ} {w : ℝ} (h : counts S w) :
    |(S.card:ℝ) - w*(4/15)| ≤ 28/15 := by
  simpa [g] using h 1 (by decide) 1

theorem counts.moment {ι : Type*} {S : Finset ℕ} {w : ℝ} (h : counts S w)
    (I : Finset ι) (l : ι → ℕ) (u : ι → ℝ) (f : ℕ → ℝ)
    (ho : ∀ i ∈ I, Odd (l i))
    (hf : ∀ n ∈ S, f n = ∑ i ∈ I, if l i ∣ n then u i else 0) :
    |(∑ n ∈ S, f n) - w*(4/15 * ∑ i ∈ I, u i/g (l i))| ≤ 28/15 * ∑ i ∈ I, |u i| := by
  rw [sum_congr rfl hf,sum_comm,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h _ (ho i hi) _)

end
end CentralRamp.Wheel30

end

section

/-! The odd multiples of 9 drop out of a logarithmic Möbius weight.
The remaining four residues per nine integers have an order-preserving
index, and the bound integrates without rounding the cutoff. -/

open Finset ArithmeticFunction CentralRamp.Hybrid

namespace CentralRamp.Wheel30
noncomputable section

def allowed (n : ℕ) := (Icc 1 n).filter fun d => Odd d ∧ ¬ 9 ∣ d

theorem allowed_card (n : ℕ) : ((allowed n).card:ℝ) ≤ (4/9)*n + 1 := by
  let idx (d : ℕ) := 4*d/9
  have hi : Set.InjOn idx (allowed n) := by
    intro a ha b hb he
    have hr {d : ℕ} (h : d ∈ allowed n) :
        d % 18=1 ∨ d % 18=3 ∨ d % 18=5 ∨ d % 18=7 ∨
        d % 18=11 ∨ d % 18=13 ∨ d % 18=15 ∨ d % 18=17 := by
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
      have := Nat.odd_iff.mp h₁
      omega
    have := hr ha
    have := hr hb
    unfold idx at he
    omega
  have hs : (allowed n).image idx ⊆ range (4*n/9+1) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have := (mem_Icc.mp (mem_filter.mp ha).1).2
    rw [mem_range]
    unfold idx
    omega
  have hc := card_le_card hs
  rw [card_image_iff.mpr hi, card_range] at hc
  have h : 9*(allowed n).card ≤ 4*n+9 := by omega
  have h' : (9:ℝ)*(allowed n).card ≤ 4*n+9 := by exact_mod_cast h
  linarith

def capSum (n : ℕ) (y a : ℝ) :=
  ∑ d ∈ allowed n, (Real.log y - Real.log (max a (d:ℝ)))

theorem cap_step (n : ℕ) {v y : ℝ} (hv : 0 < v) (hn : (n:ℝ) ≤ v) (hy : v ≤ y)
    (a : ℝ) :
    capSum n y a ≤ capSum n v a + 4/9*(y-v) + (Real.log y - Real.log v) := by
  have hh : capSum n y a = capSum n v a + (allowed n).card * (Real.log y - Real.log v) := by
    unfold capSum
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have ht : v * (Real.log y - Real.log v) ≤ y-v := by
    rw [← Real.log_div (hv.trans_le hy).ne' hv.ne']
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (hv.trans_le hy) hv)) hv.le
    rwa [mul_sub,mul_div_cancel₀ _ hv.ne',mul_one] at h
  have hc : ((allowed n).card:ℝ) ≤ (4/9)*v + 1 := by linarith only [allowed_card n,hn]
  linarith only [hh,ht,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (Real.log_le_log hv hy))]

theorem cap_bound (n : ℕ) {a y : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) (hn : (n:ℝ) ≤ y) :
    capSum n y a ≤ 4/9*(y-a) + (Real.log y - Real.log a) := by
  induction n generalizing y with
  | zero =>
    have h := Real.log_le_log (by linarith) hay
    simp [capSum,allowed]
    linarith
  | succ n ih =>
    rcases le_total ((n+1:ℕ):ℝ) a with h|h
    · have hz : capSum (n+1) a a = 0 := by
        refine sum_eq_zero fun d hd => ?_
        have := (mem_Icc.mp (mem_filter.mp hd).1).2
        rw [max_eq_left ((Nat.cast_le.mpr this).trans h),sub_self]
      linarith only [hz,cap_step _ (by linarith) h hay a]
    · let v := ((n+1:ℕ):ℝ)
      have he : capSum (n+1) v a = capSum n v a := by
        rw [capSum,capSum,allowed,allowed,sum_filter,sum_filter,sum_Icc_succ_top (by omega)]
        rw [max_eq_right h]
        simp [v]
      have hnv : (n:ℝ) ≤ v := by unfold v; simp
      have hc := cap_step (n+1) (v := v) (by linarith) le_rfl hn a
      linarith only [hc,ih h hnv,he]

def weightDiff (y a : ℝ) := ∑ d ∈ oddRows y, |lamDiff y a d|

theorem weightDiff_le {a y : ℝ} (ha : 1 ≤ a) (hay : a ≤ y) :
    weightDiff y a ≤ 4/9*(y-a) + (Real.log y - Real.log a) := by
  have h0 : 0 ≤ a := by linarith
  have hy := h0.trans hay
  refine le_trans ?_ (cap_bound _ ha hay (Nat.floor_le hy))
  unfold weightDiff oddRows capSum allowed
  rw [sum_filter,sum_filter]
  refine sum_le_sum fun d hd => ?_
  have hue := (Nat.le_floor_iff hy).mp (mem_Icc.mp hd).2
  have hn : 0 ≤ Real.log y - Real.log (max a (d:ℝ)) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (max_le hay hue))
  by_cases ho : Odd d
  · by_cases h9 : 9 ∣ d
    · have hsq : ¬ Squarefree d := by
        intro h
        have := Nat.isUnit_iff.mp (h 3 (show 3*3 ∣ d from h9))
        omega
      simp [lamDiff_eq h0,moebius_eq_zero_of_not_squarefree hsq,h9]
    · rw [ite_eq_left ho,ite_eq_left (show Odd d ∧ ¬ 9 ∣ d from ⟨ho,h9⟩),
        lamDiff_eq h0,abs_mul,abs_of_nonneg hn]
      exact mul_le_of_le_one_left hn (by exact_mod_cast abs_moebius_le_one (n := d))
  · simp [ho]

end
end CentralRamp.Wheel30

end

section

/-! Two exact moments of a difference of logarithmic weights.
The linear moment bounds the cost of subtracting a constant from
the prime measure; the quadratic moment pays the remaining error. -/

open Finset CentralRamp.Hybrid

namespace CentralRamp.Wheel30
noncomputable section

def part (y a : ℝ) (n : ℕ) := divisorSum y n - divisorSum a n

theorem part_one (y : ℝ) (n : ℕ) : part y 1 n = divisorSum y n := by
  simp [part,divisorSum,lam]

theorem Vdiff_one (y : ℝ) : Vdiff y 1 = V y := by
  have h (d : ℕ) : lamDiff y 1 d = lam y d := by
    rw [lamDiff]
    by_cases hc : d ≤ ⌊(1:ℝ)⌋₊
    · have h1 : d = 0 ∨ d = 1 := by simp at hc; omega
      rcases h1 with rfl | rfl <;> simp [lam]
    · rw [ite_eq_right hc,sub_zero]
  simp only [Vdiff,h,V]

theorem extend_odd {y a : ℝ} (hay : a ≤ y) (f : ℕ → ℝ) :
    (∑ d ∈ oddRows y, if d ≤ ⌊a⌋₊ then f d else 0) = ∑ d ∈ oddRows a, f d := by
  have h := Nat.floor_mono hay
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [oddRows,mem_filter,mem_Icc]
  exact ⟨fun h' => ⟨⟨h'.1.1.1,h'.2⟩,h'.1.2⟩,
    fun h' => ⟨⟨⟨h'.1.1,h'.1.2.trans h⟩,h'.2⟩,h'.1.2⟩⟩

theorem part_expand {y a : ℝ} (hay : a ≤ y) {n : ℕ} (hn : Odd n) :
    part y a n = ∑ d ∈ oddRows y, if d ∣ n then lamDiff y a d else 0 := by
  rw [part,only_odd hn,only_odd hn,← extend_odd hay,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ n <;> simp [lamDiff,hd]

theorem part_mean {y a : ℝ} (hay : a ≤ y) :
    (∑ d ∈ oddRows y, lamDiff y a d / g d) = Wheel30.hinge 2 y - Wheel30.hinge 2 a := by
  have he (r : ℝ) : Wheel30.hinge 2 r = ∑ d ∈ oddRows r, lam r d / g d := by
    simp only [Wheel30.hinge,oddRows,sum_filter,Nat.coprime_two_left]
  rw [he,he,← extend_odd hay,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ ⌊a⌋₊ <;> simp [lamDiff,hd,sub_div]

theorem counts.linear {S : Finset ℕ} {w y a : ℝ} (h : counts S w)
    (ho : ∀ n ∈ S, Odd n) (hay : a ≤ y) :
    |(∑ n ∈ S, part y a n) - w * (4/15 * (Wheel30.hinge 2 y - Wheel30.hinge 2 a))| ≤
      28/15 * weightDiff y a := by
  rw [← part_mean hay]
  exact h.moment (oddRows y) (fun d => d) (lamDiff y a) (part y a)
    (fun d hd => (mem_filter.mp hd).2) (fun n hn => part_expand hay (ho n hn))

theorem counts.quadratic {S : Finset ℕ} {w y a : ℝ} (h : counts S w)
    (ho : ∀ n ∈ S, Odd n) (hay : a ≤ y) :
    |(∑ n ∈ S, part y a n ^ 2) - w*Vdiff y a| ≤
      28/15 * weightDiff y a ^ 2 := by
  let I := oddRows y ×ˢ oddRows y
  let l := fun i : ℕ × ℕ => i.1.lcm i.2
  let u := fun i : ℕ × ℕ => lamDiff y a i.1 * lamDiff y a i.2
  have hi (i : ℕ × ℕ) (hi : i ∈ I) : Odd (l i) := by
    obtain ⟨hd,he⟩ := mem_product.mp hi
    exact ((mem_filter.mp hd).2.mul (mem_filter.mp he).2).of_dvd_nat
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have he (n : ℕ) (hn : n ∈ S) :
      part y a n ^ 2 = ∑ i ∈ I, if l i ∣ n then u i else 0 := by
    rw [part_expand hay (ho n hn),pow_two,sum_mul,sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [l,u,Nat.lcm_dvd_iff,hd,he]
  have hm := h.moment I l u (fun n => part y a n ^ 2) hi he
  simp only [I,l,u,sum_product,abs_mul] at hm
  simp only [weightDiff,pow_two,sum_mul,mul_sum, Vdiff, oddRows] at hm ⊢
  simpa only [mul_comm] using hm

end
end CentralRamp.Wheel30

end

section

/-! A common reflected interval, closed at both ends.
Intersecting it with one half-line measures the imbalance of an
edge without evaluating any arithmetic progression twice. -/

open Finset

namespace CentralRamp.Wheel30
noncomputable section

def zone (X : ℕ) := (Ico 1 X).filter (keep X)

def shell (X : ℕ) (a b : ℝ) :=
  (zone X).filter fun n => a ≤ ((X-n:ℕ):ℝ) ∧ ((X-n:ℕ):ℝ) ≤ b

def orient (p c : ℝ) : ℝ := if p ≤ c then 1 else -1

theorem abs_orient (p c : ℝ) : |orient p c| = 1 := by
  unfold orient
  split <;> simp

theorem shell_odd {X n : ℕ} {a b : ℝ} (h : n ∈ shell X a b) : Odd n :=
  Nat.odd_iff.mpr (mem_filter.mp (mem_filter.mp h).1).2.1

theorem shell_eq {X : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < X) :
    shell X a b = (Ioc (⌈(X:ℝ)-b⌉₊-1) ⌊(X:ℝ)-a⌋₊).filter (keep X) := by
  have hp := Nat.one_le_ceil_iff.mpr (sub_pos.mpr hb)
  have hv : ⌊(X:ℝ)-a⌋₊ < X :=
    (Nat.floor_lt (by linarith)).mpr (by linarith)
  ext n
  have hstep : ⌈(X:ℝ)-b⌉₊-1 < n ↔ (X:ℝ)-b ≤ n := by
    rw [← Nat.ceil_le]
    omega
  simp only [shell,zone,mem_filter,mem_Ioc,mem_Ico]
  constructor
  · rintro ⟨⟨⟨hn,hnx⟩,h⟩,h1,h2⟩
    rw [Nat.cast_sub hnx.le] at h1 h2
    exact ⟨⟨hstep.mpr (by linarith),
      (Nat.le_floor_iff (by linarith)).mpr (by linarith)⟩,h⟩
  · rintro ⟨⟨h1,h2⟩,h⟩
    have hn := h2.trans_lt hv
    have l := hstep.mp h1
    have r := (Nat.le_floor_iff (by linarith)).mp h2
    rw [Nat.cast_sub hn.le]
    exact ⟨⟨⟨by omega,hn⟩,h⟩,by linarith,by linarith⟩

theorem shell_counts {X : ℕ} {a b : ℝ} (hx : good X) (ha : 0 < a) (hab : a ≤ b)
    (hb : b < X) : counts (shell X a b) (b-a) := by
  have hp := Nat.one_le_ceil_iff.mpr (sub_pos.mpr hb)
  have ha' : aligns (⌈(X:ℝ)-b⌉₊-1) ((X:ℝ)-b) := by
    unfold aligns
    rw [Nat.cast_sub hp,Nat.cast_one]
    have := Nat.ceil_lt_add_one (sub_nonneg.mpr hb.le)
    have := Nat.le_ceil ((X:ℝ)-b)
    constructor <;> linarith
  have hb' : aligns ⌊(X:ℝ)-a⌋₊ ((X:ℝ)-a) :=
    ⟨Nat.floor_le (by linarith),(Nat.lt_floor_add_one _).le⟩
  have h := Nat.ceil_le_floor_add_one ((X:ℝ)-b)
  have ht := Nat.floor_mono (sub_le_sub_left hab (X:ℝ))
  have hc := has_counts hx ha' hb' (by omega)
  rwa [shell_eq ha hab hb,show b-a = ((X:ℝ)-a)-(X-b) by ring]

theorem split_shell {X : ℕ} {a b c : ℝ} (hc : c ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ shell X a b, orient ((X-n:ℕ):ℝ) c * f n) =
      2 * ∑ n ∈ shell X a c, f n - ∑ n ∈ shell X a b, f n := by
  have hi : shell X a c = (shell X a b).filter (fun n => ((X-n:ℕ):ℝ) ≤ c) := by
    ext n
    simp only [shell,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hc⟩,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  rw [hi,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold orient
  split <;> ring

end
end CentralRamp.Wheel30

end

section

/-! Reflect the prime measure into the admissible wheel. All other
integers on the wheel may be used when taking a centered second moment. -/

open Finset CentralRamp.Edge
namespace CentralRamp.Wheel30
noncomputable section

def thetaTerm (X n : ℕ) : ℝ :=
  if X-n ∈ support X then Real.log (X-n:ℕ) else 0

def radial (X : ℕ) (δ c : ℝ) (n : ℕ) := Edge.dist δ c (X-n:ℕ)

theorem zone_range {X n : ℕ} (h : n ∈ zone X) : 1 ≤ n ∧ n < X :=
  mem_Ico.mp (mem_filter.mp h).1

theorem radial_nonneg {X n : ℕ} {δ : ℝ} (hd : 0 < δ) (c : ℝ) :
    0 ≤ radial X δ c n := by unfold radial Edge.dist; positivity

theorem radial_set {X : ℕ} {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) (u : ℝ) :
    (zone X).filter (fun n => radial X δ c n ≤ u) =
      shell X (leftPoint c (u*δ)) (rightPoint c (u*δ)) := by
  ext n
  simp only [shell,mem_filter]
  exact and_congr_right fun h => in_log_band hd hc
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (zone_range h).2))

theorem prime_zone {X p : ℕ} (hX : 300 ≤ X) (he : Even X) (hp : p ∈ support X) :
    X-p ∈ zone X := by
  obtain ⟨hpr,hpX,_⟩ := within (by omega) hp
  have hu := Nat.even_iff.mp he
  have hp4 := (mem_filter.mp (mem_filter.mp hp).1).2.1
  have h2 := hpr.eq_two_or_odd
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hpr).mp hd with h|h <;> omega
  have h5 : ¬ 5 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hpr).mp hd with h|h <;> omega
  have ho := h2.resolve_left (by omega)
  rw [zone,mem_filter,mem_Ico,keep]
  omega

theorem reflect_prime {X : ℕ} (hx : 300 ≤ X) (he : Even X) (f : ℕ → ℝ) :
    (∑ p ∈ support X, Real.log p * f (X-p)) = ∑ n ∈ zone X, thetaTerm X n * f n := by
  simp only [thetaTerm,ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun p _ => X-p) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (within (by omega) hp).2.1
    exact mem_filter.mpr ⟨prime_zone hx he hp,by rwa [Nat.sub_sub_self h.le]⟩
  · intro p hp q hq h
    have := (within (by omega) hp).2.1
    have := (within (by omega) hq).2.1
    omega
  · intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    exact ⟨X-n,h',Nat.sub_sub_self (zone_range h).2.le⟩
  · intro p hp
    rw [Nat.sub_sub_self (within (by omega) hp).2.1.le]

def logCap (X : ℕ) := Real.log X - 0.3

theorem theta_bounds {X : ℕ} (hx : 300 ≤ X) (n : ℕ) :
    0 ≤ thetaTerm X n ∧ thetaTerm X n ≤ logCap X := by
  have hx' : (300:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  unfold thetaTerm logCap
  split
  next hp =>
    have h := within (by omega : 128 ≤ X) hp
    have hn : (0:ℝ) < (X-n:ℕ) := Nat.cast_pos.mpr h.1.pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn hx0)
    rw [Real.log_div hn.ne' hx0.ne'] at hlog
    have hle := (div_le_iff₀ hx0).mpr
      (show ((X-n:ℕ):ℝ) ≤ 25/36*X by linarith only [box_upper _ (mem_filter.mp hp).1])
    exact ⟨Real.log_nonneg (by exact_mod_cast h.1.one_le),by linarith only [hle,hlog]⟩
  next =>
    have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ X)
    exact ⟨le_rfl,by linarith only [ht,Real.log_two_gt_d9]⟩

theorem theta_in_shell {X : ℕ} {a b : ℝ}
    {s : Finset ℕ} (hs : s = shell X a b) :
    ∑ n ∈ s, thetaTerm X n ≤
      ∑ p ∈ (support X).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b), Real.log p := by
  subst s
  rw [show (∑ n ∈ shell X a b, thetaTerm X n) =
      ∑ n ∈ (shell X a b).filter (fun n => X-n ∈ support X), Real.log (X-n:ℕ) by
        rw [sum_filter]; rfl]
  refine sum_le_sum_of_injOn (fun n => X-n) ?_ ?_ (fun _ _ => le_rfl) ?_
  · intro n hn k hk h
    have := (zone_range (mem_filter.mp (mem_filter.mp hn).1).1).2
    have := (zone_range (mem_filter.mp (mem_filter.mp hk).1).1).2
    dsimp only at h
    omega
  · intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hp,(mem_filter.mp hn).2⟩
  · intro p hp _
    exact Real.log_nonneg (by
      exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_le)

end
end CentralRamp.Wheel30

end

section

/-! On the reflected wheel the prime measure is centered at 15/4.
The uncentered linear term will be handled as a signed imbalance.
A separate Young parameter is allowed for each change of width. -/

open Finset CentralRamp.Edge
namespace CentralRamp.Wheel30
noncomputable section

def mean : ℝ := 15/4

theorem mean_pos : 0 < mean := by norm_num [mean]

theorem centered_young {α θ z L : ℝ} (ha : 0 < α) (h0 : 0 ≤ θ) (h1 : θ ≤ L) :
    |(θ-mean)*z| ≤ α/2*((L-2*mean)*θ + mean^2) + z^2/(2*α) := by
  have hp := mul_nonneg (mul_nonneg ha.le h0) (sub_nonneg.mpr h1)
  rw [abs_le]
  constructor
  · field_simp
    nlinarith only [sq_nonneg (α*(θ-mean)+z),mul_nonneg ha.le hp]
  · field_simp
    nlinarith only [sq_nonneg (α*(θ-mean)-z),mul_nonneg ha.le hp]

def signedEdge (X : ℕ) (change : Bool) (δ c : ℝ) (n : ℕ) :=
  orient ((X-n:ℕ):ℝ) c * kernel change (radial X δ c n)

def contribution (X : ℕ) (change : Bool) (δ c : ℝ) (f : ℕ → ℝ) :=
  ∑ n ∈ zone X, thetaTerm X n * signedEdge X change δ c n * f n

def averaged (X : ℕ) (change : Bool) (δ c : ℝ) (f : ℕ → ℝ) :=
  ∑ n ∈ zone X, kernel change (radial X δ c n) * f n

def orientation (X : ℕ) (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  orient ((X-n:ℕ):ℝ) c * f n

theorem contribution_bound {X : ℕ} {δ α : ℝ} (hx : 300 ≤ X) (hd : 0 < δ)
    (ha : 0 < α) (change : Bool) (c : ℝ) (f : ℕ → ℝ) :
    |contribution X change δ c f| ≤
      (α/2*(logCap X - 2*mean))*averaged X change δ c (thetaTerm X) +
      (α/2*mean^2)*averaged X change δ c (fun _ => 1) +
      averaged X change δ c (fun n => f n ^ 2) / (2*α) +
      mean*|averaged X change δ c (orientation X c f)| := by
  let θ := thetaTerm X
  let v := signedEdge X change δ c
  let k := fun n => kernel change (radial X δ c n)
  let F := fun n => (θ n-mean)*v n*f n
  have e : contribution X change δ c f = (∑ n ∈ zone X, F n) +
      mean * averaged X change δ c (orientation X c f) := by
    rw [contribution,averaged,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold F v θ signedEdge orientation
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (by
    rw [abs_mul,abs_of_pos mean_pos]))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [averaged,mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have hn : 0 ≤ k n := kernel_nonneg (radial_nonneg hd c) change
  have he : |F n| = k n * |(θ n-mean)*f n| := by
    dsimp only [F,v,signedEdge,k]
    rw [abs_mul,abs_mul,abs_mul,abs_orient,one_mul,abs_of_nonneg hn,abs_mul]
    ring
  rw [he]
  have ht := theta_bounds hx n
  exact (mul_le_mul_of_nonneg_left (centered_young (z := f n) ha ht.1 ht.2) hn).trans_eq
    (by dsimp only [k]; ring)

theorem cap_pos {X : ℕ} (hx : 4096 ≤ X) : 0 ≤ logCap X - 2*mean := by
  have hl : (2:ℝ)^12 ≤ X := by exact_mod_cast (show 2^12 ≤ X by omega)
  have h := Real.log_le_log (by norm_num) hl
  rw [Real.log_pow] at h
  push_cast at h
  unfold logCap mean
  linarith only [h,Real.log_two_gt_d9]

end
end CentralRamp.Wheel30

end

section

/-! The square and signed first moments of the reflected weights.
The latter cancels to first order between the two sides of a single
endpoint, regardless of the sign of the Möbius weighted mean. -/

open Finset CentralRamp.Edge
namespace CentralRamp.Wheel30
noncomputable section

def signedPart (X : ℕ) (c y a : ℝ) (n : ℕ) :=
  orientation X c (part y a) n

structure Valid (X : ℕ) (δ c : ℝ) : Prop where
  big : 300 ≤ X
  wheel : good X
  pos : 0 < δ
  max : δ ≤ 0.016
  lo : (X:ℝ)/3 ≤ c
  hi : c ≤ 2*X/3

variable {X : ℕ} {δ c y a : ℝ}

theorem Valid.center (h : Valid X δ c) : 0 < c := by
  have hx : (300:ℝ) ≤ X := by exact_mod_cast h.big
  linarith only [hx,h.lo]

theorem Valid.ends (h : Valid X δ c) {u : ℝ} (hu : 0 < u) (hu' : u < 2) :
    0 < leftPoint c (u*δ) ∧ leftPoint c (u*δ) ≤ c ∧ c ≤ rightPoint c (u*δ) ∧
    rightPoint c (u*δ) < X := by
  have ht := mul_pos hu h.pos
  have hh := mul_le_mul hu'.le h.max h.pos.le (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨ha,h1,h2,h3,_⟩ := bounds_support h.big h.lo h.hi ht (by linarith)
  have hx : (300:ℝ) ≤ X := by exact_mod_cast h.big
  exact ⟨by linarith,h1,h2,by linarith⟩

theorem Valid.average (h : Valid X δ c) (change : Bool) (f : ℕ → ℝ) {m B C : ℝ}
    (hf : ∀ n ∈ zone X, 0 ≤ f n) (hb : 0 ≤ B) (hm : m ≤ B)
    (hi : ∀ l r : ℝ, 0 < l → l ≤ r → r < X →
      |(∑ n ∈ shell X l r, f n) - (r-l)*m| ≤ C) :
    averaged X change δ c f ≤ 1.001/3*(c*δ*B) + penalty change*C := by
  have hc := h.center
  have hd := h.pos
  apply kernel_estimate _ _ change (fun _ _ => radial_nonneg hd c) hf
    (by positivity) (mul_le_mul_of_nonneg_left hm (show 0 ≤ c*δ by positivity))
  intro u hu hv
  have he := h.ends hu hv
  have ht := mul_pos hu hd
  have hm' := mul_le_mul hv.le h.max hd.le (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨h₁,h₂,_⟩ := bounds_pair hc ht (by linarith)
  let r := rightPoint c (u*δ) - leftPoint c (u*δ)
  refine ⟨r/(c*δ),?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    unfold r
    linarith only [h₁]
  · rw [div_le_iff₀ (by positivity)]
    unfold r
    linarith only [h₂]
  · rw [radial_set hd hc,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact hi _ _ he.1 (he.2.1.trans he.2.2.1) he.2.2.2

theorem Valid.unit (h : Valid X δ c) (change : Bool) :
    averaged X change δ c (fun _ => 1) ≤ 1.001/3*(c*δ*(4/15)) + penalty change*(28/15) := by
  refine h.average change _ (fun _ _ => zero_le_one) (by norm_num) le_rfl ?_
  intro l r hl hr hx
  simpa only [sum_const,nsmul_eq_mul,mul_one] using (shell_counts h.wheel hl hr hx).size

theorem Valid.square (h : Valid X δ c) (change : Bool) (hay : a ≤ y)
    {V W : ℝ} (hv : 0 ≤ V) (hv' : Vdiff y a ≤ V) (hw : weightDiff y a ≤ W) :
    averaged X change δ c (fun n => part y a n ^ 2) ≤
      1.001/3*(c*δ*V) + penalty change*(28/15*W^2) := by
  refine h.average change _ (fun _ _ => sq_nonneg _) hv hv' ?_
  intro l r hl hr hx
  have hn : 0 ≤ weightDiff y a := sum_nonneg (fun _ _ => abs_nonneg _)
  exact ((shell_counts h.wheel hl hr hx).quadratic (fun _ h => shell_odd h) hay).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hw 2) (by norm_num))

theorem shell_signed (hx : good X) (hay : a ≤ y) (hy : y ≤ 7569)
    {l r : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hcr : c ≤ r) (hr : r < X) :
    |∑ n ∈ shell X l r, signedPart X c y a n| ≤
      0.4*|r+l-2*c| + 3*(28/15*weightDiff y a) := by
  have h1 := (shell_counts hx hl hlc (hcr.trans_lt hr)).linear (fun _ h => shell_odd h) hay
  have h2 := (shell_counts hx hl (hlc.trans hcr) hr).linear (fun _ h => shell_odd h) hay
  have ho : |4/15 * (hinge 2 y - hinge 2 a)| ≤ 0.4 := by
    rw [abs_le]
    obtain ⟨h3,h4⟩ := base_bounds_wide hy
    obtain ⟨h5,h6⟩ := base_bounds_wide (hay.trans hy)
    constructor <;> linarith only [h3,h4,h5,h6]
  have he := mul_le_mul_of_nonneg_right ho (abs_nonneg (r+l-2*c))
  rw [← abs_mul] at he
  simp only [signedPart,orientation]
  rw [split_shell hcr,abs_le]
  obtain ⟨a1,a2⟩ := abs_le.mp h1
  obtain ⟨b1,b2⟩ := abs_le.mp h2
  obtain ⟨e1,e2⟩ := abs_le.mp he
  constructor <;> linarith only [a1,a2,b1,b2,e1,e2]

theorem Valid.signed (h : Valid X δ c) (change : Bool) (hay : a ≤ y) (hy : y ≤ 7569)
    {W : ℝ} (hw : weightDiff y a ≤ W) :
    |averaged X change δ c (signedPart X c y a)| ≤ 0.2*c*δ^2 + 2.8*W := by
  have hc := h.center
  have hd := h.pos
  have hn : 0 ≤ W := le_trans (show 0 ≤ weightDiff y a from
    sum_nonneg fun _ _ => abs_nonneg _) hw
  have hpen : penalty change ≤ 1/2 := by cases change <;> norm_num [penalty]
  refine le_trans (kernel_signed _ _ change (B := 0.801*c*δ^2) (C := 3*(28/15*W))
    (fun _ _ => radial_nonneg hd c) (by positivity) ?_) (by
    have hp := mul_le_mul_of_nonneg_right hpen hn
    linarith only [hp,mul_nonneg hc.le (sq_nonneg δ)])
  intro u hu hv
  obtain ⟨ha,hl,hr,hb⟩ := h.ends hu hv
  rw [radial_set hd hc]
  refine (shell_signed h.wheel hay hy ha hl hr hb).trans ?_
  have ht := mul_le_mul hv.le h.max hd.le (by norm_num : (0:ℝ) ≤ 2)
  have he := (bounds_pair hc (mul_pos hu hd) (by linarith)).2.2
  have hs := mul_le_mul_of_nonneg_right (show u^2 ≤ 2*u by nlinarith)
    (show 0 ≤ c*δ^2 by positivity)
  linarith only [he,hs,hw,show 0 ≤ c*δ^2*u by positivity]

end
end CentralRamp.Wheel30

end

section

/-! Identities before estimation. Closed-interval endpoint conventions
are fixed on the primes before adding in any nonprime wheel entries. -/

open Finset CentralRamp.Edge CentralRamp.Hybrid CentralRamp.Cascade
open CentralRamp.ZeroBridge GoldbachR581

namespace CentralRamp.Wheel30
noncomputable section

theorem oriented {δ p c : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hc : 0 < c) :
    (if p ≤ c then (1:ℝ) else 0) - Triangular.window δ (Real.log p - Real.log c) =
      orient p c * taper (Edge.dist δ c p) := by
  rw [← edge_distance hδ hc hp,orient]
  have h := Triangular.window_mem_Icc hδ (Real.log p - Real.log c)
  split
  · rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h.2)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h.1)]
    ring

theorem step_sharp {X p : ℕ} {δ : ℝ} (hx : 300 ≤ X) (he : Even X)
    (hδ : 0 < δ) (hp : p ∈ support X) :
    indicator X p - thirds X δ (Real.log p) =
      signedEdge X false δ (2*X/3) (X-p) - signedEdge X false δ ((X:ℝ)/3) (X-p) := by
  obtain ⟨hpr,hpx,_⟩ := within (by omega) hp
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  rw [sharp_value (by omega) he hpr,thirds,tri,Triangular.difference,sub_sub_sub_comm,
    oriented hδ hp' (by positivity),oriented hδ hp' (by positivity)]
  simp only [signedEdge,radial,kernel,Bool.false_eq_true,↓reduceIte,Nat.sub_sub_self hpx.le]

theorem step_change {X p : ℕ} {δ : ℝ} (hx : 300 ≤ X) (he : Even X)
    (hδ : 0 < δ) (hp : p ∈ support X) :
    thirds X δ (Real.log p) - thirds X (2*δ) (Real.log p) =
      signedEdge X true δ (2*X/3) (X-p) - signedEdge X true δ ((X:ℝ)/3) (X-p) := by
  have h1 := step_sharp hx he hδ hp
  have h2 := step_sharp hx he (show 0 < 2*δ by positivity) hp
  simp only [signedEdge,radial,kernel_shift hδ] at *
  simp only [kernel,Bool.false_eq_true,↓reduceIte] at h1 h2
  linarith only [h1,h2]

def bandValue (X : ℕ) (change : Bool) (δ : ℝ) (f : ℕ → ℝ) :=
  contribution X change δ (2*X/3) f - contribution X change δ ((X:ℝ)/3) f

theorem band_eq {X : ℕ} (hx : 300 ≤ X) (he : Even X) (change : Bool)
    (δ : ℝ) (f : ℕ → ℝ) :
    bandValue X change δ f =
      ∑ p ∈ support X, Real.log p *
        (signedEdge X change δ (2*X/3) (X-p) - signedEdge X change δ ((X:ℝ)/3) (X-p)) *
        f (X-p) := by
  let w := fun n => (signedEdge X change δ (2*X/3) n -
    signedEdge X change δ ((X:ℝ)/3) n)*f n
  rw [bandValue,contribution,contribution,← sum_sub_distrib]
  refine Eq.trans ?_ ((reflect_prime hx he w).symm.trans ?_)
  · exact sum_congr rfl fun n _ => by unfold w; ring
  · exact sum_congr rfl fun p _ => by unfold w; ring

theorem sharp_eq {X : ℕ} {δ : ℝ} (hx : 300 ≤ X) (he : Even X) (hδ : 0 < δ) :
    total X (short X) - smooth X δ =
      bandValue X false δ (divisorSum (root X)) := by
  rw [sharp_formula,smooth,← sum_sub_distrib,band_eq hx he]
  refine sum_congr rfl fun p hp => ?_
  have := (within (by omega) hp).2.1
  rw [← step_sharp hx he hδ hp,eq_short (by omega) (by omega)]
  ring

theorem tail_band {X : ℕ} {δ : ℝ} (hx : 300 ≤ X) (he : Even X) (hδ : 0 < δ) (a : ℝ) :
    Cascade.tail X a δ =
      bandValue X true δ (fun n => divisorSum (root X) n - divisorSum a n) := by
  rw [Cascade.tail,band_eq hx he]
  refine sum_congr rfl fun p hp => ?_
  rw [step_change hx he hδ hp]

theorem edge_decomposition {X : ℕ} (hx : 300 ≤ X) (he : Even X) (hy : 600 ≤ root X) :
    total X (short X) - fourTrace X (primeTwist X) =
      bandValue X false (1/250) (divisorSum (root X)) +
      bandValue X true (1/250) (fun n => divisorSum (root X) n - divisorSum 100 n) +
      bandValue X true (1/125) (fun n => divisorSum (root X) n - divisorSum 250 n) +
      bandValue X true (2/125) (fun n => divisorSum (root X) n - divisorSum 600 n) := by
  have e := telescope (by omega : 128 ≤ X) (by linarith : 100 ≤ root X)
    (by linarith : 250 ≤ root X) hy (1/250)
  rw [sharp_eq hx he (by norm_num),tail_band hx he (by norm_num),
    tail_band hx he (by norm_num),tail_band hx he (by norm_num),
    show (2*(1/250):ℝ) = 1/125 by ring,show (4*(1/250):ℝ) = 2/125 by ring] at e
  rw [fourTrace_eq]
  simp only [series,primeTrace,show (2*(1/250):ℝ) = 1/125 by ring,
    show (4*(1/250):ℝ) = 2/125 by ring,show (8*(1/250):ℝ) = 4/125 by ring] at e
  linarith only [e]

end
end CentralRamp.Wheel30

end

section

/-! Upper bounds for the prime side after telescoping the increasing
sequence of smoothing widths. The error is proportional to sqrt c at
each end, with c the actual point of discontinuity. -/

open Finset ArithmeticFunction Conjectures.Goldbach
open Conjectures.Goldbach.GmUnsmoothPsiApAux CentralRamp.Edge CentralRamp.Explicit

namespace CentralRamp.Wheel30
noncomputable section

def psiEdge (X : ℕ) (c : ℝ) :=
  41/1000 * Real.sqrt c * (Real.log X)^2

theorem local_psi {X : ℕ} {v c : ℝ} (hv : 74 ≤ v) (hu : v ≤ X) (hc : 0 < c)
    (h : v ≤ 1.034*c) :
    |(∑ n ∈ Icc 1 ⌊v⌋₊, vonMangoldt n) - v| ≤ psiEdge X c := by
  have hs := RhSchoenfeldPsi (grh_implies_rh LFunction_ne_zero_of_half_lt_re) v (by linarith)
  have hl := Real.log_nonneg (by linarith : 1 ≤ v)
  have hu' := Real.log_le_log (by linarith : 0 < v) hu
  have hp : (25:ℝ) ≤ 8*Real.pi := by linarith [Real.pi_gt_d2]
  have ht : Real.sqrt v ≤ (41/40)*Real.sqrt c := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hc.le]
    linarith only [h,hc]
  refine hs.trans (le_trans ?_
    (show 41/40 * Real.sqrt c * (Real.log X)^2 / 25 = psiEdge X c by unfold psiEdge; ring).le)
  gcongr

theorem prime_shell {X : ℕ} {a b c : ℝ} (ha : 75 ≤ a) (hab : a ≤ b)
    (hb : b ≤ X) (hc : 0 < c) (h : b ≤ 1.034*c) :
    ∑ n ∈ shell X a b, thetaTerm X n ≤ b-a + (2*psiEdge X c + 1) := by
  let s := (support X).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b)
  have hsub : s ⊆ Icc 1 ⌊b⌋₊ \ Icc 1 ⌊a-1⌋₊ := by
    intro p hp
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hm).2
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_floor_iff (by linarith)).mpr h2⟩,?_⟩
    intro hn
    linarith only [h1,(Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hn).2]
  have ht : (∑ p ∈ s, Real.log p) = ∑ p ∈ s, vonMangoldt p :=
    sum_congr rfl fun p hp =>
      (vonMangoldt_apply_prime (mem_filter.mp (mem_filter.mp hp).1).2).symm
  refine (theta_in_shell (a := a) (b := b) rfl).trans ?_
  rw [ht]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  rw [sum_sdiff_eq_sub (Icc_subset_Icc_right (Nat.floor_mono (by linarith : a-1 ≤ b)))]
  linarith only [(abs_le.mp (local_psi (by linarith : 74 ≤ a-1) (by linarith : a-1 ≤ X)
    hc (by linarith))).1,(abs_le.mp (local_psi (by linarith) hb hc h)).2]

def layerSum (X : ℕ) (δ c : ℝ) (f : ℕ → ℝ) :=
  ∑ n ∈ zone X, taper (radial X δ c n) * f n

theorem prime_layer {X : ℕ} {δ c : ℝ} (hx : 1000 ≤ X)
    (hδ : 0 < δ) (hd : δ ≤ 0.032) (hl : (X:ℝ)/3 ≤ c) (hh : c ≤ 2*X/3) :
    layerSum X δ c (thetaTerm X) ≤ 1.001/3*c*δ + psiEdge X c + 1/2 := by
  have hx' : (1000:ℝ) ≤ X := by exact_mod_cast hx
  have hc : 0 < c := by linarith
  refine le_trans (layers (radial X δ c) (thetaTerm X) (B := 2.001*c*δ)
    (C := 2*psiEdge X c+1) (fun _ _ => radial_nonneg hδ c) ?_)
    (by linarith only [mul_nonneg hc.le hδ.le])
  intro u hu hv
  have ht := mul_pos hu hδ
  have hu' := (mul_le_of_le_one_left hδ.le hv.le).trans hd
  obtain ⟨_,hlc,hch,hx2,hb⟩ := bounds_support (by omega) hl hh ht hu'
  have ha : 75 ≤ leftPoint c (u*δ) := by
    have hm := mul_le_mul_of_nonneg_left
      (show (9:ℝ)/10 ≤ Real.exp (-(u*δ)) by linarith [Real.add_one_le_exp (-(u*δ))]) hc.le
    unfold leftPoint
    linarith only [hm,hx',hl]
  rw [radial_set hδ hc]
  refine (prime_shell ha (hlc.trans hch) (hx2.trans (by linarith)) hc hb).trans ?_
  linarith only [(bounds_pair hc ht hu').2.1]

def both (X : ℕ) (δ : ℝ) (f : ℕ → ℝ) :=
  layerSum X δ ((X:ℝ)/3) f + layerSum X δ (2*X/3) f

def primeExtra (X : ℕ) := 0.06 * Real.sqrt X * (Real.log X)^2 + 1

theorem prime_both {X : ℕ} {δ : ℝ} (hx : 1000 ≤ X) (hδ : 0 < δ) (hd : δ ≤ 0.032) :
    both X δ (thetaTerm X) ≤ (X:ℝ)/3 * (1.001*δ) + primeExtra X := by
  have hx₀ := Nat.cast_nonneg (α := ℝ) X
  have h : (X:ℝ)/3 ≤ 2*X/3 := by linarith
  have h₁ := prime_layer hx hδ hd le_rfl h
  have h₂ := prime_layer hx hδ hd h le_rfl
  have hs := mul_le_mul_of_nonneg_right (sqrt_endpoints _ hx₀) (sq_nonneg (Real.log X))
  unfold psiEdge at h₁ h₂
  unfold both primeExtra
  linarith only [h₁,h₂,hs,mul_nonneg (Real.sqrt_nonneg (X:ℝ)) (sq_nonneg (Real.log X))]

end
end CentralRamp.Wheel30

end
