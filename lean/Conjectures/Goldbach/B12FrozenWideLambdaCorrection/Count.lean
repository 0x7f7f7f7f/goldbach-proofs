import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Scale

open Finset
noncomputable section
namespace FWL

/-- Cost of the divisibility conditions in the Ramanujan sum at m − n. -/
def hit (n q m : ℕ) : ℝ := ∑ d ∈ q.divisors, if m ≡ n [MOD d] then (d : ℝ) else 0

theorem hit_nonneg (n q m : ℕ) : 0 ≤ hit n q m :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem hit_mod {q : ℕ} (a k n : ℕ) : hit n q (a * (k % q)) = hit n q (a * k) := by
  unfold hit
  refine sum_congr rfl fun d hd => ?_
  have hm := ((Nat.mod_modEq k q).mul_left a).of_dvd (Nat.dvd_of_mem_divisors hd)
  have he : a * (k % q) ≡ n [MOD d] ↔ a * k ≡ n [MOD d] :=
    ⟨hm.symm.trans,hm.trans⟩
  simp only [he]

theorem class_count (s : Finset ℕ) {u v d a b : ℕ} (hd : 0 < d)
    (hs : ∀ x ∈ s, u ≤ x ∧ x ≤ u + v) :
    d * (s.filter (fun x => a * x ≡ b [MOD d])).card ≤ v * d.gcd a + d := by
  let c := s.filter (fun x => a * x ≡ b [MOD d])
  let g := d.gcd a
  let p := d / g
  let f := fun x : ℕ => (x - u) / p
  have inj : Set.InjOn f ↑c := by
    intro x hx y hy hxy
    obtain ⟨hx0,hxe⟩ := mem_filter.mp hx
    obtain ⟨hy0,hye⟩ := mem_filter.mp hy
    have hx' := (hs x hx0).1
    have hy' := (hs y hy0).1
    have hm : (x-u) % p = (y-u) % p :=
      ((hxe.trans hye.symm).cancel_left_div_gcd hd).sub_right hx' hy'
    have he : x-u = y-u := by
      calc
        x-u = (x-u) % p + p * f x := (Nat.mod_add_div (x-u) p).symm
        _ = (y-u) % p + p * f y := by rw [hm,hxy]
        _ = _ := Nat.mod_add_div (y-u) p
    omega
  have hc : c.card ≤ v / p + 1 := by
    rw [← card_image_of_injOn inj]
    apply (card_le_card (t := range (v / p + 1)) ?_).trans (by simp)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hxu := (hs x (mem_filter.mp hx).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x-u ≤ v)))
  have hp : p * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
  calc
    _ ≤ d * (v / p + 1) := Nat.mul_le_mul_left _ hc
    _ = (v / p * p) * g + d := by rw [mul_assoc (v / p),hp]; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) _

theorem class_count_real (s : Finset ℕ) {u v d a b : ℕ} (hd : 0 < d)
    (hs : ∀ x ∈ s, u ≤ x ∧ x ≤ u + v) :
    ∑ x ∈ s, (if a * x ≡ b [MOD d] then (d : ℝ) else 0) ≤ (v : ℝ) * d.gcd a + d := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact_mod_cast class_count (a := a) (b := b) s hd hs

theorem class_gcd_le {d q a : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    d.gcd a ≤ a.gcd q :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq)
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hd))

theorem class_sum (s : Finset ℕ) {u v q : ℕ} (hq : 0 < q)
    (hs : ∀ x ∈ s, u ≤ x ∧ x ≤ u + v) (a b : ℕ) :
    ∑ x ∈ s, hit b q (a * x) ≤ (q.divisors.card : ℝ) * (v * (a.gcd q : ℝ) + q) := by
  unfold hit
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hdq := Nat.dvd_of_mem_divisors hd
  exact (class_count_real s (Nat.pos_of_mem_divisors hd) hs).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (class_gcd_le hq hdq)) (Nat.cast_nonneg _))
        (Nat.cast_le.mpr (Nat.le_of_dvd hq hdq)))

theorem hit_column (s : Finset ℕ) {n q k : ℕ} (hq : 0 < q)
    (hs : ∀ x ∈ s, x ≤ k) (b : ℕ) :
    ∑ a ∈ s, hit n q (a * b) ≤ (q.divisors.card : ℝ) * (k * (n.gcd q : ℝ) + q) := by
  unfold hit
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hdq := Nat.dvd_of_mem_divisors hd
  simp only [mul_comm _ b]
  by_cases hex : ∃ x ∈ s, b * x ≡ n [MOD d]
  · obtain ⟨x,hx,he⟩ := hex
    have hg : d.gcd b ∣ n :=
      (he.dvd_iff (Nat.gcd_dvd_left d b)).mp (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d b) _)
    have hgd : d.gcd b ≤ n.gcd q :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq)
        (Nat.dvd_gcd hg ((Nat.gcd_dvd_left _ _).trans hdq))
    have hs' : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 0+k := fun x hx => ⟨by omega,by simpa using hs x hx⟩
    exact (class_count_real s (Nat.pos_of_mem_divisors hd) hs').trans
      (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgd) (Nat.cast_nonneg _))
        (Nat.cast_le.mpr (Nat.le_of_dvd hq hdq)))
  · have ht : ∀ x ∈ s, ¬ b * x ≡ n [MOD d] := fun x hx he => hex ⟨x,hx,he⟩
    rw [sum_eq_zero (fun x hx => if_neg (ht x hx))]
    positivity

theorem hit_row (n a : ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ b ∈ range q, hit n q (a * b) ≤ (q.divisors.card : ℝ) * (q * (a.gcd q : ℝ) + q) :=
  class_sum (range q) (u:=0) hq (fun _ hx => ⟨by omega, by simpa using (mem_range.mp hx).le⟩) a n

theorem hit_interval (n a l : ℕ) {q u : ℕ} (hq : 0 < q) :
    ∑ k ∈ Ioc l u, hit n q (a * k) ≤
      (q.divisors.card : ℝ) * (((u-l:ℕ):ℝ) * (a.gcd q : ℝ) + q) :=
  class_sum (Ioc l u) (u:=l) hq (fun _ hx => by have := mem_Ioc.mp hx; omega) a n

end FWL
