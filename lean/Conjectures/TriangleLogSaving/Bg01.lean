import Mathlib
import Conjectures.TriangleLogSaving.Bg01.Counting

open Finset ArithmeticFunction
open scoped Classical

noncomputable section
namespace TLS01


abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Move := Finset Edge × Finset Edge

def edges (n : ℕ) : Finset Edge :=
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let J := Finset.Icc 1 n
  ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
    let a := e.1.1
    let b := e.1.2
    let p := e.2.1
    let q := e.2.2
    a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
    m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
    (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b

def c (n a : ℕ) : ℝ :=
  -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
    (ArithmeticFunction.moebius d : ℝ))

def mass (e : Edge) := Real.log e.2.1 * Real.log e.2.2

def deg (B : Finset Edge) (i : ℕ) :=
  ((B.filter fun e => e.2.1 = i).card, (B.filter fun e => e.2.2 = i).card)

def moves (n : ℕ) : Finset Move :=
  let J := Finset.Icc 1 n
  let E := edges n
  let deg := fun (B : Finset Edge) (i : ℕ) =>
    ((B.filter fun e => e.2.1 = i).card, (B.filter fun e => e.2.2 = i).card)
  (E.powerset ×ˢ E.powerset).filter fun z =>
    Disjoint z.1 z.2 ∧ z.1.card = 2 ∧ z.2.card = 2 ∧ ∀ i ∈ J,
    deg z.1 i = deg z.2 i ∧ (deg z.1 i).1 ≤ 1 ∧ (deg z.1 i).2 ≤ 1

def cost (n : ℕ) (B : Finset Edge) := ∑ e ∈ B, c n e.1.1 * c n e.1.2

def gain (n : ℕ) (z : Move) := |cost n z.1 - cost n z.2|

def Packed (n : ℕ) (R : ℝ) : Prop :=
  ∃ wt : Move → ℝ, (∀ z ∈ moves n, 0 ≤ wt z) ∧
    (∀ e ∈ edges n, (∑ z ∈ moves n, if e ∈ z.1 ∪ z.2 then wt z else 0) ≤ mass e) ∧
    R ≤ ∑ z ∈ moves n, wt z * gain n z

section Cost
open ArithmeticFunction

lemma mu_sum {u : ℕ} (hu : u ≠ 1) :
    ∑ d ∈ u.divisors, (moebius d : ℝ) = 0 := by
  have hz : ∑ d ∈ u.divisors, moebius d = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hu]
  exact_mod_cast hz

lemma cutoff {n u w : ℕ} (hu : 0 < u) (hw : w.Prime) (h : n < w ^ 16) :
    c n (u*w) = -∑ d ∈ u.divisors.filter (fun d => d ^ 16 ≤ n), (moebius d : ℝ) := by
  have heq : (Icc 1 (u*w)).filter (fun d => d ∣ u*w ∧ d ^ 16 ≤ n) =
      u.divisors.filter (fun d => d ^ 16 ≤ n) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd, hd'⟩
      have hdw : d < w := lt_of_not_ge fun hle => h.not_ge
        ((Nat.pow_le_pow_left hle 16).trans hd')
      have hco : w.Coprime d := hw.coprime_iff_not_dvd.mpr fun hwd =>
        hdw.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hu hw.pos)) hwd)
      exact ⟨⟨hco.symm.dvd_of_dvd_mul_right hd, hu.ne'⟩, hd'⟩
    · rintro ⟨⟨hd, _⟩, hd'⟩
      have hmul := dvd_mul_of_dvd_left hd w
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hu, Nat.le_of_dvd (Nat.mul_pos hu hw.pos) hmul⟩,
        hmul, hd'⟩
  unfold c
  rw [heq]

lemma small_multiplier {n u w : ℕ} (hu : 1 < u) (hw : w.Prime)
    (h : n < w ^ 16) (hs : u ^ 16 ≤ n) : c n (u*w) = 0 := by
  rw [cutoff (by omega) hw h, filter_true_of_mem, mu_sum hu.ne', neg_zero]
  exact fun d hd => (Nat.pow_le_pow_left (Nat.divisor_le hd) 16).trans hs

lemma prime_cost {n a : ℕ} (hn : 1 ≤ n) (ha : a.Prime)
    (h : n < a ^ 16) : c n a = -1 := by
  have hh := cutoff (u := 1) (by decide) ha h
  simpa [filter_singleton, hn] using hh

lemma crossing {n u w : ℕ} (hu : 1 < u) (hw : w.Prime)
    (h : n < w ^ 16) (hs : n < u ^ 16) (ht : ∀ d : ℕ, 2*d ≤ u → d ^ 16 ≤ n) :
    c n (u*w) = (moebius u : ℝ) := by
  have heq : u.divisors.filter (fun d => d ^ 16 ≤ n) = u.properDivisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.mem_properDivisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hd'⟩
      exact ⟨hd, lt_of_not_ge fun hle => hs.not_ge ((Nat.pow_le_pow_left hle 16).trans hd')⟩
    · rintro ⟨hd, hd'⟩
      refine ⟨⟨hd, by omega⟩, ht _ ?_⟩
      obtain ⟨k, hk⟩ := hd
      have hk' : 2 ≤ k := by
        by_contra! hl
        interval_cases k <;> simp at hk <;> omega
      exact (Nat.mul_le_mul_right d hk').trans (by rw [mul_comm k, ← hk])
  have hz := mu_sum hu.ne'
  rw [← Nat.insert_self_properDivisors (show u ≠ 0 by omega),
    sum_insert Nat.self_notMem_properDivisors] at hz
  rw [cutoff (by omega) hw h, heq]
  linarith

end Cost

lemma edge_mass {n : ℕ} (hn : 1 ≤ n) {e : Edge} (he : e ∈ edges n) :
    Real.log n ^ 2 / 4 ≤ mass e := by
  obtain ⟨_, _, _, _, hp2, hq2, _⟩ := (mem_filter.mp he).2
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hh : ∀ t : ℕ, n < t^2 → Real.log n / 2 ≤ Real.log t := by
    intro t ht
    have hle := Real.log_le_log (show (0 : ℝ) < n by positivity)
      (show (n : ℝ) ≤ (t : ℝ)^2 by exact_mod_cast ht.le)
    rw [Real.log_pow] at hle
    push_cast at hle
    linarith
  have hl := hh e.2.1 hp2
  have hr := hh e.2.2 hq2
  calc
    _ = (Real.log n / 2) * (Real.log n / 2) := by ring
    _ ≤ mass e := mul_le_mul hl hr (by positivity) (by linarith)

lemma pair_deg {a b : Edge} (ha : a.2.1 ≠ b.2.1) (hb : a.2.2 ≠ b.2.2) (i : ℕ) :
    deg {a,b} i =
      (if a.2.1 = i ∨ b.2.1 = i then 1 else 0,
       if a.2.2 = i ∨ b.2.2 = i then 1 else 0) := by
  have aux : ∀ f : Edge → ℕ, f a ≠ f b →
      (({a,b} : Finset Edge).filter fun e => f e = i).card =
        if f a = i ∨ f b = i then 1 else 0 := by
    intro f h
    by_cases h1 : f a = i
    · have h2 : f b ≠ i := fun eq => h (h1.trans eq.symm)
      simp [filter_insert, filter_singleton, h1, h2]
    · by_cases h2 : f b = i <;> simp [filter_insert, filter_singleton, h1, h2]
  exact Prod.ext (aux (fun e => e.2.1) ha) (aux (fun e => e.2.2) hb)

lemma rectangle {n : ℕ} {a b c d : Edge}
    (ha : a ∈ edges n) (hb : b ∈ edges n) (hc : c ∈ edges n) (hd : d ∈ edges n)
    (hp : a.2.1 = c.2.1) (hq : a.2.2 = d.2.2)
    (hr : b.2.1 = d.2.1) (hs : b.2.2 = c.2.2)
    (hp' : a.2.1 ≠ b.2.1) (hq' : a.2.2 ≠ b.2.2) :
    (({a,b}, {c,d}) : Move) ∈ moves n := by
  have hab : a ≠ b := fun eq => hp' (congrArg (fun e : Edge => e.2.1) eq)
  have hcd : c.2.1 ≠ d.2.1 := by rwa [← hp, ← hr]
  have hdc : c.2.2 ≠ d.2.2 := by rw [← hs, ← hq]; exact Ne.symm hq'
  have hcd' : c ≠ d := fun eq => hcd (congrArg (fun e : Edge => e.2.1) eq)
  simp only [moves, mem_filter, mem_product, mem_powerset, insert_subset_iff,
    singleton_subset_iff]
  refine ⟨⟨⟨ha, hb⟩, hc, hd⟩, ?_, by simp [hab], by simp [hcd'], ?_⟩
  · rw [disjoint_left]
    intro e he he'
    simp only [mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with h | h <;> subst h <;> grind
  · intro i _
    change deg {a,b} i = deg {c,d} i ∧ (deg {a,b} i).1 ≤ 1 ∧ (deg {a,b} i).2 ≤ 1
    rw [pair_deg hp' hq', pair_deg hcd hdc, ← hp, ← hr, ← hs, ← hq]
    simp only [or_comm]
    split_ifs <;> simp



def coord (e : Edge) : ℕ := e.1.1 * e.2.1

def origins (n k u : ℕ) : Finset ℕ :=
  {u, u / k, (3*u-n)/2, ((k+2)*u/k-n)/2}

def Good (n k x : ℕ) (z : Move) : Prop :=
  z ∈ moves n ∧ gain n z = 1 ∧ ∀ e ∈ z.1 ∪ z.2, x ∈ origins n k (coord e)

lemma pack {n k : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hs : ∀ x ∈ S, ∃ z, Good n k x z) :
    Packed n (S.card * (Real.log n ^ 2 / 16)) := by
  choose! f hf using hs
  have hfmem : ∀ x ∈ S, f x ∈ moves n := fun x hx => (hf x hx).1
  let W := Real.log n ^ 2 / 16
  have hw : 0 ≤ W := by unfold W; positivity
  let wt : Move → ℝ := fun z => ∑ _x ∈ S.filter (fun x => f x = z), W
  have split_sum (g : Move → ℝ) :
      ∑ z ∈ moves n, wt z * g z = ∑ x ∈ S, W * g (f x) := by
    unfold wt
    simp_rw [sum_mul]
    exact sum_fiberwise_of_maps_to' hfmem (fun z => W * g z)
  refine ⟨wt, fun _ _ => sum_nonneg (fun _ _ => hw), ?_, ?_⟩
  · intro e he
    let g : Move → ℝ := fun z => if e ∈ z.1 ∪ z.2 then 1 else 0
    have hsub : S.filter (fun x => e ∈ (f x).1 ∪ (f x).2) ⊆ origins n k (coord e) := by
      intro x hx
      obtain ⟨hx, hxe⟩ := mem_filter.mp hx
      exact (hf x hx).2.2 e hxe
    have hcard : (origins n k (coord e)).card ≤ 4 := by
      unfold origins
      exact (card_insert_le _ _).trans (Nat.succ_le_succ <|
        (card_insert_le _ _).trans (Nat.succ_le_succ <|
          (card_insert_le _ _).trans (by simp)))
    have hle : ((S.filter (fun x => e ∈ (f x).1 ∪ (f x).2)).card : ℝ) ≤ 4 :=
      by exact_mod_cast (card_le_card hsub).trans hcard
    calc
      _ = ∑ z ∈ moves n, wt z * g z := by simp [g, mul_ite]
      _ = ∑ x ∈ S, W * g (f x) := split_sum g
      _ = ((S.filter (fun x => e ∈ (f x).1 ∪ (f x).2)).card : ℝ) * W := by
        simp only [g, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ 4 * W := mul_le_mul_of_nonneg_right hle hw
      _ = Real.log n ^ 2 / 4 := by unfold W; ring
      _ ≤ mass e := edge_mass hn he
  · rw [split_sum]
    have hh : ∑ x ∈ S, W * gain n (f x) = ∑ _x ∈ S, W := by
      exact sum_congr rfl fun x hx => by rw [(hf x hx).2.1, mul_one]
    rw [hh, sum_const, nsmul_eq_mul]

def Witness (n k x : ℕ) : Prop :=
  ∃ a v w b p q r s u t : ℕ,
    a.Prime ∧ w.Prime ∧ Squarefree (3*v) ∧ 0 < v ∧
    1 < k ∧ k ^ 16 ≤ n ∧ n < a ^ 16 ∧ n < w ^ 16 ∧
    (2*v)^16 ≤ n ∧ n < (3*v)^16 ∧
    b = v*w ∧ a*p = x ∧ a*p + 3*(b*q) = n ∧
    (k+2)*(u*r) = x+b*q ∧ (k+2)*(t*s)+k*x = n ∧
    p ≠ r ∧ q ≠ s ∧
    ((a,3*b),p,q) ∈ edges n ∧ ((3*k*u,2*t),r,s) ∈ edges n ∧
    ((k*a,(k+2)*t),p,s) ∈ edges n ∧ (((k+2)*u,2*b),r,q) ∈ edges n ∧
    (c n (3*k*u) = 0 ∨ c n (2*t) = 0)

set_option maxHeartbeats 800000 in
lemma witness_good {n k x : ℕ} (hwit : Witness n k x) : ∃ z, Good n k x z := by
  obtain ⟨a, v, w, b, p, q, r, s, u, t, ha, hw, hsq, hv, hk, hk16, ha16, hw16, hv2, hv3,
    hb, hax, hn, hu, _, hpr, hqs, hA, hB, hC, hD, hc⟩ := hwit
  let A : Edge := ((a,3*b),p,q)
  let B : Edge := ((3*k*u,2*t),r,s)
  let C : Edge := ((k*a,(k+2)*t),p,s)
  let D : Edge := (((k+2)*u,2*b),r,q)
  refine ⟨({A,B},{C,D}), rectangle hA hB hC hD rfl rfl rfl rfl hpr hqs, ?_, ?_⟩
  · have hAB : A ≠ B := fun h => hpr (congrArg (fun e : Edge => e.2.1) h)
    have hCD : C ≠ D := fun h => hpr (congrArg (fun e : Edge => e.2.1) h)
    have hn1 : 1 ≤ n := (show 1 ≤ k^16 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 16 (by omega))).trans hk16
    have hc1 := prime_cost hn1 ha ha16
    have hc2 : c n (3*b) = (ArithmeticFunction.moebius (3*v) : ℝ) := by
      rw [hb, ← mul_assoc]
      exact crossing (by omega) hw hw16 hv3
        (fun d hd => (Nat.pow_le_pow_left (by omega : d ≤ 2*v) 16).trans hv2)
    have hc3 := small_multiplier hk ha ha16 hk16
    have hc4 : c n (2*b) = 0 := by
      rw [hb, ← mul_assoc]
      exact small_multiplier (by omega) hw hw16 hv2
    have hc5 : c n (3*k*u) * c n (2*t) = 0 := mul_eq_zero.mpr hc
    have habs : |(ArithmeticFunction.moebius (3*v) : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
    simp only [gain, cost, sum_insert (show A ∉ ({B} : Finset Edge) by simpa using hAB),
      sum_insert (show C ∉ ({D} : Finset Edge) by simpa using hCD), sum_singleton]
    simp [A, B, C, D, hc1, hc2, hc3, hc4, hc5, habs]
  · intro e he
    simp only [mem_union, mem_insert, mem_singleton] at he
    have hD' : 3*((k+2)*u*r) = n + 2*x := by
      rw [mul_assoc (k+2), hu, ← hn, hax]
      ring
    have hB' : (k+2)*(3*k*u*r) = k*(n+2*x) := by rw [← hD']; ring
    rcases he with (rfl|rfl)|(rfl|rfl)
    · exact mem_insert.mpr (Or.inl hax.symm)
    · simp only [B, origins, coord, mem_insert, mem_singleton]
      exact Or.inr (Or.inr (Or.inr (by rw [hB', Nat.mul_div_cancel_left _ (by omega)]; omega)))
    · simp only [C, origins, coord, mem_insert, mem_singleton]
      exact Or.inr (Or.inl (by rw [mul_assoc, hax, Nat.mul_div_cancel_left _ (by omega)]))
    · simp only [D, origins, coord, mem_insert, mem_singleton]
      exact Or.inr (Or.inr (Or.inl (by omega)))



open ArithmeticFunction in
lemma even_cut {n a : ℕ} (ha : 0 < a) (he : 2 ∣ a)
    (hg : ∀ d : ℕ, d ∣ a → d ^ 16 ≤ n → (2*d) ^ 16 ≤ n) : c n a = 0 := by
  let S := (Icc 1 a).filter fun d => d ∣ a ∧ d ^ 16 ≤ n
  let U := S.filter fun d => ¬ 2 ∣ d
  have ht : ∀ d ∈ U, 2*d ∈ S := by
    intro d hd
    obtain ⟨hd, hodd⟩ := mem_filter.mp hd
    obtain ⟨hi, hdiv, hn⟩ := mem_filter.mp hd
    have hco := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
    have hda := hco.mul_dvd_of_dvd_of_dvd he hdiv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hda ha, Nat.le_of_dvd ha hda⟩,
      hda, hg d hdiv hn⟩
  have hfilter : (S.filter fun d => 2 ∣ d ∧ ¬ 4 ∣ d) = U.image (fun d => 2*d) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hds, ⟨l, rfl⟩, h4⟩ := mem_filter.mp hd
      obtain ⟨_, hdv, hl⟩ := mem_filter.mp hds
      have hla := dvd_trans (dvd_mul_left l 2) hdv
      refine mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hla ha, Nat.le_of_dvd ha hla⟩, hla,
          (Nat.pow_le_pow_left (by omega : l ≤ 2*l) 16).trans hl⟩, ?_⟩, rfl⟩
      exact fun h => h4 (by simpa using Nat.mul_dvd_mul_left 2 h)
    · intro hd
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hd
      refine mem_filter.mpr ⟨ht l hl, dvd_mul_right 2 l, ?_⟩
      intro hd
      exact (mem_filter.mp hl).2 (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        (show 2*2 ∣ 2*l from hd))
  have hzero : ∀ d : ℕ, 4 ∣ d → moebius d = 0 := by
    intro d hd
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    exact Nat.prime_two.not_isUnit (hs 2 hd)
  have hsplit : ∑ d ∈ S.filter (fun d => 2 ∣ d), (moebius d : ℝ) =
      ∑ d ∈ S.filter (fun d => 2 ∣ d ∧ ¬ 4 ∣ d), (moebius d : ℝ) := by
    symm
    apply sum_subset
    · intro i hi
      obtain ⟨hi,h,_⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,h⟩
    · intro i hi hni
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      have h4 : 4 ∣ i := by
        by_contra h
        exact hni (mem_filter.mpr ⟨h1,h2,h⟩)
      simp [hzero _ h4]
  have hneg : ∑ d ∈ S.filter (fun d => 2 ∣ d), (moebius d : ℝ) =
      -(∑ d ∈ U, (moebius d : ℝ)) := by
    rw [hsplit, hfilter, sum_image, ← sum_neg_distrib]
    · refine sum_congr rfl fun d hd => ?_
      have hco := Nat.prime_two.coprime_iff_not_dvd.mpr (mem_filter.mp hd).2
      rw [isMultiplicative_moebius.map_mul_of_coprime hco, moebius_apply_prime Nat.prime_two]
      push_cast
      ring
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  change -(∑ d ∈ S, (moebius d : ℝ)) = 0
  rw [← sum_filter_add_sum_filter_not S (fun d => 2 ∣ d), hneg]
  exact neg_eq_zero.mpr (neg_add_cancel _)

lemma cut_of_gap {n a m B : ℕ} (ha : 0 < a) (he : 2 ∣ a) (hb : 0 < B)
    (hd : a ∣ B*m) (hg : ∀ d : ℕ, d ∣ m → d ^ 16 ≤ n → (2*B*d) ^ 16 ≤ n) :
    c n a = 0 := by
  refine even_cut ha he fun d hd' hdn => ?_
  obtain ⟨j, l, hj, hl, h⟩ := exists_dvd_and_dvd_of_dvd_mul (hd'.trans hd)
  have hld : l ∣ d := by rw [h]; exact dvd_mul_left _ _
  have hln := (Nat.pow_le_pow_left
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd' ha) hld) 16).trans hdn
  apply le_trans _ (hg _ hl hln)
  rw [h, ← mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right l
    (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hb hj))) _


def margin (n : ℕ) := ⌊(n:ℝ)/(1+Real.log n)^12⌋₊

def Separated (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
  n*p^4 < (margin n)^4 ∧ n^2 ≤ q^3 ∧
  (n:ℝ)*Real.exp ((1+Real.log n)^(3/50:ℝ))*q < (margin n:ℝ)*p

lemma make_edge {n a b p q : ℕ} (hs : Separated n p q)
    (hsum : a*p+b*q=n) (h1 : margin n < a*p) (h2 : margin n < b*q) :
    ((a,b),p,q) ∈ edges n := by
  obtain ⟨hp,hq,hpq,hp2,hq2,hp4,hq3,hgap⟩ := hs
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (by intro he; simp [he] at h1)
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (by intro he; simp [he] at h2)
  have hap : a*p ≤ n := by omega
  have hbq : b*q ≤ n := by omega
  have h4 : n < a^4 := by
    have ht := hp4.trans_le (Nat.pow_le_pow_left h1.le 4)
    rw [mul_pow] at ht
    exact lt_of_not_ge fun hf => ht.not_ge (Nat.mul_le_mul_right _ hf)
  have h3 : b^3 ≤ n := by
    have ht := Nat.pow_le_pow_left hbq 3
    rw [mul_pow, pow_succ n 2, mul_comm (n^2)] at ht
    exact le_of_mul_le_mul_right (le_trans ht (Nat.mul_le_mul_left n hq3))
      (pow_pos hq.pos 3)
  have hr : (a:ℝ)*Real.exp ((1+Real.log n)^(3/50:ℝ)) < b := by
    have er := Real.exp_pos ((1+Real.log n)^(3/50:ℝ))
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ (p:ℝ)*q)
    calc
      _ = ((a:ℝ)*p)*Real.exp ((1+Real.log n)^(3/50:ℝ))*q := by ring
      _ ≤ (n:ℝ)*Real.exp ((1+Real.log n)^(3/50:ℝ))*q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hap)
          er.le) (by positivity)
      _ < (margin n:ℝ)*p := hgap
      _ ≤ ((b:ℝ)*q)*p := mul_le_mul_of_nonneg_right (by exact_mod_cast h2.le) (by positivity)
      _ = _ := by ring
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
    ⟨ha,(Nat.le_mul_of_pos_right a hp.pos).trans hap⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_mul_of_pos_right b hq.pos).trans hbq⟩⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_mul_of_pos_left p ha).trans hap⟩,
      mem_Icc.mpr ⟨hq.pos,(Nat.le_mul_of_pos_left q hb).trans hbq⟩⟩⟩,
    hsum,hpq,hp,hq,hp2,hq2,h1,?_,h4,h3,hr⟩
  exact lt_of_lt_of_eq (Nat.add_lt_add_left h2 (a*p)) hsum

def Pattern (n k x : ℕ) : Prop :=
  ∃ a v w p q r s : ℕ,
    a.Prime ∧ w.Prime ∧ Squarefree (3*v) ∧ 0 < v ∧
    1 < k ∧ 2 ∣ k ∧ k^16 ≤ n ∧ n < a^16 ∧ n < w^16 ∧
    (2*v)^16 ≤ n ∧ n < (3*v)^16 ∧
    x = a*p ∧
    let y := v*w*q
    n = x+3*y ∧ k*x ≤ n ∧ (k+2)*r ∣ x+y ∧ (k+2)*s ∣ n-k*x ∧
    margin n < x ∧ margin n < y ∧ (k+2)*margin n < n-k*x ∧
    p ≠ r ∧ q ≠ s ∧
    Separated n p q ∧ Separated n r s ∧ Separated n p s ∧ Separated n r q ∧
    ∀ d : ℕ, d ∣ x+y → d^16 ≤ n → (2*(3*k)*d)^16 ≤ n

set_option maxHeartbeats 800000 in
lemma pattern_witness {n k x : ℕ} (h : Pattern n k x) : Witness n k x := by
  obtain ⟨a,v,w,p,q,r,s,ha,hw,hv,hvp,hk,hke,hk16,ha16,hw16,hv2,hv3,hx,
    hn,hkn,⟨u,hu⟩,⟨t,ht⟩,hmx,hmy,hmt,hpr,hqs,hA,hB,hC,hD,hg⟩ := h
  let y := v*w*q
  change n = x + 3*y at hn
  change x+y = (k+2)*r*u at hu
  change margin n < y at hmy
  have hur : (k+2)*(u*r) = x+y := by rw [hu]; ring
  have hts : (k+2)*(t*s) + k*x = n := by
    rw [show (k+2)*(t*s) = n-k*x by rw [ht]; ring]
    omega
  have hxk := Nat.le_mul_of_pos_left x (by omega : 0 < k)
  have hmt' : margin n < t*s := by
    rw [ht, mul_assoc, mul_comm s] at hmt
    exact lt_of_not_ge fun hh => hmt.not_ge (Nat.mul_le_mul_left _ hh)
  have hul : x+y ≤ 3*k*u*r := by
    calc
      _ = (k+2)*(u*r) := hur.symm
      _ ≤ 3*k*(u*r) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hup : 0 < u := by
    by_contra! h0
    rw [show u = 0 by omega, zero_mul, mul_zero] at hur
    omega
  refine ⟨a,v,w,v*w,p,q,r,s,u,t,ha,hw,hv,hvp,hk,hk16,ha16,hw16,hv2,hv3,rfl,
    hx.symm,?_,hur,hts,hpr,hqs,make_edge hA ?_ ?_ ?_,make_edge hB ?_ ?_ ?_,
    make_edge hC ?_ ?_ ?_,make_edge hD ?_ ?_ ?_, Or.inl ?_⟩
  · exact (congrArg (fun z => z+3*y) hx.symm).trans hn.symm
  · rw [← hx, mul_assoc 3]
    exact hn.symm
  · rwa [← hx]
  · rw [mul_assoc 3]
    change margin n < 3*y
    omega
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < k+2 by omega)
    calc
      _ = 3*k*((k+2)*(u*r)) + 2*((k+2)*(t*s)) := by ring
      _ = _ := by rw [hur]; nlinarith only [hts, congrArg (fun z => k*z) hn]
  · exact lt_of_lt_of_le (by omega : margin n < x+y) hul
  · rw [mul_assoc]; omega
  · rw [mul_assoc k, ← hx, mul_assoc (k+2), add_comm]
    exact hts
  · rw [mul_assoc k, ← hx]; omega
  · rw [mul_assoc]; exact lt_of_lt_of_le hmt' (Nat.le_mul_of_pos_left _ (by omega))
  · rw [mul_assoc (k+2), hur, mul_assoc 2]
    change x+y+2*y = n
    omega
  · rw [mul_assoc, hur]; omega
  · rw [mul_assoc 2]
    change margin n < 2*y
    omega
  · have hkp : 0 < k := by omega
    refine cut_of_gap (by positivity)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hke 3) u) (by positivity) ?_ hg
    rw [hu, mul_comm ((k+2)*r)]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)



open Filter Topology

def bound (D T : ℕ) := 4*gridY D T

def Large (T : ℕ) := 400 ≤ Real.log T ∧
  (1 + 321*Real.log T)^12 ≤ T

lemma eventually_large : ∀ᶠ T : ℕ in atTop, Large T := by
  have hh := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)).bound
    (show (0:ℝ) < 1/322 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 400)]
      with T h hh'
  have hlog : 400 ≤ Real.log T := hh'
  have h' : ‖Real.log T‖ ≤ 1/322 * ‖(T:ℝ)^(1/12:ℝ)‖ := h
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log T),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (T:ℝ)^(1/12:ℝ))] at h'
  refine ⟨hlog,?_⟩
  calc
    _ ≤ ((T:ℝ)^(1/12:ℝ))^12 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num

lemma grid_big {D : ℕ} (hd : 0 < D) (T : ℕ) : 100*D*T^320 ≤ gridY D T := by
  unfold gridY
  apply Nat.mul_le_mul_right
  have h : 1 ≤ 900*D := by omega
  have hh := Nat.pow_le_pow_right h (by decide : 1 ≤ 16)
  rw [pow_one] at hh
  omega

set_option maxRecDepth 65536 in
lemma scale_log {D T n : ℕ} (_hd : 0 < D) (ht : 1000 ≤ T) (hl : Large T)
    (hc : (4:ℝ)*(900*(D:ℝ))^16 < Real.log T)
    (h : T^320 ≤ n) (hm : n ≤ bound D T) (hb : bound D T ≤ T^321) :
    T^319 ≤ margin n ∧ margin n < T^320 ∧
    Real.exp ((1+Real.log n)^(3/50:ℝ)) ≤ T := by
  have h1 : 1 < T := by omega
  have ht0 : (0:ℝ) < T := by positivity
  have ht1 : (1:ℝ) < T := by exact_mod_cast h1
  have hTn : T ≤ n := (show T ≤ T^320 by
    simpa using Nat.pow_le_pow_right h1.le (by decide : 1 ≤ 320)).trans h
  have hn0 : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < T) hTn)
  have hln := Real.log_le_log ht0 (show (T:ℝ) ≤ n by exact_mod_cast hTn)
  have hln' := Real.log_le_log hn0 (show (n:ℝ) ≤ (T:ℝ)^321 by exact_mod_cast hm.trans hb)
  rw [Real.log_pow] at hln'
  push_cast at hln'
  obtain ⟨h400,h12⟩ := hl
  have hpos : (1:ℝ) ≤ 1+Real.log n := by linarith
  have hpow0 : (0:ℝ) < (1+Real.log n)^12 := pow_pos (by linarith) _
  have hpow : (1+Real.log n)^12 ≤ T :=
    (pow_le_pow_left₀ (by linarith) (show 1+Real.log n ≤ 1+321*Real.log T by linarith) 12).trans h12
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ hpow0,Nat.cast_pow]
    calc
      _ ≤ (T:ℝ)^319 * T := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (T:ℝ)^320 := (pow_succ _ 319).symm
      _ ≤ _ := by exact_mod_cast h
  · unfold margin
    rw [Nat.floor_lt (by positivity),div_lt_iff₀ hpow0,Nat.cast_pow]
    have hpu : 1+Real.log n ≤ (1+Real.log n)^12 :=
      by simpa using (pow_le_pow_right₀ hpos (by decide : 1 ≤ 12))
    have hbm : (n:ℝ) ≤ 4*((900*(D:ℝ))^16*T^320) := by
      unfold bound gridY at hm
      exact_mod_cast hm
    refine hbm.trans_lt ?_
    rw [← mul_assoc, mul_comm _ ((T:ℝ)^320)]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · rw [← Real.le_log_iff_exp_le ht0]
    have hle := Real.rpow_le_rpow_of_exponent_le hpos (show (3/50:ℝ) ≤ 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hle
    exact hle.trans ((Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩)

set_option maxRecDepth 65536 in
lemma scale_sep {T n p q : ℕ} (ht : 1000 ≤ T) (hn : n ≤ T^321)
    (hm : T^319 ≤ margin n) (he : Real.exp ((1+Real.log n)^(3/50:ℝ)) ≤ T)
    (hp : p.Prime) (hq : q.Prime) (hp1 : T^229 < p) (hp2 : p ≤ T^237)
    (hq1 : T^216 < q) (hq2 : q ≤ T^225) :
    Separated n p q := by
  have ht1 : 1 < T := by omega
  have hqp : q < p := hq2.trans_lt ((power_le ht1.le (by decide)).trans_lt hp1)
  have hsq : n < q^2 := by
    calc
      _ ≤ _ := hn
      _ < T^432 := power_lt ht1 (by decide)
      _ = (T^216)^2 := power_iterate T 216 2 432 rfl
      _ ≤ _ := Nat.pow_le_pow_left hq1.le _
  refine ⟨hp,hq,hqp.ne',hsq.trans_le (Nat.pow_le_pow_left hqp.le 2),hsq,?_,?_,?_⟩
  · calc
      _ ≤ T^321 * (T^237)^4 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hp2 _)
      _ = T^1269 := by rw [← pow_mul,← pow_add]
      _ < T^1276 := power_lt ht1 (by decide)
      _ = (T^319)^4 := power_iterate T 319 4 1276 rfl
      _ ≤ _ := Nat.pow_le_pow_left hm _
  · calc
      _ ≤ (T^321)^2 := Nat.pow_le_pow_left hn _
      _ = T^642 := (power_iterate T 321 2 642 rfl).symm
      _ ≤ T^648 := power_le ht1.le (by decide : 642 ≤ 648)
      _ = (T^216)^3 := power_iterate T 216 3 648 rfl
      _ ≤ _ := Nat.pow_le_pow_left hq1.le _
  · have hl : n*T*q < margin n*p := by
      calc
        _ ≤ T^321 * T * T^225 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) hq2
        _ = T^547 := by rw [← pow_succ,← pow_add]
        _ < T^548 := power_lt ht1 (by decide)
        _ = T^319*T^229 := power_product T 319 229 548 rfl
        _ ≤ _ := Nat.mul_le_mul hm hp1.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)) (by exact_mod_cast hl)



def shifts (J : ℕ) := (range J).image (fun j => 2^(j+2)-3)

lemma shifts_size (J : ℕ) : (shifts J).card = J := by
  have hinj : StrictMono (fun j : ℕ => 2^(j+2)-3) := by
    intro i j h
    have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i+2)
    have hij := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i+2 < j+2)
    dsimp only
    omega
  exact (card_image_of_injective _ hinj.injective).trans (card_range J)

lemma shift_props {J l : ℕ} (hl : l ∈ shifts J) :
    0 < l ∧ 2 ∣ l+1 ∧ l+3 ∣ 2^(J+2) ∧ l+3 ≤ 2^(J+2) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  have hi' := mem_range.mp hi
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i+2)
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+2 ≤ J+2)
  have hd := dvd_pow_self 2 (by omega : i+2 ≠ 0)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ 2^(i+2))]
  exact ⟨by omega,by omega,pow_dvd_pow _ (by omega),hle⟩

set_option maxRecDepth 65536 in
lemma large_gap {D P T x y n k : ℕ} (_hd : 0 < D) (_ht : 1000 ≤ T)
    (hp : 0 < P) (hP : P ≤ T) (hy : P ∣ y) (hx : Rough T x) (hk : k ≤ D)
    (hnl : gridY D T ≤ n) (hnu : n ≤ bound D T)
    (hf : ∀ d ∈ fault T D P, ¬ d ∣ y+x) :
    ∀ d : ℕ, d ∣ x+y → d^16 ≤ n → (2*(3*k)*d)^16 ≤ n := by
  intro d hdiv hdn
  have hhi : d ≤ 1800*D*T^20 := by
    have hle : bound D T ≤ (1800*D*T^20)^16 := by
      unfold bound gridY
      rw [show 1800*D*T^20 = 2*(900*D)*T^20 by ring,mul_pow (2*(900*D)),mul_pow 2, ← power_iterate T 20 16 320 rfl]
      rw [← mul_assoc 4]
      exact Nat.mul_le_mul_right (T^320) (Nat.mul_le_mul_right ((900*D)^16) (by decide : 4 ≤ 2^16))
    exact le_of_not_gt fun h =>
      (Nat.pow_lt_pow_left h (by decide : (16:ℕ) ≠ 0)).not_ge (hdn.trans (hnu.trans hle))
  have hco : P.Coprime d := by
    have hdg := (Nat.gcd_dvd_right P d).trans hdiv
    have hdgp := Nat.gcd_dvd_left P d
    exact hx (Nat.gcd P d) (Nat.gcd_pos_of_pos_left d hp)
      ((Nat.le_of_dvd hp hdgp).trans hP) ((Nat.dvd_add_left (hdgp.trans hy)).mp hdg)
  have he : d < T^20 := lt_of_not_ge fun he =>
    hf d (mem_filter.mpr ⟨mem_Icc.mpr ⟨he,hhi⟩,hco⟩) (by rwa [add_comm])
  refine le_trans ?_ hnl
  unfold gridY
  have hle : 2*(3*k)*d ≤ 900*D*T^20 := Nat.mul_le_mul (by omega) he.le
  apply (Nat.pow_le_pow_left hle 16).trans
  rw [mul_pow,← power_iterate T 20 16 320 rfl]

def Outcome (D T n : ℕ) :=
  T^320 ≤ n ∧ n ≤ bound D T ∧ bound D T ≤ n^2 ∧ Even n

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 65536 in
lemma turn {D J T P a x y l : ℕ} {R S : Finset ℕ}
    (hD : D = 2^(J+2)) (hT : 1000 ≤ T) (hlarge : Large T)
    (hDT : D ≤ T) (hp : 0 < P) (hP : P ≤ T)
    (hc : (4:ℝ)*(900*(D:ℝ))^16 < Real.log T)
    (hb : bound D T ≤ T^321)
    (hr : R ⊆ band T 229 1 0) (hs : S ⊆ band T 216 1 0)
    (hl : l ∈ shifts J) (hx : Row T x) (hxa : x ≡ a [MOD D])
    (hy : y ∈ Icc (gridY D T) (gridY D T + T^320)) (hya : D ∣ a+y)
    (hpy : P ∣ y) (hsite : Site D T y) (hwin : success T D P R S l x y) :
    Outcome D T (x+3*y) ∧ Pattern (x+3*y) (l+1) x := by
  let n := x+3*y
  have hd : 0 < D := by rw [hD]; positivity
  have ht : 1 < T := by omega
  have ht0 : 0 < T := by omega
  have htN : 0 < T^320 := by positivity
  obtain ⟨hl1,hlev,hdv,hle⟩ := shift_props hl
  rw [← hD] at hdv hle
  obtain ⟨hx1,hrough,b,p,hb',hp',hbl,hpl,hpu,hxe⟩ := hx
  obtain ⟨hxl,hxu⟩ := mem_Icc.mp hx1
  obtain ⟨hyl,hyu⟩ := mem_Icc.mp hy
  have hbig := grid_big hd T
  have hDb : T^320 ≤ D*T^320 := Nat.le_mul_of_pos_left _ hd
  have hGb : 100*(D*T^320) ≤ gridY D T := by rwa [← Nat.mul_assoc]
  have hn0 : T^320 ≤ n := by unfold n; omega
  have hn1 : gridY D T ≤ n := by unfold n; omega
  have hn2 : n ≤ bound D T := by unfold n bound; omega
  have hn3 : bound D T ≤ n^2 :=
    hb.trans ((power_le ht0 (by decide : 321 ≤ 640)).trans
      ((power_iterate T 320 2 640 rfl).trans_le (Nat.pow_le_pow_left hn0 2)))
  have hdiv : D ∣ x+y := ((hxa.add_right y).dvd_iff dvd_rfl).mpr hya
  have hn4 : Even n := by
    have he : 2 ∣ D := by rw [hD];exact dvd_pow_self _ (by omega)
    rw [even_iff_two_dvd]
    unfold n
    rw [show x+3*y = (x+y)+2*y by omega]
    exact dvd_add (he.trans hdiv) (dvd_mul_right _ _)
  refine ⟨⟨hn0,hn2,hn3,hn4⟩,?_⟩
  obtain ⟨⟨r,hr',hrd⟩,⟨s,hs',hsd⟩,hbad⟩ := hwin
  obtain ⟨⟨hrl,hru⟩,hrp,_⟩ := band_mem.mp (hr hr')
  obtain ⟨⟨hsl,hsu⟩,hsp,_⟩ := band_mem.mp (hs hs')
  obtain ⟨v,w,q,hv,hw,hq,hvl,hvu,hwl,hql,hqu,hye⟩ := hsite
  have hkm : l+1 ≤ T := by omega
  have h1x : (l+1)*x ≤ 32*(D*T^320) :=
    (Nat.mul_le_mul (by omega : l+1 ≤ D) hxu).trans_eq (by ring)
  have hnk : n-(l+1)*x = 3*y-l*x := by unfold n;rw [Nat.succ_mul l x];omega
  have hnkd : l+3 ∣ n-(l+1)*x := by
    have hdd := hdv.trans hdiv
    have he := Nat.dvd_sub (dvd_mul_of_dvd_left hdd 3) (dvd_mul_right (l+3) x)
    rw [show (x+y)*3 - (l+3)*x = n-(l+1)*x by
      unfold n;rw [Nat.add_mul l, Nat.succ_mul l x]; omega] at he
    exact he
  have hds : 2 ≤ l+3 ∧ l+3 ≤ T := by omega
  have hrc : r.Coprime (l+3) := hrp.coprime_iff_not_dvd.mpr fun h =>
    hrl.not_ge (((Nat.le_of_dvd (by omega) h).trans hds.2).trans (by
      simpa using Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 229)))
  have hsc : s.Coprime (l+3) := hsp.coprime_iff_not_dvd.mpr fun h =>
    hsl.not_ge (((Nat.le_of_dvd (by omega) h).trans hds.2).trans (by
      simpa using Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 216)))
  have h16 (t : ℕ) (h : T^76 ≤ t) : n < t^16 :=
    (hn2.trans hb).trans_lt ((power_lt ht (by decide : 321 < 1216)).trans_le
      ((power_iterate T 76 16 1216 rfl).trans_le (Nat.pow_le_pow_left h 16)))
  have h2v : (2*v)^16 ≤ n := by
    have he : 2*v ≤ 900*D*T^20 := by nlinarith only [hvu,Nat.zero_le (D*T^20)]
    refine le_trans (Nat.pow_le_pow_left he _) ?_
    rw [mul_pow,← power_iterate T 20 16 320 rfl]
    exact hn1
  have h3v : n < (3*v)^16 := by
    have hmul : 4*gridY D T < (3*(405*D*T^20))^16 := by
      unfold gridY
      rw [show 3*(405*D*T^20) = 1215*D*T^20 by ring, mul_pow (1215*D), ← power_iterate T 20 16 320 rfl,
        mul_pow 1215, mul_pow 900, ← mul_assoc 4, ← mul_assoc 4]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
        (by decide : 4*900^16 < 1215^16) (show 0 < D^16 by positivity)) htN
    exact hn2.trans_lt (hmul.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hvl) 16))
  obtain ⟨hm,hm',he⟩ := scale_log hd hT hlarge hc hn0 hn2 hb
  have hms := Nat.mul_le_mul hle hm'.le
  have hpl' : T^229 < p := (Nat.pow_le_pow_right ht0 (by decide : 229 ≤ 235)).trans_lt hpl
  have hql' : T^216 < q := (Nat.pow_le_pow_right ht0 (by decide : 216 ≤ 223)).trans_lt hql
  have hru' := hru.trans (Nat.pow_le_pow_right ht0 (by decide : 230 ≤ 237))
  have hsu' := hsu.trans (Nat.pow_le_pow_right ht0 (by decide : 217 ≤ 225))
  refine ⟨b,v,w,p,q,r,s,hb',hw,hv,lt_of_lt_of_le (by positivity) hvl,
    by omega,hlev,(Nat.pow_le_pow_left hkm 16).trans ((power_le ht0
      (by decide : 16 ≤ 320)).trans hn0),
    h16 b ((Nat.pow_le_pow_right ht0 (by decide : 76 ≤ 84)).trans hbl.le),
    h16 w hwl.le,h2v,h3v,hxe,?_⟩
  dsimp only
  rw [← hye]
  refine ⟨rfl,by omega,hrc.symm.mul_dvd_of_dvd_of_dvd (hdv.trans hdiv) hrd,
    hsc.symm.mul_dvd_of_dvd_of_dvd hnkd (by rwa [hnk]),
    (show margin n < x by omega),(show margin n < y by omega),
    (show (l+3)*margin n < n-(l+1)*x by omega),
    (hru.trans_lt ((Nat.pow_le_pow_right ht0 (by decide : 230 ≤ 235)).trans_lt hpl)).ne',
    (hsu.trans_lt ((Nat.pow_le_pow_right ht0 (by decide : 217 ≤ 223)).trans_lt hql)).ne',
    scale_sep hT (hn2.trans hb) hm he hp' hq hpl' hpu hql' hqu,
    scale_sep hT (hn2.trans hb) hm he hrp hsp hrl hru' hsl hsu',
    scale_sep hT (hn2.trans hb) hm he hp' hsp hpl' hpu hsl hsu',
    scale_sep hT (hn2.trans hb) hm he hrp hq hrl hru' hql' hqu,
    large_gap hd hT hp hP hpy hrough (by omega) hn1 hn2 hbad⟩



def densePairs (D T : ℕ) (c : ℝ) :=
  ∃ (k : ℕ) (S : Finset (ℕ × ℕ)), c * ((T:ℝ)^320)^2 ≤ S.card * Real.log T ^ 2 ∧
    ∀ z ∈ S, Outcome D T z.1 ∧ Pattern z.1 k z.2

set_option maxHeartbeats 1600000 in
lemma assemble {D J T P : ℕ} {c C : ℝ} (hD : D = 2^(J+2)) (hd : 0 < D) (hj : 0 < J)
    (hp : 0 < P) (ht : 1000 ≤ T) (hD' : D ≤ T) (hP : P ≤ T) (hj' : J ≤ T)
    (hlarge : Large T) (htc : (4:ℝ)*(900*(D:ℝ))^16 < Real.log T)
    (hb : bound D T ≤ T^321)
    (hc : 0 < c) (hcT : 1 ≤ c*T) (hCT : 1 ≤ C*T)
    (hPC : 2000000000000*(D:ℝ)^3*P.totient ≤ c*P)
    (hcj : 1000000000000000 ≤ c*J)
    {R S : Finset ℕ} (hr : R ⊆ band T 229 1 0) (hR : Band T R) (hr' : 1/4096 ≤ density R)
    (hs : S ⊆ band T 216 1 0) (hS : Band T S) (hs' : 1/4096 ≤ density S)
    (hs1 : density S ≤ 1)
    {a : ℕ} {X U : Finset ℕ}
    (hcard : c*(T:ℝ)^320 ≤ (D:ℝ)*X.card*Real.log T)
    (hx : ∀ x ∈ X, Row T x ∧ x ≡ a [MOD D])
    (hu : Sources T D P C a X U) :
    densePairs D T (c*C/(65536*J*D)) := by
  let N := T^320
  let Y := gridY D T
  let K := shifts J
  have hcardK : K.card = J := shifts_size J
  have hkc : 0 < K.card := by rwa [hcardK]
  have hlog : 4 ≤ Real.log T := (by norm_num : (4:ℝ) ≤ 400).trans hlarge.1
  have hlog' : 0 ≤ Real.log T := by linarith
  have hd' : (0:ℝ) < D := by positivity
  have ht' : (D:ℝ) ≤ T := by exact_mod_cast hD'
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hgrid : 100*(D*N) ≤ Y := by rw [← Nat.mul_assoc]; exact grid_big hd T
  have hN : N ≤ D*N := Nat.le_mul_of_pos_left _ hd
  have hy : Y+N ≤ T^321 := le_trans (by change Y+N ≤ 4*Y;omega) hb
  have hk (l : ℕ) (h : l ∈ K) : 0 < l ∧ l ≤ T ∧ l*(40*N) ≤ Y := by
    obtain ⟨hl,_,_,hle⟩ := shift_props h
    rw [← hD] at hle
    have h1 := Nat.mul_le_mul_right N (by omega : l ≤ D)
    exact ⟨hl,by omega,by nlinarith only [h1,hgrid,Nat.zero_le (D*N)]⟩
  have hap : X ⊆ ap N D a := by
    intro x h
    obtain ⟨⟨h1,_⟩,h2⟩ := hx x h
    have h3 : x ≤ 32*N := (mem_Icc.mp h1).2
    have hn : 0 < N := by unfold N; positivity
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h2⟩
  have hod : ∀ d : ℕ, ¬ 2 ∣ d → D.Coprime d := by
    intro d h
    rw [hD]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left _
  have hU : U ⊆ Icc Y (Y+N) := fun y h => (hu.2.1 y h).1
  have hX' := size_rate ht (Nat.cast_nonneg _) hcT ht' hcard
  have hU' := size_rate ht (Nat.cast_nonneg _) hCT ht1
    (by rw [one_mul];exact hu.1 : C*(T:ℝ)^320 ≤ 1*(U.card:ℝ)*Real.log T)
  have hF := fluctuation_bound (by omega : 100 ≤ T) hS hs1 (show N = T^320 from rfl) hk hy hU hd hD' hod hap
    (fun x h => (hx _ h).1.2.1)
  have hJ' : (K.card:ℝ) ≤ T := by exact_mod_cast (hcardK.trans_le hj')
  have hJc : 1000000000000000 ≤ c*K.card := by rw [hcardK]; exact hcj
  have hN' : (N:ℝ) = (T:ℝ)^320 := by simp [N]
  rw [hN'] at hF
  have hC := rates ht hc (Nat.cast_nonneg X.card) hcard hU' hd' ht' (by positivity) hJ' hJc
    hlog (harmonicOdd_ge (by omega)) (by positivity) hF
  obtain ⟨l,hl,hl'⟩ := combine_pairs ht hR hr' hs' hkc
    (fun l h => ⟨(hk l h).1,(hk l h).2.2⟩) hy (fun x h => (hx _ h).1.1) hU
    (sizes ht hX' hU') (rate_debit ht hd hp hlog hc hPC hcard hu) hC
  let f (z : ℕ × ℕ) := (z.1 + 3*z.2, z.1)
  let W := result T D P R S X U l
  have hinj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨i,j⟩ h
    simp only [f,Prod.mk.injEq] at h ⊢
    omega
  refine ⟨l+1,W.image f,?_,?_⟩
  · rw [card_image_of_injective _ hinj,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [hcardK] at hl'
    have hC0 : 0 ≤ C := by
      have ht0 : (0:ℝ) < T := by positivity
      exact nonneg_of_mul_nonneg_left (le_trans zero_le_one hCT) ht0
    have h1 := mul_le_mul hcard hu.1 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hl'
      (show 0 ≤ (D:ℝ)*Real.log T ^ 2 by positivity)
    unfold W
    linarith only [h1,h2]
  · intro z hz
    obtain ⟨⟨x,y⟩,ht',rfl⟩ := mem_image.mp hz
    obtain ⟨hxy,hw⟩ := mem_filter.mp ht'
    obtain ⟨hx',hy'⟩ := mem_product.mp hxy
    obtain ⟨hI,hdiv,hpy,hsite⟩ := hu.2.1 y hy'
    exact turn hD ht hlarge hD' hp hP htc hb hr hs hl (hx x hx').1 (hx x hx').2
      hI hdiv hpy hsite hw



set_option maxHeartbeats 900000 in
lemma many_dense : ∃ (D : ℕ) (b : ℝ), 0 < D ∧ 0 < b ∧ ∀ᶠ T : ℕ in atTop,
    densePairs D T b := by
  obtain ⟨c,hc,hrows⟩ := rows
  obtain ⟨J,hJ⟩ := exists_nat_gt (1000000000000000 / c)
  have hj : 0 < J := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1000000000000000 / c) hJ)
  have hcj : 1000000000000000 ≤ c*J := by
    rw [mul_comm]; exact ((div_lt_iff₀ hc).mp hJ).le
  let D := 2^(J+2)
  have hd : 0 < D := by unfold D; positivity
  have hd2 : 2 ∣ D := dvd_pow_self 2 (by omega : J+2 ≠ 0)
  obtain ⟨P,hp,hP,hsq,hpc⟩ := small_density (2000000000000*(D:ℝ)^3/c)
  have hPC : 2000000000000*(D:ℝ)^3*P.totient ≤ c*P := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hpc
    rwa [mul_comm c]
  have h2p := (hP.of_dvd_right (by decide : 2 ∣ 6)).symm
  have hco : D.Coprime (3*P) :=
    ((show Nat.Coprime 2 3 by decide).mul_right h2p).pow_left _
  obtain ⟨C,hC,hsrc⟩ := sources hd hd2 hp hco hP hsq
  refine ⟨D,c*C/(65536*J*D),hd,by positivity,?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop D, eventually_ge_atTop J,
    eventually_ge_atTop P, eventually_large, hrows D hd, hsrc,
    hlog.eventually (eventually_gt_atTop ((4:ℝ)*(900*(D:ℝ))^16)),
    eventually_ge_atTop (4*(900*D)^16),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/c)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/C)),
    band_select (a := 229) (by decide) (by decide),
    band_select (a := 216) (by decide) (by decide)]
    with T ht hd' hj' hp' hl hX hu htc hbound hct hCt hr hs
  have hb : bound D T ≤ T^321 := by
    unfold bound gridY
    rw [← Nat.mul_assoc,pow_succ' T 320]
    exact Nat.mul_le_mul_right _ hbound
  obtain ⟨a,X,_,hx,hx0,hrow⟩ := hX
  have ha : a.Coprime D := by
    obtain ⟨x,hx⟩ := hx0
    obtain ⟨⟨_,hh,_⟩,hxa⟩ := hrow x hx
    rw [Nat.Coprime,← hxa.gcd_eq]
    exact hh _ (Nat.gcd_pos_of_pos_right _ hd)
      ((Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans hd') (Nat.gcd_dvd_left _ _)
  obtain ⟨U,hU⟩ := hu ((by norm_num : (4:ℝ) ≤ 400).trans hl.1) a ha X (fun x h => (hrow x h).1)
  obtain ⟨R,hR,hrb,hr',_⟩ := hr
  obtain ⟨S,hS,hsb,hs',hs1⟩ := hs
  have hct' : 1 ≤ c * T := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hct
  have hCt' : 1 ≤ C * T := by rw [mul_comm]; exact (div_le_iff₀ hC).mp hCt
  exact assemble rfl hd hj hp ht hd' hp' hj' hl htc hb hc hct' hCt' hPC hcj hR hrb hr'
    hS hsb hs' hs1 hx hrow hU



def Count : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, ∃ (M k : ℕ) (S : Finset (ℕ × ℕ)),
    0 < M ∧ η * M ^ 2 ≤ (S.card : ℝ) * Real.log M ^ 2 ∧
    ∀ z ∈ S, max N 4 ≤ z.1 ∧ z.1 ≤ M ∧ M ≤ z.1 ^ 2 ∧ Even z.1 ∧ Pattern z.1 k z.2

lemma concentrate {M k N : ℕ} {η : ℝ} {S : Finset (ℕ × ℕ)}
    (hM : 0 < M) (he : 0 < η)
    (hS : η * M ^ 2 ≤ (S.card : ℝ) * Real.log M ^ 2)
    (hs : ∀ z ∈ S, max N 4 ≤ z.1 ∧ z.1 ≤ M ∧ M ≤ z.1 ^ 2 ∧ Even z.1 ∧ Witness z.1 k z.2) :
    ∃ n ≥ max N 4, Even n ∧ Packed n (η / 64 * n) := by
  let T (n : ℕ) := S.filter fun z => z.1 = n
  have hmap : ∀ z ∈ S, z.1 ∈ Icc 1 M := by
    intro z hz
    obtain ⟨h1, h2, _⟩ := hs z hz
    exact mem_Icc.mpr ⟨by omega, h2⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hex : ∃ n ∈ Icc 1 M, η * M ≤ ((T n).card : ℝ) * Real.log M ^ 2 := by
    by_contra! hn
    have hh : ∑ n ∈ Icc 1 M, ((T n).card : ℝ) * Real.log M ^ 2 <
        ∑ _n ∈ Icc 1 M, η * M :=
      sum_lt_sum_of_nonempty ⟨M, mem_Icc.mpr ⟨hM, le_rfl⟩⟩ hn
    have ht : ∑ n ∈ Icc 1 M, (T n).card = S.card :=
      (card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := Icc 1 M) hmap).symm
    rw [← sum_mul, ← Nat.cast_sum, ht, sum_const, nsmul_eq_mul,
      show (Icc 1 M).card = M by simp] at hh
    linarith
  obtain ⟨n, _, hn⟩ := hex
  have hT : (T n).Nonempty := by
    by_contra! ht
    rw [ht, card_empty, Nat.cast_zero, zero_mul] at hn
    exact (mul_pos he hMr).not_ge hn
  obtain ⟨⟨l,x⟩, hx⟩ := hT
  obtain ⟨hxl, rfl⟩ := mem_filter.mp hx
  obtain ⟨hl, hu, hl2, hev, _⟩ := hs (l,x) hxl
  dsimp only at hl hu hl2 hev
  refine ⟨l, hl, hev, ?_⟩
  let R := (T l).image Prod.snd
  have heq : R.card = (T l).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  have hh : ∀ y ∈ R, ∃ z, Good l k y z := by
    intro y hy
    obtain ⟨⟨m,t⟩, ht, rfl⟩ := mem_image.mp hy
    obtain ⟨hts, heq'⟩ := mem_filter.mp ht
    change m = l at heq'
    subst m
    exact witness_good (hs (l,t) hts).2.2.2.2
  obtain ⟨wt, hw, hc, hv⟩ := pack (by omega : 1 ≤ l) R hh
  refine ⟨wt, hw, hc, le_trans ?_ hv⟩
  rw [heq]
  have hg := Real.log_le_log hMr (show (M : ℝ) ≤ (l : ℝ)^2 by exact_mod_cast hl2)
  rw [Real.log_pow] at hg
  push_cast at hg
  have hg' := pow_le_pow_left₀ (Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM)) hg 2
  have h₁ := mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg (α := ℝ) (T l).card)
  have h₂ := mul_le_mul_of_nonneg_left (show (l : ℝ) ≤ M by exact_mod_cast hu) he.le
  linarith only [hn, h₁, h₂]


set_option maxRecDepth 65536 in
lemma prove_count : Count := by
  obtain ⟨D,b,hd,hb,h⟩ := many_dense
  let A := 4*(900*D)^16
  have ha : 0 < A := by unfold A; positivity
  refine ⟨b/(A:ℝ)^2,by positivity,fun N => ?_⟩
  obtain ⟨T,hT,ht⟩ := (h.and (eventually_ge_atTop (max N 4))).exists
  obtain ⟨k,S,hs,hS⟩ := hT
  have ht1 : 1 ≤ T := by omega
  have h1 : T ≤ T^320 := by simpa using Nat.pow_le_pow_right ht1 (by decide : 1 ≤ 320)
  have heq : bound D T = A*T^320 := by unfold A bound gridY; rw [Nat.mul_assoc]
  have htm : T ≤ bound D T := by rw [heq]; exact h1.trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨bound D T,k,S,by omega,?_,?_⟩
  · have hl := Real.log_le_log (show (0:ℝ)<T by positivity) (by exact_mod_cast htm :
        (T:ℝ) ≤ (bound D T:ℝ))
    calc
      _ = b*((T:ℝ)^320)^2 := by
        rw [heq, Nat.cast_mul A, Nat.cast_pow T 320, mul_pow _ _ 2, ← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := hs
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast ht1)) hl 2) (by positivity)
  · intro z hz
    obtain ⟨⟨h0,h1',h2,h3⟩,h4⟩ := hS z hz
    exact ⟨ht.trans (h1.trans h0),h1',h2,h3,h4⟩

end TLS01

theorem Conjectures.TriangleLogSaving.Bg01 : (open scoped Classical in
∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let mass := fun e : (ℕ × ℕ) × (ℕ × ℕ) => Real.log e.2.1 * Real.log e.2.2
let deg := fun (B : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) =>
 ((B.filter fun e => e.2.1 = i).card, (B.filter fun e => e.2.2 = i).card)
let F := (E.powerset ×ˢ E.powerset).filter fun z =>
 Disjoint z.1 z.2 ∧ z.1.card = 2 ∧ z.2.card = 2 ∧ ∀ i ∈ J,
 deg z.1 i = deg z.2 i ∧ (deg z.1 i).1 ≤ 1 ∧ (deg z.1 i).2 ≤ 1
let cost := fun B : Finset ((ℕ × ℕ) × (ℕ × ℕ)) => ∑ e ∈ B, c e.1.1*c e.1.2
∃ wt : (Finset ((ℕ × ℕ) × (ℕ × ℕ)) × Finset ((ℕ × ℕ) × (ℕ × ℕ))) → ℝ,
 (∀ z ∈ F, 0 ≤ wt z) ∧ (∀ e ∈ E, (∑ z ∈ F, if e ∈ z.1 ∪ z.2 then wt z else 0) ≤ mass e) ∧
 δ*(n:ℝ) ≤ ∑ z ∈ F, wt z * |cost z.1-cost z.2|) := by
  obtain ⟨η, he, h⟩ := TLS01.prove_count
  refine ⟨η / 64, by positivity, fun N => ?_⟩
  obtain ⟨M,k,S,hM,hS,hs⟩ := h N
  have h' := TLS01.concentrate (N := N) (k := k) hM he hS (fun z hz => by
    obtain ⟨h1,h2,h3,h4,h5⟩ := hs z hz
    exact ⟨h1,h2,h3,h4,TLS01.pattern_witness h5⟩)
  exact h'

end
