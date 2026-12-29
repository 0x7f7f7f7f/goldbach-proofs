import Mathlib

namespace HX01
open Finset Complex
open scoped Classical

def test (q l : ℕ) := if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1

lemma test_sq (q l : ℕ) [NeZero q] :
    test q l = if IsSquare (l : ZMod q) then 0 else 1 := by
  have h : (∃ x : ℕ, x < q ∧ (x*x) % q = l % q) ↔ IsSquare (l : ZMod q) := by
    simp only [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul]
    constructor
    · rintro ⟨x, -, hx⟩
      exact ⟨x, hx.symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, x.val_lt, by rw [ZMod.natCast_zmod_val, ← hx]⟩
  simp only [test, h]

def two (u : ℕ) := if u % 8 = 1 ∨ u % 8 = 7 then 0 else 1
def three (n u : ℕ) := if (u % 4 = 1 ↔ n % 3 = 2) then 0 else 1

lemma mod3 {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 3 ≠ 0 := by
  intro he
  have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he : 3 ∣ p)
  omega

lemma test3 {q n : ℕ} (hq : q.Prime) (h : 3 < q) (hn : q % 3 = 1 ↔ n % 3 = 2) :
    test q 3 = three n q := by
  letI : Fact q.Prime := ⟨hq⟩
  have ho := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hs : IsSquare (q : ZMod 3) ↔ q % 3 = 1 := by
    rw [← ZMod.natCast_mod q 3]
    have := mod3 hq h
    rcases show q % 3 = 1 ∨ q % 3 = 2 by omega with h1|h1
    · rw [h1]
      norm_num
    · rw [h1]
      norm_num
      rintro ⟨x, hx⟩
      fin_cases x <;> revert hx <;> decide
  rw [test_sq, three]
  rcases show q % 4 = 1 ∨ q % 4 = 3 by omega with h4|h4
  · simp only [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (show 3 ≠ 2 by decide), hs, hn, h4] <;> simp
  · simp only [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (show 3 % 4 = 3 by decide)
      (by omega), hs, hn, h4] <;> simp

def sign (e t : ℕ) : ℝ := if t % 2 = e then 1 else -1

def score (n a b e r : ℕ) : ℝ :=
  let u := n % 8 + 7 - 2*r
  sign e (a * two u + b * three n u)

lemma flip (e t : ℕ) (he : e ≤ 1) : sign e (t+1) = -sign e t := by
  unfold sign
  split_ifs <;> first | omega | norm_num

set_option maxHeartbeats 3000000 in
lemma wave (n a b e : ℕ) (hn : n % 2 = 0) (ha : a ≤ 1) (hb : b ≤ 1)
    (hab : 0 < a+b) (he : e ≤ 1) :
    let w : ℂ := if a = 1 then I else -1
    let g := score n a b e
    ∀ x : ℕ, g (x % 4) = g 0 * (w^x).re + g 1 * (w^x).im := by
  intro w g x
  have hw : w^4 = 1 := by
    unfold w
    split <;> norm_num [show 4 = 2*2 by rfl, pow_mul, I_sq]
  rw [pow_eq_pow_mod x hw]
  have hx : x % 4 < 4 := Nat.mod_lt _ (by decide)
  by_cases h : a = 1
  · have shift (r : ℕ) (hr : r ≤ 1) : g (r+2) = -g r := by
      let u := n % 8 + 7 - 2*r
      let v := n % 8 + 7 - 2*(r+2)
      have h3 : three n v = three n u := by
        have hv : v % 4 = u % 4 := by unfold v u; omega
        simp only [three, hv]
      have h2 : two v = 0 ∧ two u = 1 ∨ two v = 1 ∧ two u = 0 := by
        unfold two v u
        split_ifs <;> omega
      change sign e (a * two v + b * three n v) = -sign e (a * two u + b * three n u)
      rcases h2 with ⟨hv, hu⟩|⟨hv, hu⟩ <;>
        simp [hv, hu, h3, h, Nat.add_comm 1, flip e _ he]
    have h2 : g 2 = -g 0 := shift 0 (by decide)
    have h3 : g 3 = -g 1 := shift 1 (by decide)
    interval_cases x % 4 <;> norm_num [w, h, h2, h3, I_sq, pow_succ]
  · have shift (r : ℕ) (hr : r ≤ 2) : g (r+1) = -g r := by
      let u := n % 8 + 7 - 2*r
      let v := n % 8 + 7 - 2*(r+1)
      have h3 : three n v = 0 ∧ three n u = 1 ∨ three n v = 1 ∧ three n u = 0 := by
        unfold three v u
        split_ifs <;> omega
      change sign e (a * two v + b * three n v) = -sign e (a * two u + b * three n u)
      have hf := flip e 0 he
      rcases h3 with ⟨hv, hu⟩|⟨hv, hu⟩ <;>
        simp [show a = 0 by omega, show b = 1 by omega, hv, hu, hf]
    have h1 : g 1 = -g 0 := shift 0 (by decide)
    have h2 : g 2 = -g 1 := shift 1 (by decide)
    have h3 : g 3 = -g 2 := shift 2 (by decide)
    interval_cases x % 4 <;> norm_num [w, h, h1, h2, h3]

lemma cancel (A B : Finset ℕ) (M : ℕ) (hM : 0 < M)
    (ht : ∀ t ∈ range M, ((A ×ˢ B).filter fun z => (z.1+z.2) % M = t).card = 1)
    (w : ℂ) (hw : w^M = 1) (hne : w ≠ 1) :
    (∑ x ∈ A, w^x) = 0 ∨ (∑ x ∈ B, w^x) = 0 := by
  let f := fun z : ℕ × ℕ => (z.1+z.2) % M
  have hm : ∀ z ∈ A ×ˢ B, f z ∈ range M := fun z _ => mem_range.mpr (Nat.mod_lt _ hM)
  rw [← mul_eq_zero]
  calc
    _ = ∑ z ∈ A ×ˢ B, w^(f z) := by
      rw [sum_product]
      simp only [sum_mul, mul_sum, f, ← pow_eq_pow_mod _ hw, pow_add]
      exact sum_comm
    _ = ∑ t ∈ range M, w^t := by
      rw [← sum_fiberwise_of_maps_to' hm (fun t => w^t)]
      apply sum_congr rfl
      intro t h
      simp only [sum_const, f, ht t h, one_smul]
    _ = 0 := by
      exact (mul_eq_zero.mp ((geom_sum_mul w M).trans (sub_eq_zero.mpr hw))).resolve_right
        (sub_ne_zero.mpr hne)

lemma countHits (S : Finset ℕ) (t : ℕ → ℕ) (e : ℕ) (w : ℂ) (c d : ℝ)
    (hs : ∑ x ∈ S, w^x = 0)
    (ht : ∀ x ∈ S, sign e (t x) = c * (w^x).re + d * (w^x).im) :
    S.card / 2 ≤ (S.filter fun x => t x % 2 = e).card := by
  have hz : ∑ x ∈ S, sign e (t x) = 0 := by
    rw [sum_congr rfl ht, sum_add_distrib, ← mul_sum, ← mul_sum]
    change c * (∑ x ∈ S, reCLM (w^x)) + d * (∑ x ∈ S, imCLM (w^x)) = 0
    rw [← map_sum, ← map_sum, hs]
    simp
  have hc : 2 * (((S.filter fun x => t x % 2 = e).card) : ℝ) - S.card = 0 := by
    calc
      _ = ∑ x ∈ S, sign e (t x) := by
        rw [show (((S.filter fun x => t x % 2 = e).card) : ℝ) =
          ∑ x ∈ S, if t x % 2 = e then (1 : ℝ) else 0 by rw [← sum_filter]; simp]
        rw [mul_sum, show (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) by simp, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        unfold sign
        split <;> norm_num
      _ = 0 := hz
  have hh := sub_eq_zero.mp hc
  norm_cast at hh
  omega

end HX01

set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Hx01 : (open scoped Classical in
let bit := fun (q l : ℕ) =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1
let ps := fun (k n : ℕ) => (Finset.Icc 5 (2^k/2)).filter fun p =>
  Nat.Prime p ∧ Nat.Prime (n-p)
let band := fun k : ℕ => (Finset.Ico (2^k) (2^(k+1))).filter Even
let d := fun k : ℕ => (k-2)/3
let m := fun k : ℕ => 2^(d k)
let M := fun k : ℕ => (m k)^2
let lab := fun (k p : ℕ) => p/2 % (M k)
let pair := fun (k n : ℕ) (A B : Finset ℕ) =>
  A ⊆ (ps k n).image (lab k) ∧ B ⊆ (ps k n).image (lab k) ∧
  A.card = m k ∧ B.card = m k ∧
  ∀ t ∈ Finset.range (M k), ((A ×ˢ B).filter fun z => (z.1+z.2) % (M k) = t).card = 1
let lift := fun (k n : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) =>
  ∀ x ∈ S, f x ∈ ps k n ∧ lab k (f x) = x
∀ k : ℕ, 20 ≤ k → ∀ n ∈ band k, ∀ A B : Finset ℕ, pair k n A B →
  ∀ f : ℕ → ℕ, lift k n (A ∪ B) f →
  ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → 0 < a+b → (b = 1 → ¬ 3 ∣ n) →
    ∀ e : ℕ, e ≤ 1 →
    let hit := fun (U : Finset ℕ) =>
      (U.filter fun x => (a * bit (n-f x) 2 + b * bit (n-f x) 3) % 2 = e).card
    m k / 2 ≤ hit (A ∪ B)) := by
  classical
  intro bit ps band d m M lab pair lift k hk n hn A B hp f hf a b ha hb hab hn3 e he hit
  obtain ⟨-, -, hA, hB, ht⟩ := hp
  obtain ⟨hnk, hev⟩ := Finset.mem_filter.mp hn
  have hlow := (Finset.mem_Ico.mp hnk).1
  have hbig : 2^20 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
  have h4 : 4 ∣ M k := by
    change 2^2 ∣ (2^d k)^2
    rw [← pow_mul]
    apply pow_dvd_pow
    unfold d
    omega
  have hM : 0 < M k := by unfold M m; positivity
  let w : ℂ := if a = 1 then Complex.I else -1
  have hw : w^4 = 1 := by
    unfold w
    split <;> norm_num [show 4 = 2*2 by rfl, pow_mul, Complex.I_sq]
  have hwM : w^(M k) = 1 := by
    rw [pow_eq_pow_mod _ hw, Nat.mod_eq_zero_of_dvd h4, pow_zero]
  have hw1 : w ≠ 1 := by
    unfold w
    split
    · intro h
      have := congrArg Complex.im h
      norm_num at this
    · norm_num
  obtain ⟨S, hS, hc, hz⟩ : ∃ S : Finset ℕ, S ⊆ A ∪ B ∧ S.card = m k ∧
      ∑ x ∈ S, w^x = 0 := by
    rcases HX01.cancel A B (M k) hM ht w hwM hw1 with h|h
    · exact ⟨A, Finset.subset_union_left, hA, h⟩
    · exact ⟨B, Finset.subset_union_right, hB, h⟩
  let t := fun x => a * bit (n-f x) 2 + b * bit (n-f x) 3
  let g := HX01.score n a b e
  have hs (x : ℕ) (hx : x ∈ S) : HX01.sign e (t x) = g 0 * (w^x).re + g 1 * (w^x).im := by
    refine Eq.trans ?_ (HX01.wave n a b e (Nat.even_iff.mp hev) ha hb hab he x)
    obtain ⟨hfx, hl⟩ := hf x (hS hx)
    obtain ⟨hr, hprime, hq⟩ := Finset.mem_filter.mp hfx
    obtain ⟨h5, hub⟩ := Finset.mem_Icc.mp hr
    have hq3 : 3 < n-f x := by omega
    have hodd := hprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hl4 : f x / 2 % 4 = x % 4 := by
      unfold lab at hl
      exact (Nat.mod_mod_of_dvd (f x / 2) h4).symm.trans (congrArg (fun y => y % 4) hl)
    let u := n % 8 + 7 - 2*(x % 4)
    have hu : (n-f x) % 8 = u % 8 := by unfold u; omega
    have hu4 : (n-f x) % 4 = u % 4 := by omega
    have h2 : bit (n-f x) 2 = HX01.two u := by
      let _ : Fact (n-f x).Prime := ⟨hq⟩
      change HX01.test (n-f x) 2 = _
      rw [HX01.test_sq, Nat.cast_ofNat]
      simp only [ZMod.exists_sq_eq_two_iff (show n-f x ≠ 2 by omega), hu, HX01.two]
    have h3 : b * bit (n-f x) 3 = b * HX01.three n u := by
      by_cases h : b = 1
      · have hp3 := HX01.mod3 hprime (by omega)
        have hq' := HX01.mod3 hq hq3
        have hn' : n % 3 ≠ 0 := fun heq => hn3 h (Nat.dvd_of_mod_eq_zero heq)
        have heq : (n-f x) % 3 = 1 ↔ n % 3 = 2 := by omega
        change b * HX01.test (n-f x) 3 = _
        rw [HX01.test3 hq hq3 heq]
        simp only [HX01.three, hu4]
      · simp [show b = 0 by omega]
    unfold t
    rw [h2, h3]
    rfl
  have hc' := HX01.countHits S t e w (g 0) (g 1) hz hs
  rw [hc] at hc'
  exact hc'.trans (Finset.card_le_card (Finset.filter_subset_filter _ hS))
