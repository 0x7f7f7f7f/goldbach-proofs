import Mathlib

/-!
# Classification by cyclic products

Inspired by Jaroslav Krizek's OEIS A245211 (oeis.org/A245211,
CC BY-SA 4.0 for entry content), and the Formal Conjectures Authors,
FormalConjectures/OEIS/245211.lean (Apache-2.0). See also M. A. Sugui,
Zenodo 24437886, and umaia1234/agentic-conjectures, A245211, section 5,
for prior size, parity and small-support exclusions. The earlier Goldbach
A245211SupportRegion and A245211ThreePrimes use support bounds.

The following proof rederives its preliminary ingredients in Mathlib.
The main new steps are a forced transitive matching and a residue
obstruction around this matching, and the converse classification
by products of edge labels. This leaves a primality condition at odd
lengths with at least two different prime divisors, and does not
classify the nonsquarefree case.
-/

/-!
Proper divisor moments on squarefree integers.

We first isolate the prime inventory, using only products over
distinct primes. The later argument uses the exact excess one to
control the directed graph of divisibility.
-/
namespace DivisorMoment

open Finset

def proper (n : ℕ) := ∑ d ∈ n.properDivisors, d * d.divisors.card

def total (n : ℕ) := ∑ d ∈ n.divisors, d * d.divisors.card

theorem split_total {n : ℕ} (hn : n ≠ 0) :
    total n = n * n.divisors.card + proper n := by
  have h : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  unfold total
  rw [← Nat.insert_self_properDivisors hn, sum_insert h, Nat.insert_self_properDivisors hn]
  rfl

theorem prime_data {p : ℕ} (hp : Nat.Prime p) :
    total p = 2*p+1 ∧ p.divisors.card = 2 := by
  have ne := hp.ne_one.symm
  have card : p.divisors.card = 2 := by simp [hp.divisors,ne]
  refine ⟨?_,card⟩
  rw [total,hp.divisors,sum_insert (by simpa using ne),sum_singleton,card]
  simp [mul_comm,add_comm]

theorem cofactor_coprime {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {p : ℕ} (hp : p ∈ S) : p.Coprime (∏ q ∈ S.erase p,q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes (hs _ hp) (hs _ (mem_of_mem_erase hq))).mpr
    (mem_erase.mp hq).1.symm

theorem total_mul {m n : ℕ} (h : m.Coprime n) :
    total (m*n) = total m * total n := by
  unfold total
  rw [h.divisors_mul,sum_map]
  let f (x : ℕ × ℕ) := (x.1*x.2)*(x.1*x.2).divisors.card
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, f x.val) = _
  rw [sum_attach _ f, sum_product, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have hc := h.of_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
  dsimp [f]
  rw [hc.card_divisors_mul]
  ring

theorem inventory (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    total (∏ p ∈ S, p) = (∏ p ∈ S, (2*p+1)) ∧
      (∏ p ∈ S, p).divisors.card = 2^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert p S h ih =>
    have hp := hs _ (mem_insert_self _ _)
    have hS := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ S,q) := by
      refine Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hS _ hq)).mpr ?_
      exact fun e => h (e.symm ▸ hq)
    rw [prod_insert h,prod_insert h,card_insert_of_notMem h,total_mul hc,
      hc.card_divisors_mul,(prime_data hp).1,(prime_data hp).2,
      (ih hS).1,(ih hS).2,pow_succ']
    exact ⟨rfl,rfl⟩

def Balance (S : Finset ℕ) : Prop :=
  (∏ p ∈ S, (2*p+1)) = (2^S.card+1) * ∏ p ∈ S,p

theorem balance_iff {n : ℕ} (hs : Squarefree n) :
    Balance n.primeFactors ↔ proper n = n := by
  obtain ⟨h1,h2⟩ := inventory n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rw [Nat.prod_primeFactors_of_squarefree hs] at h1 h2
  unfold Balance
  rw [← h1, Nat.prod_primeFactors_of_squarefree hs, split_total hs.ne_zero, h2,
    Nat.add_mul,one_mul,mul_comm n,add_right_inj]

end DivisorMoment

/-!
A forced matching when the normalized product has excess one.
A prime used by some other row cannot be the private partner of
this row. Removing any row strictly decreases the product below
what is needed to supply even one copy of each prime.
-/
namespace DivisorMoment

open Finset

variable {S : Finset ℕ}

def PrimeSet (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p

theorem positive_product (h : PrimeSet S) : 0 < ∏ p ∈ S, p :=
  prod_pos fun p hp => (h p hp).pos

theorem strictly_above (h : PrimeSet S) (hne : S.Nonempty) :
    2^S.card * (∏ p ∈ S,p) < ∏ p ∈ S, (2*p+1) := by
  obtain ⟨a,ha⟩ := hne
  have hl : (∏ p ∈ S.erase a, 2*p) ≤ ∏ p ∈ S.erase a, (2*p+1) :=
    prod_le_prod fun _ _ => Nat.le_succ _
  have hp : 0 < ∏ p ∈ S.erase a, 2*p :=
    prod_pos fun p hq => Nat.mul_pos (by decide) (h p (mem_of_mem_erase hq)).pos
  rw [← prod_const (s := S),← prod_mul_distrib,
    ← mul_prod_erase _ _ ha,← mul_prod_erase S (fun p => 2*p+1) ha]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp).trans_le
    (Nat.mul_le_mul_left _ hl)

theorem large_row (h : PrimeSet S) (e : Balance S) (hk : 2 ≤ S.card)
    {p : ℕ} (hp : p ∈ S) : 2^S.card+1 < 2*p+1 := by
  have hc : S.card = (S.erase p).card + 1 := (card_erase_add_one hp).symm
  have ne : (S.erase p).Nonempty := card_pos.mp (by omega)
  have ht : PrimeSet (S.erase p) := fun q hq => h q (mem_of_mem_erase hq)
  have lt := Nat.mul_lt_mul_of_pos_left (strictly_above ht ne) (show 0 < 2*p+1 by omega)
  rw [mul_prod_erase S (fun q => 2*q+1) hp,e,
    ← mul_prod_erase S (fun q => q) hp,← mul_assoc,← mul_assoc] at lt
  have hlt := Nat.lt_of_mul_lt_mul_right lt
  rw [hc, pow_succ] at hlt ⊢
  nlinarith

theorem private_prime (h : PrimeSet S) (e : Balance S) (hk : 2 ≤ S.card)
    {p : ℕ} (hp : p ∈ S) :
    ∃ q ∈ S, q ∣ 2*p+1 ∧ ¬ q ∣ ∏ r ∈ S.erase p, (2*r+1) := by
  let B := ∏ r ∈ S.erase p, (2*r+1)
  have hB : 0 < B := prod_pos fun _ _ => by omega
  have eq : (2*p+1)*B = (2^S.card+1)*∏ r ∈ S, r :=
    (mul_prod_erase S (fun r => 2*r+1) hp).trans e
  have hn : ¬ (∏ r ∈ S, r) ∣ B := by
    intro dv
    have lt := Nat.mul_lt_mul_of_pos_right (large_row h e hk hp) hB
    exact lt.not_ge (eq.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hB dv)))
  by_contra! neg
  apply hn
  apply prod_primes_dvd B (fun q hq => Nat.prime_iff.mp (h _ hq))
  intro q hq
  have hdiv : q ∣ (2*p+1)*B := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => r) hq) _
  exact (h q hq).dvd_mul.mp hdiv |>.elim (neg q hq) id

/-- The multiplicative overhead is carried by the edge labels. -/
structure Matching (S : Finset ℕ) (f d : ℕ → ℕ) : Prop where
  prime : PrimeSet S
  stays : ∀ p ∈ S, f p ∈ S
  injective : Set.InjOn f (S : Set ℕ)
  pos : ∀ p ∈ S, 0 < d p
  edge : ∀ p ∈ S, 2*p+1 = d p*f p

theorem matching (h : PrimeSet S) (e : Balance S) (hk : 2 ≤ S.card) :
    ∃ f d, Matching S f d := by
  have chooseRow (p : ℕ) : ∃ q : ℕ, p ∈ S →
      q ∈ S ∧ q ∣ 2*p+1 ∧ ¬ q ∣ ∏ r ∈ S.erase p, (2*r+1) := by
    by_cases hp : p ∈ S
    · obtain ⟨q,hq⟩ := private_prime h e hk hp
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun he => (hp he).elim⟩
  choose f hf using chooseRow
  let d (p : ℕ) := (2*p+1) / f p
  have edge (p : ℕ) (hp : p ∈ S) : 2*p+1 = d p*f p :=
    (Nat.div_mul_cancel (hf p hp).2.1).symm
  refine ⟨f,d,h,fun p hp => (hf p hp).1,?_,?_,edge⟩
  · intro p hp q hq he
    by_contra hn
    apply (hf p hp).2.2
    rw [he]
    exact dvd_trans (hf q hq).2.1
      (dvd_prod_of_mem (fun r => 2*r+1) (mem_erase.mpr ⟨Ne.symm hn,hq⟩))
  · intro p hp
    have hp' : 0 < d p*f p := (edge p hp) ▸ (by omega : 0 < 2*p+1)
    exact Nat.pos_of_mul_pos_right hp'

end DivisorMoment

/-!
Normalized excess one forces a single cycle. A proper union of
cycles would cost at least one unit of excess on each side.
-/
namespace DivisorMoment

open Finset

namespace Matching

variable {S : Finset ℕ} {f d : ℕ → ℕ} (h : Matching S f d)

include h

theorem restrict {T : Finset ℕ} (ht : T ⊆ S) (hf : ∀ p ∈ T, f p ∈ T) :
    T.image f = T := by
  have hi : Set.InjOn f (T : Set ℕ) := h.injective.mono ht
  exact eq_of_subset_of_card_le
    (image_subset_iff.mpr hf) (card_image_of_injOn hi).ge

theorem label_identity {T : Finset ℕ} (ht : T ⊆ S) (hf : ∀ p ∈ T, f p ∈ T) :
    (∏ p ∈ T, (2*p+1)) = (∏ p ∈ T, d p) * ∏ p ∈ T, p := by
  have aux : (∏ p ∈ T, f p) = ∏ p ∈ T,p := by
    calc
      _ = ∏ p ∈ T.image f, p := (prod_image (f := fun p => p) (h.injective.mono ht)).symm
      _ = _ := by rw [h.restrict ht hf]
  rw [← aux,← prod_mul_distrib]
  exact prod_congr rfl fun p hp => h.edge p (ht hp)

theorem label_product (e : Balance S) :
    ∏ p ∈ S, d p = 2^S.card+1 :=
  Nat.eq_of_mul_eq_mul_right (positive_product h.prime)
    ((h.label_identity Subset.rfl h.stays).symm.trans e)

theorem growth {T : Finset ℕ} (ht : T ⊆ S) (hf : ∀ p ∈ T, f p ∈ T)
    (ne : T.Nonempty) : 2^T.card+1 ≤ ∏ p ∈ T, d p := by
  have hlt := strictly_above (S := T) (fun p hp => h.prime p (ht hp)) ne
  rw [h.label_identity ht hf] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem connected (e : Balance S) {T : Finset ℕ} (ht : T ⊆ S)
    (hf : ∀ p ∈ T, f p ∈ T) (ne : T.Nonempty) : T = S := by
  by_contra he
  have hn : (S \ T).Nonempty := sdiff_nonempty.mpr (fun hst => he (Subset.antisymm ht hst))
  have hs : ∀ p ∈ S \ T, f p ∈ S \ T := by
    intro p hp
    obtain ⟨ps,pt⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨h.stays _ ps,?_⟩
    intro bad
    rw [← h.restrict ht hf] at bad
    obtain ⟨q,hq,eq⟩ := mem_image.mp bad
    exact pt (h.injective (ht hq) ps eq ▸ hq)
  have l := Nat.mul_le_mul (h.growth sdiff_subset hs hn) (h.growth ht hf ne)
  rw [prod_sdiff ht,h.label_product e,← card_sdiff_add_card_eq_card ht,pow_add] at l
  have a : 0 < 2^(S \ T).card := by positivity
  have b : 0 < 2^T.card := by positivity
  nlinarith

theorem orbit {a : ℕ} (e : Balance S) (ha : a ∈ S) :
    ∃ u : ℕ → ℕ, u 0 = a ∧ (∀ i, u i ∈ S) ∧ (∀ i, u (i+1) = f (u i)) ∧
      u S.card = a ∧ ∀ i, 0 < i → i < S.card → u i ≠ a := by
  let u (i : ℕ) := f^[i] a
  have uz : u 0 = a := rfl
  have us (i : ℕ) : u (i+1) = f (u i) := Function.iterate_succ_apply' f i a
  have hu (i : ℕ) : u i ∈ S := by
    induction i with
    | zero => exact ha
    | succ i ih => rw [us]; exact h.stays _ ih
  have long (m : ℕ) (hm : 0 < m) (ret : u m = a) : S.card ≤ m := by
    let T := (range m).image u
    have act (i : ℕ) (hi : i < m) : u i ∈ T := mem_image_of_mem u (mem_range.mpr hi)
    have ht : T ⊆ S := image_subset_iff.mpr fun i _ => hu i
    have ht' : ∀ p ∈ T, f p ∈ T := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      rw [← us]
      rcases lt_or_eq_of_le (show i+1 ≤ m from mem_range.mp hi) with hl|he
      · exact act _ hl
      · rw [he,ret,← uz]
        exact act _ hm
    have he := h.connected e ht ht' ⟨_,act _ hm⟩
    rw [← he,← card_range m]
    exact card_image_le
  refine ⟨u,uz,hu,us,?_,fun i hi hk ret => (not_le_of_gt hk (long i hi ret))⟩
  have back (i t : ℕ) (hit : u i = u (i+t)) : u t = a := by
    induction i with
    | zero => rw [zero_add] at hit; exact hit.symm
    | succ i ih =>
      rw [Nat.succ_add,us,us (i+t)] at hit
      exact ih (h.injective (hu _) (hu _) hit)
  have liftHit (i j : ℕ) (ij : i < j) (hj : j ∈ range (S.card+1))
      (hit : u i = u j) : u S.card = a := by
    have hr := back i (j-i) (by rwa [Nat.add_sub_of_le ij.le])
    have hl := long _ (by omega) hr
    have hmax := mem_range.mp hj
    rwa [show S.card = j-i by omega]
  obtain ⟨i,hi,j,hj,ne,hit⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (S.card+1)) (t := S) (by simp) (f := u) (fun i _ => hu i)
  rcases lt_or_gt_of_ne ne with le|ge
  · exact liftHit _ _ le hj hit
  · exact liftHit _ _ ge hi hit.symm

end Matching
end DivisorMoment

/-!
Arithmetic of the labels of a balanced cycle. For k a power of
a prime r every prime factor of 2^k+1 except 3 has order obstruction
forcing it to be 1 modulo r. This works with even k as well.
-/
namespace DivisorMoment

theorem label_prime {l r a : ℕ} (hl : Nat.Prime l) (hr : Nat.Prime r)
    (h : l ∣ 2^(r^a)+1) (hn : l ≠ 3) : l ≡ 1 [MOD r] := by
  suffices r ∣ l-1 by
    obtain ⟨c,hc⟩ := this
    rw [show l = 1+c*r by rw [mul_comm c,← hc]; have := hl.pos; omega]
    simp [Nat.ModEq]
  by_contra hnd
  have cp : Nat.Coprime (r^a) (l-1) := (hr.coprime_iff_not_dvd.mpr hnd).pow_left a
  have : Fact l.Prime := ⟨hl⟩
  have hpow : (2:ZMod l)^(r^a)+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
  have he : (4:ZMod l)^(r^a) = 1 := by
    rw [show (4:ZMod l) = 2*2 by norm_num,mul_pow,eq_neg_of_add_eq_zero_left hpow]
    simp
  have ne : (4:ZMod l) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (pow_pos hr.pos a).ne'] at he
    exact zero_ne_one he
  have ord : orderOf (4:ZMod l) ∣ 1 := by
    rw [← cp.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne))
  have hz : (3:ZMod l) = 0 := by
    have hh := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ord)
    linear_combination hh
  have hv : l ∣ 3 := (ZMod.natCast_eq_zero_iff 3 l).mp (by simpa using hz)
  exact hn ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hv)

theorem label_mod {r a d : ℕ} (hr : Nat.Prime r)
    (hd : d ∣ 2^(r^a)+1) (h3 : ¬3 ∣ d) : d ≡ 1 [MOD r] := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hone : d = 1
    · rw [hone]
    obtain ⟨l,hl,hl'⟩ := Nat.exists_prime_and_dvd hone
    have hd' := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
    obtain ⟨b,rfl⟩ := hl'
    have hb := Nat.pos_of_mul_pos_left hd'
    have hne : l ≠ 3 := fun h => h3 (h ▸ dvd_mul_right l b)
    have he := label_prime hl hr (dvd_trans (dvd_mul_right l b) hd) hne
    have hi := ih b (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hl.one_lt hb)
      (dvd_trans (dvd_mul_left b l) hd) (fun h => h3 (dvd_mul_of_dvd_right h l))
    simpa using he.mul hi

theorem frobenius {r : ℕ} (hr : Nat.Prime r) (a x : ℕ) : x^(r^a) ≡ x [MOD r] := by
  have : Fact r.Prime := ⟨hr⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]

theorem three_test {k : ℕ} : 3 ∣ 2^k+1 ↔ k % 2 = 1 := by
  have h : 2^k ≡ 2^(k % 2) [MOD 3] := by
    conv_lhs => rw [← Nat.mod_add_div k 2,pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (2^(k % 2))).mul
      ((show 2^2 ≡ 1 [MOD 3] by decide).pow (k/2))
  unfold Nat.ModEq at h
  rcases (show k % 2=0 ∨ k % 2=1 by omega) with hz|hz <;> rw [hz] at h <;> norm_num at h <;> omega

theorem nine_test {k : ℕ} (ho : k % 2=1) (ht : ¬3 ∣ k) : ¬9 ∣ 2^k+1 := by
  have h : 2^k ≡ 2^(k % 6) [MOD 9] := by
    conv_lhs => rw [← Nat.mod_add_div k 6,pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (2^(k % 6))).mul
      ((show 2^6 ≡ 1 [MOD 9] by decide).pow (k/6))
  unfold Nat.ModEq at h
  rcases (show k % 6=1 ∨ k % 6=5 by omega) with hz|hz <;> rw [hz] at h <;> norm_num at h <;> omega

end DivisorMoment

/-!
A residue class obstruction modulo three, and a rigidity phenomenon
when the cardinality is a power of three.
-/
namespace DivisorMoment

open Finset

variable {S : Finset ℕ}

theorem big_prime (h : PrimeSet S) (e : Balance S) (hk : 2 ≤ S.card) {p} (hp : p ∈ S) :
    S.card < p := by
  have aux (k : ℕ) (hk : 1 ≤ k) : 2*k ≤ 2^k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k = 0
      · simp [he]
      rw [pow_succ]
      specialize ih (by omega)
      omega
  have := aux _ (by omega : 1 ≤ S.card)
  have := large_row h e hk hp
  omega

theorem prod_mod_one {r : ℕ} {d : ℕ → ℕ} (h : ∀ p ∈ S, d p ≡ 1 [MOD r]) :
    ∏ p ∈ S, d p ≡ 1 [MOD r] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p S hn ih =>
    rw [prod_insert hn]
    simpa using (h p (mem_insert_self _ _)).mul (ih fun q hq => h q (mem_insert_of_mem hq))

namespace Matching

variable {f d : ℕ → ℕ} (h : Matching S f d) (e : Balance S) (hk : 3 ≤ S.card)
include h e

theorem share {p : ℕ} (hp : p ∈ S) : d p ∣ 2^S.card+1 :=
  h.label_product e ▸ dvd_prod_of_mem d hp

include hk

theorem prime_residue {p : ℕ} (hp : p ∈ S) : p % 3 = 1 ∨ p % 3 = 2 := by
  have hi := big_prime h.prime e (by omega) hp
  have hd : ¬3 ∣ p := by
    rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three (h.prime _ hp)]
    omega
  omega

theorem odd : S.card % 2 = 1 := by
  by_contra hb
  have absent : ¬3 ∣ 2^S.card+1 := mt three_test.mp hb
  have all (p : ℕ) (hp : p ∈ S) : p % 3 = 2 := by
    rcases h.prime_residue e hk hp with h1|h2
    · have dv : 3 ∣ 2*p+1 := by omega
      rw [h.edge p hp] at dv
      rcases Nat.prime_three.dvd_mul.mp dv with hd|hf
      · exact (absent (dvd_trans hd (h.share e hp))).elim
      have := h.prime_residue e hk (h.stays p hp)
      omega
    · exact h2
  have one (p : ℕ) (hp : p ∈ S) : d p ≡ 1 [MOD 3] := by
    have he : 2*p+1 ≡ d p * f p [MOD 3] := (h.edge p hp) ▸ Nat.ModEq.refl _
    have hm := all p hp
    unfold Nat.ModEq at he ⊢
    rw [Nat.mul_mod (d p),all _ (h.stays _ hp)] at he
    omega
  have hp := prod_mod_one one
  rw [h.label_product e] at hp
  have hn : 2^S.card ≡ 1 [MOD 3] := by
    rw [show S.card = 2 * (S.card/2) by omega,pow_mul]
    simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow (S.card/2)
  unfold Nat.ModEq at hp hn
  omega

theorem exceptional : ∃ p ∈ S, 3 ∣ d p := by
  have hd : 3 ∣ ∏ p ∈ S,d p := (h.label_product e).symm ▸ three_test.mpr (h.odd e hk)
  by_contra! bad
  exact Nat.prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right
    (fun p hp => Nat.prime_three.coprime_iff_not_dvd.mpr (bad p hp))) hd

theorem no_three_power (a : ℕ) (hs : S.card = 3^a) : False := by
  let T := S.filter fun p => p % 3=2
  have ht : T ⊆ S := filter_subset _ _
  have hm : ∀ p ∈ T, f p ∈ T := by
    intro p hp
    obtain ⟨ps,p2⟩ := mem_filter.mp hp
    have h3 : ¬3 ∣ d p := by
      intro hd
      have hv := dvd_mul_of_dvd_left hd (f p)
      rw [← h.edge _ ps] at hv
      omega
    have hy := label_mod Nat.prime_three (show d p ∣ 2^(3^a)+1 by rw [← hs]; exact h.share e ps) h3
    have he := congrArg (· % 3) (h.edge _ ps)
    change (2*p+1) % 3 = (d p * f p) % 3 at he
    change d p % 3 = 1 at hy
    rw [Nat.mul_mod (d p),hy,one_mul,Nat.mod_mod] at he
    exact mem_filter.mpr ⟨h.stays _ ps, by omega⟩
  have ne : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' ne
  have hp : p ∈ S := S.min'_mem ne
  have hl : p ≤ f p := S.min'_le _ (h.stays _ hp)
  have h2 : p % 3 = 2 := by
    rcases h.prime_residue e hk hp with h1|h2
    · have dv : 3 ∣ 2*p+1 := by omega
      rw [h.edge p hp] at dv
      rcases Nat.prime_three.dvd_mul.mp dv with hd|hf
      · have hb := Nat.le_of_dvd (h.pos _ hp) hd
        have hu := Nat.mul_le_mul hb hl
        have := big_prime h.prime e (by omega) hp
        have := h.edge _ hp
        omega
      have := h.prime_residue e hk (h.stays _ hp)
      omega
    · exact h2
  have he := h.connected e ht hm ⟨p,mem_filter.mpr ⟨hp,h2⟩⟩
  obtain ⟨q,hq,hd⟩ := h.exceptional e hk
  have q2 : q % 3 = 2 := (mem_filter.mp (show q ∈ T by rw [he]; exact hq)).2
  have hv := dvd_mul_of_dvd_left hd (f q)
  rw [← h.edge _ hq] at hv
  omega

end Matching
end DivisorMoment

/-!
One exceptional label of residue three, all other labels of residue one.
The last ordinary step must come from a prime divisible by r.
-/
namespace DivisorMoment.Matching

open Finset

variable {S : Finset ℕ} {f d : ℕ → ℕ} (h : Matching S f d) (e : Balance S)
include h e

theorem one_exception {r : ℕ} (hr : r.Prime) (hr' : 2 < r)
    (hk : 2 ≤ S.card) (hle : r ≤ S.card) (hf : 2^S.card ≡ 2 [MOD r])
    {a : ℕ} (ha : a ∈ S) (he : d a ≡ 3 [MOD r])
    (hreg : ∀ p ∈ S, p ≠ a → d p ≡ 1 [MOD r]) : False := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨u,uz,hu,us,uret,hn⟩ := h.orbit e ha
  let x (i : ℕ) : ZMod r := u i
  have hcast (p v : ℕ) (hp : p ∈ S) (hc : d p ≡ v [MOD r]) :
      2*(p:ZMod r)+1 = (v:ZMod r)*f p := by
    rw [← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc]
    simpa using congrArg (fun n : ℕ => (n:ZMod r)) (h.edge p hp)
  have ex : 2*x 0+1 = 3*x 1 := by
    simpa [x,show u 1 = f a by rw [us 0,uz],uz] using hcast a 3 ha he
  have reg (i : ℕ) (hi : 0 < i) (hl : i < S.card) : 2*x i+1 = x (i+1) := by
    simpa [x,us i] using hcast _ 1 (hu i) (hreg _ (hu i) (hn i hi hl))
  have pow (i : ℕ) (hi : i < S.card) : x (i+1)+1 = 2^i * (x 1+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc,← ih (by omega),← reg (i+1) (by omega) hi]
      ring
  have hx : x S.card = x 0 := by simp [x,uret,uz]
  have h2 : (2:ZMod r) ≠ 0 := by
    have : ¬r ∣ 2 := fun l => (not_le_of_gt hr' (Nat.le_of_dvd (by decide) l))
    simpa using mt (ZMod.natCast_eq_zero_iff 2 r).mp this
  have hpow : (2:ZMod r)^S.card = 2 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hf
  have step : S.card-1+1 = S.card := by omega
  have h0 : x 0 = x 1 := by
    have t := congrArg (fun z : ZMod r => 2*z) (pow (S.card-1) (by omega))
    rw [step,hx,← mul_assoc,← pow_succ',step,hpow] at t
    exact add_right_cancel (mul_left_cancel₀ h2 t)
  have last := reg (S.card-1) (by omega) (by omega)
  rw [step,hx] at last
  have hz : (2:ZMod r) * x (S.card-1) = 0 := by
    linear_combination last - ex + 3*h0
  have hv : r ∣ u (S.card-1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_left h2)
  have hh := (Nat.prime_dvd_prime_iff_eq hr (h.prime _ (hu _))).mp hv
  have := big_prime h.prime e hk (hu (S.card-1))
  omega

theorem no_prime_power (hk : 3 ≤ S.card)
    {r a : ℕ} (hr : Nat.Prime r) (hs : S.card = r^a) : False := by
  have ho := h.odd e hk
  have ha : a ≠ 0 := by intro he; rw [he,pow_zero] at hs; omega
  have hr2 : r ≠ 2 := by
    intro he
    have hm : 2 ∣ S.card := by rw [hs,he]; exact dvd_pow_self _ ha
    omega
  by_cases hr3 : r = 3
  · subst r; exact h.no_three_power e hk _ hs
  have ht : ¬3 ∣ S.card := by
    rw [hs]
    exact fun hv => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
      (Nat.prime_three.dvd_of_dvd_pow hv)).symm
  have h9 := nine_test ho ht
  obtain ⟨p,hp,hd⟩ := h.exceptional e hk
  have hmod (v : ℕ) (hv : v ∣ 2^S.card+1) (h3 : ¬3 ∣ v) : v ≡ 1 [MOD r] := by
    rw [hs] at hv
    exact label_mod hr hv h3
  have hle : r ≤ S.card := hs ▸ Nat.le_self_pow ha r
  have hf : 2^S.card ≡ 2 [MOD r] := by rw [hs]; exact frobenius hr _ _
  apply h.one_exception e hr (by have := hr.two_le; omega) (by omega) hle hf hp
  · obtain ⟨b,hb⟩ := hd
    have hb' := h.share e hp
    rw [hb] at hb' ⊢
    have nt : ¬3 ∣ b := fun h3 => h9 (dvd_trans (mul_dvd_mul_left 3 h3) hb')
    simpa using (hmod _ (dvd_trans (dvd_mul_left b 3) hb') nt).mul_left 3
  · intro q hq hne
    apply hmod _ (h.share e hq)
    intro hdq
    have hd' : 3 ∣ ∏ q ∈ S.erase p, d q :=
      dvd_trans hdq (dvd_prod_of_mem d (mem_erase.mpr ⟨hne,hq⟩))
    apply h9
    rw [← h.label_product e,← mul_prod_erase _ _ hp]
    exact Nat.mul_dvd_mul hd hd'

end DivisorMoment.Matching

namespace DivisorMoment

theorem card_constraints {S : Finset ℕ} (h : PrimeSet S) (e : Balance S)
    (hk : 3 ≤ S.card) :
    S.card % 2 = 1 ∧ ∀ r a : ℕ, Nat.Prime r → S.card ≠ r^a := by
  obtain ⟨f,d,hm⟩ := matching h e (by omega)
  exact ⟨hm.odd e hk,fun _ _ hr => hm.no_prime_power e hk hr⟩

end DivisorMoment

/-!
Resolving small cardinalities and isolating the remaining case.
-/
namespace DivisorMoment

open Finset

theorem small {S : Finset ℕ} (h : PrimeSet S) (e : Balance S)
    (hk : S.card ≤ 2) : ∏ p ∈ S,p = 21 := by
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0|h1|h2
  · have := card_eq_zero.mp h0
    simp [Balance,this] at e
  · obtain ⟨p,hp⟩ := card_eq_one.mp h1
    have := (h _ (show p ∈ S by simp [hp])).two_le
    simp [Balance,hp] at e
    omega
  · obtain ⟨p,q,hn,hpq⟩ := card_eq_two.mp h2
    have bp := big_prime h e h2.ge (show p ∈ S by simp [hpq])
    have bq := big_prime h e h2.ge (show q ∈ S by simp [hpq])
    obtain ⟨a,ha⟩ : ∃ a : ℕ, p = a+2 := ⟨p-2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b : ℕ, q = b+2 := ⟨q-2,by omega⟩
    unfold Balance at e
    rw [h2,hpq] at e
    rw [hpq]
    simp only [prod_insert (show p ∉ ({q} : Finset ℕ) by simpa using hn),prod_singleton] at e ⊢
    rw [ha,hb] at e ⊢
    have he : a*b = 5 := by nlinarith
    have h5 : Nat.Prime 5 := by decide
    rcases (Nat.dvd_prime h5).mp (show a ∣ 5 from ⟨b,he.symm⟩) with eq|eq <;>
      rw [eq] at he ⊢ <;> omega

theorem fixed_twenty_one : proper 21 = 21 := by
  have h : PrimeSet {3,7} := by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl <;> decide
  have ht := (inventory {3,7} h).1
  have hc := (inventory {3,7} h).2
  norm_num at ht hc
  rw [split_total (by decide),hc] at ht
  omega

theorem squarefree_obstruction {n : ℕ} (h : Squarefree n) (e : proper n = n)
    (hne : n ≠ 21) :
    3 ≤ n.primeFactors.card ∧ n.primeFactors.card % 2 = 1 ∧
      ∀ r a : ℕ, Nat.Prime r → n.primeFactors.card ≠ r^a := by
  have hp : PrimeSet n.primeFactors := fun _ hu => (Nat.mem_primeFactors.mp hu).1
  have hb := (balance_iff h).mpr e
  have hk : 3 ≤ n.primeFactors.card := by
    by_contra he
    have hit := small hp hb (by omega)
    rw [Nat.prod_primeFactors_of_squarefree h] at hit
    exact hne hit
  exact ⟨hk,card_constraints hp hb hk⟩

theorem squarefree_rigidity {n : ℕ} (h : Squarefree n)
    (hk : n.primeFactors.card % 2 = 0 ∨
      ∃ r a : ℕ, Nat.Prime r ∧ n.primeFactors.card = r^a) :
    proper n = n ↔ n = 21 := by
  refine ⟨fun he => ?_,fun hn => hn ▸ fixed_twenty_one⟩
  by_contra hne
  obtain ⟨_,ho,hp⟩ := squarefree_obstruction h he hne
  rcases hk with he | ⟨r,a,hr,ha⟩
  · omega
  · exact hp r a hr ha

end DivisorMoment

/-!
# Cyclic words of excess one

For any radix r > 0 and any k-periodic list of positive integers
of product r^k+1 there is a unique periodic list x satisfying
b_i x_{i+1} = r x_i + 1. The entries of x are all distinct.
-/
namespace CyclicWeights

open Finset

def weight (b : ℕ → ℕ) (i j : ℕ) : ℕ := ∏ s ∈ range j, b (i+s)

def value (r : ℕ) (b : ℕ → ℕ) (i t : ℕ) : ℕ :=
  ∑ j ∈ range t, r^(t-1-j) * weight b i j

variable {r k : ℕ} {b x : ℕ → ℕ}

theorem weight_step (b : ℕ → ℕ) (i j : ℕ) :
    weight b i (j+1) = weight b i j * b (i+j) :=
  prod_range_succ _ _

theorem weight_first (b : ℕ → ℕ) (i j : ℕ) :
    weight b i (j+1) = b i * weight b (i+1) j := by
  rw [weight,prod_range_succ',weight,mul_comm]
  simp only [add_zero]
  congr 1
  exact prod_congr rfl fun s _ => congrArg b (by omega)

theorem value_step (r : ℕ) (b : ℕ → ℕ) (i t : ℕ) :
    value r b i (t+1) = r * value r b i t + weight b i t := by
  unfold value
  rw [sum_range_succ,mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show t-j=t-1-j+1 by omega,pow_succ',mul_assoc]

theorem value_first (r : ℕ) (b : ℕ → ℕ) (i t : ℕ) :
    value r b i (t+1) = b i * value r b (i+1) t + r^t := by
  rw [value,sum_range_succ',value,mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_zero,show weight b i 0 = 1 by simp [weight],mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [weight_first,show t-(j+1)=t-1-j by omega]
  ring

theorem iterate (h : ∀ i, b i * x (i+1) = r * x i + 1) (i t : ℕ) :
    weight b i t * x (i+t) = r^t * x i + value r b i t := by
  induction t with
  | zero => simp [weight,value]
  | succ t ih =>
    rw [weight_step,← add_assoc,mul_assoc,h,value_step,pow_succ']
    rw [mul_add,mul_one,mul_left_comm,ih]
    ring

theorem value_pos (hr : 0 < r) (b : ℕ → ℕ) (i : ℕ) {t : ℕ} (ht : 0 < t) :
    0 < value r b i t := by
  cases t with
  | zero => omega
  | succ t => rw [value_first]; exact Nat.add_pos_right _ (pow_pos hr _)

structure Word (r k : ℕ) (b : ℕ → ℕ) : Prop where
  radix : 0 < r
  pos : ∀ i, 0 < b i
  period : ∀ i, b (i+k) = b i
  cost : (∏ i ∈ range k,b i) = r^k+1

namespace Word

variable (w : Word r k b)
include w

theorem rotate (i : ℕ) : weight b i k = r^k+1 := by
  induction i with
  | zero => simpa [weight] using w.cost
  | succ i ih =>
    apply Nat.eq_of_mul_eq_mul_left (w.pos i)
    rw [← weight_first,weight_step,ih,w.period,mul_comm]

theorem edge (i : ℕ) :
    b i * value r b (i+1) k = r * value r b i k + 1 := by
  have h := (value_first r b i k).symm.trans (value_step r b i k)
  rw [w.rotate] at h
  omega

theorem cyclic (i : ℕ) : value r b (i+k) k = value r b i k := by
  unfold value
  apply sum_congr rfl
  intro j _
  congr 1
  apply prod_congr rfl
  intro t _
  rw [show i+k+t=i+t+k by omega,w.period]

theorem unique (h : ∀ i, b i * x (i+1) = r * x i + 1) (hp : ∀ i, x (i+k) = x i)
    (i : ℕ) : x i = value r b i k := by
  have e := iterate h i k
  rw [w.rotate,hp,Nat.add_mul,one_mul] at e
  exact Nat.add_left_cancel e

theorem distinct (h : ∀ i, b i * x (i+1) = r * x i + 1) (hp : ∀ i, x (i+k) = x i)
    {i j : ℕ} (hij : i < j) (hji : j < i+k) : x i ≠ x j := by
  intro he
  have lt (a t : ℕ) (ht : 0 < t) (eq : x (a+t) = x a) : r^t+1 ≤ weight b a t := by
    have g := iterate h a t
    rw [eq] at g
    have hh := value_pos w.radix b a ht
    apply Nat.lt_of_mul_lt_mul_right
    exact (show r^t*x a < weight b a t*x a by omega)
  have hu := lt i (j-i) (by omega) (by rw [Nat.add_sub_of_le hij.le,he])
  have hv := lt j (i+k-j) (by omega) (by rw [Nat.add_sub_of_le hji.le,hp,he])
  have mul : weight b i (j-i) * weight b j (i+k-j) = r^k+1 := by
    have aux (u v : ℕ) : weight b i (u+v) = weight b i u * weight b (i+u) v := by
      simp [weight,prod_range_add,add_assoc]
    have hm := aux (j-i) (i+k-j)
    rw [show j-i+(i+k-j)=k by omega, Nat.add_sub_of_le hij.le,w.rotate] at hm
    exact hm.symm
  have l := Nat.mul_le_mul hu hv
  rw [mul,show r^k=r^(j-i)*r^(i+k-j) by rw [← pow_add]; congr 1; omega] at l
  have h1 := pow_pos w.radix (j-i)
  simp only [Nat.add_mul,mul_add,one_mul,mul_one] at l
  omega

theorem injective : Set.InjOn (fun i => value r b i k) (range k : Set ℕ) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (w.distinct (x := fun a => value r b a k) w.edge w.cyclic lt (by omega) he).elim
  · exact eq
  · exact (w.distinct (x := fun a => value r b a k) w.edge w.cyclic lt (by omega) he.symm).elim

end Word
end CyclicWeights

/-!
# Factorization of the excess and the inverse problem

At a fixed length k a finite list of words, independent of n,
parametrizes all the potential squarefree fixed points.
-/
namespace DivisorMoment

open Finset CyclicWeights

variable {S : Finset ℕ} {k : ℕ} {b : ℕ → ℕ}

def spectrum (k : ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  (range k).image (fun i => value 2 b i k)

theorem realize (h : PrimeSet S) (e : Balance S) (hk : 2 ≤ S.card) :
    ∃ b, Word 2 S.card b ∧ S = spectrum S.card b := by
  obtain ⟨f,d,hf⟩ := matching h e hk
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨u,uz,hu,us,ur,_⟩ := hf.orbit e ha
  have cyc (i : ℕ) : u (i+S.card) = u i := by
    induction i with
    | zero => rw [zero_add,ur,uz]
    | succ i ih => rw [Nat.succ_add,us (i+S.card),ih,us]
  have he : (range S.card).image u = S := by
    apply hf.connected e (image_subset_iff.mpr fun i _ => hu i)
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      rw [← us]
      rcases lt_or_eq_of_le (show i+1 ≤ S.card from mem_range.mp hi) with hi'|hi'
      · exact mem_image_of_mem u (mem_range.mpr hi')
      rw [hi',ur,← uz]
      exact mem_image_of_mem u (mem_range.mpr (by omega))
    · exact ⟨_,mem_image_of_mem u (mem_range.mpr (by omega : 0 < S.card))⟩
  have hu' : Set.InjOn u (range S.card : Set ℕ) := card_image_iff.mp (by rw [he,card_range])
  let b (i : ℕ) := d (u i)
  have hd : Word 2 S.card b := by
    refine ⟨by decide,fun i => hf.pos _ (hu i),fun i => congrArg d (cyc i),?_⟩
    calc
      _ = ∏ x ∈ (range S.card).image u,d x := (prod_image hu').symm
      _ = _ := by rw [he,hf.label_product e]
  have edge (i : ℕ) : b i * u (i+1) = 2*u i+1 := by
    rw [us]; exact (hf.edge _ (hu i)).symm
  have hu'' : u = fun i => value 2 b i S.card := funext (hd.unique edge cyc)
  exact ⟨b,hd,by rw [hu''] at he; exact he.symm⟩

theorem recovered (w : Word 2 k b) : Balance (spectrum k b) := by
  let x (i : ℕ) := value 2 b i k
  have hi : Set.InjOn x (range k : Set ℕ) := w.injective
  have hp : ∏ i ∈ range k, x (i+1) = ∏ i ∈ range k, x i := by
    have hz := w.cyclic 0
    rw [zero_add] at hz
    have hpos : 0 < x 0 := by
      have hk : 0 < k := by
        by_contra! hb
        have := w.cost
        simp [show k=0 by omega] at this
      exact value_pos (by decide) _ _ hk
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← prod_range_succ' x,prod_range_succ,show x k = x 0 from hz]
  unfold Balance spectrum
  rw [card_image_of_injOn hi,card_range,prod_image hi,prod_image hi]
  change (∏ i ∈ range k, (2*x i+1)) = (2^k+1) * ∏ i ∈ range k,x i
  calc
    _ = ∏ i ∈ range k,b i * x (i+1) := prod_congr rfl fun i _ => (w.edge i).symm
    _ = _ := by rw [prod_mul_distrib,w.cost,hp]

def admissible (k : ℕ) : Prop :=
  3 ≤ k ∧ k % 2=1 ∧ ∀ r a : ℕ, Nat.Prime r → k ≠ r^a

theorem classification (n : ℕ) :
    Squarefree n ∧ proper n = n ↔
    n = 21 ∨ ∃ k, admissible k ∧ ∃ b, Word 2 k b ∧
      (∀ i < k, (value 2 b i k).Prime) ∧ n = ∏ i ∈ range k, value 2 b i k := by
  constructor
  · rintro ⟨hs,he⟩
    by_cases eq : n = 21
    · exact Or.inl eq
    have ha := squarefree_obstruction hs he eq
    have hp : PrimeSet n.primeFactors := fun _ h => (Nat.mem_primeFactors.mp h).1
    obtain ⟨b,hw,hb⟩ := realize hp ((balance_iff hs).mpr he) (le_trans (by decide) ha.1)
    refine Or.inr ⟨_,ha,b,hw,?_,?_⟩
    · intro i hi
      rw [hb] at hp
      exact hp _ ( mem_image_of_mem (fun j => value 2 b j n.primeFactors.card)
        (mem_range.mpr hi))
    · calc
        n = ∏ p ∈ n.primeFactors,p := (Nat.prod_primeFactors_of_squarefree hs).symm
        _ = ∏ p ∈ spectrum n.primeFactors.card b,p :=
          congrArg (fun t : Finset ℕ => ∏ p ∈ t,p) hb
        _ = _ := prod_image hw.injective
  · rintro (rfl|⟨k,_,b,hw,hp,rfl⟩)
    · exact ⟨by
        have h : PrimeSet {3,7} := by
          intro p hp
          simp at hp
          rcases hp with rfl|rfl <;> decide
        have := Nat.squarefree_prod_primeFactors (∏ p ∈ ({3,7}:Finset ℕ),p)
        rw [Nat.primeFactors_prod h] at this
        norm_num at this
        exact this,fixed_twenty_one⟩
    have hs : PrimeSet (spectrum k b) := by
      intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hp i (mem_range.mp hi)
    have he : ∏ p ∈ spectrum k b, p = ∏ i ∈ range k, value 2 b i k := prod_image hw.injective
    rw [← he]
    have hsf : Squarefree (∏ p ∈ spectrum k b,p) := by
      have := Nat.squarefree_prod_primeFactors (∏ p ∈ spectrum k b,p)
      rwa [Nat.primeFactors_prod hs] at this
    refine ⟨hsf,(balance_iff hsf).mp ?_⟩
    rw [Nat.primeFactors_prod hs]
    exact recovered hw

theorem prime_word_iff : (by
  classical
  exact
    ∀ n : ℕ, (Squarefree n ∧ (∑ d ∈ n.properDivisors, d*d.divisors.card) = n) ↔
      n = 21 ∨ ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧
        (∀ r a : ℕ, Nat.Prime r → k ≠ r^a) ∧
        ∃ b : ℕ → ℕ, (∀ i, 0 < b i) ∧ (∀ i, b (i+k) = b i) ∧
          (∏ i ∈ Finset.range k, b i) = 2^k+1 ∧
          let x := fun i => ∑ j ∈ Finset.range k,
            2^(k-1-j) * ∏ s ∈ Finset.range j, b (i+s)
          (∀ i < k, Nat.Prime (x i)) ∧ n = ∏ i ∈ Finset.range k, x i) := by
  intro n
  apply (classification n).trans
  apply or_congr_right
  apply exists_congr
  intro k
  constructor
  · rintro ⟨⟨h1,h2,h3⟩,b,hw,hb⟩
    exact ⟨h1,h2,h3,b,hw.pos,hw.period,hw.cost,hb⟩
  · rintro ⟨h1,h2,h3,b,hp,ht,hd,hb⟩
    exact ⟨⟨h1,h2,h3⟩,b,⟨by decide,hp,ht,hd⟩,hb⟩

end DivisorMoment

theorem Conjectures.Oeis.A245211CyclicMoments : (by
  classical
  exact
    ∀ n : ℕ, (Squarefree n ∧ (∑ d ∈ n.properDivisors, d*d.divisors.card) = n) ↔
      n = 21 ∨ ∃ k : ℕ, 3 ≤ k ∧ k % 2 = 1 ∧
        (∀ r a : ℕ, Nat.Prime r → k ≠ r^a) ∧
        ∃ b : (ℕ → ℕ), (∀ i, 0 < b i) ∧ (∀ i, b (i+k) = b i) ∧
          (∏ i ∈ Finset.range k, b i) = 2^k+1 ∧
          let x := fun i => ∑ j ∈ Finset.range k,
            2^(k-1-j) * ∏ s ∈ Finset.range j, b (i+s)
          (∀ i < k, Nat.Prime (x i)) ∧ n = ∏ i ∈ Finset.range k, x i) :=
  DivisorMoment.prime_word_iff
