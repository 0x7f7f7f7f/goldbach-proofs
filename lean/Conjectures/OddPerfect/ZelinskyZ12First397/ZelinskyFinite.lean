import Mathlib
import Conjectures.OddPerfect.ZelinskyZ01
import Conjectures.OddPerfect.ZelinskyZ02
import Conjectures.OddPerfect.ZelinskyZ06

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/- Auxiliary estimates used by the interval checks.
   Z01, Z02 and Z06 imported from CGandGameEngineLearner/goldbach-proofs
   at f0e308466cd828fef25f4eb8aa162e6b3126ecd8 under Apache-2.0.
   The optional initial support interface does not assume Z11 in the bound below. -/

namespace Z12Reduce

open scoped Classical
open UniqueFactorizationMonoid

def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

def Primitive (n : ℕ) := 2*n ≤ sigma n ∧ ∀ d ∈ n.properDivisors, sigma d < 2*d

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def P (n p : ℕ) := p^(n.factorization p+1)

def Target : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → Primitive n →
    ∃ p ∈ n.primeFactors, P n p < 2*rad n

def First (I U : Finset ℕ) (j : ℕ) : Prop :=
  U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q

def Allowed (U : Finset ℕ) : Prop :=
  (∃ p ∈ ({257,263,269,277,283,293,313,317,337,347,349,353,359,367,373,379,383,389,397} :
    Finset ℕ), U = {3,5,17,p}) ∨ U = {3,5,19,97} ∨ U = {3,5,19,103}

theorem rad_facts {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (h3 : 3 ∣ n)
    (hk : n.primeFactors.card = 8) :
    1 < rad n ∧ Odd (rad n) ∧ Squarefree (rad n) ∧ 3 ∣ rad n ∧
    (rad n).primeFactors.card = 8 ∧ (rad n).primeFactors = n.primeFactors := by
  rw [rad, ← Nat.radical_eq_prod_primeFactors, Nat.primeFactors_radical]
  refine ⟨Nat.one_lt_radical_iff.mpr hn, ho.of_dvd_nat radical_dvd_self,
    squarefree_radical, ?_, hk, rfl⟩
  apply Nat.dvd_of_mem_primeFactors
  rw [Nat.primeFactors_radical]
  exact Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩

/-- For squarefree multiples of three, a unit positive totient gap is impossible. -/
theorem gap_ne_one {R : ℕ} (hs : Squarefree R) (h3 : 3 ∣ R) :
    R ≠ 2*R.totient + 1 := by
  intro h
  have hφ : R.totient = ∏ p ∈ R.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
  have mem : 3 ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hs.ne_zero⟩
  have he : R.totient ≡ 3 - 1 [MOD 3] := by
    rw [hφ]
    refine Nat.prod_modEq_single (f := fun p : ℕ => p - 1) (fun h => (h mem).elim) ?_
    intro p hp hne
    have hn3 : ¬ 3 ∣ p := fun hdiv => hne ((Nat.prime_dvd_prime_iff_eq
      (by decide : Nat.Prime 3) (Nat.prime_of_mem_primeFactors hp)).mp hdiv).symm
    have hm : ¬ 3 ∣ p - 1 := by
      intro hdiv
      have hh : 3 ∣ R.totient := by
        rw [hφ]
        exact hdiv.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t - 1) hp)
      omega
    unfold Nat.ModEq
    omega
  unfold Nat.ModEq at he
  omega

theorem first_four {I : Finset ℕ} (hk : I.card = 8) :
    ∃ U : Finset ℕ, First I U 4 := by
  let s := (Finset.univ : Finset (Fin 8)).filter (fun i => i.val < 4)
  let f := I.orderEmbOfFin hk
  refine ⟨s.image f, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.orderEmbOfFin_mem _ _ _
  · rw [Finset.card_image_of_injective _ f.injective]
    decide
  · intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hq'⟩ := Finset.mem_sdiff.mp hq
    have hr : q ∈ Set.range f := by rw [show Set.range f = I by simp [f]]; exact hq
    obtain ⟨j, rfl⟩ := hr
    have hj : j ∉ s := fun hj => hq' (Finset.mem_image_of_mem f hj)
    have hi' : i.val < 4 := (Finset.mem_filter.mp hi).2
    have hj' : ¬j.val < 4 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact f.strictMono (by omega)


theorem gap_three {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (h3 : 3 ∣ n)
    (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p) :
    rad n = 2*(rad n).totient + 3 := by
  let R := rad n
  let S := ∑ p ∈ n.primeFactors, (R : ℚ) / P n p
  obtain ⟨hR,hodd,hs,h3R,_,_⟩ := rad_facts hn ho h3 hk
  have hR₂ : (2 : ℚ) ≤ R := by exact_mod_cast (show 2 ≤ R from hR)
  have hf (p : ℕ) (hp : p ∈ n.primeFactors) : (R : ℚ) / P n p ≤ 1/2 := by
    have ht : 2 * (R : ℚ) ≤ P n p := by exact_mod_cast hb p hp
    apply (div_le_iff₀ (by linarith : 0 < (P n p : ℚ))).mpr
    linarith
  have hupper : S ≤ 4 := by
    have he := n.primeFactors.sum_le_card_nsmul (fun p => (R : ℚ) / P n p) (1/2) hf
    rw [hk, nsmul_eq_mul] at he
    norm_num at he
    exact he
  have hpos : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hl : 0 ≤ S - S^2 / (2*(R : ℚ)) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < 2*(R : ℚ))).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hpos
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩
  obtain ⟨hlo,hhi⟩ := (Conjectures.OddPerfect.ZelinskyZ01.2 n hn).2 hpr
  change S - S^2 / (2*(R : ℚ)) ≤ (R : ℚ) - 2*R.totient at hlo
  have htop : (R : ℚ) - 2*R.totient < S + ((3:ℚ)-1)*R/P n 3 := by
    simpa only [S, R, rad, P, Nat.cast_ofNat] using hhi 3 hm
  rw [mul_div_assoc] at htop
  have hlow : 2*R.totient ≤ R := by
    exact_mod_cast (show 2*(R.totient:ℚ) ≤ (R:ℚ) by linarith only [hl, hlo])
  have hhigh : R < 2*R.totient + 5 := by
    exact_mod_cast (show (R:ℚ) < 2*(R.totient:ℚ) + 5 by linarith only [htop,hupper,hf 3 hm])
  have hne : R ≠ 2*R.totient + 1 := gap_ne_one hs h3R
  obtain ⟨k,hk'⟩ := hodd
  change R = 2*k+1 at hk'
  change R = 2*R.totient + 3
  omega

def PrefixBound : Prop :=
  ∀ R : ℕ, 1 < R → Odd R → Squarefree R → 3 ∣ R →
    R.primeFactors.card = 8 → R = 2*R.totient + 3 →
    ∀ U : Finset ℕ, First R.primeFactors U 4 → Allowed U

def Remaining : Prop :=
  ∀ (n R : ℕ) (U : Finset ℕ), 2 ≤ n → Odd n → 3 ∣ n →
    n.primeFactors.card = 8 → Primitive n → R = rad n →
    (∀ p ∈ n.primeFactors, 2*R ≤ P n p) → 1 < R → Odd R → Squarefree R → 3 ∣ R →
    R.primeFactors.card = 8 → R.primeFactors = n.primeFactors →
    R = 2*R.totient + 3 → First R.primeFactors U 4 → Allowed U → False

theorem reduce_aux (h11 : PrefixBound) (h : Remaining) : Target := by
  intro n hn ho h3 hk hpr
  by_contra! hb
  obtain ⟨hR,hor,hs,h3R,hkR,hpf⟩ := rad_facts hn ho h3 hk
  obtain ⟨U,hU⟩ := first_four hkR
  have he := gap_three hn ho h3 hk hpr hb
  exact h n (rad n) U hn ho h3 hk hpr rfl hb hR hor hs h3R hkR hpf he hU
    (h11 _ hR hor hs h3R hkR he U hU)


theorem tail_certificate {R m : ℕ} {U : Finset ℕ} (ho : Odd R)
    (hs : Squarefree R) (hc : R.primeFactors.card = 8)
    (hg : R = 2 * R.totient + 3) (hfirst : First R.primeFactors U 4) (hm : m ∈ U) :
    ∃ l : List ℕ,
      l.toFinset = R.primeFactors \ U ∧
      (∏ p ∈ U, p) * l.prod = R ∧
      l.Pairwise (· < ·) ∧ (∀ p ∈ l, p.Prime ∧ Odd p ∧ m < p) ∧
      l.length = 4 ∧
      (∏ p ∈ U, p) * l.prod =
        (2 * ∏ p ∈ U, (p - 1)) * (l.map fun p => p - 1).prod + 3 := by
  obtain ⟨hu, hu4, hlt⟩ := hfirst
  let J := R.primeFactors \ U
  let l := J.sort
  have hJ : l.toFinset = J := by ext x; simp [l]
  have hpair : l.Pairwise (· < ·) := J.sortedLT_sort.pairwise
  have hprod (f : ℕ → ℕ) :
      (∏ p ∈ U, f p) * (l.map f).prod = ∏ p ∈ R.primeFactors, f p := by
    rw [← List.prod_toFinset f hpair.nodup, hJ, mul_comm]
    exact Finset.prod_sdiff hu
  have he : (∏ p ∈ U, p) * l.prod = R := by
    simpa only [List.map_id', Nat.prod_primeFactors_of_squarefree hs] using hprod (fun p => p)
  refine ⟨l, hJ, he, hpair, ?_, ?_, ?_⟩
  · intro p hp
    have hpJ : p ∈ J := hJ ▸ List.mem_toFinset.mpr hp
    have hpR := (Finset.mem_sdiff.mp hpJ).1
    exact ⟨Nat.prime_of_mem_primeFactors hpR, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpR),
      hlt m hm p hpJ⟩
  · rw [← List.toFinset_card_of_nodup hpair.nodup, hJ, Finset.card_sdiff_of_subset hu, hc, hu4]
  · rw [he, mul_assoc, hprod (fun p => p - 1)]
    have hφ : R.totient = ∏ p ∈ R.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
    rwa [← hφ]

end Z12Reduce

/-! An explicit bound for the remaining support. For an initial set of primes S,
put A = prod S, B = 2 phi(A), d = B - A. The quantity B^2 / d can at most
square when we annex the next prime, once the first three primes are known.
No Z11 enumeration is needed for this bound. -/
namespace Z12Reduce
open Finset
def prefixA (S : Finset ℕ) := ∏ q ∈ S, q
def prefixB (S : Finset ℕ) := 2*(prefixA S).totient

structure GapData (R : ℕ) : Prop where
  gt : 1 < R
  odd : Odd R
  sq : Squarefree R
  card : R.primeFactors.card = 8
  eq : R = 2*R.totient + 3

variable {R : ℕ}

theorem annex (h : GapData R) {S : Finset ℕ} {k : ℕ} (hs : S ⊆ R.primeFactors)
    (hc : S.card + (k+1) = 8) :
    ∃ q : ℕ, q ∉ S ∧ (∀ r ∈ R.primeFactors \ S, q ≤ r) ∧
    insert q S ⊆ R.primeFactors ∧ (insert q S).card = S.card + 1 ∧
    prefixA S < prefixB S ∧ (prefixB S - prefixA S) * q < (k+1) * prefixB S ∧
    prefixA (insert q S) = prefixA S * q ∧
    prefixB (insert q S) = prefixB S * (q-1) ∧
    (1 ≤ k → prefixB S < (prefixB S - prefixA S) * q) := by
  have H : (R.primeFactors \ S).card = k+1 := by
    rw [card_sdiff_of_subset hs, h.card]; omega
  have hn := card_pos.mp (H.symm ▸ Nat.succ_pos k : 0 < (R.primeFactors \ S).card)
  let q := (R.primeFactors \ S).min' hn
  have hq : q ∈ R.primeFactors ∧ q ∉ S := mem_sdiff.mp (min'_mem _ hn)
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq.1
  have he := h.eq
  have Hs : S ⊂ R.primeFactors := (ssubset_iff_of_subset hs).mpr ⟨q, hq⟩
  have ho := Conjectures.OddPerfect.ZelinskyZ02.1 R h.gt h.odd h.sq (by omega)
    (by rw [h.card]; omega) S Hs
  have hmin : ∀ r ∈ R.primeFactors \ S, q ≤ r := fun r hr => min'_le _ r hr
  have hh := ho.2.2 q (min'_mem _ hn) hmin
  rw [H] at hh
  refine ⟨q,hq.2,hmin,insert_subset hq.1 hs,card_insert_of_notMem hq.2,ho.1,
    hh.1,?_,?_,fun hk => hh.2 (by omega)⟩
  · rw [prefixA, prod_insert hq.2, mul_comm]; rfl
  · have hp : q.Coprime (prefixA S) := Nat.Coprime.prod_right fun x hx =>
      (Nat.coprime_primes hq' (Nat.prime_of_mem_primeFactors (hs hx))).mpr
        (fun e => hq.2 (e.symm ▸ hx))
    unfold prefixA at hp
    unfold prefixB prefixA
    rw [prod_insert hq.2, Nat.totient_mul hp, Nat.totient_prime hq']
    ring

/-- Algebraic step controlling the next ratio. -/
theorem square_step {a b q V : ℕ} (hab : a < b) (hb : 8 ≤ b)
    (hlo : b < (b-a)*q) (hhi : (b-a)*q < 5*b) (hv : b^2 ≤ V*(b-a)) :
    (b*(q-1))^2 ≤ V^2*(b*(q-1)-a*q) := by
  let d := b-a
  let e := d*q-b
  have he : 1 ≤ e := by unfold e d; omega
  have hu : e ≤ (b-1)^2 := by
    have : e < 4*b := by unfold e d; omega
    have h := Nat.sub_add_cancel (show 1 ≤ b by omega)
    nlinarith [Nat.mul_le_mul_right (b-1) (show 7 ≤ b-1 by omega)]
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hlo; omega)
  have hE : b*(q-1)-a*q = e := by
    rw [Nat.mul_sub_one]; unfold e d; rw [Nat.sub_mul]; omega
  rw [hE]
  have hdiff : d*(q-1) ≤ b-1+e := by
    have hpos : 0 < d := Nat.sub_pos_of_lt hab
    have hq' : b < d*q := hlo
    rw [Nat.mul_sub_one]; unfold e; omega
  have main : (b-1+e)^2 ≤ b^2*e := by
    have alt : b-1+1=b := Nat.sub_add_cancel (by omega)
    have hi := Nat.mul_le_mul_left (e-1) hu
    have el : e-1+1=e := Nat.sub_add_cancel he
    conv_lhs at hi => rhs; rw [← el]
    have key : (b-1+((e-1)+1))^2 ≤ ((b-1)+1)^2*((e-1)+1) := by nlinarith only [hi]
    rwa [alt,el] at key
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < d from Nat.sub_pos_of_lt hab) 2)
  calc
    d^2*(b*(q-1))^2 = b^2*(d*(q-1))^2 := by ring
    _ ≤ b^2*(b^2*e) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hdiff 2).trans main)
    _ = (b^2)^2*e := by ring
    _ ≤ (V*d)^2*e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv 2)
    _ = d^2*(V^2*e) := by ring

set_option maxHeartbeats 2400000 in
private theorem init_table : ∀ x : Fin 28, ∀ y : Fin 96,
    let a := 3*x.val*y.val
    let b := 4*(x.val-1)*(y.val-1)
    5 ≤ x.val → x.val ≤ y.val → a < b → (x.val-4)*y.val < 24*(x.val-1) →
    b^2 ≤ 65536*(b-a) := by
  decide +kernel


theorem close_tail (h : GapData R) (k : ℕ) (hk : k ≤ 4)
    (S : Finset ℕ) (hs : S ⊆ R.primeFactors) (hc : S.card + (k+1) = 8)
    (hb : 8 ≤ prefixB S) (V : ℕ) (hv : prefixB S ^ 2 ≤ V * (prefixB S-prefixA S)) :
    R < V ^ (2^k) := by
  induction k generalizing S V with
  | zero =>
    obtain ⟨q,_,_,hs',hc',hlt,hu,hA,_,_⟩ := annex h hs hc
    have hall : insert q S = R.primeFactors :=
      eq_of_subset_of_card_le hs' (by rw [h.card,hc']; omega)
    have hR : R = prefixA S * q := by
      rw [← hA,hall,prefixA,Nat.prod_primeFactors_of_squarefree h.sq]
    simp only [zero_add,one_mul] at hu
    rw [pow_zero,pow_one,hR]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (prefixB S - prefixA S))
    calc
      (prefixB S-prefixA S)*(prefixA S*q) = prefixA S*((prefixB S-prefixA S)*q) := by ring
      _ < prefixB S ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hlt hu
      _ ≤ _ := by rw [mul_comm (prefixB S-prefixA S)]; exact hv
  | succ k ih =>
    obtain ⟨q,_,_,hs',hc',hlt,hu,hA,hB,hl⟩ := annex h hs hc
    have hq : 2 ≤ q := (Nat.prime_of_mem_primeFactors (hs' (mem_insert_self q S))).two_le
    have hb' : 8 ≤ prefixB (insert q S) := by
      rw [hB]
      exact hb.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hl' := hl (by omega)
    have hu' := hu.trans_le (Nat.mul_le_mul_right (prefixB S) (show k+1+1 ≤ 5 by omega))
    rw [pow_succ' 2 k, pow_mul]
    exact ih (by omega) _ hs' (by omega) hb' (V^2)
      (by rw [hA,hB]; exact square_step hlt hb hl' hu' hv)

/-- Eight odd primes with gap three and least prime three have
product strictly smaller than 2^256. -/
theorem radical_lt (h : GapData R) (h3 : 3 ∣ R) : R < 2^256 := by
  have hs : {3} ⊆ R.primeFactors := singleton_subset_iff.mpr
    (Nat.mem_primeFactors.mpr ⟨by decide,h3,h.sq.ne_zero⟩)
  obtain ⟨x,_,hm,hsx,hcx,_,hxu,hxa,hxb,hxl⟩ := annex (k:=6) h hs (by simp)
  obtain ⟨y,hy,_,hsy,hcy,_,hyu,hya,hyb,hyl⟩ := annex (k:=5) h hsx (by simp [hcx])
  have hxy : x ≤ y := hm y (mem_sdiff.mpr ⟨hsy (mem_insert_self y _), fun hy' =>
    hy (mem_insert_of_mem hy')⟩)
  have h3a : prefixA {3} = 3 := by decide
  have h3b : prefixB {3} = 4 := by decide
  specialize hxl (by decide)
  specialize hyl (by decide)
  simp only [h3a,h3b] at hxa hxb hxu hxl
  simp only [hxa,hxb] at hyu hyl hya hyb
  have hx : 5 ≤ x := by omega
  have hx' : x < 28 := by omega
  have hsub : 4*(x-1) - 3*x = x-4 := by omega
  rw [hsub] at hyu hyl
  have hy' : y < 96 := by
    by_contra! bad
    have := Nat.mul_le_mul_left (x-4) bad
    omega
  have hgap : 3*x*y < 4*(x-1)*(y-1) := by
    have : 4*(x-1)-3*x = x-4 := hsub
    rw [← this,Nat.sub_mul] at hyl
    rw [Nat.mul_sub_one]
    omega
  have hb : 8 ≤ prefixB (insert y (insert x {3})) := by
    rw [hyb]
    exact (show 8 ≤ 4*(x-1) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  apply close_tail h 4 (by decide) _ hsy (by simp [hcy,hcx]) hb 65536
  rw [hya,hyb]
  exact init_table ⟨x,hx'⟩ ⟨y,hy'⟩ hx hxy hgap (by change (x-4)*y < 24*(x-1); omega)


/-- A counterexample would have bounded radical and bounded size. -/
theorem finite_bounds {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (h3 : 3 ∣ n)
    (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2 * rad n ≤ P n p) :
    rad n = 2 * (rad n).totient + 3 ∧ rad n < 2^256 ∧ n < 2^66045 := by
  obtain ⟨hR,hodd,hs,h3R,hkR,_⟩ := rad_facts hn ho h3 hk
  have hg := gap_three hn ho h3 hk hpr hb
  have hr := radical_lt ⟨hR,hodd,hs,hkR,hg⟩ h3R
  refine ⟨hg,hr,?_⟩
  have hl : n < (n.primeFactors.card*rad n)^(2^n.primeFactors.card - 1) :=
    (Conjectures.OddPerfect.ZelinskyZ06 n hn hpr).2
  rw [hk] at hl
  have hbase : 8 * rad n ≤ 2^259 :=
    by rw [show (259 : ℕ) = 3+256 from rfl, pow_add]; exact Nat.mul_le_mul_left 8 hr.le
  calc
    n < (8*rad n)^255 := hl
    _ ≤ (2^259)^255 := Nat.pow_le_pow_left hbase 255
    _ = 2^66045 := by rw [show (66045 : ℕ) = 259*255 from rfl, pow_mul]

def FiniteTarget : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → Primitive n →
    rad n = 2 * (rad n).totient + 3 → rad n < 2^256 → n < 2^66045 →
    ∃ p ∈ n.primeFactors, P n p < 2 * rad n

theorem finite_iff : Target ↔ FiniteTarget := by
  constructor
  · exact fun h n hn ho h3 hk hp _ _ _ => h n hn ho h3 hk hp
  · intro h n hn ho h3 hk hp
    by_contra! bad
    obtain ⟨hg,hr,hb⟩ := finite_bounds hn ho h3 hk hp bad
    obtain ⟨p,hm,hp'⟩ := h n hn ho h3 hk hp hg hr hb
    exact hp'.not_ge (bad p hm)

end Z12Reduce

namespace Z12Reduce

/-- The least power of a prime at least twice a positive radical. -/
def leastPower (R p : ℕ) := p ^ (Nat.log p (2*R-1) + 1)

theorem leastPower_bounds {R p k : ℕ} (hR : 0 < R) (hp : 1 < p)
    (hk : 2*R ≤ p ^ k) : 2*R ≤ leastPower R p ∧ leastPower R p ≤ p^k := by
  constructor
  · have ht := Nat.lt_pow_succ_log_self hp (2*R-1)
    change 2*R - 1 < leastPower R p at ht
    omega
  · apply Nat.pow_le_pow_right (by omega)
    exact Nat.log_lt_of_lt_pow (by omega) (by omega)

/-- The upper estimate for a component and for the combined error in Z01. -/
theorem screen_exact {n R p : ℕ} (hn : 2 ≤ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3) (hp : p ∈ n.primeFactors) :
    (3 : ℚ) < (∑ q ∈ n.primeFactors, (R : ℚ) / leastPower R q) +
      ((p : ℚ) - 1) * R / leastPower R p := by
  have hR : 0 < R := by omega
  have he (q : ℕ) (hq : q ∈ n.primeFactors) :=
    leastPower_bounds hR (Nat.prime_of_mem_primeFactors hq).one_lt (hb q hq)
  have hdiv (q : ℕ) (hq : q ∈ n.primeFactors) (x : ℚ) (hx : 0 ≤ x) :
      x / ↑(q^(n.factorization q+1) : ℕ) ≤ x / (leastPower R q : ℚ) := by
    apply div_le_div_of_nonneg_left hx
    · exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2*R) (he q hq).1
    · exact_mod_cast (he q hq).2
  have h := ((Conjectures.OddPerfect.ZelinskyZ01.2 n hn).2 hpr).2 p hp
  have hgap : (R : ℚ) - 2*R.totient = 3 := by
    have hh : (R : ℚ) = 2*R.totient + 3 := by exact_mod_cast hg
    linarith
  simp only [← hr, hgap] at h
  refine h.trans_le (add_le_add (Finset.sum_le_sum fun q hq => hdiv q hq _ (by positivity))
    (hdiv p hp _ ?_))
  have h1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact mul_nonneg (sub_nonneg.mpr h1.le) (by positivity)

/-- A non-reduced fraction avoids gcd normalization during kernel evaluation. -/
def budget (R p : ℕ) : List ℕ → ℕ × ℕ
  | [] => ((p-1)*R, leastPower R p)
  | q :: qs =>
    let t := budget R p qs
    let b := leastPower R q
    (R*t.2 + b*t.1, b*t.2)

/-- True certifies exclusion of this support using the marked prime p. -/
def checkAt (R p : ℕ) (l : List ℕ) : Bool :=
  let t := budget R p l
  decide (t.1 ≤ 3*t.2)

def check3 (R : ℕ) (l : List ℕ) : Bool := checkAt R 3 l

theorem budget_spec {R p : ℕ} (hp : 1 < p) (l : List ℕ) (hl : ∀ q ∈ l, 1 < q) :
    0 < (budget R p l).2 ∧
    ((budget R p l).1 : ℚ) / (budget R p l).2 =
      (l.map fun q => (R : ℚ) / leastPower R q).sum +
        ((p : ℚ) - 1) * R / leastPower R p := by
  induction l with
  | nil =>
    rw [budget]
    constructor
    · exact pow_pos (by omega : 0 < p) _
    · simp [Nat.cast_sub hp.le]
  | cons q l ih =>
    obtain ⟨hd, he⟩ := ih fun t ht => hl _ (List.mem_cons_of_mem _ ht)
    have hq : 0 < leastPower R q := pow_pos (Nat.zero_lt_of_lt (hl q List.mem_cons_self)) _
    simp only [budget, List.map_cons, List.sum_cons]
    refine ⟨Nat.mul_pos hq hd, ?_⟩
    rw [add_assoc, ← he]
    push_cast
    field_simp

theorem screen_at {n R p : ℕ} {l : List ℕ} (hn : 2 ≤ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3) (hp : p ∈ n.primeFactors)
    (hl : l.toFinset = n.primeFactors) (hd : l.Nodup)
    (hc : checkAt R p l = true) : False := by
  have he := screen_exact hn hpr hr hb hg hp
  have hlt (q : ℕ) (hq : q ∈ l) : 1 < q :=
    (Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors by
      rw [← hl]; exact List.mem_toFinset.mpr hq)).one_lt
  obtain ⟨hpos, hv⟩ := budget_spec (R := R) (Nat.prime_of_mem_primeFactors hp).one_lt l hlt
  rw [← hl, List.sum_toFinset _ hd, ← hv] at he
  have hq := (lt_div_iff₀ (by exact_mod_cast hpos : (0 : ℚ) < (budget R p l).2)).mp he
  have hq' : 3*(budget R p l).2 < (budget R p l).1 := by exact_mod_cast hq
  exact hq'.not_ge (of_decide_eq_true hc)

theorem screen_three {n R : ℕ} {l : List ℕ} (hn : 2 ≤ n) (h3 : 3 ∣ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3)
    (hl : l.toFinset = n.primeFactors) (hd : l.Nodup) (hc : check3 R l = true) :
    False :=
  screen_at hn hpr hr hb hg (Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩) hl hd hc

end Z12Reduce

namespace Z12Reduce

def inBox (p : ℕ) (b : ℕ × ℕ) := b.1 ≤ p ∧ p ≤ b.2

def boxPower (lo : ℕ) (b : ℕ × ℕ) : ℕ :=
  (max 1 b.1) ^ (Nat.log b.2 (2*lo-1) + 1)

/-- A rounded-up upper bound for scale times the normalized component. -/
def boxCost (scale lo hi : ℕ) (b : ℕ × ℕ) : ℕ :=
  let z := boxPower lo b
  min ((scale+1)/2) ((scale*hi+z-1)/z)

/-- Each interval can supply the marked prime for the strict inequality in Z01. -/
def checkBox (scale lo hi : ℕ) (B : List (ℕ × ℕ)) : Bool :=
  let cost := boxCost scale lo hi
  let sum := (B.map cost).sum
  B.any fun b => decide (sum + (b.2-1)*cost b ≤ 3*scale)

theorem boxPower_le {lo R p : ℕ} {b : ℕ × ℕ}
    (hp : 1 < p) (hb : inBox p b) (hlo : lo ≤ R) :
    boxPower lo b ≤ leastPower R p := by
  apply (Nat.pow_le_pow_left (max_le hp.le hb.1) _).trans
  apply Nat.pow_le_pow_right (by omega)
  have he : Nat.log b.2 (2*lo-1) ≤ Nat.log p (2*R-1) :=
    (Nat.log_anti_left hp hb.2).trans (Nat.log_monotone (by omega))
  exact Nat.succ_le_succ he

private theorem round_up (x d : ℕ) (hd : 0 < d) : x ≤ ((x+d-1)/d)*d := by
  have h := Nat.div_add_mod (x+d-1) d
  have ht := Nat.mod_lt (x+d-1) hd
  rw [Nat.mul_comm]
  omega

theorem scaled_boxCost {scale lo hi R p : ℕ} {b : ℕ × ℕ}
    (hp : 1 < p) (hb : inBox p b) (hlo : lo ≤ R) (hhi : R ≤ hi) :
    (scale : ℚ) * ((R : ℚ) / leastPower R p) ≤ boxCost scale lo hi b := by
  have hd : 0 < boxPower lo b := pow_pos (by omega : 0 < max 1 b.1) _
  have he := boxPower_le hp hb hlo
  have ht : 2*R ≤ leastPower R p := by
    have hx : 2*R-1 < leastPower R p := Nat.lt_pow_succ_log_self hp _
    omega
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by exact_mod_cast hd.trans_le he : (0 : ℚ) < leastPower R p)).mpr
  suffices scale * R ≤ boxCost scale lo hi b * leastPower R p by exact_mod_cast this
  unfold boxCost
  dsimp only
  rw [min_def]
  split
  · calc
      _ ≤ ((scale+1)/2 * 2) * R := Nat.mul_le_mul_right R (by omega)
      _ = (scale+1)/2 * (2*R) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  · exact (Nat.mul_le_mul_left scale hhi).trans
      ((round_up _ _ hd).trans (Nat.mul_le_mul_left _ he))

private theorem box_sum {scale lo hi R : ℕ} {l : List ℕ} {B : List (ℕ × ℕ)}
    (hlo : lo ≤ R) (hhi : R ≤ hi) (h : List.Forall₂ inBox l B)
    (hp : ∀ p ∈ l, 1 < p) :
    (scale : ℚ) * (l.map fun q => (R : ℚ) / leastPower R q).sum ≤
      ((B.map (boxCost scale lo hi)).sum : ℕ) := by
  induction h with
  | nil => simp
  | cons hb _ ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Nat.cast_add]
    exact add_le_add (scaled_boxCost (hp _ List.mem_cons_self) hb hlo hhi)
      (ih fun _ hx => hp _ (List.mem_cons_of_mem _ hx))

private theorem box_selected {l : List ℕ} {B : List (ℕ × ℕ)} {b : ℕ × ℕ}
    (h : List.Forall₂ inBox l B) (hb : b ∈ B) :
    ∃ p ∈ l, inBox p b := by
  induction h with
  | nil => simp at hb
  | cons h _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    obtain ⟨p, hp, ht⟩ := ih hb
    exact ⟨p, List.mem_cons_of_mem _ hp, ht⟩

theorem screen_box {n R scale lo hi : ℕ} {l : List ℕ} {B : List (ℕ × ℕ)}
    (hn : 2 ≤ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3)
    (hl : l.toFinset = n.primeFactors) (hd : l.Nodup)
    (hbox : List.Forall₂ inBox l B) (hlo : lo ≤ R) (hhi : R ≤ hi)
    (hs : 0 < scale) (hc : checkBox scale lo hi B = true) : False := by
  have hp (q : ℕ) (hq : q ∈ l) : q ∈ n.primeFactors := by
    rw [← hl]; exact List.mem_toFinset.mpr hq
  have hgt (q : ℕ) (hq : q ∈ l) : 1 < q := (Nat.prime_of_mem_primeFactors (hp q hq)).one_lt
  obtain ⟨b, hB, ht⟩ := List.any_eq_true.mp hc
  obtain ⟨p, hpl, hpb⟩ := box_selected hbox hB
  have he := screen_exact hn hpr hr hb hg (hp p hpl)
  rw [← hl, List.sum_toFinset _ hd, mul_div_assoc] at he
  have hu := mul_lt_mul_of_pos_left he (by exact_mod_cast hs : (0 : ℚ) < scale)
  rw [mul_add, mul_left_comm (scale:ℚ) ((p:ℚ)-1)] at hu
  have hp' : (1 : ℚ) < p := by exact_mod_cast hgt p hpl
  have hmark : ((p : ℚ)-1) * ((scale:ℚ) * ((R:ℚ) / leastPower R p)) ≤
      (((b.2-1) * boxCost scale lo hi b : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub ((hgt p hpl).le.trans hpb.2), Nat.cast_one]
    have hpq : (p:ℚ) ≤ b.2 := by exact_mod_cast hpb.2
    exact mul_le_mul (by linarith)
      (scaled_boxCost (hgt p hpl) hpb hlo hhi) (by positivity)
      (by linarith)
  have hnat : (B.map (boxCost scale lo hi)).sum + (b.2-1)*boxCost scale lo hi b ≤
      3*scale := of_decide_eq_true ht
  have hcontra := hu.trans_le (add_le_add (box_sum hlo hhi hbox hgt) hmark)
  rw [mul_comm (scale:ℚ) 3] at hcontra
  exact hcontra.not_ge (by exact_mod_cast hnat)

end Z12Reduce

namespace Z12Reduce

def checkRanges (scale : ℕ) (B : List (ℕ × ℕ)) : Bool :=
  checkBox scale (B.map Prod.fst).prod (B.map Prod.snd).prod B

theorem box_prod {l : List ℕ} {B : List (ℕ × ℕ)} (h : List.Forall₂ inBox l B) :
    (B.map Prod.fst).prod ≤ l.prod ∧ l.prod ≤ (B.map Prod.snd).prod := by
  induction h with
  | nil => simp
  | cons hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨Nat.mul_le_mul hb.1 ih.1, Nat.mul_le_mul hb.2 ih.2⟩

theorem screen_ranges {n R scale : ℕ} {l : List ℕ} {B : List (ℕ × ℕ)}
    (hn : 2 ≤ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3)
    (hl : l.toFinset = n.primeFactors) (hd : l.Nodup)
    (hbox : List.Forall₂ inBox l B)
    (hs : 0 < scale) (hc : checkRanges scale B = true) : False := by
  have he : R = l.prod := by rw [hr, ← hl, List.prod_toFinset _ hd, List.map_id']
  have h := box_prod hbox
  rw [← he] at h
  exact screen_box hn hpr hr hb hg hl hd hbox h.1 h.2 hs hc

end Z12Reduce

namespace Z12Reduce

def largeBox : List (ℕ × ℕ) :=
  [(3,3), (5,5), (17,17), (257,257), (65537,65537),
    (8589934592,10737418239), (15032385535,17179869181), (15032385536,20043180709)]

theorem check_largeBox : checkRanges 10000000000 largeBox = true := by decide +kernel

theorem exclude_largeBox {n R y u v : ℕ}
    (hn : 2 ≤ n)
    (hpr : 2*n ≤ ∑ d ∈ n.divisors, d ∧
      ∀ d ∈ n.properDivisors, (∑ t ∈ d.divisors, t) < 2*d)
    (hr : R = ∏ q ∈ n.primeFactors, q)
    (hb : ∀ q ∈ n.primeFactors, 2*R ≤ q^(n.factorization q+1))
    (hg : R = 2*R.totient + 3)
    (hl : [3,5,17,257,65537,y,u,v].toFinset = n.primeFactors)
    (hy : 8589934592 ≤ y ∧ y ≤ 10737418239)
    (hu : 15032385535 ≤ u ∧ u ≤ 17179869181)
    (hv : 15032385536 ≤ v ∧ v ≤ 20043180709) (huv : u < v) : False := by
  have hd : [3,5,17,257,65537,y,u,v].Nodup := by
    simp
    omega
  have hbox : List.Forall₂ inBox [3,5,17,257,65537,y,u,v] largeBox :=
    .cons ⟨le_rfl, le_rfl⟩ (.cons ⟨le_rfl, le_rfl⟩ (.cons ⟨le_rfl, le_rfl⟩
    (.cons ⟨le_rfl, le_rfl⟩ (.cons ⟨le_rfl, le_rfl⟩ (.cons hy (.cons hu (.cons hv .nil)))))))
  exact screen_ranges hn hpr hr hb hg hl hd hbox (by decide : 0 < 10000000000) check_largeBox

end Z12Reduce

namespace Z12Reduce

/-- Exact registered goal, retained as a proposition. -/
def Registered : Prop := open scoped Classical in
let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
let P := fun n p : ℕ => p^(n.factorization p+1)
∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → prim n →
 ∃ p ∈ n.primeFactors, P n p < 2*rad n

theorem registered_iff_finite : Registered ↔ FiniteTarget := finite_iff

end Z12Reduce

end Conjectures.OddPerfect.ZelinskyZ12First397
