import Conjectures.TriangleLogSaving.Pf06Tail.Part14
import Conjectures.TriangleLogSaving.Pf06Tail.Part04
import Conjectures.TriangleLogSaving.Pf06Tail.Part03
import Conjectures.TriangleLogSaving.Pf06Tail.Part01

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {k : ℕ} {α M E : ℝ} {H : Masks} {A S B : Finset ℕ} {w : ℕ → ℝ} {c : Coeff}

theorem read_empty (w : ℕ → ℝ) (A : Finset ℕ) : read w A ∅ = ∑ x ∈ A, w x := by
  simp [read,signAt,signal]

theorem pair_bound (a : 1/2 < α) (i : 0 < k) (p : ∀ x ∈ A, 0 ≤ w x)
    (s : ∀ U ∈ H, U ⊆ S) (t : S.card ≤ k) (cc : ∀ U ∈ H, 0 ≤ c U)
    (u : ∑ x ∈ A, w x ≤ M)
    (e : ∀ U ⊆ S, U.Nonempty → (U.card:ℝ) ≤ α*k → |read w A U| ≤ E) :
    quadratic w A H c ≤
      penalty α * (M^2 * ∑ U ∈ H, c U ^ 2 + E^2 * (∑ U ∈ H, c U)^2) := by
  let D (U V : Finset ℕ) := (if V = U then M^2*c U^2 else 0) + E^2*(c U*c V)
  have b (U : Finset ℕ) (r : U ∈ H) (V : Finset ℕ) (q : V ∈ H) : 0 ≤ D U V := by
    have := cc _ r
    have := cc _ q
    unfold D
    split <;> positivity
  refine le_trans (restrict_pairs a i p s t cc b ?_) ?_
  · intro U r V q h
    by_cases v : V = U
    · subst V
      have m := pow_le_pow_left₀ (sum_nonneg p) u 2
      have z := mul_le_mul_of_nonneg_right m (sq_nonneg (c U))
      simp only [D,symmDiff_self,bot_eq_empty,read_empty,ite_true]
      linarith only [z,mul_nonneg (sq_nonneg E) (sq_nonneg (c U))]
    · have y : (U ∆ V).Nonempty := nonempty_iff_ne_empty.mpr
        (fun z => v (Finset.symmDiff_eq_empty.mp z).symm)
      have m := e _ (symmDiff_subset_union.trans (union_subset (s U r) (s V q))) y h
      have z := pow_le_pow_left₀ (abs_nonneg _) m 2
      rw [sq_abs] at z
      unfold D
      rw [ite_eq_right v,zero_add,mul_comm (E^2)]
      exact mul_le_mul_of_nonneg_left z (mul_nonneg (cc U r) (cc V q))
  · apply le_of_eq
    congr 1
    have f (U : Finset ℕ) (h : U ∈ H) : ∑ V ∈ H, D U V =
        M^2*c U^2 + E^2 * ∑ V ∈ H, c U*c V := by
      simp [D,sum_add_distrib,h,mul_sum]
    rw [sum_congr rfl f,sum_add_distrib,← mul_sum,← mul_sum,
      show (∑ U ∈ H, c U)^2 = ∑ U ∈ H, ∑ V ∈ H, c U*c V by rw [sq,sum_mul_sum]]

theorem pair_test (a : 1/2 < α) (i : 0 < k) (p : ∀ x ∈ A, 0 ≤ w x)
    (s : ∀ U ∈ H, U ⊆ S) (t : S.card ≤ k) (cc : ∀ U ∈ H, 0 ≤ c U)
    (u : ∑ x ∈ A, w x ≤ M)
    (e : ∀ U ⊆ S, U.Nonempty → (U.card:ℝ) ≤ α*k → |read w A U| ≤ E)
    (sub : B ⊆ A) (hb : ∀ x ∈ B, 1 ≤ w x) (f : ℕ → ℝ) :
    (∑ U ∈ H, c U * read f B U ^ 2)^2 ≤ (∑ x ∈ B, f x^2)^2 *
      (penalty α * (M^2 * ∑ U ∈ H, c U ^ 2 + E^2 * (∑ U ∈ H, c U)^2)) :=
  (test_cauchy p sub hb f H c).trans (mul_le_mul_of_nonneg_left
    (pair_bound a i p s t cc u e) (sq_nonneg _))

theorem penalty_one (a : 1/2 < α) : 1 ≤ penalty α :=
  (one_le_div (by linarith : 0 < 2*α-1)).mpr (by linarith)

theorem fourth_cut {P E M T Q R : ℝ} (p : 1 ≤ P) (v : 0 ≤ Q) (u : 0 ≤ E*T*R)
    (w : Q^2 ≤ T^2*(P*(M^2*Q+E^2*R^2))) (t : 2*P*E*T*R ≤ Q) :
    Q ≤ 2*P*M^2*T^2 := by
  rcases v.eq_or_lt with h|h
  · rw [← h]
    have pp : 0 ≤ P := by linarith
    positivity
  have r := pow_le_pow_left₀ (by
    rw [show 2*P*E*T*R = 2*P*(E*T*R) by ring]
    exact mul_nonneg (by linarith) u) t 2
  have e : P*(E*T*R)^2 ≤ P^2*(E*T*R)^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ h
  linarith only [e,r,w,sq_nonneg Q]

theorem strong_fourth (a : 1/2 < α) (i : 0 < k) (p : ∀ x ∈ A, 0 ≤ w x)
    (s : ∀ U ∈ H, U ⊆ S) (t : S.card ≤ k) (u : ∑ x ∈ A, w x ≤ M)
    (e : ∀ U ⊆ S, U.Nonempty → (U.card:ℝ) ≤ α*k → |read w A U| ≤ E) (en : 0 ≤ E)
    (sub : B ⊆ A) (hb : ∀ x ∈ B, 1 ≤ w x) (f : ℕ → ℝ)
    (big : ∀ U ∈ H, 2*penalty α*E*(∑ x ∈ B, f x^2) ≤ read f B U ^ 2) :
    ∑ U ∈ H, read f B U ^ 4 ≤ 2*penalty α*M^2*(∑ x ∈ B, f x^2)^2 := by
  let c (U : Finset ℕ) := read f B U ^ 2
  have v := pair_test a i p s t (c := c) (fun _ _ => sq_nonneg _) u e sub hb f
  have z (U : Finset ℕ) : c U * read f B U ^ 2 = read f B U ^ 4 := by unfold c;ring
  have b (U : Finset ℕ) : c U ^ 2 = read f B U ^ 4 := by unfold c;ring
  simp only [z,b] at v
  apply fourth_cut (penalty_one a) (sum_nonneg fun _ _ => by positivity)
    (mul_nonneg (mul_nonneg en (sum_nonneg fun _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _)) v
  rw [mul_sum]
  exact sum_le_sum fun U h =>
    (mul_le_mul_of_nonneg_right (big U h) (show 0 ≤ c U from sq_nonneg _)).trans_eq
      (by unfold c;ring)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06
open Finset
open scoped Classical
noncomputable section

theorem neg_root_cast {p : ℕ} (hp : p.Prime) (x : ℕ) :
    jacobiSym ((-(x:ZMod p)).val:ℤ) p = jacobiSym (-(x:ℤ)) p := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [← jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,
    ZMod.natCast_zmod_val,Int.cast_neg]

theorem symbol_label {x y k : ℕ} {T : Finset ℕ} (sub : T ⊆ testPrimes k 8)
    (ox : Odd x) (oy : Odd y) (same : x % 4 = y % 4)
    (eq : ∀ j < k, jacobiSym (primeCol j : ℤ) x = jacobiSym (primeCol j : ℤ) y) :
    label (shifted 0) T x = label (shifted 0) T y := by
  apply (label_iff (shifted_binary _ _) _ _).mpr
  intro p hp
  obtain ⟨h,nd⟩ := mem_filter.mp (sub hp)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have pp : (primeCol j).Prime := Nat.prime_nth_prime _
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by intro z; apply nd; rw [z]; decide))
  have e := eq j (mem_range.mp hj)
  rw [← jacobiSym.quadratic_reciprocity_if po (Nat.odd_iff.mp ox),
    ← jacobiSym.quadratic_reciprocity_if po (Nat.odd_iff.mp oy),same] at e
  have v : jacobiSym (x:ℤ) (primeCol j) = jacobiSym (y:ℤ) (primeCol j) := by
    split at e <;> omega
  simp only [shifted,Pi.zero_apply,zero_sub,rootBit,neg_root_cast pp]
  rw [← neg_one_mul (x:ℤ),← neg_one_mul (y:ℤ),jacobiSym.mul_left,jacobiSym.mul_left,v]

def SameColumn (k : ℕ) (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, Odd x) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ j < k, jacobiSym (primeCol j : ℤ) x = jacobiSym (primeCol j : ℤ) y

def positiveRow (N k : ℕ) := (range N).filter fun n => Odd n ∧ passes k n

theorem same_positive (N k : ℕ) : SameColumn k (positiveRow N k) := by
  refine ⟨fun _ h => (mem_filter.mp h).2.1,fun _ h _ g j hj => ?_⟩
  exact ((mem_filter.mp h).2.2 j hj).trans ((mem_filter.mp g).2.2 j hj).symm

theorem same_prime {X k K : ℕ} (hx : 2 ≤ X) (ok : Valid X k)
    (hk : k ≤ K) (v : Word K) :
    SameColumn k ((primes X).filter fun q => row primeTable K q = v) := by
  constructor
  · intro q hq
    obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact b.odd_of_ne_two (by have := (mem_Ioc.mp a).1; omega)
  intro q hq r hr j hj
  obtain ⟨a,b⟩ := mem_filter.mp hq
  obtain ⟨c,d⟩ := mem_filter.mp hr
  have e : primeTable q j = primeTable r j := congrFun (b.trans d.symm) ⟨j,by omega⟩
  have p : (primeCol j).Prime := Nat.prime_nth_prime _
  rcases prime_sign a p (ok j hj) with f|f <;> rcases prime_sign c p (ok j hj) with g|g <;>
    norm_num [f,g] <;> norm_num [primeTable,f,g] at e

theorem pair_product_eq {q r t u : ℕ} (a : q.Prime) (c : t.Prime) (d : u.Prime)
    (e : q*r = t*u) (same : decide (q ≤ r) = decide (t ≤ u)) :
    q = t ∧ r = u := by
  have dv : q ∣ t*u := e ▸ dvd_mul_right _ _
  rcases a.dvd_mul.mp dv with i|i
  · have g := (Nat.prime_dvd_prime_iff_eq a c).mp i
    subst t
    exact ⟨rfl,Nat.mul_left_cancel a.pos e⟩
  · have g := (Nat.prime_dvd_prime_iff_eq a d).mp i
    subst u
    rw [mul_comm t] at e
    have j := Nat.mul_left_cancel a.pos e
    by_cases h : q ≤ r <;> by_cases l : t ≤ q <;> simp [h,l] at same <;> omega

theorem pair_product_bound {X k K N : ℕ} (hx : 2 ≤ X) (ok : Valid X k)
    (hk : k ≤ K) (hn : 4*X^2 < N) :
    edges (row primeTable K) (primes X) (primes X) ≤ 2 * (positiveRow N k).card := by
  let p := primes X
  let g := row primeTable K
  let A := (p ×ˢ p).filter fun z => g z.2 = g z.1
  have e : edges g p p = A.card := by
    unfold A
    rw [edges_fiber,card_filter,sum_product]
    exact sum_congr rfl fun _ _ => by rw [freq,card_filter]
  let f := fun z : ℕ × ℕ => (decide (z.1 ≤ z.2), z.1 * z.2)
  have maps : Set.MapsTo f (A : Set (ℕ × ℕ)) (↑((univ : Finset Bool) ×ˢ positiveRow N k)) := by
    rintro ⟨q,r⟩ hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    obtain ⟨u,v⟩ := mem_product.mp a
    obtain ⟨uq,pq⟩ := mem_filter.mp u
    obtain ⟨ur,pr⟩ := mem_filter.mp v
    obtain ⟨x,y⟩ := mem_Ioc.mp uq
    obtain ⟨s,t⟩ := mem_Ioc.mp ur
    have upper : q*r < N := (Nat.mul_le_mul y t).trans_lt (by rw [show 2*X*(2*X) = 4*X^2 by ring]; exact hn)
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr upper,?_,?_⟩⟩
    · exact (pq.odd_of_ne_two (by omega)).mul (pr.odd_of_ne_two (by omega))
    · apply (row_eq_iff ok u v).mp
      funext i
      exact congrFun b.symm ⟨i, i.isLt.trans_le hk⟩
  have inj : Set.InjOn f (A : Set (ℕ × ℕ)) := by
    rintro ⟨q,r⟩ hz ⟨t,u⟩ hw eq
    obtain ⟨a,_⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨b,c⟩ := mem_product.mp (mem_filter.mp hw).1
    have v := pair_product_eq (mem_filter.mp a).2 (mem_filter.mp b).2 (mem_filter.mp c).2
      (congrArg Prod.snd eq) (congrArg Prod.fst eq)
    exact Prod.ext v.1 v.2
  have w := card_le_card_of_injOn f maps inj
  rw [card_product,card_univ,Fintype.card_bool] at w
  exact e.trans_le w

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def oddPart (U : Finset ℕ) := (U.image primeCol).erase 2
def unitFlip (p : ℕ) : ℝ := if p % 4 = 3 then -1 else 1
def polarity (T : Finset ℕ) := ∏ p ∈ T, unitFlip p
def orientation (T : Finset ℕ) := ∏ p ∈ T, (jacobiSym (-1) p:ℝ)
def key (U : Finset ℕ) : Bool × Bool :=
  (decide (2 ∈ U.image primeCol),decide (polarity (oddPart U) = -1))
def twist (j : Bool × Bool) (q : ℕ) : ℝ :=
  (if j.1 then (jacobiSym 2 q:ℝ) else 1) * (if j.2 && decide (q % 4 = 3) then -1 else 1)
def actual (X : ℕ) (f : ℕ → ℝ) (U : Finset ℕ) :=
  ∑ q ∈ primes X, f q * (walsh (primeTable q) U:ℝ)
def normSq (X : ℕ) (f : ℕ → ℝ) := ∑ q ∈ primes X, f q ^ 2

variable {X k q p : ℕ} {U V T : Finset ℕ}

theorem odd_sub (s : U ⊆ range k) : oddPart U ⊆ testPrimes k 8 := by
  intro p hp
  obtain ⟨n,h⟩ := mem_erase.mp hp
  have y := image_mono (f := primeCol) s h
  have pp : p.Prime := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact Nat.prime_nth_prime _
  refine mem_filter.mpr ⟨y,fun dv => ?_⟩
  have d := pp.dvd_of_dvd_pow (show p ∣ 2^3 from dv)
  exact n ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)

theorem key_inj (h : key U = key V) (a : oddPart U = oddPart V) : U = V := by
  have e : 2 ∈ U.image primeCol ↔ 2 ∈ V.image primeCol := by
    simpa [key] using congrArg Prod.fst h
  have z : U.image primeCol = V.image primeCol := by
    ext p
    by_cases d : p = 2
    · rwa [d]
    simpa only [oddPart,mem_erase,and_iff_right d] using
      (show p ∈ oddPart U ↔ p ∈ oddPart V by rw [a])
  exact image_injective (show Function.Injective primeCol from
    Nat.nth_injective Nat.infinite_setOfPred_prime) z

theorem orient_abs (T : Finset ℕ) : |orientation T| = 1 := by
  rw [orientation,abs_prod]
  refine prod_eq_one fun p _ => ?_
  rcases jacobiSym.eq_one_or_neg_one (a := -1) (b := p) (by simp) with h|h <;> simp [h]

theorem polarity_abs (T : Finset ℕ) : |polarity T| = 1 := by
  rw [polarity,abs_prod]
  refine prod_eq_one fun p _ => ?_
  unfold unitFlip
  split <;> norm_num

theorem twist_abs (hx : 2 ≤ X) (h : q ∈ primes X) (j : Bool × Bool) : |twist j q| = 1 := by
  unfold twist
  have z := prime_sign h Nat.prime_two hx
  norm_num at z
  rcases z with a|a <;> split_ifs <;> norm_num [a]

theorem local_identity (_hx : 2 ≤ X) (h : q ∈ primes X) (pp : p.Prime) (u : 2 < p)
    (v : p ≤ X) :
    (jacobiSym (p:ℤ) q:ℝ) = (jacobiSym (-1) p:ℝ) *
      (if q % 4 = 3 then unitFlip p else 1) * shifted 0 p q := by
  have oq := (mem_filter.mp h).2.odd_of_ne_two (by have := (mem_Ioc.mp (mem_filter.mp h).1).1;omega)
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two u.ne')
  have a := prime_sign h pp v
  rw [← jacobiSym.quadratic_reciprocity_if po (Nat.odd_iff.mp oq)] at a ⊢
  simp only [shifted,Pi.zero_apply,zero_sub,rootBit,neg_root_cast pp,
    show -(q:ℤ) = (-1:ℤ)*q by ring,jacobiSym.mul_left,unitFlip]
  have b : jacobiSym (q:ℤ) p = 1 ∨ jacobiSym (q:ℤ) p = -1 := by split at a <;> omega
  rcases jacobiSym.eq_one_or_neg_one (a := -1) (b := p) (by simp) with g|g <;>
    rcases b with c|c <;> by_cases i : p % 4 = 3 <;> by_cases j : q % 4 = 3 <;> norm_num [i,j,g,c]

theorem odd_identity (hx : 2 ≤ X) (ok : Valid X k) (h : q ∈ primes X)
    (t : T ⊆ testPrimes k 8) :
    (∏ p ∈ T, (jacobiSym (p:ℤ) q:ℝ)) =
      orientation T * (if (decide (polarity T = -1) && decide (q % 4 = 3)) then -1 else 1) *
        signAt T q := by
  have e (p : ℕ) (b : p ∈ T) := test_info (dvd_refl 8) ok (t b)
  rw [prod_congr rfl (fun p b => local_identity hx h (e p b).1 (e p b).2.1 (e p b).2.2),
    prod_mul_distrib,prod_mul_distrib]
  unfold orientation signAt signal
  congr 2
  by_cases a : q % 4 = 3
  · rcases (abs_eq zero_le_one).mp (polarity_abs T) with b|b <;>
      norm_num [a,show (∏ p ∈ T, unitFlip p) = polarity T from rfl,b]
  simp [a]

theorem real_identity (hx : 2 ≤ X) (ok : Valid X k) (h : q ∈ primes X)
    (a : U ⊆ range k) :
    (walsh (primeTable q) U:ℝ) =
      orientation (oddPart U) * twist (key U) q * signAt (oddPart U) q := by
  have e (i : ℕ) (b : i ∈ U) : (sgn (primeTable q i):ℝ) = (jacobiSym (primeCol i:ℤ) q:ℝ) := by
    rcases prime_sign h (show (primeCol i).Prime from Nat.prime_nth_prime i) (ok i (mem_range.mp (a b))) with t|t <;>
      norm_num [primeTable,sgn,t]
  have j : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [walsh,Int.cast_prod,prod_congr rfl e,
    ← prod_image (f := fun p : ℕ => (jacobiSym (p:ℤ) q:ℝ)) j.injOn]
  have b := odd_identity hx ok h (odd_sub a)
  have z : (∏ p ∈ U.image primeCol, (jacobiSym (p:ℤ) q:ℝ)) =
      (if 2 ∈ U.image primeCol then (jacobiSym 2 q:ℝ) else 1) *
      (∏ p ∈ oddPart U, (jacobiSym (p:ℤ) q:ℝ)) := by
    split
    · rename_i v
      unfold oddPart
      simpa only [Nat.cast_ofNat] using
        (mul_prod_erase (U.image primeCol) (fun p : ℕ => (jacobiSym (p:ℤ) q:ℝ)) v).symm
    · rename_i v
      rw [one_mul,oddPart,erase_eq_of_notMem v]
  rw [z,b]
  simp [twist,key]
  ring_nf

theorem norm_twist (hx : 2 ≤ X) (j : Bool × Bool) (f : ℕ → ℝ) :
    normSq X (fun q => f q * twist j q) = normSq X f := by
  refine sum_congr rfl fun q h => ?_
  simp only [mul_pow,← sq_abs (twist j q),twist_abs hx h,one_pow,mul_one]

theorem actual_sq (hx : 2 ≤ X) (ok : Valid X k) (a : U ⊆ range k) (f : ℕ → ℝ) :
    actual X f U ^ 2 =
      read (fun q => f q * twist (key U) q) (primes X) (oddPart U) ^ 2 := by
  have e : actual X f U =
      orientation (oddPart U) * read (fun q => f q * twist (key U) q) (primes X) (oddPart U) := by
    rw [read,mul_sum]
    refine sum_congr rfl fun q h => ?_
    rw [real_identity hx ok h a]
    ring
  rw [e,mul_pow,← sq_abs (orientation _),orient_abs,one_pow,one_mul]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {α γ C : ℝ} {X k : ℕ} {w : ℕ → ℝ} {H : Masks}

def topMass (X : ℕ) (C : ℝ) := (16*C+1)*size X

theorem Control.total (v : Control X k α γ C w) (p : 0 < C) (l : 1 ≤ L X)
    (n : (X:ℝ) ≤ 8*size X*L X) :
    ∑ x ∈ Ico 0 (2*X), w x ≤ topMass X C := by
  apply (v.full 0 _).trans
  have g := zero_lt_one.trans_le l
  have a := div_le_self (Nat.cast_nonneg (α := ℝ) (size X)) l
  have t : (C*(↑(2*X-0:ℕ):ℝ))/L X ≤ 16*C*size X := by
    rw [div_le_iff₀ g,Nat.sub_zero]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left n p.le]
  unfold base topMass
  linarith only [a,t]

theorem keyed_fourth (hx : 2 ≤ X) (ok : Valid X k)
    (a : 1/2 < α) (i : 0 < k) (v : Control X k α γ C w) (p : 0 < C)
    (l : 1 ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (s : ∀ U ∈ H, U ⊆ range k) {j : Bool × Bool} (j0 : ∀ U ∈ H, key U = j)
    (f : ℕ → ℝ)
    (big : ∀ U ∈ H, 2*penalty α*(base X*tiny γ X)*normSq X f ≤ actual X f U ^ 2) :
    ∑ U ∈ H, actual X f U ^ 4 ≤ 2*penalty α*topMass X C^2*normSq X f^2 := by
  let g (q : ℕ) := f q * twist j q
  have inj : Set.InjOn oddPart (H : Set (Finset ℕ)) :=
    fun u hu z hz e => key_inj ((j0 u hu).trans (j0 z hz).symm) e
  have sub : primes X ⊆ Ico 0 (2*X) :=
    fun _ e => mem_Ico.mpr ⟨Nat.zero_le _,row_lt_twice hx e⟩
  have inc (U : Finset ℕ) (e : U ∈ H.image oddPart) : U ⊆ testPrimes k 8 := by
    obtain ⟨V,y,rfl⟩ := mem_image.mp e
    exact odd_sub (s V y)
  have eq (U : Finset ℕ) (e : U ∈ H) : (actual X f U)^2 = read g (primes X) (oddPart U)^2 := by
    rw [actual_sq hx ok (s U e),j0 U e]
  have fit (U : Finset ℕ) (e : U ∈ H.image oddPart) :
      2*penalty α*(base X*tiny γ X)*normSq X g ≤ read g (primes X) U ^ 2 := by
    obtain ⟨V,y,rfl⟩ := mem_image.mp e
    rw [← eq V y,show normSq X g = normSq X f from norm_twist hx j f]
    exact big V y
  have t := strong_fourth a i (fun x _ => v.pos x) inc (test_size _ _) (v.total p l n)
    (fun U h e s => v.small U h e s 0 _ le_rfl)
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans l)) (exp_pos _).le)
    sub v.cover g fit
  rw [sum_image inj,show (∑ q ∈ primes X, g q ^ 2) = normSq X f from norm_twist hx j f] at t
  exact le_trans (sum_le_sum fun U e => le_of_eq (by
    rw [show 4 = 2*2 by norm_num,pow_mul,eq U e,pow_mul])) t

theorem all_fourth (hx : 2 ≤ X) (ok : Valid X k)
    (a : 1/2 < α) (i : 0 < k) (v : Control X k α γ C w) (p : 0 < C)
    (l : 1 ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (s : ∀ U ∈ H, U ⊆ range k) (f : ℕ → ℝ)
    (big : ∀ U ∈ H, 2*penalty α*(base X*tiny γ X)*normSq X f ≤ actual X f U ^ 2) :
    ∑ U ∈ H, actual X f U ^ 4 ≤ 8*penalty α*topMass X C^2*normSq X f^2 := by
  rw [← sum_fiberwise H key]
  have b (j : Bool × Bool) (_ : j ∈ univ) :=
    keyed_fourth (H := H.filter (key · = j)) hx ok a i v p l n
      (fun _ h => s _ (mem_filter.mp h).1) (j := j) (fun _ h => (mem_filter.mp h).2) f
      (fun _ h => big _ (mem_filter.mp h).1)
  apply (sum_le_card_nsmul _ _ _ b).trans
  rw [nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

theorem cols_pos : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → 0 < cols X t := by
  filter_upwards [good_logs,eventually_size] with X h s
  intro t p
  have u : log 2 ≤ log (size X) :=
    log_le_log (by norm_num) (by linarith [s.2.1,s.2.2.2])
  have b : 0 ≤ t*F X := mul_nonneg p h.2.2.le
  apply Nat.le_floor
  rw [Nat.cast_one,one_le_div (log_pos (by norm_num : (1:ℝ)<2))]
  exact u.trans (le_add_of_nonneg_right b)

theorem prime_spectrum (g : 0 < γ) (u : γ < 1/2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ f : ℕ → ℝ, ∀ H : Masks, (∀ U ∈ H, U ⊆ range (cols X t)) →
      (∀ U ∈ H, size X * exp (-((log X)^γ)/4) * normSq X f ≤ actual X f U ^ 2) →
      ∑ U ∈ H, actual X f U ^ 4 ≤ B*(size X:ℝ)^2 * normSq X f ^ 2 := by
  obtain ⟨α,a,r⟩ := exists_between (show (1:ℝ)/2 < 1-γ by linarith)
  obtain ⟨C,c,h⟩ := prime_majorant (by linarith : 0 < α) g (by linarith)
  let B := 8 * penalty α * (16*C+1)^2
  have b : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (penalty_one a))
    (one_le_pow₀ (by linarith : 1 ≤ 16*C+1))
  refine ⟨B,b,?_⟩
  filter_upwards [h,eventually_size,good_logs,cols_pos,eventually_valid,
    L_top.eventually (eventually_ge_atTop (2*penalty α))] with X v n x k j z
  intro t i l f H s y
  obtain ⟨w,q⟩ := v t i l
  have p : 1 ≤ L X := by change 1 ≤ log X;linarith [n.2.1]
  have e : 2*penalty α*base X ≤ size X := by
    rw [base,← mul_div_assoc,div_le_iff₀ x.2.1]
    linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℝ) (size X))]
  have m : 0 ≤ normSq X f := sum_nonneg fun _ _ => sq_nonneg _
  have b' (U : Finset ℕ) (a : U ∈ H) :
      2*penalty α*(base X*tiny γ X)*normSq X f ≤ actual X f U ^ 2 := by
    have w := y U a
    rw [show log X = L X from rfl,rpow_def_of_pos x.2.1,mul_comm _ γ] at w
    rw [← mul_assoc (2*penalty α)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right e (show 0 ≤ tiny γ X from (exp_pos _).le)) m).trans w
  exact (all_fourth x.1 (j t l) a (k t i) q c p n.2.2.1 s f b').trans_eq
    (by unfold B topMass; ring)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def indicator (A : Finset ℕ) (x : ℕ) : ℝ := if x ∈ A then 1 else 0

def loud (k : ℕ) (A : Finset ℕ) (ε : ℝ) : Masks :=
  (range k).powerset.filter fun U => ε*A.card ≤ |(rawRead A U:ℝ)|

variable {X k : ℕ} {A U : Finset ℕ} {γ B ε : ℝ}

theorem norm_indicator (a : A ⊆ primes X) : normSq X (indicator A) = A.card := by
  have e : (primes X).filter (· ∈ A) = A := filter_mem_eq_inter.trans (inter_eq_right.mpr a)
  simp only [normSq,indicator,ite_pow,sq,zero_mul,← sum_filter,e,sum_const,
    nsmul_eq_mul,mul_one]

theorem actual_indicator (a : A ⊆ primes X) (U : Finset ℕ) :
    actual X (indicator A) U = rawRead A U := by
  have e : (primes X).filter (· ∈ A) = A := filter_mem_eq_inter.trans (inter_eq_right.mpr a)
  simp only [actual,indicator,ite_mul,one_mul,zero_mul,← sum_filter,e,raw_eq,reading,Int.cast_sum]

def Fourth (γ B : ℝ) (X k : ℕ) : Prop :=
  ∀ f : ℕ → ℝ, ∀ H : Masks, (∀ U ∈ H, U ⊆ range k) →
    (∀ U ∈ H, size X * tiny γ X * normSq X f ≤ actual X f U ^ 2) →
    ∑ U ∈ H, actual X f U ^ 4 ≤ B*(size X:ℝ)^2 * normSq X f ^ 2

theorem fourth_eventually (g : 0 < γ) (c : γ < 1/2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 → Fourth γ B X (cols X t) := by
  obtain ⟨B,b,v⟩ := prime_spectrum g c
  refine ⟨B,b,?_⟩
  filter_upwards [good_logs,v] with X a e
  intro t i j
  have r : exp (-((log X)^γ)/4) = tiny γ X := by
    rw [show log X = L X from rfl,rpow_def_of_pos a.2.1,mul_comm _ γ]
    rfl
  simp only [r] at e
  exact e t i j

theorem Fourth.count (v : Fourth γ B X k) (a : A ⊆ primes X) (n : 0 < A.card)
    (h : 0 < ε) (e : size X * tiny γ X ≤ ε^2*A.card) :
    (loud k A ε).card * ε^4 * (A.card:ℝ)^2 ≤ B*(size X:ℝ)^2 := by
  have b (U : Finset ℕ) (u : U ∈ loud k A ε) :
      ε * A.card ≤ |actual X (indicator A) U| := by
    rw [actual_indicator a]
    exact (mem_filter.mp u).2
  have y (U : Finset ℕ) (u : U ∈ loud k A ε) :
      size X * tiny γ X * normSq X (indicator A) ≤ actual X (indicator A) U ^ 2 := by
    rw [norm_indicator a]
    have z := pow_le_pow_left₀ (by positivity) (b U u) 2
    rw [sq_abs] at z
    linarith only [z,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) A.card)]
  have r := v (indicator A) (loud k A ε) (fun _ u => mem_powerset.mp (mem_filter.mp u).1) y
  have s : ∑ _U ∈ loud k A ε, (ε * A.card)^4 ≤
      ∑ U ∈ loud k A ε, (actual X (indicator A) U)^4 := by
    apply sum_le_sum
    intro U u
    have z := pow_le_pow_left₀ (by positivity) (b U u) 4
    rwa [Even.pow_abs (by decide : Even 4)] at z
  rw [sum_const,nsmul_eq_mul] at s
  rw [norm_indicator a] at r
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^2 by positivity)
  linarith only [s,r]

theorem Fourth.fixed (v : Fourth γ B X k) (x : 0 < size X) (h : 0 < ε) (e : tiny γ X ≤ ε^2) :
    ((loud k (primes X) ε).card:ℝ) ≤ B/ε^4 := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (size X:ℝ)^2 by positivity)
  exact v.count (Subset.refl _) x h ((mul_le_mul_of_nonneg_left e
    (Nat.cast_nonneg (α := ℝ) (size X))).trans_eq (mul_comm _ _))

theorem tiny_limit (g : 0 < γ) : Tendsto (tiny γ) atTop (𝓝 0) := by
  have u := Real.tendsto_exp_atBot.comp
    ((saving_large g).const_mul_atTop_of_neg (show -(1:ℝ)/4 < 0 by norm_num))
  refine u.congr' ?_
  exact Eventually.of_forall fun X => by simp only [Function.comp_apply,tiny];congr 1;ring

theorem fixed_readings :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ((loud (cols X t) (primes X) ε).card:ℝ) ≤ B/ε^4 := by
  obtain ⟨B,b,h⟩ := fourth_eventually (by norm_num : (0:ℝ)<1/4) (by norm_num)
  refine ⟨B,b,fun ε e => ?_⟩
  filter_upwards [h,size_economy,(tiny_limit (by norm_num : (0:ℝ)<1/4)).eventually
    (gt_mem_nhds (show 0 < ε^2 by positivity))] with X a p v
  exact fun t i j => (a t i j).fixed p.2.1 e v.le

theorem quota_factor : ∀ᶠ X : ℕ in atTop, (size X:ℝ) ≤ 2*L X*quota X := by
  filter_upwards [good_logs,eventually_quota] with X h t
  have p : (1:ℝ) ≤ quota X := by exact_mod_cast t.1
  have u : (size X : ℝ) / L X < (quota X : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [(div_lt_iff₀ h.2.1).mp (u.trans_le (by linarith : (quota X:ℝ)+1 ≤ 2*quota X))]

theorem tiny_scaled (g : 0 < γ) : ∀ᶠ X : ℕ in atTop, 2 * L X * tiny γ X ≤ 1 := by
  have a := ((saving_large g).const_div_atTop (log 2)).add (decay g)
  rw [add_zero] at a
  filter_upwards [good_logs, a.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with X h v
  have l := h.2.1
  rw [← add_div,div_lt_iff₀ (show 0 < saving γ X from exp_pos _)] at v
  rw [tiny,← log_le_log_iff (by positivity) (by norm_num),log_one,
    log_mul (by positivity) (by positivity), log_mul (by norm_num) l.ne',log_exp,
    show log (L X) = F X from rfl]
  linarith

theorem quota_readings :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ A ⊆ primes X, quota X ≤ A.card →
        ((loud (cols X t) A 1).card:ℝ) ≤ C*(L X)^2 := by
  have g : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨B,b,h⟩ := fourth_eventually g (by norm_num)
  refine ⟨4*B,by linarith,?_⟩
  filter_upwards [h,tiny_scaled g,quota_factor,eventually_quota,good_logs] with X f v y q x
  intro t i j A a n
  have l := x.2.1
  have m : 0 < A.card := lt_of_lt_of_le q.1 n
  have z : (size X:ℝ) ≤ 2*L X*A.card :=
    y.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast n) (by positivity))
  have r : size X * tiny (1/4) X ≤ (1:ℝ)^2*A.card := by
    apply le_trans (mul_le_mul_of_nonneg_right z (show 0 ≤ tiny (1/4) X from (exp_pos _).le))
    linarith only [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) A.card)]
  have u := (f t i j).count a m one_pos r
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^2 by positivity)
  linarith only [u,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) z 2)
    (show 0 ≤ B by linarith)]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

open Matrix

theorem distance_circle {U V W S : Finset ℕ} (u : U ⊆ S) (v : V ⊆ S) (w : W ⊆ S)
    {k : ℕ} (s : S.card ≤ k) :
    ((W ∆ V).card:ℝ) ≤ (U ∆ W).card + (U ∆ V).card ∧
    ((U ∆ V).card:ℝ) + (U ∆ W).card + (W ∆ V).card ≤ 2*k := by
  have i : W ∆ V ⊆ (U ∆ W) ∪ (U ∆ V) := by
    intro x
    simp only [mem_symmDiff,mem_union]
    tauto
  have j : U ∆ V ⊆ (S \ (U ∆ W)) ∪ (S \ (W ∆ V)) := by
    intro x e
    have a := (symmDiff_subset_union.trans (union_subset u v)) e
    rw [mem_union,Finset.mem_sdiff,Finset.mem_sdiff]
    simp only [mem_symmDiff] at e ⊢
    tauto
  have z := (card_le_card j).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (symmDiff_subset_union.trans (union_subset u w)),
    card_sdiff_of_subset (symmDiff_subset_union.trans (union_subset w v))] at z
  constructor
  · exact_mod_cast (card_le_card i).trans (card_union_le _ _)
  · have a := card_le_card (symmDiff_subset_union.trans (union_subset u w))
    have b := card_le_card (symmDiff_subset_union.trans (union_subset w v))
    exact_mod_cast (show (U ∆ V).card + (U ∆ W).card + (W ∆ V).card ≤ 2*k by omega)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  {U : ι → Finset ℕ} {S : Finset ℕ} {k : ℕ} {α : ℝ}

theorem walk_bound (s : ∀ i, U i ⊆ S) (t : S.card ≤ k)
    (d : ∀ i l, A i l ≠ 0 → α*k < ((U i ∆ U l).card:ℝ)) (r : ℕ)
    (i l : ι) (e : (A^r) i l ≠ 0) :
    (Even r → ((U i ∆ U l).card:ℝ) ≤ r * ((1-α)*k)) ∧
    (Odd r → (k:ℝ) - (U i ∆ U l).card ≤ r * ((1-α)*k)) := by
  induction r generalizing l with
  | zero =>
    have q : i = l := by
      by_contra v
      simp [v] at e
    subst l
    simp
  | succ r ih =>
    rw [pow_succ,Matrix.mul_apply] at e
    obtain ⟨j,_,a⟩ := exists_ne_zero_of_sum_ne_zero e
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp a
    have m := d j l b
    have z := ih j a
    obtain ⟨x,y⟩ := distance_circle (s i) (s l) (s j) t
    push_cast
    constructor
    · intro h
      have q := z.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h))
      linarith
    · intro h
      have q := z.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h))
      linarith

theorem odd_trace_zero {r : ℕ} (o : Odd r) (a : r*(1-α) < 1) (p : 0 < k)
    (s : ∀ i, U i ⊆ S) (t : S.card ≤ k)
    (d : ∀ i l, A i l ≠ 0 → α*k < ((U i ∆ U l).card:ℝ)) : (A^r).trace = 0 := by
  rw [Matrix.trace]
  apply sum_eq_zero
  intro i _
  by_contra e
  have b := (walk_bound s t d r i i e).2 o
  simp at b
  linarith only [b,mul_lt_mul_of_pos_right a (show 0 < (k:ℝ) by exact_mod_cast p)]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
  {D E α : ℝ} {k : ℕ} {U : ι → Finset ℕ} {S : Finset ℕ}

def distant (G : Matrix ι ι ℝ) (U : ι → Finset ℕ) (α : ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i l => if α*k < ((U i ∆ U l).card:ℝ) then G i l else 0

omit [Fintype ι] [DecidableEq ι] in
theorem distant_hermitian (h : G.IsHermitian) :
    (distant G U α k).IsHermitian := by
  ext i l
  rw [conjTranspose_apply,distant,of_apply,of_apply,symmDiff_comm (U l) (U i)]
  split
  · exact h.apply i l
  · exact star_zero _

omit [DecidableEq ι] in
theorem small_entries (y : 0 ≤ E)
    (d : ∀ i, |G i i| ≤ D) (e : ∀ i l, i ≠ l → |G i l| ≤ E) (x : ι → ℝ) :
    x ⬝ᵥ G *ᵥ x ≤ (D+(Fintype.card ι:ℝ)*E)*(x ⬝ᵥ x) := by
  have c := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) (fun i => |x i|)
  simp only [one_mul,sq_abs,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at c
  have b (i l : ι) :
      x i * (G i l * x l) ≤ (if i = l then D*x i^2 else 0) + E*(|x i| * |x l|) := by
    rw [← mul_assoc,mul_right_comm,mul_comm _ (G i l)]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    split
    · next u =>
      subst l
      rw [← sq,sq_abs]
      exact (mul_le_mul_of_nonneg_right (d i) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg y (sq_nonneg _)))
    · next u =>
      rw [zero_add]
      exact mul_le_mul_of_nonneg_right (e i l u) (by positivity)
  simp only [dotProduct,mulVec,mul_sum]
  apply (sum_le_sum fun i _ => sum_le_sum fun l _ => b i l).trans
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sq]
  rw [show (∑ i, |x i| * ∑ l, |x l|) = (∑ i, |x i|)^2 from (sum_mul _ _ _).symm.trans (sq _).symm]
  linarith only [mul_le_mul_of_nonneg_left c y]

omit [Fintype ι] [DecidableEq ι] in
theorem distant_support (i l : ι) (h : distant G U α k i l ≠ 0) :
    α*k < ((U i ∆ U l).card:ℝ) := by
  by_contra v
  simp [distant,v] at h

theorem two_parts {r : ℕ} {R : ℝ} (o : Odd r) (a : r*(1-α) < 1) (p : 0 < k)
    (s : ∀ i, U i ⊆ S) (t : S.card ≤ k) (g : G.IsHermitian)
    (q : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x)
    (m : (Fintype.card ι:ℝ) ≤ R^r) (z : 0 ≤ D) (y : 0 ≤ E)
    (d : ∀ i, |G i i| ≤ D)
    (e : ∀ i l, i ≠ l → ((U i ∆ U l).card:ℝ) ≤ α*k → |G i l| ≤ E)
    (x : ι → ℝ) : x ⬝ᵥ G *ᵥ x ≤ (1+R)*(D+(Fintype.card ι:ℝ)*E)*(x ⬝ᵥ x) := by
  let A := distant G U α k
  let B := D+(Fintype.card ι:ℝ)*E
  have h : A.IsHermitian := distant_hermitian g
  have tr : (A^r).trace = 0 := odd_trace_zero o a p s t (fun _ _ => distant_support _ _)
  have b (v : ι → ℝ) : v ⬝ᵥ G *ᵥ v - v ⬝ᵥ A *ᵥ v ≤ B*(v ⬝ᵥ v) := by
    rw [← dotProduct_sub,← sub_mulVec]
    refine small_entries y (fun i => ?_) (fun i l u => ?_) v
    · rw [Matrix.sub_apply,show A = distant G U α k from rfl,distant,of_apply]
      split
      · rwa [sub_self,abs_zero]
      · rw [sub_zero];exact d i
    · rw [Matrix.sub_apply,show A = distant G U α k from rfl,distant,of_apply]
      split
      · rwa [sub_self,abs_zero]
      · next n => rw [sub_zero]; exact e i l u (le_of_not_gt n)
  have lb (v : ι → ℝ) : -(B*(v ⬝ᵥ v)) ≤ v ⬝ᵥ A *ᵥ v := by linarith only [b v,q v]
  have hi := odd_spectral h o tr (by unfold B;positivity : 0 ≤ B) m lb x
  change _ ≤ (1+R)*B*(x ⬝ᵥ x)
  linarith only [hi,b x]

end
end GoldbachResearchTail.PF06.Balance
