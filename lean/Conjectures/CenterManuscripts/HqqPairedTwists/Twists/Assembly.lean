import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Positive
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Genus
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Definite
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Forest

-- Twists.Assembly.Defs
section

/-!
External interfaces from RankTheory/Flow.md and the collaborating
Genus, Definite, Forest and Untwist modules. The scalar killing a
difference of points is independent of the automorphism.
-/

namespace HqqPT.Assembly

open HqqTwin Genus Untwist
noncomputable section

def Same (P Q : APt) := ∃ m : ℕ, m ≠ 0 ∧ m • P = m • Q
def SignedPt (P Q : APt) := Same P Q ∨ Same P (-Q)

structure Compare : Prop where
  seven : ∀ {u v : ℕ}, Squarefree (u*v) → u % 8 = 7 → v % 8 = 1 →
    SignedPt (H u v) (A v • H u 1)
  five : ∀ {u v r : ℕ}, Squarefree (u*v) → u % 8 = 5 → v % 8 = 3 →
    Auxiliary u r → Odd (A r) →
    SignedPt (A r • H u v) (A v • H u r)

structure GenusLaws : Prop where
  nu_prod : ∀ {s : ℕ}, Squarefree s → s % 8 = 7 → ∀ {j : ℂ}, j ∈ packet s →
    (∏ p ∈ s.primeFactors, nu s p j) = 1
  turn_bij : ∀ {s : ℕ}, Squarefree s → s % 8 = 7 → ∀ g : Aut,
    Set.BijOn (turn s g) (↑(packet s) : Set ℂ) (↑(packet s) : Set ℂ)
  turn_pos : ∀ {s : ℕ}, Squarefree s → s % 8 = 7 → ∀ g : Aut, χ s.primeFactors g = 1 →
    ∀ {j : ℂ}, j ∈ packet s → action g (pt s j) = pt s (turn s g j) ∧
      ∀ p ∈ s.primeFactors, nu s p (turn s g j) = χ {p} g * nu s p j
  turn_neg : ∀ {s : ℕ}, Squarefree s → s % 8 = 7 → ∀ g : Aut, χ s.primeFactors g = -1 →
    ∀ {j : ℂ}, j ∈ packet s → pt s (turn s g j) + action g (pt s j) = -cusp ∧
      ∀ p ∈ s.primeFactors, nu s p (turn s g j) = hSign p * χ {p} g * nu s p j
  Z_defined : ∀ {s : ℕ}, Squarefree s → s % 8 = 7 → Defined s.primeFactors (Z s)
  Z_h : ∀ {s : ℕ}, Squarefree s → s % 8 = 7 → ∀ {g : Aut}, Signs s.primeFactors g hSign →
    Z s + action g (Z s) = (principal s).card • (-cusp)
  principal_odd : ∀ {s : ℕ}, Squarefree s → s % 8 = 7 →
    (Odd (principal s).card ↔ Definite.Full s)

structure UntwistLaws : Prop where
  exists_signs : ∀ {S : Finset ℕ} {ε : ℕ → ℤ}, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (∀ p ∈ S, ε p = 1 ∨ ε p = -1) → ∃ g, Signs S g ε
  triangle : ∀ {N r : ℕ}, Squarefree N → N % 8 = 5 → Auxiliary N r →
    ∀ {τ h : Aut}, Flip N.primeFactors r τ →
    ∀ {X P : APt}, Defined (insert r N.primeFactors) X →
    P = X + action τ X → P + action h P = HqqTwin.Sum.S →
    ∀ {m : ℕ}, m ≠ 0 → Anti N.primeFactors (m • P) → Triangle N

structure Laws : Prop where
  genus : GenusLaws
  untwist : UntwistLaws
  definite : DefiniteLaws
  forest : ForestLaw
  split : DefiniteSplit
  compare : Compare

end
end HqqPT.Assembly

end

-- Twists.Assembly.Subsets
section

/-!
Prime supports and characteristic-two subset convolution, used both
for the definite recurrence and for the last row of the inverse in
RankTheory/Flow.md, step 4.
-/

namespace HqqPT.Assembly

open Finset Smith
open scoped Classical

abbrev Support := Finset ℕ

def num (S : Support) := ∏ p ∈ S, p

def Primes (S : Support) := ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2

def large (n : ℕ) := n % 8 = 5 ∨ n % 8 = 7

variable {S T U V : Support} {p r n : ℕ}

theorem Primes.sub (h : Primes S) (hT : T ⊆ S) : Primes T :=
  fun p hp => h p (hT hp)

theorem Primes.diff (h : Primes S) (T : Support) : Primes (S \ T) :=
  h.sub sdiff_subset

theorem Primes.ins (h : Primes S) (hp : p.Prime) (hp' : p ≠ 2) : Primes (insert p S) := by
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact ⟨hp,hp'⟩
  exact h q hq

theorem Primes.fac (h : Primes S) : (num S).primeFactors = S :=
  Nat.primeFactors_prod (fun p hp => (h p hp).1)

theorem Primes.sq (h : Primes S) : Squarefree (num S) := by
  have hs := Nat.squarefree_prod_primeFactors (num S)
  rw [h.fac] at hs
  exact hs

theorem Primes.pos (h : Primes S) : 0 < num S :=
  Nat.pos_of_ne_zero h.sq.ne_zero

theorem Primes.odd (h : Primes S) : num S % 2 = 1 := by
  have h₂ : ¬2 ∣ num S := by
    intro hh
    have hp := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hh,h.sq.ne_zero⟩
    rw [h.fac] at hp
    exact (h _ hp).2 rfl
  omega

theorem Primes.gt (h : Primes S) (hne : S.Nonempty) : 1 < num S := by
  obtain ⟨p,hp⟩ := hne
  exact (h p hp).1.one_lt.trans_le (Nat.le_of_dvd h.pos (dvd_prod_of_mem _ hp))

theorem primes_of_odd (hn : n % 2 = 1) : Primes n.primeFactors := by
  intro p hp
  exact ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.odd_iff.mpr hn).ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩

@[simp] theorem num_empty : num ∅ = 1 := by simp [num]

theorem num_insert (hp : p ∉ S) : num (insert p S) = p*num S := prod_insert hp

theorem num_split (h : U ⊆ S) : num U*num (S \ U) = num S := by
  rw [mul_comm]
  exact prod_sdiff h

theorem num_dvd (h : U ⊆ S) : num U ∣ num S := ⟨_,(num_split h).symm⟩

theorem complement (h : U ⊆ S) : S \ (S \ U) = U := by
  ext q
  simp only [mem_sdiff]
  constructor
  · exact fun hx => of_not_not fun hu => hx.2 ⟨hx.1,hu⟩
  · exact fun hu => ⟨h hu,fun hx => hx.2 hu⟩

theorem card_split (h : U ⊆ S) : U.card + (S \ U).card = S.card := by
  rw [add_comm,card_sdiff_add_card_eq_card h]

theorem diff_insert (hr : r ∉ S) (h : U ⊆ S) :
    insert r S \ U = insert r (S \ U) := by
  ext p
  simp only [mem_sdiff,mem_insert]
  have hru : r ∉ U := fun hu => hr (h hu)
  by_cases hp : p = r
  · subst p;simp [hru]
  · simp [hp]

theorem odd_cases (h : n % 2 = 1) : small n ∨ large n := by
  unfold small large
  omega

theorem small_iff_not_large (h : n % 2 = 1) : small n ↔ ¬large n := by
  unfold small large
  omega

theorem large_mul {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    large (a*b) ↔ (large a ↔ small b) := by
  unfold large small
  rw [Nat.mul_mod]
  have h₁ : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have h₂ : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ | h₂ <;>
    rw [h₁,h₂] <;> decide

theorem parts_seven {u v : ℕ} (h : (u*v) % 8 = 7) (hu : large u) :
    (u % 8 = 7 ∧ v % 8 = 1) ∨ (u % 8 = 5 ∧ v % 8 = 3) := by
  rw [Nat.mul_mod] at h
  rcases hu with h₁ | h₁ <;> rw [h₁] at h <;> omega

theorem parts_small {u v : ℕ} (hu : small u) (hv : small v) :
    (u % 8 = 1 ∧ v % 8 = 1 ∧ (u*v) % 8 = 1) ∨
    (u % 8 = 3 ∧ v % 8 = 3 ∧ (u*v) % 8 = 1) ∨
    (u % 8 = 1 ∧ v % 8 = 3 ∧ (u*v) % 8 = 3) ∨
    (u % 8 = 3 ∧ v % 8 = 1 ∧ (u*v) % 8 = 3) := by
  rw [Nat.mul_mod]
  rcases hu with h₁ | h₁ <;> rcases hv with h₂ | h₂ <;> rw [h₁,h₂] <;> decide

theorem sum_complement {M : Type} [AddCommMonoid M] (S : Support) (f : Support → M) :
    (∑ U ∈ S.powerset, f (S \ U)) = ∑ U ∈ S.powerset, f U := by
  refine sum_bij (fun U _ => S \ U) (fun _ _ => mem_powerset.mpr sdiff_subset)
    ?_ ?_ (fun _ _ => rfl)
  · intro U hU V hV he
    exact (complement (mem_powerset.mp hU)).symm.trans
      ((congrArg (fun T => S \ T) he).trans (complement (mem_powerset.mp hV)))
  · intro U hu
    exact ⟨_,mem_powerset.mpr sdiff_subset,complement (mem_powerset.mp hu)⟩

/-- Reindex two nested sums by the minimal set and the increment.
The increment is a subset of the complement of the minimal set. -/
theorem sum_chains {M : Type} [AddCommMonoid M] (S : Support) (f : Support → Support → M) :
    (∑ U ∈ S.powerset, ∑ V ∈ U.powerset, f V U) =
      ∑ V ∈ S.powerset, ∑ W ∈ (S \ V).powerset, f V (V ∪ W) := by
  have h (U : Support) (hu : U ∈ S.powerset) : (∑ V ∈ U.powerset, f V U) =
      ∑ V ∈ S.powerset, if V ⊆ U then f V U else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext V
    simp only [mem_powerset,mem_filter]
    exact ⟨fun h => ⟨h.trans (mem_powerset.mp hu),h⟩,And.right⟩
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun V hv => ?_
  rw [← sum_filter]
  have hs := mem_powerset.mp hv
  refine sum_bij (fun U _ => U \ V) ?_ ?_ ?_ ?_
  · intro U hu
    have hh := mem_powerset.mp (mem_filter.mp hu).1
    exact mem_powerset.mpr fun p hp =>
      mem_sdiff.mpr ⟨hh (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
  · intro U hu T ht he
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp ht).2
    ext p
    by_cases h : p ∈ V
    · exact iff_of_true (h₁ h) (h₂ h)
    · simpa only [mem_sdiff,h,not_false_eq_true,and_true] using
        (show p ∈ U \ V ↔ p ∈ T \ V by rw [he])
  · intro W hw
    have hW := mem_powerset.mp hw
    refine ⟨V ∪ W,mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hs (hW.trans sdiff_subset)),subset_union_left⟩,?_⟩
    ext p
    simp only [mem_sdiff,mem_union]
    have h : p ∈ W → p ∉ V := fun hp => (mem_sdiff.mp (hW hp)).2
    tauto
  · intro U hu
    have h₁ := (mem_filter.mp hu).2
    rw [union_sdiff_of_subset h₁]

def conv (f g : Support → Bit) (S : Support) :=
  ∑ U ∈ S.powerset, f U * g (S \ U)

theorem conv_comm (f g : Support → Bit) (S : Support) : conv f g S = conv g f S := by
  unfold conv
  rw [← sum_complement S (fun U => f U*g (S \ U))]
  exact sum_congr rfl fun U hu => by rw [complement (mem_powerset.mp hu),mul_comm]

theorem conv_assoc (f g h : Support → Bit) (S : Support) :
    conv (conv f g) h S = conv f (conv g h) S := by
  unfold conv
  simp only [sum_mul,mul_sum]
  rw [sum_chains S (fun V U => f V*g (U \ V)*h (S \ U))]
  refine sum_congr rfl fun V _ => sum_congr rfl fun W hw => ?_
  have hs := mem_powerset.mp hw
  have h₁ : (V ∪ W) \ V = W := by
    ext p
    simp only [mem_sdiff,mem_union]
    have h : p ∈ W → p ∉ V := fun hp => (mem_sdiff.mp (hs hp)).2
    tauto
  have h₂ : S \ (V ∪ W) = (S \ V) \ W := by ext;simp only [mem_sdiff,mem_union];tauto
  rw [h₁,h₂,mul_assoc]

theorem conv_self (f : Support → Bit) (h : f ∅ = 1) (S : Support) :
    conv f f S = if S = ∅ then 1 else 0 := by
  unfold conv
  split
  · rename_i he
    subst S
    simp [h]
  · rename_i hn
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
    refine sum_involution (fun U _ => S \ U) ?_ ?_
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ hu => complement (mem_powerset.mp hu))
    · intro U hu
      rw [complement (mem_powerset.mp hu),mul_comm (f (S \ U)),twice]
    · intro U _ _ hU
      have hiff : p ∈ S \ U ↔ p ∈ U := by rw [hU]
      simp only [mem_sdiff,hp,true_and] at hiff
      tauto

theorem conv_cancel (f g : Support → Bit) (hg : g ∅ = 1) (S : Support) :
    conv (conv f g) g S = f S := by
  rw [conv_assoc,conv_comm]
  unfold conv
  simp only [show ∀ U, (∑ V ∈ U.powerset, g V*g (U \ V)) = if U = ∅ then 1 else 0
    from conv_self g hg]
  simp [ite_mul]

/-- Orthogonality of the independent signs. This is shared by the
definite fibre sum and the principal CM packet. -/
theorem sign_sum (S : Support) (f : ℕ → ℤ) (hf : ∀ i ∈ S, f i = 1 ∨ f i = -1) :
    (∑ U ∈ S.powerset, ∏ i ∈ U, f i) = if ∀ i ∈ S, f i = 1 then (2:ℤ)^S.card else 0 := by
  have he : (∏ i ∈ S, (f i+1)) = ∑ U ∈ S.powerset, ∏ i ∈ U, f i := by
    simpa using Finset.prod_add (s := S) f (fun _ => (1:ℤ))
  rw [← he]
  split
  · rename_i h
    calc
      _ = ∏ _i ∈ S, (2:ℤ) := prod_congr rfl fun i hi => by rw [h i hi];norm_num
      _ = _ := prod_const _
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hf'⟩ := h
    exact prod_eq_zero hi (by rw [(hf i hi).resolve_left hf'];norm_num)

theorem project {α M : Type} [AddCommGroup M] (S : Support) (X : Finset α)
    (f : α → ℕ → ℤ) (y : α → M) (hf : ∀ x ∈ X, ∀ i ∈ S, f x i = 1 ∨ f x i = -1) :
    (∑ U ∈ S.powerset, ∑ x ∈ X, (∏ i ∈ U, f x i) • y x) =
      ((2:ℤ)^S.card) • ∑ x ∈ X.filter (fun a => ∀ i ∈ S, f a i = 1), y x := by
  rw [sum_comm,smul_sum,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_smul,sign_sum S _ (hf x hx)]
  split <;> simp

noncomputable def typ (a : ℕ) (S : Support) : Bit := by
  classical
  exact if Forest.Good a S then 1 else 0

def pointed (p : ℕ) (f : Support → Bit) (S : Support) : Bit :=
  if p ∈ S then f S else 0

theorem rec_of_pointed (f : Support → Bit) (hf : f ∅ = 1)
    (h : ∀ T ⊆ S, ∀ p ∈ T, conv (pointed p f) f T = typ 3 T) : Forest.RecOn S f := by
  refine ⟨hf,fun T ht p hp => ?_⟩
  have hh : pointed p f T = conv (pointed p (typ 3)) f T := by
    rw [← conv_cancel (pointed p f) f hf T]
    unfold conv
    refine sum_congr rfl fun U hu => ?_
    by_cases hp' : p ∈ U
    · rw [pointed,ite_eq_left hp']
      exact congrArg (· * f (T \ U)) (h U ((mem_powerset.mp hu).trans ht) p hp')
    · rw [pointed,ite_eq_right hp',zero_mul]
      refine mul_eq_zero_of_left (sum_eq_zero fun V hv => ?_) _
      rw [pointed,ite_eq_right (show p ∉ V from fun hv' => hp' (mem_powerset.mp hv hv')),zero_mul]
  rw [pointed,ite_eq_left hp] at hh
  rw [hh,conv]
  refine sum_congr rfl fun U _ => ?_
  by_cases hp' : p ∈ U <;> by_cases hg : Forest.Good 3 U <;> simp [pointed,typ,hp',hg]

/-! Normalization of the two ternary coefficients. -/

noncomputable section

def exponent (S : Support) : ℕ :=
  if num S % 8 = 3 then S.card-1 else S.card

def den (S : Support) : ℤ := 2^exponent S

def C (S : Support) : ℤ := if small (num S) then A (num S) / den S else 0

def c (S : Support) : Bit := (C S : Bit)

theorem den_pos (S : Support) : 0 < den S := by unfold den;positivity

theorem C_zero (h : ¬ small (num S)) : C S = 0 := by rw [C,ite_eq_right h]

theorem c_zero (h : ¬ small (num S)) : c S = 0 := by rw [c,C_zero h,Int.cast_zero]

theorem A_one : A 1 = 1 := by
  have he : Definite.X 1 = {(1,0,0)} := by
    ext ⟨x,y,z⟩
    rw [Definite.mem_X,mem_singleton]
    constructor
    · rintro ⟨h₁,h₂⟩
      norm_num [Definite.lengthSq] at h₁
      norm_num [Definite.normalized] at h₂
      have hx : -1 ≤ x ∧ x ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg y,sq_nonneg z]
      have hy : -1 ≤ y ∧ y ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg x,sq_nonneg z]
      have hz : -1 ≤ z ∧ z ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
      simp only [Prod.mk.injEq]
      omega
    · intro h
      rw [h]
      norm_num [Definite.lengthSq,Definite.normalized]
  rw [A,he,sum_singleton]
  decide

@[simp] theorem C_empty : C ∅ = 1 := by
  norm_num [C,small,den,exponent,A_one]

@[simp] theorem c_empty : c ∅ = 1 := by simp [c]

def Wt (S U : Support) : ℤ := weighted (num U) (num (S \ U))

theorem wt_empty (S : Support) : Wt S ∅ = A (num S) := by
  simp [Wt,weighted,A]

theorem fibre (h : Primes S) (hp : p ∈ S) :
    (∑ U ∈ (S.erase p).powerset, Wt S U) =
      (2:ℤ)^(S.card-1) * ∑ L ∈ Definite.Y (num S) p (fun _ => 1), Definite.mu L := by
  let f (x : Definite.Triple) (i : ℕ) := Definite.nu i x
  let X := Definite.X (num S)
  have hf (x : Definite.Triple) (_ : x ∈ X) (i) (_ : i ∈ S.erase p) :
      f x i = 1 ∨ f x i = -1 := by unfold f Definite.nu;split <;> simp
  have hY : Definite.Y (num S) p (fun _ => 1) =
      X.filter fun x => ∀ i ∈ S.erase p, f x i = 1 := by
    rw [Definite.Y,h.fac]
    refine filter_congr fun x _ => ?_
    constructor
    · intro h i hi
      exact h i (mem_erase.mp hi).2 (mem_erase.mp hi).1
    · exact fun h i hi hne => h i (mem_erase.mpr ⟨hne,hi⟩)
  rw [hY,← card_erase_of_mem hp]
  have hh := project (S.erase p) X f Definite.mu hf
  simp only [smul_eq_mul] at hh
  rw [← hh]
  refine sum_congr rfl fun U hu => ?_
  have hU := (mem_powerset.mp hu).trans (erase_subset _ _)
  rw [Wt,weighted,num_split hU,(h.sub hU).fac]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem cast_mu (x : Definite.Triple) : (Definite.mu x : Bit) = 1 := by
  unfold Definite.mu
  split
  · simp
  · decide

theorem cast_card (k : ℕ) : (k : Bit) = 1 ↔ Odd k := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.natCast_zmod_two]
    simp [← Nat.not_even_iff_odd,h]
  · rw [h.natCast_zmod_two]
    simp [h]

theorem fibre_value (d : DefiniteLaws) (h : Primes S) (hp : p ∈ S)
    (hs : small (num S)) :
    ∃ q : ℤ, (∑ U ∈ (S.erase p).powerset, Wt S U) = den S*q ∧ (q : Bit) = typ 3 S := by
  have hm : p ∈ (num S).primeFactors := h.fac.symm ▸ hp
  rw [fibre h hp]
  rcases hs with h₁ | h₃
  · obtain ⟨k,hk⟩ := d.four_one h.sq h₁ (h.gt ⟨p,hp⟩) hm (fun _ => 1)
    have he : den S = 2^(S.card-1)*2 := by
      rw [den,exponent,ite_eq_right (by omega : num S % 8 ≠ 3),← pow_succ,
        Nat.sub_add_cancel (card_pos.mpr ⟨p,hp⟩)]
    refine ⟨2*k,by rw [hk,he];ring,?_⟩
    have hnot : ¬Forest.Good 3 S := fun h => by have : num S % 8 = 3 := h.2.2;omega
    rw [typ,ite_eq_right hnot,Int.cast_mul,show ((2:ℤ):Bit) = 0 by decide,zero_mul]
  · let Y := Definite.Y (num S) p (fun _ => 1)
    have hh : Odd Y.card ↔ Forest.Good 3 S := by
      have he := d.odd_three h.sq h₃ hm (fun _ => 1) (fun _ _ _ => .inl rfl)
      change Odd Y.card ↔ Definite.Full (num S) at he
      rw [Definite.Full,h.fac] at he
      exact he.trans ⟨fun hg => ⟨⟨p,hp⟩,hg,h₃⟩,fun hg => hg.2.1⟩
    refine ⟨∑ x ∈ Y, Definite.mu x,by rw [den,exponent,ite_eq_left h₃],?_⟩
    rw [Int.cast_sum]
    simp only [cast_mu,sum_const,nsmul_eq_mul,mul_one]
    rw [typ]
    split
    · exact (cast_card _).mpr (hh.mpr ‹_›)
    · by_contra hne
      exact ‹¬Forest.Good 3 S› (hh.mp ((cast_card _).mp (one_of_ne_zero hne)))

def Normal (S : Support) := small (num S) → A (num S) = den S*C S

theorem norm_split (h : U ⊆ S) (hu : Normal U) (hv : Normal (S \ U)) :
    splitValue (num U) (num (S \ U)) = den S*(C U*C (S \ U)) := by
  let V := S \ U
  have hn : num U*num V = num S := num_split h
  have hcard : U.card+V.card = S.card := card_split h
  change Normal V at hv
  change splitValue (num U) (num V) = den S*(C U*C V)
  have hne (W : Support) (hw : num W % 8 = 3) : 0 < W.card := by
    apply card_pos.mpr
    by_contra! he
    rw [he,num_empty] at hw
    omega
  by_cases hU : small (num U)
  · by_cases hV : small (num V)
    · have hw : splitValue (num U) (num V) =
          (if num U % 8 = 3 ∧ num V % 8 = 3 then (4:ℤ) else 1)*A (num U)*A (num V) := by
        unfold splitValue
        rw [ite_eq_left (show (num U % 8 = 1 ∨ num U % 8 = 3) ∧
          (num V % 8 = 1 ∨ num V % 8 = 3) from ⟨hU,hV⟩)]
        split <;> ring
      have he : (if num U % 8 = 3 ∧ num V % 8 = 3 then (4:ℤ) else 1)*den U*den V = den S := by
        by_cases hh : num U % 8 = 3 ∧ num V % 8 = 3
        · have hU' := hne U hh.1
          have hV' := hne V hh.2
          have hs : num S % 8 = 1 := by rw [← hn,Nat.mul_mod,hh.1,hh.2]
          rw [ite_eq_left hh,show (4:ℤ) = 2^2 by decide,den,den,den,← pow_add,← pow_add]
          congr 1
          simp only [exponent,hh.1,hh.2,hs,ite_true,show ¬(1:ℕ) = 3 by decide,ite_false]
          omega
        · rw [ite_eq_right hh,one_mul,den,den,den,← pow_add]
          congr 1
          rcases parts_small hU hV with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
          all_goals rw [hn] at c
          all_goals try exact (hh ⟨a,b⟩).elim
          all_goals unfold exponent
          all_goals have hx : num U % 8 = 3 → 0 < U.card := hne U
          all_goals have hy : num V % 8 = 3 → 0 < V.card := hne V
          all_goals split_ifs <;> omega
      rw [hw,hu hU,hv hV,← he]
      ring
    · have ht : ¬(num U % 8 = 3 ∧ num V % 8 = 3) := fun hx => hV (.inr hx.2)
      unfold small at hV
      simp [splitValue,ht,hV,C_zero (S := V) hV]
  · have ht : ¬(num U % 8 = 3 ∧ num V % 8 = 3) := fun hx => hU (.inr hx.1)
    unfold small at hU
    simp [splitValue,ht,hU,C_zero (S := U) hU]

end

theorem proper (hp : p ∈ S) (hU : U ∈ (S.erase p).powerset) (hne : U ≠ ∅) :
    U ⊂ S ∧ S \ U ⊂ S ∧ (S \ U).Nonempty := by
  have h := mem_powerset.mp hU
  have hs := h.trans (erase_subset _ _)
  have h₁ : p ∉ U := fun hx => (mem_erase.mp (h hx)).1 rfl
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hne
  exact ⟨⟨hs,fun he => h₁ (he hp)⟩,⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hs hq))).2 hq⟩,
    ⟨p,mem_sdiff.mpr ⟨hp,h₁⟩⟩⟩

theorem proper_split (d : DefiniteSplit) (h : Primes S) (hn : small (num S))
    (hp : p ∈ S) (hU : U ∈ (S.erase p).powerset) (hne : U ≠ ∅)
    (hu : Normal U) (hv : Normal (S \ U)) :
    Signed (Wt S U) (den S*(C U*C (S \ U))) := by
  obtain ⟨h₁,h₂,h₃⟩ := proper hp hU hne
  rw [← norm_split h₁.1 hu hv]
  exact d (by rw [num_split h₁.1];exact h.sq) (by rw [num_split h₁.1];exact hn)
    ((h.sub h₁.1).gt (nonempty_iff_ne_empty.mpr hne)) ((h.sub h₂.1).gt h₃)

theorem normalized (d : DefiniteLaws) (t : DefiniteSplit) (h : Primes S) : Normal S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hn
    rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
    · subst S
      norm_num [den,exponent,A_one]
    have h₀ : (∅ : Support) ∈ (S.erase p).powerset := mem_powerset.mpr (empty_subset _)
    have hd : den S ∣ ∑ U ∈ (S.erase p).powerset.erase ∅, Wt S U := by
      apply dvd_sum
      intro U hu
      obtain ⟨he,hU⟩ := mem_erase.mp hu
      obtain ⟨h₁,h₂,_⟩ := proper hp hU he
      have hh := proper_split t h hn hp hU he (ih U h₁ (h.sub h₁.1))
        (ih _ h₂ (h.sub h₂.1))
      rcases hh with hh | hh
      · rw [hh];exact dvd_mul_right _ _
      · rw [hh];exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨q,hq,_⟩ := fibre_value d h hp hn
    rw [← add_sum_erase _ _ h₀,wt_empty] at hq
    have hw : den S ∣ A (num S) :=
      (dvd_add_left hd).mp ⟨q,hq⟩
    rw [C,ite_eq_left hn,Int.mul_ediv_cancel' hw]

theorem signed_div {a b d : ℤ} (hd : d ≠ 0) (h : Signed a (d*b)) :
    a = d*(a/d) ∧ ((a/d : ℤ) : Bit) = (b : Bit) := by
  rcases h with rfl | rfl
  · rw [Int.mul_ediv_cancel_left _ hd];exact ⟨rfl,rfl⟩
  · rw [← mul_neg,Int.mul_ediv_cancel_left _ hd,Int.cast_neg]
    exact ⟨rfl,neg_eq_of_add_eq_zero_left (twice _)⟩

theorem point_normalized (d : DefiniteLaws) (t : DefiniteSplit) (h : Primes S)
    (hp : p ∈ S) (hs : small (num S)) :
    (∑ U ∈ (S.erase p).powerset, c U*c (S \ U)) = typ 3 S := by
  let F (U : Support) := Wt S U / den S
  have hf (U) (hu : U ∈ (S.erase p).powerset) :
      Wt S U = den S*F U ∧ (F U : Bit) = c U*c (S \ U) := by
    have hw : Signed (Wt S U) (den S*(C U*C (S \ U))) := by
      by_cases he : U = ∅
      · subst U
        left
        rw [wt_empty,C_empty,one_mul,sdiff_empty]
        exact normalized d t h hs
      obtain ⟨h₁,h₂,_⟩ := proper hp hu he
      exact proper_split t h hs hp hu he (normalized d t (h.sub h₁.1))
        (normalized d t (h.sub h₂.1))
    have hh := signed_div (den_pos S).ne' hw
    rw [Int.cast_mul] at hh
    exact hh
  obtain ⟨q,hq,hq'⟩ := fibre_value d h hp hs
  have he : (∑ U ∈ (S.erase p).powerset, F U) = q := by
    apply mul_left_cancel₀ (den_pos S).ne'
    rw [mul_sum,← hq]
    exact sum_congr rfl fun U hu => (hf U hu).1.symm
  rw [← hq',← he,Int.cast_sum]
  exact sum_congr rfl fun U hu => (hf U hu).2.symm

theorem point_conv (d : DefiniteLaws) (t : DefiniteSplit) (h : Primes S)
    (hp : p ∈ S) : conv (pointed p c) c S = typ 3 S := by
  rw [conv_comm,conv]
  by_cases hs : small (num S)
  · rw [← point_normalized d t h hp hs]
    have he : (S.erase p).powerset = S.powerset.filter (fun U => p ∉ U) := by
      ext U
      rw [mem_powerset,mem_filter,mem_powerset]
      constructor
      · intro hU
        exact ⟨hU.trans (erase_subset _ _),fun hp => (mem_erase.mp (hU hp)).1 rfl⟩
      · rintro ⟨hU,hp⟩ q hq
        exact mem_erase.mpr ⟨fun e => hp (e ▸ hq),hU hq⟩
    rw [he,sum_filter]
    exact sum_congr rfl fun U _ => by by_cases he : p ∈ U <;> simp [pointed,hp,he]
  · have ht : ¬ Forest.Good 3 S := fun hh => hs (.inr hh.2.2)
    rw [typ,ite_eq_right ht]
    apply sum_eq_zero
    intro U hU
    by_cases hu : small (num U)
    · have hv : ¬small (num (S \ U)) := by
        intro hv
        apply hs
        rw [← num_split (mem_powerset.mp hU)]
        have hh := parts_small hu hv
        unfold small
        tauto
      simp [pointed,c_zero hv]
    · rw [c_zero hu,zero_mul]

theorem recurrence (d : DefiniteLaws) (t : DefiniteSplit) (h : Primes S) :
    Forest.RecOn S c :=
  rec_of_pointed c c_empty (fun _ ht _ hp => point_conv d t (h.sub ht) hp)

end HqqPT.Assembly

end

-- Twists.Assembly.Characters
section

/-!
Fourier expansion of the full packet and elimination of cusp translation.
See RankTheory/Flow.md, step 1. Complementary weights are equal, since
the product of the genus signs is one. We select one representative with
residue 5 or 7. There is no vanishing assumption for the other label.
-/

namespace HqqPT.Assembly

open Finset Smith Genus Untwist HqqTwin
open scoped Classical
noncomputable section

namespace Same

variable {X Y Z X' Y' : APt}

private theorem nat_neg (m : ℕ) (P : APt) : m • (-P) = -(m • P) := by
  rw [← natCast_zsmul, zsmul_neg, natCast_zsmul]

theorem refl (X : APt) : Same X X := ⟨1,one_ne_zero,rfl⟩
theorem of_eq (he : X = Y) : Same X Y := he ▸ Same.refl X

theorem symm (h : Same X Y) : Same Y X := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,h.symm⟩

theorem trans (h : Same X Y) (k : Same Y Z) : Same X Z := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  refine ⟨b*a,mul_ne_zero hb ha,?_⟩
  rw [mul_smul,h,smul_comm b a,k,mul_comm b a,mul_smul]

theorem add (h : Same X Y) (h' : Same X' Y') : Same (X+X') (Y+Y') := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,h'⟩ := h'
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  rw [nsmul_add,nsmul_add,mul_smul,mul_smul,mul_smul,mul_smul,
    smul_comm a b X,smul_comm a b Y,h,h']

theorem neg (h : Same X Y) : Same (-X) (-Y) := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,by rw [nat_neg,nat_neg,h]⟩

theorem sub (h : Same X Y) (h' : Same X' Y') : Same (X-X') (Y-Y') := by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact h.add h'.neg

theorem smul (h : Same X Y) (k : ℤ) : Same (k • X) (k • Y) := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,by rw [smul_comm m k,smul_comm m k,h]⟩

theorem sum {ι : Type} (s : Finset ι) {f g : ι → APt} (h : ∀ i ∈ s, Same (f i) (g i)) :
    Same (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Same.refl (0 : APt)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem cancel {k : ℤ} (hk : k ≠ 0) (h : Same (k • X) (k • Y)) : Same X Y := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m*k.natAbs,mul_ne_zero hm (by omega),?_⟩
  have hh : m • (|k| • X) = m • (|k| • Y) := by
    rcases le_total 0 k with h₁ | h₁
    · rwa [abs_of_nonneg h₁]
    rw [abs_of_nonpos h₁,neg_smul,neg_smul,nat_neg,nat_neg,h]
  rw [Int.abs_eq_natAbs,natCast_zsmul,natCast_zsmul] at hh
  rw [mul_smul,mul_smul,hh]

end Same

variable {S U : Support} {g : Aut}

theorem chi_square (U : Support) (g : Aut) : χ U g * χ U g = 1 := by
  rcases chi_cases U g with h | h <;> rw [h] <;> norm_num

theorem chi_prod (h : Primes U) (g : Aut) :
    (∏ p ∈ U, χ {p} g) = χ U g := by
  have hh : Signs U g (fun p => χ {p} g) := by
    intro p _
    simpa only [roots,prod_singleton] using map_roots {p} g
  exact (hh.chi_eq (Subset.refl _) (fun p hp => (h p hp).1.ne_zero)).symm

def sign (a : Bit) : ℤ := if a = 0 then 1 else -1

theorem sign_add (x y : Bit) : sign (x+y) = sign x*sign y := by
  revert x y
  decide

theorem sign_prod (S : Support) (f : ℕ → Bit) :
    (∏ p ∈ S, sign (f p)) = sign (∑ p ∈ S, f p) := by
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,ih,sign_add]

theorem hSign_prod (h : Primes U) (hu : large (num U)) :
    (∏ p ∈ U, hSign p) = -1 := by
  have he (x y : Bit) : (if x = y then (1:ℤ) else -1) = sign (x+y) := by
    revert x y
    decide
  have hn := negBit_prod h.sq h.odd
  have ht := twoBit_prod h.sq h.odd
  rw [h.fac] at hn ht
  simp only [hSign,he]
  rw [sign_prod U (fun p => negBit p+bit p 2),sum_add_distrib,hn,ht]
  rcases hu with hu | hu
  · rw [ite_eq_right (by omega : ¬num U % 4=3),ite_eq_left (.inr hu)]
    decide
  · rw [ite_eq_left (by omega : num U % 4=3),
      ite_eq_right (by omega : ¬(num U % 8=3 ∨ num U % 8=5))]
    decide

def label (s : ℕ) (U : Support) (j : ℂ) := ∏ p ∈ U, nu s p j
def packetSum (S U : Support) : APt := ∑ j ∈ packet (num S), label (num S) U j • pt (num S) j

theorem packetSum_eq (h : Primes S) (hu : U ⊆ S) :
    packetSum S U = H (num U) (num (S \ U)) := by
  rw [H,num_split hu,(h.sub hu).fac]
  rfl

theorem weight_complement (d : GenusLaws) (h : Primes S) (hs : num S % 8 = 7)
    (hu : U ⊆ S) {j : ℂ} (hj : j ∈ packet (num S)) :
    label (num S) (S \ U) j = label (num S) U j := by
  have hp : label (num S) (S \ U) j * label (num S) U j = 1 := by
    have hn := d.nu_prod h.sq hs hj
    rw [h.fac] at hn
    rw [label,label,prod_sdiff hu]
    exact hn
  have hs' : label (num S) U j * label (num S) U j = 1 := by
    unfold label
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have ht := nu_sign h.sq hs (p := p) (by rw [h.fac];exact hu hp) hj
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  calc
    _ = label (num S) (S \ U) j * (label (num S) U j * label (num S) U j) := by rw [hs',mul_one]
    _ = _ := by rw [← mul_assoc,hp,one_mul]

theorem packet_complement (d : GenusLaws) (h : Primes S) (hs : num S % 8 = 7)
    (hu : U ⊆ S) : packetSum S (S \ U) = packetSum S U :=
  sum_congr rfl fun _ hj => by rw [weight_complement d h hs hu hj]

def kept (S : Support) := S.powerset.filter (fun U => large (num U))

theorem expand (d : GenusLaws) (h : Primes S) (hs : num S % 8 = 7) :
    ((2:ℤ)^S.card) • Z (num S) = (2:ℤ) • ∑ U ∈ kept S, packetSum S U := by
  have hall : (∑ U ∈ S.powerset, packetSum S U) = ((2:ℤ)^S.card) • Z (num S) := by
    unfold packetSum label Z principal
    rw [h.fac]
    exact project _ _ (fun j p => nu (num S) p j) _ fun _ hj p hp =>
      nu_sign h.sq hs (by rw [h.fac];exact hp) hj
  let f (U : Support) := if large (num U) then packetSum S U else 0
  have eq : (∑ U ∈ kept S, packetSum S U) = ∑ U ∈ S.powerset, f U := by rw [kept,sum_filter]
  rw [eq,← hall,two_zsmul]
  nth_rw 2 [← sum_complement S f]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U hu => ?_
  have hU := mem_powerset.mp hu
  have he := (large_mul (h.sub hU).odd (h.diff U).odd).mp
    (by rw [num_split hU];exact .inr hs)
  rw [small_iff_not_large (h.diff U).odd] at he
  by_cases h₁ : large (num U)
  · simp only [f,ite_eq_left h₁,ite_eq_right (he.mp h₁),add_zero]
  · have h₂ := of_not_not (mt he.mpr h₁)
    simp only [f,ite_eq_right h₁,ite_eq_left h₂,zero_add,packet_complement d h hs hU]

theorem cusp_four : (4 : ℤ) • (-cusp) = 0 := by
  rw [show (4 : ℤ) = 2*2 by decide,mul_smul,two_zsmul,two_zsmul,
    HqqTwin.Sum.double_T (T := -cusp) (.inr rfl),HqqTwin.Sum.S_double]

theorem act_term {P Q : APt} {a b z : ℤ} (hz : z*z = 1)
    (h : (action g P = Q ∧ b = z*a) ∨ (Q+action g P = -cusp ∧ b = -z*a)) :
    action g ((4:ℤ) • (a • P)) = z • ((4:ℤ) • (b • Q)) := by
  rw [map_zsmul,map_zsmul,smul_comm (4:ℤ) a,smul_comm (4:ℤ) b,← mul_smul z b]
  rcases h with ⟨hp,rfl⟩ | ⟨hp,rfl⟩
  · rw [hp,← mul_assoc,hz,one_mul]
  · have hq : (4:ℤ) • action g P = -((4:ℤ) • Q) := by
      symm
      apply neg_eq_of_add_eq_zero_left
      rw [add_comm,← zsmul_add,hp,cusp_four]
    rw [hq,← mul_assoc,mul_neg,hz,neg_mul,one_mul,neg_smul,zsmul_neg]

theorem pure (d : GenusLaws) (h : Primes S) (hs : num S % 8 = 7)
    (hu : U ⊆ S) (hl : large (num U)) :
    Anti U ((4:ℤ) • packetSum S U) := by
  intro g
  let s := num S
  have ht := d.turn_bij h.sq hs g
  unfold packetSum
  rw [smul_sum,map_sum,smul_sum]
  refine sum_bij (fun j _ => turn s g j)
    (fun _ hj => ht.mapsTo hj) (fun _ hj _ hk he => ht.injOn hj hk he) ?_ ?_
  · intro j hj
    obtain ⟨k,hk,he⟩ := ht.surjOn hj
    exact ⟨k,hk,he⟩
  · intro j hj
    have hm : U ⊆ s.primeFactors := by unfold s;rw [h.fac];exact hu
    apply act_term (chi_square U g)
    rcases chi_cases s.primeFactors g with hg | hg
    · obtain ⟨h₁,h₂⟩ := d.turn_pos h.sq hs g hg hj
      left
      refine ⟨h₁,?_⟩
      unfold label
      rw [← chi_prod (h.sub hu) g,← prod_mul_distrib]
      exact prod_congr rfl (fun i hi => h₂ i (hm hi))
    · obtain ⟨h₁,h₂⟩ := d.turn_neg h.sq hs g hg hj
      right
      refine ⟨h₁,?_⟩
      have he : label s U (turn s g j) =
          (∏ i ∈ U, hSign i)*(∏ i ∈ U, χ {i} g)*label s U j := by
        unfold label
        rw [← prod_mul_distrib,← prod_mul_distrib]
        exact prod_congr rfl fun i hi => h₂ i (hm hi)
      rw [hSign_prod (h.sub hu) hl,chi_prod (h.sub hu) g,neg_one_mul] at he
      exact he

theorem chi_fix {X : Support} (h : Fixes X g) : χ X g = 1 := by
  have hh : g (roots X) = roots X := by
    unfold roots
    rw [map_prod]
    exact prod_congr rfl h
  rw [χ,ite_eq_left hh]

theorem chi_flip {r : ℕ} (h : Primes U) (hf : Flip S r g) (hs : U ⊆ insert r S)
    (hr : r ∈ U) : χ U g = -1 := by
  have hh : Fixes (U.erase r) g := by
    intro p hp
    obtain ⟨hne,hu⟩ := mem_erase.mp hp
    exact hf.1 p ((mem_insert.mp (hs hu)).resolve_left hne)
  have he : (∏ p ∈ U, χ {p} g) = χ {r} g * ∏ p ∈ U.erase r, χ {p} g :=
    (mul_prod_erase U (fun p => χ {p} g) hr).symm
  have hm : χ {r} g = -1 := by
    unfold χ roots
    rw [prod_singleton,hf.2,ite_eq_right]
    intro e
    have hne := rho_ne_zero (h r hr).1.ne_zero
    exact hne (by linear_combination (norm := ring) -e/2)
  rw [← chi_prod h,he,hm,chi_prod (h.sub (erase_subset _ _)),chi_fix hh,mul_one]

theorem image_unique {P : APt} (h : Defined S P) {a b : Aut}
    (he : ∀ p ∈ S, a (ρ p) = b (ρ p)) : action a P = action b P := by
  have hfix : Fixes S (a.trans b.symm) := by
    intro p hp
    rw [RingEquiv.trans_apply,he p hp,b.symm_apply_apply]
  have hh := h _ hfix
  rw [HqqTwin.Sum.act_comp] at hh
  have hi (X : APt) : action (RingEquiv.refl ℂ) X = X := by cases X <;> rfl
  calc
    _ = action b (action b.symm (action a P)) := by
      rw [← HqqTwin.Sum.act_comp]
      simpa using (hi (action a P)).symm
    _ = _ := by rw [hh]

theorem act_commute {P : APt} (h : Defined S P) (a b : Aut) :
    action a (action b P) = action b (action a P) := by
  rw [← HqqTwin.Sum.act_comp,← HqqTwin.Sum.act_comp]
  apply image_unique h
  intro p _
  rw [RingEquiv.trans_apply,RingEquiv.trans_apply]
  rcases map_rho a p with ha | ha <;> rcases map_rho b p with hb | hb <;>
    rw [ha,hb] <;> simp [map_neg,ha,hb]

theorem average (d : GenusLaws) (h : Primes S) (hs : num S % 8 = 7)
    {T : Support} {r : ℕ} {τ : Aut} (hf : Flip T r τ)
    (hS : S ⊆ insert r T) (hT : T ⊆ S) :
    (4*(2:ℤ)^S.card) • (Z (num S)+action τ (Z (num S))) =
      (16:ℤ) • ∑ U ∈ kept T, packetSum S U := by
  let F (U : Support) := packetSum S U
  have h₁ : kept T ⊆ kept S := by
    intro U hu
    obtain ⟨hU,hL⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hU).trans hT),hL⟩
  let k (U : Support) : APt := (8:ℤ) • F U + action τ ((8:ℤ) • F U)
  have he (U : Support) (hu : U ∈ kept S) :
      k U = (8:ℤ) • F U + χ U τ • ((8:ℤ) • F U) := by
    obtain ⟨hU,hl⟩ := mem_filter.mp hu
    have ha := pure d h hs (mem_powerset.mp hU) hl τ
    change action τ ((4:ℤ) • F U) = _ • ((4:ℤ) • F U) at ha
    unfold k
    rw [show (8:ℤ) = 2*4 by decide,mul_smul,map_zsmul,ha,smul_comm (2:ℤ) (χ U τ)]
  have hz (U : Support) (hu : U ∈ kept S) (hn : U ∉ kept T) : k U = 0 := by
    obtain ⟨hU,hl⟩ := mem_filter.mp hu
    have hi := (mem_powerset.mp hU).trans hS
    have hr' : r ∈ U := by
      by_contra hx
      exact hn (mem_filter.mpr ⟨mem_powerset.mpr (fun p hp =>
        (mem_insert.mp (hi hp)).resolve_left (fun h => hx (h ▸ hp))),hl⟩)
    rw [he U hu,chi_flip (h.sub (mem_powerset.mp hU)) hf hi hr',neg_one_smul,add_neg_cancel]
  have h₀ : (4*(2:ℤ)^S.card) • Z (num S) = (8:ℤ) • ∑ U ∈ kept S, F U := by
    rw [mul_smul,expand d h hs,← mul_smul]
    rfl
  rw [zsmul_add,← map_zsmul,h₀,smul_sum,map_sum,← sum_add_distrib]
  change (∑ U ∈ kept S, k U) = (16:ℤ) • ∑ U ∈ kept T, F U
  rw [← sum_subset h₁ hz,smul_sum]
  refine sum_congr rfl fun U hu => ?_
  have hU := mem_powerset.mp (mem_filter.mp hu).1
  have hx : Fixes U τ := fun p hp => hf.1 p (hU hp)
  rw [he U (h₁ hu),chi_fix hx,one_smul,← two_zsmul,← mul_smul]
  rfl

end

end HqqPT.Assembly

end

-- Twists.Assembly.Eliminate
section

/-!
The auxiliary column of the Rédei matrix, and the parity of the
integral triangular elimination. RankTheory/Flow.md, steps 2 and 4.
-/

namespace HqqPT.Assembly

open Finset Smith Untwist Matrix
open scoped Classical
noncomputable section

variable {S D U : Support} {r : ℕ}

theorem odd_cast (a : ℤ) : (a : Bit) = 1 ↔ Odd a := by
  have hh : (a : Bit) = 1 ↔ a ≡ 1 [ZMOD 2] := by
    have hc : (a : ZMod 2) = ((1:ℤ) : ZMod 2) ↔ a ≡ 1 [ZMOD (↑(2:ℕ):ℤ)] :=
      ZMod.intCast_eq_intCast_iff _ _ _
    simpa using hc
  rw [hh]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.symm.dvd
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    exact Int.modEq_iff_dvd.mpr ⟨-k,by omega⟩

theorem aux_sub (h : Primes S) (hr : Auxiliary (num S) r) (hu : U ⊆ S) :
    Auxiliary (num U) r := by
  refine ⟨hr.prime,hr.mod8,?_⟩
  rw [(h.sub hu).fac]
  exact fun p hp => hr.one p (by rw [h.fac];exact hu hp)

theorem aux_fresh (h : Primes S) (hr : Auxiliary (num S) r) : r ∉ S := by
  have hh := hr.not_mem
  rwa [h.fac] at hh

theorem aux_primes (h : Primes S) (hr : Auxiliary (num S) r) :
    Primes (insert r S) :=
  h.ins hr.prime (by have := hr.mod8;omega)

theorem aux_bit (h : Primes S) (hr : Auxiliary (num S) r) {p : ℕ} (hp : p ∈ S) :
    bit p r = 0 := by
  have hh := hr.one p (by rw [h.fac];exact hp)
  have he : (r : ZMod p) = 1 := by
    have hh' : r ≡ 1 [MOD p] := hh.trans (Nat.mod_eq_of_lt (h p hp).1.one_lt).symm
    have hx : (r : ZMod p) = ((1:ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh'
    simpa using hx
  simp [bit,he]

theorem aux_row (h : Primes S) (hr : Auxiliary (num S) r) {p : ℕ} (hp : p ∈ S) :
    bit r p = negBit p := by
  have hn := hr.mod8
  obtain ⟨hp₁,hp₂⟩ := h p hp
  have he := bit_recip hp₁ hr.prime hp₂ (by omega) (by
    intro hh; exact aux_fresh h hr (hh ▸ hp))
  rw [aux_bit h hr hp,zero_add,negBit_mod hr.prime (by omega),
    ite_eq_left (by omega : r % 4=3),mul_one] at he
  exact he

theorem no_full (h : Primes S) (hr : Auxiliary (num S) r) (hne : S.Nonempty)
    (hs : num S % 4 = 1) : ¬ Forest.g (insert r S) := by
  have hf := aux_fresh h hr
  let x : ↥(insert r S : Support) → Bit := fun i => if i.val = r then 1 else 0
  have hx (p) (hp : p ∈ insert r S) :
      Smith.extend x p = if p = r then 1 else 0 := by simp [Smith.extend,hp,x]
  have hz : lap (insert r S) *ᵥ x = 0 := by
    funext i
    rw [lap_apply,row,Pi.zero_apply,hx _ i.property]
    rcases i with ⟨i,hi⟩
    change (∑ q ∈ insert r S, bit i q*((if i=r then 1 else 0)+Smith.extend x q)) = 0
    rcases mem_insert.mp hi with rfl | hi
    · rw [sum_insert hf,hx _ (mem_insert_self _ _),ite_eq_left (rfl : i = i),
        twice,mul_zero,zero_add]
      have ht := negBit_prod h.sq h.odd
      rw [h.fac,ite_eq_right (by omega : ¬num S % 4=3)] at ht
      refine (sum_congr rfl ?_).trans ht
      intro p hp
      have hpr : p ≠ i := fun e => hf (e ▸ hp)
      rw [hx p (mem_insert_of_mem hp),ite_eq_right hpr,add_zero,mul_one,aux_row h hr hp]
    · have hir : i ≠ r := fun e => hf (e ▸ hi)
      rw [ite_eq_right hir,sum_insert hf,aux_bit h hr hi,zero_mul,zero_add]
      apply sum_eq_zero
      intro p hp
      have hpr : p ≠ r := fun e => hf (e ▸ hp)
      rw [hx p (mem_insert_of_mem hp),ite_eq_right hpr,zero_add,mul_zero]
  intro hfull
  rcases hfull x hz with he | he
  · have ht := congrFun he ⟨r,mem_insert_self _ _⟩
    simp [x] at ht
  · obtain ⟨p,hp⟩ := hne
    have ht := congrFun he ⟨p,mem_insert_of_mem hp⟩
    have hpr : p ≠ r := fun e => hf (e ▸ hp)
    simp [x,hpr] at ht

theorem good_singleton (h : r % 8 = 3) : Forest.Good 3 {r} := by
  refine ⟨singleton_nonempty _,?_,by simpa using h⟩
  intro x _
  let i : ({r} : Support) := ⟨r,mem_singleton_self _⟩
  have he (j : ({r} : Support)) : j = i := Subtype.ext (mem_singleton.mp j.property)
  by_cases hx : x i = 0
  · exact .inl (funext fun j => by rw [he j];exact hx)
  · exact .inr (funext fun j => by rw [he j];exact one_of_ne_zero hx)

theorem good_aux (h : Primes S) (hr : Auxiliary (num S) r)
    (hu : U ⊆ insert r S) (hi : r ∈ U) (hg : Forest.Good 3 U) : U = {r} := by
  let T := U.erase r
  have ht : T ⊆ S := by
    intro p hp
    exact (mem_insert.mp (hu (mem_erase.mp hp).2)).resolve_left (mem_erase.mp hp).1
  have he : insert r T = U := insert_erase hi
  rcases T.eq_empty_or_nonempty with h₀ | hn
  · rw [← he,h₀];rfl
  have h₁ : num U % 8 = 3 := hg.2.2
  rw [← he,num_insert (by exact notMem_erase _ _),Nat.mul_mod,hr.mod8] at h₁
  exact (no_full (h.sub ht) (aux_sub h hr ht) hn (by omega) (he.symm ▸ hg.2.1)).elim

theorem c_insert (d : DefiniteLaws) (t : DefiniteSplit)
    (h : Primes S) (hr : Auxiliary (num S) r) : c (insert r S) = c S := by
  have hf := aux_fresh h hr
  rw [(recurrence d t (aux_primes h hr)).2 _ (Subset.refl _) r (mem_insert_self _ _)]
  have hmem : ({r} : Support) ∈ (insert r S).powerset :=
    mem_powerset.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
  rw [sum_eq_single_of_mem _ hmem]
  · rw [ite_eq_left ⟨mem_singleton_self _,good_singleton hr.mod8⟩]
    have he : insert r S \ {r} = S := by
      ext i
      by_cases e : i = r
      · subst i;simp [hf]
      · simp [e]
    rw [he]
  · intro U hu hne
    exact ite_eq_right fun he => hne (good_aux h hr (mem_powerset.mp hu) he.1 he.2)

/-- Integral normalization at an ordinary squarefree index, before
reducing the coefficient modulo two. -/
theorem A_integral (d : DefiniteLaws) (t : DefiniteSplit) {n : ℕ}
    (hs : Squarefree n) (hn : small n) :
    A n = (2:ℤ)^(if n % 8=3 then n.primeFactors.card-1 else n.primeFactors.card) *
      C n.primeFactors := by
  have hp : Primes n.primeFactors := primes_of_odd (by unfold small at hn;omega)
  have he : num n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hs
  have hv := normalized d t hp (by rwa [he])
  rwa [den,exponent,he] at hv

/-- The first nonzero reference coefficient at a prime needs only
the definite parity law; it can also be used to prove the splitting
identity itself. -/
theorem odd_prime (d : DefiniteLaws) (hp : r.Prime) (h₃ : r % 8=3) : Odd (A r) := by
  have h : Primes {r} := by
    intro p h
    rw [mem_singleton] at h
    subst p
    exact ⟨hp,by omega⟩
  have hnum : num {r} = r := by simp [num]
  have hs : num {r}% 8=3 := by rw [hnum,h₃]
  obtain ⟨q,hq,hb⟩ := fibre_value d h (mem_singleton_self r) (.inr hs)
  have he : den {r} = 1 := by simp [den,exponent,hs]
  have hh : A r = q := by simpa [wt_empty,hnum,he] using hq
  rw [hh,← odd_cast,hb,typ,ite_eq_left (good_singleton h₃)]

/-- Mod-two inverse applied to the column of two-torsion traces. -/
def parity (D : Support) := conv (typ 7) c D

theorem parity_cancel (D : Support) : conv parity c D = typ 7 D :=
  conv_cancel (typ 7) c c_empty D

theorem parity_zero (h : Primes S) (hs : ¬large (num S)) : parity S = 0 := by
  apply sum_eq_zero
  intro U hu
  rw [typ]
  split
  · rename_i hg
    have hh := mem_powerset.mp hu
    have hv : ¬small (num (S \ U)) := by
      intro hv
      have hl := (large_mul (h.sub hh).odd (h.diff U).odd).mpr
        (iff_of_true (.inr hg.2.2) hv)
      rw [num_split hh] at hl
      exact hs hl
    rw [c_zero hv,mul_zero]
  · exact zero_mul _

theorem parity_kept (h : Primes S) :
    (∑ U ∈ kept S, parity U*c (S \ U)) = typ 7 S := by
  rw [← parity_cancel]
  unfold conv
  refine sum_subset (filter_subset _ _) ?_
  intro U hu hn
  have ht : ¬large (num U) := fun hh => hn (mem_filter.mpr ⟨hu,hh⟩)
  rw [parity_zero (h.sub (mem_powerset.mp hu)) ht,zero_mul]

theorem parity_target (d : DefiniteLaws) (t : DefiniteSplit) (f : ForestLaw)
    {N j : ℕ} (hs : Squarefree N) (h8 : N % 8 = 5) (hj : j ∣ N) (hj8 : j % 8 = 7)
    (hr : Rigid N.primeFactors j.primeFactors) : parity N.primeFactors = 1 := by
  have hp := primes_of_odd (n := N) (by omega)
  rw [← f hs h8 hj hj8 hr (recurrence d t hp)]
  unfold parity conv
  exact sum_congr rfl fun U _ => by simp [typ,ite_mul]

end
/-! Exact norm and trace identities before multiplying away torsion. -/
noncomputable section

open Genus HqqTwin

variable {S D : Support} {r : ℕ}

def torsion : Bit →+ APt where
  toFun b := if b = 0 then 0 else HqqTwin.Sum.S
  map_zero' := by simp
  map_add' := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [one_of_ne_zero hx,one_of_ne_zero hy,twice]
    simp [HqqTwin.Sum.S_double]

@[simp] theorem torsion_one : torsion 1 = HqqTwin.Sum.S := by simp [torsion]

theorem torsion_smul (b : Bit) (k : ℤ) :
    torsion (k*b) = k • torsion b := by rw [← zsmul_eq_mul,map_zsmul]

structure Formed (S : Support) (τ h : Aut) (b : Bit) (P : APt) : Prop where
  norm : ∃ X : APt, Defined S X ∧ P = X + action τ X
  trace : P + action h P = torsion b

namespace Formed

variable {τ h : Aut} {a b : Bit} {P Q : APt}

theorem zero : Formed S τ h 0 0 := by
  refine ⟨⟨0,fun g _ => map_zero _,by simp⟩,by simp⟩

theorem add (hp : Formed S τ h a P) (hq : Formed S τ h b Q) :
    Formed S τ h (a+b) (P+Q) := by
  obtain ⟨X,hx,h₁⟩ := hp.norm
  obtain ⟨Y,hy,h₂⟩ := hq.norm
  refine ⟨⟨X+Y,fun g hg => by rw [map_add,hx g hg,hy g hg],?_⟩,?_⟩
  · rw [map_add,h₁,h₂];abel
  · rw [map_add,map_add,← hp.trace,← hq.trace];abel

theorem sub (hp : Formed S τ h a P) (hq : Formed S τ h b Q) :
    Formed S τ h (a-b) (P-Q) := by
  obtain ⟨X,hx,h₁⟩ := hp.norm
  obtain ⟨Y,hy,h₂⟩ := hq.norm
  refine ⟨⟨X-Y,fun g hg => by rw [map_sub,hx g hg,hy g hg],?_⟩,?_⟩
  · rw [map_sub,h₁,h₂];abel
  · rw [map_sub,map_sub,← hp.trace,← hq.trace];abel

theorem scale (hp : Formed S τ h a P) (k : ℤ) :
    Formed S τ h (k*a) (k • P) := by
  obtain ⟨X,hx,he⟩ := hp.norm
  exact ⟨⟨k • X,fun g hg => by rw [map_zsmul,hx g hg],
    by rw [map_zsmul,he,zsmul_add]⟩,
    by rw [map_zsmul,← zsmul_add,hp.trace,torsion_smul]⟩

theorem odd_scale (hp : Formed S τ h a P) {k : ℤ} (hk : Odd k) :
    Formed S τ h a (k • P) := by
  have ht := hp.scale k
  rwa [(odd_cast k).mpr hk,one_mul] at ht

end Formed

def disc (r : ℕ) (D : Support) := if num D % 8 = 7 then D else insert r D

theorem incl (r : ℕ) (D : Support) : D ⊆ disc r D := by
  unfold disc
  split
  · exact Subset.refl _
  · exact subset_insert _ _

theorem disc_sub (r : ℕ) (D : Support) : disc r D ⊆ insert r D := by
  unfold disc
  split
  · exact subset_insert _ _
  · exact Subset.refl _

theorem disc_res (h : Primes D) (hr : Auxiliary (num D) r)
    (hl : large (num D)) : num (disc r D) % 8 = 7 := by
  unfold disc
  rcases hl with he | he
  · rw [ite_eq_right (by omega : ¬ num D % 8 = 7),num_insert (aux_fresh h hr),
      Nat.mul_mod,he,hr.mod8]
  · rw [ite_eq_left he,he]

theorem disc_primes (h : Primes D) (hr : Auxiliary (num D) r) : Primes (disc r D) :=
  (aux_primes h hr).sub (disc_sub r D)

theorem disc_odd (d : GenusLaws) (h : Primes D) (hr : Auxiliary (num D) r)
    (hl : large (num D)) :
    Odd (principal (num (disc r D))).card ↔ Forest.Good 7 D := by
  have ht := disc_primes h hr
  have hn : D.Nonempty := by
    rcases D.eq_empty_or_nonempty with he | he
    · rw [he,num_empty] at hl
      unfold large at hl
      omega
    exact he
  rw [d.principal_odd ht.sq (disc_res h hr hl),Definite.Full,ht.fac]
  change Forest.g (disc r D) ↔ _
  unfold disc
  rcases hl with he | he
  · rw [ite_eq_right (by omega : ¬num D % 8=7)]
    exact iff_of_false (no_full h hr hn (by omega)) (fun ht => by
      have : num D % 8=7 := ht.2.2
      omega)
  · rw [ite_eq_left he]
    exact ⟨fun hg => ⟨hn,hg,he⟩,fun hg => hg.2.1⟩

def normPoint (r : ℕ) (τ : Aut) (D : Support) :=
  Z (num (disc r D))+action τ (Z (num (disc r D)))

theorem norm_seven (d : GenusLaws) (h : Primes D) (hd : num D % 8 = 7)
    {τ : Aut} (hf : Flip D r τ) :
    normPoint r τ D = (2:ℤ) • Z (num D) := by
  have hh : Defined D (Z (num D)) := by
    have he := d.Z_defined h.sq hd
    rwa [h.fac] at he
  rw [normPoint,disc,ite_eq_left hd,hh τ hf.1,two_zsmul]

theorem norm_formed (d : GenusLaws) (h : Primes S) (hr : Auxiliary (num S) r)
    (τ : Aut) {a : Aut} (ha : Signs (insert r S) a hSign)
    (hd : D ⊆ S) (hl : large (num D)) :
    Formed (insert r S) τ a (typ 7 D) (normPoint r τ D) := by
  let s := num (disc r D)
  have ht := h.sub hd
  have hv := aux_sub h hr hd
  have hc := disc_primes ht hv
  have hs := disc_res ht hv hl
  have hu : s.primeFactors ⊆ insert r S := by
    unfold s
    rw [hc.fac]
    refine (disc_sub r D).trans ?_
    intro p hp
    exact mem_insert.mpr ((mem_insert.mp hp).imp_right fun h => hd h)
  have hz : Defined (insert r S) (Z s) :=
    fun g hg => d.Z_defined hc.sq hs g (fun p hp => hg p (hu hp))
  have hh : Z s + action a (Z s) = (principal s).card • (-cusp) :=
    d.Z_h hc.sq hs (fun p hp => ha p (hu hp))
  have he : ((principal s).card : Bit) = typ 7 D := by
    have ho : ((principal s).card : Bit) = 1 ↔ Forest.Good 7 D :=
      (cast_card _).trans (disc_odd d ht hv hl)
    rw [typ]
    split
    · exact ho.mpr ‹_›
    · by_contra hne
      exact ‹¬Forest.Good 7 D› (ho.mp (one_of_ne_zero hne))
  refine ⟨⟨Z s,hz,rfl⟩,?_⟩
  change Z s + action τ (Z s) + action a (Z s + action τ (Z s)) = _
  calc
    _ = (Z s+action a (Z s)) + action τ (Z s+action a (Z s)) := by
      rw [map_add,map_add,act_commute hz a τ];abel
    _ = (principal s).card • HqqTwin.Sum.S := by
      rw [hh,map_nsmul,map_neg,HqqTwin.Sum.act_cusp,← nsmul_add,
        HqqTwin.Sum.double_T (T := -cusp) (.inr rfl)]
    _ = _ := by rw [← he,← torsion_one,← map_nsmul,nsmul_eq_mul,mul_one]

end

end HqqPT.Assembly

/-!
Comparison with the two base discriminants, with no division of
elliptic points. Following RankTheory/Flow.md the scalar at
row D is 4 · 2^ω(s) · A(r), s the discriminant index of D. For any
retained U in the row, the ratio of the two scalars is exactly the
normalizing power of two of the complementary theta coefficient.
-/

namespace HqqPT.Assembly

open Finset Smith Genus Untwist HqqTwin
open scoped Classical
noncomputable section

variable {S D U : Support} {r : ℕ} {τ : Aut}

def basis (r : ℕ) (U : Support) : APt :=
  if num U % 8 = 7 then A r • H (num U) 1 else H (num U) r

def scale (r : ℕ) (D : Support) : ℤ :=
  (4*2^(disc r D).card)*A r

def contribution (r : ℕ) (D U : Support) (a : ℤ) :=
  (16*den (disc r D \ U)*a) • basis r U

theorem scale_ne (hr : Odd (A r)) (D : Support) : scale r D ≠ 0 := by
  have hn : A r ≠ 0 := by obtain ⟨k,hk⟩ := hr;omega
  exact mul_ne_zero (by positivity) hn

theorem disc_five (h : Primes D) (hr : Auxiliary (num D) r) (h₅ : num D % 8 = 5) :
    disc r D = insert r D ∧ num (disc r D \ D) = r ∧ (disc r D).card = D.card+1 := by
  have hn := aux_fresh h hr
  have he : disc r D = insert r D := ite_eq_right (by omega : ¬num D % 8 = 7)
  have ht : insert r D \ D = {r} := by
    ext p
    by_cases hp : p = r
    · subst p;simp [hn]
    · simp [hp]
  exact ⟨he,by rw [he,ht];simp [num],by rw [he,card_insert_of_notMem hn]⟩

theorem basis_pure (d : GenusLaws) (h : Primes U) (hr : Auxiliary (num U) r)
    (hl : large (num U)) : Anti U ((4:ℤ) • basis r U) := by
  have hp := pure d (disc_primes h hr) (disc_res h hr hl) (incl r U) hl
  rw [packetSum_eq (disc_primes h hr) (incl r U)] at hp
  unfold basis
  rcases hl with h₅ | h₇
  · rw [(disc_five h hr h₅).2.1] at hp
    rw [ite_eq_right (by omega : ¬num U % 8=7)]
    exact hp
  · have he : disc r U = U := ite_eq_left h₇
    rw [he,show U \ U = ∅ by simp,num_empty] at hp
    rw [ite_eq_left h₇,smul_comm (4:ℤ) (A r)]
    intro g
    rw [map_zsmul,hp g,smul_comm (A r) (χ U g)]

theorem disc_class (h : Primes D) (hr : Auxiliary (num D) r)
    (hd : large (num D)) (hu : U ∈ kept D) :
    (num U % 8 = 7 ∧ num (disc r D \ U) % 8 = 1) ∨
    (num U % 8 = 5 ∧ num (disc r D \ U) % 8 = 3) := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hu
  refine parts_seven ?_ hl
  rw [num_split ((mem_powerset.mp ht).trans (incl r D))]
  exact disc_res h hr hd

theorem scale_ratio (h : Primes D) (hr : Auxiliary (num D) r)
    (hd : large (num D)) (hu : U ∈ kept D) :
    scale r D = den (disc r D \ U)*scale r U := by
  have ht := mem_powerset.mp (mem_filter.mp hu).1
  have hs := card_split (ht.trans (incl r D))
  have he : (disc r D).card = exponent (disc r D \ U) + (disc r U).card := by
    rcases disc_class h hr hd hu with ⟨h₇,h₁⟩ | ⟨h₅,h₃⟩
    · rw [exponent,ite_eq_right (by omega : ¬num (disc r D \ U) % 8=3)]
      have hU : disc r U = U := ite_eq_left h₇
      rw [hU]
      omega
    · have hpos : 0 < (disc r D \ U).card := by
        apply card_pos.mpr
        rcases (disc r D \ U).eq_empty_or_nonempty with hh | hh
        · rw [hh,num_empty] at h₃;omega
        exact hh
      rw [exponent,ite_eq_left h₃,(disc_five (h.sub ht) (aux_sub h hr ht) h₅).2.2]
      omega
  rw [scale,scale,he,pow_add,den]
  ring

theorem coeff_bit (d : DefiniteLaws) (t : DefiniteSplit) (h : Primes D)
    (hr : Auxiliary (num D) r) (hu : U ⊆ D) :
    c (disc r D \ U) = c (D \ U) := by
  unfold disc
  split
  · rfl
  rw [diff_insert (aux_fresh h hr) hu]
  exact c_insert d t (h.diff U) (aux_sub h hr sdiff_subset)

theorem signed_compare (a : Compare) (h : Primes D) (hr : Auxiliary (num D) r)
    (ho : Odd (A r)) (hd : large (num D)) (hu : U ∈ kept D) :
    SignedPt (A r • packetSum (disc r D) U)
      (A (num (disc r D \ U)) • basis r U) := by
  have ht := mem_powerset.mp (mem_filter.mp hu).1
  have he := ht.trans (incl r D)
  have hs : Squarefree (num U*num (disc r D \ U)) := by
    rw [num_split he]
    exact (disc_primes h hr).sq
  rw [packetSum_eq (disc_primes h hr) he,basis]
  rcases disc_class h hr hd hu with ⟨h₇,h₁⟩ | ⟨h₅,h₃⟩
  · rw [ite_eq_left h₇,smul_comm (A (num (disc r D \ U))) (A r)]
    rcases a.seven hs h₇ h₁ with h₀ | h₀
    · exact .inl (h₀.smul _)
    · right
      rw [← zsmul_neg]
      exact h₀.smul _
  · rw [ite_eq_right (by omega : ¬num U % 8=7)]
    exact a.five hs h₅ h₃ (aux_sub h hr ht) ho

theorem term_compare (d : DefiniteLaws) (t : DefiniteSplit) (a : Compare)
    (h : Primes D) (hr : Auxiliary (num D) r) (hd : large (num D)) (hu : U ∈ kept D) :
    ∃ b : ℤ, (b : Bit) = c (D \ U) ∧
      Same ((16:ℤ) • A r • packetSum (disc r D) U) (contribution r D U b) := by
  have ht := mem_powerset.mp (mem_filter.mp hu).1
  have hv : small (num (disc r D \ U)) := by
    rcases disc_class h hr hd hu with ⟨_,h₁⟩ | ⟨_,h₃⟩
    · exact .inl h₁
    · exact .inr h₃
  have he := normalized d t ((disc_primes h hr).diff U) hv
  have hf := signed_compare a h hr (odd_prime d hr.prime hr.mod8) hd hu
  rw [he] at hf
  have hc := coeff_bit d t h hr ht
  unfold c at hc
  rcases hf with hf | hf
  · refine ⟨C (disc r D \ U),hc,?_⟩
    rw [contribution,mul_assoc,mul_smul]
    exact hf.smul _
  · refine ⟨-C (disc r D \ U),?_,?_⟩
    · rw [Int.cast_neg,hc]
      exact neg_eq_of_add_eq_zero_left (twice _)
    · rw [contribution,mul_assoc,mul_smul,mul_neg,neg_smul]
      exact hf.smul _

theorem row_compare (d : GenusLaws) (d' : DefiniteLaws) (t : DefiniteSplit) (a : Compare)
    (h : Primes D) (hr : Auxiliary (num D) r) (hf : Flip D r τ) (hd : large (num D)) :
    ∃ b : Support → ℤ, (∀ U ∈ kept D, (b U : Bit) = c (D \ U)) ∧
      Same (scale r D • normPoint r τ D) (∑ U ∈ kept D, contribution r D U (b U)) := by
  choose! b hb he using fun U (hu : U ∈ kept D) => term_compare d' t a h hr hd hu
  have hw := average d (disc_primes h hr) (disc_res h hr hd) hf (disc_sub r D) (incl r D)
  refine ⟨b,hb,?_⟩
  unfold scale normPoint
  rw [mul_comm _ (A r),mul_smul,hw,smul_comm (A r) (16:ℤ),smul_sum,smul_sum]
  exact Same.sum _ he

end
end HqqPT.Assembly

/-!
Integral triangular elimination for RankTheory/Flow.md, steps 4 and 5.
The odd scalar in Lift is on the basis side. Clearing it while
subtracting proper rows preserves the exact two-torsion trace before
any multiplication used to remove torsion.
-/

namespace HqqPT.Assembly

open Finset Smith Genus Untwist HqqTwin
open scoped Classical
noncomputable section

variable {S D U : Support} {r : ℕ} {τ a : Aut} {m : ℤ} {x y : Bit} {P Q : APt}

/-- The point on the left of Same is the actual norm, multiplied by
the scale of this row. The right side permits only odd denominators. -/
def Lift (S : Support) (τ a : Aut) (m : ℤ) (x : Bit) (Q : APt) :=
  ∃ (P : APt) (k : ℤ), Odd k ∧ Formed S τ a x P ∧ Same (m • P) (k • Q)

namespace Lift

theorem zero : Lift S τ a m 0 0 :=
  ⟨0,1,odd_one,Formed.zero,Same.of_eq (by rw [zsmul_zero,zsmul_zero])⟩

theorem add (hp : Lift S τ a m x P) (hq : Lift S τ a m y Q) :
    Lift S τ a m (x+y) (P+Q) := by
  obtain ⟨X,k,hk,hX,hp⟩ := hp
  obtain ⟨Y,l,hl,hY,hq⟩ := hq
  refine ⟨l • X+k • Y,l*k,hl.mul hk,(hX.odd_scale hl).add (hY.odd_scale hk),?_⟩
  have h := (hp.smul l).add (hq.smul k)
  rw [zsmul_add,smul_comm m l,smul_comm m k,zsmul_add,mul_smul,mul_smul,smul_comm l k Q]
  exact h

theorem sub (hp : Lift S τ a m x P) (hq : Lift S τ a m y Q) :
    Lift S τ a m (x-y) (P-Q) := by
  obtain ⟨X,k,hk,hX,hp⟩ := hp
  obtain ⟨Y,l,hl,hY,hq⟩ := hq
  refine ⟨l • X-k • Y,l*k,hl.mul hk,(hX.odd_scale hl).sub (hY.odd_scale hk),?_⟩
  have h := (hp.smul l).sub (hq.smul k)
  rw [zsmul_sub,smul_comm m l,smul_comm m k,zsmul_sub,mul_smul,mul_smul,smul_comm l k Q]
  exact h

theorem sum {ι : Type} (I : Finset ι) {b : ι → Bit} {f : ι → APt}
    (h : ∀ i ∈ I, Lift S τ a m (b i) (f i)) :
    Lift S τ a m (∑ i ∈ I, b i) (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact zero
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem rescale (hp : Lift S τ a m x P) (u : ℤ) :
    Lift S τ a (u*m) x (u • P) := by
  obtain ⟨X,k,hk,hX,hp⟩ := hp
  exact ⟨X,k,hk,hX,by rw [mul_smul,smul_comm k u];exact hp.smul u⟩

theorem mul (hp : Lift S τ a m x P) (u : ℤ) :
    Lift S τ a m (u*x) (u • P) := by
  obtain ⟨X,k,hk,hX,hp⟩ := hp
  exact ⟨u • X,k,hk,hX.scale u,by rw [smul_comm m u,smul_comm k u];exact hp.smul u⟩

theorem cancel_odd {k : ℤ} (hk : Odd k) (hp : Lift S τ a m x (k • P)) :
    Lift S τ a m x P := by
  obtain ⟨X,l,hl,hX,hp⟩ := hp
  exact ⟨X,l*k,hl.mul hk,hX,by rw [mul_smul];exact hp⟩

end Lift

theorem diagonal (h : Primes D) (hl : large (num D)) {b : Support → ℤ}
    (hb : ∀ U ∈ kept D, (b U : Bit) = c (D \ U)) :
    Odd (b D) ∧
    typ 7 D - (∑ U ∈ (kept D).erase D, (b U : Bit)*parity U) = parity D := by
  have hd : D ∈ kept D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hl⟩
  have he : (b D : Bit) = 1 := by rw [hb D hd,sdiff_self];exact c_empty
  have hv : (∑ U ∈ kept D, (b U : Bit)*parity U) = typ 7 D := by
    refine (sum_congr rfl ?_).trans (parity_kept h)
    exact fun U hu => by rw [hb U hu,mul_comm]
  rw [← add_sum_erase _ _ hd,he,one_mul] at hv
  exact ⟨(odd_cast _).mp he,by rw [← hv,add_sub_cancel_right]⟩

theorem contribution_diag (h : Primes D) (hr : Auxiliary (num D) r)
    (hd : large (num D)) (b : ℤ) :
    contribution r D D b = b • (16:ℤ) • basis r D := by
  have he : den (disc r D \ D) = 1 := by
    rcases hd with h₅ | h₇
    · have hx := (disc_five h hr h₅).2.1
      rw [den,exponent,hx,ite_eq_left hr.mod8,(disc_five h hr h₅).1,
        card_sdiff_of_subset (subset_insert _ _),card_insert_of_notMem (aux_fresh h hr)]
      simp
    · simp [disc,h₇,den,exponent]
  rw [contribution,he,mul_one,mul_comm, mul_smul]

theorem eliminate (d : GenusLaws) (v : DefiniteLaws) (t : DefiniteSplit)
    (cmp : Compare) (h : Primes S) (hr : Auxiliary (num S) r)
    (hf : Flip S r τ) (ha : Signs (insert r S) a hSign)
    (hs : D ⊆ S) (hd : large (num D)) :
    Lift (insert r S) τ a (scale r D) (parity D) ((16:ℤ) • basis r D) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have hD := h.sub hs
    have hr' := aux_sub h hr hs
    have hf' : Flip D r τ := ⟨fun p hp => hf.1 p (hs hp),hf.2⟩
    obtain ⟨b,hb,hrow⟩ := row_compare d v t cmp hD hr' hf' hd
    have h₀ : Lift (insert r S) τ a (scale r D) (typ 7 D)
        (∑ U ∈ kept D, contribution r D U (b U)) :=
      ⟨normPoint r τ D,1,odd_one,norm_formed d h hr τ ha hs hd,by rw [one_smul];exact hrow⟩
    have hn : Lift (insert r S) τ a (scale r D)
        (∑ U ∈ (kept D).erase D, (b U : Bit)*parity U)
        (∑ U ∈ (kept D).erase D, contribution r D U (b U)) := by
      apply Lift.sum
      intro U hu
      obtain ⟨hne,hU⟩ := mem_erase.mp hu
      obtain ⟨hsub,hl⟩ := mem_filter.mp hU
      have hh := mem_powerset.mp hsub
      have hu' := ih U (Finset.ssubset_iff_subset_ne.mpr ⟨hh,hne⟩) (hh.trans hs) hl
      have he := (hu'.rescale (den (disc r D \ U))).mul (b U)
      rw [← scale_ratio hD hr' hd hU] at he
      rw [contribution,show 16*den (disc r D \ U)*b U = b U*(den (disc r D \ U)*16) by ring,
        mul_smul,mul_smul]
      exact he
    obtain ⟨hodd,hbit⟩ := diagonal hD hd hb
    have hmem : D ∈ kept D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hd⟩
    have hh := h₀.sub hn
    rw [hbit,← add_sum_erase _ _ hmem,add_sub_cancel_right,contribution_diag hD hr' hd] at hh
    exact Lift.cancel_odd hodd hh

theorem anti_smul (hp : Anti S P) (k : ℤ) : Anti S (k • P) := by
  intro g
  rw [map_zsmul,hp g,smul_comm]

theorem anti_of_same (hm : m ≠ 0) (hp : Same (m • P) Q) (hq : Anti S Q) :
    ∃ n : ℕ, n ≠ 0 ∧ Anti S (n • P) := by
  obtain ⟨n,hn,he⟩ := hp
  have hh : Anti S (m • (n • P)) := by
    rw [← smul_comm n m,he]
    exact fun g => by rw [map_nsmul,hq g,smul_comm]
  have ha : Anti S (|m| • (n • P)) := by
    rcases le_total 0 m with h | h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_smul]
    exact fun g => by rw [map_neg,hh g,zsmul_neg]
  rw [Int.abs_eq_natAbs,natCast_zsmul,← mul_smul] at ha
  exact ⟨m.natAbs*n,mul_ne_zero (by omega) hn,ha⟩

theorem make_signs (u : UntwistLaws) (h : Primes S) (hr : Auxiliary (num S) r) :
    ∃ τ a : Aut, Flip S r τ ∧ Signs (insert r S) a hSign := by
  let ε (p : ℕ) : ℤ := if p = r then -1 else 1
  have hs := aux_primes h hr
  obtain ⟨τ,ht⟩ := u.exists_signs (ε := ε) hs (by intro p _;unfold ε;split <;> simp)
  obtain ⟨a,ha⟩ := u.exists_signs (ε := hSign) hs (by intro p _;unfold hSign;split <;> simp)
  refine ⟨τ,a,⟨?_,?_⟩,ha⟩
  · intro p hp
    have hn : p ≠ r := fun e => aux_fresh h hr (e ▸ hp)
    simpa [ε,hn] using ht p (mem_insert_of_mem hp)
  · simpa [ε] using ht r (mem_insert_self _ _)

theorem triangle_of_laws (l : Laws) (N j : ℕ) (hs : Squarefree N) (hn : N % 8 = 5)
    (hj : j ∣ N) (hj8 : j % 8 = 7) (hR : Rigid N.primeFactors j.primeFactors) :
    Triangle N := by
  let S := N.primeFactors
  have hp : Primes S := primes_odd hn
  have he : num S = N := Nat.prod_primeFactors_of_squarefree hs
  have hd : large (num S) := .inl (by rw [he,hn])
  obtain ⟨r,hr⟩ := exists_auxiliary hn
  have hr' : Auxiliary (num S) r := by rwa [he]
  obtain ⟨τ,a,hf,ha⟩ := make_signs l.untwist hp hr'
  have ht : parity S = 1 := parity_target l.definite l.split l.forest hs hn hj hj8 hR
  have hh := eliminate l.genus l.definite l.split l.compare hp hr' hf ha (Subset.refl S) hd
  rw [ht] at hh
  obtain ⟨P,k,_,hP,hsame⟩ := hh
  have hanti : Anti S ((16:ℤ) • basis r S) := by
    have h₄ := basis_pure l.genus hp hr' hd
    rw [show (16:ℤ) = 4*4 by decide,mul_smul]
    exact anti_smul h₄ _
  obtain ⟨m,hm,h₁⟩ := anti_of_same
    (scale_ne (odd_prime l.definite hr.prime hr.mod8) S) hsame (anti_smul hanti k)
  obtain ⟨X,hX,h₂⟩ := hP.norm
  exact l.untwist.triangle hs hn hr hf hX h₂ (hP.trace.trans torsion_one) hm h₁

end
end HqqPT.Assembly

end

-- Twists.Assembly
section

/-!
The algebraic assembly for RankTheory/Flow.md. The last theorem
needs only the comparison of packets from step 3.
-/

namespace HqqPT

theorem assembled_of_laws (h : Assembly.Laws) :
    ∀ N j : ℕ, Squarefree N → N % 8 = 5 → j ∣ N → j % 8 = 7 →
      Rigid N.primeFactors j.primeFactors → Triangle N :=
  Assembly.triangle_of_laws h

theorem Assembly.untwistLaws : Assembly.UntwistLaws :=
  ⟨@Untwist.exists_signs,@Untwist.triangle⟩

theorem Assembly.genusLaws : Assembly.GenusLaws :=
  ⟨@Genus.nu_prod,@Genus.turn_bij,@Genus.turn_pos,@Genus.turn_neg,
    @Genus.Z_defined,@Genus.Z_h,@Genus.principal_odd⟩

theorem assembled_of_inputs (d : Assembly.DefiniteLaws)
    (s : Assembly.DefiniteSplit) (h : Assembly.Compare) :
    ∀ N j : ℕ, Squarefree N → N % 8 = 5 → j ∣ N → j % 8 = 7 →
      Rigid N.primeFactors j.primeFactors → Triangle N :=
  assembled_of_laws ⟨Assembly.genusLaws,Assembly.untwistLaws,d,@Forest.parity,s,h⟩

theorem Assembly.definiteLaws : Assembly.DefiniteLaws :=
  ⟨@Definite.odd_three,@Definite.four_one⟩

theorem assembled_of_compare (h : Assembly.Compare) :
    ∀ N j : ℕ, Squarefree N → N % 8 = 5 → j ∣ N → j % 8 = 7 →
      Rigid N.primeFactors j.primeFactors → Triangle N :=
  assembled_of_inputs Assembly.definiteLaws Positive.definite_split h

end HqqPT

end
