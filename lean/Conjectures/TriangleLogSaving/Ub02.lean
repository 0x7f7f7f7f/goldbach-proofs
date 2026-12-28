import Mathlib

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

abbrev F := ZMod 2

def den (V : Type) [Fintype V] : ℝ := Fintype.card V

lemma den_pos (V : Type) [Fintype V] [Nonempty V] : 0 < den V := by
  unfold den
  positivity

lemma av_trans {D : Type} [Fintype D] (f : D → ℝ) (g : V → D → D)
    (hg : ∀ t, Function.Bijective (g t)) :
    ∑ x, f x = (∑ x, ∑ t, f (g t x)) / den V := by
  rw [sum_comm]
  have he (t : V) : ∑ x, f (g t x) = ∑ x, f x := Equiv.sum_comp (Equiv.ofBijective _ (hg t)) f
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (den_pos V).ne').symm

lemma trans_row (i : I) (t : V) : Function.Bijective (fun r : I → V =>
    fun j => r j + if j=i then t else 0) := by
  simpa [Pi.add_def] using (Equiv.addRight (fun j => if j=i then t else (0:V))).bijective
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

lemma row_bound (A : I → V → ℝ) (ha : ∀ i v, 0 ≤ A i v) (U : Finset I)
    (S : Finset V) (i : I) (hi : i ∈ U) (C : ℝ)
    (hc : ∀ v : V, (∑ t : V, if v+t ∈ S then A i t else 0) ≤ C) :
    (∑ r : I → V, if (∑ j ∈ U, r j) ∈ S then ∏ j, A j (r j) else 0) ≤
      C * (∏ j ∈ univ.erase i, ∑ a, A j a) := by
  let B (j : I) (a : V) := if j=i then (1:ℝ) else A j a
  have e : ∑ r : I → V, ∏ j ∈ univ.erase i, A j (r j) =
      den V * (∏ j ∈ univ.erase i, ∑ a, A j a) := by
    have f (r : I → V) : ∏ j, B j (r j) = ∏ j ∈ univ.erase i, A j (r j) := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      simp only [B, ite_true, one_mul]
      exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    simp_rw [← f]
    rw [← Fintype.prod_sum B, ← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [B,den]
    · exact prod_congr rfl fun j hj => by simp [B,(mem_erase.mp hj).1]
  rw [av_trans _ _ (trans_row i), div_le_iff₀ (den_pos V)]
  refine le_trans ?_ (show C * (∑ r : I → V, ∏ j ∈ univ.erase i, A j (r j)) ≤ _ by rw [e];exact le_of_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc ((∑ j ∈ U, r j)-r i)) (prod_nonneg fun j _ => ha j (r j)))
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addLeft (r i)) (fun t : V =>
      (if (∑ j ∈ U,r j)-r i+t ∈ S then A i t else 0) * ∏ j ∈ univ.erase i, A j (r j))]
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left hi, show (Equiv.addLeft (r i)) t = r i+t from rfl, show (∑ j ∈ U,r j)-r i+(r i+t) = (∑ j ∈ U,r j)+t by abel, ite_mul, zero_mul]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

abbrev T := F × F
def sg (a : F) : ℝ := if a = 0 then 1 else -1

lemma sg_add (a b : F) : sg (a+b) = sg a * sg b := by
  have hf : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases hf a with rfl|rfl <;> rcases hf b with rfl|rfl <;> norm_num [sg,show (1:F)+1=0 by decide]
  decide

lemma sg_abs (a : F) : |sg a| = 1 := by
  unfold sg
  split <;> norm_num

omit [Fintype I] in
lemma sg_sum (U : Finset I) (d : I → F) :
    sg (∑ i ∈ U, d i) = ∏ i ∈ U, sg (d i) := by
  induction U using Finset.induction_on with
  | empty => simp [sg]
  | @insert i U hi ih => rw [sum_insert hi,prod_insert hi,sg_add,ih]

end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def mass (f : X → Y) (y : Y) := (∑ x, if f x = y then (1:ℝ) else 0) / den X

lemma push (f : X → Y) (A : (I → Y) → ℝ) :
    (∑ x : I → X, A (fun i => f (x i))) / den (I → X) =
      ∑ y : I → Y, A y * ∏ i, mass f (y i) := by
  have hm (y : I → Y) : (∏ i, mass f (y i)) =
      (∑ x : I → X, if (fun i => f (x i)) = y then (1:ℝ) else 0) / den (I → X) := by
    unfold mass
    rw [prod_div_distrib,prod_const,card_univ,Fintype.prod_sum]
    simp [prod_boole,funext_iff,den]
  simp_rw [hm,← mul_div_assoc,mul_sum,mul_ite,mul_one,mul_zero]
  rw [← sum_div,sum_comm (s:=univ) (t:=univ)]
  simp

lemma split_sum (f : (I → X) → (I → Y) → ℝ) :
    ∑ u : I → X × Y, f (fun i => (u i).1) (fun i => (u i).2) = ∑ x, ∑ y,f x y := by
  exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Y))
    (fun p => f p.1 p.2)).trans (Fintype.sum_prod_type _)
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

lemma sumF (f : F → ℝ) : ∑ z,f z = f 0 + f 1 := by
  have h : (univ : Finset F) = {0,1} := by decide
  rw [h,sum_insert (by decide : (0:F) ∉ ({1} : Finset F)),sum_singleton]

end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def mix (b : ℝ) (x : F) : ℝ := (1+sg x*b)/2

def law (b : I → ℝ) (r : I → F) := ∏ i, mix (b i) (r i)

end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def twist (b : ℕ → ℝ) (d : F) (p : ℕ) := if p % 4 = 3 then sg d * b p else b p

def distribution (S : Finset ℕ) (b : ℕ → ℝ) (v : S → F) (d : F) :=
  law (fun p : S => twist b d p) v

end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def qb (a q : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1

lemma qb_mod (x p : ℕ) : qb (x % p) p = qb x p := by simp [qb]

lemma qb_sign (p : ℕ) [Fact p.Prime] (x : ℕ) :
    (quadraticChar (ZMod p) (x : ZMod p) : ℝ) =
    if x % p = 0 then 0 else sg (qb x p) := by
  have hz : (x : ZMod p) = 0 ↔ x % p=0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_natCast]
  by_cases hx : x % p=0
  · rw [ite_eq_left hx,hz.mpr hx,quadraticChar_zero,Int.cast_zero]
  rw [ite_eq_right hx]
  have he : (∃ y : ℕ,y<p ∧ (y*y) % p=x % p) ↔ IsSquare (x:ZMod p) := by
    constructor
    · rintro ⟨y,_,hy⟩
      refine ⟨(y:ZMod p),?_⟩
      rw [← Nat.cast_mul]
      apply ZMod.val_injective
      simpa only [ZMod.val_natCast] using hy.symm
    · rintro ⟨y,hy⟩
      refine ⟨y.val,y.val_lt,?_⟩
      rw [← ZMod.val_natCast,← ZMod.val_natCast, Nat.cast_mul,ZMod.natCast_zmod_val,hy]
  unfold qb
  simp only [he]
  split
  next h =>
    rw [(quadraticChar_one_iff_isSquare (hz.not.mpr hx)).mpr h]
    simp [sg]
  next h =>
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr h]
    simp [sg]

lemma qb_balanced (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ x ∈ range p, (if x = 0 then (0:ℝ) else sg (qb x p)) = 0 := by
  have hz := quadraticChar_sum_zero (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have he : ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℝ) = 0 := by exact_mod_cast hz
  refine Eq.trans ?_ he
  apply sum_bij (fun (x : ℕ) _ => (x : ZMod p))
  · simp
  · intro i hi j hj he'
    have hh := congrArg ZMod.val he'
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hh
  · exact fun y _ => ⟨y.val,mem_range.mpr y.val_lt,ZMod.natCast_zmod_val y⟩
  · intro i hi
    rw [qb_sign,Nat.mod_eq_of_lt (mem_range.mp hi)]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def allowed (n p : ℕ) := ((range p).erase 0).erase (n % p)

def bias (n p : ℕ) : ℝ :=
  if p=2 then 0 else (∑ x ∈ allowed n p,sg (qb x p)) / (allowed n p).card

lemma allowed_card (n p : ℕ) : p ≤ (allowed n p).card + 2 := by
  unfold allowed
  rw [card_erase_eq_ite,card_erase_eq_ite,card_range]
  split_ifs <;> omega

lemma allowed_pos (n p : ℕ) (hp : 5 ≤ p) : 0 < ((allowed n p).card:ℝ) := by
  have : 0 < (allowed n p).card := by have := allowed_card n p;omega
  exact_mod_cast this

lemma bias_bound (n p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : |bias n p| ≤ 1 / ((p:ℝ)-2) := by
  have hz : ∑ x ∈ (range p).erase 0, sg (qb x p) = 0 := by
    have he := qb_balanced p hp
    rw [← add_sum_erase _ _ (mem_range.mpr (show 0 < p by omega)),ite_eq_left rfl,zero_add] at he
    refine Eq.trans (sum_congr rfl ?_) he
    intro x hx
    rw [ite_eq_right (mem_erase.mp hx).1]
  have he : |∑ x ∈ allowed n p,sg (qb x p)| ≤ 1 := by
    unfold allowed
    by_cases hn : n % p ∈ (range p).erase 0
    · rw [← sum_erase_add _ _ hn] at hz
      rw [eq_neg_of_add_eq_zero_left hz,abs_neg,sg_abs]
    · rw [erase_eq_of_notMem hn,hz,abs_zero]
      norm_num
  rw [bias,ite_eq_right (by omega : p ≠ 2),abs_div,abs_of_pos (allowed_pos n p hp)]
  have h : (p:ℝ) ≤ (allowed n p).card+2 := by exact_mod_cast allowed_card n p
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  exact (div_le_div_of_nonneg_right he (allowed_pos n p hp).le).trans (one_div_le_one_div_of_le (by linarith) (by linarith))
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def firstBit (x : ℕ) : F := if x % 8=3 ∨ x % 8=5 then 1 else 0
def tag (x : ℕ) : T := ((qb x 3 + if x % 4=3 then 1 else 0 : ℕ),qb x 3)
def raw (d : F) (p x : ℕ) : F := (qb x p : F) + if p % 4=3 then d else 0

lemma two_cases (a : F) : a=0 ∨ a=1 := (by decide : ∀ a : F, a=0 ∨ a=1) a

lemma sg_pair (a b : F) :
    (if a=b then (1:ℝ) else 0) = (1+sg b*sg a)/2 := by
  rcases two_cases a with rfl|rfl <;> rcases two_cases b with rfl|rfl <;> norm_num [sg]

lemma odd_local (n p : ℕ) (hp : 5 ≤ p) (v d : F) :
    (∑ x ∈ allowed n p, if raw d p x = v then (1:ℝ) else 0) =
      (allowed n p).card * mix (twist (bias n) d p) v := by
  have he (x : ℕ) : sg (raw d p x) =
      (if p % 4=3 then sg d else 1) * sg (qb x p) := by
    rw [raw,sg_add]
    split <;> simp [sg,mul_comm]
  simp_rw [sg_pair, he,← sum_div,sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have hpos := allowed_pos n p hp
  unfold mix twist bias
  rw [ite_eq_right (by omega : p ≠ 2)]
  split <;> field_simp
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def small : Finset ℕ := {1,5,7,11,13,17,19,23}
def md (p : ℕ) : ℕ := if p=2 then 24 else p
def localSet (n p : ℕ) := if p=2 then small else allowed n p
def fits (p : ℕ) (v : F) (z : T) (x : ℕ) : Prop :=
  if p=2 then firstBit x=v ∧ tag x=z else raw z.2 p x = v

lemma small_iff (x : ℕ) (h : x < 24) :
    x ∈ small ↔ x % 2 ≠ 0 ∧ x % 3 ≠ 0 := by
  simp [small]
  omega

lemma small_count (v : F) (z : T) :
    (∑ x ∈ small, if fits 2 v z x then (1:ℝ) else 0) = 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : ∀ a b c : F,
      (small.filter (fun x => firstBit x = a ∧ tag x = (b,c))).card = 1 := by decide
  simp only [fits,ite_true]
  exact_mod_cast h v z.1 z.2

lemma local_count (n p : ℕ) (hp : p=2 ∨ 5 ≤ p) (v : F) (z : T) :
    (∑ x ∈ localSet n p, if fits p v z x then (1:ℝ) else 0) =
      (localSet n p).card * mix (twist (bias n) z.2 p) v / (if p=2 then 4 else 1) := by
  rcases hp with rfl|hp
  · rw [localSet,ite_eq_left rfl,small_count]
    norm_num [show small.card=8 by decide,mix,twist,bias]
  · have hn : p ≠ 2 := by omega
    simpa [localSet,fits,hn] using odd_local n p hp v z.2
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

structure Shape (S : Finset ℕ) (M : ℕ) : Prop where
  has : 2 ∈ S
  prime : ∀ p ∈ S, p.Prime
  size : ∀ p ∈ S, p ≠ 2 → 5 ≤ p
  product : M = ∏ p ∈ S, md p

variable {S : Finset ℕ} {M n : ℕ}
lemma Shape.pos (h : Shape S M) (p : ℕ) (hp : p ∈ S) : 0 < md p := by
  unfold md
  split
  · decide
  · exact (h.prime p hp).pos

lemma Shape.pair (h : Shape S M) : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime md) := by
  have aux (p : ℕ) (hp : p ∈ S) (hn : p ≠ 2) : Nat.Coprime 24 p := by
    rw [show (24:ℕ)=2^3*3 by decide, Nat.coprime_mul_iff_left,Nat.coprime_comm,
      Nat.coprime_pow_right_iff (by decide), Nat.coprime_primes (h.prime p hp) Nat.prime_two,
      Nat.coprime_primes Nat.prime_three (h.prime p hp)]
    exact ⟨hn,by have := h.size p hp hn;omega⟩
  intro p hp q hq hn
  change (md p).Coprime (md q)
  unfold md
  split_ifs with a b
  · exact False.elim (hn (a.trans b.symm))
  · exact aux q hq b
  · exact (aux p hp a).symm
  · exact (Nat.coprime_primes (h.prime p hp) (h.prime q hq)).mpr hn

lemma prime_valid (p : ℕ) (hp : p.Prime) (hd : p ∣ M) (x : ℕ) (hx : x < M) :
    (x*(n+M-x)).Coprime p ↔ x % p≠0 ∧ x % p≠n % p := by
  have hm : (n+M) % p = n % p := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  rw [Nat.coprime_mul_iff_left,Nat.coprime_comm,hp.coprime_iff_not_dvd,
    Nat.coprime_comm,hp.coprime_iff_not_dvd,
    ← Nat.modEq_iff_dvd' (show x ≤ n+M by omega),← Nat.modEq_zero_iff_dvd]
  simp only [Nat.ModEq,Nat.zero_mod,hm]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

def space (n M : ℕ) := (range M).filter fun x => Nat.gcd (x*(n+M-x)) M = 1

lemma Shape.valid (h : Shape S M) (hn : n % 24=18) (x : ℕ) (hx : x < M) :
    x ∈ space n M ↔ ∀ p ∈ S,x % md p ∈ localSet n p := by
  rw [space,mem_filter,mem_range,and_iff_right hx,← Nat.coprime_iff_gcd_eq_one]
  have hprod : (x*(n+M-x)).Coprime M ↔ ∀ p ∈ S, (x*(n+M-x)).Coprime (md p) := by
    exact (congrArg (Nat.Coprime (x*(n+M-x))) h.product).to_iff.trans Nat.coprime_prod_right_iff
  rw [hprod]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hd : md p ∣ M := h.product.symm ▸ dvd_prod_of_mem md hp
  by_cases he : p=2
  · subst p
    change 24 ∣ M at hd
    change (x*(n+M-x)).Coprime 24 ↔ x % 24 ∈ small
    rw [small_iff _ (Nat.mod_lt _ (by decide)),show (24:ℕ) = 2^3*3 by decide,
      Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (by decide),
      prime_valid _ Nat.prime_two (dvd_trans (by decide : 2 ∣ 24) hd) x hx,
      prime_valid _ Nat.prime_three (dvd_trans (by decide : 3 ∣ 24) hd) x hx]
    omega
  · simp only [md,localSet,ite_eq_right he] at hd ⊢
    rw [prime_valid p (h.prime p hp) hd x hx,allowed,mem_erase,mem_erase,mem_range,
      and_iff_left (Nat.mod_lt _ (h.prime p hp).pos),and_comm]

lemma local_lt (p x : ℕ) (hx : x ∈ localSet n p) : x < md p := by
  unfold localSet at hx
  unfold md
  split_ifs at hx ⊢
  · simp [small] at hx
    omega
  · exact mem_range.mp (mem_erase.mp (mem_erase.mp hx).2).2
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

def Shape.vec (h : Shape S M) (x : Fin M) (p : S) : Fin (md p) :=
  ⟨x.val % md p,Nat.mod_lt _ (h.pos _ p.property)⟩

lemma Shape.crt (h : Shape S M) : Function.Bijective h.vec := by
  rw [Fintype.bijective_iff_surjective_and_card,Fintype.card_pi,Fintype.card_fin]
  constructor
  · intro y
    let a (p : ℕ) := if hp : p ∈ S then (y ⟨p,hp⟩).val else 0
    have hpos : ∀ p ∈ S, md p ≠ 0 := fun p hp => (h.pos p hp).ne'
    let k := Nat.chineseRemainderOfFinset a md S hpos h.pair
    have hlt : k.val < M := (Nat.chineseRemainderOfFinset_lt_prod a md hpos h.pair).trans_eq h.product.symm
    refine ⟨⟨k.val,hlt⟩,?_⟩
    funext p
    apply Fin.ext
    change k.val % md p = _
    refine (show k.val % md p = a p % md p from k.property _ p.property).trans ?_
    have he : a p = (y p).val := dite_eq_left p.property
    rw [he,Nat.mod_eq_of_lt (y p).isLt]
  · simp only [Fintype.card_fin]
    exact h.product.trans (prod_attach S md).symm

abbrev Residues (S : Finset ℕ) (n : ℕ) := (p : S) → ↥(localSet n p)
def Shape.decode (h : Shape S M) (hn : n % 24=18) (x : space n M) : Residues S n :=
  fun p => ⟨x.val % md p, (h.valid hn _ (mem_range.mp (mem_filter.mp x.property).1)).mp x.property
    _ p.property⟩

lemma Shape.bij (h : Shape S M) (hn : n % 24=18) : Function.Bijective (h.decode hn) := by
  constructor
  · intro x y he
    have hx := mem_range.mp (mem_filter.mp x.property).1
    have hy := mem_range.mp (mem_filter.mp y.property).1
    have hv : h.vec ⟨x.val,hx⟩ = h.vec ⟨y.val,hy⟩ := by
      funext p
      exact Fin.ext (congrArg Subtype.val (congrFun he p))
    exact Subtype.ext (congrArg Fin.val (h.crt.injective hv))
  · intro y
    obtain ⟨x,hx⟩ := h.crt.surjective fun p => ⟨(y p).val,local_lt _ _ (y p).property⟩
    have he (p : S) : x.val % md p = (y p).val := congrArg Fin.val (congrFun hx p)
    have hm : x.val ∈ space n M := by
      apply (h.valid hn _ x.isLt).mpr
      intro p hp
      rw [he ⟨p,hp⟩]
      exact (y ⟨p,hp⟩).property
    exact ⟨⟨x.val,hm⟩,funext fun p => Subtype.ext (he p)⟩
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

lemma Shape.nonempty (h : Shape S M) (hn : n % 24=18) : (space n M).Nonempty := by
  have he (p : S) : (localSet n p).Nonempty := by
    unfold localSet
    split
    · exact ⟨1,by decide⟩
    next hp =>
      have := h.size _ p.property hp
      have := allowed_card n p
      apply card_pos.mp
      omega
  let y : Residues S n := fun p => ⟨(he p).choose,(he p).choose_spec⟩
  obtain ⟨x,_⟩ := (h.bij hn).surjective y
  exact ⟨x,x.property⟩

def row (S : Finset ℕ) (x : ℕ) (p : S) : F :=
  if p.val=2 then firstBit x else raw (tag x).2 p x

lemma fits_mod (p x : ℕ) (a : F) (z : T) :
    fits p a z (x % md p) ↔ fits p a z x := by
  by_cases hp : p=2
  · subst p
    have he : qb (x % 24) 3 = qb x 3 := by
      unfold qb
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]
    simp [fits,md,tag,firstBit,he,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 24),
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24)]
  · simp [fits,md,hp,raw,qb_mod]

lemma Shape.iff_fits (h : Shape S M) (hn : n % 24=18) (x : space n M) (v : S → F) (z : T) :
    (row S x,tag x) = (v,z) ↔ ∀ p : S, fits p (v p) z ((h.decode hn x) p) := by
  simp only [Shape.decode,fits_mod,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩ p
    unfold fits row
    split <;> simp
  · intro ha
    have hz : tag x = z := by
      have hs := ha ⟨2,h.has⟩
      simpa only [fits,ite_true] using (show firstBit x = v ⟨2,h.has⟩ ∧ tag x = z from hs) |>.2
    subst z
    refine ⟨?_,rfl⟩
    funext p
    have hp := ha p
    unfold fits at hp
    unfold row
    split_ifs at hp ⊢
    · exact hp.1
    · exact hp
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

lemma Shape.count (h : Shape S M) (hn : n % 24=18) (v : S → F) (z : T) :
    (∑ x : space n M, if (row S x,tag x) = (v,z) then (1:ℝ) else 0) =
    ∏ p : S, ((localSet n p).card * mix (twist (bias n) z.2 p) (v p) /
      if p.val=2 then 4 else 1) := by
  let f (p : S) (x : localSet n p) := if fits p (v p) z x then (1:ℝ) else 0
  have he (p : S) : (∑ x : localSet n p, f p x) =
      (localSet n p).card * mix (twist (bias n) z.2 p) (v p) /
      (if p.val=2 then 4 else 1) := by
    refine Eq.trans ?_ (local_count n p (or_iff_not_imp_left.mpr (h.size _ p.property)) (v p) z)
    exact (sum_subtype (localSet n p) (fun _ => Iff.rfl)
      (fun x => if fits p (v p) z x then (1:ℝ) else 0)).symm
  simp_rw [← he]
  rw [Fintype.prod_sum f]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (h.bij hn)) _ _ ?_
  intro x
  simp only [Equiv.ofBijective_apply,f,prod_boole,mem_univ,forall_const,h.iff_fits hn]

lemma Shape.joint (h : Shape S M) (hn : n % 24=18) (v : S → F) (z : T) :
    mass (fun x : space n M => (row S x,tag x)) (v,z) = distribution S (bias n) v z.2 / 4 := by
  have hd : den (↥(space n M)) = ∏ p : S, ((localSet n p).card : ℝ) := by
    rw [den,Fintype.card_congr (Equiv.ofBijective _ (h.bij hn))]
    unfold Residues
    rw [Fintype.card_pi,Nat.cast_prod]
    simp
  have hv : ∏ p : S, (if p.val=2 then (4:ℝ) else 1) = 4 := by
    rw [prod_eq_single_of_mem (⟨2,h.has⟩ : S) (mem_univ _)]
    · simp
    · intro p _ hn'
      exact ite_eq_right (fun he => hn' (Subtype.ext he))
  have : Nonempty (↥(space n M)) := (h.nonempty hn).to_subtype
  have hpos := den_pos (↥(space n M))
  unfold mass
  refine Eq.trans (congrArg (fun a : ℝ => a / den (↥(space n M))) (Eq.trans ?_ (h.count hn v z))) ?_
  · apply sum_congr rfl
    intro x _
    by_cases he : (row S x,tag x) = (v,z) <;> simp [he]
  rw [prod_div_distrib,prod_mul_distrib,hv,← hd]
  unfold distribution law
  field_simp
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

def bits (v : S → F) := S.filter fun p => ∃ hp : p ∈ S, v ⟨p,hp⟩ = 1
def encode (S R : Finset ℕ) (p : S) : F := if p.val ∈ R then 1 else 0
def toBool (a : F) := decide (a=1)
def outTag (z : T) := (toBool z.1,toBool z.2)

def tagEquiv : T ≃ Bool × Bool where
  toFun := outTag
  invFun := fun t => (if t.1 then 1 else 0,if t.2 then 1 else 0)
  left_inv := by decide
  right_inv := by decide

lemma cast_bit (x : ℕ) : ((x:F) = 1) ↔ x % 2=1 := by
  rw [← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast]
  rfl

lemma tag_eq (x : ℕ) : outTag (tag x) =
    (decide ((qb x 3 + if x % 4=3 then 1 else 0) % 2=1),decide (qb x 3=1)) := by
  unfold outTag toBool tag
  simp only [cast_bit]
  have he : qb x 3 % 2 = qb x 3 := by unfold qb;split <;> decide
  rw [he]

lemma row_eq (S : Finset ℕ) (x : ℕ) : bits (row S x) = S.filter (fun p =>
    if p=2 then x % 8=3 ∨ x % 8=5 else (qb x p + if p % 4=3 then qb x 3 else 0) % 2=1) := by
  ext p
  simp only [bits,mem_filter]
  refine and_congr_right fun hp => ?_
  rw [show (∃ h : p ∈ S,row S x ⟨p,h⟩ = 1) ↔ row S x ⟨p,hp⟩ = 1 from
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨hp,h⟩⟩]
  unfold row
  split
  · simp [firstBit]; tauto
  · simp only [raw,tag, ← cast_bit]
    split <;> simp

lemma encode_bits (v : S → F) : encode S (bits v) = v := by
  funext p
  have he : p.val ∈ bits v ↔ v p = 1 := by
    rw [bits,mem_filter,and_iff_right p.property]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨p.property,h⟩⟩
  unfold encode
  rcases two_cases (v p) with h|h <;> simp [he,h]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

abbrev L := Bool × Bool
abbrev Pattern (m : ℕ) := Finset (Finset (Fin m) × ℕ × ℕ)
def paint (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (r : Fin m → S → F) (i : Fin m) :=
  if i ∈ E then b i else bits (r i)
def give (E : Finset (Fin m)) (u t : Fin m → L) (i : Fin m) :=
  if i ∈ E then u i else t i
def report (S : Finset ℕ) (b : Fin m → Finset ℕ) (t : Fin m → L) : Pattern m :=
  let W := (univ : Finset (Fin m)).powerset.filter fun U =>
    ∀ p ∈ S, (U.filter fun i => p ∈ b i).card % 2 = 0
  W.image fun U => (U, (U.filter fun i => (t i).1=true).card % 2,
    (U.filter fun i => (t i).2=true).card % 2)

lemma parity_count (J : Finset (Fin m)) (p : Fin m → Prop) [DecidablePred p] :
    ((J.filter p).card: F) = ∑ i ∈ J, if p i then (1:F) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

def putTag (E : Finset (Fin m)) (u : Fin m → L) (t : Fin m → T) :=
  give E u (fun i => outTag (t i))

end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

lemma prime_shape (hm : 2 ≤ m) :
    let P := (range m).image (Nat.nth Nat.Prime)
    Shape (P.erase 3) (8 * ∏ p ∈ P.erase 2,p) ∧ (P.erase 3).card = m - 1 := by
  intro P
  have h2 : 2 ∈ P := mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.nth_prime_zero_eq_two⟩
  have h3 : 3 ∈ P := mem_image.mpr ⟨1,mem_range.mpr (by omega),Nat.nth_prime_one_eq_three⟩
  have h23 : 2 ∈ P.erase 3 := mem_erase.mpr ⟨by decide,h2⟩
  have h32 : 3 ∈ P.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have hp (p : ℕ) (h : p ∈ P.erase 3) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  refine ⟨⟨h23,hp,?_,?_⟩,?_⟩
  · intro p h he
    have := (hp p h).two_le
    have := (hp p h).eq_two_or_odd.resolve_left he
    have := (mem_erase.mp h).1
    omega
  · rw [← mul_prod_erase _ _ h32,← mul_prod_erase _ md h23,erase_right_comm]
    have he : ∏ p ∈ (P.erase 3).erase 2,md p = ∏ p ∈ (P.erase 3).erase 2,p :=
      prod_congr rfl fun p hp' => ite_eq_right (mem_erase.mp hp').1
    rw [he,show md 2 = 24 by decide,← mul_assoc]
    rfl
  · rw [card_erase_of_mem h3]
    unfold P
    rw [card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,card_range]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

def printedRows (S : Finset ℕ) (E : Finset (Fin m)) (b : Fin m → Finset ℕ)
    (x : Fin m → space n M) (i : Fin m) :=
  if i ∈ E then b i else S.filter (fun p =>
    if p=2 then (x i).val % 8=3 ∨ (x i).val % 8=5
    else (qb (x i) p + if p % 4=3 then qb (x i) 3 else 0) % 2=1)

def printedTags (x : Fin m → space n M) (i : Fin m) :=
  (decide ((qb (x i) 3 + if (x i).val % 4=3 then 1 else 0) % 2=1),decide (qb (x i) 3=1))

end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


abbrev Vec (S : Finset ℕ) := S → F
abbrev Rows (m : ℕ) (S : Finset ℕ) := Fin m → Vec S
abbrev Weights (m : ℕ) (S : Finset ℕ) := Fin m → S → ℝ

def unitCol (p : S) : Vec S := fun q => if q=p then 1 else 0
def clean (p : S) (v : Vec S) := v - v p • unitCol p
def shear (p : S) (φ : Module.Dual F (Vec S)) : Vec S →ₗ[F] Vec S :=
  LinearMap.id + (LinearMap.toSpanSingleton F (Vec S) (unitCol p)).comp φ

lemma shear_def (p : S) (φ : Module.Dual F (Vec S)) (v : Vec S) :
    shear p φ v = v + φ v • unitCol p := rfl

lemma shear_clean (p : S) (φ : Module.Dual F (Vec S)) (v : Vec S) :
    clean p (shear p φ v) = clean p v := by
  have hp : unitCol p p = 1 := by simp [unitCol]
  simp only [clean,shear_def,Pi.add_apply,Pi.smul_apply,hp,smul_eq_mul,mul_one,add_smul]
  abel

lemma shear_inv (p : S) (φ : Module.Dual F (Vec S)) (hp : φ (unitCol p) = 0) :
    Function.Involutive (shear p φ) := by
  intro v
  simp only [shear_def,map_add,map_smul,hp,add_zero,add_assoc,
    ← add_smul,show φ v + φ v = 0 from (by decide : ∀ x : F, x+x=0) _,zero_smul]

lemma dual_choice (W : Submodule F (Vec S)) :
    ∃ f : Vec S → Module.Dual F (Vec S), (∀ v w,w ∈ W → f v w = 0) ∧
      ∀ v, v ∉ W → f v v ≠ 0 := by
  have h (v : Vec S) : ∃ g : Module.Dual F (Vec S), (∀ w ∈ W,g w = 0) ∧
      (v ∉ W → g v ≠ 0) := by
    by_cases hv : v ∈ W
    · exact ⟨0,by simp [hv]⟩
    obtain ⟨g,hg,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
    refine ⟨g,?_,fun _ => hg⟩
    intro w hw
    exact (Submodule.mem_bot F).mp (he ▸ (show g w ∈ W.map g from ⟨w,hw,rfl⟩))
  choose f hf hf' using h
  exact ⟨f,hf,hf'⟩
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


lemma cut (p : S) (U : Finset (Fin m)) (W : Submodule F (Vec S)) (hp : unitCol p ∈ W)
    (A : Rows m S → ℝ)
    (ha : ∀ φ : Module.Dual F (Vec S), (∀ w ∈ W, φ w = 0) →
      ∀ r : Rows m S,A (fun i => shear p φ (r i)) = A r) :
    (∑ r : Rows m S,A r * sg ((∑ i ∈ U, r i) p)) =
    ∑ r : Rows m S, if (∑ i ∈ U,r i) ∈ W then A r * sg ((∑ i ∈ U, r i) p) else 0 := by
  obtain ⟨f,hf,hn⟩ := dual_choice W
  let y (r : Rows m S) := ∑ i ∈ U,r i
  let g (r : Rows m S) := f (clean p (y r))
  let T (r : Rows m S) := fun i => shear p (g r) (r i)
  have hy (r) : y (T r) = shear p (g r) (y r) := by simp only [T,y,map_sum]
  have hg (r) : g (T r) = g r := by
    unfold g
    rw [hy,shear_clean]
  have ht : Function.Involutive T := by
    intro r
    funext i
    change shear p (g (T r)) (shear p (g r) (r i)) = r i
    rw [hg]
    exact shear_inv p (g r) (hf _ _ hp) (r i)
  let H (r : Rows m S) := A r * sg (y r p)
  have hsum : ∑ r,H (T r) = ∑ r,H r := Fintype.sum_equiv (Equiv.ofBijective _ ht.bijective) _ _ (by intros; rfl)
  have hr (r) : H r + H (T r) = 2*(if y r ∈ W then H r else 0) := by
    have hA : A (T r) = A r := ha (g r) (hf _) r
    unfold H
    rw [hA,hy,shear_def]
    simp only [Pi.add_apply,Pi.smul_apply,show unitCol p p=1 by simp [unitCol],smul_eq_mul,mul_one,sg_add]
    by_cases h : y r ∈ W
    · have hh : g r (y r) = 0 := hf _ _ h
      rw [ite_eq_left h,hh, show sg 0 = 1 by simp [sg]]
      ring
    · have hv : clean p (y r) ∉ W := fun he => h (by
        simpa only [clean,sub_add_cancel] using W.add_mem he (W.smul_mem (y r p) hp))
      have hh : g r (y r) ≠ 0 := by
        have hs : g r (clean p (y r)) ≠ 0 := hn _ hv
        rw [clean,map_sub,map_smul,show g r (unitCol p) = 0 from hf _ _ hp,smul_zero,sub_zero] at hs
        exact hs
      rw [ite_eq_right h,show sg (g r (y r)) = -1 by simp [sg,hh]]
      ring
  have he := sum_congr (s₁:=univ) rfl (fun r _ => hr r)
  rw [sum_add_distrib,hsum,← mul_sum] at he
  change ∑ r,H r = ∑ r,if y r ∈ W then H r else 0
  linarith
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def Mild (b : S → ℝ) : Prop := ∀ p : S, |b p| ≤ 1/3 ∧ (34 ≤ p.val → |b p| ≤ 1/32)

lemma Shape.mild (h : Shape S M) (d : F) (n : ℕ) :
    Mild (fun p : S => twist (bias n) d p) := by
  intro p
  have ha : |twist (bias n) d p| = |bias n p| := by
    unfold twist
    split <;> simp [abs_mul,sg_abs]
  rw [ha]
  by_cases hp : p.val = 2
  · norm_num [hp,bias]
  have hs := h.size _ p.property hp
  let : Fact p.val.Prime := ⟨h.prime _ p.property⟩
  have hq := bias_bound n p.val hs
  constructor
  · exact hq.trans (one_div_le_one_div_of_le (by norm_num)
      (by have h5 : (5:ℝ) ≤ p.val := by exact_mod_cast hs
          linarith))
  · intro h34
    exact hq.trans (one_div_le_one_div_of_le (by norm_num)
      (by have h5 : (34:ℝ) ≤ p.val := by exact_mod_cast h34
          linarith))

lemma law_mass (b : S → ℝ) : ∑ v, law b v = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun p z => mix (b p) z)]
  refine prod_eq_one fun p _ => ?_
  rw [sumF]
  norm_num [mix,sg]
  ring

lemma mix_bds (b : ℝ) (h : |b| ≤ 1/3) (z : F) :
    0 ≤ mix b z ∧ mix b z ≤ (1+|b|)/2 := by
  have h1 : |sg z * b| = |b| := by rw [abs_mul,sg_abs,one_mul]
  unfold mix
  constructor <;> linarith [le_abs_self (sg z*b),neg_le_abs (sg z*b)]

lemma law_nonneg {b : S → ℝ} (h : Mild b) (v : Vec S) : 0 ≤ law b v :=
  prod_nonneg fun p _ => (mix_bds _ (h p).1 _).1

lemma law_cap {b : S → ℝ} (h : Mild b) (v : Vec S) :
    law b v ≤ (2:ℝ)^34 * (33/64:ℝ)^S.card := by
  let d (p : S) : ℝ := if p.val < 34 then 2 else 1
  have hs : (univ.filter (fun p : S => p.val < 34)).card ≤ 34 := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact (card_le_card (show (univ.filter (fun p : S => p.val < 34)).image Subtype.val ⊆ range 34
      from image_subset_iff.mpr fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  have hd : ∏ p,d p ≤ (2:ℝ)^34 := by
    unfold d
    rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ (by norm_num) hs
  have he (p : S) : mix (b p) (v p) ≤ d p * (33/64:ℝ) := by
    refine (mix_bds _ (h p).1 _).2.trans ?_
    unfold d
    split
    · linarith [(h p).1]
    next h' => linarith [(h p).2 (by omega)]
  refine (prod_le_prod₀ (fun p _ => (mix_bds _ (h p).1 (v p)).1) (fun p _ => he p)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right hd (by positivity)
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def prob (B : Weights m S) (r : Rows m S) := ∏ i, law (B i) (r i)

lemma prob_pos {B : Weights m S} (h : ∀ i, Mild (B i)) (r : Rows m S) :
    0 ≤ prob B r := prod_nonneg fun i _ => law_nonneg (h i) _

lemma prob_bound {B : Weights m S} (h : ∀ i, Mild (B i)) (U : Finset (Fin m))
    (hu : U.Nonempty) (D : Finset (Vec S)) :
    (∑ r : Rows m S, if (∑ i ∈ U,r i) ∈ D then prob B r else 0) ≤
      D.card * ((2:ℝ)^34 * (33/64:ℝ)^S.card) := by
  obtain ⟨i,hi⟩ := hu
  let C := (2:ℝ)^34 * (33/64:ℝ)^S.card
  have hc (v : Vec S) : (∑ t, if v+t ∈ D then law (B i) t else 0) ≤ D.card * C := by
    have he : (∑ t : Vec S, if v+t ∈ D then C else 0) = D.card*C := by
      refine (Equiv.sum_comp (Equiv.addLeft v)
        (fun x : Vec S => if x ∈ D then C else 0)).trans ?_
      simp
    rw [← he]
    apply sum_le_sum
    intro t _
    split
    · exact law_cap (h i) _
    · exact le_rfl
  have hx : (fun a b : Vec S => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Vec S)) :=
    Subsingleton.elim _ _
  have h' := row_bound (fun j => law (B j)) (fun j => law_nonneg (h j)) U D i hi
  have hd : (fun a b : Fin m => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
  rw [hx,hd] at h'
  simpa only [prob,law_mass,prod_const_one,mul_one] using h' _ hc
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def Stable (E : Finset (Fin m)) (b : Rows m S) (A : Rows m S → ℝ) :=
  ∀ p : S, ∀ φ : Module.Dual F (Vec S), φ (unitCol p) = 0 →
    (∀ i ∈ E,φ (b i)=0) → ∀ r : Rows m S,A (fun i => shear p φ (r i)) = A r

lemma law_stable (p : S) (b : S → ℝ) (hp : b p = 0) (φ : Module.Dual F (Vec S)) (v : Vec S) :
    law b (shear p φ v) = law b v := by
  apply prod_congr rfl
  intro q _
  by_cases hq : q=p
  · simp [hq,hp,mix]
  · simp [shear_def,unitCol,hq]

def traceTerm (p : S) (A : Rows m S → ℝ) (B : Weights m S) (U : Finset (Fin m)) :=
  ∑ r : Rows m S,(A r * prob B r) * sg ((∑ i ∈ U,r i) p)

lemma trace_le (p : S) (E : Finset (Fin m)) (b : Rows m S) (A : Rows m S → ℝ)
    (ha : Stable E b A) (ha' : ∀ r,|A r| ≤ 1)
    (B : Weights m S) (hB : ∀ i, Mild (B i)) (hp : ∀ i,B i p=0)
    (U : Finset (Fin m)) (hu : U.Nonempty) :
    |traceTerm p A B U| ≤ (2:ℝ)^(E.card+1)*((2:ℝ)^34 * (33/64:ℝ)^S.card) := by
  let L := insert (unitCol p) (E.image b)
  let W := Submodule.span F (↑L : Set (Vec S))
  have hw : unitCol p ∈ W := Submodule.subset_span (mem_insert_self _ _)
  have he (i) (hi : i ∈ E) : b i ∈ W :=
    Submodule.subset_span (mem_insert_of_mem (mem_image_of_mem b hi))
  let D := (W : Set (Vec S)).toFinset
  have hd : D.card ≤ 2^(E.card+1) := by
    unfold D
    rw [Set.toFinset_card,Module.card_eq_pow_finrank (K:=F),ZMod.card]
    apply Nat.pow_le_pow_right (by decide)
    refine (finrank_span_finset_le_card (R:=F) L).trans ?_
    exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have hg (φ : Module.Dual F (Vec S)) (hφ : ∀ w ∈ W,φ w=0) (r : Rows m S) :
      A (fun i => shear p φ (r i)) * prob B (fun i => shear p φ (r i)) = A r * prob B r := by
    rw [ha p φ (hφ _ hw) (fun i hi => hφ _ (he i hi))]
    exact congrArg (A r * ·) (prod_congr rfl fun i _ => law_stable p _ (hp i) φ _)
  unfold traceTerm
  rw [cut p U W hw (fun r => A r * prob B r) hg]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((prob_bound hB U hu D).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))))
  apply sum_le_sum
  intro r _
  simp only [D,Set.mem_toFinset,SetLike.mem_coe]
  split
  · rw [abs_mul,sg_abs,mul_one,abs_mul,abs_of_nonneg (prob_pos hB r)]
    exact mul_le_of_le_one_left (prob_pos hB r) (ha' _)
  · simp
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def masked (B : Weights m S) (K : Finset (↥S)) (i : Fin m) (p : S) :=
  if p ∈ K then B i p else 0
def payoff (A : Rows m S → ℝ) (B : Weights m S) := ∑ r,A r * prob B r

lemma law_insert (p : S) (K : Finset (↥S)) (hp : p ∉ K) (B : Weights m S)
    (i : Fin m) (v : Vec S) :
    law (masked B (insert p K) i) v =
      law (masked B K i) v * (B i p * sg (v p) + 1) := by
  unfold law
  rw [← mul_prod_erase _ _ (mem_univ p),← mul_prod_erase univ
    (fun q => mix (masked B K i q) (v q)) (mem_univ p)]
  have he : ∏ q ∈ univ.erase p,mix (masked B (insert p K) i q) (v q) =
      ∏ q ∈ univ.erase p,mix (masked B K i q) (v q) := by
    apply prod_congr rfl
    intro q hq
    simp [masked,(mem_erase.mp hq).1]
  rw [he]
  simp only [masked,mem_insert_self,ite_true,ite_eq_right hp,mix]
  ring

lemma payoff_insert (p : S) (K : Finset (↥S)) (hp : p ∉ K) (B : Weights m S)
    (A : Rows m S → ℝ) :
    payoff A (masked B (insert p K)) - payoff A (masked B K) =
    ∑ U ∈ (univ : Finset (Fin m)).powerset.erase ∅,
      (∏ i ∈ U,B i p)*traceTerm p A (masked B K) U := by
  have he (r : Rows m S) : prob (masked B (insert p K)) r =
      prob (masked B K) r * ∏ i,(B i p * sg (r i p) + 1) := by
    unfold prob
    simp_rw [law_insert p K hp, prod_mul_distrib]
  have hd : payoff A (masked B (insert p K)) =
      ∑ U ∈ (univ : Finset (Fin m)).powerset,
       (∏ i ∈ U,B i p)*traceTerm p A (masked B K) U := by
    unfold payoff traceTerm
    simp_rw [he,prod_add,prod_const_one,mul_one,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    refine sum_congr rfl fun r _ => ?_
    simp only [prod_mul_distrib,Finset.sum_apply,sg_sum]
    ring
  rw [hd,← add_sum_erase _ _ (show ∅ ∈ (univ : Finset (Fin m)).powerset by simp)]
  have hz : traceTerm p A (masked B K) ∅ = payoff A (masked B K) := by
    simp [traceTerm,payoff,sg]
  rw [hz,prod_empty,one_mul,add_sub_cancel_left]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def budget (m e q : ℕ) := (4/3:ℝ)^m * ((2:ℝ)^(e+1)*((2:ℝ)^34 * (33/64:ℝ)^q))

lemma single_step (p : S) (K : Finset (↥S)) (hp : p ∉ K)
    (E : Finset (Fin m)) (b : Rows m S) (A : Rows m S → ℝ)
    (ha : Stable E b A) (ha' : ∀ r,|A r| ≤ 1)
    (B : Weights m S) (hB : ∀ i,Mild (B i)) :
    |payoff A (masked B (insert p K)) - payoff A (masked B K)| ≤ budget m E.card S.card := by
  have ht (i : Fin m) : Mild (masked B K i) := by
    intro q
    by_cases hq : q ∈ K
    · simpa [masked,hq] using hB i q
    · simp [masked,hq]
  let X := (2:ℝ)^(E.card+1)*((2:ℝ)^34 * (33/64:ℝ)^S.card)
  rw [payoff_insert p K hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun U : Finset (Fin m) => (1/3:ℝ)^U.card * X) ?_).trans ?_)
  · intro U hU
    rw [abs_mul,abs_prod]
    apply mul_le_mul _ (trace_le p E b A ha ha' _ ht (fun i => by simp [masked,hp]) U
      (nonempty_iff_ne_empty.mpr (mem_erase.mp hU).1)) (abs_nonneg _) (by positivity)
    rw [← prod_const]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => (hB i p).1
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset ∅ _)
      (fun _ _ _ => by unfold X; positivity)) ?_
    rw [← sum_mul]
    have he : (4/3:ℝ)^m = ∑ U ∈ (univ : Finset (Fin m)).powerset,(1/3:ℝ)^U.card := by
      simpa only [prod_const,card_univ,Fintype.card_fin,one_pow,mul_one,
        show (1/3:ℝ)+1=4/3 by norm_num] using
        prod_add (fun _ : Fin m => (1/3:ℝ)) (fun _ => 1) univ
    rw [← he]
    exact le_rfl

lemma hybrid (E : Finset (Fin m)) (b : Rows m S) (A : Rows m S → ℝ)
    (ha : Stable E b A) (ha' : ∀ r,|A r| ≤ 1)
    (B : Weights m S) (hB : ∀ i,Mild (B i)) :
    |payoff A B - payoff A 0| ≤ S.card * budget m E.card S.card := by
  have he (K : Finset (↥S)) :
      |payoff A (masked B K) - payoff A 0| ≤ K.card * budget m E.card S.card := by
    induction K using Finset.induction_on with
    | empty =>
      have h0 : masked B ∅ = 0 := by funext i p; simp [masked]
      simp [h0]
    | @insert p K hp ih =>
      rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
      refine (abs_sub_le _ (payoff A (masked B K)) _).trans ?_
      refine (add_le_add (single_step p K hp E b A ha ha' B hB) ih).trans_eq ?_
      ring
  have hu : masked B univ = B := by funext i p;simp [masked]
  simpa only [hu,card_univ,Fintype.card_coe] using he univ
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def front : ℝ := 2^35 * (64/33)
def decay : ℝ := -Real.log ((121/128:ℝ)*(21/20))

lemma budget_exp (e q s : ℕ) (he : e+s=m) (h : m ≤ 2*s) (hq : q+1=m) :
    q * budget m e q ≤ (40*front) * Real.exp (-decay*s) := by
  have hx : budget m e q = front * (11/16:ℝ)^m * (2:ℝ)^e := by
    have hk : (33/64:ℝ)^q = (33/64:ℝ)^m * (64/33:ℝ) := by
      rw [← hq,pow_succ];ring
    rw [budget,hk,pow_succ,show (11/16:ℝ) = 4/3 * (33/64) by norm_num,mul_pow]
    unfold front
    ring
  have hf : 0 < front := by unfold front;positivity
  have hB : budget m e q ≤ front * (121/128:ℝ)^s := by
    have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 11/8) (show e ≤ s by omega)
    rw [hx,← he,pow_add,show (121/128:ℝ) = (11/8) * (11/16) by norm_num,mul_pow]
    have hu : (11/16:ℝ)^e * (2:ℝ)^e ≤ (11/8:ℝ)^s := by
      rw [← mul_pow,show (11/16:ℝ)*2 = 11/8 by norm_num]
      exact hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (11/16:ℝ)^s)) hf.le)
    exact le_of_eq (by ring)
  have hq' : (q:ℝ) ≤ 2*s := by exact_mod_cast (show q ≤ 2*s by omega)
  have hs : (q:ℝ) ≤ 40*(21/20:ℝ)^s := by
    have ha := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/20) s
    rw [show (1:ℝ)+1/20=21/20 by norm_num] at ha
    linarith
  rw [decay,neg_neg,mul_comm (Real.log _),Real.exp_nat_mul,Real.exp_log (by norm_num),mul_pow]
  exact (mul_le_mul hs hB (by unfold budget;positivity) (by positivity)).trans_eq (by ring)
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


lemma kernel_iff (b : Fin m → Finset ℕ) (J : Finset (Fin m)) :
    (∀ p ∈ S, (J.filter fun i => p ∈ b i).card % 2=0) ↔
      (∑ i ∈ J, encode S (b i)) = 0 := by
  have he (p : S) : (∑ i ∈ J,encode S (b i)) p =
      ((J.filter fun i => p.val ∈ b i).card:F) := by
    simp only [Finset.sum_apply,parity_count]
    rfl
  constructor
  · intro h
    funext p
    rw [he,Pi.zero_apply,← ZMod.val_eq_zero,ZMod.val_natCast]
    exact h _ p.property
  · intro h p hp
    have hp' := he ⟨p,hp⟩
    rw [h,Pi.zero_apply] at hp'
    rw [← ZMod.val_natCast, ZMod.val_eq_zero]
    exact hp'.symm

lemma paint_equiv (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (p : S)
    (φ : Module.Dual F (Vec S)) (he : ∀ i ∈ E,φ (encode S (b i))=0)
    (r : Rows m S) (i : Fin m) :
    encode S (paint E b (fun j => shear p φ (r j)) i) = shear p φ (encode S (paint E b r i)) := by
  by_cases hi : i ∈ E
  · simp [paint,hi,shear_def,he i hi]
  · simp [paint,hi,encode_bits]

lemma report_stable (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (p : S)
    (φ : Module.Dual F (Vec S)) (hp : φ (unitCol p) = 0)
    (he : ∀ i ∈ E,φ (encode S (b i))=0) (r : Rows m S) (t : Fin m → L) :
    report S (paint E b (fun j => shear p φ (r j))) t = report S (paint E b r) t := by
  unfold report
  refine congrArg (Finset.image (fun U : Finset (Fin m) => (U, (U.filter fun i => (t i).1=true).card % 2, (U.filter fun i => (t i).2=true).card % 2))) ?_
  apply filter_congr
  intro J _
  rw [kernel_iff,kernel_iff]
  simp_rw [paint_equiv E b p φ he,← map_sum]
  exact ⟨fun hh => (shear_inv p φ hp).injective (hh.trans (map_zero _).symm), fun hh => by rw [hh,map_zero]⟩
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def params (S : Finset ℕ) (n : ℕ) (t : Fin m → T) : Weights m S :=
  fun i p => twist (bias n) (t i).2 p

lemma Shape.calc_true (h : Shape S M) (hn : n % 24=18)
    (A : (Fin m → T) → Rows m S → ℝ) :
    (∑ x : Fin m → space n M,A (fun i => tag (x i)) (fun i => row S (x i))) /
      den (Fin m → space n M) =
    (∑ t : Fin m → T, payoff (A t) (params S n t)) / den (Fin m → T) := by
  let Z (r : Rows m S) (t : Fin m → T) := A t r * ∏ i,
    mass (fun x : space n M => (row S x,tag x)) (r i,t i)
  have hp := push (fun x : space n M => (row S x,tag x))
    (fun a : Fin m → Vec S × T => A (fun i => (a i).2) (fun i => (a i).1))
  have hs := split_sum Z
  have hd : (fun a b : Fin m => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin m)) :=
    Subsingleton.elim _ _
  rw [hd] at hp hs
  refine hp.trans (hs.trans ?_)
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro t _
  rw [payoff,sum_div]
  apply sum_congr rfl
  intro r _
  have hd' : den (Fin m → T) = ∏ _ : Fin m,(4:ℝ) := by simp [den]
  unfold Z
  simp_rw [h.joint hn,prod_div_distrib,hd',← mul_div_assoc]
  rfl

lemma fair_payoff (A : Rows m S → ℝ) :
    payoff A 0 = (∑ r,A r) / den (Rows m S) := by
  rw [payoff,sum_div]
  apply sum_congr rfl
  intro r _
  have h : prob (0 : Weights m S) r = 1 / den (Rows m S) := by
    simp [den,prob,law,mix,Rows,Vec,F,one_div]
  rw [h,mul_one_div]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


lemma Shape.full_bound (h : Shape S M) (hn : n % 24=18) (hc : S.card=m-1)
    (hm : 2 ≤ m) (E : Finset (Fin m)) (b : Rows m S)
    (A : (Fin m → T) → Rows m S → ℝ) (ha : ∀ t,Stable E b (A t))
    (hb : ∀ t r,|A t r| ≤ 1) (s : ℕ) (he : s=m-E.card) (hs : m ≤ 2*s) :
    |(∑ x : Fin m → space n M,A (fun i => tag (x i)) (fun i => row S (x i))) /
      den (Fin m → space n M) -
     (∑ r : Rows m S, ∑ t : Fin m → T,A t r) / (den (Rows m S)*den (Fin m → T))| ≤
     40*front * Real.exp (-decay*s) := by
  let C := 40*front * Real.exp (-decay*s)
  have hE : E.card ≤ m := by simpa using card_le_univ E
  have hstep (t : Fin m → T) :
      |payoff (A t) (params S n t) - payoff (A t) 0| ≤ C :=
    (hybrid E b (A t) (ha t) (hb t) (params S n t) (fun i => h.mild (t i).2 n)).trans
      (budget_exp (m:=m) E.card S.card s (by omega) hs (by omega))
  have hf : (∑ r : Rows m S, ∑ t : Fin m → T,A t r) / (den (Rows m S)*den (Fin m → T)) =
      (∑ t : Fin m → T,payoff (A t) 0) / den (Fin m → T) := by
    simp_rw [fair_payoff,← sum_div,div_div]
    rw [sum_comm]
  rw [h.calc_true hn,hf,← sub_div,abs_div,abs_of_pos (den_pos _),← sum_sub_distrib,
    div_le_iff₀ (den_pos _)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => hstep t).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rfl

def bitsEquiv (S : Finset ℕ) : Vec S ≃ ↥(S.powerset) where
  toFun v := ⟨bits v,mem_powerset.mpr (filter_subset _ _)⟩
  invFun R := encode S R
  left_inv := encode_bits
  right_inv := by
    intro R
    apply Subtype.ext
    change bits (encode S R) = R.val
    ext p
    simp only [bits,mem_filter]
    constructor
    · rintro ⟨hp,hp',h⟩
      by_contra hn
      simp [encode,hn] at h
    · intro h
      have hp := mem_powerset.mp R.property h
      exact ⟨hp,hp,by simp [encode,h]⟩
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}


def event (S : Finset ℕ) (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (u : Fin m → L)
    (A : Pattern m → Prop) (t : Fin m → T) (r : Rows m S) : ℝ :=
  if A (report S (paint E b r) (putTag E u t)) then 1 else 0

def fairRows (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (r : Fin m → ↥(S.powerset)) (i : Fin m) :=
  if i ∈ E then b i else (r i).val

lemma ref_eq (S : Finset ℕ) (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (u : Fin m → L)
    (A : Pattern m → Prop) :
    (∑ r : Rows m S, ∑ t : Fin m → T,event S E b u A t r) /
      (den (Rows m S)*den (Fin m → T)) =
    (∑ r : Fin m → ↥(S.powerset), ∑ t : Fin m → L,
      if A (report S (fairRows E b r) (give E u t)) then (1:ℝ) else 0) /
      (den (Fin m → ↥(S.powerset))*den (Fin m → L)) := by
  let e : Rows m S ≃ (Fin m → ↥(S.powerset)) := Equiv.piCongrRight (fun _ => bitsEquiv S)
  let f : (Fin m → T) ≃ (Fin m → L) := Equiv.piCongrRight (fun _ => tagEquiv)
  unfold den
  rw [Fintype.card_congr e,Fintype.card_congr f]
  congr 1
  apply Fintype.sum_equiv e
  intro r
  apply Fintype.sum_equiv f
  intro t
  rfl

lemma Shape.second (h : Shape S M) (hn : n % 24=18) (hc : S.card=m-1) (hm : 2 ≤ m)
    (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (u : Fin m → L)
    (A : Pattern m → Prop) (s : ℕ) (he : s = m - E.card) (hs : m ≤ 2*s) :
    |(∑ x : Fin m → space n M, if A (report S (printedRows S E b x) (give E u (printedTags x)))
      then (1:ℝ) else 0) / den (Fin m → space n M) -
     (∑ r : Fin m → ↥(S.powerset), ∑ t : Fin m → L,
      if A (report S (fairRows E b r) (give E u t)) then (1:ℝ) else 0) /
      (den (Fin m → ↥(S.powerset))*den (Fin m → L))| ≤ 40*front * Real.exp (-decay*s) := by
  have ha (t : Fin m → T) : Stable E (fun i => encode S (b i)) (event S E b u A t) := by
    intro p φ hp hφ r
    simp only [event, report_stable E b p φ hp hφ]
  have hb (t : Fin m → T) (r : Rows m S) : |event S E b u A t r| ≤ 1 := by
    unfold event
    split <;> norm_num
  have ht (x : Fin m → space n M) :
      putTag E u (fun i => tag (x i)) = give E u (printedTags x) := by
    simp only [putTag,tag_eq]
    rfl
  have hp (x : Fin m → space n M) :
      paint E b (fun i => row S (x i)) = printedRows S E b x := by
    funext i
    simp only [paint,printedRows,row_eq]
  have hf := h.full_bound hn hc hm E _ _ ha hb s he hs
  rw [ref_eq] at hf
  simpa only [event,ht,hp] using hf
end ParityRows
end


theorem Conjectures.TriangleLogSaving.Ub02 : (open scoped Classical in
let bit := fun a q : ℕ =>
 if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1
let primes := fun m : ℕ => (Finset.range m).image (Nat.nth Nat.Prime)
∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
∀ n m : ℕ, n % 24=18 → 2 ≤ m →
let P := primes m
let cols := P.erase 3
let M := 8 * ∏ p ∈ P.erase 2, p
let Ω := (Finset.range M).filter fun x => Nat.gcd (x*(n+M-x)) M = 1
let row := fun x : ℕ => cols.filter fun p =>
 if p=2 then x % 8=3 ∨ x % 8=5 else (bit x p + if p % 4=3 then bit x 3 else 0) % 2=1
let tags := fun x : ℕ => (decide ((bit x 3 + if x % 4=3 then 1 else 0) % 2=1), decide (bit x 3=1))
∀ E : Finset (Fin m), ∀ B₀ : Fin m → Finset ℕ, (∀ i ∈ E, B₀ i ⊆ cols) →
∀ t₀ : Fin m → Bool × Bool,
let s := m - E.card
m ≤ 2*s →
let X := Fin m → ↥Ω
let Y := Fin m → Bool × Bool
let B := fun (x : X) (i : Fin m) => if i ∈ E then B₀ i else row (x i).val
let given := fun (t : Y) (i : Fin m) => if i ∈ E then t₀ i else t i
let lab := fun x : X => given (fun i => tags (x i).val)
let out := fun (b : Fin m → Finset ℕ) (t : Y) =>
 let W := (Finset.univ : Finset (Fin m)).powerset.filter fun U =>
   ∀ p ∈ cols, (U.filter fun i => p ∈ b i).card % 2 = 0
 W.image fun U => (U, (U.filter fun i => (t i).1=true).card % 2, (U.filter fun i => (t i).2=true).card % 2)
let R := Fin m → ↥(cols.powerset)
let fair := fun (r : R) (i : Fin m) => if i ∈ E then B₀ i else (r i).val
Ω.Nonempty ∧ ∀ A : Finset (Finset (Fin m) × ℕ × ℕ) → Prop,
let trueP := (∑ x : X, if A (out (B x) (lab x)) then (1:ℝ) else 0) / Fintype.card X
let refP := (∑ r : R, ∑ t : Y, if A (out (fair r) (given t)) then (1:ℝ) else 0) /
 ((Fintype.card R:ℝ)*Fintype.card Y)
|trueP-refP| ≤ C*Real.exp (-κ*s)) := by
  intro bit primes
  refine ⟨40*ParityRows.front,ParityRows.decay,by unfold ParityRows.front; positivity,
    neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)),?_⟩
  intro n m hn hm P cols M Ω row tags E b _ u s hs X Y B given lab out R fair
  obtain ⟨h,hc⟩ := ParityRows.prime_shape hm
  refine ⟨h.nonempty hn,fun A => ?_⟩
  exact h.second hn hc hm E b u A s rfl hs

