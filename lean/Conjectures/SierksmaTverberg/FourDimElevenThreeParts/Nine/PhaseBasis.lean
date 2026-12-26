import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.FourteenCore
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Eight.Core
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Inventory

/-!
# A test on the two removed coordinates

An odd balanced test on the nine remaining coordinates can be multiplied by
a symmetric balanced two-coordinate kernel. Its translate sum yields three
possible contrasts at each active partition. A reversal of the orientation
only changes the overall sign of the corresponding contrast.
-/

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Phase
open Anchor Twin Recovery

variable {I T D C : Type} [Fintype I] [DecidableEq I] [Fintype T] [Fintype D] [Fintype C]

def Test (f : (I → K) → ℤ) : Prop :=
  (∀ p i, ∑ c, f (Function.update p i c) = 0) ∧ (∀ p, f (-p) = -f p)

def mask (a b : K) : ℤ :=
  if a = b then (if a = 0 then 2 else 0) else (if a+b = 0 then 1 else -1)

lemma mask_left (b : K) : ∑ a, mask a b = 0 := by
  rw [Anchor.sum3]
  exact (show ∀ x, mask 0 x + mask 1 x + mask 2 x = 0 by decide) b

lemma mask_right (a : K) : ∑ b, mask a b = 0 := by
  rw [Anchor.sum3]
  exact (show ∀ x, mask x 0 + mask x 1 + mask x 2 = 0 by decide) a

lemma mask_opp : ∀ a b, mask (-a) (-b) = mask a b := by decide

def raised (e : Pairing I X) (f : (I → K) → ℤ) (w : Word) :=
  mask (w e.fst) (w e.snd) * f (w ∘ e.rest)

lemma Test.raised {f : (I → K) → ℤ} (h : Test f) (e : Pairing I X) :
    Test (Phase.raised e f) := by
  constructor
  · intro w x
    obtain ⟨_|(_|i),rfl⟩ := e.pull.surjective x
    · have he (c : K) : Function.update w e.fst c ∘ e.rest = w ∘ e.rest := by
        funext j
        exact Function.update_of_ne (e.outFst j).symm _ _
      change ∑ c, Phase.raised e f (Function.update w e.fst c) = 0
      simp only [Phase.raised,Function.update_self,Function.update_of_ne e.ne.symm,
        he,← sum_mul,mask_left,zero_mul]
    · have he (c : K) : Function.update w e.snd c ∘ e.rest = w ∘ e.rest := by
        funext j
        exact Function.update_of_ne (e.outSnd j).symm _ _
      change ∑ c, Phase.raised e f (Function.update w e.snd c) = 0
      simp only [Phase.raised,Function.update_self,Function.update_of_ne e.ne,
        he,← sum_mul,mask_right,zero_mul]
    have he (c : K) : Function.update w (e.rest i) c ∘ e.rest =
        Function.update (w ∘ e.rest) i c := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      simp only [Function.comp_apply,Function.update_of_ne (e.inj.ne hj),
        Function.update_of_ne hj]
    change ∑ c, Phase.raised e f (Function.update w (e.rest i) c) = 0
    simp only [Phase.raised,Function.update_of_ne (e.outFst i),Function.update_of_ne (e.outSnd i),
      he,← mul_sum,h.1,mul_zero]
  intro q
  change mask (-(q e.fst)) (-(q e.snd)) * f (-(q ∘ e.rest)) = _
  rw [mask_opp,h.2,mul_neg]
  rfl

def shifted (p : I → K) (c : K) := fun i => p i - c

def contrast (f : (I → K) → ℤ) (p : I → K) (u : K) : ℤ :=
  ∑ c, (if c = u then (1:ℤ) else -1) * f (shifted p c)

def trace (e : Pairing I X) (f : (I → K) → ℤ) (w : Word) :=
  ∑ t, raised e f (fun i => w i + t)

def tail (e : Pairing I X) (w : Word) : I → K := fun i => w (e.rest i) - w e.fst

lemma quiet_trace {e : Pairing I X} (f : (I → K) → ℤ) {w : Word}
    (he : w e.fst = w e.snd) :
    trace e f w = 2 * f (tail e w) := by
  have hx : ∀ a t : K, mask (a+t) (a+t) = if t = -a then 2 else 0 := by decide
  simp only [trace,raised,← he,hx,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  congr 2
  funext j
  simp [tail,sub_eq_add_neg]

lemma active_trace {e : Pairing I X} {w : Word} (he : w e.fst ≠ w e.snd)
    {p : I → K} {a b : K} (ha : a ≠ 0) (h : ∀ i, w (e.rest i) = a*p i + b) :
    ∃ (s : ℤ) (u : K), (s = 1 ∨ s = -1) ∧
      ∀ f, Test f → trace e f w = s * contrast f p u := by
  let d : K → K := fun t => -(b + t)/a
  have hd : Function.Bijective d := by
    refine ⟨fun t u htu => ?_,fun c => ⟨-(c*a)-b,?_⟩⟩
    · exact add_left_cancel (neg_injective ((div_left_inj₀ ha).mp htu))
    simp [d,ha]
  have hx : ∀ x y t : K, x ≠ y → mask (x+t) (y+t) =
      if t = x+y then 1 else -1 := by decide
  refine ⟨digit a,d (w e.fst + w e.snd),digit_unit ha,?_⟩
  intro f hf
  unfold contrast trace
  rw [← Equiv.sum_comp (Equiv.ofBijective d hd) (fun c =>
    (if c = d (w e.fst + w e.snd) then (1:ℤ) else -1) * f (shifted p c)),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have ht : ((fun i => w i + t) ∘ e.rest) = fun i => a * shifted p (d t) i := by
    funext i
    simp only [Function.comp_apply,h,shifted,d,mul_sub,mul_div_cancel₀ _ ha,sub_neg_eq_add,add_assoc]
  have hs (q : I → K) : f (fun i => a * q i) = digit a * f q := by
    rcases (show ∀ z : K, z ≠ 0 → z = 1 ∨ z = -1 by decide) a ha with rfl|rfl
    · simp [show digit 1 = 1 by decide]
    simp only [neg_one_mul,show digit (-1) = -1 by decide]
    exact hf.2 q
  change mask (w e.fst+t) (w e.snd+t) * f (((fun i => w i+t) ∘ e.rest)) =
    digit a * ((if d t = d (w e.fst+w e.snd) then (1:ℤ) else -1) * f (shifted p (d t)))
  rw [hx _ _ _ he,ht,hs]
  simp only [hd.1.eq_iff,mul_left_comm]

def Cap (q : I → K) :=
  ∀ c : K, (univ.filter fun i => q i = c).card ≤ if c = 0 then 3 else 5

def equalAt (q : I → K) (a b : I) := if q a = q b then (1:ℤ) else 0

structure Model (P : T → I → K) (s : T → ℤ) (u : T → K) (Y : D → I → K) : Prop where
  units : ∀ j, s j = 1 ∨ s j = -1
  identity : ∀ f, Test f →
    (∑ j, s j * contrast f (P j) (u j)) + 2 * (∑ d, f (Y d)) = 0
  caps : ∀ d, Cap (Y d)
  count : Fintype.card D ≤ 6
  budget : ∀ a b, a ≠ b → ∑ d, equalAt (Y d) a b ≤ (gap P a b : ℤ) - 3

lemma tail_cap {e : Pairing I X} {w : Word} (he : w e.fst = w e.snd)
    (h : ∀ c, (univ.filter fun i => w i = c).card ≤ 5) : Cap (tail e w) := by
  intro c
  have hm := h (c + w e.fst)
  rw [← Nat.cast_id (filter _ _).card,← sum_boole,e.sum] at hm
  rw [← Nat.cast_id (filter _ _).card,← sum_boole]
  simp only [tail,sub_eq_iff_eq_add]
  simp only [← he,show ∀ x y : K, (x = y+x) ↔ y = 0 by decide] at hm
  split <;> split at hm <;> omega

lemma counted (v : C → Word) (e : Pairing I X) :
    (e.active v).card + (quiet e v).card = Fintype.card C := by
  rw [Pairing.active,quiet,card_filter_add_card_filter_not,card_univ]

lemma old_budget {e : Pairing I X} {v : C → Word} (he : Nearest e v)
    (hn : (e.active v).card = 9) (hc : Fintype.card C ≤ 15)
    {g : T ≃ ↥(e.active v)} {P : T → I → K}
    (hg : ∀ j, ∃ a b : K, a ≠ 0 ∧ ∀ i, e.column v (g j) i = a * P j i + b)
    (a b : I) (hab : a ≠ b) :
    ∑ d : ↥(quiet e v), equalAt (tail e (v d.val)) a b ≤ (gap P a b : ℤ) - 3 := by
  let F := fun j => if v j (e.rest a) ≠ v j (e.rest b) then (1:ℕ) else 0
  have hd := he (e.rest a) (e.rest b) (e.inj.ne hab)
  rw [gap_sum,← Recovery.split e v,← sum_coe_sort (e.active v),← Equiv.sum_comp g] at hd
  have ha : ∑ j, F (g j).val = gap P a b := by
    rw [gap_sum]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨r,t,hr,h⟩ := hg j
    change (if e.column v (g j) a ≠ e.column v (g j) b then 1 else 0) = _
    simp [h,mul_right_inj' hr]
  have hb : (∑ j ∈ quiet e v, F j) +
      ∑ d : ↥(quiet e v), (if tail e (v d.val) a = tail e (v d.val) b then 1 else 0) =
      (quiet e v).card := by
    rw [sum_coe_sort (quiet e v) (fun j => if tail e (v j) a = tail e (v j) b then 1 else 0),
      ← sum_add_distrib]
    refine Eq.trans (b := ∑ _j ∈ quiet e v, (1:ℕ)) ?_ (by simp)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : v j (e.rest a) = v j (e.rest b) <;> simp [F,tail,hx]
  have hi : (∑ d : ↥(quiet e v), equalAt (tail e (v d.val)) a b) =
      (↑(∑ d : ↥(quiet e v), if tail e (v d.val) a = tail e (v d.val) b then (1:ℕ) else 0) : ℤ) := by
    simp [equalAt]
  rw [hi]
  change (e.active v).card ≤ ∑ j, F (g j).val + ∑ j ∈ quiet e v, F j at hd
  have ht := counted v e
  omega

theorem extract {e : Pairing I X} {v : C → Word} (hv : OddLaw (fun _ => 1) v)
    (he : Nearest e v) (hn : (e.active v).card = 9) (hc : Fintype.card C ≤ 15)
    (hb : boundedColors v) {g : T ≃ ↥(e.active v)} {P : T → I → K}
    (hg : ∀ j, ∃ a b : K, a ≠ 0 ∧ ∀ i, e.column v (g j) i = a * P j i + b) :
    ∃ s u, Model P s u (fun d : ↥(quiet e v) => tail e (v d.val)) := by
  have hm (j : T) : ∃ (s : ℤ) (u : K), (s = 1 ∨ s = -1) ∧
      ∀ f, Test f → trace e f (v (g j).val) = s * contrast f (P j) u := by
    obtain ⟨a,b,ha,h⟩ := hg j
    exact active_trace (mem_filter.mp (g j).property).2 ha h
  choose s u hu hs using hm
  refine ⟨s,u,hu,?_,?_,?_,old_budget he hn hc hg⟩
  · intro f hf
    have htest : OddTest (raised e f) := by
      refine ⟨?_, (hf.raised e).2⟩
      intro p i
      refine Eq.trans ?_ ((hf.raised e).1 p i)
      apply sum_congr rfl
      intro c _
      congr 1
      funext j
      by_cases h : j = i
      · simp [h]
      simp [Function.update,h]
    have hz := hv _ htest
    simp only [one_mul] at hz
    change (∑ j, trace e f (v j)) = 0 at hz
    rw [← Recovery.split e v,← sum_coe_sort (e.active v),← sum_coe_sort (quiet e v),
      ← Equiv.sum_comp g] at hz
    rw [mul_sum]
    refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) hz
    · exact sum_congr rfl fun j _ => (hs j f hf).symm
    exact sum_congr rfl fun d _ => (quiet_trace f (not_ne_iff.mp (mem_filter.mp d.property).2)).symm
  · exact fun d => tail_cap (not_ne_iff.mp (mem_filter.mp d.property).2) (hb d.val)
  rw [Fintype.card_coe]
  have := counted v e
  omega

end ElevenGeom.Phase
end

/-!
# An integer dual certificate for every phase and sign

The diagonal of the active response is bounded below. For each pair of
distinct columns the two cross terms are bounded together. For each possible
inactive word a single upper bound suffices, with additional nonnegative
charges on equal pairs of coordinates.
-/

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Phase
open Anchor Twin Recovery

variable {I T D C : Type} [Fintype I] [DecidableEq I] [Fintype T] [Fintype D] [Fintype C]

def max3 (f : K → ℤ) := max (f 0) (max (f 1) (f 2))

lemma le_max3 (f : K → ℤ) (u : K) : f u ≤ max3 f := by
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) u with rfl|rfl|rfl <;>
    simp [max3]

def min3 (f : K → ℤ) := min (f 0) (min (f 1) (f 2))

lemma min3_le (f : K → ℤ) (u : K) : min3 f ≤ f u := by
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) u with rfl|rfl|rfl <;>
    simp [min3]

abbrev Family (T I : Type) := T → K → (I → K) → ℤ

def load (F : Family T I) (q : I → K) : ℤ :=
  ∑ j, max3 (fun c => |F j c q|)

def price (R : I → I → ℤ) (q : I → K) : ℤ :=
  ∑ i, ∑ k, R i k * equalAt q i k

def budgetCost (P : T → I → K) (R : I → I → ℤ) : ℤ :=
  ∑ i, ∑ k, R i k * ((gap P i k : ℤ) - 3)

def response (P : T → I → K) (F : Family T I) (j : T) (t : K) (k : T) (u : K) :=
  contrast (F j t) (P k) u

def lower (P : T → I → K) (F : Family T I) (j k : T) : ℤ :=
  if j = k then 2 * min3 (fun t => response P F j t j t)
  else -max3 (fun t => max3 (fun u => |response P F j t k u + response P F k u j t|))

structure Certificate (P : T → I → K) (F : Family T I) (R : I → I → ℤ) (U : ℤ) : Prop where
  valid : ∀ j t, Test (F j t)
  costs : ∀ i k, 0 ≤ R i k
  free : ∀ i, R i i = 0
  base : 0 ≤ U
  tail : ∀ q, Cap q → load F q ≤ U + price R q
  strict : 24 * U + 4 * budgetCost P R < ∑ j, ∑ k, lower P F j k

variable {P : T → I → K} {s : T → ℤ} {u : T → K} {Y : D → I → K}
    {F : Family T I} {R : I → I → ℤ} {U : ℤ}

lemma Model.tolls (h : Model P s u Y) (z : Certificate P F R U) :
    ∑ d, price R (Y d) ≤ budgetCost P R := by
  unfold price budgetCost
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  by_cases hik : i = k
  · simp [hik,z.free]
  exact mul_le_mul_of_nonneg_left (h.budget i k hik) (z.costs i k)

lemma Model.pay (h : Model P s u Y) (z : Certificate P F R U) :
    -(∑ j, ∑ d, s j * F j (u j) (Y d)) ≤ 6 * U + budgetCost P R := by
  rw [sum_comm,← sum_neg_distrib]
  refine le_trans (b := ∑ d, (U + price R (Y d))) (sum_le_sum fun d _ => ?_) ?_
  · refine le_trans ?_ (z.tail (Y d) (h.caps d))
    unfold load
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    refine le_trans ?_ (le_max3 _ (u j))
    rcases h.units j with hs|hs
    · simpa [hs] using neg_le_abs (F j (u j) (Y d))
    simpa [hs] using le_abs_self (F j (u j) (Y d))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast h.count) z.base)
    (h.tolls z)

def actual (P : T → I → K) (F : Family T I) (s : T → ℤ) (u : T → K) (j k : T) :=
  s j * s k * response P F j (u j) k (u k)

lemma Model.pair (h : Model P s u Y) (F : Family T I) (j k : T) :
    lower P F j k ≤ actual P F s u j k + actual P F s u k j := by
  unfold lower actual
  by_cases hjk : j = k
  · subst k
    have hs : s j * s j = 1 := by rcases h.units j with hs|hs <;> simp [hs]
    rw [if_pos rfl,hs,one_mul,← two_mul]
    exact mul_le_mul_of_nonneg_left (min3_le _ _) (by decide)
  rw [if_neg hjk]
  have ht := le_max3 (fun t => max3 (fun c =>
    |response P F j t k c + response P F k c j t|)) (u j)
  have hv := le_max3 (fun c =>
    |response P F j (u j) k c + response P F k c j (u j)|) (u k)
  refine le_trans (neg_le_neg (hv.trans ht)) ?_
  rw [mul_comm (s k) (s j),← mul_add]
  generalize response P F j (u j) k (u k) + response P F k (u k) j (u j) = w
  rcases h.units j with hs|hs <;> rcases h.units k with hr|hr <;>
    simp only [hs,hr,one_mul,neg_one_mul,neg_neg] <;>
    first | exact neg_abs_le _ | exact neg_le_neg (le_abs_self _)

lemma Model.active (h : Model P s u Y) (z : Certificate P F R U) :
    (∑ j, ∑ k, actual P F s u j k) + 2 * (∑ j, ∑ d, s j * F j (u j) (Y d)) = 0 := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  have hz := congrArg (s j * ·) (h.identity _ (z.valid j (u j)))
  simp only [actual,response,mul_add,mul_sum,mul_zero] at hz ⊢
  rw [← hz]
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  exact sum_congr rfl fun d _ => by ring

theorem exclude (h : Model P s u Y) (z : Certificate P F R U) : False := by
  have hl := sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => h.pair F j k
  simp only [sum_add_distrib] at hl
  rw [show (∑ j, ∑ k, actual P F s u k j) =
    ∑ j, ∑ k, actual P F s u j k by rw [sum_comm]] at hl
  have hp := h.pay z
  have ha := h.active z
  have hs := z.strict
  omega

theorem impossible {e : Pairing I X} {v : C → Word} (hv : OddLaw (fun _ => 1) v)
    (he : Nearest e v) (hn : (e.active v).card = 9) (hc : Fintype.card C ≤ 15)
    (hb : boundedColors v) {g : T ≃ ↥(e.active v)}
    (hg : ∀ j, ∃ a b : K, a ≠ 0 ∧ ∀ i, e.column v (g j) i = a * P j i + b)
    (z : Certificate P F R U) : False := by
  obtain ⟨s,u,h⟩ := extract hv he hn hc hb hg
  exact exclude h z

end ElevenGeom.Phase
end

/-!
# Nonnegative packed vectors

Each slot uses 32 bits. All pointwise operations have a corresponding read
lemma. The top bit of a slot is reserved for comparison.
-/

namespace ElevenGeom.Phase.Pack

def slot (x i : ℕ) := (x >>> (32*i)) &&& 4294967295

lemma slot_eq (x i : ℕ) : slot x i = (x >>> (32*i)) % 2^32 :=
  Nat.and_two_pow_sub_one_eq_mod (x >>> (32*i)) 32

lemma slot_test (x i j : ℕ) : (slot x i).testBit j =
    (decide (j < 32) && x.testBit (32*i+j)) := by
  rw [slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma slot_zero (i : ℕ) : slot 0 i = 0 := by simp [slot_eq]

lemma slot_bound (x i : ℕ) : slot x i < 4294967296 := by
  rw [slot_eq]
  exact Nat.mod_lt _ (by decide)

lemma slot_div (x i : ℕ) : slot x i = x / 4294967296^i % 4294967296 := by
  rw [slot_eq,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

lemma slot_next (x i : ℕ) : slot x (i+1) = slot (x / 4294967296) i := by
  rw [slot_div,slot_div,Nat.div_div_eq_div_mul,pow_succ']

lemma slot_head (x : ℕ) : slot x 0 = x % 4294967296 := by simp [slot_div]

lemma slot_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot_test,Nat.testBit_and]
  cases decide (j < 32) <;> simp

lemma slot_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot_test,Nat.testBit_or]
  cases decide (j < 32) <;> simp

lemma slot_xor (x y i : ℕ) : slot (x ^^^ y) i = slot x i ^^^ slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot_test,Nat.testBit_xor]
  cases decide (j < 32) <;> simp

lemma slot_right (x i n : ℕ) : slot (x >>> (32*n)) i = slot x (i+n) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot_test,Nat.testBit_shiftRight,show 32*n+(32*i+j)=32*(i+n)+j by omega]

lemma slot_left (x i n : ℕ) : slot (x <<< (32*n)) i =
    if i < n then 0 else slot x (i-n) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [slot_test,Nat.testBit_shiftLeft]
  split
  · rename_i hi
    by_cases hj : j < 32
    · simp [show ¬32*i+j ≥ 32*n by omega]
    simp [hj]
  rename_i hi
  simp [slot_test,show 32*i+j ≥ 32*n by omega,show 32*i+j-32*n=32*(i-n)+j by omega]

lemma slot_add {x y i : ℕ} (h : ∀ j ≤ i, slot x j + slot y j < 4294967296) :
    slot (x+y) i = slot x i + slot y i := by
  induction i generalizing x y with
  | zero =>
      have h0 := h 0 le_rfl
      simp only [slot_head] at h0 ⊢
      rw [Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
      have h0 := h 0 (Nat.zero_le _)
      simp only [slot_head] at h0
      have he : (x+y) / 4294967296 = x/4294967296 + y/4294967296 := by omega
      rw [slot_next,slot_next,slot_next,he]
      exact ih fun j hj => by rw [← slot_next,← slot_next]; exact h _ (by omega)

lemma slot_mul {a x i : ℕ} (h : ∀ j ≤ i, a * slot x j < 4294967296) :
    slot (a*x) i = a * slot x i := by
  induction i generalizing x with
  | zero =>
      have h0 := h 0 le_rfl
      simp only [slot_head] at h0 ⊢
      rw [← Nat.mul_mod_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
      have h0 := h 0 (Nat.zero_le _)
      simp only [slot_head] at h0
      have he : a*x / 4294967296 = a * (x / 4294967296) := by
        have eq : a*x = a * (x % 4294967296) + 4294967296 * (a * (x/4294967296)) := by
          rw [mul_left_comm 4294967296 a,← mul_add,Nat.mod_add_div]
        omega
      rw [slot_next,slot_next,he]
      exact ih fun j hj => by rw [← slot_next]; exact h _ (by omega)

lemma slot_sub {x y i : ℕ} (hl : y ≤ x) (h : ∀ j ≤ i, slot y j ≤ slot x j) :
    slot (x-y) i = slot x i - slot y i := by
  induction i generalizing x y with
  | zero =>
      have h0 := h 0 le_rfl
      simp only [slot_head] at h0 ⊢
      omega
  | succ i ih =>
      have h0 := h 0 (Nat.zero_le _)
      simp only [slot_head] at h0
      have he : (x-y) / 4294967296 = x/4294967296 - y/4294967296 := by omega
      rw [slot_next,slot_next,slot_next,he]
      exact ih (by omega) fun j hj => by rw [← slot_next,← slot_next]; exact h _ (by omega)

def ones (n : ℕ) := ((1 <<< (32*n))-1)/4294967295

lemma ones_eq (n : ℕ) : 4294967295 * ones n + 1 = 2^(32*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.mul_succ,pow_add,show (2:ℕ)^32 = 4294967296 by decide]
      have hx : ones (n+1) = 1+4294967296 * ones n := by
        unfold ones
        rw [Nat.shiftLeft_eq,one_mul,Nat.mul_succ,pow_add,show (2:ℕ)^32 = 4294967296 by decide]
        change _ = 1+4294967296*ones n
        omega
      rw [hx]
      omega

lemma slot_one {n i : ℕ} (h : i < n) : slot (ones n) i = 1 := by
  induction i generalizing n with
  | zero =>
      cases n with
      | zero => omega
      | succ n =>
          have a := ones_eq n
          have b := ones_eq (n+1)
          rw [Nat.mul_succ,pow_add,show (2:ℕ)^32 = 4294967296 by decide] at b
          rw [slot_head]
          omega
  | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
          have a := ones_eq n
          have b := ones_eq (n+1)
          rw [Nat.mul_succ,pow_add,show (2:ℕ)^32 = 4294967296 by decide] at b
          rw [slot_next,show ones (n+1) / 4294967296 = ones n by omega]
          exact ih (by omega)

def len : ℕ := 19683

def flat (a : ℕ) := a * ones len
def top := (1:ℕ) <<< (32*len)
def floorMask := top-1

lemma slot_flat {i a : ℕ} (hi : i < len) (ha : a < 4294967296) : slot (flat a) i = a := by
  unfold flat
  rw [slot_mul,slot_one hi,mul_one]
  intro j hj
  rw [slot_one (show j<len by omega),mul_one]
  exact ha

lemma slot_top {i : ℕ} (hi : i < len) : slot top i = 0 := by
  rw [top,slot_left,if_pos hi]

lemma slot_floor {i : ℕ} (hi : i < len) : slot floorMask i = 4294967295 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [slot_test,floorMask,top,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    show 4294967295 = (2:ℕ)^32-1 by decide,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 32
  · simp [hj,show 32*i+j<32*len by omega]
  simp [hj]

lemma and_full {x : ℕ} (h : x < 4294967296) : x &&& 4294967295 = x := by
  rw [show 4294967295 = (2:ℕ)^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt]
  exact h

lemma slot_cut {i : ℕ} (x : ℕ) (hi : i < len) : slot (x &&& floorMask) i = slot x i := by
  rw [slot_and,slot_floor hi,and_full (slot_bound _ _)]

def Small (x : ℕ) := ∀ i < len, slot x i < 2147483648

def guard (x y : ℕ) :=
  ((x + flat 2147483648 + top - (y &&& floorMask)) >>> 31) &&& ones len

lemma slot_mark (x i : ℕ) : slot (x >>> 31) i &&& 1 = slot x i / 2147483648 := by
  have he : slot (x >>> 31) i % 2 = slot x i / 2147483648 % 2 := by
    have hq : (slot (x >>> 31) i).testBit 0 = (slot x i).testBit 31 := by
      simp only [slot_test,Nat.testBit_shiftRight,add_zero,add_comm 31]
      rfl
    simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,
      show (2:ℕ)^31 = 2147483648 by decide,decide_eq_decide] at hq
    omega
  rw [show 1 = (2:ℕ)^1 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have := slot_bound x i
  norm_num
  omega

lemma slot_guard {x y i : ℕ} (hx : Small x) (hy : Small y) (hi : i < len) :
    slot (guard x y) i = if slot y i ≤ slot x i then 1 else 0 := by
  have hg (j) (hj : j < len) :
      slot (x + flat 2147483648) j = slot x j + 2147483648 := by
    rw [slot_add,slot_flat hj (by decide)]
    intro k hk
    rw [slot_flat (by omega) (by decide)]
    have := hx k (by omega)
    omega
  have ht (j) (hj : j < len) :
      slot (x + flat 2147483648 + top) j = slot x j + 2147483648 := by
    rw [slot_add,slot_top hj,hg j hj,add_zero]
    intro k hk
    rw [slot_top (by omega),add_zero]
    exact slot_bound _ _
  have hb : y &&& floorMask ≤ x + flat 2147483648 + top := by
    refine le_trans Nat.and_le_right ?_
    unfold floorMask
    omega
  have hp : ∀ j ≤ i, slot (y &&& floorMask) j ≤ slot (x + flat 2147483648 + top) j := by
    intro j hj
    rw [slot_cut _ (by omega),ht _ (by omega)]
    have := hy j (by omega)
    omega
  rw [guard,slot_and,slot_one hi,slot_mark,slot_sub hb hp,slot_cut _ hi,ht _ hi]
  have := hx i hi
  split <;> omega

def expand (h : ℕ) := 2147483647 * h

lemma slot_expand {h i : ℕ} (hh : ∀ j < len, slot h j ≤ 1) (hi : i < len) :
    slot (expand h) i = 2147483647 * slot h i := by
  apply slot_mul
  intro j hj
  have := hh j (by omega)
  omega

lemma use_mask {x y : ℕ} (hx : x < 2147483648) (hy : y < 2147483648) :
    y ^^^ ((x ^^^ y) &&& 2147483647) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,show 2147483647 =
    (2:ℕ)^31-1 by decide,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 31
  · simp [hj]
    cases x.testBit j <;> cases y.testBit j <;> decide
  have hpow : 2147483648 ≤ 2^j := Nat.pow_le_pow_right (n:=2) (by decide) (show 31 ≤ j by omega)
  simp [hj,Nat.testBit_lt_two_pow (hx.trans_le hpow),Nat.testBit_lt_two_pow (hy.trans_le hpow)]

def peak (x y : ℕ) := y ^^^ ((x ^^^ y) &&& expand (guard x y))

lemma slot_peak {x y i : ℕ} (hx : Small x) (hy : Small y) (hi : i < len) :
    slot (peak x y) i = max (slot x i) (slot y i) := by
  have hh : ∀ j < len, slot (guard x y) j ≤ 1 := by
    intro j hj
    rw [slot_guard hx hy hj]
    split <;> omega
  rw [peak,slot_xor,slot_and,slot_xor,slot_expand hh hi,slot_guard hx hy hi]
  split
  · rename_i h
    rw [mul_one,use_mask (hx i hi) (hy i hi),max_eq_left h]
  rename_i h
  simp [max_eq_right (le_of_not_ge h)]

lemma Small.peak {x y : ℕ} (hx : Small x) (hy : Small y) : Small (peak x y) := by
  intro i hi
  rw [slot_peak hx hy hi]
  exact max_lt (hx i hi) (hy i hi)

end ElevenGeom.Phase.Pack

open Finset
namespace ElevenGeom.Phase.Pack

abbrev N := Fin 9
abbrev Q := N → K

def edge (n : ℕ) := (1 <<< (32*n))-1

lemma slot_edge (i n : ℕ) : slot (edge n) i = if i < n then 4294967295 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [slot_test,edge,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  split
  · rename_i hi
    rw [show 4294967295 = (2:ℕ)^32-1 by decide,Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 32
    · simp [hj,show 32*i+j<32*n by omega]
    simp [hj]
  simp [show ¬32*i+j<32*n by omega]

def tile (n a b c : ℕ) :=
  (a &&& edge n) ||| ((b &&& edge n) <<< (32*n)) ||| (c <<< (32*(n+n)))

lemma slot_tile {n j : ℕ} (a b c : ℕ) (hj : j < n) (t : K) :
    slot (tile n a b c) (j+n*t.val) =
      if t = 0 then slot a j else if t = 1 then slot b j else slot c j := by
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) t with rfl|rfl|rfl
  · simp [tile,slot_or,slot_and,slot_left,slot_edge,hj,show j<n+n by omega,and_full (slot_bound _ _)]
  · simp [tile,slot_or,slot_and,slot_left,slot_edge,hj,show j+n<n+n by omega,
      show (1:K).val=1 by decide,and_full (slot_bound _ _)]
  simp [tile,slot_or,slot_and,slot_left,slot_edge,hj,show (2:K).val=2 by decide,
    show ¬(j+n*2<n) by omega,show ¬(j+n*2<n+n) by omega,
    show j+n*2-n = j+n by omega,show j+n*2-(n+n)=j by omega,show (2:K) ≠ 0 by decide,
    show (2:K) ≠ 1 by decide]

def atD (q : Q) (i : ℕ) : K := if h : i < 9 then q ⟨i,h⟩ else 0

lemma atD_fin (q : Q) (i : N) : atD q i.val = q i := by simp [atD]

def loc (q : Q) : ℕ → ℕ
  | 0 => 0
  | n+1 => loc q n + 3^n * (atD q n).val

def pos (q : Q) := loc q 9

lemma loc_lt (q : Q) (n : ℕ) : loc q n < 3^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
      have ht := Nat.mul_le_mul_left (3^n) (show (atD q n).val ≤ 2 from
        Nat.le_of_lt_succ (ZMod.val_lt _))
      rw [loc,pow_succ]
      omega

lemma pos_lt (q : Q) : pos q < len := loc_lt q 9

def axis (i : ℕ) (t : K) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let pick := fun c : K => if i = n then
      (if c = t then ones (3^n) else 0) else axis i t n
    tile (3^n) (pick 0) (pick 1) (pick 2)

lemma axis_at {i n : ℕ} (q : Q) (t : K) (hi : i<n) :
    slot (axis i t n) (loc q n) = if atD q i = t then 1 else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [loc,axis,slot_tile _ _ _ (loc_lt q n)]
      by_cases he : i = n
      · subst i
        have hu (d : K) :
            slot (if d = t then ones (3^n) else 0) (loc q n) = if d = t then 1 else 0 := by
          split
          · exact slot_one (loc_lt q n)
          exact slot_zero _
        simp only [if_true,hu]
        rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) (atD q n) with ht|ht|ht <;>
          simp only [ht,ite_true,ite_false,show (1:K) ≠ 0 by decide,show (2:K) ≠ 0 by decide,
            show (2:K) ≠ 1 by decide]
      simp only [if_neg he,ite_self,ih (by omega)]

def flag (i : N) (c : K) := axis i.val c 9

lemma slot_flag (q : Q) (i : N) (c : K) :
    slot (flag i c) (pos q) = if q i = c then 1 else 0 := by
  rw [flag,pos,axis_at _ _ i.isLt,atD_fin]

theorem covers {n : ℕ} (h : n < len) : ∃ q : Q, pos q = n := by
  let f : Q → Fin len := fun q => ⟨pos q,pos_lt q⟩
  have hi : Function.Injective f := by
    intro q r hr
    have hp : pos q = pos r := congrArg Fin.val hr
    funext i
    have he := slot_flag q i (q i)
    rw [hp,slot_flag,if_pos rfl] at he
    split at he
    · exact (by assumption : r i = q i).symm
    omega
  have hc : Fintype.card Q = Fintype.card (Fin len) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rfl
  obtain ⟨q,hq⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩).2 ⟨n,h⟩
  exact ⟨q,congrArg Fin.val hq⟩

lemma loc_sum (q : Q) (n : ℕ) :
    loc q n = ∑ j ∈ range n, 3^j * (atD q j).val := by
  induction n with
  | zero => simp [loc]
  | succ n ih => rw [loc,ih,sum_range_succ]

lemma pos_sum (q : Q) : pos q = ∑ j : N, 3^j.val * (q j).val := by
  rw [pos,loc_sum,← Fin.sum_univ_eq_sum_range]
  simp only [atD_fin]

def stride (i : N) := 3^i.val

lemma pos_step (q : Q) (i : N) (c : K) :
    pos (Function.update q i c) = pos (Function.update q i 0) + stride i * c.val := by
  rw [pos_sum,pos_sum,← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase univ (fun j : N => 3^j.val * (Function.update q i 0 j).val) (mem_univ i)]
  simp only [Function.update_self,ZMod.val_zero,mul_zero,zero_add,stride]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1,
    Function.update_of_ne (mem_erase.mp hj).1]

lemma pos_here (q : Q) (i : N) :
    pos q = pos (Function.update q i 0) + stride i * (q i).val := by
  simpa using pos_step q i (q i)

def colorMask (i : N) (c : K) := 4294967295 * flag i c

lemma slot_color (q : Q) (i : N) (c : K) :
    slot (colorMask i c) (pos q) = if q i = c then 4294967295 else 0 := by
  rw [colorMask,slot_mul,slot_flag]
  · split <;> simp
  intro j hj
  obtain ⟨p,rfl⟩ := covers (hj.trans_lt (pos_lt q))
  rw [slot_flag]
  split <;> decide

lemma retain (x : ℕ) (q : Q) (i : N) (c : K) :
    slot (x &&& colorMask i c) (pos q) = if q i = c then slot x (pos q) else 0 := by
  rw [slot_and,slot_color]
  split
  · exact and_full (slot_bound _ _)
  exact Nat.and_zero _

def turn (x : ℕ) (i : N) :=
  (x &&& colorMask i 0) ||| ((x >>> (32 * stride i)) &&& colorMask i 1) |||
    ((x <<< (32 * stride i)) &&& colorMask i 2)

lemma turn_read (x : ℕ) (q : Q) (i : N) :
    slot (turn x i) (pos q) = slot x (pos (Function.update q i (-(q i)))) := by
  have h := pos_here q i
  rw [turn,slot_or,slot_or,retain,retain,retain,pos_step]
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) (q i) with he|he|he
  · simp [he,show (0:K) ≠ 2 by decide] at h ⊢
    exact congrArg (slot x) h
  · rw [slot_right]
    simp only [he,show (1:K).val=1 by decide,show (-(1:K)).val=2 by decide] at h ⊢
    simp only [if_neg (show (1:K) ≠ 0 by decide),if_pos rfl,ite_true,if_neg (show (1:K) ≠ 2 by decide),
      Nat.zero_or,Nat.or_zero]
    congr 1
    omega
  rw [slot_left]
  simp only [he,show (2:K).val=2 by decide,show (-(2:K)).val=1 by decide] at h ⊢
  simp only [if_neg (show (2:K) ≠ 0 by decide),if_pos rfl,ite_true,if_neg (show (2:K) ≠ 1 by decide),
    if_neg (show ¬pos q < stride i by omega),Nat.zero_or,Nat.or_zero]
  congr 1
  omega

def reflect (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => if h : n < 9 then turn (reflect x n) ⟨n,h⟩ else 0

def reflected (q : Q) (n : ℕ) : Q := fun j => if j.val < n then -q j else q j

lemma reflect_read (x : ℕ) (q : Q) (n : ℕ) (hn : n≤9) :
    slot (reflect x n) (pos q) = slot x (pos (reflected q n)) := by
  induction n generalizing q with
  | zero =>
      have : reflected q 0 = q := by funext i; simp [reflected]
      rw [reflect,this]
  | succ n ih =>
      have h : n < 9 := hn
      rw [reflect,dif_pos h,turn_read,ih _ (by omega)]
      congr 2
      funext j
      by_cases hj : j = ⟨n,h⟩
      · subst j
        simp [reflected]
      have hj' : j.val ≠ n := fun he => hj (Fin.ext he)
      simp only [reflected,Function.update_of_ne hj]
      split <;> split <;> first | rfl | omega

def mirror (x : ℕ) := reflect x 9

lemma mirror_read (x : ℕ) (q : Q) : slot (mirror x) (pos q) = slot x (pos (-q)) := by
  rw [mirror,reflect_read x q _ le_rfl]
  have hq : reflected q 9 = -q := by
    funext i
    simp [reflected,i.isLt]
  rw [hq]

def indices : List N := [0,1,2,3,4,5,6,7,8]

lemma mem_indices (i : N) : i ∈ indices := by
  exact (show ∀ j : N, j ∈ indices by decide) i

def all9 (f : N → Bool) := indices.all f

lemma all9_true {f : N → Bool} (h : all9 f = true) (i : N) : f i = true :=
  List.all_eq_true.mp h i (mem_indices i)

def total (f : N → ℕ) := (indices.map f).sum

lemma total_eq (f : N → ℕ) : total f = ∑ i, f i := by
  rw [total,← List.sum_toFinset _ (show indices.Nodup by decide),
    show indices.toFinset = univ by decide]

lemma slot_total {f : N → ℕ} {i : ℕ}
    (h : ∀ k ≤ i, ∑ j, slot (f j) k < 4294967296) :
    slot (total f) i = ∑ j, slot (f j) i := by
  simp only [← total_eq,total] at h ⊢
  generalize indices = xs at *
  induction xs generalizing i with
  | nil => simp [slot_zero]
  | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons] at h ⊢
      have ht (k) (hk : k ≤ i) : slot (xs.map f).sum k =
          (xs.map (fun j => slot (f j) k)).sum := by
        apply ih
        intro l hl
        have := h l (by omega)
        omega
      rw [slot_add,ht i le_rfl]
      intro k hk
      rw [ht k hk]
      exact h k hk

end ElevenGeom.Phase.Pack

/-!
# Checking integer tests in all slots

The tests can be generated by any method. Their oddness and zero sums are
verified directly on the packed vectors, without trusting their construction.
-/

open Finset
namespace ElevenGeom.Phase.Pack

def trim (x : ℕ) := x &&& flat 67108863

def weight (x : ℕ) (q : Q) := (slot (trim x) (pos q) : ℤ) - 33554432

lemma trim_bound (x : ℕ) {i : ℕ} (hi : i < len) : slot (trim x) i ≤ 67108863 := by
  rw [trim,slot_and,slot_flat hi (by decide)]
  exact Nat.and_le_right

lemma trim_small (x : ℕ) : Small (trim x) := fun _ hi => lt_of_le_of_lt
  (trim_bound x hi) (by decide)

lemma mirror_small (x : ℕ) : Small (mirror (trim x)) := by
  intro i hi
  obtain ⟨q,rfl⟩ := covers hi
  rw [mirror_read]
  exact trim_small x _ (pos_lt _)

def stripe (x : ℕ) (i : N) :=
  (x + (x >>> (32*stride i)) + (x >>> (32*(stride i*2)))) &&& colorMask i 0

def audit (x : ℕ) : Bool :=
  (trim x + mirror (trim x) == flat 67108864) &&
    all9 (fun i => stripe (trim x) i == (flat 100663296 &&& colorMask i 0))

lemma stripe_read (x : ℕ) (q : Q) (i : N) :
    slot (stripe (trim x) i) (pos (Function.update q i 0)) =
      slot (trim x) (pos (Function.update q i 0)) +
      slot (trim x) (pos (Function.update q i 1)) +
      slot (trim x) (pos (Function.update q i 2)) := by
  have hl := pos_lt (Function.update q i 2)
  rw [pos_step,show (2:K).val=2 by decide] at hl
  have ha (j : ℕ) (hj : j ≤ pos (Function.update q i 0)) :
      slot (trim x + (trim x >>> (32*stride i))) j =
      slot (trim x) j + slot (trim x) (j+stride i) := by
    rw [slot_add,slot_right]
    intro k hk
    rw [slot_right]
    have := trim_bound x (i:=k) (by omega)
    have := trim_bound x (i:=k+stride i) (by omega)
    omega
  rw [stripe,retain,Function.update_self,if_pos rfl,slot_add,ha _ le_rfl,slot_right]
  · rw [pos_step q i 1,pos_step q i 2,show (2:K).val=2 by decide,
      show (1:K).val=1 by decide,mul_one]
  intro j hj
  rw [ha j hj,slot_right]
  have := trim_bound x (i:=j) (by omega)
  have := trim_bound x (i:=j+stride i) (by omega)
  have := trim_bound x (i:=j+stride i*2) (by omega)
  omega

lemma audit_valid {x : ℕ} (h : audit x = true) : Test (weight x) := by
  simp only [audit,Bool.and_eq_true] at h
  rcases h with ⟨hn,hb⟩
  constructor
  · intro q i
    have ht := congrArg (fun w => slot w (pos (Function.update q i 0)))
      (beq_iff_eq.mp (all9_true hb i))

    rw [stripe_read,retain,Function.update_self,if_pos rfl,slot_flat (pos_lt _) (by decide)] at ht
    rw [Anchor.sum3]
    unfold weight
    omega
  intro q
  have ht := congrArg (fun w => slot w (pos q)) (beq_iff_eq.mp hn)

  have hw (j : ℕ) (hj : j ≤ pos q) :
      slot (trim x) j + slot (mirror (trim x)) j < 4294967296 := by
    have := trim_small x j (hj.trans_lt (pos_lt q))
    have := mirror_small x j (hj.trans_lt (pos_lt q))
    omega
  rw [slot_add hw,mirror_read,slot_flat (pos_lt _) (by decide)] at ht
  unfold weight
  omega

def amplitude (x : ℕ) := peak (trim x) (mirror (trim x))

lemma amplitude_small (x : ℕ) : Small (amplitude x) :=
  (trim_small x).peak (mirror_small x)

lemma amplitude_read {x : ℕ} (h : audit x = true) (q : Q) :
    (slot (amplitude x) (pos q) : ℤ) = 33554432 + |weight x q| := by
  have hh := (audit_valid h).2 q
  rw [amplitude,slot_peak (trim_small x) (mirror_small x) (pos_lt q),mirror_read]
  unfold weight at *
  rw [abs_eq_max_neg]
  omega

def triAmp (v : K → ℕ) := peak (amplitude (v 0)) (peak (amplitude (v 1)) (amplitude (v 2)))

lemma triAmp_read {v : K → ℕ} (h : ∀ c, audit (v c) = true) (q : Q) :
    (slot (triAmp v) (pos q) : ℤ) = 33554432 + max3 (fun c => |weight (v c) q|) := by
  rw [triAmp,slot_peak (amplitude_small _) ((amplitude_small _).peak (amplitude_small _))
    (pos_lt q),slot_peak (amplitude_small _) (amplitude_small _) (pos_lt q)]
  simp only [Nat.cast_max,amplitude_read (h _),max3]
  omega

lemma triAmp_bound (v : K → ℕ) {i : ℕ} (hi : i < len) : slot (triAmp v) i ≤ 67108863 := by
  obtain ⟨q,rfl⟩ := covers hi
  have hx (x : ℕ) : slot (amplitude x) (pos q) ≤ 67108863 := by
    rw [amplitude,slot_peak (trim_small x) (mirror_small x) hi,mirror_read]
    exact max_le (trim_bound x hi) (trim_bound x (pos_lt _))
  rw [triAmp,slot_peak (amplitude_small _) ((amplitude_small _).peak (amplitude_small _)) hi,
    slot_peak (amplitude_small _) (amplitude_small _) hi]
  exact max_le (hx _) (max_le (hx _) (hx _))

end ElevenGeom.Phase.Pack

open Finset
namespace ElevenGeom.Phase.Pack

abbrev Rows := N → K → ℕ

def tests (w : Rows) : Family N N := fun j c => weight (w j c)

def charge (w : Rows) := total (fun j => triAmp (w j))

def allTests (w : Rows) :=
  all9 (fun j => audit (w j 0) && audit (w j 1) && audit (w j 2))

lemma allTests_apply {w : Rows} (h : allTests w = true) (j : N) (c : K) :
    audit (w j c) = true := by
  have ht := all9_true h j
  simp only [Bool.and_eq_true] at ht
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) c with rfl|rfl|rfl
  · exact ht.1.1
  · exact ht.1.2
  exact ht.2

lemma sum_bound {f : N → ℕ} {b : ℕ} (h : ∀ i, f i ≤ b) : ∑ i, f i ≤ 9*b := by
  exact le_trans (sum_le_sum (fun i _ => h i)) (by simp [N])

lemma slot_bounded {f : N → ℕ} {b i : ℕ} (hi : i < len)
    (h : ∀ j k, k < len → slot (f j) k ≤ b) (hb : 9*b < 4294967296) :
    slot (total f) i = ∑ j, slot (f j) i := by
  apply slot_total
  exact fun k hk => lt_of_le_of_lt (sum_bound fun j => h j k (hk.trans_lt hi)) hb

lemma total_bounded {f : N → ℕ} {b i : ℕ} (hi : i < len)
    (h : ∀ j k, k < len → slot (f j) k ≤ b) (hb : 9*b < 4294967296) :
    slot (total f) i ≤ 9*b := by
  rw [slot_bounded hi h hb]
  exact sum_bound fun j => h j _ hi

lemma charge_small (w : Rows) : Small (charge w) := by
  intro i hi
  exact lt_of_le_of_lt (total_bounded hi
    (fun j _ hj => triAmp_bound (w j) hj) (by decide)) (by decide)

lemma charge_read {w : Rows} (h : allTests w = true) (q : Q) :
    (slot (charge w) (pos q) : ℤ) = 301989888 + load (tests w) q := by
  rw [charge,slot_bounded (pos_lt q) (fun j _ hj => triAmp_bound (w j) hj) (by decide),
    Nat.cast_sum]
  simp only [triAmp_read (allTests_apply h _),sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,N,nsmul_eq_mul,load,tests]
  norm_num

def tally (c : K) := total (fun i => flag i c)

lemma flag_bound (i : N) (c : K) (j : ℕ) (hj : j < len) : slot (flag i c) j ≤ 1 := by
  obtain ⟨q,rfl⟩ := covers hj
  rw [slot_flag]
  split <;> decide

lemma tally_small (c : K) : Small (tally c) := by
  intro i hi
  exact lt_of_le_of_lt (total_bounded hi (fun j => flag_bound j c) (by decide)) (by decide)

lemma tally_read (q : Q) (c : K) :
    slot (tally c) (pos q) = (univ.filter fun i => q i = c).card := by
  rw [tally,slot_bounded (pos_lt q) (fun j => flag_bound j c) (by decide)]
  simp only [slot_flag,sum_boole,Nat.cast_id]

lemma flat_small {b : ℕ} (h : b < 2147483648) : Small (flat b) := by
  intro i hi
  rw [slot_flat hi (by omega)]
  exact h

def allowed :=
  guard (flat 3) (tally 0) &&& guard (flat 5) (tally 1) &&& guard (flat 5) (tally 2)

lemma allowed_read {q : Q} (h : Cap q) : slot allowed (pos q) = 1 := by
  have he (c : K) (b : ℕ) (hb : b < 2147483648)
      (hc : (univ.filter fun i => q i = c).card ≤ b) :
      slot (guard (flat b) (tally c)) (pos q) = 1 := by
    rw [slot_guard (flat_small hb) (tally_small c) (pos_lt q),slot_flat (pos_lt q) (by omega),
      tally_read,if_pos hc]
  rw [allowed,slot_and,slot_and,he 0 3 (by decide) (h 0),he 1 5 (by decide) (h 1),
    he 2 5 (by decide) (h 2)]
  rfl

def same (i j : N) :=
  (flag i 0 &&& flag j 0) ||| (flag i 1 &&& flag j 1) ||| (flag i 2 &&& flag j 2)

lemma same_read (q : Q) (i j : N) :
    slot (same i j) (pos q) = if q i = q j then 1 else 0 := by
  simp only [same,slot_or,slot_and,slot_flag]
  generalize q i = a
  generalize q j = b
  revert a b
  decide

def rate (z : ℕ) (i j : N) :=
  if i.val < j.val then (z >>> (18 * (i.val*(17-i.val)/2 + j.val-i.val-1))) % 262144
  else 0

def rates (z : ℕ) (i j : N) := (rate z i j : ℤ)

def lien (z : ℕ) (i j : N) := rate z i j * same i j

lemma rate_bound (z : ℕ) (i j : N) : rate z i j ≤ 262143 := by
  unfold rate
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  decide

lemma lien_read (z : ℕ) (i j : N) (q : Q) :
    slot (lien z i j) (pos q) = rate z i j * (if q i = q j then 1 else 0) := by
  rw [lien,slot_mul,same_read]
  intro k hk
  obtain ⟨p,rfl⟩ := covers (hk.trans_lt (pos_lt q))
  rw [same_read]
  have := rate_bound z i j
  split <;> simp <;> omega

lemma lien_bound (z : ℕ) (i j : N) (k : ℕ) (hk : k < len) :
    slot (lien z i j) k ≤ 262143 := by
  obtain ⟨q,rfl⟩ := covers hk
  rw [lien_read]
  split
  · rw [mul_one]; exact rate_bound _ _ _
  simp

def bill (z : ℕ) (i : N) := total (lien z i)

def fees (z : ℕ) := total (bill z)

lemma bill_bound (z : ℕ) (i : N) (k : ℕ) (hk : k < len) :
    slot (bill z i) k ≤ 9*262143 :=
  total_bounded hk (lien_bound z i) (by decide)

lemma fees_bound (z : ℕ) (k : ℕ) (hk : k < len) :
    slot (fees z) k ≤ 9*(9*262143) :=
  total_bounded hk (bill_bound z) (by decide)

lemma fees_read (z : ℕ) (q : Q) :
    (slot (fees z) (pos q) : ℤ) = price (rates z) q := by
  rw [fees,slot_bounded (pos_lt q) (bill_bound z) (by decide),Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [bill,slot_bounded (pos_lt q) (lien_bound z i) (by decide),Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [lien_read,equalAt,rates]

def ceiling (u : ℕ) := u % 134217728

def cover (z u : ℕ) := flat (301989888 + ceiling u) + fees z

lemma ceiling_bound (u : ℕ) : ceiling u < 134217728 :=
  Nat.mod_lt _ (by decide)

lemma cover_slot (z u : ℕ) {k : ℕ} (hk : k < len) :
    slot (cover z u) k = 301989888 + ceiling u + slot (fees z) k := by
  have := ceiling_bound u
  rw [cover,slot_add,slot_flat hk (by omega)]
  intro j hj
  rw [slot_flat (hj.trans_lt hk) (by omega)]
  have := fees_bound z j (hj.trans_lt hk)
  omega

lemma cover_small (z u : ℕ) : Small (cover z u) := by
  intro k hk
  rw [cover_slot z u hk]
  have := ceiling_bound u
  have := fees_bound z k hk
  omega

def payCheck (w : Rows) (z u : ℕ) :=
  (guard (cover z u) (charge w) &&& allowed) == allowed

lemma pay_sound {w : Rows} {z u : ℕ} (h : allTests w = true) (hp : payCheck w z u = true)
    (q : Q) (hq : Cap q) :
    load (tests w) q ≤ (ceiling u : ℤ) + price (rates z) q := by
  have hx := congrArg (fun x => slot x (pos q)) (beq_iff_eq.mp hp)
  rw [slot_and,allowed_read hq,slot_guard (cover_small z u) (charge_small w) (pos_lt q)] at hx
  split at hx
  · rename_i he
    rw [cover_slot _ _ (pos_lt _)] at he
    have hq := charge_read h q
    have hv := fees_read z q
    omega
  contradiction

end ElevenGeom.Phase.Pack

open Finset
namespace ElevenGeom.Phase.Pack

abbrev Chart := N → Q

def sumI (f : N → ℤ) := (indices.map f).sum

lemma sumI_eq (f : N → ℤ) : sumI f = ∑ i, f i := by
  rw [sumI,← List.sum_toFinset _ (show indices.Nodup by decide),
    show indices.toFinset = univ by decide]

def hit (x : ℕ) (q : Q) (t : K) : ℤ :=
  let f := fun c : K => weight x (shifted q c)
  2 * f t - (f 0 + f 1 + f 2)

lemma hit_eq (x : ℕ) (q : Q) (t : K) : hit x q t = contrast (weight x) q t := by
  rw [contrast,Anchor.sum3,hit]
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 by decide) t with rfl|rfl|rfl <;>
    simp only [if_true,ite_true,if_neg (show (0:K) ≠ 1 by decide),
      if_neg (show (0:K) ≠ 2 by decide),if_neg (show (1:K) ≠ 0 by decide),
      if_neg (show (1:K) ≠ 2 by decide),if_neg (show (2:K) ≠ 0 by decide),
      if_neg (show (2:K) ≠ 1 by decide),one_mul,neg_one_mul] <;> ring

def lowerI (P : Chart) (w : Rows) (i j : N) : ℤ :=
  if i = j then 2 * min3 (fun c => hit (w i c) (P i) c) else
    -max3 (fun t => max3 (fun u => |hit (w i t) (P j) u + hit (w j u) (P i) t|))

lemma lowerI_eq (P : Chart) (w : Rows) (i j : N) : lowerI P w i j = lower P (tests w) i j := by
  unfold lowerI lower
  split <;> simp [hit_eq,response,tests]

def distance (P : Chart) (i j : N) := total (fun k => if P k i = P k j then 0 else 1)

lemma distance_eq (P : Chart) (i j : N) : distance P i j = gap P i j := by
  rw [distance,total_eq,gap_sum]
  exact sum_congr rfl fun k _ => by by_cases h : P k i = P k j <;> simp [h]

def tax (P : Chart) (z : ℕ) (i j : N) :=
  if rate z i j = 0 then (0:ℤ) else rates z i j * ((distance P i j : ℤ)-3)

lemma tax_eq (P : Chart) (z : ℕ) (i j : N) :
    tax P z i j = rates z i j * ((gap P i j : ℤ)-3) := by
  unfold tax
  split
  · rename_i h
    simp [rates,h]
  rw [distance_eq]

def strictCheck (P : Chart) (w : Rows) (z u : ℕ) :=
  decide (24 * (ceiling u : ℤ) + 4 * sumI (fun i => sumI (tax P z i)) <
    sumI (fun i => sumI (lowerI P w i)))

def check (P : Chart) (w : Rows) (z u : ℕ) :=
  allTests w && payCheck w z u && strictCheck P w z u

lemma check_sound {P : Chart} {w : Rows} {z u : ℕ} (h : check P w z u = true) :
    Certificate P (tests w) (rates z) (ceiling u) := by
  simp only [check,Bool.and_eq_true] at h
  rcases h with ⟨⟨ha,hp⟩,hs⟩
  refine ⟨fun j t => audit_valid (allTests_apply ha j t),
    fun i j => Int.natCast_nonneg _,fun i => ?_,Int.natCast_nonneg _,pay_sound ha hp,?_⟩
  · simp [rates,rate]
  simp only [strictCheck,decide_eq_true_eq,sumI_eq,tax_eq,lowerI_eq] at hs
  exact hs

end ElevenGeom.Phase.Pack

/-!
# Constructing candidate packets

Correctness of this numerical procedure is not a hypothesis of the proof.
The checker reads the entire output of the procedure.
-/

namespace ElevenGeom.Phase.Pack

def force {A : Type} (x : ℕ) (f : ℕ → A) : A := Nat.casesOn (x+1) (f 0) f

def trit (z i : ℕ) := (z >>> (2*i)) % 4

def invCode (z : ℕ) := ((z &&& 0x15555) <<< 1) ||| ((z &&& 0x2aaaa) >>> 1)

def combine (a b c n : ℕ) := a + ((b + (c <<< n)) <<< n)

def atom (z : ℕ) : ℕ → ℕ
  | 0 => 2
  | n+1 =>
    let x := atom z n
    let a := 2*x
    let b := (3*2^n)*ones (3^n)-x
    let bits := 32*3^n
    if trit z n = 0 then combine a b b bits
    else if trit z n = 1 then combine b a b bits
    else combine b b a bits

def kernel (z : ℕ) := flat 1024 + atom z 9 - atom (invCode z) 9

def seed (d i : ℕ) := force ((d >>> (18*i)) % 262144) kernel

def chunk (w i : ℕ) := (w >>> (12*i)) % 4096

def weighted (a b : ℕ) :=
  if b = 0 then 0 else (b >>> 1) * (if b % 2=1 then flat 2048-a else a)

def vector (d w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => vector d w n + weighted (seed d n) (chunk w n)

def mass (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mass w n + (chunk w n >>> 1)

def row (n d w : ℕ) := vector d w n + flat (33554432-1024*mass w n)

def matrix (n d w : ℕ) (j : N) (t : K) :=
  force ((w >>> (12*n*(3*j.val+t.val))) % (1 <<< (12*n))) (row n d)

def probe (k n d w z u : ℕ) :=
  check (Inventory.raw 9 (Inventory.fetch 9 k)) (matrix n d w) z u

end ElevenGeom.Phase.Pack

/-!
# Fixed-point reconstruction of the integer tests

Only the short corrections need to be stored. Approximate multiplication by
the inverse of the active Gram matrix supplies the remaining coefficients.
This calculation constructs candidates. Its accuracy is immaterial to
soundness because every resulting test is checked independently.
-/

namespace ElevenGeom.Phase.Pack.Coef

def rowMask : ℕ := (1 <<< 1404) - 1
def unit : ℕ := rowMask / ((1 <<< 52) - 1)
def fill (n : ℕ) := unit * n

def labels (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => labels d n + (((d >>> (18*n)) % 262144) <<< (52*n))

def hamming (x y : ℕ) :=
  let v := x ^^^ fill y
  let a := (v ||| (v >>> 1)) &&& fill 0x15555
  let b := (a + (a >>> 2)) &&& fill 0x33333
  let c := (b + (b >>> 4)) &&& fill 0x70707
  let d := (c + (c >>> 8)) &&& fill 0xf000f
  (d + (d >>> 16)) &&& fill 15

def mark (d i : ℕ) := ((d >>> i) &&& unit) * 1023

def halfStep (x d i : ℕ) :=
  x ^^^ ((x ^^^ (x >>> (1 <<< i))) &&& mark d i)

def factors (x y : ℕ) :=
  let d := hamming x y
  let a := halfStep (halfStep (halfStep (halfStep (fill 512) d 0) d 1) d 2) d 3
  fill 1024 + a - 2 * (a &&& mark d 0)

def gram (x y : ℕ) :=
  fill 1024 + factors x y - factors x (invCode y)

def basis (d j : ℕ) :=
  force ((d >>> (18*j)) % 262144) (gram (labels d 27))

abbrev Rows27 := ℕ → ℕ

def stack (p : Rows27) : ℕ → ℕ
  | 0 => 0
  | n+1 => (stack p n <<< 1664) + p n

def spread := ((1:ℕ) <<< (1612*27)) - 1
def scale := spread / ((1 <<< 1612) - 1)
def strided := (((1:ℕ) <<< (1664*27)) - 1) / ((1 <<< 1664) - 1)
def selectAll := strided * ((1 <<< 52) - 1)

def conv (x a : ℕ) :=
  ((((x * scale) &&& selectAll) * a) >>> (1664*26)) &&& rowMask

def rowSum (x : ℕ) := ((x * unit) >>> (52*26)) % (1 <<< 52)

def shift (a : ℕ) :=
  fill (54*4194304*4194304 + 4194304*262144 + 131072) - 4194304 * conv unit a

def times (x a : ℕ) :=
  ((conv x a + shift a - fill (4194304 * (rowSum x + 27*4194304))) >>> 18) &&& fill 0xffffff

def delta (d : ℕ) : ℕ → Rows27
  | 0 => fun i => fill (4194304+368*1024) + (262144 <<< (52*i)) - 368*basis d i
  | n+1 => fun i => times (delta d n i) (stack (delta d n) 27)

def start (p i : ℕ) :=
  fill 4194304 + ((1024 <<< p) <<< (52*i)) -
    (((512 <<< p) * (1 + (1 <<< 52) + (1 <<< 104))) <<< (156*(i/3)))

def adjust (a b y : ℕ) :=
  if b = 0 then a else
    let t := b >>> 1
    if b % 2 = 1 then a + t*y - fill (1024*t)
    else a + fill (1024*t) - t*y

def initial (d p bits w i : ℕ) : ℕ → ℕ
  | 0 => start p i
  | m+1 => adjust (initial d p bits w i m) ((w >>> (bits*m)) % (1 <<< bits))
    (basis d (27+m))

def accumulate (d a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 =>
    let x := accumulate d a n
    x + times x (stack (delta d n) 27) - fill 4194304

def signed (x : ℕ) :=
  if x < 5888 then (5888-x)*2+1 else (x-5888)*2

def coefficient (a bits w j : ℕ) :=
  if j < 27 then signed ((a >>> (14+52*j)) % 16384)
  else (w >>> (bits*(j-27))) % (1 <<< bits)

def result (a bits w d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => result a bits w d n + weighted (seed d n) (coefficient a bits w n)

def norm (a bits w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => norm a bits w n + (coefficient a bits w n >>> 1)

def finish (d m bits w a : ℕ) :=
  result a bits w d (27+m) + flat (33554432-1024*norm a bits w (27+m))

def reconstruct (d m p bits steps i w : ℕ) :=
  let y := initial d p bits w i m
  let a := 23*accumulate d y steps + fill 8192
  force a (finish d m bits w)

def build (d m p bits steps e : ℕ) (j : N) (t : K) :=
  let i := 3*j.val + t.val
  force ((e >>> (bits*m*i)) % (1 <<< (bits*m))) (reconstruct d m p bits steps i)

def run (k d m p bits steps e z u : ℕ) :=
  check (Inventory.raw 9 (Inventory.fetch 9 k)) (build d m p bits steps e) z u

end ElevenGeom.Phase.Pack.Coef

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Phase
open Pack

def Eliminated (k : ℕ) : Prop :=
  ∃ (F : Family N N) (R : N → N → ℤ) (U : ℤ),
    Certificate (Inventory.raw 9 (Inventory.fetch 9 k)) F R U

def Interval (a b : ℕ) : Prop := ∀ k : ℕ, a ≤ k → k < b → Eliminated k

theorem takeOne (k d m p bits steps e z u : ℕ)
    (h : Coef.run k d m p bits steps e z u = true) : Interval k (k+1) := by
  intro j ha hb
  have hj : j = k := by omega
  subst j
  exact ⟨_,_,_,check_sound h⟩

theorem cat {a b c : ℕ} (ha : Interval a b) (hb : Interval b c) : Interval a c := by
  intro k lo hi
  rcases lt_or_ge k b with h|h
  · exact ha k lo h
  exact hb k h hi

theorem finish_nine (H : Interval 0 2754)
    {C : Type} [Fintype C] {e : Pairing N X} {v : C → Word} (hv : OddLaw (fun _ => 1) v)
    (he : Nearest e v) (hn : (e.active v).card = 9) (hc : Fintype.card C ≤ 15)
    (hb : boundedColors v) (k : ℕ) (hk : k < 2754) {g : N ≃ ↥(e.active v)}
    (hg : ∀ j, ∃ a b : K, a ≠ 0 ∧
      ∀ i, e.column v (g j) i = a * Inventory.raw 9 (Inventory.fetch 9 k) j i + b) :
    False := by
  obtain ⟨F,R,U,z⟩ := H k (Nat.zero_le _) hk
  exact impossible hv he hn hc hb hg z

end ElevenGeom.Phase
end

open Finset
namespace ElevenGeom.Phase.Pack.Fast

def readAt (x : ℕ) (q : Q) (t : K) := slot (trim x) (pos (shifted q t))

def score (x : ℕ) (q : Q) (t : K) : ℕ :=
  let f := readAt x q
  2 * f t + 201326592 - (f 0 + f 1 + f 2)

lemma score_eq (x : ℕ) (q : Q) (t : K) :
    (score x q t : ℤ) = 167772160 + hit x q t := by
  have hb (c : K) : readAt x q c ≤ 67108863 := trim_bound _ (pos_lt _)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  unfold score hit weight
  simp only [readAt] at h0 h1 h2 ⊢
  omega

def magnitude (x y : ℕ) := let s := x + y; (s - 335544320) + (335544320 - s)

lemma magnitude_eq (x y : ℕ) (p q : Q) (t u : K) :
    (magnitude (score x p t) (score y q u) : ℤ) = |hit x p t + hit y q u| := by
  have := score_eq x p t
  have := score_eq y q u
  simp only [magnitude]
  rw [abs_eq_max_neg]
  omega

def top3 (f : K → ℕ) := max (f 0) (max (f 1) (f 2))

def low3 (f : K → ℕ) := min (f 0) (min (f 1) (f 2))

def diag (P : Chart) (w : Rows) (i : N) := low3 fun t => score (w i t) (P i) t

def cross (P : Chart) (w : Rows) (i j : N) :=
  if i = j then 0 else
    top3 (fun t => top3 (fun u =>
      magnitude (score (w i t) (P j) u) (score (w j u) (P i) t)))

def tag (P : Chart) (z : ℕ) (i j : N) :=
  if rate z i j = 0 then 0 else rate z i j * (distance P i j - 3)

lemma step (P : Chart) (w : Rows) (i j : N) :
    lowerI P w i j + (cross P w i j : ℤ) =
      if i = j then 2 * (diag P w i : ℤ) - 335544320 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [lowerI,diag,cross,if_pos rfl,ite_true,low3,min3,Nat.cast_min,score_eq,Nat.cast_zero]
    omega
  simp only [lowerI,cross,if_neg h,top3,max3,Nat.cast_max,magnitude_eq,neg_add_cancel]

lemma ledger (P : Chart) (w : Rows) :
    (∑ i, ∑ j, lowerI P w i j) + (total (fun i => total (cross P w i)) : ℤ) =
      2 * (total (diag P w) : ℤ) - 3019898880 := by
  simp only [total_eq,Nat.cast_sum,← sum_add_distrib,step,sum_ite_eq,mem_univ,if_true]
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,N,Fintype.card_fin,nsmul_eq_mul]
  norm_num

lemma fees_safe (P : Chart) (z : ℕ) :
    budgetCost P (rates z) ≤ (total (fun i => total (tag P z i)) : ℤ) := by
  simp only [total_eq,Nat.cast_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [tag,distance_eq]
  split
  · rename_i h
    simp [rates,h]
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

def active (P : Chart) (w : Rows) (z u : ℕ) :=
  decide (24 * ceiling u + 4 * total (fun i => total (tag P z i)) +
    3019898880 + total (fun i => total (cross P w i)) < 2 * total (diag P w))

theorem active_sound {P : Chart} {w : Rows} {z u : ℕ} (h : active P w z u = true) :
    strictCheck P w z u = true := by
  simp only [active,decide_eq_true_eq] at h
  simp only [strictCheck,decide_eq_true_eq,sumI_eq,tax_eq]
  have := ledger P w
  have hb := fees_safe P z
  unfold budgetCost at hb
  omega

def run (k d m p bits steps e z u : ℕ) :=
  let P := Inventory.raw 9 (Inventory.fetch 9 k)
  let w := Coef.build d m p bits steps e
  allTests w && payCheck w z u && active P w z u

theorem take (k d m p bits steps e z u : ℕ)
    (h : run k d m p bits steps e z u = true) : Interval k (k+1) := by
  apply takeOne k d m p bits steps e z u
  simp only [run,Bool.and_eq_true] at h
  simp only [Coef.run,check,Bool.and_eq_true]
  exact ⟨h.1,active_sound h.2⟩

end ElevenGeom.Phase.Pack.Fast
