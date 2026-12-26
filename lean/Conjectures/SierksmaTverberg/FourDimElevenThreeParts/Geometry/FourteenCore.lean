import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.FourDimTwelve

/-!
# One and two column inequalities for eleven labels

A system of signed words obeys two laws. The odd products of one or three
differences have zero moment, with a nonvanishing product on five pairs.
The signed sum of each integrally balanced function over color translates also
vanishes. Absorb signs by reflection, preserving both statements.

Minimize the number of monochromatic pairs in one column. The minimum is at
most 18 for twelve columns and 21 for thirteen. At twelve columns, summing
a balanced product and a multiple of the common monochromatic pair count
over the remaining columns gives a contradiction. The proof uses no upper
bound on individual color classes.

At thirteen columns, two words differing in one position after a translation
can be combined, contradicting the first bound. The same holds for two words
opposite after translation. To rule out further pairs, partition the labels
into cells by the two chosen colors. Encode balanced polynomials in the three
counts on each cell. For a third column, bound an alternating polynomial plus
a weighted sum of monochromatic pairs in these cells. The total of the latter
is bounded since each label pair differs in at least eight columns. Repeated
columns are allowed. All packet operations below have pointwise proofs.
-/

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

structure Profile (v : C → Word) : Prop where
  lower_odd : ∀ e t, Odd (Finset.card t) → ∀ i, i ∉ t →
    ∑ j, W e t (v j) = 0
  full : ∀ e, ∑ j, W e univ (v j) ≠ 0

lemma Profile.law {v : C → Word} (h : Profile v) :
    MomentLaw (fun _ => 1) v := by
  constructor
  · intro a b hab
    obtain ⟨e,ha,hb⟩ := two_slots hab
    simpa [signedMoment,W,diff,ha,hb] using h.lower_odd e {0} ⟨0,by simp⟩ 1 (by decide)
  · intro a b c d u w hn
    obtain ⟨e,ha,hb,hc,hd,hu,hw⟩ := six_slots hn
    simpa [signedMoment,W,diff,ha,hb,hc,hd,hu,hw,mul_assoc] using
      h.lower_odd e {0,1,2} ⟨1,by decide⟩ 3 (by decide)
  · intro a b c d u w y z p q hn
    obtain ⟨e,ha,hb,hc,hd,hu,hw,hy,hz,hp,hq⟩ := ten_slots hn
    simpa only [signedMoment,Int.cast_one,one_mul,W,Fin.prod_univ_five,diff,ha,hb,hc,hd,
      hu,hw,hy,hz,hp,hq] using h.full e

lemma Profile.lower {v : C → Word} (h : Profile v) : 12 ≤ Fintype.card C :=
  h.law.twelve fun _ => Or.inl rfl

lemma Profile.no_join {v : C → Word} (h : Profile v) (hc : Fintype.card C = 12)
    {i k : C} (hik : i ≠ k) (q : Word)
    (hq : ∀ e t, Odd (Finset.card t) → W e t q = W e t (v i) + W e t (v k)) :
    False := by
  let S := (univ : Finset C).erase i
  let w := fun j : ↥S => if j.val = k then q else v j
  have hk : k ∈ S := mem_erase.mpr ⟨hik.symm,mem_univ _⟩
  have he (e) (t) (ht : Odd (Finset.card t)) : ∑ j, W e t (w j) = ∑ j, W e t (v j) := by
    let F := fun j : C => W e t (if j = k then q else v j)
    change ∑ j : ↥S, F j = _
    rw [sum_coe_sort S,← add_sum_erase _ _ (mem_univ i),← add_sum_erase S F hk]
    change F k + _ = W e t (v i) + ∑ j ∈ S, W e t (v j)
    rw [← add_sum_erase S (fun j => W e t (v j)) hk,← add_assoc]
    congr 1
    · simp [F,hq e t ht]
    exact sum_congr rfl fun j hj => by simp [F,(mem_erase.mp hj).1]
  have hw : Profile w := by
    constructor
    · intro e t ht a ha
      rw [he _ _ ht]
      exact h.lower_odd _ _ ht a ha
    intro e
    rw [he _ _ (by rw [card_univ]; exact ⟨2,rfl⟩)]
    exact h.full e
  have hl := hw.lower
  rw [Fintype.card_coe,show S.card = _ from card_erase_of_mem (mem_univ i),card_univ,hc] at hl
  omega

def move (q : Word) (b : K) : Word := fun i => q i + b

lemma local_add {p q : Word} {a : X} (ha : ∀ i, i ≠ a → p i = q i)
    (e : Equiv.Perm X) (t : Finset A) (ht : Odd t.card) :
    W e t (p + q) = W e t p + W e t q := by
  let f := fun c : K => W e t (Function.update p a c)
  have hf : ∑ c, f c = 0 := W_bal e t p a
  have aux : ∀ (g : K → K), (∑ c, g c) = 0 → ∀ b d, -(g (-(b+d))) = g b + g d := by
    decide
  have hp : Function.update p a (p a) = p := Function.update_eq_self _ _
  have hq : Function.update p a (q a) = q := by
    funext i
    by_cases hi : i = a
    · simp [hi]
    simp [hi,ha i hi]
  have hn : Function.update p a (-(p a+q a)) = -(p + q) := by
    funext i
    by_cases hi : i = a
    · simp [hi]
    simp only [Function.update_of_ne hi,Pi.neg_apply,Pi.add_apply,← ha i hi]
    exact (show ∀ x : K, x = -(x+x) by decide) _
  have hm := aux f hf (p a) (q a)
  simpa only [f,hp,hq,hn,odd_W e ht,neg_neg] using hm

def same (p q : Word) := (univ.filter (fun i => p i = q i)).card

lemma Profile.not_ten {v : C → Word} (h : Profile v) (hc : Fintype.card C = 12)
    {i k : C} (hik : i ≠ k) (c : K) : same (v i) (move (v k) c) ≤ 9 := by
  by_contra! hs
  let S := univ.filter (fun a => v i a ≠ move (v k) c a)
  have hS : same (v i) (move (v k) c) + S.card = 11 := by
    rw [same,show S = _ from rfl,card_filter_add_card_filter_not,card_univ,cardX]
  have hu := Finset.card_le_one.mp (show S.card ≤ 1 by omega)
  have hex : ∃ a, ∀ b, b ≠ a → v i b = move (v k) c b := by
    by_cases hz : ∃ a, a ∈ S
    · obtain ⟨a,ha⟩ := hz
      exact ⟨a,fun b hb => by
        by_contra hne
        exact hb (hu b (mem_filter.mpr ⟨mem_univ b,hne⟩) a ha)⟩
    exact ⟨none,fun b _ => by
      by_contra hne
      exact hz ⟨b,mem_filter.mpr ⟨mem_univ b,hne⟩⟩⟩
  obtain ⟨a,ha⟩ := hex
  refine h.no_join hc hik (v i + move (v k) c) ?_
  intro e t ht
  rw [local_add ha _ _ ht]
  exact congrArg (_ + ·) (W_inv e t (v k) c)

lemma Profile.not_opposite {v : C → Word} (h : Profile v) (hc : Fintype.card C = 12)
    {i k : C} (hik : i ≠ k) (c : K) : same (v i) (move (-v k) c) ≤ 10 := by
  by_contra! hs
  have he : v i = move (-v k) c := by
    have hcard : (univ.filter (fun a => v i a = move (-v k) c a)).card =
        Fintype.card X := by
      apply le_antisymm (card_le_univ _)
      rwa [cardX]
    have hall := (card_eq_iff_eq_univ _).mp hcard
    funext a
    exact (mem_filter.mp (show a ∈ univ.filter (fun a => v i a = move (-v k) c a) by
      rw [hall]; exact mem_univ _)).2
  refine h.no_join hc hik 0 ?_
  intro e t ht
  have hz : W e t 0 = 0 := by
    have hn := odd_W e ht (0 : Word)
    rw [neg_zero] at hn
    exact (show ∀ x : K, x = -x → x = 0 by decide) _ hn
  rw [hz,he,show W e t (move (-v k) c) = W e t (-v k) from W_inv _ _ _ _,odd_W e ht,
    neg_add_cancel]

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

def turn (r : ℤ) (b : K) (q : Word) : Word := fun i => (r : K)*q i + b

lemma turn_cap {q : Word} (hv : ∀ c, (univ.filter (fun i => q i = c)).card ≤ 5)
    {r : ℤ} (hr : r = 1 ∨ r = -1) (b c : K) :
    (univ.filter (fun i => turn r b q i = c)).card ≤ 5 := by
  have hne : (r : K) ≠ 0 := by rcases hr with h|h <;> simp [h]
  refine le_trans (card_le_card ?_) (hv ((c-b)/(r : K)))
  intro i hi
  have hx : (r : K)*q i + b = c := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,(eq_div_iff hne).mpr ((mul_comm _ _).trans
    (eq_sub_iff_add_eq.mpr hx))⟩

lemma turn_W (q : Word) {r : ℤ} (hr : r = 1 ∨ r = -1) (b : K)
    (e : Equiv.Perm X) (t : Finset A) (ht : Odd t.card) :
    W e t (turn r b q) = (r : K) * W e t q := by
  change W e t (fun i => (r : K)*q i + b) = _
  rw [W_inv e t (fun i => (r : K)*q i) b]
  rcases hr with h|h
  · simp [h]
  simp only [h,Int.cast_neg,Int.cast_one,neg_one_mul]
  exact odd_W e ht q

lemma turn_unit {r s : ℤ} (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) :
    r*s = 1 ∨ r*s = -1 := by
  rcases hr with h|h <;> rcases hs with k|k <;> simp [h,k]

def rotate (P : Map11) (r : ℤ) (b : K) (j : ↥(pool P)) :=
  turn (r * signs P j) b (rep P j)

lemma rotate_profile {P : Map11} (hp : Generic P) {r : ℤ} (hr : r = 1 ∨ r = -1)
    (b : K) : Profile (rotate P r b) := by
  have hm (e : Equiv.Perm X) (t : Finset A) (ht : Odd t.card) :
      ∑ j, W e t (rotate P r b j) = (r : K) * signedMoment (signs P) (rep P) (W e t) := by
    rw [signedMoment,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by
      rw [rotate,turn_W _ (turn_unit hr (signs_unit hp j)) _ _ _ ht,Int.cast_mul,mul_assoc]
  constructor
  · intro e t ht i hi
    rw [hm _ _ ht,odd_partial hp _ _ ht i hi,mul_zero]
  intro e
  rw [hm _ _ (by rw [card_univ]; exact ⟨2,rfl⟩)]
  exact mul_ne_zero (by rcases hr with h|h <;> simp [h]) (odd_full hp e)

lemma rotate_cap {P : Map11} (hp : Generic P) {r : ℤ} (hr : r = 1 ∨ r = -1) (b : K) :
    boundedColors (rotate P r b) := fun j => turn_cap (color_limit hp j)
      (turn_unit hr (signs_unit hp j)) b

def mon (F : K → K → ℤ) (p q : Word) := ∏ i, F (p i) (q i)

def anti (F : K → K → ℤ) (p q : Word) :=
  ∑ c : K, (mon F p (move q c) - mon F p (move (-q) c))

lemma anti_neg (F : K → K → ℤ) (p q : Word) : anti F p (-q) = -anti F p q := by
  simp only [anti,neg_neg,← Finset.sum_neg_distrib,neg_sub]

lemma move_add (q : Word) (b c : K) : move (move q b) c = move q (b+c) := by
  funext i
  simp [move,add_assoc]

lemma neg_move (q : Word) (b : K) : -move q b = move (-q) (-b) := by
  funext i
  simp [move,add_comm]

lemma anti_move (F : K → K → ℤ) (p q : Word) (b : K) :
    anti F p (move q b) = anti F p q := by
  have he (w : Word) (d : K) :
      (∑ c, mon F p (move w (d+c))) = ∑ c, mon F p (move w c) :=
    Equiv.sum_comp (Equiv.addLeft d) (fun c => mon F p (move w c))
  simp only [anti,neg_move,move_add,sum_sub_distrib,he]

lemma anti_turn (F : K → K → ℤ) (p q : Word) {r : ℤ} (hr : r = 1 ∨ r = -1) (b : K) :
    anti F p (turn r b q) = r * anti F p q := by
  have h : turn r b q = move (fun i => (r : K)*q i) b := rfl
  rw [h,anti_move]
  rcases hr with h|h
  · simp [h]
  simp only [h,Int.cast_neg,Int.cast_one,neg_one_mul]
  exact anti_neg F p q

lemma mon_bal {F : K → K → ℤ} (hF : ∀ a, ∑ c, F a c = 0)
    (p q : Word) (i : X) (r : ℤ) (hr : r = 1 ∨ r = -1) (b : K) :
    ∑ c : K, mon F p (turn r b (Function.update q i c)) = 0 := by
  let u := ∏ a ∈ univ.erase i, F (p a) (turn r b q a)
  have he (c : K) : mon F p (turn r b (Function.update q i c)) =
      F (p i) ((r : K)*c+b) * u := by
    rw [mon,← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [turn]
    exact prod_congr rfl fun j hj => by simp [turn,(mem_erase.mp hj).1]
  have hbij : Function.Bijective (fun c : K => (r : K)*c+b) := by
    apply Finite.injective_iff_bijective.mp
    exact fun x y h => mul_left_cancel₀ (show (r : K) ≠ 0 by
      rcases hr with h|h <;> simp [h]) (add_right_cancel h)
  simp only [he,← Finset.sum_mul]
  have hh : (∑ c : K, F (p i) ((r : K)*c+b)) = ∑ c : K, F (p i) c :=
    Equiv.sum_comp (Equiv.ofBijective _ hbij) _
  rw [hh,hF,zero_mul]

lemma anti_bal {F : K → K → ℤ} (hF : ∀ a, ∑ c, F a c = 0)
    (p q : Word) (i : X) : ∑ c, anti F p (Function.update q i c) = 0 := by
  have h1 (q : Word) (b : K) : move q b = turn 1 b q := by funext j; simp [turn,move]
  have h2 (q : Word) (b : K) : move (-q) b = turn (-1) b q := by funext j; simp [turn,move]
  unfold anti
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_sub_distrib]
  simp only [h2,h1,mon_bal hF _ _ _ 1 (Or.inl rfl),mon_bal hF _ _ _ (-1) (Or.inr rfl),
    sub_self]

def Alternates (v : C → Word) : Prop :=
  ∀ (F : K → K → ℤ), (∀ a, ∑ c, F a c = 0) → ∀ p, ∑ j, anti F p (v j) = 0

lemma rotate_anti {P : Map11} (hp : Generic P) {r : ℤ} (hr : r = 1 ∨ r = -1)
    (b : K) : Alternates (rotate P r b) := by
  intro F hF p
  let u := fun q : Word => mass P q * anti F p q
  have hu (q : Word) (c : K) : u (fun i => q i + c) = u q := by
    simp only [u,mass,wt_shift,show anti F p (fun i => q i + c) = anti F p q from
      anti_move F p q c]
  have hn (q : Word) : u (-q) = u q := by
    simp only [u,mass_neg,anti_neg,neg_mul_neg]
  have hz (q : Word) (hf : ¬ SignedTV.feasible (SignedTV.cloud P q)) : u q = 0 := by
    simp [u,mass_eq,hf]
  have h : ∑ q, u q = 0 := balanced_int hp (anti F p) (anti_bal hF p)
  rw [unroot u hu none,regroup hp u hn hz] at h
  have hx : ∑ j : ↥(pool P), u (rep P j) = 0 := by omega
  refine Eq.trans (b := r * ∑ j : ↥(pool P), u (rep P j)) ?_ (by rw [hx,mul_zero])
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [rotate,anti_turn _ _ _ (turn_unit hr (signs_unit hp j)),mul_assoc]
    rfl

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

abbrev Triple (α : Type) := α × α × α
abbrev Table (α : Type) := Triple (Triple α)

def triple {α : Type} (f : K → α) : Triple α := (f 0,f 1,f 2)

def at3 {α : Type} (u : Triple α) (i : K) : α := if i = 0 then u.1 else
  if i = 1 then u.2.1 else u.2.2

def matrix3 {α : Type} (T : Table α) (a b : K) := at3 (at3 T a) b

lemma at3_triple {α : Type} (f : K → α) (i : K) : at3 (triple f) i = f i := by
  rcases (show ∀ x : K, x = 0 ∨ x = 1 ∨ x = 2 by decide) i with rfl|rfl|rfl <;> rfl

lemma sum3 {R : Type} [AddCommMonoid R] (f : K → R) :
    ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

lemma prod3 {R : Type} [CommMonoid R] (f : K → R) :
    ∏ i, f i = f 0 * f 1 * f 2 := Fin.prod_univ_three f

def count (q : Word) (a : K) := (univ.filter (fun i => q i = a)).card

def hist (q : Word) := triple (count q)

def entry (p q : Word) (a b : K) :=
  (univ.filter (fun i => p i = a ∧ q i = b)).card

def cross (p q : Word) : Table ℕ := triple fun a => triple (entry p q a)

def tot (u : Triple ℕ) := u.1 + u.2.1 + u.2.2

def margins (T : Table ℕ) := (tot T.1,tot T.2.1,tot T.2.2)

def trans3 {α : Type} (T : Table α) : Table α :=
  ((T.1.1,T.2.1.1,T.2.2.1),(T.1.2.1,T.2.1.2.1,T.2.2.2.1),
    (T.1.2.2,T.2.1.2.2,T.2.2.2.2))

lemma hist_sum (q : Word) : tot (hist q) = 11 := by
  have h : ∑ a, count q a = Fintype.card X := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := q) (fun _ _ => mem_univ _)).symm
  rw [sum3,cardX] at h
  exact h

lemma row_sum (p q : Word) (a : K) : ∑ b, entry p q a b = count p a := by
  unfold count entry
  rw [card_eq_sum_card_fiberwise (t := univ) (f := q)
    (fun _ _ => mem_univ _)]
  simp only [filter_filter]

lemma row_margins (p q : Word) : margins (cross p q) = hist p := by
  have h (a : K) : tot (triple (entry p q a)) = count p a := by
    simpa only [sum3,tot,triple] using row_sum p q a
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

lemma trans_cross (p q : Word) : trans3 (cross p q) = cross q p := by
  have h (a b : K) : entry p q a b = entry q p b a := by simp [entry,and_comm]
  change ((entry p q 0 0,entry p q 1 0,entry p q 2 0),
      (entry p q 0 1,entry p q 1 1,entry p q 2 1),
      (entry p q 0 2,entry p q 1 2,entry p q 2 2)) = _
  simp only [h]
  rfl

def diagonal (r : Triple ℕ) : Table ℕ := ((r.1,0,0),(0,r.2.1,0),(0,0,r.2.2))

lemma cross_diag (p : Word) : cross p p = diagonal (hist p) := by
  have h (a b : K) : entry p p a b = if a = b then count p a else 0 := by
    by_cases hab : a=b
    · simp [entry,hab,count]
    rw [ite_eq_right hab]
    simp [entry,show ∀ i, ¬ (p i = a ∧ p i = b) from fun i hi => hab (hi.1.symm.trans hi.2)]
  simp only [cross,triple,h]
  rfl

def pow3 (r : Triple ℕ) (f : Triple ℤ) := f.1^r.1 * f.2.1^r.2.1 * f.2.2^r.2.2

def pow9 (T : Table ℕ) (F : Table ℤ) :=
  pow3 T.1 F.1 * pow3 T.2.1 F.2.1 * pow3 T.2.2 F.2.2

def roll {α : Type} (f : Triple α) : Triple α := (f.2.1,f.2.2,f.1)

def reverse3 {α : Type} (f : Triple α) : Triple α := (f.1,f.2.2,f.2.1)

def onRows {α : Type} (g : Triple α → Triple α) (F : Table α) : Table α :=
  (g F.1,g F.2.1,g F.2.2)

def orbit (F : Table ℤ) (T : Table ℕ) :=
  pow9 T F - pow9 T (onRows reverse3 F)
  + (pow9 T (onRows roll F) - pow9 T (onRows (reverse3 ∘ roll) F))
  + (pow9 T (onRows (roll ∘ roll) F) - pow9 T (onRows (reverse3 ∘ roll ∘ roll) F))

lemma product_row (p q : Word) (a : K) (f : K → ℤ) :
    ∏ i ∈ univ.filter (fun i => p i = a), f (q i) = ∏ b, f b ^ entry p q a b := by
  rw [← prod_fiberwise_of_maps_to (g := q) (t := univ)
    (fun _ _ => mem_univ _) (fun i => f (q i))]
  simp only [filter_filter]
  refine prod_congr rfl fun b _ => ?_
  rw [entry,← prod_const]
  refine prod_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2.2

lemma product_table (p q : Word) (f : K → K → ℤ) :
    mon f p q = pow9 (cross p q) (triple fun a => triple (f a)) := by
  have he : mon f p q = ∏ a, ∏ b, f a b ^ entry p q a b := by
    rw [mon,← prod_fiberwise_of_maps_to (g := p) (t := univ)
       (fun _ _ => mem_univ _) (fun i => f (p i) (q i))]
    refine prod_congr rfl fun a _ => ?_
    rw [← product_row p q a (f a)]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [he]
  simp only [prod3]
  rfl

lemma anti_table (F : Table ℤ) (p q : Word) :
    anti (matrix3 F) p q = orbit F (cross p q) := by
  have h (g : K → K) :
      mon (matrix3 F) p (fun i => g (q i)) = pow9 (cross p q)
        (triple (fun a => triple (fun b => matrix3 F a (g b)))) :=
    product_table p q (fun a b => matrix3 F a (g b))
  have he (c : K) : mon (matrix3 F) p (move q c) =
      pow9 (cross p q) (triple (fun a => triple (fun b => matrix3 F a (b+c)))) :=
    h (fun b => b+c)
  have ho (c : K) : mon (matrix3 F) p (move (-q) c) =
      pow9 (cross p q) (triple (fun a => triple (fun b => matrix3 F a (-b+c)))) :=
    h (fun b => -b+c)
  rw [anti,sum3]
  simp only [he,ho]
  rfl

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

def F : Table ℤ := ((2,-1,-1),(-1,2,-1),(-1,-1,2))
def G : Table ℤ := ((0,1,-1),(2,-1,-1),(1,-2,1))
def U : Table ℤ := ((1,-2,1),(0,1,-1),(2,-1,-1))
def V : Table ℤ := ((1,-2,1),(1,1,-2),(1,-2,1))
def Z : Table ℤ := ((1,-2,1),(1,1,-2),(2,-1,-1))

def swap3 {α : Type} (f : Triple α) : Triple α := (f.2.1,f.1,f.2.2)

def skew (f : Table ℤ) (t : Table ℕ) := orbit f t - orbit (swap3 f) t

def score (r : Triple ℕ) (t : Table ℕ) :=
  if r.1 = 4 then 4 * skew U t + skew V t + skew Z t
  else if r.2.1 = 3 then orbit F t + 3 * orbit G t
  else orbit F t

def slope (r : Triple ℕ) : ℕ :=
  if r.1 = 4 then 213 else if r.2.1 = 3 then 79 else if r.2.1 = 4 then 67 else 60

def offset (r : Triple ℕ) : ℕ :=
  if r.1 = 4 then 426 else if r.2.1 = 3 then 158 else if r.2.1 = 4 then 129 else 168

def links (n : ℕ) := n * (n-1)
def links3 (r : Triple ℕ) := links r.1 + links r.2.1 + links r.2.2
def links9 (t : Table ℕ) := links3 t.1 + links3 t.2.1 + links3 t.2.2

def Allowed (r : Triple ℕ) : Prop :=
  r=(5,5,1) ∨ r=(5,4,2) ∨ r=(5,3,3) ∨ r=(4,4,3)

def Scrub (t : Table ℕ) : Prop :=
  let (a,b,c) := t.1
  let (d,e,f) := t.2.1
  let (g,h,i) := t.2.2
  a+d+g ≤ 5 ∧ b+e+h ≤ 5 ∧ c+f+i ≤ 5 ∧
    a+e+i ≤ 9 ∧ d+h+c ≤ 9 ∧ g+b+f ≤ 9 ∧
    a+h+f ≤ 10 ∧ d+b+i ≤ 10 ∧ g+e+c ≤ 10

def test (r : Triple ℕ) (t : Table ℕ) : Bool :=
  let (a,b,c) := t.1
  let (d,e,f) := t.2.1
  let (g,h,i) := t.2.2
  if a+d+g ≤ 5 ∧ b+e+h ≤ 5 ∧ c+f+i ≤ 5 ∧
      a+e+i ≤ 9 ∧ d+h+c ≤ 9 ∧ g+b+f ≤ 9 ∧
      a+h+f ≤ 10 ∧ d+b+i ≤ 10 ∧ g+e+c ≤ 10
  then decide (2 * (offset r : ℤ) ≤ 2 * score r t + (slope r : ℤ) * (links9 t : ℤ))
  else true

lemma test_sound {r : Triple ℕ} {t : Table ℕ} (hs : Scrub t) (ht : test r t = true) :
    2 * (offset r : ℤ) ≤ 2 * score r t + (slope r : ℤ) * (links9 t : ℤ) := by
  rcases t with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
  unfold Scrub at hs
  simpa only [test,ite_eq_left hs,decide_eq_true_eq] using ht

lemma strict {r : Triple ℕ} (hr : Allowed r) :
    (slope r : ℤ) * (3 * (links3 r : ℤ)) <
      2 * score r (diagonal r) + 22 * (offset r : ℤ) := by
  rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel

lemma orbit_zero {v : C → Word} (h : Alternates v)
    (M : Table ℤ) (hM : ∀ a, ∑ b, matrix3 M a b = 0) (p : Word) :
    ∑ j, orbit M (cross p (v j)) = 0 := by
  simpa only [anti_table] using h _ hM p

lemma skew_zero {v : C → Word} (h : Alternates v)
    (M : Table ℤ) (hM : ∀ a, ∑ b, matrix3 M a b = 0)
    (hM' : ∀ a, ∑ b, matrix3 (swap3 M) a b = 0) (p : Word) :
    ∑ j, skew M (cross p (v j)) = 0 := by
  simp only [skew,sum_sub_distrib,orbit_zero h M hM,orbit_zero h _ hM',sub_self]

lemma score_zero {v : C → Word} (h : Alternates v) (p : Word) (r : Triple ℕ) :
    ∑ j, score r (cross p (v j)) = 0 := by
  by_cases h4 : r.1 = 4
  · simp only [score,ite_eq_left h4,sum_add_distrib,← Finset.mul_sum,
      skew_zero h U (by decide) (by decide),skew_zero h V (by decide) (by decide),
      skew_zero h Z (by decide) (by decide),mul_zero,add_zero]
  by_cases h3 : r.2.1 = 3
  · simp only [score,ite_eq_right h4,ite_eq_left h3,sum_add_distrib,← Finset.mul_sum,
      orbit_zero h F (by decide),orbit_zero h G (by decide),mul_zero,add_zero]
  simp only [score,ite_eq_right h4,ite_eq_right h3,orbit_zero h F (by decide)]

lemma same_perm (p q : Word) (g : K → K) :
    same p (fun i => g (q i)) = ∑ b, entry p q (g b) b := by
  rw [same,card_eq_sum_card_fiberwise (t := univ) (f := q) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  unfold entry
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact and_congr_left fun hb => by rw [hb]

lemma is_scrub {v : C → Word} (h : Profile v) (hv : boundedColors v)
    (hc : Fintype.card C = 12) {j k : C} (hne : j ≠ k) :
    Scrub (cross (v j) (v k)) := by
  have hh (b : K) :
      entry (v j) (v k) 0 b + entry (v j) (v k) 1 b + entry (v j) (v k) 2 b ≤ 5 := by
    have he (a : K) : entry (v j) (v k) a b = entry (v k) (v j) b a := by
      simp [entry,and_comm]
    rw [he,he,he,← sum3,row_sum]
    exact hv k b
  have he (c : K) : ∑ b, entry (v j) (v k) (b+c) b ≤ 9 := by
    rw [← same_perm _ _ (fun b => b+c)]
    exact h.not_ten hc hne c
  have ho (c : K) : ∑ b, entry (v j) (v k) (-b+c) b ≤ 10 := by
    rw [← same_perm _ _ (fun b => -b+c)]
    exact h.not_opposite hc hne c
  simp only [sum3] at he ho
  exact ⟨hh 0,hh 1,hh 2,he 0,he 1,he 2,ho 0,ho 1,ho 2⟩

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

def choices (n : ℕ) :=
  (List.range (n+1)).flatMap fun a =>
    (List.range (n-a+1)).map fun b => (a,b,n-a-b)

lemma choices_complete (u : Triple ℕ) {n : ℕ} (h : tot u = n) : u ∈ choices n := by
  rcases u with ⟨a,b,c⟩
  change a + b + c = n at h
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨b,List.mem_range.mpr (by omega),Prod.ext rfl (Prod.ext rfl (show n-a-b=c by omega))⟩⟩

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

lemma links_count (p : Word) :
    links3 (hist p) = ∑ i, (count p (p i) - 1) := by
  rw [← sum_fiberwise_of_maps_to (g := p) (t := univ)
    (fun _ _ => mem_univ _) (fun i => count p (p i) - 1)]
  have h (a : K) :
      (∑ i ∈ univ.filter (fun i => p i = a), (count p (p i) - 1)) = links (count p a) := by
    refine Eq.trans (b := ∑ _i ∈ univ.filter (fun i => p i = a), (count p a - 1)) ?_ ?_
    · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [sum_const,smul_eq_mul]
    rfl
  simp only [h,sum3]
  rfl

lemma links_entry (p q : Word) :
    links9 (cross p q) = ∑ i, (entry p q (p i) (q i) - 1) := by
  have h (a b : K) :
      (∑ i ∈ univ.filter (fun i => p i = a ∧ q i = b),
        (entry p q (p i) (q i) - 1)) = links (entry p q a b) := by
    refine Eq.trans (b := ∑ _i ∈ univ.filter (fun i => p i = a ∧ q i = b),
        (entry p q a b - 1)) ?_ ?_
    · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2]
    rw [sum_const,smul_eq_mul]
    rfl
  rw [← sum_fiberwise_of_maps_to (g := p) (t := univ)
    (fun _ _ => mem_univ _) (fun i => entry p q (p i) (q i) - 1)]
  have he (a : K) :
      (∑ i ∈ univ.filter (fun i => p i = a), (entry p q (p i) (q i) - 1)) =
        ∑ b, links (entry p q a b) := by
    rw [← sum_fiberwise_of_maps_to (g := q) (t := univ)
      (fun _ _ => mem_univ _) (fun i => entry p q (p i) (q i) - 1)]
    simp only [filter_filter,h]
  simp only [he,sum3]
  rfl

lemma diag_links (r : Triple ℕ) : links9 (diagonal r) = links3 r := by
  simp [links9,links3,diagonal,links]

lemma linked (p q : Word) (i : X) :
    entry p q (p i) (q i) - 1 =
      ∑ a ∈ (univ.filter (fun a => p a = p i)).erase i, if q a = q i then 1 else 0 := by
  let s := univ.filter (fun a => p a = p i)
  have he : i ∈ s := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hm := add_sum_erase s (fun a => if q a = q i then (1 : ℕ) else 0) he
  simp only [ite_eq_left rfl,sum_boole,Nat.cast_id,s,filter_filter] at hm
  rw [sum_boole,Nat.cast_id,entry]
  rw [← hm,ite_true,Nat.add_sub_cancel_left]

lemma total_links {v : C → Word} (hv : Profile v) (hc : Fintype.card C = 12)
    (p : Word) : ∑ j, links9 (cross p (v j)) ≤ 4 * links3 (hist p) := by
  simp only [links_entry,linked,links_count,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  let s := univ.filter fun a => p a = p i
  have he : i ∈ s := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hcard : count p (p i) - 1 = (s.erase i).card := (card_erase_of_mem he).symm
  rw [hcard,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  have hl := hv.law.distance (mem_erase.mp ha).1
  have hu : (univ.filter (fun j => v j a = v j i)).card + gap v a i = 12 := by
    rw [gap,card_filter_add_card_filter_not,card_univ,hc]
  rw [sum_boole,Nat.cast_id]
  omega

lemma off_links {v : C → Word} (hv : Profile v) (hc : Fintype.card C = 12)
    (k : C) : ∑ j ∈ univ.erase k, links9 (cross (v k) (v j)) ≤ 3 * links3 (hist (v k)) := by
  have hl := total_links hv hc (v k)
  rw [← add_sum_erase _ _ (mem_univ k),cross_diag,diag_links] at hl
  omega

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

lemma count_turn {r : ℤ} (hr : r = 1 ∨ r = -1) (p : Word) (b c : K) :
    count (turn r b p) c = count p ((r : K) * (c-b)) := by
  have he (a : K) : (r : K)*a+b=c ↔ a = (r : K)*(c-b) := by
    rcases hr with h|h <;> rw [h] <;> revert a b c <;> decide
  simp only [count,turn,he]

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

def slopeU (r : Triple ℕ) : ℕ := if r.1 = 4 then 243 else slope r
def offsetU (r : Triple ℕ) : ℕ := if r.1 = 4 then 486 else offset r

def Separated (t : Table ℕ) : Prop :=
  let (a,b,c) := t.1
  let (d,e,f) := t.2.1
  let (g,h,i) := t.2.2
  a+e+i ≤ 9 ∧ d+h+c ≤ 9 ∧ g+b+f ≤ 9 ∧
    a+h+f ≤ 10 ∧ d+b+i ≤ 10 ∧ g+e+c ≤ 10

def testU (r : Triple ℕ) (t : Table ℕ) : Bool :=
  let (a,b,c) := t.1
  let (d,e,f) := t.2.1
  let (g,h,i) := t.2.2
  if a+e+i ≤ 9 ∧ d+h+c ≤ 9 ∧ g+b+f ≤ 9 ∧
      a+h+f ≤ 10 ∧ d+b+i ≤ 10 ∧ g+e+c ≤ 10
  then decide (2 * (offsetU r : ℤ) ≤ 2 * score r t + (slopeU r : ℤ) * (links9 t : ℤ))
  else true

lemma testU_sound {r : Triple ℕ} {t : Table ℕ} (hs : Separated t) (ht : testU r t = true) :
    2 * (offsetU r : ℤ) ≤ 2 * score r t + (slopeU r : ℤ) * (links9 t : ℤ) := by
  rcases t with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩
  unfold Separated at hs
  simpa only [testU,ite_eq_left hs,decide_eq_true_eq] using ht

lemma strictU {r : Triple ℕ} (hr : Allowed r) :
    (slopeU r : ℤ) * (3 * (links3 r : ℤ)) <
      2 * score r (diagonal r) + 22 * (offsetU r : ℤ) := by
  rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel

lemma separated_of_same (p q : Word) (he : ∀ c, same p (move q c) ≤ 9)
    (ho : ∀ c, same p (move (-q) c) ≤ 10) : Separated (cross p q) := by
  have h1 (c : K) : ∑ b, entry p q (b+c) b ≤ 9 := by
    rw [← same_perm _ _ (fun b => b+c)]
    exact he c
  have h2 (c : K) : ∑ b, entry p q (-b+c) b ≤ 10 := by
    rw [← same_perm _ _ (fun b => -b+c)]
    exact ho c
  simp only [sum3] at h1 h2
  exact ⟨h1 0,h1 1,h1 2,h2 0,h2 1,h2 2⟩

def checkU (r : Triple ℕ) :=
  (choices r.1).all fun a =>
    (choices r.2.1).all fun b =>
      (choices r.2.2).all fun c => testU r (a,b,c)

lemma checkU_sound {r : Triple ℕ} {t : Table ℕ} (hc : checkU r = true)
    (hm : margins t = r) (hs : Separated t) :
    2 * (offsetU r : ℤ) ≤ 2 * score r t + (slopeU r : ℤ) * (links9 t : ℤ) := by
  have ha := List.all_eq_true.mp hc t.1 (choices_complete t.1 (congrArg Prod.fst hm))
  have hb := List.all_eq_true.mp ha t.2.1
    (choices_complete t.2.1 (congrArg (fun z => z.2.1) hm))
  have h := List.all_eq_true.mp hb t.2.2
    (choices_complete t.2.2 (congrArg (fun z => z.2.2) hm))
  exact testU_sound hs h

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

lemma checkU551 : checkU (5,5,1) = true := by decide +kernel

lemma checkU542 : checkU (5,4,2) = true := by decide +kernel

lemma checkU533 : checkU (5,3,3) = true := by decide +kernel

lemma checkU443 : checkU (4,4,3) = true := by decide +kernel

lemma checkedU {r : Triple ℕ} (hr : Allowed r) : checkU r = true := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact checkU551
  · exact checkU542
  · exact checkU533
  · exact checkU443

theorem not_twelveU {v : C → Word} (hv : Profile v) (ha : Alternates v)
    {k : C} (hk : Allowed (hist (v k))) (hc : Fintype.card C = 12) : False := by
  let r := hist (v k)
  let T := fun j => cross (v k) (v j)
  have he (j) (hj : j ∈ univ.erase k) :
      2 * (offsetU r : ℤ) ≤ 2 * score r (T j) + (slopeU r : ℤ) * (links9 (T j) : ℤ) :=
    checkU_sound (checkedU hk) (row_margins _ _) (separated_of_same _ _
      (hv.not_ten hc (mem_erase.mp hj).1.symm) (hv.not_opposite hc (mem_erase.mp hj).1.symm))
  have hsum := sum_le_sum he
  rw [sum_const,card_erase_of_mem (mem_univ k),card_univ,hc,nsmul_eq_mul,
    sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum] at hsum
  have hz := score_zero ha (v k) r
  rw [← add_sum_erase _ _ (mem_univ k),cross_diag] at hz
  have hl : ((∑ j ∈ univ.erase k, links9 (T j) : ℕ) : ℤ) ≤ 3 * (links3 r : ℤ) := by
    exact_mod_cast off_links hv hc k
  have hm := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg (slopeU r))
  have ht := strictU hk
  dsimp only [r,T] at *
  rw [show (((12 : ℕ) - 1 : ℕ) : ℤ) = 11 by decide] at hsum
  linarith only [hsum,hz,hm,ht]

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Anchor

variable {C : Type} [Fintype C]

lemma turn_profile {v : C → Word} (h : Profile v) {r : ℤ} (hr : r = 1 ∨ r = -1)
    (b : K) : Profile (fun j => turn r b (v j)) := by
  constructor
  · intro e t ht i hi
    simp only [turn_W _ hr _ _ _ ht,← Finset.mul_sum,h.lower_odd _ _ ht i hi,mul_zero]
  intro e
  have ht : Odd (univ : Finset A).card := by rw [card_univ]; exact ⟨2,rfl⟩
  simp only [turn_W _ hr _ _ _ ht,← Finset.mul_sum]
  exact mul_ne_zero (by rcases hr with h|h <;> simp [h]) (h.full e)

lemma turn_alternates {v : C → Word} (h : Alternates v) {r : ℤ} (hr : r = 1 ∨ r = -1)
    (b : K) : Alternates (fun j => turn r b (v j)) := by
  intro f hf p
  simp only [anti_turn _ _ _ hr,← Finset.mul_sum,h _ hf, mul_zero]

lemma local_anti {p q : Word} {a : X} (ha : ∀ i, i ≠ a → p i = q i)
    (hne : p a ≠ q a)
    (M : K → K → ℤ) (hM : ∀ d, ∑ c, M d c = 0) (z : Word) :
    anti M z (p + q) = anti M z p + anti M z q := by
  let f := fun c : K => anti M z (Function.update p a c)
  have hf : ∑ c, f c = 0 := anti_bal hM z p a
  have aux : ∀ b d : K, b ≠ d → (univ : Finset K) = {b,d,-(b+d)} := by decide
  have hb : p a ≠ -(p a + q a) :=
    (show ∀ x y : K, x ≠ y → x ≠ -(x+y) by decide) _ _ hne
  have hd : q a ≠ -(p a + q a) :=
    (show ∀ x y : K, x ≠ y → y ≠ -(x+y) by decide) _ _ hne
  rw [aux _ _ hne,sum_insert (by simp only [mem_insert,mem_singleton,hne,hb,or_self,not_false_eq_true]),
      sum_pair hd] at hf
  have hp : Function.update p a (p a) = p := Function.update_eq_self _ _
  have hq : Function.update p a (q a) = q := by
    funext i
    by_cases hi : i = a
    · simp [hi]
    simp [hi,ha i hi]
  have hn : Function.update p a (-(p a+q a)) = -(p + q) := by
    funext i
    by_cases hi : i = a
    · simp [hi]
    simp only [Function.update_of_ne hi,Pi.neg_apply,Pi.add_apply,← ha i hi]
    exact (show ∀ x : K, x = -(x+x) by decide) _
  simp only [f,hp,hq,hn,anti_neg] at hf
  omega

def joined (v : C → Word) (i k : C) (q : Word) (j : ↥((univ : Finset C).erase i)) :=
  if j.val = k then q else v j

lemma joined_sum {R : Type} [AddCommMonoid R] {v : C → Word} {i k : C} (hik : i ≠ k)
    {q : Word} (M : Word → R) (hM : M q = M (v i) + M (v k)) :
    ∑ j, M (joined v i k q j) = ∑ j, M (v j) := by
  let S := (univ : Finset C).erase i
  have hk : k ∈ S := mem_erase.mpr ⟨hik.symm,mem_univ _⟩
  let F := fun j : C => M (if j = k then q else v j)
  change ∑ j : ↥S, F j = _
  rw [sum_coe_sort S,← add_sum_erase _ _ (mem_univ i),← add_sum_erase S F hk]
  change F k + _ = M (v i) + ∑ j ∈ S, M (v j)
  rw [← add_sum_erase S (fun j => M (v j)) hk,← add_assoc]
  congr 1
  · simp [F,hM]
  exact sum_congr rfl fun j hj => by simp [F,(mem_erase.mp hj).1]

end ElevenGeom.Anchor
end

open Finset
open scoped Classical
namespace ElevenGeom.Packet

variable {α β : Type}

def base : ℤ := 4294967296
def half : ℤ := 2147483648

def encode (s : List α) (f : α → ℤ) : ℤ :=
  s.foldr (fun x z => f x + base * z) 0

lemma encode_nil (f : α → ℤ) : encode [] f = 0 := rfl

lemma encode_cons (a : α) (s : List α) (f : α → ℤ) :
    encode (a :: s) f = f a + base * encode s f := rfl

lemma encode_append (s t : List α) (f : α → ℤ) :
    encode (s ++ t) f = encode s f + base^s.length * encode t f := by
  induction s with
  | nil => simp [encode_nil]
  | cons a s ih =>
      rw [List.cons_append,encode_cons,ih,encode_cons,List.length_cons,pow_succ]
      ring

lemma encode_add (s : List α) (f g : α → ℤ) :
    encode s (fun x => f x + g x) = encode s f + encode s g := by
  induction s with
  | nil => simp [encode_nil]
  | cons a s ih => rw [encode_cons,ih,encode_cons,encode_cons]; ring

lemma encode_smul (s : List α) (c : ℤ) (f : α → ℤ) :
    encode s (fun x => c * f x) = c * encode s f := by
  induction s with
  | nil => simp [encode_nil]
  | cons a s ih => rw [encode_cons,ih,encode_cons]; ring

lemma encode_map (s : List α) (g : α → β) (f : β → ℤ) :
    encode (s.map g) f = encode s (fun x => f (g x)) := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.map_cons,encode_cons,ih]; rfl

lemma encode_pos (s : List α) (f : α → ℤ) (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ encode s f := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
      rw [encode_cons]
      exact add_nonneg (h a (by simp)) (mul_nonneg (by decide) (ih
        (fun x hx => h x (List.mem_cons_of_mem a hx))))

def accepts (x mask : ℤ) : Bool := (x.toNat &&& mask.toNat) == mask.toNat

def high (x mask : ℤ) : Prop :=
  ∀ i : ℕ, mask.toNat.testBit i = true → x.toNat.testBit i = true

lemma high_of_accepts {x m : ℤ} (h : accepts x m = true) : high x m := by
  have he := beq_iff_eq.mp h
  intro i hi
  have hx := congrArg (fun n : ℕ => n.testBit i) he
  simp only [Nat.testBit_and,hi,Bool.and_true] at hx
  exact hx

lemma high_head {a x m : ℤ} (hm : 0 ≤ m) (hx : 0 ≤ x) (ha : |a| < half)
    (hh : high (a + half + base*x) (half + base*m)) : 0 ≤ a := by
  have ht := hh 31
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
      show (2:ℕ)^31 = 2147483648 by decide,decide_eq_true_eq,decide_eq_true_eq] at ht
  rw [abs_lt] at ha
  unfold half base at *
  omega

lemma high_tail {a x m : ℤ} (hm : 0 ≤ m) (hx : 0 ≤ x) (ha : |a| < half)
    (hh : high (a + half + base*x) (half + base*m)) : high x m := by
  intro i hi
  have ht := hh (32+i)
  rw [← Nat.testBit_shiftRight,← Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,show (2:ℕ)^32 = 4294967296 by decide] at ht
  have hm' : (half + base*m).toNat / 4294967296 = m.toNat := by
    unfold half base; omega
  have hx' : (a + half + base*x).toNat / 4294967296 = x.toNat := by
    rw [abs_lt] at ha
    unfold half base at *; omega
  rw [hm',hx'] at ht
  exact ht hi

lemma recover (s : List α) (f : α → ℤ) (hb : ∀ x ∈ s, |f x| < half)
    (h : high (encode s f + encode s (fun _ => half)) (encode s (fun _ => half))) :
    ∀ x ∈ s, 0 ≤ f x := by
  induction s with
  | nil => simp
  | cons a s ih =>
      have hb' (x) (hx : x ∈ s) := hb x (List.mem_cons_of_mem _ hx)
      have ha := hb a (by simp)
      have hm := encode_pos s (fun _ => half) (by intro x _; decide)
      have hp : 0 ≤ encode s f + encode s (fun _ => half) := by
        rw [← encode_add]
        exact encode_pos s _ (fun x hx => by
          have := abs_lt.mp (hb' x hx)
          omega)
      rw [encode_cons,encode_cons,show f a + base * encode s f + (half + base *
          encode s (fun _ => half)) = f a + half + base * (encode s f +
          encode s (fun _ => half)) by ring] at h
      intro x hx
      rcases List.mem_cons.mp hx with hxa|hxs
      · subst x
        exact high_head hm hp ha h
      exact ih hb' (high_tail hm hp ha h) x hxs

end ElevenGeom.Packet

open Finset
open scoped Classical
namespace ElevenGeom.Packet

variable {α β : Type}

structure Payload where
  value : ℤ
  bound : ℤ

def Good (p : Payload) (s : List α) (f : α → ℤ) : Prop :=
  encode s f = p.value ∧ ∀ x ∈ s, |f x| ≤ p.bound

def plus (p q : Payload) : Payload := ⟨p.value + q.value,p.bound + q.bound⟩

def scale (c : ℤ) (p : Payload) : Payload := ⟨c * p.value,|c| * p.bound⟩

def nil : Payload := ⟨0,0⟩
def single : Payload := ⟨1,1⟩

lemma good_nil (s : List α) : Good nil s (fun _ => 0) := by
  constructor
  · induction s with
    | nil => rfl
    | cons a s ih => rw [encode_cons,ih]; rfl
  intro x _
  exact le_rfl

lemma good_single (a : α) : Good single [a] (fun _ => 1) := by
  exact ⟨rfl,fun _ _ => le_rfl⟩

variable {s : List α} {p q : Payload} {f g : α → ℤ}

lemma Good.add (h : Good p s f) (k : Good q s g) :
    Good (plus p q) s (fun x => f x + g x) := by
  refine ⟨by rw [encode_add,h.1,k.1]; rfl,fun x hx => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (h.2 x hx) (k.2 x hx))

lemma Good.mul (c : ℤ) (h : Good p s f) :
    Good (scale c p) s (fun x => c * f x) := by
  refine ⟨by rw [encode_smul,h.1]; rfl,fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.2 x hx) (abs_nonneg c)

lemma Good.congr (h : Good p s f) (e : ∀ x, f x = g x) : Good p s g :=
  funext e ▸ h

def packetSum (s : List α) (v : α → Payload) := s.foldr (fun a t => plus (v a) t) nil

def valueSum (s : List α) (v : α → ℤ) := s.foldr (fun a t => v a + t) 0

lemma good_sum (as : List β) (v : β → Payload) (w : β → α → ℤ)
    (h : ∀ b, Good (v b) s (w b)) :
    Good (packetSum as v) s (fun x => valueSum as (fun b => w b x)) := by
  induction as with
  | nil => exact good_nil _
  | cons a as ih => exact (h a).add ih

def shift (n : ℕ) (z : ℤ) : ℤ :=
  if z < 0 then -((z.natAbs <<< (32*n) : ℕ) : ℤ) else ((z.natAbs <<< (32*n) : ℕ) : ℤ)

lemma shift_eq (n : ℕ) (z : ℤ) : shift n z = base^n * z := by
  have he : base = (2:ℤ)^32 := by decide
  simp only [shift,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,← he,
    Int.natCast_natAbs]
  split
  · rename_i h
    rw [abs_of_neg h]; ring
  rename_i h
  rw [abs_of_nonneg (not_lt.mp h)]; ring

def pref (xs : List α) (u : α → ℤ) (n : ℕ) (p : Payload) : Payload :=
  xs.foldr (fun x t => ⟨u x * p.value + shift n t.value, max (|u x| * p.bound) t.bound⟩) nil

def extend (xs : List α) (ys : List (List α)) :=
  xs.flatMap fun x => ys.map (x :: ·)

def tensor (u : α → ℤ) (v : List α → ℤ) : List α → ℤ
  | [] => 0
  | x :: y => u x * v y

lemma good_pref (xs : List α) (u : α → ℤ) {ys : List (List α)} {v : List α → ℤ}
    (h : Good p ys v) : Good (pref xs u ys.length p) (extend xs ys) (tensor u v) := by
  induction xs with
  | nil =>
      exact ⟨rfl,fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons x xs ih =>
      constructor
      · change encode (List.map (x :: ·) ys ++ extend xs ys) (tensor u v) =
          u x * p.value + shift ys.length (pref xs u ys.length p).value
        rw [encode_append,encode_map,List.length_map,ih.1,shift_eq]
        have he : (fun a => tensor u v (x :: a)) = fun a => u x * v a := rfl
        rw [he,encode_smul,h.1]
      intro y hy
      change _ ≤ max (|u x| * p.bound) (pref xs u ys.length p).bound
      change y ∈ List.map (x :: ·) ys ++ extend xs ys at hy
      rcases List.mem_append.mp hy with hm|hm
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
        rw [tensor,abs_mul]
        exact le_max_of_le_left (mul_le_mul_of_nonneg_left (h.2 z hz) (abs_nonneg _))
      exact le_max_of_le_right (ih.2 _ hm)

def check (q mask : Payload) : Bool :=
  decide (q.bound < half) && accepts (q.value + mask.value) mask.value

lemma check_sound {mask : Payload} (h : Good p s f) (hm : Good mask s (fun _ => half))
    (hc : check p mask = true) : ∀ x ∈ s, 0 ≤ f x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hb,ht⟩ := hc
  refine recover s f (fun x hx => lt_of_le_of_lt (h.2 x hx) hb) ?_
  rw [h.1,hm.1]
  exact high_of_accepts ht

end ElevenGeom.Packet

open Finset
open scoped Classical
namespace ElevenGeom.Twin
open Anchor

abbrev Slot := Triple ℕ
abbrev Pattern := List Slot
abbrev Factor := Slot → ℤ
abbrev Term := List Factor

structure Cell where
  n : ℕ
  a : K
  b : K
  slope : ℕ

abbrev Layout := List Cell

def grid : Layout → List Pattern
  | [] => [[]]
  | c :: L => Packet.extend (Anchor.choices c.n) (grid L)

def volume : Layout → ℕ
  | [] => 1
  | c :: L => (Anchor.choices c.n).length * volume L

lemma grid_length (L : Layout) : (grid L).length = volume L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
      rw [grid,volume,Packet.extend,List.length_flatMap]
      simp only [List.map_map,Function.comp_def,List.length_map,ih]
      induction Anchor.choices c.n with
      | nil => simp
      | cons a s ih' => simp [ih',add_mul,add_comm]

def one : Factor := fun _ => 1

def eval : Layout → Term → Pattern → ℤ
  | [], _, _ => 1
  | _ :: L, F, R => Packet.tensor (F.headD one) (eval L F.tail) R

def pack : Layout → Term → Packet.Payload
  | [], _ => Packet.single
  | c :: L, F => Packet.pref (Anchor.choices c.n) (F.headD one) (volume L) (pack L F.tail)

lemma pack_sound (L : Layout) (F : Term) :
    Packet.Good (pack L F) (grid L) (eval L F) := by
  induction L generalizing F with
  | nil => exact Packet.good_single []
  | cons c L ih =>
      rw [pack,grid,← grid_length]
      exact Packet.good_pref _ _ (ih F.tail)

lemma eval_one (L : Layout) {R : Pattern} (h : R.length = L.length) :
    eval L [] R = 1 := by
  induction L generalizing R with
  | nil => rfl
  | cons c L ih =>
      cases R with
      | nil => simp at h
      | cons x R => simpa [eval,Packet.tensor,one] using ih (by simpa using h : R.length = L.length)

lemma grid_lengths {L : Layout} {R : Pattern} (h : R ∈ grid L) :
    R.length = L.length := by
  induction L generalizing R with
  | nil =>
      have he : R=[] := by simpa [grid] using h
      simp [he]
  | cons c L ih =>
      obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      simp [ih hz]

lemma eval_one_grid (L : Layout) :
    Packet.Good (pack L []) (grid L) (fun _ => 1) := by
  have h := pack_sound L []
  constructor
  · refine Eq.trans ?_ h.1
    generalize he : grid L = s
    have hm : ∀ x ∈ s, eval L [] x = 1 := fun x hx =>
      eval_one L (grid_lengths (he.symm ▸ hx))
    clear he h
    induction s with
    | nil => rfl
    | cons a s ih =>
        rw [Packet.encode_cons,Packet.encode_cons,hm a (by simp),ih]
        exact fun x hx => hm x (List.mem_cons_of_mem _ hx)
  exact fun x hx => by rw [← eval_one L (grid_lengths hx)]; exact h.2 x hx

def mask (L : Layout) := Packet.scale Packet.half (pack L [])

lemma mask_sound (L : Layout) : Packet.Good (mask L) (grid L) (fun _ => Packet.half) := by
  simpa only [mask,mul_one] using Packet.Good.mul Packet.half (eval_one_grid L)

def pass (L : Layout) (p : Packet.Payload) := Packet.check p (mask L)

lemma pass_sound {L : Layout} {p : Packet.Payload} {f : Pattern → ℤ}
    (hp : Packet.Good p (grid L) f) (h : pass L p = true) :
    ∀ x ∈ grid L, 0 ≤ f x :=
  Packet.check_sound hp (mask_sound L) h

end ElevenGeom.Twin

open Finset
open scoped Classical
namespace ElevenGeom.Twin
open Anchor

abbrev Script := List (ℤ × Term)
abbrev Coeff := ℤ × List ℕ

def poly : ℕ → ℕ → ℕ → ℤ
  | k,u,0 => if k = u then 1 else 0
  | k,u,w+1 => -(poly k (u+1) w + poly k u w)

def basis (k : ℕ) (t : Slot) := poly k t.1 t.2.2

def term (g : Slot → Slot) (z : List ℕ) : Term := z.map fun k => basis k ∘ g

def orbitTerm (u : Coeff) : Script :=
  [(u.1,term id u.2),(-u.1,term reverse3 u.2),
   (u.1,term roll u.2),(-u.1,term (reverse3 ∘ roll) u.2),
   (u.1,term (roll ∘ roll) u.2),(-u.1,term (reverse3 ∘ roll ∘ roll) u.2)]

def evalTerms (L : Layout) (s : Script) (R : Pattern) :=
  Packet.valueSum s fun t => t.1 * eval L t.2 R

def packed (L : Layout) (s : Script) :=
  Packet.packetSum s fun t => Packet.scale t.1 (pack L t.2)

lemma packed_sound (L : Layout) (s : Script) :
    Packet.Good (packed L s) (grid L) (evalTerms L s) :=
  Packet.good_sum s (fun t => Packet.scale t.1 (pack L t.2)) (fun t R => t.1 * eval L t.2 R)
    (fun t => Packet.Good.mul _ (pack_sound L t.2))

def taxes : Layout → Script
  | [] => []
  | c :: L => (c.slope,[(fun d => (links3 d : ℤ))]) ::
    (taxes L).map (fun t => (t.1,one :: t.2))

def exactColor (a : K) (c : Cell) (r : Slot) : ℤ := if at3 r a = c.n then 1 else 0
def almostColor (a : K) (c : Cell) (r : Slot) : ℤ := if at3 r a + 1 = c.n then 1 else 0

def correct (z : Cell → K) (L : Layout) : Term := L.map fun c => exactColor (z c) c

def neighbors (z : Cell → K) : Layout → List Term
  | [] => []
  | c :: L => (almostColor (z c) c :: correct z L) ::
      (neighbors z L).map (fun t => exactColor (z c) c :: t)

def rescue (z : Cell → K) (L : Layout) : Script :=
  ([0,1,2] : List K).flatMap fun c =>
    let y := fun b => z b + c
    let x := fun b => - z b + c
    (correct x L :: correct y L :: neighbors y L).map fun u => (1000000,u)

structure Witness where
  layout : Layout
  coeffs : List Coeff
  constant : ℤ

def core (u : Witness) : Script := u.coeffs.flatMap orbitTerm

def positivePacket (u : Witness) : Packet.Payload :=
  let L := u.layout
  Packet.plus (Packet.scale 2 (packed L (core u)))
    (Packet.plus (Packet.scale (2*u.constant) (pack L []))
      (packed L (taxes L ++ rescue Cell.a L ++ rescue Cell.b L)))

def certify (u : Witness) := pass u.layout (positivePacket u)

end ElevenGeom.Twin

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

def Bal (f : Word → ℤ) : Prop := ∀ q i, ∑ c, f (Function.update q i c) = 0

def alternator (f : Word → ℤ) (q : Word) :=
  ∑ c : K, (f (Anchor.move q c) - f (Anchor.move (-q) c))

def Cycle (v : C → Word) : Prop :=
  ∀ f : Word → ℤ, Bal f → ∑ j, alternator f (v j) = 0

lemma alt_neg (f : Word → ℤ) (q : Word) :
    alternator f (-q) = -alternator f q := by
  simp only [alternator,neg_neg,← Finset.sum_neg_distrib,neg_sub]

lemma alt_move (f : Word → ℤ) (q : Word) (b : K) :
    alternator f (Anchor.move q b) = alternator f q := by
  have he (w : Word) (d : K) :
      (∑ c, f (Anchor.move w (d+c))) = ∑ c, f (Anchor.move w c) :=
    Equiv.sum_comp (Equiv.addLeft d) (fun c => f (Anchor.move w c))
  simp only [alternator,neg_move,move_add,sum_sub_distrib,he]

lemma alt_turn (f : Word → ℤ) (q : Word) {r : ℤ} (hr : r = 1 ∨ r = -1) (b : K) :
    alternator f (turn r b q) = r * alternator f q := by
  have h : turn r b q = Anchor.move (fun i => (r : K)*q i) b := rfl
  rw [h,alt_move]
  rcases hr with h|h
  · simp [h]
  simp only [h,Int.cast_neg,Int.cast_one,neg_one_mul]
  exact alt_neg _ _

lemma bal_turn {f : Word → ℤ} (h : Bal f) (q : Word) (i : X)
    {r : ℤ} (hr : r = 1 ∨ r = -1) (b : K) :
    ∑ c, f (turn r b (Function.update q i c)) = 0 := by
  let g := fun c : K => (r : K)*c+b
  have hbij : Function.Bijective g := by
    apply Finite.injective_iff_bijective.mp
    exact fun x y he => mul_left_cancel₀ (show (r : K) ≠ 0 by
      rcases hr with h|h <;> simp [h]) (add_right_cancel he)
  have he (c : K) : turn r b (Function.update q i c) =
      Function.update (turn r b q) i (g c) := by
    funext j
    by_cases hij : j = i
    · simp [turn,g,hij]
    simp [turn,hij]
  simp only [he]
  exact (Equiv.sum_comp (Equiv.ofBijective _ hbij)
    (fun c => f (Function.update (turn r b q) i c))).trans (h _ _)

lemma bal_alternator {f : Word → ℤ} (h : Bal f) : Bal (alternator f) := by
  intro q i
  have h1 (q : Word) (b : K) : Anchor.move q b = turn 1 b q := by funext j; simp [turn,Anchor.move]
  have h2 (q : Word) (b : K) : Anchor.move (-q) b = turn (-1) b q := by funext j; simp [turn,Anchor.move]
  unfold alternator
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_sub_distrib]
  simp only [h2,h1,bal_turn h _ _ (r := 1) (Or.inl rfl),bal_turn h _ _ (r := -1)
    (Or.inr rfl),sub_self]

lemma geometry_cycle {P : Map11} (hp : Generic P) {r : ℤ} (hr : r = 1 ∨ r = -1) (b : K) :
    Cycle (rotate P r b) := by
  intro f hf
  let u := fun q : Word => mass P q * alternator f q
  have hu (q : Word) (c : K) : u (fun i => q i + c) = u q := by
    simp only [u,mass,wt_shift,show alternator f (fun i => q i + c) = alternator f q from
      alt_move f q c]
  have hn (q : Word) : u (-q) = u q := by
    simp only [u,mass_neg,alt_neg,neg_mul_neg]
  have hz (q : Word) (hf : ¬ SignedTV.feasible (SignedTV.cloud P q)) : u q = 0 := by
    simp [u,mass_eq,hf]
  have h : ∑ q, u q = 0 := balanced_int hp _ (bal_alternator hf)
  rw [unroot u hu none,regroup hp u hn hz] at h
  have hx : ∑ j : ↥(pool P), u (rep P j) = 0 := by omega
  refine Eq.trans (b := r * ∑ j : ↥(pool P), u (rep P j)) ?_ (by rw [hx,mul_zero])
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [rotate,alt_turn _ _ (turn_unit hr (signs_unit hp j)),mul_assoc]
    rfl

lemma Cycle.shift {v : C → Word} (h : Cycle v) {r : ℤ} (hr : r=1 ∨ r= -1)
    (b : C → K) : Cycle (fun j => turn r (b j) (v j)) := by
  intro f hf
  simp only [alt_turn _ _ hr,← Finset.mul_sum,h _ hf,mul_zero]

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

def fiber (p q : Word) (c : Cell) :=
  univ.filter fun i => p i = c.a ∧ q i = c.b

def onSet (S : Finset X) (w : Word) := triple fun j => (S.filter fun i => w i = j).card

def pattern (p q : Word) (L : Layout) (w : Word) :=
  L.map fun c => onSet (fiber p q c) w

lemma onSet_total (S : Finset X) (w : Word) : tot (onSet S w) = S.card := by
  have h := card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=w) (fun _ _ => mem_univ _)
  rw [sum3] at h
  exact h.symm

lemma onSet_at3 (S : Finset X) (w : Word) (a : K) :
    at3 (onSet S w) a = (S.filter fun i => w i = a).card :=
  at3_triple _ _

def many (L : Layout) (a b : K) :=
  (L.filter (fun c => decide (a=c.a ∧ b=c.b))).length

def tab (L : Layout) : Table ℕ :=
  triple fun a => triple fun b => ((L.filter
    (fun c => decide (a=c.a ∧ b=c.b))).map Cell.n).sum

def valid (L : Layout) : Bool :=
  L.all (fun c => matrix3 (tab L) c.a c.b == c.n) &&
    decide (∀ a b : K, matrix3 (tab L) a b ≠ 0 → many L a b = 1)

structure Fits (L : Layout) (p q : Word) : Prop where
  size : ∀ c ∈ L, (fiber p q c).card = c.n
  cover : ∀ i, many L (p i) (q i) = 1

lemma fits_of_valid {L : Layout} {p q : Word} (hv : valid L = true)
    (ht : tab L = cross p q) : Fits L p q := by
  have hh (a b : K) : matrix3 (tab L) a b = entry p q a b := by
    rw [ht,matrix3,cross,at3_triple,at3_triple]
  simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,hh] at hv
  exact ⟨fun c hc => hv.1 c hc,fun i => hv.2 _ _ (card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩).ne'⟩

lemma pattern_mem {L : Layout} {p q : Word}
    (hs : ∀ c ∈ L, (fiber p q c).card = c.n) (w : Word) : pattern p q L w ∈ grid L := by
  induction L with
  | nil => simp [grid,pattern]
  | cons c L ih =>
      refine List.mem_flatMap.mpr ⟨onSet (fiber p q c) w,
        choices_complete _ ((onSet_total _ _).trans (hs c (by simp))),?_⟩
      exact List.mem_map.mpr ⟨pattern p q L w,ih
        (fun d hd => hs d (List.mem_cons_of_mem _ hd)),rfl⟩

lemma pattern_length (p q : Word) (L : Layout) (w : Word) :
    (pattern p q L w).length = L.length := List.length_map _

lemma onSet_not_mem {S : Finset X} {i : X} (hi : i ∉ S) (w : Word) (a : K) :
    onSet S (Function.update w i a) = onSet S w := by
  have h (j : K) : S.filter (fun k => Function.update w i a k = j) =
      S.filter (fun k => w k = j) := by
    ext k
    simp only [mem_filter]
    exact and_congr_right fun hk => by rw [Function.update_of_ne
      (show k ≠ i from fun he => hi (he ▸ hk))]
  simp only [onSet,h]

lemma onSet_insert {S : Finset X} {i : X} (hi : i ∈ S) (w : Word) (a j : K) :
    ((S.filter fun k => Function.update w i a k = j).card) =
      ((S.erase i).filter (fun k => w k = j)).card + (if a = j then 1 else 0) := by
  have h : S.filter (fun k => Function.update w i a k = j) =
      ((S.erase i).filter (fun k => w k = j)) ∪ (if a=j then {i} else ∅) := by
    ext k
    by_cases hk : k = i
    · by_cases h : a=j <;> simp [hk,hi,h]
    by_cases h : a=j <;> simp [hk,h]
  rw [h,card_union_of_disjoint]
  · split <;> simp
  split <;> simp

lemma basis_bal {S : Finset X} {i : X} (hi : i ∈ S) (w : Word) (k : ℕ) :
    ∑ c : K, basis k (onSet S (Function.update w i c)) = 0 := by
  rw [sum3]
  simp only [basis,onSet,triple,onSet_insert hi]
  have h01 : (0:K) ≠ 1 := by decide
  have h02 : (0:K) ≠ 2 := by decide
  have h12 : (1:K) ≠ 2 := by decide
  simp only [ite_eq_left rfl,ite_eq_right h01.symm,ite_eq_right h02,ite_eq_right h12,
    ite_eq_right h02.symm,ite_true,add_zero]
  rw [poly]
  ring

lemma many_step (c : Cell) (L : Layout) (a b : K) :
    many (c::L) a b = (if a=c.a ∧ b=c.b then 1 else 0) + many L a b := by
  by_cases h : a=c.a ∧ b=c.b
  · simp [many,h.1,h.2,add_comm]
  simp [many,h]

lemma pattern_same {p q : Word} {i : X} {L : Layout} (h : many L (p i) (q i) = 0)
    (w : Word) (a : K) : pattern p q L (Function.update w i a) = pattern p q L w := by
  induction L with
  | nil => rfl
  | cons c L ih =>
      rw [many_step] at h
      have hi : i ∉ fiber p q c := by
        simp only [fiber,mem_filter,mem_univ,true_and]
        intro he
        rw [ite_eq_left he] at h
        omega
      have ht : many L (p i) (q i)=0 := by omega
      exact congrArg₂ List.cons (onSet_not_mem hi w a) (ih ht)

lemma term_bal_at {p q : Word} {i : X} {L : Layout} {z : List ℕ}
    (hs : many L (p i) (q i) = 1) (hz : z.length = L.length) (w : Word) :
    ∑ c, eval L (term id z) (pattern p q L (Function.update w i c)) = 0 := by
  induction L generalizing z with
  | nil => simp [many] at hs
  | cons b L ih =>
      cases z with
      | nil => simp at hz
      | cons k z =>
          rw [many_step] at hs
          have hf (c : K) : eval (b::L) (term id (k::z))
              (pattern p q (b::L) (Function.update w i c)) =
              basis k (onSet (fiber p q b) (Function.update w i c)) *
              eval L (term id z) (pattern p q L (Function.update w i c)) := rfl
          simp only [hf]
          by_cases hi : p i=b.a ∧ q i=b.b
          · rw [ite_eq_left hi] at hs
            have hm : i ∈ fiber p q b := mem_filter.mpr ⟨mem_univ _,hi⟩
            have ht : many L (p i) (q i) = 0 := by omega
            simp only [pattern_same ht,← Finset.sum_mul,basis_bal hm,zero_mul]
          rw [ite_eq_right hi,zero_add] at hs
          have hn : i ∉ fiber p q b := fun h => hi (mem_filter.mp h).2
          simp only [onSet_not_mem hn,← Finset.mul_sum,ih hs (show z.length=L.length by
            simpa using hz),mul_zero]

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

lemma eval_change (p q : Word) (L : Layout) (z : List ℕ)
    (x y : Word) (g : Slot → Slot) (h : ∀ S : Finset X, onSet S y = g (onSet S x)) :
    eval L (term id z) (pattern p q L y) = eval L (term g z) (pattern p q L x) := by
  induction L generalizing z with
  | nil => rfl
  | cons c L ih =>
      cases z with
      | nil =>
          simp only [term,List.map_nil]
          rw [eval_one _ (pattern_length _ _ _ _),eval_one _ (pattern_length _ _ _ _)]
      | cons k z =>
          change basis k (onSet (fiber p q c) y) * eval L (term id z) (pattern p q L y) =
            basis k (g (onSet (fiber p q c) x)) * eval L (term g z) (pattern p q L x)
          rw [h,ih]

lemma set_move (S : Finset X) (w : Word) (c : K) :
    onSet S (Anchor.move w c) =
    triple (fun d => at3 (onSet S w) (d-c)) := by
  have he (d : K) : S.filter (fun i => Anchor.move w c i=d) =
      S.filter (fun i => w i=d-c) := by
    ext i
    rw [mem_filter,mem_filter,eq_sub_iff_add_eq]
    rfl
  change triple (fun d => (S.filter (fun i => Anchor.move w c i=d)).card) = _
  simp only [triple,he,onSet_at3]

lemma set_negmove (S : Finset X) (w : Word) (c : K) :
    onSet S (Anchor.move (-w) c) =
    triple (fun d => at3 (onSet S w) (c-d)) := by
  have he (d : K) : S.filter (fun i => Anchor.move (-w) c i=d) =
      S.filter (fun i => w i=c-d) := by
    ext i
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      (show ∀ x y z : K, -x+y=z ↔ x=y-z by decide) _ _ _
  change triple (fun d => (S.filter (fun i => Anchor.move (-w) c i=d)).card) = _
  simp only [triple,he,onSet_at3]

lemma orbit_eval (p q : Word) (L : Layout) (u : Coeff) (w : Word) :
    evalTerms L (orbitTerm u) (pattern p q L w) =
      u.1 * alternator (fun y => eval L (term id u.2) (pattern p q L y)) w := by
  have he (c : K) := eval_change p q L u.2 w (Anchor.move w c)
    (fun d => triple fun a => at3 d (a-c)) (fun S => set_move S w c)
  have ho (c : K) := eval_change p q L u.2 w (Anchor.move (-w) c)
    (fun d => triple fun a => at3 d (c-a)) (fun S => set_negmove S w c)
  rw [alternator,sum3]
  have he0 : (fun d : Slot => triple fun a => at3 d (a-0)) = id := rfl
  have he1 : (fun d : Slot => triple fun a => at3 d (a-1)) = roll ∘ roll := rfl
  have he2 : (fun d : Slot => triple fun a => at3 d (a-2)) = roll := rfl
  have ho0 : (fun d : Slot => triple fun a => at3 d (0-a)) = reverse3 := rfl
  have ho1 : (fun d : Slot => triple fun a => at3 d (1-a)) = reverse3 ∘ roll := rfl
  have ho2 : (fun d : Slot => triple fun a => at3 d (2-a)) = reverse3 ∘ roll ∘ roll := rfl
  rw [he 0,he 1,he 2,ho 0,ho 1,ho 2,he0,he1,he2,ho0,ho1,ho2]
  simp only [evalTerms,Packet.valueSum,orbitTerm,List.foldr_cons,List.foldr_nil]
  ring

lemma sum_append (L : Layout) (f g : Script) (R : Pattern) :
    evalTerms L (f ++ g) R = evalTerms L f R + evalTerms L g R := by
  induction f with
  | nil => exact (zero_add _).symm
  | cons u f ih =>
      change u.1 * eval L u.2 R + evalTerms L (f ++ g) R =
        u.1 * eval L u.2 R + evalTerms L f R + evalTerms L g R
      rw [ih,add_assoc]

lemma coefficient_zero {v : C → Word} (h : Cycle v) {L : Layout} {p q : Word}
    (hf : Fits L p q) (u : Coeff) (hu : u.2.length = L.length) :
    ∑ j, evalTerms L (orbitTerm u) (pattern p q L (v j)) = 0 := by
  simp only [orbit_eval,← Finset.mul_sum]
  rw [h _ (fun w i => term_bal_at (hf.cover i) hu w),mul_zero]

lemma core_zero {v : C → Word} (h : Cycle v) {p q : Word} (u : Witness)
    (hf : Fits u.layout p q) (hu : ∀ c ∈ u.coeffs, c.2.length = u.layout.length) :
    ∑ j, evalTerms u.layout (core u) (pattern p q u.layout (v j)) = 0 := by
  unfold core
  generalize hx : u.coeffs = cs at *
  clear hx
  induction cs with
  | nil => exact sum_const_zero
  | cons c cs ih =>
      rw [List.flatMap_cons]
      simp only [sum_append,sum_add_distrib,coefficient_zero h hf c (hu c (by simp)),zero_add]
      apply ih
      · exact fun d hd => hu d (List.mem_cons_of_mem c hd)

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

lemma terms_cons (c : Cell) (L : Layout) (s : Script) (d : Slot) (R : Pattern) :
    evalTerms (c::L) (s.map (fun t => (t.1,one::t.2))) (d::R) = evalTerms L s R := by
  induction s with
  | nil => rfl
  | cons t s ih =>
      simp only [evalTerms,Packet.valueSum,List.map_cons,List.foldr_cons,eval,
        List.headD_cons,List.tail_cons,Packet.tensor,one,one_mul] at *
      exact congrArg (_ + ·) ih

lemma taxes_cons (p q w : Word) (c : Cell) (L : Layout) :
    evalTerms (c::L) (taxes (c::L)) (pattern p q (c::L) w) =
      (c.slope : ℤ) * (links3 (onSet (fiber p q c) w) : ℤ) +
        evalTerms L (taxes L) (pattern p q L w) := by
  change (c.slope : ℤ) * (↑(links3 (onSet (fiber p q c) w)) * eval L [] (pattern p q L w)) +
    evalTerms (c::L) ((taxes L).map (fun t => (t.1,one::t.2)))
      (onSet (fiber p q c) w :: pattern p q L w) = _
  rw [eval_one _ (pattern_length _ _ _ _),mul_one,terms_cons]

lemma links_onSet (S : Finset X) (w : Word) :
    links3 (onSet S w) =
      ∑ i ∈ S, ∑ a ∈ S.erase i, if w a = w i then 1 else 0 := by
  let n := fun c : K => (S.filter (fun a => w a = c)).card
  have he (i : X) (hi : i ∈ S) :
      (∑ a ∈ S.erase i, if w a = w i then 1 else 0) = n (w i) - 1 := by
    have hm := add_sum_erase S (fun a => if w a = w i then (1:ℕ) else 0) hi
    simp only [ite_eq_left rfl,ite_true,sum_boole,Nat.cast_id] at hm
    unfold n
    rw [sum_boole,Nat.cast_id,← hm,Nat.add_sub_cancel_left]
  rw [sum_congr rfl he]
  rw [← sum_fiberwise_of_maps_to (g := w) (t := univ)
    (fun _ _ => mem_univ _) (fun i => n (w i)-1)]
  have hf (c : K) :
      (∑ i ∈ S.filter (fun a => w a = c), (n (w i)-1)) = links (n c) := by
    refine Eq.trans (b := ∑ _i ∈ S.filter (fun a => w a = c), (n c-1)) ?_ ?_
    · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [sum_const,smul_eq_mul]
    rfl
  simp only [hf,sum3]
  rfl

def others (k l : C) := (univ.erase k).erase l

lemma others_card {k l : C} (hkl : k ≠ l) (hc : Fintype.card C = 13) :
    (others k l).card = 11 := by
  rw [others,card_erase_of_mem (mem_erase.mpr ⟨hkl.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,hc]

lemma others_sum {R : Type} [AddCommMonoid R] (f : C → R) {k l : C} (hkl : k ≠ l) :
    ∑ j, f j = f k + (f l + ∑ j ∈ others k l, f j) := by
  rw [← add_sum_erase _ _ (mem_univ k),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hkl.symm,mem_univ _⟩)]
  rfl

lemma block_links {v : C → Word} (h : Profile v) (hc : Fintype.card C = 13)
    {k l : C} (hkl : k ≠ l) (b : Cell) :
    ∑ j ∈ others k l, links3 (onSet (fiber (v k) (v l) b) (v j)) ≤
      3 * links (fiber (v k) (v l) b).card := by
  let s := fiber (v k) (v l) b
  have he (i : X) (hi : i ∈ s) (a : X) (ha : a ∈ s.erase i) :
      (∑ j ∈ others k l, if v j a = v j i then 1 else 0) ≤ 3 := by
    have hl := h.law.distance (mem_erase.mp ha).1
    have hu : (univ.filter (fun j => v j a = v j i)).card + gap v a i = 13 := by
      rw [gap,card_filter_add_card_filter_not,card_univ,hc]
    have hs := others_sum (fun j => if v j a = v j i then (1 : ℕ) else 0) hkl
    have hp := (mem_filter.mp (mem_erase.mp ha).2).2
    have hx := (mem_filter.mp hi).2
    rw [ite_eq_left (hp.1.trans hx.1.symm),ite_eq_left (hp.2.trans hx.2.symm),
      sum_boole,Nat.cast_id] at hs
    omega
  simp only [links_onSet]
  rw [sum_comm]
  have hm : (∑ i ∈ s, ∑ _a ∈ s.erase i, (3:ℕ)) = 3 * links s.card := by
    have hr (i : X) (hi : i ∈ s) :
        (∑ _a ∈ s.erase i, (3:ℕ)) = (s.card-1)*3 := by
      rw [sum_const,card_erase_of_mem hi,smul_eq_mul]
    rw [sum_congr rfl hr,sum_const,smul_eq_mul,links]
    ring
  refine le_trans ?_ hm.le
  exact sum_le_sum fun i hi => by rw [sum_comm]; exact sum_le_sum (he i hi)

def load : Layout → ℤ
  | [] => 0
  | c::L => (c.slope : ℤ) * links c.n + load L

lemma tax_bound {v : C → Word} (h : Profile v) (hc : Fintype.card C = 13)
    {k l : C} (hkl : k ≠ l) {L : Layout}
    (hs : ∀ c ∈ L, (fiber (v k) (v l) c).card = c.n) :
    ∑ j ∈ others k l, evalTerms L (taxes L) (pattern (v k) (v l) L (v j)) ≤ 3 * load L := by
  induction L with
  | nil =>
      change (∑ _j ∈ others k l, (0:ℤ)) ≤ 3 * 0
      simp
  | cons c L ih =>
      have hb := block_links h hc hkl c
      rw [hs c (by simp)] at hb
      have hh : (∑ j ∈ others k l,
          (links3 (onSet (fiber (v k) (v l) c) (v j)) : ℤ)) ≤ 3 * (links c.n : ℤ) := by
        exact_mod_cast hb
      have hm := mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg c.slope)
      have hr := ih fun d hd => hs d (List.mem_cons_of_mem _ hd)
      simp only [taxes_cons,sum_add_distrib,← Finset.mul_sum,load]
      linarith only [hm,hr]

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

def matched (p q w : Word) (z : Cell → K) (c : Cell) :=
  at3 (onSet (fiber p q c) w) (z c)

lemma correct_eq {p q w : Word} {z : Cell → K} {L : Layout}
    (h : eval L (correct z L) (pattern p q L w) ≠ 0) :
    ∀ c ∈ L, matched p q w z c = c.n := by
  induction L with
  | nil => simp
  | cons c L ih =>
      change exactColor (z c) c (onSet (fiber p q c) w) *
        eval L (correct z L) (pattern p q L w) ≠ 0 at h
      obtain ⟨he,ht⟩ := mul_ne_zero_iff.mp h
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hr
      · by_contra hbad
        exact he (ite_eq_right hbad)
      exact ih ht b hr

lemma neighbors_eq {p q w : Word} {z : Cell → K} {L : Layout} {u : Term}
    (hu : u ∈ neighbors z L)
    (h : eval L u (pattern p q L w) ≠ 0) :
    ∃ c ∈ L, matched p q w z c + 1 = c.n ∧
      ∀ b ∈ L, b ≠ c → matched p q w z b = b.n := by
  induction L generalizing u with
  | nil => simp [neighbors] at hu
  | cons c L ih =>
      rw [neighbors,List.mem_cons] at hu
      rcases hu with rfl|ht
      · change almostColor (z c) c (onSet (fiber p q c) w) *
            eval L (correct z L) (pattern p q L w) ≠ 0 at h
        obtain ⟨he,hr⟩ := mul_ne_zero_iff.mp h
        refine ⟨c,List.mem_cons_self,?_,fun b hb hbc => ?_⟩
        · by_contra hbad
          exact he (ite_eq_right hbad)
        exact correct_eq hr b ((List.mem_cons.mp hb).resolve_left hbc)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      change exactColor (z c) c (onSet (fiber p q c) w) *
        eval L v (pattern p q L w) ≠ 0 at h
      obtain ⟨he,hr⟩ := mul_ne_zero_iff.mp h
      obtain ⟨a,ha,ha',hx⟩ := ih hv hr
      refine ⟨a,List.mem_cons_of_mem _ ha,ha',fun b hb hba => ?_⟩
      rcases List.mem_cons.mp hb with rfl|hbt
      · by_contra hbad
        exact he (ite_eq_right hbad)
      exact hx b hbt hba

lemma Fits.exists {L : Layout} {p q : Word} (h : Fits L p q) (i : X) :
    ∃ c ∈ L, i ∈ fiber p q c := by
  let S := L.filter (fun c => decide (p i=c.a ∧ q i=c.b))
  have hs : S.length = 1 := h.cover i
  obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos (show 0 < S.length by omega)
  obtain ⟨ht,hu⟩ := List.mem_filter.mp hc
  exact ⟨c,ht,mem_filter.mpr ⟨mem_univ _,of_decide_eq_true hu⟩⟩

def reads (p q x : Word) (z : Cell → K) :=
  ∀ c i, i ∈ fiber p q c → x i = z c

lemma Fits.match_at {L : Layout} {p q : Word} (h : Fits L p q)
    {w x : Word} {z : Cell → K} (hx : reads p q x z)
    {c : Cell} (hc : c ∈ L) (he : matched p q w z c = c.n)
    (i : X) (hi : i ∈ fiber p q c) : w i = x i := by
  rw [matched,onSet_at3,← h.size c hc] at he
  have hset := eq_of_subset_of_card_le (filter_subset (fun i => w i = z c) (fiber p q c)) he.ge
  rw [hx c i hi]
  exact (mem_filter.mp (show i ∈ (fiber p q c).filter (fun i => w i = z c) by
    rw [hset]; exact hi)).2

lemma correct_zero {L : Layout} {p q : Word} (h : Fits L p q)
    {w x : Word} {z : Cell → K} (hx : reads p q x z) (hd : same w x ≤ 10) :
    eval L (correct z L) (pattern p q L w) = 0 := by
  by_contra he
  have heq : w = x := by
    funext i
    obtain ⟨c,hc,hi⟩ := h.exists i
    exact h.match_at hx hc (correct_eq he c hc) i hi
  simp [heq,same,cardX] at hd

lemma neighbors_zero {L : Layout} {p q : Word} (h : Fits L p q)
    {w x : Word} {z : Cell → K} (hx : reads p q x z) (hd : same w x ≤ 9)
    {u : Term} (hu : u ∈ neighbors z L) : eval L u (pattern p q L w) = 0 := by
  by_contra he
  obtain ⟨c,hc,ha,hb⟩ := neighbors_eq hu he
  rw [matched,onSet_at3,← h.size c hc] at ha
  let S := fiber p q c
  have hs : (S.filter (fun i => w i ≠ z c)).card = 1 := by
    have hh := card_filter_add_card_filter_not (s := S) (fun i => w i = z c)
    change (S.filter (fun i => w i = z c)).card + 1 = S.card at ha
    exact Nat.add_left_cancel (hh.trans ha.symm)
  have hsub : univ.filter (fun i => w i ≠ x i) ⊆ S.filter (fun i => w i ≠ z c) := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    obtain ⟨b,hm,hi'⟩ := h.exists i
    have hbc : b = c := by
      by_contra hbad
      exact hne (h.match_at hx hm (hb b hm hbad) i hi')
    subst b
    exact mem_filter.mpr ⟨hi',by rw [← hx c i hi']; exact hne⟩
  have hle := card_le_card hsub
  have hh : same w x + (univ.filter (fun i => w i ≠ x i)).card = 11 := by
    rw [same,card_filter_add_card_filter_not,card_univ,cardX]
  omega

structure Far (w x : Word) : Prop where
  pos : ∀ c, same w (Anchor.move x c) ≤ 9
  neg : ∀ c, same w (Anchor.move (-x) c) ≤ 10

lemma evalTerms_zero {s : Script} {L : Layout} {R : Pattern}
    (h : ∀ t ∈ s, eval L t.2 R = 0) : evalTerms L s R = 0 := by
  induction s with
  | nil => rfl
  | cons t s ih =>
      change t.1 * eval L t.2 R + evalTerms L s R = 0
      rw [h t List.mem_cons_self,ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),
        mul_zero,add_zero]

lemma rescue_zero {L : Layout} {p q : Word} (h : Fits L p q)
    {w x : Word} {z : Cell → K} (hx : reads p q x z) (hd : Far w x) :
    evalTerms L (rescue z L) (pattern p q L w) = 0 := by
  apply evalTerms_zero
  intro t ht
  obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
  have hp : reads p q (Anchor.move x c) (fun b => z b + c) := by
    intro b i hi
    simp only [Anchor.move,hx b i hi]
  have hn : reads p q (Anchor.move (-x) c) (fun b => -z b + c) := by
    intro b i hi
    simp only [Anchor.move,Pi.neg_apply,hx b i hi]
  rcases List.mem_cons.mp hu with rfl|ht
  · exact correct_zero h hn (hd.neg c)
  rcases List.mem_cons.mp ht with rfl|ht
  · exact correct_zero h hp (le_trans (hd.pos c) (by decide))
  exact neighbors_zero h hp (hd.pos c) ht

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

def image (L : Layout) (z : Cell → K) :=
  L.map fun b => triple fun a => if z b = a then b.n else 0

lemma pattern_image {p q : Word} {L : Layout} (h : Fits L p q) {x : Word}
    {z : Cell → K} (hx : reads p q x z) : pattern p q L x = image L z := by
  unfold pattern image
  refine List.map_congr_left fun b hb => ?_
  unfold onSet
  congr 1
  funext a
  have he : (fiber p q b).filter (fun i => x i = a) =
      if z b = a then fiber p q b else ∅ := by
    ext i
    split
    · rename_i he
      exact mem_filter.trans ⟨fun hi => hi.1,fun hi => ⟨hi,(hx b i hi).trans he⟩⟩
    rename_i he
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun hi => he ((hx b i hi.1).symm.trans hi.2)
  rw [he]
  split
  · exact h.size _ hb
  rfl

lemma reads_a (p q : Word) : reads p q p Cell.a :=
  fun _ _ hi => (mem_filter.mp hi).2.1

lemma reads_b (p q : Word) : reads p q q Cell.b :=
  fun _ _ hi => (mem_filter.mp hi).2.2

def steep (u : Witness) : Bool :=
  valid u.layout &&
  u.coeffs.all (fun t => t.2.length == u.layout.length) &&
  decide (3 * load u.layout + 22 * u.constant <
    2 * (evalTerms u.layout (core u) (image u.layout Cell.a) +
      evalTerms u.layout (core u) (image u.layout Cell.b)))

def gain (u : Witness) (R : Pattern) :=
  2 * evalTerms u.layout (core u) R + (2 * u.constant * 1 +
    evalTerms u.layout (taxes u.layout ++ rescue Cell.a u.layout ++ rescue Cell.b u.layout) R)

lemma gain_sound (u : Witness) :
    Packet.Good (positivePacket u) (grid u.layout) (gain u) :=
  (Packet.Good.mul _ (packed_sound _ _)).add
    ((Packet.Good.mul _ (eval_one_grid _)).add (packed_sound _ _))

lemma positive {p q w : Word} {u : Witness} (hf : Fits u.layout p q)
    (hp : Far w p) (hq : Far w q) (h : certify u = true) :
    0 ≤ 2 * evalTerms u.layout (core u) (pattern p q u.layout w) +
      (2 * u.constant + evalTerms u.layout (taxes u.layout) (pattern p q u.layout w)) := by
  have hb := pass_sound (gain_sound u) h _ (pattern_mem hf.size w)
  simp only [gain,sum_append,rescue_zero hf (reads_a _ _) hp,rescue_zero hf (reads_b _ _) hq, add_zero,mul_one] at hb
  exact hb

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

def Ordered (q : Word) := Anchor.count q 1 ≤ Anchor.count q 0 ∧
  Anchor.count q 2 ≤ Anchor.count q 1

lemma orderable (p : Word) :
    ∃ (r : ℤ) (b : K), (r = 1 ∨ r = -1) ∧ Ordered (turn r b p) := by
  have hm (r : ℤ) (b : K) (hr : r = 1 ∨ r = -1)
      (h1 : Anchor.count p ((r : K) * (1 - b)) ≤ Anchor.count p ((r : K) * (0 - b)))
      (h2 : Anchor.count p ((r : K) * (2 - b)) ≤ Anchor.count p ((r : K) * (1 - b))) :
      ∃ (r : ℤ) (b : K), (r = 1 ∨ r = -1) ∧ Ordered (turn r b p) := by
    exact ⟨r,b,hr,by simp only [Ordered,count_turn hr]; exact ⟨h1,h2⟩⟩
  have he :
      (Anchor.count p 1 ≤ Anchor.count p 0 ∧ Anchor.count p 2 ≤ Anchor.count p 1) ∨
      (Anchor.count p 2 ≤ Anchor.count p 0 ∧ Anchor.count p 1 ≤ Anchor.count p 2) ∨
      (Anchor.count p 2 ≤ Anchor.count p 1 ∧ Anchor.count p 0 ≤ Anchor.count p 2) ∨
      (Anchor.count p 0 ≤ Anchor.count p 1 ∧ Anchor.count p 2 ≤ Anchor.count p 0) ∨
      (Anchor.count p 0 ≤ Anchor.count p 2 ∧ Anchor.count p 1 ≤ Anchor.count p 0) ∨
      (Anchor.count p 1 ≤ Anchor.count p 2 ∧ Anchor.count p 0 ≤ Anchor.count p 1) := by omega
  rcases he with h|h|h|h|h|h
  · exact hm 1 0 (Or.inl rfl) h.1 h.2
  · exact hm (-1) 0 (Or.inr rfl) h.1 h.2
  · exact hm 1 2 (Or.inl rfl) h.1 h.2
  · exact hm (-1) 1 (Or.inr rfl) h.1 h.2
  · exact hm 1 1 (Or.inl rfl) h.1 h.2
  · exact hm (-1) 2 (Or.inr rfl) h.1 h.2

lemma turn_links {r : ℤ} (hr : r = 1 ∨ r = -1) (b : K) (x : Word) :
    links3 (hist (turn r b x)) = links3 (hist x) := by
  change links3 (onSet univ (turn r b x)) = links3 (onSet univ x)
  rw [links_onSet,links_onSet]
  have hn : (r : K) ≠ 0 := by rcases hr with h|h <;> simp [h]
  simp only [turn,add_left_inj,mul_right_inj' hn]

lemma link_count {v : C → Word} (h : Profile v) :
    ∑ j, links3 (hist (v j)) ≤ 110 * (Fintype.card C - 8) := by
  change ∑ j, links3 (onSet univ (v j)) ≤ _
  have hxy (x y : X) (hy : y ∈ univ.erase x) :
      (∑ j, if v j y = v j x then 1 else 0) ≤ Fintype.card C - 8 := by
    have hd := h.law.distance (mem_erase.mp hy).1
    have he : (univ.filter (fun j => v j y = v j x)).card + gap v y x = Fintype.card C := by
      rw [gap,card_filter_add_card_filter_not,card_univ]
    rw [sum_boole,Nat.cast_id]
    omega
  simp only [links_onSet]
  rw [sum_comm]
  refine le_trans (b := ∑ _ : X, 10 * (Fintype.card C - 8)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    exact (sum_le_sum (hxy i)).trans_eq (by rw [sum_const,card_erase_of_mem (mem_univ _),
      card_univ,cardX,smul_eq_mul])
  rw [sum_const,card_univ,cardX,smul_eq_mul,← mul_assoc]
  exact le_rfl

lemma least {v : C → Word} (h : Profile v) :
    ∃ i, (∀ j, links3 (hist (v i)) ≤ links3 (hist (v j))) ∧
      Fintype.card C * links3 (hist (v i)) ≤ 110 * (Fintype.card C - 8) := by
  have hl := h.lower
  haveI := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => links3 (hist (v i))) univ_nonempty
  refine ⟨i,fun j => hi j (mem_univ _),?_⟩
  have hh := sum_le_sum (s := univ) (f := fun _ => links3 (hist (v i)))
    (g := fun j => links3 (hist (v j))) hi
  rw [sum_const,card_univ,smul_eq_mul] at hh
  exact hh.trans (link_count h)

def Small (r : Slot) : Prop := Allowed r ∨ r = (6,3,2) ∨ r = (6,4,1)

lemma ordered_small {q : Word} (ho : Ordered q) (hc : links3 (hist q) ≤ 42) :
    Small (hist q) := by
  let a := Anchor.count q 0
  let b := Anchor.count q 1
  let c := Anchor.count q 2
  have he : a+b+c=11 := hist_sum q
  have h1 : b ≤ a := ho.1
  have h2 : c ≤ b := ho.2
  change a*(a-1)+b*(b-1)+c*(c-1) ≤ 42 at hc
  have ha : a ≤ 7 := by
    by_contra! h
    have := Nat.mul_le_mul (show 8≤a by omega) (show 7≤a-1 by omega)
    omega
  change Small (a,b,c)
  simp only [Small,Allowed,Prod.mk.injEq]
  have hb : b ≤ 5 := by omega
  have hcs : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

theorem thirteen_abstract {v : C → Word} (h : Profile v) (ha : Alternates v) :
    13 ≤ Fintype.card C := by
  have hl := h.lower
  by_contra! hs
  obtain ⟨i,_,hi⟩ := least h
  obtain ⟨r,b,hr,ho⟩ := orderable (v i)
  have hc : Fintype.card C = 12 := by omega
  rw [hc] at hi
  have hm : links3 (hist (turn r b (v i))) ≤ 36 := by rw [turn_links hr]; omega
  have hd : Allowed (hist (turn r b (v i))) := by
    rcases ordered_small ho (by omega) with hx|hx|hx
    · exact hx
    · rw [hx] at hm
      exact absurd hm (by decide)
    rw [hx] at hm
    exact absurd hm (by decide)
  exact not_twelveU (turn_profile h hr b) (turn_alternates ha hr b) (k:=i) hd hc

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

lemma no_tenU {v : C → Word} (h : Profile v) (ha : Alternates v)
    (hc : Fintype.card C = 13) {i k : C} (hik : i ≠ k) (c : K) :
    same (v i) (Anchor.move (v k) c) ≠ 10 := by
  intro hs
  let t := Anchor.move (v k) c
  let q := v i + t
  let S := univ.filter (fun a => v i a ≠ t a)
  have hS : same (v i) t + S.card = 11 := by
    rw [same,show S = _ from rfl,card_filter_add_card_filter_not,card_univ,cardX]
  change same (v i) t = 10 at hs
  have hu := card_le_one.mp (show S.card ≤ 1 by omega)
  obtain ⟨a,hmem⟩ := card_pos.mp (show 0 < S.card by omega)
  have hne : v i a ≠ t a := (mem_filter.mp hmem).2
  have hx (b) (hb : b ≠ a) : v i b = t b := by
    by_contra hbad
    exact hb (hu b (mem_filter.mpr ⟨mem_univ b,hbad⟩) a hmem)
  have he (e) (s) (ht : Odd (Finset.card s)) :
      ∑ j, W e s (joined v i k q j) = ∑ j, W e s (v j) := by
    apply joined_sum hik
    exact (local_add hx _ _ ht).trans (congrArg (_ + ·) (W_inv e s (v k) c))
  have hw : Profile (joined v i k q) := by
    constructor
    · intro e s ht b hb
      rw [he _ _ ht]
      exact h.lower_odd _ _ ht b hb
    intro e
    rw [he _ _ (by rw [card_univ]; exact ⟨2,rfl⟩)]
    exact h.full e
  have hwa : Alternates (joined v i k q) := by
    intro F hF p
    refine Eq.trans (joined_sum hik _ ?_) (ha F hF p)
    exact (local_anti hx hne F hF p).trans (congrArg (_ + ·) (anti_move _ _ _ _))
  have hl := thirteen_abstract hw hwa
  rw [Fintype.card_coe,card_erase_of_mem (mem_univ i),card_univ,hc] at hl
  omega

lemma same_all {x y : Word} (h : 10 < same x y) : x = y := by
  have he : (univ.filter (fun i => x i = y i)).card = Fintype.card X := by
    apply le_antisymm (card_le_univ _)
    rwa [cardX]
  have hh := (card_eq_iff_eq_univ _).mp he
  funext i
  exact (mem_filter.mp (show i ∈ univ.filter (fun i => x i = y i) by
    rw [hh]; exact mem_univ _)).2

lemma no_neg {v : C → Word} (h : Profile v) (ha : Alternates v)
    (hc : Fintype.card C = 13) {i k : C} (hik : i ≠ k) (c : K) :
    same (v i) (Anchor.move (-v k) c) ≤ 10 := by
  by_contra! ht
  have he := same_all ht
  have hu (e) (s) (hs : Odd (Finset.card s)) :
      ∑ j, W e s (joined v i k 0 j) = ∑ j, W e s (v j) := by
    apply joined_sum hik
    have hz := odd_W e hs (0 : Word)
    rw [neg_zero] at hz
    have hx := (show ∀ x : K, x= -x → x=0 by decide) _ hz
    rw [hx,he,show W e s (Anchor.move (-v k) c) = W e s (-v k) from W_inv _ _ _ _,
      odd_W e hs,neg_add_cancel]
  have hw : Profile (joined v i k 0) := by
    constructor
    · intro e s hs b hb
      rw [hu _ _ hs]
      exact h.lower_odd _ _ hs b hb
    intro e
    rw [hu _ _ (by rw [card_univ]; exact ⟨2,rfl⟩)]
    exact h.full e
  have hwa : Alternates (joined v i k 0) := by
    intro F hF p
    refine Eq.trans (joined_sum hik _ ?_) (ha F hF p)
    have hz := anti_neg F p (0 : Word)
    rw [neg_zero] at hz
    rw [he,anti_move,anti_neg]
    omega
  have hl := thirteen_abstract hw hwa
  rw [Fintype.card_coe,card_erase_of_mem (mem_univ i),card_univ,hc] at hl
  omega

lemma Cycle.alt {v : C → Word} (h : Cycle v) : Alternates v := by
  intro F hF p
  apply h (mon F p)
  intro w i
  have ht (c : K) : turn 1 0 (Function.update w i c) = Function.update w i c := by
    funext a
    simp [turn]
  simpa only [ht] using mon_bal hF p w i 1 (Or.inl rfl) 0

structure Family (v : C → Word) : Prop where
  length : Fintype.card C = 13
  profile : Profile v
  cycles : Cycle v

lemma Family.shift {v : C → Word} (h : Family v) {r : ℤ} (hr : r=1 ∨ r= -1)
    (b : C → K) : Family (fun j => turn r (b j) (v j)) := by
  refine ⟨h.length,?_,h.cycles.shift hr b⟩
  constructor
  · intro e t ht i hi
    simp only [turn_W _ hr _ _ _ ht,← Finset.mul_sum,h.profile.lower_odd _ _ ht i hi,mul_zero]
  intro e
  have ht : Odd (univ : Finset A).card := by rw [card_univ]; exact ⟨2,rfl⟩
  simp only [turn_W _ hr _ _ _ ht,← Finset.mul_sum]
  exact mul_ne_zero (by rcases hr with h|h <;> simp [h]) (h.profile.full e)

lemma Family.far {v : C → Word} (h : Family v) {i j : C} (hij : i ≠ j) :
    Far (v i) (v j) ∨ ∃ c, v i = Anchor.move (v j) c := by
  by_cases hx : ∃ c, v i = Anchor.move (v j) c
  · exact Or.inr hx
  refine Or.inl ⟨?_,no_neg h.profile h.cycles.alt h.length hij⟩
  intro c
  have hn := no_tenU h.profile h.cycles.alt h.length hij c
  by_contra! hu
  exact hx ⟨c,same_all (by omega)⟩

end ElevenGeom.Twin
end

open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Twin
open Anchor

variable {C : Type} [Fintype C]

def strong (u : Witness) : Bool :=
  steep u &&
    decide (0 ≤ evalTerms u.layout (core u) (image u.layout Cell.a) + u.constant ∧
      0 ≤ evalTerms u.layout (core u) (image u.layout Cell.b) + u.constant)

lemma tax_nonneg (p q w : Word) (L : Layout) :
    0 ≤ evalTerms L (taxes L) (pattern p q L w) := by
  induction L with
  | nil => exact le_rfl
  | cons c L ih =>
      rw [taxes_cons]
      exact add_nonneg (by positivity) ih

lemma core_move (p q w : Word) (u : Witness) (c : K) :
    evalTerms u.layout (core u) (pattern p q u.layout (Anchor.move w c)) =
      evalTerms u.layout (core u) (pattern p q u.layout w) := by
  unfold core
  generalize u.coeffs = cs
  induction cs with
  | nil => rfl
  | cons x cs ih => rw [List.flatMap_cons,sum_append,sum_append,ih,orbit_eval,orbit_eval,alt_move]

lemma positiveU {v : C → Word} (h : Family v) {k l j : C} {u : Witness}
    (hf : Fits u.layout (v k) (v l)) (hjk : j ≠ k) (hjl : j ≠ l)
    (hs : 0 ≤ evalTerms u.layout (core u) (image u.layout Cell.a) + u.constant ∧
      0 ≤ evalTerms u.layout (core u) (image u.layout Cell.b) + u.constant)
    (hu : certify u = true) :
    0 ≤ 2 * evalTerms u.layout (core u) (pattern (v k) (v l) u.layout (v j)) +
      (2 * u.constant + evalTerms u.layout (taxes u.layout) (pattern (v k) (v l) u.layout (v j))) := by
  have ht := tax_nonneg (v k) (v l) (v j) u.layout
  rcases h.far hjk with hp | ⟨c,hc⟩
  · rcases h.far hjl with hq | ⟨c,hc⟩
    · exact positive hf hp hq hu
    rw [hc] at ht ⊢
    rw [core_move,pattern_image hf (reads_b _ _)]
    linarith only [ht,hs.2]
  rw [hc] at ht ⊢
  rw [core_move,pattern_image hf (reads_a _ _)]
  linarith only [ht,hs.1]

theorem impossibleU {v : C → Word} (h : Family v) {k l : C} (hkl : k ≠ l)
    {u : Witness} (ht : tab u.layout = cross (v k) (v l))
    (hs : strong u = true) (hu : certify u = true) : False := by
  simp only [strong,steep,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
  have hf := fits_of_valid hs.1.1.1 ht
  have hz := core_zero h.cycles u hf hs.1.1.2
  rw [others_sum _ hkl,pattern_image hf (reads_a _ _),pattern_image hf (reads_b _ _)] at hz
  have hsum := sum_nonneg (s:=others k l) (fun j hj =>
    positiveU h hf (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1 hs.2 hu)
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,sum_const,
     others_card hkl h.length,nsmul_eq_mul,show ((11:ℕ):ℤ) = 11 by decide] at hsum
  have hm := tax_bound h.profile h.length hkl hf.size
  linarith only [hz,hsum,hm,hs.1.2]

end ElevenGeom.Twin
end
