import Mathlib

noncomputable section
namespace ContrastSigns
open Finset
open scoped Classical
abbrev Label := Option Bool

def law (p b : ℝ) : Label → ℝ
  | none => 1-p-b
  | some true => p
  | some false => b
theorem law_one (p b : ℝ) : ∑ a, law p b a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [law]
  ring

end ContrastSigns
end
noncomputable section
namespace ContrastRegular
open Finset
open scoped Classical
open ContrastSigns
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

def allow : Label → ℝ → Prop
  | none => fun t => t = 0
  | some true => fun t => 0 ≤ t
  | some false => fun t => t ≤ 0

def follows (s : Fin n → Label) (x : Vec n) := ∀ i, allow (s i) (x i)

end ContrastRegular
end
/-!
独立符号表的两种计数。限定若干位置的标签给出失败率上界，
函数不可能同时恢复的互异完整标签表给出反向界。
-/
noncomputable section
namespace ContrastLayer

open Finset ContrastSigns ContrastRegular
open scoped Classical

variable {n : ℕ} {p : ℝ}

abbrev Word (n : ℕ) := Fin n → Label

def prob (p : ℝ) (s : Word n) := ∏ i, law p p (s i)

def measure (p : ℝ) (ok : Word n → Prop) :=
  ∑ s, if ok s then prob p s else 0

theorem mass_nn (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) (s : Word n) : 0 ≤ prob p s := by
  refine prod_nonneg fun i _ => ?_
  rcases s i with _ | (_ | _) <;> first | exact hp | exact hg

theorem as_sum (p : ℝ) (ok : Word n → Prop) :
    measure p ok = ∑ s, if ok s then prob p s else 0 := rfl

theorem complement (p : ℝ) (ok : Word n → Prop) :
    measure p ok + measure p (fun s => ¬ok s) = 1 := by
  rw [as_sum,as_sum,← sum_add_distrib]
  have all : (∑ s : Word n, prob p s) = 1 := by
    simpa only [law_one,prob,prod_const_one] using
      (Fintype.prod_sum (κ := fun _ : Fin n => Label) (fun _ => law p p)).symm
  rw [← all]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : ok s <;> simp [h]

theorem mono (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) {a b : Word n → Prop}
    (h : ∀ s, a s → b s) : measure p a ≤ measure p b := by
  rw [as_sum,as_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases e : a s
  · simp [e,h s e]
  rw [ite_eq_right e]
  exact ite_nonneg (mass_nn hp hg s) le_rfl

theorem one_word (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) {a : Word n → Prop}
    {s : Word n} (ha : a s) : prob p s ≤ measure p a := by
  rw [as_sum]
  have v : (if a s then prob p s else 0) ≤ ∑ t, if a t then prob p t else 0 :=
    single_le_sum (f := fun t => if a t then prob p t else 0)
      (fun t _ => ite_nonneg (mass_nn hp hg t) le_rfl) (mem_univ s)
  rwa [ite_eq_left ha] at v

theorem union_two (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) (a b : Word n → Prop) :
    measure p (fun s => a s ∨ b s) ≤ measure p a + measure p b := by
  rw [as_sum,as_sum,as_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have h := mass_nn hp hg s
  by_cases x : a s <;> by_cases y : b s <;> simp [x,y,h]

theorem union_bound {I : Type} (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p)
    (S : Finset I) (a : I → Word n → Prop) {w : ℝ}
    (h : ∀ i ∈ S, measure p (a i) ≤ w) :
    measure p (fun s => ∃ i ∈ S, a i s) ≤ S.card * w := by
  have upper := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at upper
  apply le_trans _ upper
  simp_rw [as_sum]
  rw [sum_comm (s := S)]
  refine sum_le_sum fun s _ => ?_
  have nn (i : I) (_ : i ∈ S) : 0 ≤ if a i s then prob p s else 0 :=
    ite_nonneg (mass_nn hp hg s) le_rfl
  split
  · rename_i e
    obtain ⟨i,hi,hs⟩ := e
    simpa only [ite_eq_left hs] using single_le_sum nn hi
  exact sum_nonneg nn

theorem cylinder (p : ℝ) (S : Finset (Fin n)) (a : Label → Prop) (w : ℝ)
    (h : (∑ b, if a b then law p p b else 0) = w) :
    measure p (fun s => ∀ i ∈ S, a (s i)) = w^S.card := by
  let g : Fin n → Label → ℝ := fun i b => if i ∈ S → a b then law p p b else 0
  have hh (i) : ∑ b, g i b = if i ∈ S then w else 1 := by
    by_cases e : i ∈ S
    · simpa [g,e] using h
    simpa [g,e] using law_one p p
  have all := Fintype.prod_sum (κ := fun _ : Fin n => Label) g
  simp_rw [hh] at all
  rw [prod_ite] at all
  simp only [prod_const,one_pow,mul_one,filter_mem_eq_inter,univ_inter] at all
  rw [as_sum,all]
  refine sum_congr rfl fun s _ => ?_
  split
  · rename_i e
    exact prod_congr rfl fun i _ => (ite_eq_left (e i)).symm
  rename_i e
  obtain ⟨i,hi⟩ := not_forall.mp e
  exact (prod_eq_zero (mem_univ i) (show g i (s i) = 0 from ite_eq_right hi)).symm

def signed (u : Bool × Finset (Fin n)) : Word n :=
  fun i => if i ∈ u.2 then some u.1 else none

theorem exact_word (p : ℝ) (u : Bool × Finset (Fin n)) :
    prob p (signed u) = p^u.2.card * (1-p-p)^(n-u.2.card) := by
  have v (i) : law p p (signed u i) = if i ∈ u.2 then p else 1-p-p := by
    by_cases e : i ∈ u.2 <;> cases h : u.1 <;> simp [signed,e,h,law]
  unfold prob
  simp_rw [v]
  rw [prod_ite, prod_const, prod_const]
  have c := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ u.2)
  simp only [filter_mem_eq_inter,univ_inter,card_univ,Fintype.card_fin] at c ⊢
  rw [show #{i | i ∉ u.2} = n-u.2.card by omega]

def masks (a b : Finset (Fin n)) (k : ℕ) :=
  (univ : Finset Bool) ×ˢ (a.powersetCard k ∪ b.powersetCard k)

theorem in_masks {a b s : Finset (Fin n)} {k : ℕ} {v : Bool} :
    (v,s) ∈ masks a b k ↔ (s ⊆ a ∨ s ⊆ b) ∧ s.card = k := by
  simp only [masks,mem_product,mem_univ,true_and,mem_union,mem_powersetCard]
  tauto

theorem mask_count (a b : Finset (Fin n)) (k : ℕ) :
    (masks a b k).card =
      2 * (a.card.choose k + b.card.choose k - (a ∩ b).card.choose k) := by
  have e := card_union_add_card_inter (a.powersetCard k) (b.powersetCard k)
  rw [← powersetCard_inter,card_powersetCard,card_powersetCard,card_powersetCard] at e
  rw [masks,card_product,card_univ,Fintype.card_bool]
  congr 1
  omega

theorem disjoint_mass (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) {k : ℕ} (hk : 0 < k)
    (a b : Finset (Fin n)) (ok : Word n → Prop)
    (h : ∀ u ∈ masks a b k, ¬ok (signed u)) :
    (masks a b k).card * (p^k * (1-p-p)^(n-k)) ≤ measure p (fun s => ¬ok s) := by
  let S := masks a b k
  have inj : Set.InjOn (signed (n := n)) (S : Set _) := by
    rintro ⟨u,s⟩ h1 ⟨v,t⟩ _ e
    have eq : s = t := by
      ext i
      have d := congrFun e i
      by_cases a' : i ∈ s <;> by_cases b' : i ∈ t <;> simp [signed,a',b'] at d ⊢
    subst t
    obtain ⟨i,hi⟩ := card_pos.mp (hk.trans_eq (in_masks.mp h1).2.symm)
    have d := congrFun e i
    simp [signed,hi] at d
    rw [d]
  rw [as_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image signed))
    (fun t _ _ => by split; exact mass_nn hp hg t; exact le_rfl))
  rw [sum_image inj,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => ?_
  have hc := (in_masks.mp (show (u.1,u.2) ∈ masks a b k from hu)).2
  rw [ite_eq_left (h u hu), exact_word,hc]

end ContrastLayer
end
/-!
两个未知量的统一恢复。老系统的好标签表在每一列都避免同向多数，
总非零位置数再控制两坐标同时改变的情形。
-/
noncomputable section
namespace ContrastTwo

open ContrastLayer ContrastRegular ContrastSigns Finset
open scoped Classical

variable {n : ℕ} {p : ℝ}

abbrev Pair := ℝ × ℝ

def read (a b : Vec n) (t : Pair) : Vec n := fun i => a i*t.1+b i*t.2
def active (a : Vec n) := univ.filter (fun i => 0 < a i)
def marked (s : Word n) := univ.filter (fun i => s i ≠ none)
def agreesAt (s : Word n) (u : Bool) (X : Finset (Fin n)) := X.filter (fun i => s i = some u)

def hits (a b : Vec n) (g : Vec n → Pair) (s : Word n) :=
  ∀ t x, follows s x → g (read a b t+x) = t

def good (r : ℕ) (X Y : Finset (Fin n)) (s : Word n) :=
  (marked s).card ≤ r+1 ∧ ∀ u : Bool,
    (agreesAt s u X).card ≤ r ∧ (agreesAt s u Y).card ≤ r

def transverse (a b : Vec n) :=
  ∀ t w : Pair, t.1 ≠ w.1 → t.2 ≠ w.2 →
    ∀ i j, read a b t i = read a b w i → read a b t j = read a b w j → i = j

theorem forced {s t : Label} {x y : ℝ} (hx : allow s x) (hy : allow t y) (e : y < x) :
    s = some true ∨ t = some false := by
  rcases s with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    simp [allow] at * <;> linarith

theorem ordered {s t : Word n} {x y z w : Vec n} {r : ℕ} {X : Finset (Fin n)}
    (hs : follows s x) (ht : follows t y) (eq : z+x = w+y)
    (hz : (agreesAt s true X).card ≤ r) (hw : (agreesAt t false X).card ≤ r)
    (size : 2*r < X.card) (lt : ∀ i ∈ X, z i < w i) : False := by
  have sub : X ⊆ agreesAt s true X ∪ agreesAt t false X := by
    intro i hi
    have e := congrFun eq i
    simp only [Pi.add_apply] at e
    have le := lt i hi
    rcases forced (hs i) (ht i) (by linarith) with a | a
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem separate {a b : Vec n} {r : ℕ}
    (xsize : 2*r < (active a).card) (ysize : 2*r < (active b).card)
    (big : 2*(r+1)+1 < n) (mix : transverse a b)
    {s t : Word n} (gs : good r (active a) (active b) s) (gt : good r (active a) (active b) t)
    {x y : Vec n} {z w : Pair} (hs : follows s x) (ht : follows t y)
    (eq : read a b z+x = read a b w+y) : z = w := by
  by_cases ex : z.1 = w.1
  · rcases lt_trichotomy z.2 w.2 with h | h | h
    · exfalso
      refine ordered hs ht eq (gs.2 true).2 (gt.2 false).2 ysize ?_
      intro i hi
      exact add_lt_add_of_le_of_lt (congrArg (fun v => a i*v) ex).le
        (mul_lt_mul_of_pos_left h (mem_filter.mp hi).2)
    · exact Prod.ext ex h
    exfalso
    refine ordered ht hs eq.symm (gt.2 true).2 (gs.2 false).2 ysize ?_
    intro i hi
    exact add_lt_add_of_le_of_lt (congrArg (fun v => a i*v) ex.symm).le
      (mul_lt_mul_of_pos_left h (mem_filter.mp hi).2)
  by_cases ey : z.2 = w.2
  · exfalso
    rcases lt_or_gt_of_ne ex with h | h
    · refine ordered hs ht eq (gs.2 true).1 (gt.2 false).1 xsize ?_
      intro i hi
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (mem_filter.mp hi).2)
        (congrArg (fun v => b i*v) ey).le
    refine ordered ht hs eq.symm (gt.2 true).1 (gs.2 false).1 xsize ?_
    intro i hi
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (mem_filter.mp hi).2)
      (congrArg (fun v => b i*v) ey.symm).le
  exfalso
  let T := univ \ (marked s ∪ marked t)
  have clean (i) (hi : i ∈ T) : read a b z i = read a b w i := by
    have hx := hs i
    have hy := ht i
    have e := congrFun eq i
    simp only [T,mem_sdiff,mem_univ,true_and,mem_union,marked,mem_filter,not_or,not_not] at hi
    simp only [hi.1,allow] at hx
    simp only [hi.2,allow] at hy
    simpa only [Pi.add_apply,hx,hy,add_zero] using e
  have top : T.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    mix z w ex ey i j (clean _ hi) (clean _ hj)
  have sub := card_union_le (marked s) (marked t)
  have h := gs.1
  have k := gt.1
  simp only [T,card_sdiff,inter_univ,card_univ,Fintype.card_fin] at top
  omega

theorem realize {a b : Vec n} {r : ℕ}
    (xsize : 2*r < (active a).card) (ysize : 2*r < (active b).card)
    (big : 2*(r+1)+1 < n) (mix : transverse a b) :
    ∃ g, ∀ s, good r (active a) (active b) s → hits a b g s := by
  let models (y : Vec n) (z : Pair) :=
    ∃ s x, good r (active a) (active b) s ∧ follows s x ∧ read a b z+x = y
  let g := fun y => if h : ∃ z, models y z then h.choose else (0,0)
  refine ⟨g,?_⟩
  intro s gs z x hs
  have h : ∃ t, models (read a b z+x) t := ⟨z,s,x,gs,hs,rfl⟩
  unfold g
  rw [dite_eq_left h]
  obtain ⟨t,y,gt,ht,e⟩ := h.choose_spec
  exact separate xsize ysize big mix gt gs ht hs e

theorem take {S : Finset (Fin n)} {k : ℕ} (le : k ≤ S.card) :
    ∃ T, T ⊆ S ∧ T.card = k := by
  have ne : 0 < (S.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos le
  obtain ⟨T,h⟩ := card_pos.mp ne
  exact ⟨T,mem_powersetCard.mp h⟩

theorem loss_bound (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) (r : ℕ) (X Y : Finset (Fin n)) :
    measure p (fun s => ¬good r X Y s) ≤
      (masks X Y (r+1)).card * p^(r+1) + (n.choose (r+2) : ℝ) * (2*p)^(r+2) := by
  let A := masks X Y (r+1)
  let B := (univ : Finset (Fin n)).powersetCard (r+2)
  let U := fun (u : Bool × Finset (Fin n)) (s : Word n) => ∀ i ∈ u.2, s i = some u.1
  let V := fun (T : Finset (Fin n)) (s : Word n) => ∀ i ∈ T, s i ≠ none
  let bad := fun s => ∃ u ∈ A, U u s
  let too := fun s => ∃ T ∈ B, V T s
  have incl (s) (h : ¬good r X Y s) : bad s ∨ too s := by
    by_cases c : (marked s).card ≤ r+1
    · left
      obtain ⟨u,e⟩ := not_forall.mp (fun q => h ⟨c,q⟩)
      rcases not_and_or.mp e with a | a
      · obtain ⟨T,ht,ct⟩ := take (show r+1 ≤ (agreesAt s u X).card by omega)
        exact ⟨(u,T),in_masks.mpr ⟨Or.inl (fun i hi => (mem_filter.mp (ht hi)).1),ct⟩,
          fun i hi => (mem_filter.mp (ht hi)).2⟩
      obtain ⟨T,ht,ct⟩ := take (show r+1 ≤ (agreesAt s u Y).card by omega)
      exact ⟨(u,T),in_masks.mpr ⟨Or.inr (fun i hi => (mem_filter.mp (ht hi)).1),ct⟩,
        fun i hi => (mem_filter.mp (ht hi)).2⟩
    right
    obtain ⟨T,ht,ct⟩ := take (show r+2 ≤ (marked s).card by omega)
    exact ⟨T,mem_powersetCard.mpr ⟨subset_univ _,ct⟩,fun i hi => (mem_filter.mp (ht hi)).2⟩
  refine (ContrastLayer.mono hp hg incl).trans ((union_two hp hg bad too).trans (add_le_add ?_ ?_))
  · refine union_bound hp hg A U fun u hu => ?_
    have e := cylinder p u.2 (fun v => v = some u.1) p (by cases u.1 <;> simp [law])
    have hc := (in_masks.mp (show (u.1,u.2) ∈ masks X Y (r+1) from hu)).2
    rw [hc] at e
    exact e.le
  have cb : B.card = n.choose (r+2) := by simp [B,card_powersetCard]
  rw [← cb]
  refine union_bound hp hg B V fun T ht => ?_
  have e := cylinder p T (fun v => v ≠ none) (2*p) (by simp [law,two_mul])
  rw [(mem_powersetCard.mp ht).2] at e
  exact e.le

end ContrastTwo
end
/-!
若新解码器接受某个刚过半数的同向模式，就不能接受补集上的反号模式。
后者的单点质量可以大于所有前者之和。两个分支都给出同一失败率下界。
-/
noncomputable section
namespace ContrastForced

open ContrastLayer ContrastTwo ContrastRegular ContrastSigns Finset
open scoped Classical

variable {n : ℕ} {a b : Vec n} {p : ℝ}

theorem collision {u : Pair} (ne : u ≠ 0)
    (nn : ∀ i, 0 ≤ read a b u i)
    {S : Finset (Fin n)}
    {g : Vec n → Pair}
    (h1 : hits a b g (signed (true,S)))
    (h2 : hits a b g (signed (false,active (read a b u) \ S))) : False := by
  let x := fun i => if i ∈ S then read a b u i else 0
  let y := fun i => if i ∈ active (read a b u) \ S then -read a b u i else 0
  have e := h1 0 x (by
    intro i
    by_cases h : i ∈ S <;> simp [x,signed,h,allow,nn i])
  have e' := h2 u y (by
    intro i
    by_cases h : i ∈ active (read a b u) \ S
    · simp only [signed,y,ite_eq_left h,allow]
      exact neg_nonpos.mpr (nn i)
    simp only [signed,y,ite_eq_right h,allow])
  have eq : read a b 0 + x = read a b u + y := by
    ext i
    have z : read a b 0 i = 0 := by simp [ContrastTwo.read]
    rw [Pi.add_apply,Pi.add_apply,z,zero_add]
    by_cases hi : i ∈ S
    · simp [x,y,hi]
    by_cases he : i ∈ active (read a b u)
    · simp [x,y,hi,he]
    have q : read a b u i = 0 := le_antisymm
      (le_of_not_gt fun lt => he (mem_filter.mpr ⟨mem_univ _,lt⟩)) (nn i)
    simp [x,y,hi,q]
  rw [eq] at e
  exact ne (e'.symm.trans e)

theorem opposite {u : Pair} (ne : u ≠ 0) {X : Finset (Fin n)}
    (nn : ∀ i, 0 ≤ read a b u i) (act : active (read a b u) = X)
    {S : Finset (Fin n)} (hS : S ⊆ X) {c : Bool} {g : Vec n → Pair}
    (h : hits a b g (signed (c,S))) : ¬hits a b g (signed (!c,X \ S)) := by
  subst X
  intro bad
  cases c
  · have s : active (read a b u) \ (active (read a b u) \ S) = S := by
      ext i
      simp only [mem_sdiff]
      exact ⟨fun ⟨a',b'⟩ => by by_contra hx; exact b' ⟨a',hx⟩, fun v => ⟨hS v,fun r => r.2 v⟩⟩
    exact collision ne nn bad (by rw [s]; exact h)
  exact collision ne nn h bad

theorem loss_floor (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p) (r : ℕ)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (ca : (active a).card = 2*r+1) (cb : (active b).card = 2*r+1)
    (g : Vec n → Pair) :
    min ((masks (active a) (active b) (r+1)).card * (p^(r+1) * (1-p-p)^(n-(r+1))))
      (p^r * (1-p-p)^(n-r)) ≤ measure p (fun s => ¬hits a b g s) := by
  by_cases h : ∀ u ∈ masks (active a) (active b) (r+1), ¬hits a b g (signed u)
  · exact (min_le_left _ _).trans (disjoint_mass hp hg (Nat.succ_pos r) _ _ _ h)
  push Not at h
  obtain ⟨⟨c,S⟩,hs,ok⟩ := h
  have cc := (in_masks.mp hs).2
  apply (min_le_right _ _).trans
  rcases (in_masks.mp hs).1 with h1 | h1
  · have f : read a b (1,0) = a := by ext i; simp [ContrastTwo.read]
    have h' := opposite (u := (1,0)) (by simp) (by rw [f]; exact na)
      (congrArg active f) h1 ok
    have low := one_word hp hg (a := fun s => ¬hits a b g s) h'
    have diff : (active a \ S).card = r := by
      rw [card_sdiff,inter_eq_left.mpr h1,ca,cc]; omega
    rw [exact_word] at low
    simpa only [diff] using low
  have f : read a b (0,1) = b := by ext i; simp [ContrastTwo.read]
  have h' := opposite (u := (0,1)) (by simp) (by rw [f]; exact nb)
    (congrArg active f) h1 ok
  have low := one_word hp hg (a := fun s => ¬hits a b g s) h'
  have diff : (active b \ S).card = r := by
    rw [card_sdiff,inter_eq_left.mpr h1,cb,cc]; omega
  rw [exact_word] at low
  simpa only [diff] using low

/-- 只需给出四列的支撑及横截条件，就能严格分开两套方案的最优概率。 -/
theorem worse {m r : ℕ} {x y : Vec m} (hp : 0 ≤ p) (hg : 0 ≤ 1-p-p)
    (big : 2*(r+1)+1 < m) (mix : transverse x y)
    (cx : (active x).card = 2*r+1) (cy : (active y).card = 2*r+1)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (ca : (active a).card = 2*r+1) (cb : (active b).card = 2*r+1)
    (gap : (masks (active x) (active y) (r+1)).card * p^(r+1) +
        (m.choose (r+2) : ℝ) * (2*p)^(r+2) <
      min ((masks (active a) (active b) (r+1)).card * (p^(r+1) * (1-p-p)^(n-(r+1))))
        (p^r * (1-p-p)^(n-r))) :
    ∃ g, ∀ h, measure p (hits a b h) < measure p (hits x y g) := by
  obtain ⟨g,hg'⟩ := realize (r := r) (a := x) (b := y) (by omega) (by omega) big mix
  refine ⟨g,fun h => ?_⟩
  have cost := loss_bound hp hg r (active x) (active y)
  have low := loss_floor hp hg r na nb ca cb h
  have high := ContrastLayer.mono hp hg hg'
  have o := ContrastLayer.complement p (good r (active x) (active y))
  have t := ContrastLayer.complement p (hits a b h)
  linarith only [cost,low,high,o,t,gap]

end ContrastForced
end
/-!
保留三个 x、三个 y 以及 x+2y、x+3y、x+4y。
第十个读数 x+y 换为 x 与 y 后，即使允许任意解码器，最优恢复率也严格下降。
-/
noncomputable section
namespace ContrastReversal

open ContrastLayer ContrastTwo ContrastForced ContrastRegular Finset
open scoped Classical

def X (n : ℕ) : Vec n := fun i => if i.val < 7 then 1 else 0

def Y (n c : ℕ) : Vec n := fun i =>
  if i.val < c then 0 else if i.val < 7 then ((i.val-2 : ℕ) : ℝ) else 1

def old := ContrastTwo.read (X 10) (Y 10 3)
def fresh := ContrastTwo.read (X 11) (Y 11 4)

/-- 除下标 3 外旧坐标原样保留。新下标 3 和 10 的读数之和等于该旧坐标。 -/
theorem split (t : Pair) :
    (∀ i : Fin 10, i.val ≠ 3 → fresh t i.castSucc = old t i) ∧
    fresh t 3 = t.1 ∧ fresh t 10 = t.2 ∧ old t 3 = fresh t 3 + fresh t 10 := by
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [fresh,old,ContrastTwo.read,X,Y,Fin.val_castSucc]
    simp only [show i.val < 4 ↔ i.val < 3 by omega]
  norm_num [old,fresh,ContrastTwo.read,X,Y]

theorem rank : Function.Injective old ∧ Function.Injective fresh := by
  constructor
  · intro x y e
    have h := congrFun e 0
    have k := congrFun e 7
    norm_num [old,ContrastTwo.read,X,Y] at h k
    exact Prod.ext h k
  intro x y e
  have h := congrFun e 3
  have k := congrFun e 10
  rw [(split x).2.1,(split y).2.1] at h
  rw [(split x).2.2.1,(split y).2.2.1] at k
  exact Prod.ext h k

theorem first (n : ℕ) :
    active (X n) = univ.filter (fun i : Fin n => i.val < 7) := by
  ext i
  simp only [active,mem_filter,mem_univ,true_and]
  by_cases e : i.val < 7 <;> simp [X,e]

theorem second (n c : ℕ) (h : 3 ≤ c) :
    active (Y n c) = univ.filter (fun i : Fin n => c ≤ i.val) := by
  ext i
  simp only [active,mem_filter,mem_univ,true_and]
  by_cases e : i.val < c
  · simp [Y,e,not_le.mpr e]
  have v : 0 < i.val-2 := by omega
  by_cases f : i.val < 7 <;> simp [Y,e,f,v,le_of_not_gt e]

theorem mixed : transverse (X 10) (Y 10 3) := by
  intro t w hx hy i j hi hj
  have line (k : Fin 10) (h : old t k = old w k) :
      t.1 + ((k.val-2 : ℕ) : ℝ)*t.2 = w.1 + ((k.val-2 : ℕ) : ℝ)*w.2 ∧ 3 ≤ k.val := by
    by_cases a : k.val < 3
    · have b : k.val < 7 := by omega
      exact (hx (by simpa [old,ContrastTwo.read,X,Y,a,b] using h)).elim
    by_cases b : k.val < 7
    · exact ⟨by simpa [old,ContrastTwo.read,X,Y,a,b] using h,by omega⟩
    exact (hy (by simpa [old,ContrastTwo.read,X,Y,a,b] using h)).elim
  obtain ⟨u,ui⟩ := line i hi
  obtain ⟨v,vj⟩ := line j hj
  have e : (((i.val-2 : ℕ) : ℝ)-((j.val-2 : ℕ) : ℝ)) * (t.2-w.2) = 0 := by
    linarith only [u,v]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hy))
  have ne : i.val-2 = j.val-2 := by exact_mod_cast eq
  exact Fin.ext (by omega)

theorem arithmetic {p : ℝ} (hp : 0 < p) (ht : p ≤ 1/5013) :
    138 * p^4 + 252 * (2*p)^5 <
      min (140 * (p^4 * (1-p-p)^7)) (p^3 * (1-p-p)^8) := by
  have hg : 0 < 1-p-p := by linarith
  have lower : ∀ m : ℕ, 1-2*(m : ℝ)*p ≤ (1-p-p)^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hg.le)
      nlinarith only [show (0 : ℝ) ≤ m * p^2 by positivity]
  have h7 := lower 7
  have h8 := lower 8
  norm_num at h7 h8
  have r : 138 + 8064*p < 140*(1-p-p)^7 := by linarith
  have s : (138 + 8064*p)*p < (1-p-p)^8 := by
    nlinarith only [hp,ht,h8,mul_le_mul_of_nonneg_right ht hp.le]
  apply lt_min
  · convert mul_lt_mul_of_pos_right r (pow_pos hp 4) using 1 <;> ring
  convert mul_lt_mul_of_pos_right s (pow_pos hp 3) using 1 <;> ring

/-- 所有 0 < p ≤ 1/5013 都严格反向。概率由独立标签抽样给出，幅度只受方向限制。 -/
theorem reversal {p : ℝ} (hp : 0 < p) (ht : p ≤ 1/5013) :
    ∃ g, ∀ h, measure p (hits (X 11) (Y 11 4) h) < measure p (hits (X 10) (Y 10 3) g) := by
  have cx : (active (X 10)).card = 7 := by rw [first]; decide
  have cy : (active (Y 10 3)).card = 7 := by rw [second _ _ (by decide)]; decide
  have ca : (active (X 11)).card = 7 := by rw [first]; decide
  have cb : (active (Y 11 4)).card = 7 := by rw [second _ _ (by decide)]; decide
  have c : (active (X 10) ∩ active (Y 10 3)).card = 4 := by
    rw [first,second _ _ (by decide)]; decide
  have d : (active (X 11) ∩ active (Y 11 4)).card = 3 := by
    rw [first,second _ _ (by decide)]; decide
  refine worse (r := 3) hp.le (by linarith) (by decide) mixed cx cy ?_ ?_ ca cb ?_
  · intro i; unfold X; split <;> norm_num
  · intro i; unfold Y; split_ifs <;> positivity
  rw [mask_count,mask_count,cx,cy,ca,cb,c,d]
  norm_num [Nat.choose] at *
  exact lt_min_iff.mp (arithmetic hp ht)

end ContrastReversal
end

theorem Conjectures.AiFoundations.LinearSplitReversal : (by
  classical
  exact
    ∀ p : ℝ, 0 < p → p ≤ 1/5013 →
    let law : ℝ → Option Bool → ℝ := fun p s =>
      match s with
      | none => 1-p-p
      | some true => p
      | some false => p
    let allow : Option Bool → ℝ → Prop := fun s =>
      match s with
      | none => fun t => t = 0
      | some true => fun t => 0 ≤ t
      | some false => fun t => t ≤ 0
    let chance : ∀ k : ℕ, ℝ → ((Fin k → Option Bool) → Prop) → ℝ :=
      fun _ p ok => ∑ s, if ok s then ∏ i, law p (s i) else 0
    let A : ∀ n : ℕ, Fin n → ℝ := fun _ i => if i.val < 7 then 1 else 0
    let B : ∀ n : ℕ, ℕ → Fin n → ℝ := fun _ c i =>
      if i.val < c then 0 else if i.val < 7 then ((i.val-2 : ℕ) : ℝ) else 1
    let read := fun (n c : ℕ) (t : ℝ × ℝ) (i : Fin n) => A n i*t.1 + B n c i*t.2
    let hits := fun (n c : ℕ) (g : (Fin n → ℝ) → ℝ × ℝ) (s : Fin n → Option Bool) =>
      ∀ (t : ℝ × ℝ) (x : Fin n → ℝ), (∀ i, allow (s i) (x i)) → g (read n c t+x) = t
    ∃ g, ∀ h, chance 11 p (hits 11 4 h) < chance 10 p (hits 10 3 g)) := by
  intro p hp ht
  exact ContrastReversal.reversal hp ht
