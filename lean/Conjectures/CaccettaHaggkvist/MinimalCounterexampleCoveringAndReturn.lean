import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace CR30
variable {α : Type} {D E : α → α → Prop} {S : Finset α} {x y z v : α} {q r d m n : ℕ}

def Walk (D : α → α → Prop) (S : Finset α) (t : ℕ) (u v : α) : Prop :=
  ∃ f : ℕ → α, f 0 = u ∧ f t = v ∧ (∀ i ≤ t, f i ∈ S) ∧ ∀ i < t, D (f i) (f (i + 1))

def Cycle (D : α → α → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → α, Function.Injective f ∧
    ∀ i, D (f i) (f ⟨(i.val + 1)  %  m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def Free (D : α → α → Prop) (q : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m ≤ q → ¬ Cycle D m

def Safe (D : α → α → Prop) (q : ℕ) : Prop :=
  ∀ ⦃S n x⦄, 0 < n → n ≤ q → ¬ Walk D S n x x

lemma safe (hl : ∀ x, ¬D x x) (hf : Free D q) : Safe D q := by
  rintro S n x hn le ⟨f,h0,he,_,ed⟩
  let P := fun k : ℕ => 0 < k ∧ ∃ i, i+k ≤ n ∧ f i = f (i+k)
  have h : P n := ⟨hn,0,by simp,by simpa using h0.trans he.symm⟩
  let k := Nat.find (show ∃ k, P k from ⟨n,h⟩)
  have hk : P k := Nat.find_spec _
  have mini : ∀ j < k, ¬P j := fun j hj => Nat.find_min _ hj
  obtain ⟨pos,i,il,eq⟩ := hk
  have two : 2 ≤ k := by
    by_contra! g
    have o : k = 1 := by omega
    have e := ed i (by omega)
    rw [o] at eq
    exact hl _ (eq ▸ e : D (f (i+1)) (f (i+1)))
  refine hf k two (by omega) ⟨fun t => f (i+t.val),?_,?_⟩
  · intro a b eq'
    change f (i+a.val) = f (i+b.val) at eq'
    have aux (u w : Fin k) (lt : u.val < w.val) (e : f (i+u.val) = f (i+w.val)) : False :=
      mini (w.val-u.val) (by omega) ⟨by omega,i+u.val,by omega,by rwa [show i+u.val+(w.val-u.val) = i+w.val by omega]⟩
    rcases lt_trichotomy a.val b.val with l|l|l
    · exact (aux a b l eq').elim
    · exact Fin.ext l
    · exact (aux b a l eq'.symm).elim
  · intro t
    change D (f (i+t.val)) (f (i+((t.val+1) % k)))
    have et := ed (i+t.val) (by omega)
    rw [Nat.add_assoc] at et
    by_cases last : t.val+1 = k
    · rw [last] at et ⊢
      rwa [Nat.mod_self,Nat.add_zero,eq]
    · rwa [Nat.mod_eq_of_lt (show t.val+1 < k by omega)]

lemma Walk.step (hx : x ∈ S) (hy : y ∈ S) (e : D x y) : Walk D S 1 x y := by
  refine ⟨fun i => if i = 0 then x else y,rfl,rfl,fun i _ => by dsimp; split <;> assumption,?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact e

lemma Walk.trans (a : Walk D S m x y) (b : Walk D S n y z) : Walk D S (m+n) x z := by
  obtain ⟨f,h0,he,hf,ef⟩ := a
  obtain ⟨g,k0,ke,hg,eg⟩ := b
  let u := fun i => if i < m then f i else g (i-m)
  have eq (i) (hi : i ≤ m) : u i = f i := by
    rcases hi.eq_or_lt with rfl|l
    · simp [u,k0,he]
    · simp [u,l]
  have eq' (i) (hi : m ≤ i) : u i = g (i-m) := ite_eq_right (not_lt.mpr hi)
  refine ⟨u,(eq 0 (by omega)).trans h0,by rw [eq' _ (by omega),Nat.add_sub_cancel_left,ke],?_,?_⟩
  · intro i hi
    by_cases h : i ≤ m
    · rw [eq _ h]; exact hf _ h
    · rw [eq' _ (by omega)];exact hg _ (by omega)
  · intro i hi
    by_cases h : i < m
    · rw [eq _ h.le,eq _ h]; exact ef i h
    · rw [eq' _ (by omega),eq' _ (by omega),show i+1-m=i-m+1 by omega]
      exact eg _ (by omega)

lemma liftPath (rel : ∀ u ∈ S, ∀ w ∈ S, E u w →
    D u w ∨ (D u v ∧ D v w ∧ ∀ t < q, ¬Walk D S t w u))
    (hv : v ∈ S) (p : Walk E S n x y) :
    Walk D S n x y ∨ ∃ t, 0 < t ∧ t ≤ n ∧ Walk D S t v y := by
  induction n generalizing x with
  | zero =>
    obtain ⟨f,a,b,c,_⟩ := p
    exact .inl ⟨f,a,b,c,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨f,a,b,c,e⟩ := p
    have tail : Walk E S n (f 1) y :=
      ⟨fun i => f (i+1),rfl,b,fun i h => c _ (by omega),fun i h => e _ (by omega)⟩
    rcases ih tail with h|⟨t,t1,t2,l⟩
    · rcases rel _ (c 0 (by omega)) _ (c 1 (by omega)) (e 0 (by omega)) with l|l
      · left
        rw [← a, Nat.add_comm]
        exact (Walk.step (c 0 (by omega)) (c 1 (by omega)) l).trans h
      · right
        refine ⟨n+1,by omega,le_rfl,?_⟩
        rw [Nat.add_comm]
        exact (Walk.step hv (c 1 (by omega)) l.2.1).trans h
    · exact .inr ⟨t,t1,by omega,l⟩

lemma repair (sf : Safe D q) (hv : v ∈ S)
    (rel : ∀ u ∈ S, ∀ w ∈ S, E u w →
    D u w ∨ (D u v ∧ D v w ∧ ∀ t < q, ¬Walk D S t w u))
    (hn : 0 < n) (l : n ≤ q) (p : Walk E S n x x) : False := by
  obtain ⟨f,a,b,c,e⟩ := p
  by_cases all : ∀ i < n, D (f i) (f (i+1))
  · exact sf hn l ⟨f,a,b,c,all⟩
  push Not at all
  obtain ⟨i,hi,no⟩ := all
  obtain ⟨uv,_,bad⟩ := (rel _ (c i hi.le) _ (c (i+1) hi) (e i hi)).resolve_left no
  have pre : Walk E S i x (f i) :=
    ⟨f,a,rfl,fun j h => c _ (by omega),fun j h => e _ (by omega)⟩
  have suf : Walk E S (n-(i+1)) (f (i+1)) x :=
    ⟨fun j => f (i+1+j),rfl,by dsimp; rw [show i+1+(n-(i+1)) = n by omega,b],fun j h => c _ (by omega),fun j h => e _ (by omega)⟩
  rcases liftPath rel hv (suf.trans pre) with g|⟨t,ht,le,g⟩
  · exact bad _ (by omega) g
  · exact sf (by show 0 < t+1;omega) (by omega) (g.trans (Walk.step (c i hi.le) hv uv))

def Row [Fintype α] (D : α → α → Prop) (x : α) := univ.filter (D x)
def Below (q r : ℕ) : Prop :=
  ∀ (β : Type) [Fintype β] [Nonempty β] (E : β → β → Prop) (d : ℕ),
    1 ≤ d → d < r → (∀ x, ¬ E x x) → (∀ x, d ≤ (Row E x).card) →
    Fintype.card β ≤ q * d → ¬ Free E q

lemma belowWalk (hb : Below q r) (hd : 1 ≤ d) (dr : d < r)
    (ne : S.Nonempty) (size : S.card ≤ q*d)
    (deg : ∀ x ∈ S, d ≤ (S.filter (E x)).card) :
    ∃ n x, 0 < n ∧ n ≤ q ∧ Walk E S n x x := by
  have : Nonempty S := ⟨⟨_,ne.choose_spec⟩⟩
  let A := fun x y : S => E x y
  have dg (x : S) : d ≤ (Row A x).card := by
    apply (deg x x.property).trans
    refine card_le_card_of_injOn (fun y => if h : y ∈ S then (⟨y,h⟩ : S) else x) ?_ ?_
    · intro y hy
      obtain ⟨m,t⟩ := mem_filter.mp hy
      simp [m,Row,A,t]
    · intro y hy z hz
      simp [(mem_filter.mp hy).1,(mem_filter.mp hz).1]
  have pos : 1 ≤ q := by
    by_contra! g
    have hc := card_pos.mpr ne
    rw [show q = 0 by omega,zero_mul] at size
    omega
  by_cases loop : ∃ x, A x x
  · obtain ⟨x,hx⟩ := loop
    exact ⟨1,x,by omega,pos,Walk.step x.property x.property hx⟩
  push Not at loop
  have no := hb S A d hd dr loop dg (by simpa using size)
  unfold Free at no
  push Not at no
  obtain ⟨n,lo,hi,f,_,e⟩ := no
  let u := fun j : ℕ => f ⟨j % n,Nat.mod_lt _ (by omega)⟩
  refine ⟨n,u 0,by omega,hi,fun i => u i,rfl,by simp [u],fun _ _ => Subtype.property _,?_⟩
  intro i h
  have t := e ⟨i,h⟩
  simpa [A,u,Nat.mod_eq_of_lt h] using t
end CR30
end
open Finset
open scoped Classical
noncomputable section
namespace CR30
variable {α : Type} [Fintype α] {D : α → α → Prop} {S : Finset α} {x y z v : α} {q r d m n a : ℕ}

lemma row (D : α → α → Prop) (x y : α) : y ∈ Row D x ↔ D x y := by simp [Row]
lemma cut (D : α → α → Prop) (x : α) (S : Finset α) :
    Row D x ∩ S = S.filter (D x) := by
  ext y; simp [row,and_comm]

def Exact (D : α → α → Prop) (S : Finset α) (t : ℕ) (u v : α) :=
  Walk D S t u v ∧ ∀ k < t, ¬ Walk D S k u v

def Rewire (D : α → α → Prop) (v : α) (S : Finset α) (q : ℕ) (u w : α) :=
  D u w ∨ (D u v ∧ D v w ∧ ∀ t < q, ¬Walk D S t w u)

set_option maxHeartbeats 800000 in
theorem returns (hq : 3 ≤ q) (hl : ∀ x, ¬ D x x) (sf : Safe D q)
    (hb : Below q r) (d : ℕ) (S : Finset α) (hd : 1 ≤ d) (dr : d < r)
    (hs : S.card = q*d+1) (deg : ∀ x ∈ S, d ≤ (Row D x ∩ S).card)
    (v : α) (hv : v ∈ S) :
    ∃ u ∈ S, D u v ∧ (Row D u ∩ S).card = d ∧ ((Row D v ∩ S) \ (Row D u ∩ S)).Nonempty ∧
        ∀ w ∈ (Row D v ∩ S) \ (Row D u ∩ S), Exact D S (q-1) w u := by
  by_contra no
  let E := Rewire D v S q
  let T := S.erase v
  have ct : T.card = q*d := by simp [T,card_erase_of_mem hv,hs]
  have ne : T.Nonempty := card_pos.mp (ct.symm ▸ Nat.mul_pos (by omega : 0 < q) hd : 0 < T.card)
  have lower (u) (hu : u ∈ T) : d ≤ (T.filter (E u)).card := by
    have us : u ∈ S := (mem_erase.mp hu).2
    have bound := deg u us
    let A := Row D u ∩ S
    let B := Row D v ∩ S
    have incl : A.erase v ⊆ T.filter (E u) := by
      intro w h
      obtain ⟨l,h⟩ := mem_erase.mp h
      obtain ⟨h,h'⟩ := mem_inter.mp h
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨l,h'⟩,Or.inl ((row _ _ _).mp h)⟩
    change d ≤ A.card at bound
    by_cases vp : v ∈ A
    · have ac := card_erase_add_one vp
      by_cases eq : A.card = d
      · have uv := (row _ _ _).mp (mem_inter.mp vp).1
        have fresh : (B \ A).Nonempty := by
          by_contra h
          have ba : B ⊆ A.erase v := by
            intro w hw
            refine mem_erase.mpr ⟨by rintro rfl; exact hl _ ((row _ _ _).mp (mem_inter.mp hw).1),?_⟩
            exact Classical.byContradiction fun nw => h ⟨w,mem_sdiff.mpr ⟨hw,nw⟩⟩
          have l := (show d ≤ B.card from deg v hv).trans (card_le_card ba)
          omega
        have bad : ¬∀ w ∈ B \ A, Exact D S (q-1) w u :=
          fun all => no ⟨u,us,uv,eq,fresh,all⟩
        push Not at bad
        obtain ⟨w,hw,bad⟩ := bad
        obtain ⟨wb,wa⟩ := mem_sdiff.mp hw
        obtain ⟨vw,ws⟩ := mem_inter.mp wb
        have vw' := (row _ _ _).mp vw
        have far (k) (hk : k < q-1) (p : Walk D S k w u) : False :=
          sf (by show 0 < 1+1+k;omega) (by omega)
            (((Walk.step us hv uv).trans (Walk.step hv ws vw')).trans p)
        have ew : E u w := Or.inr ⟨uv,vw',fun t ht p => by
          by_cases e : t = q-1
          · exact bad ⟨e ▸ p,far⟩
          · exact far t (by omega) p⟩
        have wt : w ∈ T := mem_erase.mpr ⟨fun e => hl v (e ▸ vw'),ws⟩
        have inc : insert w (A.erase v) ⊆ T.filter (E u) :=
          insert_subset (mem_filter.mpr ⟨wt,ew⟩) incl
        have res := card_le_card inc
        rw [card_insert_of_notMem (fun h => wa (mem_of_mem_erase h))] at res
        omega
      · have := card_le_card incl
        omega
    · rw [erase_eq_of_notMem vp] at incl
      exact bound.trans (card_le_card incl)
  obtain ⟨t,u,ht,le,f,p,e,c,b⟩ := belowWalk (E := E) hb hd dr ne ct.le lower
  exact repair (E := E) sf hv (fun _ _ _ _ l => l) ht le
    ⟨f,p,e,fun i hi => mem_of_mem_erase (c i hi),b⟩

def Outside (D : α → α → Prop) (q a : ℕ) :=
    ∀ T : Finset α, a < T.card → T.card < Fintype.card α →
      ∃ x ∉ T, 1 + (T.card - a + q - 1) / q ≤ (Row D x ∩ T).card

theorem outside (hq : 3 ≤ q) (hr : 2 ≤ r) (sf : Safe D q)
    (hb : Below q r) (size : Fintype.card α = q*(r-1)+a+1)
    (deg : ∀ x, r ≤ (Row D x).card) : Outside D q a := by
  intro T ht lt
  by_contra! no
  let j := (T.card-a+q-1)/q
  have jp : 1 ≤ j := (Nat.le_div_iff_mul_le (by omega)).mpr (by simp;omega)
  have jle : q*j ≤ T.card-a+q-1 := Nat.mul_div_le _ _
  have prod : q*r = q*(r-1)+q := by
    conv => lhs;rhs;rw [show r = r-1+1 by omega]
    simp [Nat.mul_add]
  have jr : j < r := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  let U := univ \ T
  have card : U.card = Fintype.card α - T.card := by simp [U,card_sdiff_of_subset]
  have le : U.card ≤ q*(r-j) := by rw [Nat.mul_sub];omega
  have low (x) (hx : x ∈ U) : r-j ≤ (U.filter (D x)).card := by
    have l : (Row D x ∩ T).card < 1+j := no x (mem_sdiff.mp hx).2
    have eq : U.filter (D x) = Row D x \ T := by
      ext y; simp [U,row,and_comm]
    rw [eq]
    have c := card_sdiff_add_card_inter (Row D x) T
    have := deg x
    omega
  obtain ⟨n,x,hn,l,p⟩ := belowWalk hb (by omega) (by omega) (card_pos.mp (by omega : 0 < U.card)) le low
  exact sf hn l p
end CR30
end
open Finset
open scoped Classical
noncomputable section
namespace CR30
variable {α : Type} [Fintype α] {D : α → α → Prop} {S : Finset α} {x y z v : α} {q r d m n a j s h : ℕ}
def H (q j : ℕ) := Nat.iterate (fun p : ℕ => p + 2 + p / (q-1)) j 0
def Z (q s i : ℕ) := Nat.iterate (H q) i (1+s)
theorem hsucc (q j : ℕ) : H q (j+1) = H q j+2+H q j/(q-1) := by
  unfold H;rw [Function.iterate_succ_apply']
theorem zsucc (q s i : ℕ) : Z q s (i+1) = H q (Z q s i) := by
  unfold Z;rw [Function.iterate_succ_apply']
theorem zpos (q s i : ℕ) : 1 ≤ Z q s i := by
  induction i with
  | zero => change 1 ≤ 1+s;omega
  | succ i ih =>
    rw [zsucc]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Z q s i ≠ 0 by omega)
    rw [hj,hsucc];exact (show 1 ≤ H q j + 2 by omega).trans (Nat.le_add_right _ _)

lemma advance (hq : 3 ≤ q) (ha : 1 ≤ a) (ht : a < m)
    (size : m ≤ a-1+(n+2+n/(q-1))) (step : 1+(m-a+q-1)/q ≤ d) :
    m ≤ a-1+n+d := by
  by_cases low : m ≤ a+n
  · have := (Nat.le_add_right 1 _).trans step;omega
  let u := m-(a+n)
  have hu : u ≤ n/(q-1)+1 := by unfold u;omega
  have k := Nat.mul_le_mul_left (q-1) hu
  rw [Nat.mul_add,Nat.mul_one] at k
  have qx : u*q = (q-1)*u+u := by
    rw [Nat.sub_mul q 1 u,one_mul,mul_comm q u]
    have := Nat.mul_le_mul_left u (show 1 ≤ q by omega)
    rw [Nat.mul_one] at this
    omega
  have e : u ≤ (m-a+q-1)/q := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have ls := Nat.mul_div_le n (q-1)
    have : m = a+n+u := by unfold u;omega
    omega
  unfold u at e
  omega

def Covers (D : α → α → Prop) (R T : Finset α) :=
  ∀ y ∈ T, ∃ x ∈ R, D x y

theorem cover (hq : 3 ≤ q) (ha : 1 ≤ a) (out : Outside D q a)
    (inc : ∀ y, ∃ x, D x y) (j : ℕ) (T : Finset α)
    (proper : T.card < Fintype.card α) (size : T.card ≤ a-1+H q j) :
    ∃ R : Finset α, R.card ≤ a-1+j ∧ R.card ≤ T.card ∧ Covers D R T := by
  choose f hf using inc
  have simple (T : Finset α) : Covers D (T.image f) T :=
    fun y hy => ⟨f y,mem_image_of_mem _ hy,hf y⟩
  induction j generalizing T with
  | zero => exact ⟨T.image f,card_image_le.trans size,card_image_le,simple T⟩
  | succ j ih =>
    by_cases sm : T.card ≤ a-1+(j+1)
    · exact ⟨T.image f,card_image_le.trans sm,card_image_le,simple T⟩
    rw [hsucc] at size
    obtain ⟨x,_,hit⟩ := out T (by omega) proper
    have c := card_sdiff_add_card_inter T (Row D x)
    rw [inter_comm] at c
    have adv := advance hq ha (by omega) size hit
    obtain ⟨R,cr,ct,cv⟩ := ih (T \ Row D x) (by omega) (by omega)
    have le := card_insert_le x R
    refine ⟨insert x R,by omega,by omega,?_⟩
    intro y hy
    by_cases h : D x y
    · exact ⟨x,mem_insert_self _ _,h⟩
    obtain ⟨u,hu,e⟩ := cv y (mem_sdiff.mpr ⟨hy,fun b => h ((row _ _ _).mp b)⟩)
    exact ⟨u,mem_insert_of_mem hu,e⟩

def Reach (D : α → α → Prop) (R : Finset α) (lo hi : ℕ) :=
  ∀ y, ∃ x ∈ R, ∃ t, lo ≤ t ∧ t ≤ hi ∧ Walk D univ t x y

lemma lift (hq : 3 ≤ q) (ha : 1 ≤ a) (out : Outside D q a)
    (inc : ∀ y, ∃ x, D x y) (j : ℕ) (R : Finset α)
    (pr : R.card < Fintype.card α) (size : R.card ≤ a-1+Z q s j)
    (h : Reach D R m n) :
    ∃ U : Finset α, U.card ≤ a+s ∧ U.card < Fintype.card α ∧ Reach D U (m+j) (n+j) := by
  induction j generalizing R m n with
  | zero =>
    change R.card ≤ a-1+(1+s) at size
    exact ⟨R,by omega,pr,h⟩
  | succ j ih =>
    rw [zsucc] at size
    obtain ⟨V,le,sm,cv⟩ := cover hq ha out inc _ R pr size
    have rr : Reach D V (1+m) (1+n) := by
      intro y
      obtain ⟨u,hu,t,l,b,p⟩ := h y
      obtain ⟨x,hx,e⟩ := cv _ hu
      exact ⟨x,hx,1+t,by omega,by omega,(Walk.step (mem_univ _) (mem_univ _) e).trans p⟩
    rw [show m+(j+1)=1+m+j by omega,show n+(j+1)=1+n+j by omega]
    exact ih V (by omega) le rr

lemma lower (hq : 3 ≤ q) (_hr : 2 ≤ r) (hi : q*(r-1)+2 ≤ H q (j+1)) :
    (q-1)*(r-1) ≤ H q j ∧ (q*(r-1)+2 < H q (j+1) → (q-1)*(r-1)+1 ≤ H q j) := by
  rw [hsucc] at hi ⊢
  have ge : 1 ≤ q-1 := by omega
  have eq : q*(r-1) = (q-1)*(r-1)+(r-1) := by
    rw [Nat.sub_mul,one_mul]; have t := Nat.mul_le_mul_right (r-1) (by omega : 1 ≤ q)
    rw [one_mul] at t
    omega
  by_cases p : H q j ≤ (q-1)*(r-1)
  · have t : H q j/(q-1) ≤ r-1 := by
      have l : H q j/(q-1) ≤ (q-1)*(r-1)/(q-1) := Nat.div_le_div_right p
      rwa [Nat.mul_div_cancel_left _ ge] at l
    omega
  · omega
end CR30
end
open Finset
open scoped Classical
noncomputable section
namespace CR30
variable {α : Type} [Fintype α] {D : α → α → Prop} {R : Finset α} {q a h : ℕ}

def Rooted (D : α → α → Prop) (R : Finset α) (w : α → ℕ) :=
  ∀ y, ∃ x ∈ R, ∃ t, 0 < t ∧ t ≤ w x ∧ Walk D univ t x y

set_option maxHeartbeats 800000 in
theorem impossible [Nonempty α] (hq : 3 ≤ q) (_ha : 1 ≤ a)
    (out : Outside D q a) (sf : Safe D q) (R : Finset α)
    (pr : R.card < Fintype.card α) (w : α → ℕ)
    (hw : ∀ x ∈ R, h ≤ w x)
    (cost : (∑ x ∈ R, w x) + (R.card-a) ≤ q + (R.card-a)*h)
    (all : Rooted D R w) : False := by
  induction R using WellFounded.induction (measure (fun T : Finset α => T.card)).wf generalizing w with
  | h R ih =>
    obtain ⟨u,hu,_⟩ := all (Classical.arbitrary α)
    have drop (u v x : α) (b : ℕ) (mu : u ∈ R) (mv : v ∈ R) (diff : v ≠ u)
        (fresh : x ∉ (R.erase u).erase v)
        (bh : h ≤ b)
        (budget : b + (R.card-1-a) + ((R.card-a)*h) ≤
          w u + w v + (R.card-a) + (R.card-1-a)*h)
        (reach : ∀ z, z = u ∨ z = v → ∃ t, t + w z ≤ b ∧ Walk D univ t x z) :
        ∃ U : Finset α, U.card + 1 = R.card ∧ ∃ f : α → ℕ,
          (∀ y ∈ U, h ≤ f y) ∧
          (∑ y ∈ U, f y) + (U.card-a) ≤ q + (U.card-a)*h ∧ Rooted D U f := by
      let T := (R.erase u).erase v
      have vt : v ∈ R.erase u := mem_erase.mpr ⟨diff,mv⟩
      let f := fun y => if y = x then b else w y
      have lt (y) (hy : y ∈ T) : f y = w y := by
        have yx : y ≠ x := by rintro rfl;exact fresh hy
        simp [f,yx]
      have tr : T ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
      have ct : (insert x T).card + 1 = R.card := by
        rw [card_insert_of_notMem fresh,card_erase_add_one vt,card_erase_add_one mu]
      refine ⟨insert x T,ct,f,?_,?_,?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · simpa [f] using bh
        · rw [lt y hy];exact hw y (tr hy)
      · rw [sum_insert fresh,show f x = b by simp [f],sum_congr (rfl : T=T) lt]
        have c : (∑ y ∈ T, w y) + w v = ∑ y ∈ R.erase u, w y := sum_erase_add _ w vt
        have d := sum_erase_add R w mu
        rw [← d,← c] at cost
        rw [show (insert x T).card = R.card-1 by omega]
        exact (show b + (∑ y ∈ T, w y) + (R.card-1-a) ≤ q + (R.card-1-a)*h by omega)
      · intro y
        obtain ⟨z,hz,n,hn,bz,p⟩ := all y
        by_cases pick : z = u ∨ z = v
        · obtain ⟨t,bt,g⟩ := reach z pick
          exact ⟨x,mem_insert_self _ _,t+n,by omega,by rw [show f x = b by simp [f]];omega,g.trans p⟩
        · have zt : z ∈ T := by simp [T,hz,not_or.mp pick]
          exact ⟨z,mem_insert_of_mem zt,n,hn,by rw [lt _ zt];exact bz,p⟩
    have small : ∃ U : Finset α, U.card + 1 = R.card ∧ ∃ f : α → ℕ,
          (∀ y ∈ U, h ≤ f y) ∧
          (∑ y ∈ U, f y) + (U.card-a) ≤ q + (U.card-a)*h ∧ Rooted D U f := by
      by_cases le : R.card ≤ a
      · obtain ⟨x,hx,t,ht,tx,p⟩ := all u
        have c : R.card-a = 0 := by omega
        have c' : R.card-1-a = 0 := by omega
        by_cases eq : x = u
        · have l : w x ≤ ∑ y ∈ R, w y := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hx
          rw [c,zero_mul] at cost
          subst x
          exact (sf ht (by omega) p).elim
        have wx := hw x hx
        refine drop u x x (w u+w x) hu hx eq (notMem_erase _ _) (by omega) (by rw [c,c']) ?_
        rintro z (rfl|rfl)
        · exact ⟨t,by omega,p⟩
        · exact ⟨0,by omega,fun _ => z,rfl,rfl,fun _ _ => mem_univ _,fun _ h => by omega⟩
      · obtain ⟨x,hx,c⟩ := out R (by omega) pr
        have two : 1 < (Row D x ∩ R).card := by
          have pos : 1 ≤ (R.card-a+q-1)/q :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by simp;omega)
          omega
        obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp two
        obtain ⟨xy,yr⟩ := mem_inter.mp hy
        obtain ⟨xz,zr⟩ := mem_inter.mp hz
        have wy := hw _ yr
        have wz := hw _ zr
        have eq : (R.card-a)*h = (R.card-1-a)*h+h := by
          conv => lhs;lhs;rw [show R.card-a = R.card-1-a+1 by omega]
          rw [Nat.add_mul,one_mul]
        refine drop y z x (1+max (w y) (w z)) yr zr ne.symm
          (fun t => hx (mem_of_mem_erase (mem_of_mem_erase t))) (by omega) (by omega) ?_
        rintro t (rfl|rfl)
        · exact ⟨1,by omega,Walk.step (mem_univ _) (mem_univ _) ((row _ _ _).mp xy)⟩
        · exact ⟨1,by omega,Walk.step (mem_univ _) (mem_univ _) ((row _ _ _).mp xz)⟩
    obtain ⟨U,ct,f,hf,bd,cov⟩ := small
    exact ih U (show U.card < R.card by omega) (by omega) f hf bd cov
end CR30
end
open Finset
open scoped Classical
noncomputable section
namespace CR30
variable {α : Type} [Fintype α] [Nonempty α] {D : α → α → Prop} {q r a h j s : ℕ}

set_option maxHeartbeats 800000 in
lemma first (hq : 3 ≤ q) (hr : 2 ≤ r) (ha : 1 ≤ a)
    (out : Outside D q a) (sf : Safe D q)
    (inc : ∀ y, ∃ x, D x y) (deg : ∀ x, r ≤ (Row D x).card)
    (hl : ∀ x, ¬D x x) (size : Fintype.card α = q*(r-1)+a+1)
    (eq : q = a*(j+1)+s)
    (hi : q*(r-1)+2 ≤ Z q s (j+1)) (strict : j=0 → q*(r-1)+2 < Z q s (j+1)) :
    False := by
  let y := Classical.arbitrary α
  let B := if j = 0 then Row D y else insert y (Row D y)
  have pos := zpos q s j
  let k := Z q s j - 1
  have zz : Z q s (j+1) = H q (k+1) := by
    rw [zsucc,show k+1 = Z q s j by unfold k;omega]
  rw [zz] at hi strict
  obtain ⟨lo,more⟩ := lower hq hr hi
  have big : r ≤ B.card ∧ (j ≠ 0 → r+1 ≤ B.card) := by
    have dg := deg y
    have no : y ∉ Row D y := fun h => hl y ((row _ _ _).mp h)
    unfold B
    split
    · exact ⟨dg,by intro l;contradiction⟩
    · rw [card_insert_of_notMem no];omega
  let T := univ \ B
  have c : T.card+B.card = Fintype.card α := by
    unfold T;rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have pr : T.card < Fintype.card α := by omega
  have sm : T.card ≤ a-1+H q k := by
    have id : (q-1)*(r-1)+(r-1) = q*(r-1) := by
      rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel]
      have z := Nat.mul_le_mul_right (r-1) (show 1 ≤ q by omega)
      rwa [one_mul] at z
    by_cases e : j = 0
    · have := more (strict e);omega
    · have := big.2 e;omega
  obtain ⟨P,le,ct,cv⟩ := cover hq ha out inc k T pr sm
  let R := insert y P
  have bound : R.card ≤ P.card+1 := card_insert_le _ _
  have reach : Reach D R (if j = 0 then 1 else 0) 1 := by
    intro z
    by_cases e : z ∈ Row D y
    · exact ⟨y,mem_insert_self _ _,1,by split <;> omega,le_rfl,
        Walk.step (mem_univ _) (mem_univ _) ((row _ _ _).mp e)⟩
    by_cases l : j ≠ 0 ∧ z = y
    · obtain ⟨l,ez⟩ := l
      subst z
      exact ⟨y,mem_insert_self _ _,0,by simp [l],by omega,fun _ => y,rfl,rfl,fun _ _ => mem_univ _,fun _ h => by omega⟩
    have zt : z ∈ T := by
      simp only [T,mem_sdiff,mem_univ,true_and,B]
      split
      · exact e
      · rename_i hi; exact fun u => (mem_insert.mp u).elim (fun g => l ⟨hi,g⟩) e
    obtain ⟨x,hx,t⟩ := cv z zt
    exact ⟨x,mem_insert_of_mem hx,1,by split <;> omega,le_rfl,Walk.step (mem_univ _) (mem_univ _) t⟩
  have lim : R.card ≤ a-1+Z q s j := by unfold k at le;omega
  obtain ⟨U,bu,pu,all⟩ := lift hq ha out inc j R (by omega) lim reach
  have cost : (∑ _x ∈ U, (j+1)) + (U.card-a) ≤ q + (U.card-a)*(j+1) := by
    rw [Finset.sum_const_nat (m := j+1) (fun _ _ => rfl)]
    by_cases le : U.card ≤ a
    · have := Nat.mul_le_mul_right (j+1) le
      rw [Nat.sub_eq_zero_of_le le,zero_mul];omega
    · rw [Nat.sub_mul];omega
  apply impossible (h := j+1) hq ha out sf U pu (fun _ => j+1) (fun _ _ => le_rfl) cost
  intro z
  obtain ⟨x,hx,t,l,b,p⟩ := all z
  exact ⟨x,hx,t,by split at l <;> omega,by change t ≤ j+1;omega,p⟩

lemma finalBound (hq : 3 ≤ q) (hr : 2 ≤ r) (ha : 1 ≤ a) (aq : a ≤ q)
    (out : Outside D q a) (sf : Safe D q)
    (inc : ∀ y, ∃ x, D x y) (deg : ∀ x, r ≤ (Row D x).card)
    (hl : ∀ x, ¬D x x) (size : Fintype.card α = q*(r-1)+a+1) :
    Z q (q % a) (q/a) ≤ q*(r-1)+2 ∧ (2 ≤ q/a → Z q (q % a) (q/a) < q*(r-1)+2) := by
  have pos : 1 ≤ q/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using aq)
  have eq := (Nat.div_add_mod q a).symm
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show q/a ≠ 0 by omega)
  rw [e] at eq ⊢
  have f := first hq hr ha out sf inc deg hl size eq
  constructor
  · by_contra! bad
    exact f bad.le (fun _ => bad)
  · intro hi
    by_contra! bad
    exact f bad (by omega)
end CR30
end

open CR30

theorem Conjectures.CaccettaHaggkvist.MinimalCounterexampleCoveringAndReturn : (by
  classical
  let row {α : Type} [Fintype α] (D : α → α → Prop) (x : α) := Finset.univ.filter (D x)
  let walkIn {α : Type} (D : α → α → Prop) (S : Finset α) (t : ℕ) (u v : α) : Prop :=
    ∃ f : ℕ → α, f 0 = u ∧ f t = v ∧ (∀ i ≤ t, f i ∈ S) ∧ ∀ i < t, D (f i) (f (i + 1))
  let exactDistIn {α : Type} (D : α → α → Prop) (S : Finset α) (t : ℕ) (u v : α) : Prop :=
    walkIn D S t u v ∧ ∀ k < t, ¬ walkIn D S k u v
  let cycleOfLength {α : Type} (D : α → α → Prop) (m : ℕ) : Prop :=
    ∃ f : Fin m → α, Function.Injective f ∧
      ∀ i, D (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  let qFree {α : Type} (D : α → α → Prop) (q : ℕ) : Prop :=
    ∀ m, 2 ≤ m → m ≤ q → ¬ cycleOfLength D m
  let minDegBelow (q r : ℕ) : Prop :=
    ∀ (β : Type) [Fintype β] [Nonempty β] (E : β → β → Prop) (d : ℕ),
      1 ≤ d → d < r → (∀ x, ¬ E x x) → (∀ x, d ≤ (row E x).card) →
      Fintype.card β ≤ q * d → ¬ qFree E q
  let HStep (q j : ℕ) : ℕ := Nat.iterate (fun prev : ℕ => prev + 2 + prev / (q - 1)) j 0
  let ZSeq (q s i : ℕ) : ℕ := Nat.iterate (HStep q) i (1 + s)
  exact ∀ (α : Type) [Fintype α] [Nonempty α] (D : α → α → Prop) (q r : ℕ),
    3 ≤ q → 2 ≤ r → (∀ x, ¬ D x x) → (∀ x, r ≤ (row D x).card) →
    (∀ y, ∃ x, D x y) → qFree D q →
    q * (r - 1) + 2 ≤ Fintype.card α → Fintype.card α ≤ q * r →
    minDegBelow q r →
    let a := Fintype.card α - q * (r - 1) - 1
    let h := q / a
    let s := q % a
    (∀ (d : ℕ) (S : Finset α), 1 ≤ d → d < r → S.card = q * d + 1 →
      (∀ x ∈ S, d ≤ (row D x ∩ S).card) → ∀ v ∈ S,
      ∃ u ∈ S, D u v ∧ (row D u ∩ S).card = d ∧ ((row D v ∩ S) \ (row D u ∩ S)).Nonempty ∧
        ∀ w ∈ (row D v ∩ S) \ (row D u ∩ S), exactDistIn D S (q - 1) w u) ∧
    (∀ T : Finset α, a < T.card → T.card < Fintype.card α →
      ∃ x ∉ T, 1 + (T.card - a + q - 1) / q ≤ (row D x ∩ T).card) ∧
    (ZSeq q s h ≤ q * (r - 1) + 2 ∧ (2 ≤ h → ZSeq q s h < q * (r - 1) + 2))) := by
 
  classical
  dsimp only
  intro α inst ne D q r hq hr hl deg inc free lo hi hb
  let a := Fintype.card α - q*(r-1) - 1
  have ha : 1 ≤ a := by unfold a;omega
  have se : Fintype.card α = q*(r-1)+a+1 := by unfold a;omega
  have aq : a ≤ q := by
    have p : q*(r-1)+q = q*r := by
      rw [← Nat.mul_succ,show (r-1).succ = r by omega]
    omega
  have sf := CR30.safe (D := D) (q := q) hl free
  have out := CR30.outside hq hr sf hb se deg
  exact ⟨CR30.returns hq hl sf hb,out,CR30.finalBound hq hr ha aq out sf inc deg hl se⟩
