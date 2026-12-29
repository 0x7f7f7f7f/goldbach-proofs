import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

def append (S A : Finset ℤ) : Finset ℤ := S.biUnion fun s => A.image fun a => s+a

theorem append_iff : x ∈ append S A ↔ ∃ s ∈ S, ∃ a ∈ A, s+a=x := by
  simp [append]

theorem put (hx : x ∈ S) (ha : u ∈ A) : x+u ∈ append S A :=
  append_iff.mpr ⟨x,hx,u,ha,rfl⟩

theorem keep (h : 0 ∈ A) : S ⊆ append S A := fun _ w => by simpa using put w h

theorem enlarge {S' : Finset ℤ} (g : S ⊆ T) (m : A ⊆ S') : append S A ⊆ append T S' := by
  intro x hx
  obtain ⟨s,hs,a,ha,rfl⟩ := append_iff.mp hx
  exact put (g hs) (m ha)

theorem exchange (S T A : Finset ℤ) :
    append (append S T) A = append (append S A) T := by
  have one : ∀ U V : Finset ℤ, append (append S U) V ⊆ append (append S V) U := by
    intro U V x hx
    obtain ⟨s,hs,a,ha,rfl⟩ := append_iff.mp hx
    obtain ⟨t,ht,b,hb,rfl⟩ := append_iff.mp hs
    rw [add_right_comm]
    exact put (put ht ha) hb
  exact Subset.antisymm (one T A) (one A T)

def residues (p : ℤ) (S : Finset ℤ) := S.image fun x => x % p

def mass (p : ℤ) (S : Finset ℤ) : ℤ := (residues p S).card

theorem residue_iff : x % p ∈ residues p S ↔ ∃ t ∈ S, t ≡ x [ZMOD p] := mem_image

theorem here (p : ℤ) (hx : x ∈ S) : x % p ∈ residues p S :=
  residue_iff.mpr ⟨x,hx,Int.ModEq.refl _⟩

theorem mass_le (hp : 0 < p) (S : Finset ℤ) : mass p S ≤ p := by
  have sub : residues p S ⊆ Ico 0 p := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩
  have m := card_le_card sub
  rw [Int.card_Ico] at m
  unfold mass
  omega

theorem up (p : ℤ) (g : S ⊆ T) : residues p S ⊆ residues p T :=
  image_mono (fun x => x % p) g

theorem more (p : ℤ) (g : S ⊆ T) : mass p S ≤ mass p T := by
  unfold mass
  exact_mod_cast card_le_card (up p g)

theorem grow (g : S ⊆ T) (hx : x ∈ T) (w : x % p ∉ residues p S) :
    mass p S + 1 ≤ mass p T := by
  have c := card_le_card (insert_subset (here p hx) (up p g))
  rw [card_insert_of_notMem w] at c
  unfold mass
  omega

theorem twice (g : S ⊆ T) (hx : x ∈ T) (hy : y ∈ T)
    (v : x % p ∉ residues p S) (w : y % p ∉ residues p S) (a : ¬x ≡ y [ZMOD p]) :
    mass p S + 2 ≤ mass p T := by
  have c := card_le_card (insert_subset (here p hx) (insert_subset (here p hy) (up p g)))
  have n : x % p ∉ insert (y % p) (residues p S) :=
    fun t => (mem_insert.mp t).elim a v
  rw [card_insert_of_notMem n,card_insert_of_notMem w] at c
  unfold mass
  omega

theorem jump (p x : ℤ) : x+p ≡ x [ZMOD p] := by
  exact Int.modEq_iff_dvd.mpr (by simp)

theorem next (a : x ≡ y [ZMOD p]) (g : x < y) : x + p ≤ y := by
  have n := Int.le_of_dvd (sub_pos.mpr g) a.dvd
  omega

theorem rounding (a : x ≡ y [ZMOD p]) (g : y - x < d*p+p) : y-x ≤ d*p := by
  by_contra! f
  have w : p ∣ y-x-d*p := Int.dvd_sub a.dvd (Int.dvd_mul_left _ _)
  have z := Int.le_of_dvd (show 0 < y-x-d*p by omega) w
  omega

def Span (p : ℤ) (S : Finset ℤ) (d : ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ a ∈ S, ∃ b ∈ S,
    a ≡ x [ZMOD p] ∧ b ≡ y [ZMOD p] ∧ a-b ≤ d

structure Gap (p : ℤ) (S : Finset ℤ) (x y : ℤ) : Prop where
  left : x ∈ S
  right : y ∈ S
  same : x ≡ y [ZMOD p]
  lt : x < y
  empty : ∀ t ∈ S, t ≡ x [ZMOD p] → t ≤ x ∨ y ≤ t

def Mesh (p : ℤ) (S : Finset ℤ) (d : ℤ) : Prop :=
  ∀ x y, Gap p S x y → y - x ≤ d

theorem Span.weaken (s : Span p S b) (v : b ≤ d) : Span p S d := by
  intro x hx y hy
  obtain ⟨a,ha,c,hc,i,j,r⟩ := s x hx y hy
  exact ⟨a,ha,c,hc,i,j,r.trans v⟩

theorem Mesh.weaken (s : Mesh p S b) (v : b ≤ d) : Mesh p S d :=
  fun x y g => (s x y g).trans v

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

theorem Mesh.cut (m : Mesh p S b) (g : x < y)
    (ex : ∀ z ∈ S, z ≡ x [ZMOD p] → z ≤ x ∨ y ≤ z)
    (l : ∃ z ∈ S, z ≡ x [ZMOD p] ∧ z ≤ x)
    (r : ∃ z ∈ S, z ≡ x [ZMOD p] ∧ y ≤ z) : y-x ≤ b := by
  let L := S.filter fun z => z ≡ x [ZMOD p] ∧ z ≤ x
  let R := S.filter fun z => z ≡ x [ZMOD p] ∧ y ≤ z
  obtain ⟨s,t,a⟩ := l
  obtain ⟨k,j,c⟩ := r
  have lo : L.Nonempty := ⟨s,mem_filter.mpr ⟨t,a⟩⟩
  have hi : R.Nonempty := ⟨k,mem_filter.mpr ⟨j,c⟩⟩
  obtain ⟨lc,ls,lv⟩ := mem_filter.mp (L.max'_mem lo)
  obtain ⟨rc,rs,rv⟩ := mem_filter.mp (R.min'_mem hi)
  have w : Gap p S (L.max' lo) (R.min' hi) := by
    refine ⟨lc,rc,ls.trans rs.symm,by omega,?_⟩
    intro z u e
    have f := e.trans ls
    rcases ex z u f with left|right
    · exact Or.inl (L.le_max' z (mem_filter.mpr ⟨u,f,left⟩))
    · exact Or.inr (R.min'_le z (mem_filter.mpr ⟨u,f,right⟩))
  have h := m _ _ w
  omega

theorem Mesh.middle (hp : 0 < p) (m : Mesh p S p) (hx : x ∈ S) (hy : y ∈ S)
    (a : x ≡ u [ZMOD p]) (b : y ≡ u [ZMOD p]) (f : x ≤ u) (g : u ≤ y) : u ∈ S := by
  by_contra bad
  have t : x < u := lt_of_le_of_ne f (fun e => bad (e ▸ hx))
  have w : u < y := lt_of_le_of_ne g (fun e => bad (e.symm ▸ hy))
  have lp := next a t
  have rp := next b.symm w
  have e : u-p ≡ u [ZMOD p] := by
    simp
  have impossible := m.cut (x := u-p) (y := u+p) (by omega) (by
    intro z hz c
    rcases lt_or_gt_of_ne (show z ≠ u from fun h => bad (h ▸ hz)) with l|r
    · exact Or.inl (by have v := next (c.trans e) l; omega)
    · exact Or.inr (next (c.trans e).symm r))
    ⟨x,hx,a.trans e.symm,by omega⟩ ⟨y,hy,b.trans e.symm,rp⟩
  omega

theorem Gap.part (g : Gap p S x y) (t : T ⊆ S) (u : Mesh p T b)
    (l : ∃ z ∈ T, z ≡ x [ZMOD p] ∧ z ≤ x)
    (r : ∃ z ∈ T, z ≡ x [ZMOD p] ∧ y ≤ z) : y-x ≤ b :=
  u.cut g.lt (fun z h => g.empty z (t h)) l r

theorem Gap.across {i j : ℤ} (g : Gap p (append S A) x y)
    (l : i ∈ S) (r : j ∈ S) (a : u ∈ A) (c : v ∈ A)
    (e : i+u=x) (f : j+v=y)
    (m : Mesh p S b) (s : Span p S d) : y-x ≤ b ∨ y-x ≤ d+v-u := by
  obtain ⟨w,hw,z,hz,mw,mz,h⟩ := s j r i l
  subst x y
  have nz := mz.add_right u
  have nw := (mw.add_right v).trans g.same.symm
  have lt := g.lt
  rcases g.empty _ (put hz a) nz with left|right
  · rcases g.empty _ (put hw c) nw with le|ge
    · left
      have k := m.cut (x := i+u-v) (y := j) (by omega) (by
        intro t ht eq
        have a' : t+v ≡ i+u [ZMOD p] := by simpa using eq.add_right v
        have test := g.empty _ (put ht c) a'
        omega) ⟨w,hw,by simpa using nw.sub_right v,by omega⟩
          ⟨j,r,by simpa using g.same.symm.sub_right v,le_rfl⟩
      omega
    · right
      omega
  · left
    have k := m.cut (x := i) (y := j+v-u) (by omega) (by
      intro t ht eq
      have test := g.empty _ (put ht a) (eq.add_right u)
      omega) ⟨i,l,Int.ModEq.refl _,le_rfl⟩ ⟨z,hz,mz,by omega⟩
    omega

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

def Box (h : ℤ) (A : Finset ℤ) := 0 ∈ A ∧ ∀ u ∈ A, 0 ≤ u ∧ u ≤ h

def Frame (p : ℤ) (A : Finset ℤ) := Box p A ∧ p ∈ A

theorem Span.transfer {i j : ℤ} (q : Span p S d) (l : i ∈ S) (r : j ∈ S)
    (a : u ∈ A) (c : v ∈ A) (e : i+u ≡ x [ZMOD p]) (f : j+v ≡ y [ZMOD p])
    (h : d+u-v ≤ b) :
    ∃ a ∈ append S A, ∃ t ∈ append S A, a ≡ x [ZMOD p] ∧ t ≡ y [ZMOD p] ∧ a-t ≤ b := by
  obtain ⟨z,hz,w,hw,eq,eq',g⟩ := q i l j r
  exact ⟨_,put hz a,_,put hw c,(eq.add_right u).trans e,(eq'.add_right v).trans f,by omega⟩

theorem Span.same (q : Span p S d) (a : 0 ∈ A)
    (e : mass p (append S A) ≤ mass p S) : Span p (append S A) d := by
  intro x hx y hy
  have old (z : ℤ) (hz : z ∈ append S A) : ∃ i ∈ S, i ≡ z [ZMOD p] := by
    apply residue_iff.mp
    by_contra bad
    have := grow (keep a) hz bad
    omega
  obtain ⟨i,l,u⟩ := old x hx
  obtain ⟨j,r,v⟩ := old y hy
  exact q.transfer l r a a (by simpa) (by simpa) (by omega)

theorem Span.move (q : Span p S d) (a : Box h A) : Span p (append S A) (d+h) := by
  intro x hx y hy
  obtain ⟨i,l,u,c,rfl⟩ := append_iff.mp hx
  obtain ⟨j,r,v,f,rfl⟩ := append_iff.mp hy
  have b' := a.2 _ c
  have b'' := a.2 _ f
  exact q.transfer l r c f (Int.ModEq.refl _) (Int.ModEq.refl _) (by omega)

theorem Span.increase (hp : 0 ≤ h) (q : Span p S d) (a : Box h A) :
    Span p (append S A) (d+(mass p (append S A)-mass p S)*h) := by
  have u := more p (keep (S := S) a.1)
  rcases eq_or_lt_of_le u with e|g
  · rw [e,sub_self,zero_mul,add_zero]
    exact q.same a.1 e.ge
  exact (q.move a).weaken (by nlinarith)

theorem Span.frame (hp : 0 < p) (q : Span p S d) (a : Frame p A) :
    Span p (append S A) (d+(mass p (append S A)-mass p S-1)*p) := by
  intro x hx y hy
  obtain ⟨i,l,u,c,ei⟩ := append_iff.mp hx
  obtain ⟨j,r,v,f,ej⟩ := append_iff.mp hy
  have cu := a.1.2 _ c
  have cv := a.1.2 _ f
  have z := a.1.1
  have sub := keep (S := S) z
  have nz := more p sub
  by_cases left : x % p ∈ residues p S
  · obtain ⟨s,hs,sl⟩ := residue_iff.mp left
    have ex : s+0 ≡ x [ZMOD p] := by simpa
    by_cases right : y % p ∈ residues p S
    · obtain ⟨t,ht,tr⟩ := residue_iff.mp right
      exact q.transfer hs ht z a.2 ex ((jump p t).trans tr) (by nlinarith)
    · have g := grow sub hy right
      exact q.transfer hs r z f ex (by rw [ej]) (by nlinarith)
  · have g := grow sub hx left
    by_cases right : y % p ∈ residues p S
    · obtain ⟨t,ht,tr⟩ := residue_iff.mp right
      exact q.transfer l ht c a.2 (by rw [ei]) ((jump p t).trans tr) (by nlinarith)
    · by_cases eq : x ≡ y [ZMOD p]
      · exact q.transfer l l c c (by rw [ei]) (by rw [ei]; exact eq) (by nlinarith)
      · have k := twice sub hx hy left right eq
        exact q.transfer l r c f (by rw [ei]) (by rw [ej]) (by nlinarith)

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

inductive Pile (p : ℤ) : ℕ → ℕ → Finset ℤ → Prop where
  | zero : Pile p 0 0 {0}
  | add {n m : ℕ} {S A : Finset ℤ} :
    Pile p n m S → Frame p A → Pile p (n+1) (m+A.card) (append S A)

variable {n m : ℕ}

def offset (p : ℤ) (S : Finset ℤ) (n : ℕ) : ℤ :=
  (mass p S-1-n)*p

theorem Pile.span (hp : 0 < p) (g : Pile p n m S) : Span p S (offset p S n) := by
  induction g with
  | zero =>
    intro x hx y hy
    simp at hx hy
    subst x y
    refine ⟨0,by simp,0,by simp,Int.ModEq.refl _,Int.ModEq.refl _,?_⟩
    simp [offset,mass,residues]
  | @add n m S A _ a ih =>
    apply (ih.frame hp a).weaken
    unfold offset
    push_cast
    nlinarith

theorem offset_mono (hp : 0 < p) (s : S ⊆ T) (n : ℕ) : offset p S n ≤ offset p T n := by
  have e := more p s
  unfold offset
  exact mul_le_mul_of_nonneg_right (by omega) hp.le

theorem offset_more (hp : 0 < p) (s : S ⊆ T) (xT : x ∈ T)
    (e : x % p ∉ residues p S) (n : ℕ) :
    offset p S n ≤ offset p T (n+1) := by
  have w := grow s xT e
  unfold offset
  exact mul_le_mul_of_nonneg_right (by omega) hp.le

theorem Pile.rise (d : Pile p n m S) (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) :
    ∃ (k l : ℕ) (T A : Finset ℤ) (s t a b : ℤ),
      Pile p k l T ∧ Frame p A ∧ n=k+1 ∧ m=l+A.card ∧ S=append T A ∧
      s ∈ T ∧ t ∈ T ∧ a ∈ A ∧ b ∈ A ∧ s+a=x ∧ t+b=y ∧ a<b := by
  induction d generalizing x y with
  | zero => simp at hx hy; omega
  | @add n m S A prev frame ih =>
    obtain ⟨i,si,u,au,rfl⟩ := append_iff.mp hx
    obtain ⟨j,sj,v,av,rfl⟩ := append_iff.mp hy
    by_cases test : u < v
    · exact ⟨n,m,S,A,i,j,u,v,prev,frame,rfl,rfl,rfl,si,sj,au,av,rfl,rfl,test⟩
    obtain ⟨k,l,T,E,s,t,a,b,w,f,e,e',rfl,st,tt,ae,be,ej,eq,ab⟩ :=
      ih si sj (by omega)
    exact ⟨k+1,l+A.card,append T A,E,s+u,t+v,a,b,w.add frame,f,by omega,by omega,
      exchange _ _ _,put st au,put tt av,ae,be,by omega,by omega,ab⟩

theorem Pile.fewer (f : Pile p n m S) (a : Frame p A)
    (z : u ≠ 0) (b : u ≠ p) :
    Pile p (n+1) (m+(A.erase u).card) (append S (A.erase u)) := by
  apply f.add
  exact ⟨⟨mem_erase.mpr ⟨z.symm,a.1.1⟩,fun i s => a.1.2 i (mem_of_mem_erase s)⟩,
    mem_erase.mpr ⟨b.symm,a.2⟩⟩

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {n m : ℕ}

theorem Pile.mesh (hp : 0 < p) (w : Pile p n m S) :
    Mesh p S (max p (offset p S n)) := by
  induction m using Nat.strong_induction_on generalizing n S with
  | ind m ih =>
    intro x y g
    by_cases small : y-x ≤ p
    · exact small.trans (le_max_left _ _)
    obtain ⟨k,l,T,E,s,t,a,c,f,r,rfl,rfl,rfl,st,tt,ae,ce,eqx,eqy,lt⟩ :=
      w.rise g.left g.right g.lt
    have ab := r.1.2 a ae
    have cb := r.1.2 c ce
    have ap : a < p := by omega
    have cz : 0 < c := by omega
    have az : a ≠ 0 := by
      intro bad
      have key : x+p ∈ append T E := by
        have e : x = s := by omega
        rw [e]
        exact put st r.2
      have d := g.empty _ key (jump p x)
      omega
    have cp : c ≠ p := by
      intro bad
      have y' : t+p=y := by omega
      have same : t ≡ x [ZMOD p] :=
        (jump p t).symm.trans (by rw [y']; exact g.same.symm)
      have d := g.empty _ (keep r.1.1 tt) same
      omega
    have shrink : ∀ z ∈ E, z ≠ 0 → z ≠ p →
        Mesh p (append T (E.erase z)) (max p (offset p (append T E) (k+1))) := by
      intro z ze z0 zp
      have cmp := card_erase_lt_of_mem ze
      have b' := ih _ (show l+(E.erase z).card < l+E.card by omega) (f.fewer r z0 zp)
      exact b'.weaken (max_le_max (le_refl _)
        (offset_mono hp (enlarge (Subset.refl _) (erase_subset _ _)) _))
    by_cases old : x % p ∈ residues p T
    · obtain ⟨z,zt,nz⟩ := residue_iff.mp old
      rcases g.empty _ (keep r.1.1 zt) nz with le|ge
      · have m' := shrink a ae az ap.ne
        have e0 := mem_erase.mpr ⟨az.symm,r.1.1⟩
        have ec := mem_erase.mpr ⟨lt.ne.symm,ce⟩
        exact g.part (enlarge (Subset.refl _) (erase_subset _ _)) m'
          ⟨z,keep e0 zt,nz,le⟩ ⟨y,eqy ▸ put tt ec,g.same.symm,le_rfl⟩
      · have m' := shrink c ce cz.ne' cp
        have e0 := mem_erase.mpr ⟨cz.ne,r.1.1⟩
        have ea := mem_erase.mpr ⟨lt.ne,ae⟩
        exact g.part (enlarge (Subset.refl _) (erase_subset _ _)) m'
          ⟨x,eqx ▸ put st ea,Int.ModEq.refl _,le_rfl⟩ ⟨z,keep e0 zt,nz,ge⟩
    · have inc := offset_more hp (keep r.1.1) g.left old k
      have pos := card_pos.mpr (show E.Nonempty from ⟨a,ae⟩)
      have across := g.across st tt ae ce eqx eqy (ih l (by omega) f) (f.span hp)
      rcases across with within|between
      · exact within.trans (max_le_max (le_refl _) inc)
      · apply le_max_of_le_right
        apply rounding g.same
        unfold offset at inc between
        omega

theorem Pile.full (hp : 0 < p) (w : Pile p n m S) (h : mass p S ≤ (n:ℤ)+2) :
    Mesh p S p := by
  apply (w.mesh hp).weaken
  apply max_le le_rfl
  unfold offset
  nlinarith

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {n m : ℕ}

def margin (p h : ℤ) (S : Finset ℤ) := (mass p S-p-1)*h+p

def Ready (p h : ℤ) (S : Finset ℤ) :=
  Mesh p S p ∧ Span p S (margin p h S)

def Close (p : ℤ) (S : Finset ℤ) :=
  Mesh p S p ∧ Span p S ((mass p S-p+1)*p)

theorem margin_le (hp : 0 < p) (hh : 0 ≤ h) (S : Finset ℤ) : margin p h S + h ≤ p := by
  have z := mass_le hp S
  unfold margin
  nlinarith

theorem Mesh.extra (m : Mesh p S p) (d' : Span p S d) (a : Box h A)
    (lt : d+h < p+p) : Mesh p (append S A) p := by
  intro x y g
  obtain ⟨i,si,u,au,rfl⟩ := append_iff.mp g.left
  obtain ⟨j,sj,v,av,rfl⟩ := append_iff.mp g.right
  rcases g.across si sj au av rfl rfl m d' with le|jump'
  · exact le
  · have ab := a.2 _ au
    have cd := a.2 _ av
    have v' := rounding (d := 1) g.same (by omega)
    omega

theorem Ready.more (hp : 0 < p) (s : Ready p h S) (a : Box h A) :
    Ready p h (append S A) := by
  have q := (a.2 0 a.1).2
  refine ⟨s.1.extra s.2 a (by have := margin_le hp q S; omega),?_⟩
  apply (s.2.increase q a).weaken
  unfold margin
  nlinarith

theorem Close.more (hp : 0 < p) (s : Close p S) (a : Box (p-1) A) :
    Close p (append S A) := by
  have g := mass_le hp S
  have f : (mass p S-p+1)*p ≤ p := by nlinarith
  refine ⟨s.1.extra s.2 a (by omega),?_⟩
  have q : Box p A := ⟨a.1,fun x v => ⟨(a.2 _ v).1,by have := (a.2 _ v).2; omega⟩⟩
  apply (s.2.increase hp.le q).weaken
  nlinarith

theorem Pile.hasZero (g : Pile p n m S) : 0 ∈ S := by
  induction g with
  | zero => simp
  | add _ a ih => exact keep a.1.1 ih

theorem Pile.ready (hp : 0 < p) (ph : p ≤ h) (g : Pile p n m S) (c : h ≤ (n:ℤ)+1) :
    Ready p h S := by
  have cnt := mass_le hp S
  have one : 1 ≤ mass p S := by
    have w := card_pos.mpr (show (residues p S).Nonempty from ⟨_,here p g.hasZero⟩)
    unfold mass
    omega
  refine ⟨g.full hp (by omega), (g.span hp).weaken ?_⟩
  unfold margin offset
  nlinarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr ph),
    mul_nonneg (sub_nonneg.mpr c) hp.le]

theorem Pile.close (hp : 0 < p) (g : Pile p n m S) (c : p ≤ (n:ℤ)+2) :
    Close p S := by
  have z := mass_le hp S
  refine ⟨g.full hp (by omega), (g.span hp).weaken ?_⟩
  unfold offset
  exact mul_le_mul_of_nonneg_right (by omega) hp.le

inductive Extend (h : ℤ) (S : Finset ℤ) : Finset ℤ → Prop where
  | start : Extend h S S
  | next {T A : Finset ℤ} : Extend h S T → Box h A → Extend h S (append T A)

theorem Ready.extend (hp : 0 < p) (r : Ready p h S) (add : Extend h S T) :
    Ready p h T := by
  induction add with
  | start => exact r
  | next _ a ih => exact ih.more hp a

theorem Close.extend (hp : 0 < p) (r : Close p S) (add : Extend (p-1) S T) :
    Close p T := by
  induction add with
  | start => exact r
  | next _ a ih => exact ih.more hp a

theorem fill (hp : 0 < p) (ph : p ≤ h) (g : Pile p n m S)
    (c : h ≤ (n:ℤ)+1) (add : Extend h S T)
    (hx : x ∈ T) (hy : y ∈ T) (a : x ≡ u [ZMOD p]) (b : y ≡ u [ZMOD p])
    (f : x ≤ u) (q : u ≤ y) : u ∈ T :=
  ((g.ready hp ph c).extend hp add).1.middle hp hx hy a b f q

theorem fillLargest (hp : 0 < p) (g : Pile p n m S)
    (c : p ≤ (n:ℤ)+2) (add : Extend (p-1) S T)
    (hx : x ∈ T) (hy : y ∈ T) (a : x ≡ u [ZMOD p]) (b : y ≡ u [ZMOD p])
    (f : x ≤ u) (q : u ≤ y) : u ∈ T :=
  ((g.close hp c).extend hp add).1.middle hp hx hy a b f q

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

def Low (p : ℤ) (S : Finset ℤ) (u : ℤ) : Prop :=
  u ∈ S ∧ ∀ t ∈ S, t ≡ u [ZMOD p] → u ≤ t

def starts (p : ℤ) (S : Finset ℤ) := S.filter (Low p S)

theorem start_iff : x ∈ starts p S ↔ Low p S x := by
  exact mem_filter.trans ⟨fun w => w.2,fun w => ⟨w.1,w⟩⟩

theorem first (p : ℤ) (f : x ∈ S) :
    ∃ u ∈ starts p S, u ≡ x [ZMOD p] ∧ u ≤ x := by
  let Q := S.filter (fun i => i ≡ x [ZMOD p])
  have v : x ∈ Q := mem_filter.mpr ⟨f,Int.ModEq.refl _⟩
  have z := Q.min'_mem (show Q.Nonempty from ⟨x,v⟩)
  obtain ⟨a,b'⟩ := mem_filter.mp z
  refine ⟨_,start_iff.mpr ⟨a,?_⟩,b',Q.min'_le _ v⟩
  intro t ht eq
  exact Q.min'_le _ (mem_filter.mpr ⟨ht,eq.trans b'⟩)

theorem starts_step (p : ℤ) (S A : Finset ℤ) :
    starts p (append S A) = starts p (append (starts p S) A) := by
  have s : append (starts p S) A ⊆ append S A :=
    enlarge (filter_subset _ _) (Subset.refl _)
  have descent : ∀ x ∈ append S A, ∃ y ∈ append (starts p S) A, y ≡ x [ZMOD p] ∧ y ≤ x := by
    intro x hx
    obtain ⟨i,si,j,aj,rfl⟩ := append_iff.mp hx
    obtain ⟨a,ha,eq,le⟩ := first p si
    exact ⟨_,put ha aj,eq.add_right j,by omega⟩
  ext x
  rw [start_iff,start_iff]
  constructor
  · rintro ⟨hx,lo⟩
    obtain ⟨y,hy,eq,le⟩ := descent _ hx
    have := lo _ (s hy) eq
    exact ⟨(le.antisymm this) ▸ hy,fun i hi => lo _ (s hi)⟩
  · rintro ⟨hx,lo⟩
    refine ⟨s hx,?_⟩
    intro t ht eq
    obtain ⟨y,hy,e,le⟩ := descent _ ht
    exact (lo _ hy (e.trans eq)).trans le

theorem starts_bound (p : ℤ) (hh : 0 ≤ h) (w : Extend h {0} S) :
    ∀ x ∈ starts p S, 0 ≤ x ∧ x ≤ (mass p S-1)*h := by
  induction w with
  | start =>
    intro x hx
    have e := (start_iff.mp hx).1
    simp at e
    simp [e,mass,residues]
  | @next T A _ a ih =>
    intro x hx
    obtain ⟨i,hi,j,hj,eq⟩ := append_iff.mp (start_iff.mp hx).1
    obtain ⟨t,ht,et,le⟩ := first p hi
    have h0 := ih _ ht
    have hj' := a.2 _ hj
    have z := (start_iff.mp hx).2 _ (put (start_iff.mp ht).1 hj)
      (show t+j ≡ x [ZMOD p] by rw [← eq]; exact et.add_right j)
    refine ⟨by omega,?_⟩
    by_cases old : x % p ∈ residues p T
    · obtain ⟨q,hq,eq⟩ := residue_iff.mp old
      obtain ⟨b,hb,eb,_⟩ := first p hq
      have tag := (start_iff.mp hx).2 _ (keep a.1 (start_iff.mp hb).1) (eb.trans eq)
      have g := more p (keep (S := T) a.1)
      exact tag.trans ((ih _ hb).2.trans (mul_le_mul_of_nonneg_right (by omega) hh))
    have g := grow (keep (S := T) a.1) (start_iff.mp hx).1 old
    nlinarith

theorem starts_small (hp : 0 < p) (hh : 0 ≤ h) (w : Extend h {0} S) :
    starts p S ⊆ Icc 0 ((p-1)*h) := by
  intro x hx
  obtain ⟨l,r⟩ := starts_bound p hh w x hx
  refine mem_Icc.mpr ⟨l,r.trans (mul_le_mul_of_nonneg_right ?_ hh)⟩
  have := mass_le hp S
  omega

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

def rev (d : ℤ) (S : Finset ℤ) := S.image (d - ·)

theorem rev_iff : x ∈ rev d S ↔ d-x ∈ S := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    simpa using ha
  · intro hx
    exact mem_image.mpr ⟨_,hx,by omega⟩

theorem turn (d : ℤ) (hx : x ∈ S) : d-x ∈ rev d S :=
  mem_image.mpr ⟨x,hx,rfl⟩

theorem rev_step (d b : ℤ) (S A : Finset ℤ) :
    rev (d+b) (append S A) = append (rev d S) (rev b A) := by
  ext x
  rw [rev_iff,append_iff,append_iff]
  constructor
  · rintro ⟨i,hi,j,hj,e⟩
    exact ⟨_,turn d hi,_,turn b hj,by omega⟩
  · rintro ⟨i,hi,j,hj,e⟩
    exact ⟨_,rev_iff.mp hi,_,rev_iff.mp hj,by omega⟩

def Reaches (p : ℤ) (S : Finset ℤ) (x : ℤ) : Prop :=
  ∃ a ∈ starts p S, a ≡ x [ZMOD p] ∧ a ≤ x

theorem Mesh.test (hp : 0 < p) (w : Mesh p S p) (x d : ℤ) :
    x ∈ S ↔ Reaches p S x ∧ Reaches p (rev d S) (d-x) := by
  refine ⟨fun e => ⟨first p e,first p (turn d e)⟩,?_⟩
  rintro ⟨⟨a,ha,ea,la⟩,⟨b,hb,eb,lb⟩⟩
  apply w.middle hp (start_iff.mp ha).1 (rev_iff.mp (start_iff.mp hb).1) ea _ la (by omega)
  simpa using (Int.ModEq.refl d).sub eb

inductive Run (h : ℤ) : ℤ → Finset ℤ → Prop where
  | start : Run h 0 {0}
  | step {d b : ℤ} {S A : Finset ℤ} : Run h d S → Frame b A → b ≤ h → Run h (d+b) (append S A)

theorem Frame.box (a : Frame b A) (l : b ≤ h) : Box h A :=
  ⟨a.1.1,fun _ hx => ⟨(a.1.2 _ hx).1,((a.1.2 _ hx).2).trans l⟩⟩

theorem Frame.turn (a : Frame b A) : Frame b (rev b A) := by
  refine ⟨⟨rev_iff.mpr (by simpa using a.2),?_⟩,rev_iff.mpr (by simpa using a.1.1)⟩
  intro x hx
  have z := a.1.2 _ (rev_iff.mp hx)
  omega

theorem Run.both (w : Run h d S) : Extend h {0} S ∧ Extend h {0} (rev d S) := by
  induction w with
  | start => exact ⟨.start,by simpa [rev] using (Extend.start : Extend h {0} {0})⟩
  | step _ a l ih =>
    rw [rev_step]
    exact ⟨ih.1.next (a.box l),ih.2.next (a.turn.box l)⟩

theorem Run.small (hp : 0 < p) (hh : 0 ≤ h) (w : Run h d S) :
    starts p S ⊆ Icc 0 ((p-1)*h) ∧ starts p (rev d S) ⊆ Icc 0 ((p-1)*h) :=
  ⟨starts_small hp hh w.both.1,starts_small hp hh w.both.2⟩

theorem Run.span (hp : 0 < p) (hh : 0 ≤ h) (w : Run h d S) :
    Span p S (2*((p-1)*h)-d) := by
  intro x hx y hy
  obtain ⟨a,ha,ea,_⟩ := first p hx
  obtain ⟨c,hc,ec,_⟩ := first p (turn d hy)
  have L := (mem_Icc.mp ((w.small hp hh).1 ha)).2
  have R := (mem_Icc.mp ((w.small hp hh).2 hc)).2
  exact ⟨_,(start_iff.mp ha).1,_,rev_iff.mp (start_iff.mp hc).1,ea,
    by simpa using (Int.ModEq.refl d).sub ec,by omega⟩

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

theorem append_left (S : Finset ℤ) : append {0} S = S := by
  simp [append]

theorem append_flip (S A : Finset ℤ) : append S A = append A S := by
  simpa only [append_left] using exchange {0} S A

theorem append_pair (S T A : Finset ℤ) : append S (append T A) = append (append S T) A := by
  rw [append_flip S,exchange T,append_flip T S]

theorem Run.other (w : Run p d S) :
    ∃ (n m : ℕ) (b : ℤ) (T A : Finset ℤ),
      Pile p n m T ∧ Run (p-1) b A ∧ append T A = S ∧ p*n+b=d := by
  induction w with
  | start =>
    exact ⟨0,0,0,{0},{0},.zero,.start,append_left _,by simp⟩
  | @step d c U V _ f le ih =>
    obtain ⟨n,m,b,T,A,pt,ra,rfl,rfl⟩ := ih
    rcases eq_or_lt_of_le le with e|lt
    · subst c
      exact ⟨_,_,b,_,A,pt.add f,ra,exchange _ _ _,by push_cast; nlinarith⟩
    exact ⟨n,m,_,T,_,pt,ra.step f (by omega),append_pair _ _ _,by omega⟩

theorem Run.extra (ph : p ≤ h) (w : Run p d S) (T : Finset ℤ) :
    Extend h T (append T S) := by
  induction w with
  | start => rw [append_flip,append_left]; exact .start
  | step _ f l ih =>
    rw [append_pair]
    exact ih.next (f.box (l.trans ph))

theorem Pile.extra {n m : ℕ} (ph : p ≤ h) (w : Pile p n m S) (T : Finset ℤ) :
    Extend h T (append T S) := by
  induction w with
  | zero => rw [append_flip,append_left]; exact .start
  | add _ f ih =>
    rw [append_pair]
    exact ih.next (f.box ph)

theorem Run.bound (w : Run h d S) : Frame d S := by
  induction w with
  | start => simp [Frame,Box]
  | step _ f _ ih =>
    refine ⟨⟨keep f.1.1 ih.1.1,?_⟩,put ih.2 f.2⟩
    intro x hx
    obtain ⟨i,hi,j,hj,rfl⟩ := append_iff.mp hx
    have a := ih.1.2 _ hi
    have c := f.1.2 _ hj
    omega

theorem Run.zero (w : Run 0 d S) : d = 0 := by
  induction w with
  | start => rfl
  | step _ f _ ih => have := f.1.2 _ f.2; omega

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

theorem Run.early (k : ℕ) (le : (k:ℤ) ≤ h) (w : Run k d S)
    (big : (h-2)*k*((k:ℤ)+1) < 2*d) :
    ∃ p : ℤ, 0 < p ∧ p ≤ k ∧ Ready p h S := by
  induction k generalizing d S with
  | zero =>
    rw [Int.natCast_zero] at w
    rw [w.zero] at big
    simp at big
  | succ k ih =>
    let b : ℤ := k+1
    have hb : 0 < b := by unfold b; omega
    have bh : b ≤ h := by unfold b; omega
    have f : Run b d S := by simpa [b] using w
    obtain ⟨n,m,c,T,A,r,a,rfl,e⟩ := f.other
    by_cases ok : h ≤ (n:ℤ)+1
    · refine ⟨b,hb,by unfold b; omega,(r.ready hb bh ok).extend hb (a.extra (by omega) T)⟩
    have q : Run k c A := by simpa [b] using a
    have smaller : (h-2)*k*((k:ℤ)+1) < 2*c := by
      have test := mul_le_mul_of_nonneg_left (show (n:ℤ) ≤ h-2 by omega) hb.le
      push_cast at big
      unfold b at e test
      nlinarith
    obtain ⟨p,hp,pk,t⟩ := ih (by omega) q smaller
    rw [append_flip]
    exact ⟨p,hp,by omega,t.extend hp (r.extra bh A)⟩

theorem Run.automatic (hh : 0 ≤ h) (w : Run h d S)
    (big : (h-2)*h*(h+1) < 2*d) :
    ∃ p, 0 < p ∧ p ≤ h ∧ Ready p h S := by
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hh
  subst h
  exact Run.early k le_rfl w big

theorem Run.final_test (hh : 0 ≤ h) (w : Run h d S)
    (big : (h-2)*h*(h+1) < 2*d) :
    ∃ p, 0 < p ∧ p ≤ h ∧ ∀ T, Extend h S T → ∀ x u,
      (x ∈ T ↔ Reaches p T x ∧ Reaches p (rev u T) (u-x)) := by
  obtain ⟨p,hp,le,r⟩ := w.automatic hh big
  exact ⟨p,hp,le,fun _ a x u => (r.extend hp a).1.test hp x u⟩

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

theorem appendZero (S : Finset ℤ) : append S {0} = S := by rw [append_flip,append_left]

def two (b : ℤ) : Finset ℤ := {0,b}

theorem two_left (b : ℤ) : 0 ∈ two b := by simp [two]
theorem two_right (b : ℤ) : b ∈ two b := by simp [two]

theorem two_iff : x ∈ two b ↔ x=0 ∨ x=b := by simp [two]

def bits : List ℤ → Finset ℤ
  | [] => {0}
  | t::L => append (bits L) (two t)

def Limited (h : ℤ) (L : List ℤ) := ∀ b ∈ L, 0 < b ∧ b ≤ h

theorem bits_add (L R : List ℤ) : bits (L++R) = append (bits L) (bits R) := by
  induction L with
  | nil => simp [bits,append_left]
  | cons t L ih => simp only [List.cons_append,bits,ih]; exact exchange _ _ _

theorem bits_perm (eq : L.Perm R) : bits L = bits R := by
  induction eq with
  | nil => rfl
  | cons _ _ ih => simp [bits,ih]
  | swap => exact exchange _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem bits_has (L : List ℤ) : 0 ∈ bits L := by
  induction L with
  | nil => simp [bits]
  | cons t _ ih => exact keep (two_left t) ih

theorem Limited.tail (r : Limited h (b::L)) : Limited h L :=
  fun x hx => r x (List.mem_cons_of_mem _ hx)

theorem Limited.head (r : Limited h (b::L)) : 0 < b ∧ b ≤ h := r b (by simp)

theorem Limited.cons (r : Limited h L) (e : 0 < b) (le : b ≤ h) : Limited h (b::L) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact ⟨e,le⟩
  · exact r v hv

theorem Span.contract (f : Span p S d) (a : u ∈ A) (c : v ∈ A) (le : u ≤ v)
    (l : x ∈ S) (r : y ∈ S) :
    ∃ i ∈ append S A, ∃ j ∈ append S A, i ≡ x+u [ZMOD p] ∧ j ≡ y+v [ZMOD p] ∧ i-j ≤ d :=
  f.transfer l r a c (Int.ModEq.refl _) (Int.ModEq.refl _) (by omega)

theorem Span.pair (f : Span p (append S (two (u-v))) d) (a : u ∈ A) (c : v ∈ A)
    (l : x ∈ S) (r : y ∈ S) :
    ∃ i ∈ append S A, ∃ j ∈ append S A, i ≡ x+u [ZMOD p] ∧ j ≡ y+v [ZMOD p] ∧ i-j ≤ d := by
  have shift : ∀ z ∈ append S (two (u-v)), z+v ∈ append S A := by
    intro z hz
    obtain ⟨t,st,k,hk,rfl⟩ := append_iff.mp hz
    rcases two_iff.mp hk with rfl|rfl
    · simpa using put st c
    · rw [add_assoc,sub_add_cancel]
      exact put st a
  obtain ⟨i,hi,j,hj,ei,ej,bound⟩ := f _ (put l (two_right (u-v)))
    _ (keep (two_left (u-v)) r)
  refine ⟨_,shift _ hi,_,shift _ hj,?_,ej.add_right _,by omega⟩
  simpa only [add_assoc,sub_add_cancel] using ei.add_right v

def BinaryTest (p h : ℤ) (S : Finset ℤ) (d : ℤ) :=
  ∀ L, Limited h L → Span p (append S (bits L)) d

theorem BinaryTest.more (w : BinaryTest p h S d) (a : Box h A) :
    BinaryTest p h (append S A) d := by
  intro L lim
  rw [exchange]
  intro x hx y hy
  obtain ⟨i,hi,u,hu,rfl⟩ := append_iff.mp hx
  obtain ⟨j,hj,v,hv,rfl⟩ := append_iff.mp hy
  rcases le_or_gt u v with le|gt
  · exact (w L lim).contract hu hv le hi hj
  have ru := a.2 _ hu
  have rv := a.2 _ hv
  have f := w _ (lim.cons (b := u-v) (by omega) (by omega))
  rw [bits,append_pair] at f
  exact f.pair hu hv hi hj

theorem BinaryTest.transfer (w : BinaryTest p h S d) (e : Extend h S T) :
    Span p T d := by
  have step : BinaryTest p h T d := by
    induction e with
    | start => exact w
    | next _ a ih => exact ih.more a
  simpa only [bits,appendZero] using step [] (by simp [Limited])

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

def Covered (p : ℤ) (S T : Finset ℤ) :=
  ∀ x ∈ S, ∃ y ∈ T, y ≡ x [ZMOD p]

theorem Covered.join (w : Covered p S T) (A : Finset ℤ) :
    Covered p (append S A) (append T A) := by
  intro x hx
  obtain ⟨i,hi,u,hu,rfl⟩ := append_iff.mp hx
  obtain ⟨j,hj,e⟩ := w _ hi
  exact ⟨_,put hj hu,e.add_right _⟩

theorem Covered.le (w : Covered p S T) : mass p S ≤ mass p T := by
  have incl : residues p S ⊆ residues p T := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact residue_iff.mpr (w _ hi)
  unfold mass
  exact_mod_cast card_le_card incl

def Minimal (p : ℤ) (L : List ℤ) :=
  ∀ b R, L.Perm (b::R) → ¬Covered p (bits (b::R)) (bits R)

theorem Minimal.perm (w : Minimal p L) (e : L.Perm R) : Minimal p R :=
  fun b M f => w b M (e.trans f)

theorem Minimal.left (w : Minimal p (L++R)) : Minimal p L := by
  intro b M perm covered
  have e : (L++R).Perm (b::(M++R)) := perm.append_right _
  apply w b _ e
  rw [show b::(M++R) = (b::M)++R by rfl,bits_add,bits_add]
  exact covered.join _

theorem Minimal.tail (w : Minimal p (b::L)) : Minimal p L :=
  (w.perm (show (b::L).Perm (L++[b]) from List.perm_append_comm (l₁ := [b]))).left

theorem Minimal.count (w : Minimal p L) : (L.length:ℤ)+1 ≤ mass p (bits L) := by
  induction L with
  | nil => simp [bits,mass,residues]
  | cons b L ih =>
    have no := w b L (List.Perm.refl _)
    unfold Covered at no
    push Not at no
    obtain ⟨x,hx,absent⟩ := no
    have outside : x % p ∉ residues p (bits L) := by
      intro bad
      obtain ⟨y,hy,e⟩ := residue_iff.mp bad
      exact absent y hy e
    have step := grow (keep (S := bits L) (two_left b)) hx outside
    have small := ih w.tail
    rw [bits] at *
    simp only [List.length_cons]
    omega

theorem BinaryTest.minimal
    (f : ∀ L, Limited h L → Minimal p L → Span p (append S (bits L)) d) :
    BinaryTest p h S d := by
  intro L lim
  induction n : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    by_cases ok : Minimal p L
    · exact f L lim ok
    unfold Minimal at ok
    push Not at ok
    obtain ⟨b,R,e,c⟩ := ok
    have l : Limited h (b::R) := fun v hv => lim v (e.mem_iff.mpr hv)
    have short := e.length_eq
    simp only [List.length_cons] at short
    have s := ih R.length (by omega) R l.tail rfl
    have g := (c.join S).le
    rw [append_flip _ S,append_flip (bits R) S,bits,append_pair] at g
    rw [bits_perm e,bits,append_pair]
    exact s.same (two_left _) g

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

def fee (q x : ℤ) := max 0 (x-q)

def bill (q : ℤ) (L : List ℤ) := (L.map (fee q)).sum

def price (q h : ℤ) := ∑ i ∈ Ioc q h, (i-q)

def slack (p q h : ℤ) := p-1-(h-q)

def reserve (p q h : ℤ) (m : ℕ) := m * price q h - slack p q h

structure Rate (p q h : ℤ) : Prop where
  pos : 2 ≤ p
  big : p < q
  le : q ≤ h
  loose : 0 ≤ slack p q h
  cost : price q h ≤ q
  balance : price q h ≤ slack p q h + 4
  factor : ∀ b, q < b → b ≤ h → ∃ d : ℤ, 1 < d ∧ d ∣ p ∧ d ∣ b

theorem Rate.save (w : Rate p q h) (hm : 0 < m) :
    reserve p q h m ≤ (m:ℤ)*q ∧ reserve p q h m + (2*p-2) ≤ ((m:ℤ)+1)*q := by
  have v := w.loose
  have k := w.cost
  have b := w.balance
  have z := w.big
  have hm' : 1 ≤ (m:ℤ) := by omega
  unfold reserve
  constructor <;> nlinarith

theorem bill_cons (q b : ℤ) (L : List ℤ) :
    bill q (b::L) = bill q L + fee q b := by simp [bill,add_comm]

theorem bill_add (q : ℤ) (L R : List ℤ) :
    bill q (L++R) = bill q L + bill q R := by simp [bill]

theorem bill_perm (e : L.Perm R) (q : ℤ) : bill q L = bill q R :=
  (e.map (fee q)).sum_eq

theorem bill_full (f : Limited h L) (q : ℤ) :
    bill q L = ∑ i ∈ Ioc q h, (L.count i:ℤ)*(i-q) := by
  induction L with
  | nil => simp [bill]
  | cons b L ih =>
    rw [bill_cons,ih f.tail]
    have v : ∀ i, ((b::L).count i:ℤ)*(i-q) =
        (L.count i:ℤ)*(i-q) + if b=i then i-q else 0 := by
      intro i
      rw [List.count_cons]
      by_cases e : b=i <;> simp [e,add_mul]
    simp_rw [v]
    rw [sum_add_distrib,sum_ite_eq]
    have t := f.head.2
    simp only [mem_Ioc,fee]
    split <;> omega

theorem bill_cap (f : Limited h L)
    (e : ∀ i ∈ Ioc q h, L.count i ≤ m) : bill q L ≤ (m:ℤ)*price q h := by
  rw [bill_full f,price,mul_sum]
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (by have := e i hi; omega)
    (by have := mem_Ioc.mp hi; omega)

theorem peak (f : Limited h L) (eq : bill q L ≠ 0) :
    ∃ b, q < b ∧ b ≤ h ∧ 0 < L.count b ∧ bill q L ≤ (L.count b:ℤ)*price q h := by
  have pos : ∃ i ∈ Ioc q h, 0 < L.count i := by
    by_contra! none
    apply eq
    rw [bill_full f]
    exact sum_eq_zero fun i hi => by rw [Nat.eq_zero_of_le_zero (none i hi)]; simp
  obtain ⟨i,hi,g⟩ := pos
  let C := (Ioc q h).image (fun x => L.count x)
  have a : L.count i ∈ C := mem_image_of_mem _ hi
  have ne : C.Nonempty := ⟨_,a⟩
  obtain ⟨b,hb,hb'⟩ := mem_image.mp (C.max'_mem ne)
  have ge := C.le_max' _ a
  exact ⟨b,(mem_Ioc.mp hb).1,(mem_Ioc.mp hb).2,by omega,
    bill_cap f (fun x hx => by rw [hb']; exact C.le_max' _ (mem_image_of_mem _ hx))⟩

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

theorem Span.upper (hp : 2 ≤ p) (f : Span p S d) (a : Frame p A) :
    Span p (append S A) (d+p-2) := by
  intro x hx y hy
  obtain ⟨i,hi,u,hu,e⟩ := append_iff.mp hx
  obtain ⟨j,hj,v,hv,f'⟩ := append_iff.mp hy
  have iu := a.1.2 _ hu
  have jv := a.1.2 _ hv
  have e' : i+u ≡ x [ZMOD p] := by rw [e]
  have f'' : j+v ≡ y [ZMOD p] := by rw [f']
  by_cases left : x % p ∈ residues p S
  · obtain ⟨z,hz,eq⟩ := residue_iff.mp left
    exact f.transfer hz hj a.1.1 hv (by simpa) f'' (by omega)
  by_cases right : y % p ∈ residues p S
  · obtain ⟨z,hz,eq⟩ := residue_iff.mp right
    exact f.transfer hi hz hu a.2 e' ((jump p _).trans eq) (by omega)
  have lu : u ≠ p := by
    rintro rfl
    exact left (residue_iff.mpr ⟨i,hi,(jump u i).symm.trans e'⟩)
  have rv : v ≠ 0 := by
    rintro rfl
    exact right (residue_iff.mpr ⟨j,hj,by simpa using f''⟩)
  exact f.transfer hi hj hu hv e' f'' (by omega)

def Budget (p q : ℤ) (S : Finset ℤ) (n : ℕ) (z : ℤ) :=
  Span p S ((mass p S-1)*q+z-(n:ℤ)*p)

theorem Budget.new (p q : ℤ) : Budget p q {0} 0 0 := by
  intro x hx y hy
  simp at hx hy
  subst x y
  exact ⟨0,by simp,0,by simp,Int.ModEq.refl _,Int.ModEq.refl _,by simp [mass,residues]⟩

theorem Budget.add_binary (w : Rate p q h) (f : Budget p q S n z) (b0 : 0 < b) :
    Budget p q (append S (two b)) n (z+fee q b) := by
  have sub := keep (S := S) (two_left b)
  have e := more p sub
  have g : 0 ≤ q := by have := w.pos; have := w.big; omega
  have cost : 0 ≤ fee q b := le_max_left _ _
  have cost' : b-q ≤ fee q b := le_max_right _ _
  rcases eq_or_lt_of_le e with r|r
  · exact (Span.same f (two_left b) r.ge).weaken (by rw [r]; omega)
  have box : Box b (two b) := by
    refine ⟨two_left b,?_⟩
    intro i hi
    rcases two_iff.mp hi with rfl|rfl <;> omega
  exact (Span.move f box).weaken (by nlinarith)

theorem Budget.add_frame (w : Rate p q h) (f : Budget p q S n z) (a : Frame p A) :
    Budget p q (append S A) (n+1) z := by
  have step := more p (keep (S := S) a.1.1)
  have u := w.big
  exact (Span.frame (by have := w.pos; omega) f a).weaken (by push_cast; nlinarith)

theorem Budget.batch (w : Rate p q h) (f : Budget p q S n z) (l : Limited h L) :
    Budget p q (append S (bits L)) n (z+bill q L) := by
  induction L with
  | nil => simpa only [bits,appendZero,bill,List.map_nil,List.sum_nil,add_zero] using f
  | cons b L ih =>
    rw [bill_cons,bits,append_pair,← add_assoc]
    exact (ih l.tail).add_binary w l.head.1

theorem Budget.extra (w : Rate p q h) (f : Budget p q S 0 z) (g : Pile p n m T) :
    Budget p q (append S T) n z := by
  induction g with
  | zero => rw [appendZero]; exact f
  | add _ a ih => rw [append_pair]; exact ih.add_frame w a

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

def Within (d : ℤ) (S : Finset ℤ) := ∀ x ∈ S, d ∣ x

theorem Within.step (u : Within d S) (v : Within d A) : Within d (append S A) := by
  intro t ht
  obtain ⟨i,hi,j,hj,rfl⟩ := append_iff.mp ht
  exact dvd_add (u i hi) (v j hj)

theorem Within.pair (f : d ∣ b) : Within d (two b) := by
  intro x hx
  rcases two_iff.mp hx with rfl|rfl
  · exact dvd_zero _
  exact f

theorem Within.copies (m : ℕ) (f : d ∣ b) : Within d (bits (List.replicate m b)) := by
  induction m with
  | zero =>
    intro x hx
    simp [bits] at hx
    exact hx.symm ▸ dvd_zero d
  | succ m ih =>
    rw [List.replicate_succ,bits]
    exact ih.step (.pair f)

theorem Within.twice (u : Within d S) (dp : d ∣ p) (a : 0 ∈ A)
    (bad : ¬Within d A) : mass p S + mass p S ≤ mass p (append S A) := by
  unfold Within at bad
  push Not at bad
  obtain ⟨x,hx,dx⟩ := bad
  let B := S.image (·+x)
  have sub : B ⊆ append S A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact put hi hx
  have dj : Disjoint (residues p S) (residues p B) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,eq⟩ := residue_iff.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have w := dvd_trans dp eq.dvd
    have r := dvd_sub (dvd_sub (u i hi) (u k hk)) w
    exact dx (by convert r using 1; omega)
  have cmp : mass p S ≤ mass p B := by
    have w : Covered p S (B.image (·-x)) := by
      intro i hi
      have t : i+x ∈ B := mem_image_of_mem _ hi
      exact ⟨_,mem_image_of_mem _ t,by simp⟩
    have tr : residues p (B.image (·-x)) ⊆ (residues p B).image (fun y => (y-x) % p) := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨_,here p hj,(show j % p ≡ j [ZMOD p] by simp [Int.ModEq]).sub_right x⟩
    apply w.le.trans
    unfold mass
    exact_mod_cast (card_le_card tr).trans card_image_le
  have g := card_le_card (union_subset (up p (keep (S := S) a)) (up p sub))
  rw [card_union_of_disjoint dj] at g
  unfold mass at *
  omega

theorem Within.half (u : Within d S) (dp : d ∣ p) (hd : 1 < d) (hp : 0 < p) :
    mass p S + mass p S ≤ p := by
  apply le_trans (u.twice dp (two_left 1) _) (mass_le hp _)
  intro all
  have f := Int.le_of_dvd (by decide : (0:ℤ)<1) (all 1 (two_right 1))
  omega

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

structure Saved (p q h d : ℤ) (m n : ℕ) (S : Finset ℤ) (z : ℤ) : Prop where
  normal : Budget p q S n z
  size : (m:ℤ)+1 ≤ mass p S
  cut : Within d S ∨ Budget p q S n (z-reserve p q h m)

theorem two_box (w : 0 < b) : Box b (two b) := by
  refine ⟨two_left b,?_⟩
  intro i hi
  rcases two_iff.mp hi with rfl|rfl <;> omega

theorem Saved.add_binary (w : Rate p q h) (dp : d ∣ p) (hm : 0 < m)
    (f : Saved p q h d m n S z) (b0 : 0 < b) :
    Saved p q h d m n (append S (two b)) (z+fee q b) := by
  have up := f.size
  have inc := more p (keep (S := S) (two_left b))
  refine ⟨f.normal.add_binary w b0,by omega,?_⟩
  rcases f.cut with old|paid
  · by_cases e : Within d (two b)
    · exact Or.inl (old.step e)
    have g := old.twice dp (two_left b) e
    have cost : b-q ≤ fee q b := le_max_right _ _
    have q0 : 0 ≤ q := by have := w.pos; have := w.big; omega
    have cut := (w.save hm).1
    right
    exact (Span.move f.normal (two_box b0)).weaken (by nlinarith)
  · right
    rw [show z+fee q b-reserve p q h m = (z-reserve p q h m)+fee q b by omega]
    exact paid.add_binary w b0

theorem Saved.add_frame (w : Rate p q h) (dp : d ∣ p) (hm : 0 < m)
    (f : Saved p q h d m n S z) (a : Frame p A) :
    Saved p q h d m (n+1) (append S A) z := by
  have up := f.size
  have inc := more p (keep (S := S) a.1.1)
  refine ⟨f.normal.add_frame w a,by omega,?_⟩
  rcases f.cut with old|paid
  · by_cases e : Within d A
    · exact Or.inl (old.step e)
    have g := old.twice dp a.1.1 e
    have q0 : 0 ≤ q := by have := w.pos; have := w.big; omega
    have cut := (w.save hm).2
    right
    exact (Span.upper w.pos f.normal a).weaken (by push_cast; nlinarith)
  exact Or.inr (paid.add_frame w a)

theorem Saved.batch (w : Rate p q h) (dp : d ∣ p) (hm : 0 < m)
    (f : Saved p q h d m n S z) (l : Limited h L) :
    Saved p q h d m n (append S (bits L)) (z+bill q L) := by
  induction L with
  | nil => simpa only [bits,appendZero,bill,List.map_nil,List.sum_nil,add_zero] using f
  | cons b L ih =>
    rw [bill_cons,bits,append_pair,← add_assoc]
    exact (ih l.tail).add_binary w dp hm l.head.1

theorem Saved.extra {k : ℕ} (w : Rate p q h) (dp : d ∣ p) (hm : 0 < m)
    (f : Saved p q h d m 0 S z) (g : Pile p n k T) :
    Saved p q h d m n (append S T) z := by
  induction g with
  | zero => rw [appendZero]; exact f
  | add _ a ih => rw [append_pair]; exact ih.add_frame w dp hm a

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

theorem bring (b : ℤ) (L : List ℤ) :
    ∃ R, L.Perm (List.replicate (L.count b) b ++ R) := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons x L ih =>
    obtain ⟨R,u⟩ := ih
    by_cases eq : x=b
    · subst x
      exact ⟨R,by rw [List.count_cons_self,List.replicate_succ,List.cons_append]; exact u.cons _⟩
    refine ⟨x::R,?_⟩
    simp only [List.count_cons,beq_iff_eq,eq,ite_false,add_zero]
    exact (u.cons x).trans List.perm_middle.symm

def quota (p q h : ℤ) (n : ℕ) := p*(q+1)-1-h-(n:ℤ)*p

theorem Budget.final (w : Rate p q h) (f : Budget p q S n z) (hz : z ≤ slack p q h) :
    Span p S (quota p q h n) := by
  have hp := w.pos
  have q0 := w.big
  have v := mass_le (by omega : 0 < p) S
  unfold quota
  unfold slack at hz
  exact Span.weaken f (by nlinarith)

theorem Saved.final (w : Rate p q h) (dp : d ∣ p) (hd : 1 < d) (hm : 0 < m)
    (f : Saved p q h d m n S z) (hz : z ≤ (m:ℤ)*price q h) : Span p S (quota p q h n) := by
  rcases f.cut with small|paid
  · have hp := w.pos
    have q0 := w.big
    have v := small.half dp hd (by omega)
    have g := f.size
    have k := (w.save hm).1
    unfold reserve slack at k
    unfold quota
    exact Span.weaken f.normal (by nlinarith)
  · exact paid.final w (by unfold reserve; omega)

theorem Limited.first (e : L.Perm (List.replicate (L.count b) b ++ R)) (lim : Limited h L) :
    Limited h (List.replicate (L.count b) b) ∧ Limited h R := by
  have u : Limited h (List.replicate (L.count b) b ++ R) :=
    fun x hx => lim x (e.mem_iff.mpr hx)
  exact ⟨fun _ hx => u _ (List.mem_append_left _ hx),
         fun _ hx => u _ (List.mem_append_right _ hx)⟩

theorem Pile.binary (w : Rate p q h) (g : Pile p n m S) :
    BinaryTest p h S (quota p q h n) := by
  apply BinaryTest.minimal
  intro L l minimal
  rw [append_flip]
  by_cases free : bill q L = 0
  · have f := (Budget.new p q).batch w l
    rw [append_left,free,add_zero] at f
    exact (f.extra w g).final w w.loose
  obtain ⟨b,qb,bh,bm,cap⟩ := peak l free
  obtain ⟨d,hd,dp,db⟩ := w.factor b qb bh
  obtain ⟨R,perm⟩ := bring b L
  let X := List.replicate (L.count b) b
  have cut := (minimal.perm perm).left.count
  rw [List.length_replicate] at cut
  obtain ⟨left,right⟩ := l.first perm
  have f := (Budget.new p q).batch w left
  rw [append_left,zero_add] at f
  have start : Saved p q h d (L.count b) 0 (bits X) (bill q X) :=
    ⟨f,cut,Or.inl (Within.copies _ db)⟩
  have all := (start.batch w dp bm right).extra w dp bm g
  rw [bits_perm perm,bits_add]
  apply all.final w dp hd bm
  rw [bill_perm perm q,bill_add] at cap
  exact cap

theorem Rate.span (w : Rate p q h) (g : Pile p n m S) (more' : Extend h S T) :
    Span p T (quota p q h n) := (g.binary w).transfer more'

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {p h d b x y u v : ℤ} {S T A : Finset ℤ}

variable {q z a : ℤ} {L R : List ℤ} {n m : ℕ}

def space (p q : ℤ) (n : ℕ) := max p (p*(q-n))

theorem Pile.initial (hp : 0 < p) (q0 : p-1 ≤ q) (g : Pile p n m S) :
    Mesh p S (space p q n) := by
  have e := mass_le hp S
  apply (g.mesh hp).weaken
  unfold space offset
  exact max_le_max le_rfl (by nlinarith)

theorem Pile.after (hp : 0 < p) (q0 : p-1 ≤ q) (g : Pile p n m S)
    (all : ∀ U, Extend h S U → Span p U (quota p q h n))
    (r : Extend h S T) : Mesh p T (space p q n) := by
  induction r with
  | start => exact g.initial hp q0
  | @next T A old a ih =>
    intro x y c
    obtain ⟨i,hi,u,hu,e⟩ := append_iff.mp c.left
    obtain ⟨j,hj,v,hv,f⟩ := append_iff.mp c.right
    rcases c.across hi hj hu hv e f ih (all T old) with done|both
    · exact done
    have u' := a.2 _ hu
    have v' := a.2 _ hv
    refine le_max_of_le_right ?_
    rw [mul_comm]
    apply rounding c.same
    unfold quota at both
    nlinarith

theorem Rate.mesh (w : Rate p q h) (g : Pile p n m S) (r : Extend h S T) :
    Mesh p T (space p q n) :=
  g.after (by have := w.pos; omega) (by have := w.big; omega) (fun _ => w.span g) r

theorem Pile.relax (hp : 0 < p) (g : Pile p n m S)
    (hi : h ≤ p) (d0 : 0 ≤ h) (r : Extend h S T) :
    Span p T ((mass p T-1-(n:ℤ))*p) := by
  induction r with
  | start => exact g.span hp
  | @next T A _ a ih =>
    have t := more p (keep (S := T) a.1)
    exact (ih.increase d0 a).weaken (by nlinarith)

theorem Pile.unit (hh : 1 ≤ h) (g : Pile 1 n m S) (r : Extend h S T) :
    Mesh 1 T (space 1 h n) := by
  apply g.after (by decide) (by omega) _ r
  intro U e
  have f : Span 1 U (offset 1 U n) := by
    induction e with
    | start => exact g.span (by decide)
    | @next V A add a ih =>
      have hz : 0 ∈ V := by
        clear ih
        induction add with
        | start => exact g.hasZero
        | next _ a' ih' => exact keep a'.1 ih'
      have v : 1 ≤ mass 1 V := by
        have c := card_pos.mpr (show (residues 1 V).Nonempty from ⟨_,here 1 hz⟩)
        unfold mass
        omega
      have u := mass_le (p := 1) (by decide) (append V A)
      exact (ih.same a.1 (by omega)).weaken (offset_mono (by decide) (keep a.1) _)
  have bound := mass_le (p := 1) (by decide) U
  exact f.weaken (by unfold quota offset; nlinarith)

theorem Extend.swap (more' : Extend h S T) (A : Finset ℤ) :
    Extend h (append S A) (append T A) := by
  induction more' with
  | start => exact .start
  | next _ a ih => rw [exchange]; exact ih.next a

theorem Pile.largest (hp : 2 ≤ p) (g : Pile p n m S) (r : Extend p S T) :
    Mesh p T (space p (p-1) n) := by
  have find : ∃ k l U, n ≤ k ∧ Pile p k l U ∧ Extend (p-1) U T := by
    induction r with
    | start => exact ⟨_,_,_,le_rfl,g,.start⟩
    | @next V A _ a ih =>
      obtain ⟨k,l,U,nk,f,e⟩ := ih
      by_cases v : p ∈ A
      · exact ⟨_,_,_,by exact nk.trans (Nat.le_succ k),f.add ⟨a,v⟩,e.swap A⟩
      exact ⟨_,_,_,nk,f,e.next ⟨a.1,by
        intro z hz
        have w := a.2 _ hz
        have neq : z ≠ p := fun h => v (h ▸ hz)
        omega⟩⟩
  obtain ⟨k,l,U,nk,f,e⟩ := find
  have cap : ∀ V, Extend (p-1) U V → Span p V (quota p (p-1) (p-1) k) := by
    intro V ev
    have step := mass_le (show 0 < p by omega) V
    exact (f.relax (by omega) (by omega) (by omega) ev).weaken
      (by unfold quota; nlinarith)
  exact (f.after (by omega) le_rfl cap e).weaken
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left (by omega) (by omega)))

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

def AllPrimes (P : Finset ℕ) := ∀ v ∈ P, Nat.Prime v
def OddPrimes (P : Finset ℕ) := AllPrimes P ∧ 2 ∉ P

def radical (P : Finset ℕ) := ∏ v ∈ P, v

def countAt (t v : ℕ) := (t-1)/v+1

def maxHits (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => maxHits t k + countAt t (2*k+3)

def leastOdd : ℕ → ℕ
  | 0 => 1
  | k+1 => (2*k+3)*leastOdd k

theorem AllPrimes.remove (p : AllPrimes (insert v P)) : AllPrimes P :=
  fun x hx => p x (mem_insert_of_mem hx)

theorem OddPrimes.remove (p : OddPrimes (insert v P)) : OddPrimes P :=
  ⟨p.1.remove,fun e => p.2 (mem_insert_of_mem e)⟩

theorem OddPrimes.value (p : OddPrimes P) (hv : v ∈ P) : 3 ≤ v ∧ Odd v := by
  have q : v ≠ 2 := fun e => p.2 (e ▸ hv)
  exact ⟨by have := (p.1 _ hv).two_le; omega,(p.1 _ hv).odd_of_ne_two q⟩

theorem OddPrimes.last (p : OddPrimes (insert v P)) (larger : ∀ i ∈ P, i < v) :
    2*P.card+3 ≤ v := by
  obtain ⟨_,b,hb⟩ := p.value (mem_insert_self _ _)
  have f (i : ℕ) (e : i ∈ P) := p.remove.value e
  have incl : P.image (fun x => x/2) ⊆ Ico 1 b := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨lo,r,hr⟩ := f _ hj
    have g := larger _ hj
    exact mem_Ico.mpr (by omega)
  have eq : (P.image (fun x => x/2)).card = P.card := by
    apply card_image_iff.mpr
    intro x hx y hy hxy
    obtain ⟨_,r,hr⟩ := f _ hx
    obtain ⟨_,t,ht⟩ := f _ hy
    change x/2=y/2 at hxy
    omega
  have cmp := card_le_card incl
  rw [eq,Nat.card_Ico] at cmp
  have le := (p.value (mem_insert_self _ _)).1
  omega

theorem OddPrimes.bounds (p : OddPrimes P) (t : ℕ) :
    leastOdd P.card ≤ radical P ∧ (∑ v ∈ P, countAt t v) ≤ maxHits t P.card := by
  induction P using Finset.induction_on_max with
  | empty => simp [leastOdd,radical,maxHits]
  | insert v P larger ih =>
    have vP : v ∉ P := fun e => lt_irrefl _ (larger _ e)
    have b := p.last larger
    obtain ⟨x,y⟩ := ih p.remove
    unfold radical at *
    rw [card_insert_of_notMem vP,prod_insert vP,sum_insert vP,leastOdd,maxHits]
    have small : (t-1)/v ≤ (t-1)/(2*P.card+3) := Nat.div_le_div_left b (by omega)
    exact ⟨Nat.mul_le_mul b x,by unfold countAt at *; omega⟩

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

def Booked (P : Finset ℕ) (a n : ℕ) :=
  ∀ i, a < i → i ≤ a+n → ∃ v ∈ P, v ∣ i

def spots (t a u v : ℕ) := (range t).filter fun i => v ∣ a+u*i

theorem jump_spot (pr : Nat.Prime v) (small : u < v) (pos : 0 < u)
    (a1 : v ∣ a+u*j) (a2 : v ∣ a+u*k) (eq : j/v=k/v) : k ≤ j := by
  have skip : v ∣ u*(k-j) := by
    rw [Nat.mul_sub_left_distrib,← Nat.add_sub_add_left a]
    exact Nat.dvd_sub a2 a1
  have f := pr.dvd_mul.mp skip
  have uv : ¬v ∣ u := fun e => small.not_ge (Nat.le_of_dvd pos e)
  have g := f.resolve_left uv
  by_contra! bad
  have e := Nat.le_of_dvd (by omega : 0 < k-j) g
  have lo := Nat.div_add_mod j v
  have hi := Nat.div_add_mod k v
  have m := Nat.mod_lt k pr.pos
  rw [eq] at lo
  omega

theorem spots_bound (pr : Nat.Prime v) (small : u < v) (pos : 0 < u) (a t : ℕ) :
    (spots t a u v).card ≤ countAt t v := by
  let f := fun i : ℕ => i/v
  have incl : (spots t a u v).image f ⊆ range (countAt t v) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have lo := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : j ≤ t-1)))
  have eq : ((spots t a u v).image f).card = (spots t a u v).card := by
    apply card_image_iff.mpr
    intro i hi j hj same
    obtain ⟨_,ei⟩ := mem_filter.mp hi
    obtain ⟨_,ej⟩ := mem_filter.mp hj
    rcases le_total i j with le|le
    · exact le.antisymm (jump_spot pr small pos ei ej same)
    · exact (jump_spot pr small pos ej ei same.symm).antisymm le
  have c := card_le_card incl
  rwa [eq,card_range] at c

theorem OddPrimes.hits (w : OddPrimes P) (step : 1 ≤ u ∧ u ≤ 2)
    (all : ∀ i < t, ∃ v ∈ P, v ∣ a+u*i) : t ≤ maxHits t P.card := by
  have incl : range t ⊆ P.biUnion (spots t a u) := by
    intro i hi
    obtain ⟨v,hv,g⟩ := all i (mem_range.mp hi)
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hi,g⟩⟩
  have cmp := (card_le_card incl).trans card_biUnion_le
  rw [card_range] at cmp
  refine cmp.trans ((sum_le_sum ?_).trans (w.bounds t).2)
  intro v hv
  have e := (w.value hv).1
  exact spots_bound (w.1 _ hv) (by omega) (by omega) _ _

theorem OddPrimes.plain (w : OddPrimes P) (g : Booked P a n)
    (enough : maxHits t P.card < t) : n < t := by
  by_contra! bad
  apply enough.not_ge
  apply w.hits (a := a+1) (u := 1) (by decide)
  intro i hi
  exact g _ (by omega) (by omega)

theorem OddPrimes.skip (w : OddPrimes P) (g : Booked (insert 2 P) a n)
    (enough : maxHits t P.card < t) : n < 2*t := by
  by_contra! bad
  apply enough.not_ge
  let s := 2*((a+1)/2)+1
  have left : a < s := by unfold s; omega
  have right : s ≤ a+2 := by unfold s; omega
  apply w.hits (a := s) (u := 2) (by decide)
  intro i hi
  obtain ⟨v,hv,dvd⟩ := g (s+2*i) (by omega) (by omega)
  rcases mem_insert.mp hv with rfl|mem
  · unfold s at dvd
    omega
  exact ⟨v,mem,dvd⟩

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

def through (P : Finset ℕ) (i : ℕ) := ∀ v ∈ P, ¬v ∣ i

def alive (P : Finset ℕ) (a n : ℕ) := (Ioc a (a+n)).filter (through P)

def lengthDiv (a n v : ℕ) := (a+n)/v-a/v

theorem AllPrimes.avoid (hp : AllPrimes P) (pr : Nat.Prime v) (ne : v ∉ P) (i : ℕ) :
    through P (i*v) ↔ through P i := by
  constructor
  · intro f w hw d
    exact f w hw (dvd_mul_of_dvd_left d _)
  · intro f w hw h
    rcases (hp w hw).dvd_mul.mp h with e|e
    · exact f w hw e
    have neq : w ≠ 1 := (hp w hw).ne_one
    exact ne (((pr.dvd_iff_eq neq).mp e).symm ▸ hw)

theorem lengthDiv.endpt (a n v : ℕ) :
    a/v + lengthDiv a n v = (a+n)/v :=
  Nat.add_sub_of_le (Nat.div_le_div_right (by omega))

theorem lengthDiv.diff (a n : ℕ) (pr : Nat.Prime v) :
    - (v:ℤ) ≤ (n:ℤ) - (lengthDiv a n v:ℤ)*v ∧
    (n:ℤ) - (lengthDiv a n v:ℤ)*v ≤ v := by
  have u := Nat.div_add_mod (a+n) v
  have z := Nat.div_add_mod a v
  have r := Nat.mod_lt (a+n) pr.pos
  have q := Nat.mod_lt a pr.pos
  rw [← lengthDiv.endpt, Nat.mul_add, Nat.mul_comm v (lengthDiv a n v)] at u
  rw [← Int.natCast_mul]
  omega

theorem AllPrimes.restrict (hp : AllPrimes P) (pr : Nat.Prime v) (ne : v ∉ P) (a n : ℕ) :
    (alive (insert v P) a n).card + (alive P (a/v) (lengthDiv a n v)).card =
      (alive P a n).card := by
  have u : alive (insert v P) a n = (alive P a n).filter (fun i => ¬v ∣ i) := by
    ext i
    simp [alive,through,and_assoc,and_left_comm,and_comm]
  have z : (alive P (a/v) (lengthDiv a n v)).card =
      ((alive P a n).filter (fun i => v ∣ i)).card := by
    apply card_bij (fun i _ => i*v)
    · intro i hi
      obtain ⟨lo,ok⟩ := mem_filter.mp hi
      obtain ⟨e,f⟩ := mem_Ioc.mp lo
      rw [lengthDiv.endpt] at f
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul pr.pos).mp e,(Nat.le_div_iff_mul_le pr.pos).mp f⟩,
        (hp.avoid pr ne _).mpr ok⟩,dvd_mul_left _ _⟩
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right pr.pos e
    · intro i hi
      obtain ⟨ha,dvd⟩ := mem_filter.mp hi
      obtain ⟨j,rfl⟩ := dvd
      rw [Nat.mul_comm] at ha
      obtain ⟨mem,ok⟩ := mem_filter.mp ha
      obtain ⟨e,f⟩ := mem_Ioc.mp mem
      refine ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pr.pos).mpr e,?_⟩,
        (hp.avoid pr ne _).mp ok⟩,Nat.mul_comm _ _⟩
      rw [lengthDiv.endpt]
      exact (Nat.le_div_iff_mul_le pr.pos).mpr f
  rw [u,z,add_comm]
  exact card_filter_add_card_filter_not (fun i => v ∣ i)

theorem Booked.empty (g : Booked P a n) : (alive P a n).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨u,ok⟩ := mem_filter.mp hx
  obtain ⟨l,r⟩ := mem_Ioc.mp u
  obtain ⟨v,hv,d⟩ := g x l r
  exact ok v hv d

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

def survive (P : Finset ℕ) := ∏ v ∈ P, (v-1)

def errorTerm (P : Finset ℕ) (a n : ℕ) : ℤ :=
  (alive P a n).card * (radical P:ℤ) - (n:ℤ)*survive P

def budgetSum (P : Finset ℕ) : ℤ :=
  ((2:ℤ)^P.card-1)*radical P

theorem AllPrimes.positive (hp : AllPrimes P) : 0 < survive P ∧ survive P ≤ radical P := by
  induction P using Finset.induction with
  | empty => simp [survive,radical]
  | @insert v P ne ih =>
    have hv := (hp v (mem_insert_self _ _)).two_le
    rw [survive,radical,prod_insert ne,prod_insert ne]
    obtain ⟨x,y⟩ := ih hp.remove
    exact ⟨Nat.mul_pos (by omega) x,Nat.mul_le_mul (by omega) y⟩

theorem AllPrimes.identity (hp : AllPrimes P) (pr : Nat.Prime v) (ne : v ∉ P) (a n : ℕ) :
    errorTerm (insert v P) a n =
      (v:ℤ)*(errorTerm P a n-errorTerm P (a/v) (lengthDiv a n v)) +
      ((n:ℤ)-(lengthDiv a n v:ℤ)*v)*survive P := by
  have z := hp.restrict pr ne a n
  have q := pr.two_le
  unfold errorTerm radical survive
  rw [prod_insert ne,prod_insert ne,← z]
  push_cast [show 1 ≤ v by omega]
  ring

theorem change (ne : v ∉ P) :
    budgetSum (insert v P) = (v:ℤ)*(2*budgetSum P+radical P) := by
  unfold budgetSum radical
  rw [card_insert_of_notMem ne,pow_succ,prod_insert ne]
  push_cast
  ring

theorem AllPrimes.deviation (hp : AllPrimes P) (a n : ℕ) :
    -budgetSum P ≤ errorTerm P a n ∧ errorTerm P a n ≤ budgetSum P := by
  induction P using Finset.induction generalizing a n with
  | empty =>
    have all : alive ∅ a n = Ioc a (a+n) := by ext i; simp [alive,through]
    simp [errorTerm,all,budgetSum,survive,radical]
  | @insert v P ne ih =>
    have pr := hp v (mem_insert_self _ _)
    have all := hp.remove
    have u := ih all a n
    have y := ih all (a/v) (lengthDiv a n v)
    have bound := lengthDiv.diff a n pr
    have e : (survive P:ℤ) ≤ radical P := by exact_mod_cast all.positive.2
    rw [all.identity pr ne a n,change ne]
    have pos : 0 ≤ (v:ℤ) := by omega
    have pos' : 0 ≤ (survive P:ℤ) := by omega
    have e' := mul_le_mul_of_nonneg_left e pos
    have l1 := mul_le_mul_of_nonneg_left u.1 pos
    have l2 := mul_le_mul_of_nonneg_left y.1 pos
    have r1 := mul_le_mul_of_nonneg_left u.2 pos
    have r2 := mul_le_mul_of_nonneg_left y.2 pos
    have h1 := mul_le_mul_of_nonneg_right bound.1 pos'
    have h2 := mul_le_mul_of_nonneg_right bound.2 pos'
    constructor <;> nlinarith

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

def coarse (k : ℕ) := (k+1)*2^k

theorem AllPrimes.ratio (hp : AllPrimes P) : radical P ≤ (P.card+1)*survive P := by
  induction P using Finset.induction_on_max with
  | empty => simp [radical,survive]
  | insert v P larger ih =>
    have vP : v ∉ P := fun e => lt_irrefl _ (larger _ e)
    have incl : P ⊆ Ico 2 v := fun i hi => mem_Ico.mpr ⟨(hp.remove _ hi).two_le,larger _ hi⟩
    have sz := card_le_card incl
    rw [Nat.card_Ico] at sz
    have low := (hp v (mem_insert_self _ _)).two_le
    have le : v*(P.card+1) ≤ (P.card+1+1)*(v-1) := by
      have top : v-1+1=v := by omega
      have cmp := congrArg (fun i => i*(P.card+1)) top
      have more : P.card+1 ≤ v-1 := by omega
      nlinarith
    have prev := ih hp.remove
    unfold radical survive at *
    rw [prod_insert vP,card_insert_of_notMem vP,prod_insert vP]
    exact (Nat.mul_le_mul_left v prev).trans
      (by rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ le)

theorem AllPrimes.maximal (hp : AllPrimes P) (g : Booked P a n) : n ≤ coarse P.card := by
  have w := (hp.deviation a n).1
  have b : (radical P:ℤ) ≤ ((P.card:ℤ)+1)*survive P := by exact_mod_cast hp.ratio
  have t := mul_le_mul_of_nonneg_left b (show 0 ≤ (2:ℤ)^P.card from
    pow_nonneg (by decide) _)
  have pos : 0 < (survive P:ℤ) := by exact_mod_cast hp.positive.1
  unfold budgetSum errorTerm at w
  rw [g.empty] at w
  have e : (n:ℤ)*survive P ≤ (coarse P.card:ℤ)*survive P := by
    unfold coarse
    push_cast at *
    have r : 0 ≤ (radical P:ℤ) := by omega
    nlinarith
  exact_mod_cast (le_of_mul_le_mul_right e pos)

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

def Safe (n m : ℕ) : Prop := n+1 ≤ m ∧ n*(n+3) ≤ 2*m+6

instance safeDec (n m : ℕ) : Decidable (Safe n m) := by unfold Safe; infer_instance

theorem Safe.widen (x : Safe n m) (en : a ≤ n) (em : m ≤ v) : Safe a v :=
  ⟨by have := x.1; omega,(Nat.mul_le_mul en (Nat.add_le_add_right en 3)).trans
    (x.2.trans (by omega))⟩

theorem Safe.grow (x : Safe n m) (large : 7 ≤ m) (step : a ≤ 3*n)
    (scale : 17*m ≤ v) : Safe a v := by
  have z := Nat.mul_le_mul step (show a+3 ≤ 3*(n+3) by omega)
  have e : (3*n)*(3*(n+3)) = 9*(n*(n+3)) := by ring
  rw [e] at z
  have lo := x.1
  have hi := x.2
  constructor <;> omega

theorem coarse_step (k : ℕ) (low : 1 ≤ k) : coarse (k+1) ≤ 3*coarse k := by
  unfold coarse
  rw [pow_succ]
  exact (show (k+1+1)*(2^k*2) = (2*(k+1+1))*2^k by ring).trans_le
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))

theorem largeRange (hj : 7 ≤ j) :
    7 ≤ leastOdd j ∧ Safe (coarse j) (leastOdd j) ∧ Safe (coarse (j+1)) (2*leastOdd j) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j ge ih =>
    rw [leastOdd]
    have s := Nat.mul_le_mul_right (leastOdd j) (show 17 ≤ 2*j+3 by omega)
    obtain ⟨a,b,c⟩ := ih
    exact ⟨by omega,b.grow a (coarse_step _ (by omega)) s,
      c.grow (by omega) (coarse_step _ (by omega)) (by omega)⟩

def testLength : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 7
  | 4 => 13
  | 5 => 25
  | _ => 63

theorem smallRange (hj : j < 7) :
    maxHits (testLength j) j < testLength j ∧
    Safe (testLength j-1) (leastOdd j) ∧
    Safe (2*testLength j-1) (2*leastOdd j) := by
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

theorem OddPrimes.guard (w : OddPrimes P) (g : Booked P a n) : Safe n (radical P) := by
  have m := (w.bounds 1).1
  rcases lt_or_ge P.card 7 with s|s
  · obtain ⟨e,f,_⟩ := smallRange s
    exact f.widen (by have := w.plain g e; omega) m
  exact (largeRange s).2.1.widen (w.1.maximal g) m

theorem OddPrimes.even_guard (w : OddPrimes P) (g : Booked (insert 2 P) a n) :
    Safe n (radical (insert 2 P)) := by
  have m := Nat.mul_le_mul_left 2 (w.bounds 1).1
  rw [radical,prod_insert w.2]
  rcases lt_or_ge P.card 7 with s|s
  · obtain ⟨e,_,f⟩ := smallRange s
    exact f.widen (by have := w.skip g e; omega) m
  have x : AllPrimes (insert 2 P) := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact Nat.prime_two
    exact w.1 _ hv
  have e := x.maximal g
  rw [card_insert_of_notMem w.2] at e
  exact (largeRange s).2.2.widen e m

theorem AllPrimes.guard (w : AllPrimes P) (g : Booked P a n) : Safe n (radical P) := by
  by_cases two : 2 ∈ P
  · have x : OddPrimes (P.erase 2) :=
      ⟨fun i hi => w _ (mem_of_mem_erase hi),notMem_erase _ _⟩
    have y := x.even_guard (a := a) (n := n)
    rw [insert_erase two] at y
    exact y g
  exact OddPrimes.guard ⟨w,two⟩ g

theorem no_unit (ht : 0 < t) (w : ∀ i, a < i → i ≤ a+n → ¬Nat.Coprime t i) :
    Safe n t := by
  have all : AllPrimes t.primeFactors := fun _ hi => Nat.prime_of_mem_primeFactors hi
  have g : Booked t.primeFactors a n := by
    intro i l r
    have neq : Nat.gcd t i ≠ 1 := w i l r
    obtain ⟨v,pr,d⟩ := Nat.exists_prime_and_dvd neq
    exact ⟨v,Nat.mem_primeFactors.mpr ⟨pr,d.trans (Nat.gcd_dvd_left t i),by omega⟩,
      d.trans (Nat.gcd_dvd_right t i)⟩
  exact (all.guard g).widen le_rfl (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd _))

def Last (t j k : ℕ) :=
  Nat.Coprime t j ∧ j ≤ k ∧ ∀ i, j < i → i ≤ k → ¬Nat.Coprime t i

theorem Last.safe (ht : 0 < t) (w : Last t j k) : Safe (k-j) t :=
  no_unit (a := j) ht (fun i l r => w.2.2 i l (by omega))

theorem Last.exists (t : ℕ) (hk : 0 < k) : ∃ j, Last t j k := by
  let A := (Icc 1 k).filter (Nat.Coprime t)
  have ne : A.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hk⟩,Nat.coprime_one_right t⟩⟩
  obtain ⟨e,u⟩ := mem_filter.mp (A.max'_mem ne)
  refine ⟨_,u,(mem_Icc.mp e).2,?_⟩
  intro i l r cop
  exact l.not_ge (A.le_max' _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,r⟩,cop⟩))

end

end BoundedSum
end

section
open Finset
open scoped Classical

namespace BoundedSum

noncomputable section

variable {a l u v w j k t m n : ℕ} {P : Finset ℕ}

theorem triangular (q : ℤ) (n : ℕ) :
    2*price q (q+n) = (n:ℤ)*(n+1) := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    have inc : Ioc q (q+((n+1:ℕ):ℤ)) = insert (q+n+1) (Ioc q (q+n)) := by
      ext x
      simp only [mem_Ioc,mem_insert]
      omega
    have out : q+(n:ℤ)+1 ∉ Ioc q (q+n) := by simp
    unfold price at *
    rw [inc,sum_insert out]
    push_cast
    nlinarith

theorem Last.upper (x : Last t j k) (lt : t < k) : t < j := by
  by_contra! neg
  have f : Nat.Coprime t (t+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)
  exact x.2.2 _ (by omega) (by omega) f

theorem Last.rate (x : Last t j k) (ht : 2 ≤ t) (lt : t < k) :
    Rate (t:ℤ) j k := by
  have y := x.upper lt
  have z := x.2.1
  obtain ⟨e,f⟩ := x.safe (by omega)
  have r := triangular (j:ℤ) (k-j)
  rw [show (j:ℤ)+↑(k-j) = (k:ℤ) by omega] at r
  have bd : 2*price j k+2*((k:ℤ)-j) ≤ 2*(t:ℤ)+6 := by
    have g : ((k-j:ℕ):ℤ)*(((k-j:ℕ):ℤ)+3) ≤ 2*(t:ℤ)+6 := by exact_mod_cast f
    rw [r,show (k:ℤ)-j=((k-j:ℕ):ℤ) by omega]
    nlinarith
  have c : price (j:ℤ) k ≤ j := by
    by_cases lo : k-j ≤ 1
    · have small : k-j = 0 ∨ k-j = 1 := by omega
      rcases small with eq|eq <;> rw [eq] at r <;> norm_num at r <;> omega
    omega
  refine ⟨by omega,by omega,by omega,by unfold slack; omega,c,by unfold slack; omega,?_⟩
  intro b jb bk
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
  have bad : Nat.gcd t i ≠ 1 := x.2.2 _ (by omega) (by omega)
  have pos := Nat.gcd_pos_of_pos_left i (show 0 < t by omega)
  exact ⟨Nat.gcd t i,by omega,Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _),
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)⟩

theorem Last.one (x : Last 1 j k) : j=k := by
  exact x.2.1.antisymm (le_of_not_gt fun f => x.2.2 _ f le_rfl (Nat.coprime_one_left _))

theorem Last.self (x : Last t j t) (g : 2 ≤ t) : (j:ℤ)=(t:ℤ)-1 := by
  have e : j < t := by
    have l := x.2.1
    by_contra! ge
    have := (Nat.coprime_self t).mp (l.antisymm ge ▸ x.1)
    omega
  have c : Nat.Coprime t (t-1) :=
    (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right t)
  have := le_of_not_gt (fun f : j < t-1 => x.2.2 _ f (by omega) c)
  omega

theorem optimal_mesh {S T : Finset ℤ} (ht : 0 < t) (tk : t ≤ k)
    (last : Last t j k) (g : Pile t n m S) (e : Extend k S T) :
    Mesh t T (space t j n) := by
  by_cases one : t=1
  · subst t
    have := last.one
    subst j
    simp only [Nat.cast_one] at *
    exact g.unit (by omega) e
  rcases eq_or_lt_of_le tk with rfl|lt
  · rw [last.self (by omega)]
    exact g.largest (by omega) e
  exact (last.rate (by omega) lt).mesh g e

theorem optimal_hit {S T : Finset ℤ} {x y u : ℤ} (ht : 0 < t) (tk : t ≤ k)
    (last : Last t j k) (g : Pile t n m S) (e : Extend k S T) (enough : j ≤ n+1)
    (hx : x ∈ T) (hy : y ∈ T) (a : x ≡ u [ZMOD t]) (b : y ≡ u [ZMOD t])
    (f : x ≤ u) (q : u ≤ y) : u ∈ T := by
  have mesh : Mesh t T t := by
    apply (optimal_mesh ht tk last g e).weaken
    unfold space
    exact max_le le_rfl (by nlinarith)
  exact mesh.middle (by omega) hx hy a b f q

end

end BoundedSum
end

theorem Conjectures.Goldbach.CoprimeSumsetSpacing :
  (by
  classical
  exact ∀ (p h q : ℕ) (F G : List (Finset ℤ)),
    let box := fun (k : ℕ) (A : Finset ℤ) => 0 ∈ A ∧ ∀ a ∈ A, 0 ≤ a ∧ a ≤ k
    let join := fun (A S : Finset ℤ) => S.biUnion fun x => A.image fun y => x+y
    let T := G.foldr join (F.foldr join {0})
    0 < p → p ≤ h → Nat.Coprime p q → q ≤ h →
    (∀ i, q < i → i ≤ h → ¬Nat.Coprime p i) →
    (∀ A ∈ F, box p A ∧ (p:ℤ) ∈ A) → (∀ A ∈ G, box h A) →
    ∀ x ∈ T, ∀ y ∈ T, x ≡ y [ZMOD (p:ℤ)] → x < y →
      (∀ u ∈ T, u ≡ x [ZMOD (p:ℤ)] → u ≤ x ∨ y ≤ u) →
        y - x ≤ max (p:ℤ) (p*((q:ℤ)-F.length))) := by
  classical
  intro p h q F G box join T hp ph cop qh last hf hg x hx y hy same lt gap
  have pile : ∀ L : List (Finset ℤ), (∀ A ∈ L, box p A ∧ (p:ℤ) ∈ A) →
      ∃ m, BoundedSum.Pile p L.length m (L.foldr join {0}) := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0,.zero⟩
    | cons a L ih =>
      intro hl
      obtain ⟨m,hm⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      exact ⟨m+a.card,BoundedSum.Pile.add (A:=a) hm (hl a (List.mem_cons_self ..))⟩
  have extend : ∀ L : List (Finset ℤ), (∀ A ∈ L, box h A) →
      BoundedSum.Extend h (F.foldr join {0}) (L.foldr join (F.foldr join {0})) := by
    intro L
    induction L with
    | nil => exact fun _ => .start
    | cons a L ih =>
      intro hl
      exact BoundedSum.Extend.next (A:=a) (ih (fun b hb => hl b (List.mem_cons_of_mem a hb)))
        (hl a (List.mem_cons_self ..))
  obtain ⟨m,hm⟩ := pile F hf
  exact BoundedSum.optimal_mesh (j:=q) hp ph ⟨cop,qh,last⟩ hm (extend G hg) x y
    ⟨hx,hy,same,lt,gap⟩
