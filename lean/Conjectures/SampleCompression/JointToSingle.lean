import Conjectures.SampleCompression.JointToSingle.Part6
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds

-- Sample compression project, local proof sources, adapted for v4.36.

-- SampleCompressionExchangeFaces
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

variable [Fintype X]

lemma clear_full (H : Set (X → Bool)) : Clear H (Fintype.card X) := by
  intro F h
  obtain ⟨T,ht⟩ := h.nonempty
  obtain ⟨x,mv⟩ := h.move T ht
  have eq := (dom_card (h.legal _ ht).1).trans (h.legal _ ht).2
  have all : dom T = Finset.univ := Finset.eq_univ_of_card _ eq
  exact fresh_out mv.1 Finset.Subset.rfl (by rw [all]; exact Finset.mem_univ _)

noncomputable def prioritySize (H : Set (X → Bool)) :=
  Nat.find (show ∃ k, Clear H k from ⟨_,clear_full H⟩)

theorem size_clear (H : Set (X → Bool)) : Clear H (prioritySize H) :=
  Nat.find_spec (show ∃ k, Clear H k from ⟨_,clear_full H⟩)

lemma size_le (h : Clear H k) : prioritySize H ≤ k :=
  Nat.find_min' (show ∃ k, Clear H k from ⟨_,clear_full H⟩) h

theorem size_iff : prioritySize H ≤ k ↔ ∃ s, Priority H (layer H k) s := by
  rw [priority_iff]
  exact ⟨(size_clear H).mono,size_le⟩

lemma below_size (lt : k < prioritySize H) : ∃ F, Core H k F := by
  by_contra! bad
  exact lt.not_ge (size_le bad)

theorem size_compress (H : Set (X → Bool)) : Compressible H (prioritySize H) :=
  compress (size_clear H)

lemma shattered_face {D : Finset X} (hd : Shatters H D) (lt : k < D.card) :
    ∃ F, Core H k F := by
  let E := (layer H k).filter (fun U => dom U ⊆ D)
  have mem (T) : T ∈ E ↔ Legal H k T ∧ dom T ⊆ D := by
    rw [Finset.mem_filter,mem_layer]
  obtain ⟨U,hu,uc⟩ := Finset.exists_subset_card_eq lt.le
  obtain ⟨f,hf,_⟩ := hd (fun _ => false)
  let v (x : X) := (x,f x)
  have vi : Function.Injective v := fun _ _ h => congrArg Prod.fst h
  refine ⟨E,?_,fun T ht => ((mem T).mp ht).1,?_⟩
  · refine ⟨U.image v,(mem _).mpr ⟨⟨⟨f,hf,?_⟩,?_⟩,?_⟩⟩
    · intro x b hx
      obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
      exact (congrArg f (Prod.mk.inj he).1).symm.trans (Prod.mk.inj he).2
    · rwa [Finset.card_image_of_injective _ vi]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
    exact hu hy
  intro T ht
  obtain ⟨⟨⟨g,hg,fit⟩,tc⟩,sub⟩ := (mem _).mp ht
  have real : Realizable H T := ⟨g,hg,fit⟩
  have ns : ¬ D ⊆ dom T := by
    intro inc
    have he := Finset.card_le_card inc
    rw [dom_card real,tc] at he
    omega
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp ns
  have fr : Fresh T x := fun b e => out (Finset.mem_image_of_mem Prod.fst e)
  refine ⟨x,fr,fun b => ?_⟩
  obtain ⟨a,ha,eq⟩ := hd (fun y => if y = x then b else g y)
  have extn : Realizable H (insert (x,b) T) := by
    refine ⟨a,ha,fun y c e => ?_⟩
    rcases Finset.mem_insert.mp e with ne|ne
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ne
      simpa using eq _ hx
    have yd : y ∈ dom T := Finset.mem_image_of_mem Prod.fst ne
    have xn : y ≠ x := fun e => out (e ▸ yd)
    exact (eq _ (sub yd)).trans (by simpa only [ite_eq_right xn] using fit _ _ ne)
  refine ⟨extn,fun p hp => (mem _).mpr ⟨⟨below extn
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _)),(swap_card fr b hp).trans tc⟩,?_⟩⟩
  intro y hy
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_insert.mp hq with e|e
  · subst q; exact hx
  exact sub (Finset.mem_image_of_mem Prod.fst (Finset.mem_of_mem_erase e))

theorem size_vc (H : Set (X → Bool)) : VCAtMost H (prioritySize H) := by
  intro D hd
  by_contra! lt
  obtain ⟨F,h⟩ := shattered_face hd lt
  exact size_clear H F h

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeAdd
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {J : Set (Y → Bool)}
variable {k l m : ℕ} {F : Finset (Sample X)} {G : Finset (Sample Y)}
variable {R : Finset (Sample (X ⊕ Y))} {A : Sample X} {B : Sample Y}

lemma Core.onLeft (h : Core H k F) (ne : J.Nonempty) :
    ∃ R, Core (ProductClass H J) k R := by
  obtain ⟨g,hg⟩ := ne
  have empty : Realizable J ∅ := ⟨g,hg,by simp [Fits]⟩
  let D (U : Sample X) := mergeSamples U (∅ : Sample Y)
  refine ⟨F.image D,h.nonempty.image _,?_,?_⟩
  · intro T ht
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨join_real.mpr ⟨(h.legal _ hu).1,empty⟩,by simp [D,join_card,(h.legal _ hu).2]⟩
  intro T ht
  obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x,mv⟩ := h.move _ hu
  refine ⟨Sum.inl x,fun b e => mv.1 b (merge_inl.mp e),fun b => ⟨?_,?_⟩⟩
  · simp only [D,join_add_l,join_real]
    exact ⟨(mv.2 b).1,empty⟩
  rintro ⟨y|y,c⟩ he
  · simp only [D,swapIn,join_erase_l,join_add_l]
    exact Finset.mem_image_of_mem D ((mv.2 b).2 _ (merge_inl.mp he))
  exact (Finset.notMem_empty _ (merge_inr.mp he)).elim

lemma Core.onRight (j : Core J l G) (ne : H.Nonempty) :
    ∃ R, Core (ProductClass H J) l R := by
  obtain ⟨g,hg⟩ := ne
  have empty : Realizable H ∅ := ⟨g,hg,by simp [Fits]⟩
  let D (V : Sample Y) := mergeSamples (∅ : Sample X) V
  refine ⟨G.image D,j.nonempty.image _,?_,?_⟩
  · intro T ht
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨join_real.mpr ⟨empty,(j.legal _ hv).1⟩,by simp [D,join_card,(j.legal _ hv).2]⟩
  intro T ht
  obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨y,mv⟩ := j.move _ hv
  refine ⟨Sum.inr y,fun b e => mv.1 b (merge_inr.mp e),fun b => ⟨?_,?_⟩⟩
  · simp only [D,join_add_r,join_real]
    exact ⟨empty,(mv.2 b).1⟩
  rintro ⟨x|x,c⟩ he
  · exact (Finset.notMem_empty _ (merge_inl.mp he)).elim
  simp only [D,swapIn,join_erase_r,join_add_r]
  exact Finset.mem_image_of_mem D ((mv.2 b).2 _ (merge_inr.mp he))

variable [Fintype X] [Fintype Y]

lemma Core.lt_size (h : Core H k F) : k < prioritySize H :=
  lt_of_not_ge (fun e => (size_clear H).mono e _ h)

theorem priority_add (hn : H.Nonempty) (jn : J.Nonempty) :
    prioritySize (ProductClass H J) = prioritySize H + prioritySize J := by
  apply Nat.le_antisymm (size_le ((size_clear H).product (size_clear J)))
  by_cases hl : prioritySize H = 0
  · rw [hl,zero_add]
    by_contra! lt
    obtain ⟨G,hg⟩ := below_size lt
    obtain ⟨R,hr⟩ := hg.onRight hn
    exact (lt_irrefl _ hr.lt_size)
  by_cases hr : prioritySize J = 0
  · rw [hr,add_zero]
    by_contra! lt
    obtain ⟨F,hf⟩ := below_size lt
    obtain ⟨R,hm⟩ := hf.onLeft jn
    exact (lt_irrefl _ hm.lt_size)
  obtain ⟨F,hf⟩ := below_size (show prioritySize H - 1 < prioritySize H by omega)
  obtain ⟨G,hg⟩ := below_size (show prioritySize J - 1 < prioritySize J by omega)
  obtain ⟨R,mv⟩ := hf.product hg
  have h := mv.lt_size
  omega

theorem copies (hn : H.Nonempty) (hd : VCAtMost H k) {n : ℕ} (pos : 0 < n) :
    ∃ (Y : Type) (_inst : Fintype Y) (J : Set (Y → Bool)), J.Nonempty ∧
      VCAtMost J (n*k) ∧ prioritySize J = n*prioritySize H := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n; exact ⟨X,inferInstance,H,hn,by simpa,by simp⟩
    obtain ⟨Z,inst,K,kn,kv,eq⟩ := ih (by omega)
    let _ := inst
    refine ⟨Z ⊕ X,inferInstance,ProductClass K H,?_,?_,?_⟩
    · obtain ⟨g,hg⟩ := kn
      obtain ⟨f,hf⟩ := hn
      exact ⟨_,g,hg,f,hf,rfl⟩
    · rw [Nat.succ_mul]; exact product_vcAtMost kv hd
    rw [priority_add kn hn,eq,Nat.succ_mul]

theorem remove_constant {a c : ℕ}
    (bound : ∀ (Y : Type) [Fintype Y] (J : Set (Y → Bool)) (d : ℕ),
      J.Nonempty → VCAtMost J d → prioritySize J ≤ a*d+c)
    (hn : H.Nonempty) (hd : VCAtMost H k) : prioritySize H ≤ a*k := by
  obtain ⟨Z,inst,K,kn,kv,eq⟩ := copies hn hd (Nat.succ_pos c)
  let _ := inst
  have le := bound Z K _ kn kv
  rw [eq,mul_left_comm a (c+1)] at le
  by_contra! lt
  have low := Nat.mul_le_mul_left (c+1) lt
  rw [Nat.mul_succ] at low
  change (c+1)*prioritySize H ≤ (c+1)*(a*k)+c at le
  omega

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangePentagon
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

abbrev Point := Fin 5

def row (i : Fin 10) (x : Point) : Bool :=
  Nat.testBit (![3,6,11,12,13,17,21,22,24,26] i : ℕ) x.val

def pent : Set (Point → Bool) := Set.range row

theorem vc : VCAtMost pent 2 := by
  apply Block.Thin.vc
  have check : ∀ x y z : Point, ∃ a b c : Bool,
      ∀ i : Fin 10, (row i x,row i y,row i z) ≠ (a,b,c) := by decide +kernel
  intro x y z
  obtain ⟨a,b,c,h⟩ := check x y z
  refine ⟨a,b,c,?_⟩
  rintro _ ⟨i,rfl⟩
  exact h i

lemma pair : Shatters pent {0,1} := by
  have test : ∀ a b : Bool, ∃ i, row i 0 = a ∧ row i 1 = b := by decide
  intro g
  obtain ⟨i,h0,h1⟩ := test (g 0) (g 1)
  refine ⟨row i,Set.mem_range_self _,?_⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption

set_option maxHeartbeats 1000000 in
theorem twin : ∀ (i : Fin 10) (x y : Point), ∃ j : Fin 10,
    row j x = row i x ∧ row j y = row i y ∧ ∃ z, row j z ≠ row i z := by decide +kernel

lemma move_of_two {T : Sample Point} (ht : Legal pent 2 T) :
    ∃ z, Move pent (layer pent 2) T z := by
  let _ : DecidableEq Point := fun _ _ => Classical.propDecidable _
  have cd := (dom_card ht.1).trans ht.2
  obtain ⟨x,y,_,eq⟩ := Finset.card_eq_two.mp cd
  obtain ⟨_,⟨i,rfl⟩,fit⟩ := ht.1
  obtain ⟨j,hx,hy,z,diff⟩ := twin i x y
  have same (u) (hu : u ∈ dom T) : row j u = row i u := by
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have fr : Fresh T z := fun b e => diff (same z (Finset.mem_image_of_mem Prod.fst e))
  have fit' : Fits (row j) T := fun u c h =>
    (same u (Finset.mem_image_of_mem Prod.fst h)).trans (fit _ _ h)
  have ex (b : Bool) : ∃ m : Fin 10, Fits (row m) T ∧ row m z = b := by
    by_cases e : row i z = b
    · exact ⟨i,fit,e⟩
    have two : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
    exact ⟨j,fit',two _ _ _ diff e⟩
  refine ⟨z,fr,fun b => ?_⟩
  obtain ⟨m,hm,me⟩ := ex b
  have real : Realizable pent (insert (z,b) T) := by
    refine ⟨row m,Set.mem_range_self _,fun u c hu => ?_⟩
    rcases Finset.mem_insert.mp hu with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact me
    exact hm _ _ e
  exact ⟨real,fun p hp => mem_layer.mpr ⟨below real
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _)),(swap_card fr b hp).trans ht.2⟩⟩

theorem core : Core pent 2 (layer pent 2) := by
  refine ⟨?_,fun _ e => mem_layer.mp e,fun _ e => move_of_two (mem_layer.mp e)⟩
  refine ⟨{(0,true),(1,true)},mem_layer.mpr ⟨⟨row 0,Set.mem_range_self _,?_⟩,by decide⟩⟩
  intro x b h
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem exact_priority : prioritySize pent = 3 := by
  have gt := core.lt_size
  suffices le : prioritySize pent ≤ 3 by omega
  by_contra! lt
  obtain ⟨F,h⟩ := below_size lt
  obtain ⟨T,ht⟩ := h.nonempty
  have tree := h.branch (by decide) ht (Finset.empty_subset _)
    (show 4+(∅ : Sample Point).card ≤ 3+1 by simp)
  have lim := tree.count row Finset.univ (by
    rintro f ⟨⟨i,rfl⟩,_⟩
    exact ⟨i,Finset.mem_univ _,rfl⟩)
  simp at lim

end SampleCompression.SeedResearch.Exchange.Pentagon

-- SampleCompressionExchangeTable
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

abbrev Code := Point × Bool × Bool × Bool

def dest (x : Point) (d : Bool) := x + if d then 2 else 1

def message (u : Code) : Sample Point :=
  {(u.1,u.2.2.1),(dest u.1 u.2.1,u.2.2.2)}

def base : Bool → Bool → Bool → ℕ
  | false,false,false => 12
  | false,false,true => 6
  | false,true,false => 13
  | false,true,true => 3
  | true,false,false => 24
  | true,false,true => 6
  | true,true,false => 17
  | true,true,true => 13

def readPair (u : Code) (x : Point) :=
  Nat.testBit (base u.2.1 u.2.2.1 u.2.2.2) (x-u.1).val

def selectPair (i : Fin 10) (x : Point) (d : Bool) : Code :=
  (x,d,row i x,row i (dest x d))

set_option maxHeartbeats 1800000 in
lemma unique_pair : ∀ u v, message u = message v → u = v := by decide +kernel

set_option maxHeartbeats 1800000 in
lemma table : ∀ (i : Fin 10) (D : Finset Point), 2 ≤ D.card →
    ∃ x ∈ D, ∃ d, dest x d ∈ D ∧ ∀ y ∈ D, readPair (selectPair i x d) y = row i y := by
  decide +kernel

noncomputable def read (T : Sample Point) : Point → Bool :=
  if h : ∃ u, message u = T then readPair h.choose
  else fun x => decide ((x,true) ∈ T)

lemma read_eq (u : Code) : read (message u) = readPair u := by
  have h : ∃ v, message v = message u := ⟨u,rfl⟩
  simp only [read,dite_eq_left h,unique_pair _ _ h.choose_spec]

lemma read_short {S : Sample Point} {f : Point → Bool} (fit : Fits f S) (hs : S.card < 2) :
    Fits (read S) S := by
  have small : ∀ u, (message u).card = 2 := by decide +kernel
  have ne : ¬ ∃ u, message u = S := by
    rintro ⟨u,rfl⟩
    rw [small] at hs
    omega
  intro x b hx
  simp only [read,dite_eq_right ne]
  cases b
  · exact decide_eq_false (fun h => Bool.false_ne_true
      ((fit _ _ hx).symm.trans (fit _ _ h)))
  exact decide_eq_true hx

lemma dom_mem {X : Type} {S : Sample X} {x : X} : x ∈ dom S ↔ ∃ c, (x,c) ∈ S := by
  simp [dom]

lemma read_long {S : Sample Point} {i : Fin 10} (fit : Fits (row i) S) (hs : 2 ≤ S.card) :
    ∃ T ⊆ S, T.card ≤ 2 ∧ Fits (read T) S := by
  have h : Realizable pent S := ⟨_,Set.mem_range_self i,fit⟩
  obtain ⟨x,hx,d,hd,eq⟩ := table i (dom S) (by rwa [dom_card h])
  have mem (y) (hy : y ∈ dom S) : (y,row i y) ∈ S := by
    obtain ⟨b,hb⟩ := dom_mem.mp hy
    rwa [fit _ _ hb]
  refine ⟨message (selectPair i x d),Finset.insert_subset (mem _ hx)
    (Finset.singleton_subset_iff.mpr (mem _ hd)),Finset.card_le_two,?_⟩
  rw [read_eq]
  intro y c hy
  have yd : y ∈ dom S := dom_mem.mpr ⟨c,hy⟩
  exact (eq y yd).trans (fit y c hy)

theorem two : Compressible pent 2 := by
  have pick (S : Sample Point) (h : Realizable pent S) :
      ∃ T ⊆ S, T.card ≤ 2 ∧ Fits (read T) S := by
    obtain ⟨_,⟨i,rfl⟩,fit⟩ := h
    rcases lt_or_ge S.card 2 with lt|ge
    · exact ⟨S,Finset.Subset.rfl,lt.le,read_short fit lt⟩
    exact read_long fit ge
  refine ⟨fun S => if h : Realizable pent S then (pick S h).choose else ∅,read,?_⟩
  intro S h
  simpa only [dite_eq_left h] using (pick S h).choose_spec

end SampleCompression.SeedResearch.Exchange.Pentagon

-- SampleCompressionExchangeFiber
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

abbrev Short := Option (Point × Bool)

def store : Short → Sample Point
  | none => ∅
  | some p => {p}

def menu (i : Point) := Finset.univ.filter (fun u : Short => ∀ p ∈ store u, p.1 ≠ i)

def projection (i : Point) (g : Point → Bool) :=
  (Finset.univ.erase i).filter (fun x => g x = true)

def availableRows (i : Point) := Finset.univ.image (fun j => projection i (row j))

lemma nine : ∀ i, (availableRows i).card = (menu i).card := by decide +kernel

lemma common : ∀ s t : Short, ∃ i : Point, s ∈ menu i ∧ t ∈ menu i := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma forced : ∀ (f : Point → Bool) (s : Short),
    (∀ i, s ∈ menu i → projection i f ∈ availableRows i) →
      ∃ j, ∀ x, f x = row j x := by decide +kernel

lemma short_message {T : Sample Point} (ht : T.card ≤ 1) : ∃ u, store u = T := by
  by_cases emp : T = ∅
  · exact ⟨none,emp.symm⟩
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
  obtain ⟨p,eq⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  exact ⟨some p,eq.symm⟩

theorem not_one : ¬ Compressible pent 1 := by
  rintro ⟨enc,dec,ok⟩
  let out (u : Short) := dec (store u)
  let view (i : Point) (u : Short) := projection i (out u)
  have cover (i : Point) : availableRows i ⊆ (menu i).image (view i) := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    let S := (Finset.univ.erase i).image fun x => (x,row j x)
    have real : Realizable pent S := by
      refine ⟨row j,Set.mem_range_self _,fun x b hb => ?_⟩
      obtain ⟨u,_,he⟩ := Finset.mem_image.mp hb
      exact (congrArg (row j) (Prod.mk.inj he).1).symm.trans (Prod.mk.inj he).2
    obtain ⟨sub,small,fit⟩ := ok _ real
    obtain ⟨u,eu⟩ := short_message small
    refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · intro p hp
      rw [eu] at hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hp)
      exact (Finset.mem_erase.mp hx).1
    change projection i (dec (store u)) = _
    rw [eu]
    apply Finset.filter_congr
    intro x hx
    rw [fit x (row j x) (Finset.mem_image_of_mem (fun y => (y,row j y)) hx)]
  have equal (i) : availableRows i = (menu i).image (view i) :=
    Finset.eq_of_subset_of_card_le (cover i) (Finset.card_image_le.trans_eq (nine i).symm)
  have inj : Function.Injective out := by
    intro u v he
    obtain ⟨i,hu,hv⟩ := common u v
    have hinj := Finset.card_image_iff.mp
      (show ((menu i).image (view i)).card = (menu i).card by rw [← equal,nine])
    exact hinj hu hv (congrArg (projection i) he)
  have get (u : Short) : ∃ j, out u = row j := by
    obtain ⟨j,hj⟩ := forced (out u) u (by
      intro i hi
      rw [equal]
      exact Finset.mem_image_of_mem (view i) hi)
    exact ⟨j,funext hj⟩
  choose code hc using get
  have hcode : Function.Injective code := by
    intro u v huv
    apply inj
    rw [hc,hc,huv]
  have le := Fintype.card_le_of_injective _ hcode
  simp [Short,Point] at le

end SampleCompression.SeedResearch.Exchange.Pentagon

-- SampleCompressionExchangeRatio
namespace SampleCompression.SeedResearch.Exchange.Pentagon
open scoped Classical

lemma joined_size {X Y : Type} (A : Finset X) (B : Finset Y) :
    (A.map inlEmbedding ∪ B.map inrEmbedding).card = A.card + B.card := by
  have ds : Disjoint (A.map (inlEmbedding (Y := Y)))
      (B.map (inrEmbedding (X := X))) := by
    apply Finset.disjoint_left.mpr
    intro z hz he
    obtain ⟨a,_,ha'⟩ := Finset.mem_map.mp hz
    obtain ⟨b,_,hb'⟩ := Finset.mem_map.mp he
    have bad : Sum.inl a = (Sum.inr b : X ⊕ Y) := ha'.trans hb'.symm
    contradiction
  rw [Finset.card_union_of_disjoint ds,Finset.card_map,Finset.card_map]

lemma add_pair {X : Type} {H : Set (X → Bool)} {A : Finset X} (ha : Shatters H A) :
    ∃ D, Shatters (ProductClass H pent) D ∧ D.card = A.card + 2 := by
  refine ⟨_,product_shatters ha pair,?_⟩
  exact (joined_size A ({0,1} : Finset Point)).trans (congrArg (A.card + ·) (by decide))

theorem gap_family (n : ℕ) (hn : 0 < n) :
    ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)),
      VCAtMost H (n*2) ∧ (∃ D, Shatters H D ∧ D.card = n*2) ∧
      Compressible H (n*2) ∧ prioritySize H = n*3 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases z : k = 0
    · subst k
      exact ⟨Point,inferInstance,pent,vc,⟨_,pair,by decide⟩,two,exact_priority⟩
    obtain ⟨X,inst,H,hv,⟨A,ha,ac⟩,hc,hp⟩ := ih (by omega)
    let _ := inst
    obtain ⟨D,hd,dc⟩ := add_pair ha
    obtain ⟨f,hf,_⟩ := ha (fun _ => false)
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨X ⊕ Point,inferInstance,ProductClass H pent,product_vcAtMost hv vc,
      ⟨D,hd,by rw [dc,ac]⟩,Block.product_bound hc two,?_⟩
    rw [priority_add ⟨f,hf⟩ (show pent.Nonempty from ⟨row 0,Set.mem_range_self _⟩),
      hp,exact_priority]

theorem no_additive_repair (c : ℕ) :
    ∃ (X : Type) (_inst : Fintype X) (H : Set (X → Bool)) (d : ℕ),
      VCAtMost H d ∧ Compressible H d ∧ ¬ Clear H (d+c) := by
  obtain ⟨X,inst,H,hv,_,hc,hp⟩ := gap_family (c+1) (by omega)
  let _ := inst
  refine ⟨X,inst,H,_,hv,hc,fun good => ?_⟩
  have le := size_le good
  omega

end SampleCompression.SeedResearch.Exchange.Pentagon

-- SampleCompressionRateCount
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {A : Type} {S T : Finset A} {k u : ℕ}

lemma many_choices (hu : 1 ≤ u) {m : ℕ} (h : u*k ≤ m) : u^k ≤ m.choose k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => exact False.elim ((Nat.not_le_of_gt (Nat.mul_pos hu (Nat.succ_pos k))) h)
    | succ m =>
      have sm : u*k ≤ m := by rw [Nat.mul_succ] at h; omega
      apply le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (u^k)]
      exact Nat.mul_le_mul h (ih sm)

lemma extension_count (ht : T ⊆ S) (hk : T.card ≤ k)
    (hu : 1 ≤ u) (h : u*k ≤ S.card) :
    u^(k-T.card) ≤ ((S.powersetCard k).filter (T ⊆ ·)).card := by
  have sub : u*(k-T.card) ≤ (S \ T).card := by
    rw [Finset.card_sdiff_of_subset ht,Nat.mul_sub]
    have := Nat.mul_le_mul_right T.card hu
    rw [one_mul] at this
    omega
  have aux := many_choices hu sub
  rw [← Finset.card_powersetCard] at aux
  refine aux.trans (Finset.card_le_card_of_injOn (fun D => T ∪ D) ?_ ?_)
  · intro D hd
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hd
    have ds : Disjoint T D :=
      Finset.disjoint_left.mpr fun x hx dx => (Finset.mem_sdiff.mp (hs dx)).2 hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset ht (hs.trans Finset.sdiff_subset),
       by rw [Finset.card_union_of_disjoint ds,hc]; omega⟩, Finset.subset_union_left⟩
  · have back (D : Finset A) (hd : D ∈ (S \ T).powersetCard (k-T.card)) :
        (T ∪ D) \ T = D := by
      ext x
      have hx := (Finset.mem_powersetCard.mp hd).1
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun a => ⟨Or.inr a,(Finset.mem_sdiff.mp (hx a)).2⟩⟩
    intro D hd E he eq
    exact (back D hd).symm.trans ((congrArg (· \ T) eq).trans (back E he))

lemma pow_sum (S : Finset A) (p : ℝ) :
    ∑ T ∈ S.powerset, p^T.card = (1+p)^S.card := by
  simpa only [Finset.prod_const] using
    (Finset.prod_one_add (f := fun _ : A => p) S).symm

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateTail
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {A : Type} {S : Finset A} {k r : ℕ} {u : ℝ}

def discount (u : ℝ) := ((4*u)^2)⁻¹

lemma disc_nonneg (u : ℝ) : 0 ≤ discount u := by unfold discount; positivity

lemma disc_small (hu : 16 ≤ u) : discount u ≤ u⁻¹ := by
  have h : 0 < u := by linarith
  unfold discount
  exact (inv_le_inv₀ (by positivity) h).mpr (by nlinarith)

lemma growth (hu : 16 ≤ u) (hm : (S.card : ℝ) ≤ 2*u*k) :
    (1+(2*u)⁻¹)^S.card ≤ (4:ℝ)^k := by
  have h : 0 < u := by linarith
  have he : Real.exp 1 ≤ 4 := by
    have w := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le w).trans (by norm_num)
  calc
    _ ≤ (Real.exp (2*u)⁻¹)^S.card := by
      rw [add_comm]
      exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ ≤ (Real.exp 1)^k := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,mul_one,← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : 0 < 2*u)).mpr (by linarith)
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _

lemma short_mass (hu : 16 ≤ u) (hm : (S.card : ℝ) ≤ 2*u*k) (hk : 4*r+1 ≤ k)
    (w : Finset A → ℝ) (hw : ∀ T, w T ≤ 1)
    (hh : discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card*w T) :
    discount u^r / 2 ≤ ∑ T ∈ S.powerset with T.card ≤ k, discount u^T.card*w T := by
  have h : 0 < u := by linarith
  let a := (8*u)⁻¹
  let p := (2*u)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have ha1 : a ≤ 1 := by unfold a; rw [inv_le_one₀ (by positivity)]; linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have step (T : Finset A) :
      discount u^T.card*w T ≤ (if T.card ≤ k then discount u^T.card*w T else 0) +
        a^k*p^T.card := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    next e =>
      have rel : discount u = a*p := by unfold discount a p; rw [← mul_inv]; ring_nf
      rw [zero_add,rel,mul_pow]
      exact (mul_le_of_le_one_right (by positivity) (hw T)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha ha1 (by omega)) (by positivity))
  have bound : a^k*(1+p)^S.card ≤ discount u^r/2 := by
    have hu1 : 1 ≤ 2*u := by linarith
    have ha4 : a*4 = (2*u)⁻¹ := by unfold a; field_simp; ring
    calc
      _ ≤ a^k*4^k := mul_le_mul_of_nonneg_left (growth hu hm) (by positivity)
      _ = ((2*u)⁻¹)^k := by rw [← mul_pow,ha4]
      _ ≤ ((2*u)⁻¹)^(4*r+1) :=
        pow_le_pow_of_le_one (by positivity) ((inv_le_one₀ (by positivity)).2 hu1) hk
      _ ≤ _ := by
        rw [pow_succ,pow_mul,div_eq_mul_inv]
        apply mul_le_mul _ _ (by positivity) (pow_nonneg (disc_nonneg _) _)
        · apply pow_le_pow_left₀ (by positivity)
          rw [inv_pow,discount]
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
            (by have hg : 4*u ≤ (2*u)^2 := by nlinarith
                rw [show (2*u)^4 = ((2*u)^2)^2 by ring]
                exact pow_le_pow_left₀ (by positivity) hg 2)
        · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have mass := hh.trans (Finset.sum_le_sum (s := S.powerset) fun T _ => step T)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,pow_sum,← Finset.sum_filter] at mass
  linarith

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateExtend
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {A : Type} {S T : Finset A} {k u r : ℕ}

lemma sub_sum (w : Finset A → ℝ) :
    (∑ U ∈ S.powersetCard k, ∑ T ∈ U.powerset, w T) =
    ∑ T ∈ S.powerset, (((S.powersetCard k).filter (T ⊆ ·)).card:ℝ)*w T := by
  calc
    _ = ∑ U ∈ S.powersetCard k, ∑ T ∈ S.powerset, if T ⊆ U then w T else 0 := by
      apply Finset.sum_congr rfl
      intro U hU
      have su := (Finset.mem_powersetCard.mp hU).1
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨fun h => ⟨h.trans su,h⟩,And.right⟩
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun T _ => by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem extend (hu : 16 ≤ u) (hm : u*k ≤ S.card)
    (hs : S.card ≤ 2*u*k) (hk : 4*r+1 ≤ k)
    (w : Finset A → ℝ) (hn : ∀ T, 0 ≤ w T) (hw : ∀ T, w T ≤ 1)
    (hh : discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card*w T) :
    (u:ℝ)^k*(discount u^r/2) ≤
      ∑ U ∈ S.powersetCard k, ∑ T ∈ U.powerset, w T := by
  have hu' : (16:ℝ) ≤ u := by exact_mod_cast hu
  have hp : (0:ℝ) < u := by linarith
  have small := short_mass hu' (by exact_mod_cast hs : (S.card:ℝ) ≤ 2*(u:ℝ)*k) hk w hw hh
  refine (mul_le_mul_of_nonneg_left small (pow_nonneg hp.le k)).trans ?_
  rw [sub_sum,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun T : Finset A => T.card ≤ k) S.powerset) (fun T _ _ => mul_nonneg (by positivity) (hn T)))
  apply Finset.sum_le_sum
  intro T hT
  obtain ⟨ht,le⟩ := Finset.mem_filter.mp hT
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn T)
  calc
    _ ≤ (u:ℝ)^k * (u:ℝ)⁻¹^T.card :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (disc_nonneg u) (disc_small hu') _) (by positivity)
    _ = (u:ℝ)^(k-T.card) := by rw [inv_pow,← pow_sub₀ _ hp.ne' le]
    _ ≤ _ := by exact_mod_cast extension_count (Finset.mem_powerset.mp ht) le (by omega) hm

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateLaw
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

structure Law (X : Type) [Fintype X] where
  prob : (X → Bool) → ℝ
  nonneg : ∀ f, 0 ≤ prob f
  total : ∑ f, prob f = 1

def Law.hit (q : Law X) (S : Sample X) : ℝ :=
  ∑ f : X → Bool, if Fits f S then q.prob f else 0

lemma Law.hit_pos (q : Law X) (S : Sample X) : 0 ≤ q.hit S := by
  apply Finset.sum_nonneg
  intro f _
  split
  · exact q.nonneg f
  · exact le_rfl

lemma Law.hit_le (q : Law X) (S : Sample X) : q.hit S ≤ 1 := by
  apply le_trans _ q.total.le
  exact Finset.sum_le_sum fun f _ => by split; exact le_rfl; exact q.nonneg f

def Covered (H : Set (X → Bool)) (r : ℕ) :=
  ∀ u : ℕ, 16 ≤ u → ∃ q : Sample X → Law X, ∀ S, Realizable H S →
    discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card*(q T).hit S

variable {I : Type}

def blend (B : Finset I) (v : I → ℝ) (hn : ∀ i, 0 ≤ v i)
    (hl : ∑ i ∈ B, v i ≤ 1) (q : I → Law X) (base : Law X) : Law X where
  prob f := (∑ i ∈ B, v i*(q i).prob f) + (1-∑ i ∈ B, v i)*base.prob f
  nonneg f := add_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hn i) ((q i).nonneg f)))
    (mul_nonneg (sub_nonneg.mpr hl) (base.nonneg f))
  total := by
    rw [Finset.sum_add_distrib,Finset.sum_comm,← Finset.mul_sum]
    simp_rw [← Finset.mul_sum, Law.total, mul_one]
    ring

lemma blend_hit (B : Finset I) (v : I → ℝ) (hn : ∀ i, 0 ≤ v i)
    (hl : ∑ i ∈ B, v i ≤ 1) (q : I → Law X) (base : Law X) (S : Sample X) :
    ∑ i ∈ B, v i*(q i).hit S ≤ (blend B v hn hl q base).hit S := by
  unfold Law.hit
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro f _
  by_cases hf : Fits f S
  · simp only [ite_eq_left hf, blend]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl) (base.nonneg f))
  · simp [hf]

def pad (q : Sample X → Law X) (U : Sample X) : Law X :=
  blend U.powerset (fun _ => ((2:ℝ)^U.card)⁻¹) (fun _ => by positivity)
    (by simp [Finset.card_powerset]) q (q ∅)

lemma pad_hit (q : Sample X → Law X) (U S : Sample X) :
    ((2:ℝ)^U.card)⁻¹ * (∑ T ∈ U.powerset, (q T).hit S) ≤ (pad q U).hit S := by
  rw [Finset.mul_sum]
  unfold pad
  exact blend_hit _ _ _ _ _ _ _

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateMix
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {k r : ℕ}

def share (i : ℕ) := ((i:ℝ)+1)⁻¹-((i:ℝ)+2)⁻¹

lemma share_lo (i : ℕ) : (((i:ℝ)+2)^2)⁻¹ ≤ share i := by
  unfold share
  field_simp
  linarith

lemma share_pos (i : ℕ) : 0 ≤ share i := (show 0 ≤ (((i:ℝ)+2)^2)⁻¹ by positivity).trans
  (share_lo i)

lemma share_le (n : ℕ) : ∑ i ∈ Finset.range n, share i ≤ 1 := by
  have eq : ∑ i ∈ Finset.range n, share i = 1-((n:ℝ)+1)⁻¹ := by
    have e := Finset.sum_range_sub' (fun i : ℕ => ((i:ℝ)+1)⁻¹) n
    simpa only [share,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,inv_one, add_assoc,
    one_add_one_eq_two] using e
  rw [eq]
  exact sub_le_self _ (by positivity)

def mix (q : ℕ → Sample X → Law X) (U : Sample X) : Law X :=
  blend (Finset.range (Fintype.card (X × Bool)+1)) share share_pos (share_le _)
    (fun i => pad (q i) U) (q 0 U)

lemma mix_hit (q : ℕ → Sample X → Law X) (U S : Sample X) (hU : U.card = k) :
    (((S.card:ℝ)+2)^2)⁻¹ * (((2:ℝ)^k)⁻¹ *
      (∑ T ∈ U.powerset, (q S.card T).hit S)) ≤ (mix q U).hit S := by
  have mem : S.card ∈ Finset.range (Fintype.card (X × Bool)+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
  subst k
  apply le_trans (mul_le_mul (share_lo S.card) (pad_hit (q S.card) U S)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun T _ => Law.hit_pos _ _))
    (share_pos S.card))
  unfold mix
  refine le_trans ?_ (blend_hit _ _ _ _ _ _ _)
  exact Finset.single_le_sum (f := fun i => share i*(pad (q i) U).hit S)
    (fun i _ => mul_nonneg (share_pos i) (Law.hit_pos _ _)) mem

def score (q : Sample X → Law X) (S : Sample X) (k : ℕ) :=
  ∑ U ∈ S.powersetCard k, (q U).hit S

theorem many_hits (q : ℕ → Sample X → Law X) {u : ℕ} {S : Sample X}
    (hu : 16 ≤ u) (hm : u*k ≤ S.card) (hs : S.card ≤ 2*u*k)
    (hk : 4*r+1 ≤ k)
    (hh : discount u^r ≤ ∑ T ∈ S.powerset, discount u^T.card * (q S.card T).hit S) :
    (((S.card:ℝ)+2)^2)⁻¹ * (((2:ℝ)^k)⁻¹ * ((u:ℝ)^k*(discount u^r/2))) ≤
      score (mix q) S k := by
  have he := extend hu hm hs hk (fun T => (q S.card T).hit S)
    (fun _ => Law.hit_pos _ _) (fun _ => Law.hit_le _ _) hh
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹))
    (by positivity : 0 ≤ (((S.card:ℝ)+2)^2)⁻¹))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun U hU => mix_hit q U S (Finset.mem_powersetCard.mp hU).2

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateSelect
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {k : ℕ}
abbrev Table (X : Type) := Sample X → X → Bool

def miss (q : Sample X → Law X) (S : Sample X) (k : ℕ) (U : Sample X)
    (f : X → Bool) : ℝ :=
  if U ∈ S.powersetCard k ∧ Fits f S then 0 else (q U).prob f

lemma miss_pos (q : Sample X → Law X) (S : Sample X) (k : ℕ) (U : Sample X)
    (f : X → Bool) : 0 ≤ miss q S k U f := by
  unfold miss
  split
  · exact le_rfl
  · exact Law.nonneg _ _

lemma failure (q : Sample X → Law X) (S : Sample X) (k : ℕ) :
    (∑ d : Table X, ∏ U, miss q S k U (d U)) ≤ Real.exp (-score q S k) := by
  rw [← Fintype.prod_sum (κ := fun _ : Sample X => X → Bool) (miss q S k)]
  have outside (U : Sample X) (_ : U ∈ Finset.univ) (h : U ∉ S.powersetCard k) :
      (∑ f, miss q S k U f) = 1 := by simp [miss,h,Law.total]
  rw [← Finset.prod_subset (Finset.subset_univ _) outside,score,
    ← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun f _ => miss_pos _ _ _ i f)
  intro U hU
  have eq : (∑ f, miss q S k U f) + (q U).hit S = 1 := by
    unfold Law.hit
    rw [← Finset.sum_add_distrib,← (q U).total]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : Fits f S <;> simp [miss,hU,h]
  exact le_trans (by linarith : (∑ f, miss q S k U f) ≤ -(q U).hit S + 1)
    (Real.add_one_le_exp _)

theorem select_table (q : Sample X → Law X) (B : Finset (Sample X))
    (ok : ∑ S ∈ B, Real.exp (-score q S k) < 1) :
    ∃ d : Table X, ∀ S ∈ B, ∃ U ∈ S.powersetCard k, Fits (d U) S := by
  by_contra! hn
  have tot : (∑ d : Table X, ∏ U, (q U).prob (d U)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Sample X => X → Bool) (fun U => (q U).prob)]
    simp [Law.total]
  apply ok.not_ge
  rw [← tot]
  calc
    _ ≤ ∑ d : Table X, ∑ S ∈ B, ∏ U, miss q S k U (d U) := by
      apply Finset.sum_le_sum
      intro d _
      obtain ⟨S,hS,none⟩ := hn d
      refine le_trans ?_ (Finset.single_le_sum (f := fun S => ∏ U, miss q S k U (d U))
        (fun _ _ => Finset.prod_nonneg (fun _ _ => miss_pos _ _ _ _ _)) hS)
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro U _
      exact (ite_eq_right (show ¬ (U ∈ S.powersetCard k ∧ Fits (d U) S)
        from fun h => none U h.1 h.2)).symm
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun S _ => failure q S k

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateRound
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {k b : ℕ}

lemma volume {A : Type} (D : Finset A) {p : ℝ} (hp : 0 ≤ p) (hs : D.card*p ≤ 1/4) :
    ∑ S ∈ D.powerset, p^S.card < 2 := by
  rw [pow_sum]
  calc
    _ ≤ Real.exp p ^ D.card := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ Real.exp (1/4) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hs
    _ < 2 := lt_of_le_of_lt (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)) (by norm_num)

lemma tiny (hn : Fintype.card X ≤ 2^(2^b : ℕ)) :
    (Fintype.card (X × Bool) : ℝ) * Real.exp (-((2:ℝ)^(b+4))) ≤ 1/4 := by
  have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : (8:ℝ) * Fintype.card X ≤ Real.exp (2^(b+4)) := by
    calc
      _ ≤ (2:ℝ)^(2^b+3 : ℕ) := by
        rw [pow_add]
        have h : (Fintype.card X : ℝ) ≤ 2^(2^b : ℕ) := by exact_mod_cast hn
        linarith
      _ ≤ (Real.exp 1)^(2^b+3 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp,pow_add]
        push_cast
        have : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
        linarith
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    Fintype.card_prod,Fintype.card_bool]
  push_cast
  linarith

theorem round (q : Sample X → Law X) (B : Finset (Sample X))
    (hn : Fintype.card X ≤ 2^(2^b : ℕ))
    (ne : ∅ ∉ B) (big : ∀ S ∈ B, (S.card:ℝ)*2^(b+4) ≤ score q S k) :
    ∃ d : Table X, ∀ S ∈ B, ∃ U ∈ S.powersetCard k, Fits (d U) S := by
  let D := (Finset.univ : Finset (X × Bool))
  let p := Real.exp (-((2:ℝ)^(b+4)))
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hs : D.card*p ≤ 1/4 := by
    unfold D p
    rw [Finset.card_univ]
    exact tiny hn
  have le : insert ∅ B ⊆ D.powerset := fun T _ =>
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  have aux := lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg le
    (fun T _ _ => pow_nonneg hp T.card)) (volume D hp hs)
  rw [Finset.sum_insert ne,Finset.card_empty,pow_zero] at aux
  apply select_table q
  apply lt_of_le_of_lt _ (show ∑ T ∈ B, p^T.card < 1 by linarith)
  apply Finset.sum_le_sum
  intro S hS
  unfold p
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg]
  exact neg_le_neg (big S hS)

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateLift
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {k r b u m : ℕ}

lemma cube (hk : 10 ≤ k) : k^3 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      _ ≤ 2*n^3 := by
        have h1 : 3*n^2 ≤ n^3/2 := Nat.le_div_iff_mul_le (by decide) |>.2
          (by nlinarith [Nat.mul_le_mul_right (n^2) hn])
        have h2 : 3*n+1 ≤ 3*n^2 := by nlinarith
        rw [show (n+1)^3 = n^3+3*n^2+(3*n+1) by ring]
        omega
      _ ≤ _ := by rw [pow_succ]; exact (Nat.mul_le_mul_left 2 ih).trans_eq (mul_comm _ _)

lemma room (hu : 16 ≤ u) (hk : 6*r+b+10 ≤ k) (hm : m+2 ≤ 2*u*k) :
    m*2^(b+4) * (m+2)^2 * 2^k * 2 * (4*u)^(2*r) ≤ u^k := by
  have high : 2^(b+8+2*k) ≤ u^(k-(3+3*r)) := by
    calc
      _ ≤ 2^(4*(k-(3+3*r))) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 16^(k-(3+3*r)) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left hu _
  have scale : (4*u)^(2*r) ≤ u^(3*r) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (show (4*u)^2 ≤ u^3 by
      nlinarith [Nat.mul_le_mul_right (u^2) hu]) _
  calc
    _ ≤ (2*u*k)*2^(b+4) * (2*u*k)^2 * 2^k * 2 * u^(3*r) := by
      have h : m ≤ 2*u*k := by omega
      gcongr
    _ = 2^(b+8+k) * k^3 * u^(3+3*r) := by ring
    _ ≤ 2^(b+8+k) * 2^k * u^(3+3*r) := by
      have hw := cube (k := k) (by omega)
      gcongr
    _ = 2^(b+8+2*k) * u^(3+3*r) := by ring
    _ ≤ u^(k-(3+3*r))*u^(3+3*r) := Nat.mul_le_mul_right _ high
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]

lemma enough (hu : 16 ≤ u) (hk : 6*r+b+10 ≤ k) (hm : m+2 ≤ 2*u*k) :
    (m:ℝ)*2^(b+4) ≤ (((m:ℝ)+2)^2)⁻¹ *
      (((2:ℝ)^k)⁻¹ * ((u:ℝ)^k*(discount u^r/2))) := by
  have h : 0 < u := by omega
  have step : (m:ℝ)*2^(b+4)*((m:ℝ)+2)^2*2^k*2*(4*(u:ℝ))^(2*r) ≤ (u:ℝ)^k := by
    exact_mod_cast room hu hk hm
  unfold discount
  rw [inv_pow,← pow_mul]
  field_simp
  linarith

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateBound
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r b k : ℕ}

lemma scaled (h : Covered H r) (hk : 6*r+b+10 ≤ k) :
    ∃ q : Sample X → Law X, ∀ S, Realizable H S → 16*k < S.card →
       (S.card:ℝ)*2^(b+4) ≤ score q S k := by
  have pick (m : ℕ) := h (max 16 (m/k)) (le_max_left _ _)
  choose q ok using pick
  refine ⟨mix q,?_⟩
  intro S hs big
  let u := S.card/k
  have kp : 0 < k := by omega
  have hu : 16 ≤ u := (Nat.le_div_iff_mul_le kp).mpr big.le
  have hm : u*k ≤ S.card := Nat.div_mul_le_self _ _
  have hi : S.card+2 ≤ 2*u*k := by
    have h1 : S.card < (u+1)*k := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
    have h2 := Nat.mul_le_mul_right k hu
    rw [Nat.add_mul,one_mul] at h1
    rw [mul_assoc]
    omega
  have hh := ok S.card S hs
  rw [max_eq_right hu] at hh
  exact (enough hu hk hi).trans (many_hits q hu hm (by omega) (by omega) hh)

def patch (d : Table X) (T : Sample X) (x : X) : Bool :=
  if (x,true) ∈ T then true else if (x,false) ∈ T then false else d T x

omit [Fintype X] in
lemma patched {d : Table X} {S T : Sample X} (sub : T ⊆ S)
    (good : Fits (d T) S) : Fits (patch d T) S := by
  intro x y hy
  have agree (c : Bool) (hc : (x,c) ∈ T) : c = y :=
    (good _ _ (sub hc)).symm.trans (good _ _ hy)
  unfold patch
  split
  · exact agree _ (by assumption)
  split
  · exact agree _ (by assumption)
  exact good _ _ hy

omit [Fintype X] in
lemma verbatim (d : Table X) {S : Sample X} (hs : Realizable H S) :
    Fits (patch d S) S := by
  obtain ⟨g,_,hg⟩ := hs
  intro x b hb
  cases b with
  | true => simp [patch,hb]
  | false =>
    have ne : (x,true) ∉ S := fun h =>
      (show true ≠ false by decide) ((hg _ _ h).symm.trans (hg _ _ hb))
    simp [patch,hb,ne]

theorem one_shot (h : Covered H r) (hn : Fintype.card X ≤ 2^(2^b : ℕ))
    (hk : 6*r+b+10 ≤ k) : Compressible H (16*k) := by
  let B := Finset.univ.filter (fun S : Sample X => Realizable H S ∧ 16*k < S.card)
  obtain ⟨q,ok⟩ := scaled h hk
  obtain ⟨d,good⟩ := round q B hn (k := k) (by simp [B]) (by
    intro S hS
    obtain ⟨_,hs,card⟩ := Finset.mem_filter.mp hS
    exact ok S hs card)
  have pick (S : Sample X) (hs : Realizable H S) :
      ∃ T : Sample X, T ⊆ S ∧ T.card ≤ 16*k ∧ Fits (patch d T) S := by
    by_cases hc : S.card ≤ 16*k
    · exact ⟨S,Finset.Subset.refl _,hc,verbatim d hs⟩
    obtain ⟨T,ht,hit⟩ := good S (Finset.mem_filter.mpr
      ⟨Finset.mem_univ S,hs,lt_of_not_ge hc⟩)
    obtain ⟨sub,cd⟩ := Finset.mem_powersetCard.mp ht
    exact ⟨T,sub,by omega,patched sub hit⟩
  refine ⟨fun S => if e : Realizable H S then (pick S e).choose else ∅,patch d,?_⟩
  intro S hs
  simpa only [dite_eq_left hs] using (pick S hs).choose_spec

theorem size_bound (h : Covered H r) (hn : Fintype.card X ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(6*r+b+10)) := one_shot h hn le_rfl

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateProfile
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def simplex (J : Type) [Fintype J] := {p : J → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

lemma simplex_compact : IsCompact (simplex J) := by
  have eq : simplex J = (⋂ j, {p : J → ℝ | 0 ≤ p j}) ∩ {p | ∑ j, p j = 1} := by
    ext
    simp [simplex]
  have closed : IsClosed (simplex J) := by
    rw [eq]
    exact (isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : J → ℝ)) (b := fun _ => 1)) closed
  intro p hp
  refine ⟨hp.1,fun j => ?_⟩
  exact le_trans (Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)) hp.2.le

def lack (x : ℝ) := max 0 (-x)

lemma least_loss {Y : Type} [TopologicalSpace Y] {D : Set Y} (v : Y → I → ℝ)
    (con : ∀ i, Continuous (fun y => v y i))
    (compact : IsCompact D) (ne : D.Nonempty)
    (move : ∀ p ∈ D, ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ z : I → ℝ, 0 ≤ ∑ i, w i*z i ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
        ∃ q ∈ D, ∀ i, v q i = a*v p i + b*z i) :
    ∃ p ∈ D, ∀ i, 0 ≤ v p i := by
  let loss := fun y => ∑ i, lack (v y i)^2
  have hc : Continuous loss := by unfold loss lack; fun_prop
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn ne hc.continuousOn
  refine ⟨p,hp,fun j => ?_⟩
  by_contra! bad
  let w := fun i => lack (v p i)
  obtain ⟨z,hz,path⟩ := move p hp w (fun i => le_max_left _ _)
  let A := ∑ i, w i^2
  let B := ∑ i, z i^2
  have hA : 0 < A := by
    have hw : 0 < w j := lt_of_lt_of_le (neg_pos.mpr bad) (le_max_right _ _)
    exact lt_of_lt_of_le (pow_pos hw 2) (Finset.single_le_sum
      (f := fun i => w i^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  let a := B/(A+B)
  let b := A/(A+B)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨q,hq,line⟩ := path a b ha hb (by unfold a b; field_simp; ring)
  have term (i : I) :
      lack (v q i)^2 ≤ a^2*w i^2 + b^2*z i^2 - 2*a*b*(w i*z i) := by
    have eq : a^2*w i^2 + b^2*z i^2 - 2*a*b*(w i*z i) = (a*w i-b*z i)^2 := by ring
    rw [eq,line,lack]
    rcases le_total (-(a*v p i + b*z i)) 0 with h|h
    · rw [max_eq_left h,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_right h]
      apply pow_le_pow_left₀ h
      have h1 : -(v p i) ≤ w i := le_max_right _ _
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  have aux := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at aux
  have bound : A ≤ a^2*A+b^2*B := le_trans (hmin hq)
    (aux.trans (sub_le_self _ (mul_nonneg (by positivity) hz)))
  have ht : 0 < A+B := by positivity
  have eq : a^2*A+b^2*B = A*B/(A+B) := by unfold a b; field_simp; ring
  rw [eq] at bound
  nlinarith [(le_div_iff₀ ht).mp bound]

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateLimit
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem finite_game [Nonempty J] (P : I → J → ℝ) (c : ℝ)
    (wins : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ j, c * (∑ i, w i) ≤ ∑ i, w i * P i j) :
    ∃ p ∈ simplex J, ∀ i, c ≤ ∑ j, p j * P i j := by
  let v := fun (p : J → ℝ) i => (∑ j, p j * P i j) - c
  have ne : (simplex J).Nonempty := by
    let z := Classical.arbitrary J
    exact ⟨fun j => if j = z then 1 else 0,fun i => by by_cases h : i = z <;> simp [h],by simp⟩
  suffices ∃ p ∈ simplex J, ∀ i, 0 ≤ v p i by
    obtain ⟨p,hp,ok⟩ := this
    exact ⟨p,hp,fun i => sub_nonneg.mp (ok i)⟩
  apply least_loss v (fun i => by unfold v; fun_prop) simplex_compact ne
  intro p hp w hw
  obtain ⟨j,hj⟩ := wins w hw
  refine ⟨fun i => P i j - c,?_,?_⟩
  · simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_nonneg.mpr (by rw [mul_comm _ c]; exact hj)
  intro a b ha hb hab
  refine ⟨fun l => a*p l + if l = j then b else 0,⟨?_,?_⟩,?_⟩
  · intro l
    exact add_nonneg (mul_nonneg ha (hp.1 l)) (by split; exact hb; exact le_rfl)
  · simpa [Finset.sum_add_distrib,← Finset.mul_sum,hp.2] using hab
  · intro i
    unfold v
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,
      ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    linarith [congrArg (· * c) hab]

variable {X : Type} [Fintype X]
abbrev Cases (H : Set (X → Bool)) := {S : Sample X // Realizable H S}

def prize (z : ℝ) (S T : Sample X) (f : X → Bool) : ℝ :=
  if T ⊆ S ∧ Fits f S then z^T.card else 0

omit [Fintype X] in
lemma prize_nonneg {z : ℝ} (hz : 0 ≤ z) (S T : Sample X) (f : X → Bool) :
    0 ≤ prize z S T f := by unfold prize; split <;> positivity

def Wins (H : Set (X → Bool)) (z c : ℝ) :=
  ∀ w : Cases H → ℝ, (∀ i, 0 ≤ w i) → ∃ d : Table X,
    c * (∑ i, w i) ≤ ∑ i, w i * ∑ T, prize z i.val T (d T)

def point (f : X → Bool) : Law X where
  prob g := if g = f then 1 else 0
  nonneg g := by split <;> norm_num
  total := by simp

def marginal (p : Table X → ℝ) (hp : p ∈ simplex (Table X)) (T : Sample X) : Law X :=
  blend Finset.univ p hp.1 hp.2.le (fun d => point (d T)) (point (fun _ => false))

lemma marginal_hit (p : Table X → ℝ) (hp : p ∈ simplex (Table X)) (S T : Sample X) :
    ∑ d, p d * (if Fits (d T) S then 1 else 0) ≤ (marginal p hp T).hit S := by
  have eq (f : X → Bool) : (point f).hit S = if Fits f S then 1 else 0 := by
    unfold Law.hit
    rw [Finset.sum_eq_single f]
    · simp [point]
    · intro g _ h
      simp [point,h]
    · simp
  unfold marginal
  simpa only [eq] using blend_hit Finset.univ p hp.1 hp.2.le
    (fun d => point (d T)) (point (fun _ => false)) S

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateDual
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {c z : ℝ}

lemma prize_sum (d : Table X) (S : Sample X) :
    (∑ T, prize z S T (d T)) =
      ∑ T ∈ S.powerset, z^T.card * (if Fits (d T) S then 1 else 0) := by
  have eq : (∑ T ∈ S.powerset, prize z S T (d T)) = ∑ T, prize z S T (d T) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ h
    have e : ¬ T ⊆ S := fun h1 => h (Finset.mem_powerset.mpr h1)
    simp [prize,e]
  rw [← eq]
  apply Finset.sum_congr rfl
  intro T hT
  simp [prize,Finset.mem_powerset.mp hT]

theorem Wins.cover (h : Wins H z c) (hz : 0 ≤ z) :
    ∃ q : Sample X → Law X, ∀ S, Realizable H S →
      c ≤ ∑ T ∈ S.powerset, z^T.card * (q T).hit S := by
  obtain ⟨p,hp,win⟩ := finite_game
    (fun (i : Cases H) (d : Table X) => ∑ T, prize z i.val T (d T)) c h
  refine ⟨marginal p hp,fun S hS => ?_⟩
  apply (win ⟨S,hS⟩).trans
  change (∑ d, p d * ∑ T, prize z S T (d T)) ≤ _
  simp_rw [prize_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro T _
  apply le_trans _ (mul_le_mul_of_nonneg_left (marginal_hit p hp S T) (pow_nonneg hz _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => by rw [mul_left_comm]

theorem covered_of_wins {r : ℕ}
    (h : ∀ u : ℕ, 16 ≤ u → Wins H (discount u) (discount u^r)) : Covered H r :=
  fun u hu => (h u hu).cover (disc_nonneg u)

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateIteration
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} {n : ℕ}

def Copies (H : Set (X → Bool)) (n : ℕ) : Set (Fin n × X → Bool) :=
  {f | ∀ i, (fun x => f (i,x)) ∈ H}

variable [Fintype X]

def pack (A : Fin n → Sample X) : Sample (Fin n × X) :=
  Finset.univ.filter fun p => (p.1.2,p.2) ∈ A p.1.1

def cut (T : Sample (Fin n × X)) (i : Fin n) : Sample X :=
  Finset.univ.filter fun p => ((i,p.1),p.2) ∈ T

lemma recover (T : Sample (Fin n × X)) : pack (cut T) = T := by
  ext ⟨⟨i,x⟩,b⟩
  simp [pack,cut]

lemma size_pack (A : Fin n → Sample X) :
    (pack A).card = ∑ i, (A i).card := by
  have bypart (i : Fin n) :
      (A i).card = ∑ x : X, ∑ b : Bool, if (x,b) ∈ A i then 1 else 0 := by
    rw [← Fintype.sum_prod_type' (fun (x : X) (b : Bool) => if (x,b) ∈ A i then 1 else 0)]
    simp
  unfold pack
  rw [Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (bypart i).symm

lemma pack_real {H : Set (X → Bool)} (A : Fin n → Cases H) :
    Realizable (Copies H n) (pack fun i => (A i).val) := by
  have ok (i : Fin n) := (A i).property
  unfold Realizable at ok
  choose f hf fits using ok
  refine ⟨fun p => f p.1 p.2,hf,?_⟩
  rintro ⟨i,x⟩ b hb
  exact fits i x b (Finset.mem_filter.mp hb).2

def readout (d : Table (Fin n × X)) (U : Fin n → Sample X) (i : Fin n) (x : X) :=
  d (pack U) (i,x)

lemma reward_full {H : Set (X → Bool)} {a : ℕ} {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : Compressible (Copies H n) a) :
    ∃ d : Table (Fin n × X), ∀ A : Fin n → Cases H,
      z^a ≤ ∑ U : Fin n → Sample X, ∏ i,
        prize z (A i).val (U i) (readout d U i) := by
  obtain ⟨e,d,good⟩ := hc
  refine ⟨d,fun A => ?_⟩
  let S := pack (fun i => (A i).val)
  let U := cut (e S)
  have eq : pack U = e S := recover _
  obtain ⟨sub,small,hits⟩ := good S (pack_real A)
  apply le_trans _ (Finset.single_le_sum
    (f := fun V : Fin n → Sample X => ∏ i, prize z (A i).val (V i) (readout d V i))
    (fun _ _ => Finset.prod_nonneg fun _ _ => prize_nonneg hz _ _ _) (Finset.mem_univ U))
  calc
    _ ≤ z^(pack U).card := pow_le_pow_of_le_one hz hz1 (by rw [eq]; exact small)
    _ = _ := by
      rw [size_pack,← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      have us : U i ⊆ (A i).val := by
        rintro ⟨x,b⟩ hb
        exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mp hb).2)).2
      have ft : Fits (readout d U i) (A i).val := by
        intro x b hb
        unfold readout
        rw [eq]
        exact hits (i,x) b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
      exact (ite_eq_left (And.intro us ft)).symm

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateSingle
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {I J F : Type} [Fintype I] [Fintype J] [Fintype F] [Nonempty F] {n : ℕ}

lemma product_sum (v : J → ℝ) :
    (∑ j, v j)^n = ∑ U : Fin n → J, ∏ i, v (U i) := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin n => J) (fun _ j => v j))

theorem variable_bill (P : I → J → F → ℝ) (np : ∀ i j f, 0 ≤ P i j f)
    (w : I → ℝ) (nw : ∀ i, 0 ≤ w i)
    (d : (Fin n → J) → Fin n → F) (v : (Fin n → I) → ℝ)
    (ok : ∀ A : Fin n → I, v A ≤ ∑ U : Fin n → J, ∏ i, P (A i) (U i) (d U i)) :
    ∃ g : J → F, (∑ A : Fin n → I, (∏ i, w (A i))*v A) ≤ (∑ i, w i * ∑ j, P i j (g j))^n := by
  let bill := fun j f => ∑ i, w i*P i j f
  have pick (j : J) := Finset.exists_max_image Finset.univ (bill j) Finset.univ_nonempty
  choose g _ best using pick
  refine ⟨g,?_⟩
  have eq : (∑ i, w i * ∑ j, P i j (g j)) = ∑ j, bill j (g j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [eq,product_sum]
  calc
    _ ≤ ∑ A : Fin n → I, (∏ i, w (A i)) *
        ∑ U : Fin n → J, ∏ i, P (A i) (U i) (d U i) :=
      Finset.sum_le_sum fun A _ =>
        mul_le_mul_of_nonneg_left (ok A) (Finset.prod_nonneg fun _ _ => nw _)
    _ = ∑ U : Fin n → J, ∏ i, bill (U i) (d U i) := by
      simp_rw [Finset.mul_sum,← Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun U _ =>
        (Fintype.prod_sum (κ := fun _ : Fin n => I)
          (fun i a => w a*P a (U i) (d U i))).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro U _
      apply Finset.prod_le_prod₀
      · exact fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (nw a) (np _ _ _)
      · exact fun i _ => best (U i) (d U i) (Finset.mem_univ _)

theorem joint_bill (P : I → J → F → ℝ) (np : ∀ i j f, 0 ≤ P i j f)
    (w : I → ℝ) (nw : ∀ i, 0 ≤ w i)
    (d : (Fin n → J) → Fin n → F) (v : ℝ)
    (ok : ∀ A : Fin n → I, v ≤ ∑ U : Fin n → J, ∏ i, P (A i) (U i) (d U i)) :
    ∃ g : J → F, v*(∑ i, w i)^n ≤ (∑ i, w i * ∑ j, P i j (g j))^n := by
  rw [product_sum,mul_comm,Finset.sum_mul]
  exact variable_bill P np w nw d (fun _ => v) ok

end
end SampleCompression.SeedResearch.Rate

-- SampleCompressionRateSum
namespace SampleCompression.SeedResearch.Rate
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {r n b a : ℕ}

theorem weighted_lower {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hc : Compressible (Copies H n) a) (w : Cases H → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ d : Table X, z^a*(∑ i, w i)^n ≤
      (∑ i, w i * ∑ T, prize z i.val T (d T))^n := by
  obtain ⟨d,ok⟩ := reward_full hz hz1 hc
  exact joint_bill (fun i : Cases H => prize z i.val) (fun _ => prize_nonneg hz _)
    w hw (readout d) _ ok

theorem power_wins {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hn : 0 < n) (hc : Compressible (Copies H n) a) (small : a ≤ r*n) :
    Wins H z (z^r) := by
  intro w hw
  obtain ⟨d,good⟩ := weighted_lower hz hz1 hc w hw
  refine ⟨d,?_⟩
  have hs : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hp : (z^r * ∑ i, w i)^n ≤
      (∑ i, w i * ∑ T, prize z i.val T (d T))^n := by
    rw [mul_pow,← pow_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz hz1 small)
      (pow_nonneg hs _)) good
  by_contra! bad
  have non : 0 ≤ ∑ i, w i * ∑ T, prize z i.val T (d T) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i)
      (Finset.sum_nonneg fun T _ => prize_nonneg hz _ _ _)
  exact hp.not_gt (pow_lt_pow_left₀ bad non hn.ne')

theorem power_cover (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) : Covered H r := by
  apply covered_of_wins
  intro u hu
  have lo : (16:ℝ) ≤ u := by exact_mod_cast hu
  exact power_wins (disc_nonneg _) ((disc_small lo).trans
    ((inv_le_one₀ (by linarith : (0:ℝ) < u)).mpr (by linarith))) hn hc small

theorem from_power (hn : 0 < n) (hc : Compressible (Copies H n) a)
    (small : a ≤ r*n) (hX : Fintype.card X ≤ 2^(2^b : ℕ)) :
    Compressible H (16*(6*r+b+10)) := size_bound (power_cover hn hc small) hX

theorem from_power_linear {d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hc : Compressible (Copies H n) a) (small : a ≤ r*d*n)
    (hX : Fintype.card X ≤ 2^(2^(b*d) : ℕ)) :
    Compressible H ((16*(6*r+b+10))*d) := by
  apply SideInformation.compressible_mono (from_power hn hc small hX)
  nlinarith

end
end SampleCompression.SeedResearch.Rate

theorem Conjectures.SampleCompression.JointToSingle :
  (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  let joint (X : Type) (H : Set (X → Bool)) (n a : ℕ) : Prop :=
    comp (Fin n × X) {f | ∀ i, (fun x => f (i,x)) ∈ H} a
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (n a r b : ℕ),
    0 < n → joint X H n a → a ≤ r*n → Fintype.card X ≤ 2^(2^b : ℕ) →
      comp X H (16*(6*r+b+10))) := by
  intro real comp joint X inst H n a r b hn hc hsize hX
  exact SampleCompression.SeedResearch.Rate.from_power (H := H) (n := n) (a := a) (r := r) (b := b) hn hc hsize hX
