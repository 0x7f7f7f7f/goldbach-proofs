import Conjectures.SampleCompression.PentagonSeparation.Part6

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

open SampleCompression.SeedResearch.Exchange in
theorem Conjectures.SampleCompression.PentagonSeparation :
  (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  let row (i : Fin 10) (x : Fin 5) := Nat.testBit (![3,6,11,12,13,17,21,22,24,26] i : ℕ) x.val
  let H := Set.range row
  let ranked (X : Type) (G : Set (X → Bool)) (k : ℕ) : Prop :=
    let legal := fun T : Finset (X × Bool) => real X G T ∧ T.card = k
    ∃ s : Finset (X × Bool) → ℕ, ∀ T, legal T → ∀ x : X,
      ((∀ b, (x,b) ∉ T) ∧
        ∀ b, real X G (insert (x,b) T) ∧ ∀ p ∈ T, legal (insert (x,b) (T.erase p))) →
      ∃ b, ∃ p ∈ T, s T < s (insert (x,b) (T.erase p))
  exact vc (Fin 5) H 2 ∧ comp (Fin 5) H 2 ∧ ¬ comp (Fin 5) H 1 ∧
    (¬ ranked (Fin 5) H 2) ∧ ranked (Fin 5) H 3) := by
  refine ⟨Pentagon.vc, Pentagon.two, Pentagon.not_one, ?_, ?_⟩
  · intro h
    have ht : ∃ s, Priority Pentagon.pent (layer Pentagon.pent 2) s := by
      simpa only [Priority, Move, mem_layer, Legal, Fresh, swapIn, SampleCompression.Realizable, SampleCompression.Fits, Pentagon.pent, Pentagon.row] using! h
    have le := (size_iff (H := Pentagon.pent) (k := 2)).mpr ht
    rw [Pentagon.exact_priority] at le
    exact (by decide : ¬ 3 ≤ 2) le
  · have ht := (size_iff (H := Pentagon.pent) (k := 3)).mp (le_of_eq Pentagon.exact_priority)
    simpa only [Priority, Move, mem_layer, Legal, Fresh, swapIn, SampleCompression.Realizable, SampleCompression.Fits, Pentagon.pent, Pentagon.row] using! ht
