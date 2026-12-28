import Mathlib
import Conjectures.Cuts.Refute40ccefdc924ed5cb5cd685e6

-- Line construction and obstruction by bangbangcow, Goldbach sub_8c4652f45d197a2d3d122d3ed2be26e2.
namespace PWDirectLineTable

def readPair : Fin 5 → Fin 5 → Bool → Bool → Fin 5 → Bool
  | 0, 1, true, false => ![true, false, false, true, true]
  | 0, 1, false, true => ![false, true, true, false, true]
  | 0, 1, true, true => ![true, true, false, true, false]
  | 0, 2, true, false => ![true, false, false, false, false]
  | 0, 2, false, true => ![false, false, true, true, true]
  | 0, 2, true, true => ![true, true, true, true, true]
  | 0, 3, true, false => ![true, false, true, false, true]
  | 0, 3, false, true => ![false, false, true, true, false]
  | 0, 3, true, true => ![true, false, false, true, true]
  | 0, 4, true, false => ![true, true, true, true, false]
  | 0, 4, false, true => ![false, false, true, true, true]
  | 0, 4, true, true => ![true, false, false, true, true]
  | 1, 2, true, false => ![false, true, false, false, false]
  | 1, 2, false, true => ![false, false, true, true, true]
  | 1, 2, true, true => ![true, true, true, true, false]
  | 1, 3, true, false => ![true, true, true, false, true]
  | 1, 3, false, true => ![false, false, true, true, true]
  | 1, 3, true, true => ![true, true, false, true, false]
  | 1, 4, true, false => ![false, true, false, false, false]
  | 1, 4, false, true => ![false, false, true, true, true]
  | 1, 4, true, true => ![true, true, true, false, true]
  | 2, 3, true, false => ![false, true, true, false, true]
  | 2, 3, false, true => ![true, false, false, true, true]
  | 2, 3, true, true => ![false, false, true, true, true]
  | 2, 4, true, false => ![false, false, true, true, false]
  | 2, 4, false, true => ![true, false, false, false, true]
  | 2, 4, true, true => ![false, false, true, true, true]
  | 3, 4, true, false => ![true, false, false, true, false]
  | 3, 4, false, true => ![false, false, false, false, true]
  | 3, 4, true, true => ![false, false, true, true, true]
  | _, _, _, _ => fun _ => false

def Block (x : Fin 10) (m : Fin 5 → Bool) : Prop :=
  (∃ i, m i = true ∧ karow x i = true) →
  (∃ i j, m i = true ∧ m j = true ∧ i ≠ j) →
  ∃ i j, i < j ∧ m i = true ∧ m j = true ∧
    (karow x i = true ∨ karow x j = true) ∧
    ∀ k, m k = true → readPair i j (karow x i) (karow x j) k = karow x k

instance (x : Fin 10) (m : Fin 5 → Bool) : Decidable (Block x m) := by
  unfold Block
  infer_instance

set_option maxHeartbeats 5000000 in
lemma checkBlock : ∀ x : Fin 10, ∀ a b c d e : Bool, Block x ![a,b,c,d,e] := by
  decide +kernel

lemma block (x : Fin 10) (m : Fin 5 → Bool) : Block x m := by
  have eq : m = ![m 0,m 1,m 2,m 3,m 4] := by funext i; fin_cases i <;> rfl
  rw [eq]
  apply checkBlock


open scoped Classical
open Finset
abbrev Ln (ι : Type) := Combinatorics.Line (Fin 10) ι
abbrev X (ι : Type) := Ln ι × Fin 5
abbrev Entry (ι : Type) := X ι × Bool
variable {ι : Type}

def Fits (f : X ι → Bool) (S : Finset (Entry ι)) : Prop :=
  ∀ x b, (x,b) ∈ S → f x = b

def Pairs (H : Set (X ι → Bool)) : Prop :=
  ∃ g : Finset (Entry ι) → X ι → Bool, ∀ S : Finset (Entry ι),
    (∃ h ∈ H, Fits h S) → 2 ≤ S.card → ∃ T ∈ S.powersetCard 2, Fits (g T) S

def read (p q : Entry ι) (x : X ι) : Prop :=
  (p.1.1 = q.1.1 ∧ p.1.2 < q.1.2 ∧ (p.2 = true ∨ q.2 = true) ∧
    x.1 = p.1.1 ∧ readPair p.1.2 q.1.2 p.2 q.2 x.2 = true) ∨
  (p.1.1 ≠ q.1.1 ∧ p.2 = true ∧
    ((q.2 = false ∧ x = p.1) ∨ (q.2 = true ∧
      ∃ w : ι → Fin 10, hjRow karow w p.1 = true ∧ hjRow karow w q.1 = true ∧
        hjRow karow w x = true)))

noncomputable def decoder (T : Finset (Entry ι)) (x : X ι) : Bool :=
  decide (∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ read p q x)

lemma usePair {S : Finset (Entry ι)} {p q : Entry ι} (hp : p ∈ S) (hq : q ∈ S)
    (ne : p ≠ q) (h : ∀ x b, (x,b) ∈ S → (read p q x ∨ read q p x ↔ b = true)) :
    ∃ T ∈ S.powersetCard 2, Fits (decoder T) S := by
  refine ⟨{p,q}, mem_powersetCard.mpr ⟨?_,card_pair ne⟩,?_⟩
  · intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  intro x b hx
  apply Bool.eq_iff_iff.mpr
  rw [← h x b hx]
  simp [decoder, ne, ne.symm]

lemma onLine {w : ι → Fin 10} {l : Ln ι} {i : Fin 5}
    (h : hjRow karow w (l,i) = true) : ∃ a, l a = w := by
  simp only [hjRow, decide_eq_true_eq] at h
  obtain ⟨a,e,_⟩ := h
  exact ⟨a,e⟩

lemma uniqueWord {w u : ι → Fin 10} {l m : Ln ι} {i j : Fin 5} (ne : l ≠ m)
    (p : hjRow karow w (l,i) = true) (q : hjRow karow w (m,j) = true)
    (r : hjRow karow u (l,i) = true) (s : hjRow karow u (m,j) = true) : u = w := by
  obtain ⟨a,rfl⟩ := onLine p
  obtain ⟨b,hb⟩ := onLine q
  obtain ⟨c,rfl⟩ := onLine r
  obtain ⟨d,hd⟩ := onLine s
  by_contra h
  exact ne (hjUnique l m hd.symm hb.symm h)

theorem linePairs (ι : Type) :
    Pairs (Set.range (hjRow (ι := ι) karow)) := by
  refine ⟨decoder, ?_⟩
  rintro S ⟨_,⟨w,rfl⟩,fit⟩ big
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp big
  by_cases pos : ∃ x, (x,true) ∈ S
  · obtain ⟨⟨l,i⟩,hi⟩ := pos
    have wi := fit _ _ hi
    by_cases cross : ∃ m j, ((m,j),true) ∈ S ∧ l ≠ m
    · obtain ⟨m,j,hj,ne⟩ := cross
      have wj := fit _ _ hj
      apply usePair hi hj (by simp [ne])
      intro x b hx
      rw [← fit x b hx]
      simp only [read, ne, ne.symm, false_and,
        false_or, true_and, Bool.true_eq_false]
      constructor
      · rintro (⟨_,u,a,b',c⟩|⟨_,u,b',a,c⟩) <;>
          rwa [uniqueWord ne wi wj a b'] at c
      · exact fun ok => Or.inl ⟨ne,w,wi,wj,ok⟩
    have off : ∀ m j b, ((m,j),b) ∈ S → l ≠ m → b = false := by
      rintro m j b h nm
      exact Bool.eq_false_iff.mpr (fun e => cross ⟨m,j,e ▸ h,nm⟩)
    obtain ⟨a,rfl⟩ := onLine wi
    have localFit : ∀ j b, ((l,j),b) ∈ S → karow a j = b := by
      intro j b h
      rw [← fit _ _ h, hjOn]
    let mask (j : Fin 5) := decide (((l,j),karow a j) ∈ S)
    have ht : karow a i = true := localFit _ _ hi
    have mi : mask i = true := by simp [mask,ht,hi]
    by_cases two : ∃ j, mask j = true ∧ i ≠ j
    · obtain ⟨k,mk,hik⟩ := two
      obtain ⟨u,v,lt,mu,mv,posi,ok⟩ :=
        block a mask ⟨i,mi,ht⟩ ⟨i,k,mi,mk,hik⟩
      apply usePair (of_decide_eq_true (show decide (((l,u),karow a u) ∈ S) = true from mu))
        (of_decide_eq_true (show decide (((l,v),karow a v) ∈ S) = true from mv))
        (by simp [lt.ne])
      rintro ⟨m,j⟩ b h
      by_cases e : l = m
      · subst m
        obtain rfl := localFit j b h
        have mj : mask j = true := by simp [mask,h]
        simp [read,lt,not_lt_of_ge lt.le,posi,ok j mj]
      · simp [read,Ne.symm e,off m j b h e]
    have other : ∃ r ∈ S, r ≠ ((l,i),true) := by
      by_cases e : p = ((l,i),true)
      · exact ⟨q,hq,e ▸ hne.symm⟩
      · exact ⟨p,hp,e⟩
    obtain ⟨⟨⟨m,j⟩,b⟩,hj,ne⟩ := other
    have lone : ∀ j b, ((l,j),b) ∈ S → j = i ∧ b = true := by
      intro k c h
      have f := localFit k c h
      have e : i = k := by
        by_contra ne'
        exact two ⟨k,by simp [mask,f,h],ne'⟩
      subst k
      exact ⟨rfl,f.symm.trans ht⟩
    have dif : l ≠ m := by
      rintro rfl
      obtain ⟨rfl,rfl⟩ := lone j b hj
      exact ne rfl
    obtain rfl := off m j b hj dif
    apply usePair hi hj ne.symm
    rintro ⟨n,k⟩ c h
    by_cases e : l = n
    · subst n
      obtain ⟨rfl,rfl⟩ := lone k c h
      simp [read,dif,dif.symm]
    · simp [read,dif,dif.symm,Ne.symm e,off n k c h e]
  · have neg : ∀ r ∈ S, r.2 = false := by
      rintro ⟨x,b⟩ h
      exact Bool.eq_false_iff.mpr (fun e => pos ⟨x,show (x,true) ∈ S from e ▸ h⟩)
    apply usePair hp hq hne
    intro x b hx
    have hb : b = false := neg (x,b) hx
    simp [read,neg p hp,neg q hq,hb]

end PWDirectLineTable

theorem Conjectures.SampleCompression.LineLiftPairDecoder : (by
  classical
  let Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ S → f x = b
  let Pairs (X : Type) (H : Set (X → Bool)) :=
    ∃ g : Finset (X × Bool) → X → Bool, ∀ S : Finset (X × Bool),
      (∃ h ∈ H, Fits h S) → 2 ≤ S.card → ∃ T ∈ S.powersetCard 2, Fits (g T) S
  let K : Fin 10 → Fin 5 → Bool :=
    ![![false, false, false, false, false],
      ![true, false, false, true, true],
      ![true, true, true, true, false],
      ![false, false, true, true, true],
      ![true, false, false, false, true],
      ![false, true, true, false, true],
      ![false, false, true, true, false],
      ![false, true, false, false, false],
      ![true, true, true, false, true],
      ![true, true, false, true, false]]
  let row {A ι : Type} (K : A → Fin 5 → Bool) (w : ι → A)
      (p : Combinatorics.Line A ι × Fin 5) : Bool := by
    classical
    exact decide (∃ x, p.1 x = w ∧ K x p.2 = true)
  exact ∀ ι : Type, Pairs (Combinatorics.Line (Fin 10) ι × Fin 5)
    (Set.range (row (ι := ι) K))) := by
  exact PWDirectLineTable.linePairs
