import Mathlib

namespace AffFour
open Finset
abbrev X := Fin 16
abbrev I := Fin 20

def bits : I → ℕ := ![4369,8738,17476,34952,33825,18450,8580,4680,10305,5250,33300,16680,17025,33090,6180,9240,15,240,3840,61440]
def f (i : I) (x : X) := (bits i).testBit x.val
def W (i j : I) := univ.filter (fun x => f i x = true ∧ f j x = false)
def both (i j : I) := univ.filter (fun x => f i x = true ∧ f j x = true)
set_option maxHeartbeats 5000000 in
theorem rows : ∀ i j : I, i ≠ j → 2 < (W i j).card ∧ (both i j).card ≤ 1 := by
  decide +kernel
set_option maxHeartbeats 5000000 in
theorem sep : ∀ i : I, ∀ x y : X, f i x = true → x ≠ y →
    ∃ j : I, j ≠ i ∧ f j x = true ∧ f j y = false := by
  decide +kernel

theorem vc : ∀ D : Finset X, (∀ g : X → Bool, ∃ h ∈ Set.range f, ∀ x ∈ D, h x = g x) → D.card ≤ 2 := by
  intro D sh
  by_contra! l
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp l
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := sh (fun _ => true)
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := sh (fun u => decide (u ≠ z))
  have diff : i ≠ j := by
    rintro rfl
    have := hj z hz
    simp [hi z hz] at this
  exact xy (card_le_one.mp (rows i j diff).2 x
    (mem_filter.mpr ⟨mem_univ _,hi x hx,(hj x hx).trans (decide_eq_true xz)⟩)
    y (mem_filter.mpr ⟨mem_univ _,hi y hy,(hj y hy).trans (decide_eq_true yz)⟩))

def tag (x : X) := (x,false)
theorem inj : Function.Injective tag := fun _ _ h => congrArg Prod.fst h
def S (i : I) := (univ.filter fun x => f i x = false).image tag
theorem neg (i : I) (x : X) (b : Bool) (h : (x,b) ∈ S i) : f i x = b ∧ b = false := by
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  simp [tag] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨(mem_filter.mp hy).2,rfl⟩

end AffFour
open AffFour Finset
set_option maxHeartbeats 1800000 in
theorem Conjectures.Cuts.Refute9ac49f322255a08aef1c3b9b : ¬ (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let star {X : Type} (G : Set (X → Bool)) (K W : Finset (X × Bool)) : Prop :=
    ∀ p ∈ W, ∃ h ∈ G, fits h K ∧ (∀ q ∈ W, q ≠ p → h q.1 = q.2) ∧ h p.1 ≠ p.2
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  let works {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool)
      (S K : Finset (X × Bool)) (r : ℕ) : Prop :=
    ∀ W ⊆ S, star G K W → r < W.card → ∃ p ∈ W, L K p.1 = p.2
  let anchors (X : Type) (G : Set (X → Bool)) (r : ℕ) : Prop :=
    ∃ L : Finset (X × Bool) → X → Bool, consistent G L ∧
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ 1 ∧ works G L S K r
  exact ∀ (X : Type), Finite X → ∀ G : Set (X → Bool), vc X G 2 → anchors X G 2) := by
  classical
  intro claim
  obtain ⟨L,cons,works⟩ := claim X inferInstance (Set.range f) vc
  let M := insert (∅ : Finset (X × Bool)) (univ.image (fun x : X => ({tag x} : Finset (X × Bool))))
  have all (i : I) : ∃ K ∈ M, L K = f i := by
    obtain ⟨K,sub,sz,ok⟩ := works (S i) ⟨_,⟨i,rfl⟩,fun x b h => (neg i x b h).1⟩
    have form : K = ∅ ∨ ∃ y : X, K = {tag y} := by
      rcases Nat.eq_zero_or_pos K.card with h|h
      · exact Or.inl (card_eq_zero.mp h)
      obtain ⟨⟨x,b⟩,rfl⟩ := card_eq_one.mp (by omega : K.card = 1)
      have be := (neg i x b (sub (mem_singleton_self _))).2
      subst b;exact Or.inr ⟨x,rfl⟩
    refine ⟨K,?_,?_⟩
    · rcases form with e|⟨x,e⟩
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,e.symm⟩)
    obtain ⟨⟨j,ej⟩,fit⟩ := cons K ⟨_,⟨i,rfl⟩,fun x b h => (neg i x b (sub h)).1⟩
    rw [← ej] at fit ⊢
    by_cases h : j = i
    · rw [h]
    have cover : (W j i).image tag ⊆ S i := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2.2⟩,rfl⟩
    have big : 2 < ((W j i).image tag).card := by
      rw [card_image_of_injective _ inj]
      exact (rows j i h).1
    have star : ∀ p ∈ (W j i).image tag, ∃ g ∈ Set.range f,
        (∀ x b, (x,b) ∈ K → g x = b) ∧
        (∀ t ∈ (W j i).image tag, t ≠ p → g t.1 = t.2) ∧ g p.1 ≠ p.2 := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      have fx := (mem_filter.mp hx).2.1
      obtain ⟨k,ne,yes,kfit⟩ : ∃ k, k ≠ j ∧ f k x = true ∧ ∀ z b, (z,b) ∈ K → f k z = b := by
        rcases form with e|⟨y,e⟩
        · obtain ⟨y,ny⟩ := exists_ne x
          obtain ⟨k,kj,ky,_⟩ := sep j x y fx ny.symm
          exact ⟨k,kj,ky,by simp [e]⟩
        have f0 := fit y false (by rw [e];exact mem_singleton_self _)
        have xy : x ≠ y := by rintro rfl; simp [fx] at f0
        obtain ⟨k,kj,ky,no⟩ := sep j x y fx xy
        exact ⟨k,kj,ky,by simp [e,tag,no]⟩
      refine ⟨_,⟨k,rfl⟩,kfit,?_,by simp [tag,yes]⟩
      intro t ht nt
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      change f k y = false
      by_contra! e
      have fy : f k y = true := by simpa using e
      exact nt (congrArg tag (card_le_one.mp (rows k j ne).2 y
        (mem_filter.mpr ⟨mem_univ _,fy,(mem_filter.mp hy).2.1⟩) x
        (mem_filter.mpr ⟨mem_univ _,yes,fx⟩)))
    obtain ⟨p,hp,eq⟩ := ok _ cover star big
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    simp [tag,← ej,(mem_filter.mp hx).2.1] at eq
  have card : (Set.range f).ncard = 20 := by
    have hi : Function.Injective f := by
      intro i j eq
      by_contra ne
      have t := (rows i j ne).1
      simp [W,eq] at t
    rw [Set.ncard_range_of_injective hi];simp [I]
  have sub : Set.range f ⊆ (↑(M.image L) : Set (X → Bool)) := by
    rintro _ ⟨i,rfl⟩
    exact mem_image.mpr (all i)
  have le := Set.ncard_le_ncard sub
  rw [card,Set.ncard_coe_finset] at le
  have a : M.card ≤ 17 := by
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right (card_image_le.trans (by simp [X])) _
  exact (by omega : ¬ 20 ≤ M.card) (le.trans card_image_le)
