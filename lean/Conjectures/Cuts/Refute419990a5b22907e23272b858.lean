import Mathlib
import Conjectures.Cuts.Refutebe54911b87705728f12c17a9

-- Based on zcxiaobao, Goldbach sub_e6fde9e7f1f5720e1825e6d87b037a40.

namespace SCWitnessBarrier

open Finset
open scoped Classical
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Row (X : Type) := X → Bool
abbrev Learner (X : Type) := Sample X → Row X

def VC (X : Type) (H : Set (Row X)) (d : ℕ) : Prop :=
  ∀ D : Finset X, (∀ f : Row X, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d

variable {X : Type} {H : Set (Row X)} {S K B : Sample X}

def Hits (h : Row X) (p : X × Bool) : Prop := h p.1 = p.2

def Fits (h : Row X) (D : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ D → h x = b

def Realized (G : Set (Row X)) (D : Sample X) : Prop :=
  ∃ h ∈ G, Fits h D

def Consistent (G : Set (Row X)) (L : Learner X) : Prop :=
  ∀ U, Realized G U → L U ∈ G ∧ Fits (L U) U

def Private (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ p ∈ D, ∃ h ∈ G, Fits h A ∧ (∀ q ∈ D, q ≠ p → Hits h q) ∧ ¬ Hits h p

def Forces (G : Set (Row X)) (A D : Sample X) : Prop :=
  ∀ h ∈ G, Fits h A → Fits h D

def score (L : Learner X) (A : Sample X) (w : Sample X → ℝ) (p : X × Bool) :=
  ∑ U ∈ A.powerset, if L U p.1 = p.2 then w U else 0

def Law (A : Sample X) (w : Sample X → ℝ) : Prop :=
  (∀ U ∈ A.powerset, 0 ≤ w U) ∧ (∑ U ∈ A.powerset, w U) = 1

def StarTest (G : Set (Row X)) (L : Learner X) (A D : Sample X)
    (w : Sample X → ℝ) (r : ℕ) : Prop :=
  ∀ W ⊆ D, Private G A W → r < W.card →
    ∃ p ∈ W, (3:ℝ)/4 ≤ score L A w p

end SCWitnessBarrier

namespace SCWitnessBarrier
open Seed Finset
open scoped Classical

theorem large_vertex_set {r n : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (hr : 0 < r) (P : Tuple r V → V) (esc : escape n P) :
    n < Fintype.card V := by
  by_contra! le
  let f : V → Tuple r V := fun v _ => v
  let A := (univ : Finset V).image f
  have nA : A.Nonempty := univ_nonempty.image f
  have b : A.card ≤ n := card_image_le.trans (by simpa using le)
  obtain ⟨x,_,hx⟩ := esc A nA b
  exact hx (f (P x)) (mem_image_of_mem f (mem_univ _)) ⟨0,hr⟩ rfl

lemma realize_tuple {V : Type} {r : ℕ} (D : Finset V) (v : V) (hv : v ∈ D)
    (small : D.card ≤ r) :
    ∃ x : Tuple r V, ∀ u, sees u x = true ↔ u ∈ D := by
  let f : Tuple r V := fun i =>
    if h : i.val < D.card then (D.equivFin.symm ⟨i.val,h⟩).val else v
  refine ⟨f,?_⟩
  intro u
  simp only [sees,decide_eq_true_eq]
  constructor
  · rintro ⟨i,rfl⟩
    dsimp only [f]
    split
    · exact Subtype.property _
    · exact hv
  · intro hu
    let j := D.equivFin ⟨u,hu⟩
    refine ⟨⟨j.val,lt_of_lt_of_le j.isLt small⟩,?_⟩
    dsimp only [f]
    rw [dite_eq_left j.isLt]
    change (D.equivFin.symm (D.equivFin ⟨u,hu⟩)).val = u
    rw [Equiv.symm_apply_apply]

theorem forced_bad_star (a b : ℕ) :
    ∃ (X : Type) (_ : Finite X) (G : Set (Row X)) (d : ℕ), 0 < d ∧ VC X G d ∧
      ∃ L : Learner X, Consistent G L ∧ ∃ S, Realized G S ∧
        ∀ K ⊆ S, K.card ≤ a*d →
          ∃ W ⊆ S, Private G K W ∧ b*d < W.card ∧
            ∀ p ∈ W, ∀ T ∈ K.powerset, ¬ Hits (L T) p := by
  obtain ⟨d,r,hd,hroom,rd⟩ := Seed.params (a+1)
  rw [Nat.add_mul,one_mul] at hroom
  let n := a*d+1 + a*d*r + b*d
  obtain ⟨V,fin,ne,P,esc⟩ := Seed.graph r n
  let : Fintype V := fin
  let : Nonempty V := ne
  have many := large_vertex_set (by omega : 0 < r) P esc
  obtain ⟨L,v,consistent,short⟩ := Seed.learner P esc
  let S : Sample (Tuple r V) := univ.image (fun x => (x,false))
  have neg {x : Tuple r V} {l : Bool} (h : (x,l) ∈ S) : l = false := by
    obtain ⟨y,_,eq⟩ := mem_image.mp h
    exact (congrArg Prod.snd eq).symm
  refine ⟨Tuple r V,inferInstance,cls r V,d,hd,Seed.vcBound V rd,L,consistent,
    S,⟨fun _ => false,Or.inl rfl,fun _ _ h => (neg h).symm⟩,?_⟩
  intro K ks size
  let U := insert v ((K.image Prod.fst).image P)
  have uv : v ∈ U := mem_insert_self _ _
  have us : U.card ≤ a*d+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ
      (card_image_le.trans (card_image_le.trans size)))
  let coords := (K ×ˢ (univ : Finset (Fin r))).image (fun p => p.1.1 p.2)
  have cs : coords.card ≤ a*d*r := by
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ size
  let F := (univ : Finset V) \ (U ∪ coords)
  have free : b*d < F.card := by
    dsimp only [F]
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have u := card_union_le U coords
    unfold n at many
    omega
  have fresh (j : V) (hj : j ∈ F) : j ∉ U ∧ j ∉ coords := by
    have h := (mem_sdiff.mp hj).2
    exact ⟨fun a' => h (mem_union_left _ a'),fun a' => h (mem_union_right _ a')⟩
  have room (j : V) : (insert j U).card ≤ r :=
    (card_insert_le _ _).trans (by omega)
  choose x spec using fun j : V =>
    realize_tuple (insert j U) v (mem_insert_of_mem uv) (room j)
  let tag : V → Tuple r V × Bool := fun j => (x j, false)
  have sep (i j : V) (hi : i ∈ F) : sees i (x j) = true ↔ i = j := by
    rw [spec j i,mem_insert]
    exact or_iff_left (fresh i hi).1
  have inject : Set.InjOn tag (↑F : Set V) := by
    intro i hi j _ eq
    apply (sep i j hi).mp
    have e : x i = x j := congrArg Prod.fst eq
    rw [← e]
    exact (sep i i hi).mpr rfl
  refine ⟨F.image tag,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem (fun y : Tuple r V => (y,false)) (mem_univ (x j))
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine ⟨sees i, Or.inr ⟨i,rfl⟩,?_,?_,?_⟩
    · intro y l hy
      rw [neg (ks hy)]
      by_contra bad
      have pos : sees i y = true := by cases e : sees i y with
        | false => exact (bad e).elim
        | true => rfl
      obtain ⟨k,hk⟩ := of_decide_eq_true pos
      apply (fresh i hi).2
      exact mem_image.mpr ⟨((y,l),k),mem_product.mpr ⟨hy,mem_univ _⟩,hk⟩
    · intro q hq neq
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      change sees i (x j) = false
      have ht : sees i (x j) ≠ true :=
        fun hh => neq (congrArg tag ((sep i j hi).mp hh).symm)
      cases heq : sees i (x j) with
      | false => rfl
      | true => exact (ht heq).elim
    · change ¬ sees i (x i) = false
      rw [(sep i i hi).mpr rfl]
      decide
  · rwa [card_image_of_injOn inject]
  · intro p hp T ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    have sub := mem_powerset.mp ht
    have bd : T.card ≤ n := (card_le_card sub).trans (size.trans (by unfold n; omega))
    obtain ⟨u,hu,eq⟩ := short T bd (fun _ _ h => neg (ks (sub h)))
    have hitU : u ∈ U := by
      rcases hu with rfl|hu
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (image_mono P (image_mono Prod.fst sub) hu)
    change ¬ L T (x j) = false
    rw [eq,(spec j u).mpr (mem_insert_of_mem hitU)]
    decide

def EveryLearnerGoal : Prop :=
  ∃ a b : ℕ, ∀ (Y : Type), Finite Y → ∀ (G : Set (Row Y)) (d : ℕ),
    0 < d → VC Y G d →
    ∀ L : Learner Y, Consistent G L →
      ∀ D, Realized G D → ∃ A ⊆ D, A.card ≤ a*d ∧
        ∃ w, Law A w ∧ StarTest G L A D w (b*d)

theorem not_every_learner : ¬ EveryLearnerGoal := by
  rintro ⟨a,b,claim⟩
  obtain ⟨Y,fy,G,d,hd,hvc,L,ok,S,hs,fail⟩ := forced_bad_star a b
  obtain ⟨K,ks,size,w,_,test⟩ := claim Y fy G d hd hvc L ok S hs
  obtain ⟨W,sub,pr,large,miss⟩ := fail K ks size
  obtain ⟨p,hp,good⟩ := test W sub pr large
  have z : score L K w p = 0 :=
    sum_eq_zero (fun T ht => ite_eq_right (miss p hp T ht))
  rw [z] at good
  norm_num at good

end SCWitnessBarrier

theorem Conjectures.Cuts.Refute419990a5b22907e23272b858 : ¬ (by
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
  exact ∃ a b : ℕ, ∀ (X : Type), Finite X → ∀ (G : Set (X → Bool)) (d : ℕ),
    0 < d → vc X G d →
    ∀ L : Finset (X × Bool) → X → Bool, consistent G L →
      ∀ S, real X G S → ∃ K ⊆ S, K.card ≤ a*d ∧
        ∃ w : Finset (X × Bool) → ℝ,
          ((∀ U ∈ K.powerset, 0 ≤ w U) ∧ (∑ U ∈ K.powerset, w U) = 1) ∧
          ∀ W ⊆ S, star G K W → b*d < W.card →
            ∃ p ∈ W, (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then w U else 0) := by
  exact SCWitnessBarrier.not_every_learner
