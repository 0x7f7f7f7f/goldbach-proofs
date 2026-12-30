import Mathlib

namespace G3SCShatteredPair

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

lemma restrict {h : Row X} (hs : Fits h S) (hu : K ⊆ S) : Fits h K :=
  fun x b hx => hs x b (hu hx)

lemma hit {h : Row X} {p : X × Bool} (hs : Fits h S) (hp : p ∈ S) : Hits h p :=
  hs _ _ hp

def score (L : Learner X) (A : Sample X) (w : Sample X → ℝ) (p : X × Bool) :=
  ∑ U ∈ A.powerset, if L U p.1 = p.2 then w U else 0

def Unforced (G : Set (Row X)) (A : Sample X) (p : X × Bool) : Prop :=
  ∃ h ∈ G, Fits h A ∧ ¬ Hits h p

def ResidualTest (G : Set (Row X)) (M : Learner X) (A D : Sample X)
    (v : Sample X → ℝ) : Prop :=
  ∀ p ∈ D, Unforced G A p → (3:ℝ)/4 ≤ score M A v p

end G3SCShatteredPair
namespace G3W6Build
open G3SCShatteredPair Finset
open scoped Classical
variable {X : Type} {H : Set (Row X)} {S A B C D K : Sample X} {L : Learner X} {r : ℕ}

def PairRepair (H : Set (Row X)) (S : Sample X) (r : ℕ) : Prop :=
  ∀ f ∈ H, ∀ g ∈ H, f ≠ g →
    ∃ T ⊆ S, T.card ≤ r ∧
      ∀ p ∈ S, Unforced H T p → Hits f p ∨ Hits g p

theorem nextKey (sub : A ⊆ S) (L : Learner X) :
    ∃ B ⊆ S, A ⊆ B ∧ B.card ≤ A.card + 1 ∧ (Fits (L A) S ∨ ¬ Fits (L A) B) := by
  by_cases h : Fits (L A) S
  · exact ⟨A,sub,Subset.rfl,by omega,Or.inl h⟩
  unfold Fits at h
  push Not at h
  obtain ⟨x,b,hp,err⟩ := h
  exact ⟨insert (x,b) A,insert_subset hp sub,subset_insert _ _,card_insert_le _ _,
    Or.inr (fun ok => err (ok _ _ (mem_insert_self _ _)))⟩

theorem joinPair (hyp : PairRepair H S r) (ha : L A ∈ H) (hb : L B ∈ H)
    (step : Fits (L A) S ∨ ¬ Fits (L A) B) (ok : Fits (L B) B) :
    ∃ T ⊆ S, T.card ≤ r ∧ ∀ K, T ⊆ K →
      ∀ p ∈ S, Unforced H K p → Hits (L A) p ∨ Hits (L B) p := by
  rcases step with fit|bad
  · exact ⟨∅,empty_subset _,by simp,fun _ _ _ hp _ => Or.inl (hit fit hp)⟩
  have ne : L A ≠ L B := by intro he; apply bad; rw [he]; exact ok
  obtain ⟨T,ts,ct,force⟩ := hyp _ ha _ hb ne
  refine ⟨T,ts,ct,?_⟩
  rintro K tk p hp ⟨u,hu,fit,err⟩
  exact force p hp ⟨u,hu,restrict fit tk,err⟩

noncomputable def atom (A U : Sample X) : ℝ := if U = A then 1/4 else 0
noncomputable def four (A B C D : Sample X) (U : Sample X) : ℝ :=
  atom A U + atom B U + atom C U + atom D U

theorem atomSum (ak : A ⊆ K) : (∑ U ∈ K.powerset, atom A U) = 1/4 := by
  simp [atom,mem_powerset.mpr ak]

theorem atomScore (ak : A ⊆ K) (L : Learner X) (p : X × Bool) :
    (∑ U ∈ K.powerset, if L U p.1 = p.2 then atom A U else 0) =
    if Hits (L A) p then (1:ℝ)/4 else 0 := by
  rw [sum_eq_single_of_mem A (mem_powerset.mpr ak)]
  · simp [atom, Hits]
  · intro U _ ne; simp [atom,ne]

theorem fourScore (ak : A ⊆ K) (bk : B ⊆ K) (ck : C ⊆ K) (dk : D ⊆ K)
    (p : X × Bool)
    (ab : Hits (L A) p ∨ Hits (L B) p) (ac : Hits (L A) p ∨ Hits (L C) p)
    (ad : Hits (L A) p ∨ Hits (L D) p) (bc : Hits (L B) p ∨ Hits (L C) p)
    (bd : Hits (L B) p ∨ Hits (L D) p) (cd : Hits (L C) p ∨ Hits (L D) p) :
    (3:ℝ)/4 ≤ score L K (four A B C D) p := by
  have distrib (q : Prop) [Decidable q] (x y : ℝ) :
      (if q then x+y else 0) = (if q then x else 0) + (if q then y else 0) := by
    split <;> simp
  simp only [score,four,distrib,sum_add_distrib,atomScore ak,atomScore bk,atomScore ck,atomScore dk]
  by_cases ha : Hits (L A) p
  · by_cases hb : Hits (L B) p
    · rcases cd with hc | hd
      · simp only [ite_eq_left ha,ite_eq_left hb,ite_eq_left hc]; split <;> norm_num
      · simp only [ite_eq_left ha,ite_eq_left hb,ite_eq_left hd]; split <;> norm_num
    · rw [ite_eq_left ha,ite_eq_right hb,ite_eq_left (bc.resolve_left hb),ite_eq_left (bd.resolve_left hb)]; norm_num
  · rw [ite_eq_right ha,ite_eq_left (ab.resolve_left ha),ite_eq_left (ac.resolve_left ha),ite_eq_left (ad.resolve_left ha)]
    norm_num

theorem repairAux (hyp : PairRepair H S r) (ok : Consistent H L) (real : Realized H S) :
    ∃ K ⊆ S, K.card ≤ 3+6*r ∧ ∃ A ⊆ K, ∃ B ⊆ K, ∃ C ⊆ K, ∃ D ⊆ K,
      ResidualTest H L K S (four A B C D) := by
  have subok : ∀ U ⊆ S, L U ∈ H ∧ Fits (L U) U := by
    obtain ⟨f,hf,fs⟩ := real
    exact fun U u => ok U ⟨f,hf,restrict fs u⟩
  let A : Sample X := ∅
  have a : A ⊆ S := empty_subset _
  obtain ⟨B,b,ab,cb,sa⟩ := nextKey a L
  obtain ⟨C,c,bc,cc,sb⟩ := nextKey b L
  obtain ⟨D,d,cd,dc,sc⟩ := nextKey c L
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  have ma := (subok A a).1
  obtain ⟨mb,fb⟩ := subok B b
  obtain ⟨mc,fc⟩ := subok C c
  obtain ⟨md,fd⟩ := subok D d
  obtain ⟨P,p,cp,rp⟩ := joinPair hyp ma mb sa fb
  obtain ⟨Q,q,cq,rq⟩ := joinPair hyp ma mc (sa.imp_right fun h z => h (restrict z bc)) fc
  obtain ⟨R,r',cr,rr⟩ := joinPair hyp ma md (sa.imp_right fun h z => h (restrict z bd)) fd
  obtain ⟨T,t,ct,rt⟩ := joinPair hyp mb mc sb fc
  obtain ⟨U,u,cu,ru⟩ := joinPair hyp mb md (sb.imp_right fun h z => h (restrict z cd)) fd
  obtain ⟨V,v,cv,rv⟩ := joinPair hyp mc md sc fd
  let K := D ∪ P ∪ Q ∪ R ∪ T ∪ U ∪ V
  have sub : K ⊆ S :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset d p) q) r') t) u) v
  have size : K.card ≤ 3+6*r := by
    have h0 : A.card = 0 := rfl
    have h1 := card_union_le D P
    have h2 := card_union_le (D ∪ P) Q
    have h3 := card_union_le (D ∪ P ∪ Q) R
    have h4 := card_union_le (D ∪ P ∪ Q ∪ R) T
    have h5 := card_union_le (D ∪ P ∪ Q ∪ R ∪ T) U
    have h6 := card_union_le (D ∪ P ∪ Q ∪ R ∪ T ∪ U) V
    unfold K
    omega
  have dk : D ⊆ K := by intro x hx; simp [K,hx]
  have ak := ad.trans dk
  have bk := bd.trans dk
  have ck := cd.trans dk
  refine ⟨K,sub,size,A,ak,B,bk,C,ck,D,dk,?_⟩
  intro x hx un
  exact fourScore ak bk ck dk x
    (rp K (by intro y hy; simp [K,hy]) x hx un)
    (rq K (by intro y hy; simp [K,hy]) x hx un)
    (rr K (by intro y hy; simp [K,hy]) x hx un)
    (rt K (by intro y hy; simp [K,hy]) x hx un)
    (ru K (by intro y hy; simp [K,hy]) x hx un)
    (rv K (by intro y hy; simp [K,hy]) x hx un)

end G3W6Build

theorem Conjectures.SampleCompression.CommonErrorFourVotes : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let fits {X : Type} (h : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ x b, (x,b) ∈ S → h x = b
  let consistent {X : Type} (G : Set (X → Bool)) (L : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ U, real X G U → L U ∈ G ∧ fits (L U) U
  exact ∀ (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool))
    (r : ℕ) (L : Finset (X × Bool) → X → Bool),
    (∀ f ∈ H, ∀ g ∈ H, f ≠ g → ∃ T ⊆ S, T.card ≤ r ∧
      ∀ p ∈ S, (∃ h ∈ H, fits h T ∧ h p.1 ≠ p.2) → f p.1 = p.2 ∨ g p.1 = p.2) →
    consistent H L → real X H S →
    ∃ K ⊆ S, K.card ≤ 3 + 6*r ∧ ∃ A ⊆ K, ∃ B ⊆ K, ∃ C ⊆ K, ∃ D ⊆ K,
      ∀ p ∈ S, (∃ h ∈ H, fits h K ∧ h p.1 ≠ p.2) →
        (3:ℝ)/4 ≤ ∑ U ∈ K.powerset, if L U p.1 = p.2 then
          (if U = A then (1:ℝ)/4 else 0) + (if U = B then (1:ℝ)/4 else 0) +
          (if U = C then (1:ℝ)/4 else 0) + (if U = D then (1:ℝ)/4 else 0)
          else 0) := by
  dsimp only
  intro X H S r L hyp ok real
  exact G3W6Build.repairAux (H := H) (S := S) (r := r) (L := L) hyp ok real
