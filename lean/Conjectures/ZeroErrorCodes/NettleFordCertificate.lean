import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

open Finset

private def C7Good {α : Type} (R : α → α → Prop) (a b v : ℕ) : Prop :=
  (∃ K : Finset α, K.card = a ∧ ∀ x ∈ K, ∀ y ∈ K, R x y → x = y) ∧
  ∃ (U : Finset α) (T : α → Finset α), U.card = v ∧
    (∀ x, T x ⊆ U ∧ (T x).card = b) ∧
    ∀ x y z, z ∈ T x → z ∈ T y → R x y

private theorem c7prod {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {a b v a' b' v' : ℕ} (h : C7Good R a b v) (g : C7Good S a' b' v') :
    C7Good (fun x y : α × β => R x.1 y.1 ∧ S x.2 y.2) (a*a') (b*b') (v*v') := by
  obtain ⟨⟨K,hK,dK⟩,U,T,hU,hT,h⟩ := h
  obtain ⟨⟨L,hL,dL⟩,V,D,hV,hD,g⟩ := g
  refine ⟨⟨K ×ˢ L, by rw [card_product,hK,hL], ?_⟩, U ×ˢ V, fun x => T x.1 ×ˢ D x.2,
    by rw [card_product,hU,hV], ?_, ?_⟩
  · intro x hx y hy he
    exact Prod.ext (dK _ (mem_product.mp hx).1 _ (mem_product.mp hy).1 he.1)
      (dL _ (mem_product.mp hx).2 _ (mem_product.mp hy).2 he.2)
  · intro x
    refine ⟨?_, by rw [card_product,(hT _).2,(hD _).2]⟩
    intro z hz
    exact mem_product.mpr ⟨(hT _).1 (mem_product.mp hz).1,(hD _).1 (mem_product.mp hz).2⟩
  · intro x y z hx hy
    exact ⟨h _ _ _ (mem_product.mp hx).1 (mem_product.mp hy).1,
      g _ _ _ (mem_product.mp hx).2 (mem_product.mp hy).2⟩

private theorem c7pow {α : Type} {R : α → α → Prop} {a b v : ℕ}
    (n : ℕ) (h : C7Good R a b v) :
    C7Good (fun x y : Fin n → α => ∀ i, R (x i) (y i)) (a^n) (b^n) (v^n) := by
  obtain ⟨⟨K,hK,dK⟩,U,T,hU,hT,h⟩ := h
  refine ⟨⟨Fintype.piFinset (fun _ : Fin n => K), by simp [Fintype.card_piFinset,hK], ?_⟩,
    Fintype.piFinset (fun _ : Fin n => U), fun x => Fintype.piFinset (fun i => T (x i)),
    by simp [Fintype.card_piFinset,hU], ?_, ?_⟩
  · intro x hx y hy he
    exact funext fun i => dK _ (Fintype.mem_piFinset.mp hx i) _ (Fintype.mem_piFinset.mp hy i) (he i)
  · intro x
    refine ⟨?_, ?_⟩
    · intro z hz
      exact Fintype.mem_piFinset.mpr fun i => (hT _).1 (Fintype.mem_piFinset.mp hz i)
    · simp [Fintype.card_piFinset, fun x => (hT x).2]
  · intro x y z hx hy i
    exact h _ _ _ (Fintype.mem_piFinset.mp hx i) (Fintype.mem_piFinset.mp hy i)

private def c7rel (x y : ZMod 7) := y - x ∈ ({0,1,6} : Finset (ZMod 7))

private theorem c7single : C7Good c7rel 3 2 7 := by
  refine ⟨⟨{0,2,4}, by decide, ?_⟩, univ, fun x => {x,x+1}, ?_, ?_, ?_⟩
  · unfold c7rel
    decide
  · rw [card_univ,ZMod.card]
  · have h : ∀ x : ZMod 7, ({x,x+1} : Finset _).card = 2 := by decide
    exact fun x => ⟨subset_univ _,h x⟩
  · unfold c7rel
    decide

private theorem c7double :
    C7Good (fun x y : ZMod 7 × ZMod 7 => c7rel x.1 y.1 ∧ c7rel x.2 y.2) 10 4 49 := by
  refine ⟨⟨{(6,6),(6,4),(5,2),(4,6),(4,4),(3,2),(2,5),(2,0),(1,3),(0,1)},by decide,?_⟩,
    (c7prod c7single c7single).2⟩
  unfold c7rel
  decide

private theorem c7final {α : Type} {R : α → α → Prop} {a b v : ℕ}
    (h : C7Good R a b v) (l u : ℕ) (hl : l ≤ a) (hu : v < (u+1)*b) :
    (∃ K : Finset α, l ≤ K.card ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ R x y) ∧
    (∀ K : Finset α, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ R x y) → K.card ≤ u) := by
  classical
  obtain ⟨⟨K,hK,dK⟩,U,T,hU,hT,h⟩ := h
  refine ⟨⟨K,hK.symm ▸ hl,fun x hx y hy e g => e (dK _ hx _ hy g)⟩,?_⟩
  intro L q
  have dis : (L : Set α).PairwiseDisjoint T := by
    intro x hx y hy e
    apply disjoint_left.mpr
    exact fun z hz hw => q x hx y hy e (h x y z hz hw)
  have sub : L.biUnion T ⊆ U := by
    intro z hz
    obtain ⟨x,_,g⟩ := mem_biUnion.mp hz
    exact (hT x).1 g
  have bound := card_le_card sub
  rw [card_biUnion dis,hU] at bound
  simp only [fun x => (hT x).2, sum_const, smul_eq_mul] at bound
  exact Nat.le_of_not_gt fun hh => hu.not_ge ((Nat.mul_le_mul_right b hh).trans bound)

set_option maxHeartbeats 1200000 in
theorem Conjectures.ZeroErrorCodes.NettleFordCertificate : (
(∃ K : Finset ((((Fin 19 → (ZMod 7 × ZMod 7)) × (Fin 10 → ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 6 → ZMod 7)), 4502839058909973630000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((∀ i : Fin 19, ((b.1.1.1 i).1 - (a.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1 i).2 - (a.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 10, b.1.1.2 j - a.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 21, b.1.2 k - a.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 6, b.2 l - a.2 l ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset ((((Fin 19 → (ZMod 7 × ZMod 7)) × (Fin 10 → ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 6 → ZMod 7)), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((∀ i : Fin 19, ((b.1.1.1 i).1 - (a.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1 i).2 - (a.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 10, b.1.1.2 j - a.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 21, b.1.2 k - a.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 6, b.2 l - a.2 l ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 63841535832883895351961209037631851266324) ∧ 3 ^ 75 < 4502839058909973630000000000000000000 ∧ 4502839058909973630000000000000000000 ≤ 63841535832883895351961209037631851266324
) := by
  have h := c7final (c7prod (c7prod (c7prod (c7pow 19 c7double) (c7pow 10 c7single)) (c7pow 21 c7single)) (c7pow 6 c7single))
    4502839058909973630000000000000000000 63841535832883895351961209037631851266324 (by decide) (by decide)
  exact ⟨h.1, h.2, by decide, by decide⟩
