import Mathlib

namespace CycleSevenBox
open Finset
variable {A B:Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {r:A → A → Prop} {s:B → B → Prop}
    {u v w x y z:ℕ}
def code (r:A → A → Prop) (u:ℕ) : Prop :=
  ∃ S:Finset A,S.card=u ∧ ∀a∈S,∀b∈S,r a b → a=b
def cushion (r:A → A → Prop) (v:ℕ) : Prop :=
  ∃ T:Finset A,T.card=v ∧ ∀i∈T,∀j∈T,∀a b:A,a+i=b+j → r a b
def cert (r:A → A → Prop) (u v w:ℕ) : Prop :=
  code r u ∧ cushion r v ∧ Fintype.card A=w
def joint (r:A → A → Prop) (s:B → B → Prop) (a b:A×B) : Prop :=
  r a.1 b.1 ∧ s a.2 b.2
theorem combine (f:cert r u v w) (g:cert s x y z) :
    cert (joint r s) (u*x) (v*y) (w*z):=by
  obtain ⟨⟨P,ep,hp⟩,⟨S,es,hs⟩,ea⟩:=f
  obtain ⟨⟨Q,eq,hq⟩,⟨T,et,ht⟩,eb⟩:=g
  refine ⟨⟨P ×ˢ Q,by rw [card_product,ep,eq],?_⟩,
          ⟨S ×ˢ T,by rw [card_product,es,et],?_⟩,by rw [Fintype.card_prod,ea,eb]⟩
  · intro a ha b hb e
    rw [mem_product] at ha hb
    exact Prod.ext (hp _ ha.1 _ hb.1 e.1) (hq _ ha.2 _ hb.2 e.2)
  · intro i hi j hj a b e
    rw [mem_product] at hi hj
    exact ⟨hs _ hi.1 _ hj.1 _ _ (congrArg Prod.fst e),
      ht _ hi.2 _ hj.2 _ _ (congrArg Prod.snd e)⟩

theorem limits (f:cert r u v w) {m k:ℕ} (l:m≤u) (h:w<(k+1)*v) :
    (∃K:Finset A,m≤K.card ∧ ∀a∈K,∀b∈K,a≠b → ¬r a b) ∧
    (∀K:Finset A,(∀a∈K,∀b∈K,a≠b → ¬r a b) → K.card≤k):=by
  classical
  obtain ⟨⟨P,ep,hp⟩,⟨S,es,hs⟩,ea⟩:=f
  refine ⟨⟨P,ep.symm ▸ l,fun a ha b hb ne z => ne (hp a ha b hb z)⟩,?_⟩
  intro K hk
  have inj : Set.InjOn (fun a:A×A => a.1+a.2) ↑(K ×ˢ S):=by
    rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj (e:a+i=b+j)
    obtain ⟨ha,hi⟩:=mem_product.mp hai
    obtain ⟨hb,hj⟩:=mem_product.mp hbj
    have eq : a=b := by
      by_contra hn
      exact hk a ha b hb hn (hs i hi j hj a b e)
    subst b
    exact Prod.ext rfl (add_left_cancel e)
  have q:=card_le_univ ((K ×ˢ S).image (fun a:A×A=>a.1+a.2))
  rw [card_image_of_injOn inj,card_product,es,ea] at q
  by_contra! he
  exact (not_lt.mpr q) (h.trans_le (Nat.mul_le_mul_right v he))

abbrev near (a b:ZMod 7):Prop:=b-a∈({0,1,6}:Finset _)
theorem single : cert near 3 2 7:=by
  refine ⟨⟨{0,2,4},by decide,?_⟩,⟨{0,1},by decide,?_⟩,ZMod.card 7⟩
  · decide
  · decide
theorem square : cert (joint near near) 10 4 49:=by
  refine ⟨⟨{(0,0),(0,2),(1,5),(2,1),(2,3),(3,6),(4,2),(4,4),(5,6),(6,4)},by decide,?_⟩,
    (combine single single).2⟩
  unfold joint
  decide
theorem power (n:ℕ) (f:cert r u v w) :
    cert (fun a b:Fin n → A => ∀i,r (a i) (b i)) (u^n) (v^n) (w^n):=by
  classical
  obtain ⟨⟨P,ep,hp⟩,⟨S,es,hs⟩,ea⟩:=f
  refine ⟨⟨Fintype.piFinset (fun _:Fin n => P),by simp [Fintype.card_piFinset,ep],?_⟩,
          ⟨Fintype.piFinset (fun _:Fin n => S),by simp [Fintype.card_piFinset,es],?_⟩,
          by simp [Fintype.card_fun,ea]⟩
  · intro a ha b hb e
    exact funext fun i => hp _ (Fintype.mem_piFinset.mp ha i) _ (Fintype.mem_piFinset.mp hb i) (e i)
  · intro i hi j hj a b e h
    exact hs _ (Fintype.mem_piFinset.mp hi h) _ (Fintype.mem_piFinset.mp hj h) _ _ (congrFun e h)
end CycleSevenBox

open CycleSevenBox in
theorem Conjectures.ZeroErrorCodes.NutmegLedgeCertificate : ((∃ K : Finset ((((Fin 18 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 11 → ZMod 7)) × (Fin 16 → ZMod 7)), 79766443076872509863361000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((∀ i : Fin 18, ((b.1.1.1 i).1 - (a.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1 i).2 - (a.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.2 j - a.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 11, b.1.2 k - a.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 16, b.2 l - a.2 l ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset ((((Fin 18 → (ZMod 7 × ZMod 7)) × (Fin 21 → ZMod 7)) × (Fin 11 → ZMod 7)) × (Fin 16 → ZMod 7)), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ ((((∀ i : Fin 18, ((b.1.1.1 i).1 - (a.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1 i).2 - (a.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 21, b.1.1.2 j - a.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 11, b.1.2 k - a.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 16, b.2 l - a.2 l ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 5031711420462137479808924431151257688835392171) ∧ 3 ^ 84 < 79766443076872509863361000000000000000000 ∧ 79766443076872509863361000000000000000000 ≤ 5031711420462137479808924431151257688835392171) := by
  have u := limits (m:=79766443076872509863361000000000000000000) (k:=5031711420462137479808924431151257688835392171) (combine (combine (combine (power 18 square) (power 21 single)) (power 11 single)) (power 16 single)) (by decide) (by decide)
  exact ⟨u.1,u.2,by decide,by decide⟩
