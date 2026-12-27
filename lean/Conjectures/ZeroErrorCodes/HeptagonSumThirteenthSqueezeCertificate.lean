import Mathlib


set_option maxHeartbeats 400000 in

theorem Conjectures.ZeroErrorCodes.HeptagonSumThirteenthSqueezeCertificate : ((∀ {α β : Type} [DecidableEq α] [DecidableEq β] (closeA : α → α → Prop) (closeB : β → β → Prop) (closeS : α ⊕ β → α ⊕ β → Prop), (∀ a b, closeS (Sum.inl a) (Sum.inl b) ↔ closeA a b) → (∀ a b, closeS (Sum.inr a) (Sum.inr b) ↔ closeB a b) → (∀ a b, ¬ closeS (Sum.inl a) (Sum.inr b)) → (∀ a b, ¬ closeS (Sum.inr a) (Sum.inl b)) → ∀ K : Finset α, ∀ L : Finset β, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ closeA a b) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ closeB a b) → ((K.image Sum.inl) ∪ (L.image Sum.inr)).card = K.card + L.card ∧ ∀ a ∈ (K.image Sum.inl) ∪ (L.image Sum.inr), ∀ b ∈ (K.image Sum.inl) ∪ (L.image Sum.inr), a ≠ b → ¬ closeS a b) ∧ (∃ K : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7))), 2700000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((b.1.1.1.1 - a.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) ∧ (∀ K : Finset ((((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × (ZMod 7 × ZMod 7)) × (((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) × ((ZMod 7 × ZMod 7) × ZMod 7))), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((b.1.1.1.1 - a.1.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.1.2 - a.1.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.1.1.2.1 - a.1.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.1.2.2 - a.1.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((b.1.2.1 - a.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.1.2.2 - a.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ ((((b.2.1.1.1 - a.2.1.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.1.2 - a.2.1.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ ((b.2.1.2.1 - a.2.1.2.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.1.2.2 - a.2.1.2.2 ∈ ({0, 1, 6} : Finset _)))) ∧ (((b.2.2.1.1 - a.2.2.1.1 ∈ ({0, 1, 6} : Finset _)) ∧ (b.2.2.1.2 - a.2.2.1.2 ∈ ({0, 1, 6} : Finset _))) ∧ (b.2.2.2 - a.2.2.2 ∈ ({0, 1, 6} : Finset _)))))) → K.card ≤ 11827271) ∧ 3 ^ 13 < 2700000 ∧ 2700000 ≤ 11827271 ∧ 8192 * 11827271 ≤ 96889010407) := by
  -- Product packing argument adapted from HeptagonNinthToThirteenthSqueezeCertificate.
  classical
  refine ⟨?_,?_⟩
  · intro X Y _ _ R S T hr hs u v K L h g
    constructor
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ e => Sum.inl.inj e),
        Finset.card_image_of_injective _ (fun _ _ e => Sum.inr.inj e)]
      exact Finset.disjoint_left.mpr (by
        intro a ha hb
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y,_,e⟩ := Finset.mem_image.mp hb
        cases e)
    · intro a ha b hb ne
      simp only [Finset.mem_union, Finset.mem_image] at ha hb
      rcases ha with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;> rcases hb with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
      · exact fun e => h x hx y hy (fun w => ne (congrArg Sum.inl w)) ((hr x y).mp e)
      · exact u x y
      · exact v x y
      · exact fun e => g x hx y hy (fun w => ne (congrArg Sum.inr w)) ((hs x y).mp e)
  let Pack := fun {X : Type} (R : X → X → Prop) (n k : ℕ) =>
    (∃ K : Finset X, K.card = n ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) ∧
    ∃ f : X → Finset X, (∀ a, (f a).card = k) ∧ ∀ a b c, c ∈ f a → c ∈ f b → R a b
  let prod := fun {X Y : Type} (R : X → X → Prop) (S : Y → Y → Prop) (a b : X × Y) => R a.1 b.1 ∧ S a.2 b.2
  have mul {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop} {n k m l : ℕ} (a : Pack R n k) (b : Pack S m l) : Pack (prod R S) (n*m) (k*l) := by
    obtain ⟨⟨A,x,r⟩,f,c,h⟩ := a
    obtain ⟨⟨B,y,s⟩,g,d,j⟩ := b
    refine ⟨⟨A ×ˢ B,by rw [Finset.card_product,x,y],?_⟩,fun p => f p.1 ×ˢ g p.2,fun p => by rw [Finset.card_product,c,d],?_⟩
    · intro v i w u ne t
      obtain ⟨i1,i2⟩ := Finset.mem_product.mp i
      obtain ⟨u1,u2⟩ := Finset.mem_product.mp u
      exact ne (Prod.ext (by by_contra z;exact r _ i1 _ u1 z t.1) (by by_contra z;exact s _ i2 _ u2 z t.2))
    · intro v w t p q
      obtain ⟨i1,i2⟩ := Finset.mem_product.mp p
      obtain ⟨u1,u2⟩ := Finset.mem_product.mp q
      exact ⟨h _ _ _ i1 u1,j _ _ _ i2 u2⟩
  have up {X : Type} [Fintype X] {R : X → X → Prop} {n k : ℕ} (a : Pack R n k) (K : Finset X) (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ R x y) : K.card*k ≤ Fintype.card X := by
    obtain ⟨_,f,c,g⟩ := a
    have e := Finset.card_le_univ (K.biUnion f)
    rw [Finset.card_biUnion (by intro x hx y hy z; exact Finset.disjoint_left.mpr fun i u v => h x hx y hy z (g x y i u v))] at e
    simpa [c] using e
  let R := fun a b : ZMod 7 => b-a ∈ ({0,1,6} : Finset (ZMod 7))
  have a : Pack R 3 2 := by
    refine ⟨⟨{0,2,4},by decide,by unfold R;decide +kernel⟩,fun x => {x,x+1},?_,?_⟩
    · decide +kernel
    · unfold R;decide +kernel
  have b : Pack (prod R R) 10 4 := by
    refine ⟨⟨{(0,0),(0,2),(1,4),(2,0),(2,2),(3,4),(4,1),(4,6),(5,3),(6,5)},by decide +kernel,by unfold prod R;decide +kernel⟩,(mul a a).2⟩
  obtain ⟨K,e,h⟩ := (mul (mul (mul b b) b) (mul (mul b b) (mul b a))).1
  refine ⟨⟨K,by rw [e]; decide,h⟩,?_,by decide,by decide,by decide⟩
  intro L g
  have t := up (mul (mul (mul b b) b) (mul (mul b b) (mul b a))) L g
  simp [ZMod.card] at t
  omega
