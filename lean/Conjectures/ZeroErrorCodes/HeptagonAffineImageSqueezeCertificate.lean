import Mathlib

theorem Conjectures.ZeroErrorCodes.HeptagonAffineImageSqueezeCertificate : ((∀ {α β : Type} [DecidableEq α] [DecidableEq β] (closeA : α → α → Prop) (closeB : β → β → Prop) (f : α → β), Function.Injective f → (∀ a b : α, closeB (f a) (f b) → closeA a b) → ∀ K : Finset α, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ closeA a b) → (K.image f).card = K.card ∧ ∀ a ∈ K.image f, ∀ b ∈ K.image f, a ≠ b → ¬ closeB a b)∧(∀ {α : Type} [DecidableEq α] (close : α → α → Prop) (K L : Finset α), L ⊆ K → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ close a b) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ close a b) ∧ L.card ≤ K.card)∧(∀ p q t : ZMod 7, ((q + t) - (p + t) ∈ ({0, 1, 6} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ ((-q) - (-p) ∈ ({0, 1, 6} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (3 * (q - p) ∈ ({0, 3, 4} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (4 * (q - p) ∈ ({0, 3, 4} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (6 * (q - p) ∈ ({0, 1, 6} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))))∧(∃ K : Finset (((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))), 30000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ ((((b.1.1.1-a.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.2-a.1.1.2∈({0,1,6} : Finset _)))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.1.1-a.2.1.1∈({0,1,6} : Finset _))∧(b.2.1.2-a.2.1.2∈({0,1,6} : Finset _)))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))∧(∀ K : Finset (((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))), (∀ a∈K, ∀ b∈K, a≠b→¬ ((((b.1.1.1-a.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.2-a.1.1.2∈({0,1,6} : Finset _)))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.1.1-a.2.1.1∈({0,1,6} : Finset _))∧(b.2.1.2-a.2.1.2∈({0,1,6} : Finset _)))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))→K.card≤78815)∧(∃ K : Finset (((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))×((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))), 90000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ ((((b.1.1.1-a.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.2-a.1.1.2∈({0,1,6} : Finset _)))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.1.1-a.2.1.1∈({0,1,6} : Finset _))∧(b.2.1.2-a.2.1.2∈({0,1,6} : Finset _)))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))∧(∀ K : Finset (((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))×((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))), (∀ a∈K, ∀ b∈K, a≠b→¬ ((((b.1.1.1-a.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.2-a.1.1.2∈({0,1,6} : Finset _)))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.1.1-a.2.1.1∈({0,1,6} : Finset _))∧(b.2.1.2-a.2.1.2∈({0,1,6} : Finset _)))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))→K.card≤275854)∧(∃ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))), 1000000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧((b.2.2.1-a.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))∧(∀ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))), (∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧((b.2.2.1-a.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))→K.card≤3379220)∧3^9<30000∧30000≤78815∧512*78815≤40353607∧3^10<90000∧90000≤275854∧1024*275854≤282475249∧3^12<1000000∧1000000≤3379220∧4096*3379220≤13841287201) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro A B _ _ R S f hf h K k
    refine ⟨Finset.card_image_of_injective _ hf,?_⟩
    intro a i b j n t
    obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp i
    obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp j
    exact k x u y v (fun e => n (congrArg f e)) (h _ _ t)
  · intro A _ R K L h k
    exact ⟨fun a i b j => k a (h i) b (h j),Finset.card_le_card h⟩
  · decide +kernel
  classical
  let Pack := fun {X : Type} (R : X → X → Prop) (n k : ℕ) =>
    (∃ K : Finset X, n ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) ∧
    ∃ f : X → Finset X, (∀ a, (f a).card = k) ∧ ∀ a b c, c ∈ f a → c ∈ f b → R a b
  let prod := fun {X Y : Type} (R : X → X → Prop) (S : Y → Y → Prop) (a b : X × Y) => R a.1 b.1 ∧ S a.2 b.2
  have mul {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop} {n k m l : ℕ} (a : Pack R n k) (b : Pack S m l) : Pack (prod R S) (n*m) (k*l) := by
    obtain ⟨⟨A,x,r⟩,f,c,h⟩ := a
    obtain ⟨⟨B,y,s⟩,g,d,j⟩ := b
    refine ⟨⟨A ×ˢ B,by rw [Finset.card_product];exact Nat.mul_le_mul x y,?_⟩,fun p => f p.1 ×ˢ g p.2,fun p => by rw [Finset.card_product,c,d],?_⟩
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
  refine ⟨(mul (mul b b) (mul b (mul b a))).1,?_,(mul (mul b (mul b a)) (mul b (mul b a))).1,?_,(mul (mul (mul b b) b) (mul (mul b b) b)).1,?_,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · intro K h;have t := up (mul (mul b b) (mul b (mul b a))) K h;simp [ZMod.card] at t;omega
  · intro K h;have t := up (mul (mul b (mul b a)) (mul b (mul b a))) K h;simp [ZMod.card] at t;omega
  · intro K h;have t := up (mul (mul (mul b b) b) (mul (mul b b) b)) K h;simp [ZMod.card] at t;omega
