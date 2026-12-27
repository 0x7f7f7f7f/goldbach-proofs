import Mathlib


set_option maxHeartbeats 400000 in

theorem Conjectures.ZeroErrorCodes.HeptagonQuintupleProductDilationCertificate : ((∀ {α β γ δ ε : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε] (closeA : α → α → Prop) (closeB : β → β → Prop) (closeC : γ → γ → Prop) (closeD : δ → δ → Prop) (closeE : ε → ε → Prop) (K : Finset α) (L : Finset β) (M : Finset γ) (N : Finset δ) (O : Finset ε), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ closeA a b) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ closeB a b) → (∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ closeC a b) → (∀ a ∈ N, ∀ b ∈ N, a ≠ b → ¬ closeD a b) → (∀ a ∈ O, ∀ b ∈ O, a ≠ b → ¬ closeE a b) → ((((K ×ˢ L) ×ˢ M) ×ˢ N) ×ˢ O).card = K.card * L.card * M.card * N.card * O.card ∧ ∀ a ∈ (((K ×ˢ L) ×ˢ M) ×ˢ N) ×ˢ O, ∀ b ∈ (((K ×ˢ L) ×ˢ M) ×ˢ N) ×ˢ O, a ≠ b → ¬ ((((closeA a.1.1.1.1 b.1.1.1.1 ∧ closeB a.1.1.1.2 b.1.1.1.2) ∧ closeC a.1.1.2 b.1.1.2) ∧ closeD a.1.2 b.1.2) ∧ closeE a.2 b.2))∧(∀ {α : Type} [AddCommGroup α] [Fintype α] [DecidableEq α] (close : α → α → Prop), (∀ a b v w : α, b + w = a + v → close v w → close a b) → ∀ K S : Finset α, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ close a b) → (∀ v ∈ S, ∀ w ∈ S, close v w) → (∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (K.image fun x => x + v) (K.image fun x => x + w)) ∧ S.card * K.card ≤ Fintype.card α)∧(∀ p q : ZMod 7, (2 * (q - p) ∈ ({0, 2, 5} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))) ∧ (5 * (q - p) ∈ ({0, 2, 5} : Finset (ZMod 7)) ↔ q - p ∈ ({0, 1, 6} : Finset (ZMod 7))))∧(∃ K : Finset (((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))), 300000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ ((((b.1.1.1-a.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.2-a.1.1.2∈({0,1,6} : Finset _)))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧((b.2.2.1-a.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))∧(∀ K : Finset (((ZMod 7×ZMod 7)×((ZMod 7×ZMod 7)×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))), (∀ a∈K, ∀ b∈K, a≠b→¬ ((((b.1.1.1-a.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.2-a.1.1.2∈({0,1,6} : Finset _)))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧((b.2.2.1-a.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))→K.card≤965491)∧(∃ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×ZMod 7))), 3000000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))∧(∀ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×(ZMod 7×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×ZMod 7))), (∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧((b.1.2.1-a.1.2.1∈({0,1,6} : Finset _))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧(b.2.2.2-a.2.2.2∈({0,1,6} : Finset _))))))→K.card≤11827271)∧(∃ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))), 30000000≤K.card∧∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧((b.2.2.2.1-a.2.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2.2-a.2.2.2.2∈({0,1,6} : Finset _)))))))∧(∀ K : Finset ((((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×ZMod 7))×(((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7))×((ZMod 7×ZMod 7)×(ZMod 7×ZMod 7)))), (∀ a∈K, ∀ b∈K, a≠b→¬ (((((b.1.1.1.1-a.1.1.1.1∈({0,1,6} : Finset _))∧(b.1.1.1.2-a.1.1.1.2∈({0,1,6} : Finset _)))∧((b.1.1.2.1-a.1.1.2.1∈({0,1,6} : Finset _))∧(b.1.1.2.2-a.1.1.2.2∈({0,1,6} : Finset _))))∧(((b.1.2.1.1-a.1.2.1.1∈({0,1,6} : Finset _))∧(b.1.2.1.2-a.1.2.1.2∈({0,1,6} : Finset _)))∧(b.1.2.2-a.1.2.2∈({0,1,6} : Finset _))))∧((((b.2.1.1.1-a.2.1.1.1∈({0,1,6} : Finset _))∧(b.2.1.1.2-a.2.1.1.2∈({0,1,6} : Finset _)))∧((b.2.1.2.1-a.2.1.2.1∈({0,1,6} : Finset _))∧(b.2.1.2.2-a.2.1.2.2∈({0,1,6} : Finset _))))∧(((b.2.2.1.1-a.2.2.1.1∈({0,1,6} : Finset _))∧(b.2.2.1.2-a.2.2.1.2∈({0,1,6} : Finset _)))∧((b.2.2.2.1-a.2.2.2.1∈({0,1,6} : Finset _))∧(b.2.2.2.2-a.2.2.2.2∈({0,1,6} : Finset _)))))))→K.card≤144884079)∧3^11<300000∧300000≤965491∧2048*965491≤1977326743∧3^13<3000000∧3000000≤11827271∧8192*11827271≤96889010407∧3^15<30000000∧30000000≤144884079∧32768*144884079≤4747561509943) := by
  -- Product packing argument adapted from HeptagonNinthToThirteenthSqueezeCertificate.
  classical
  refine ⟨?_,?_,by decide +kernel,?_⟩
  · intro X Y Z W T _ _ _ _ _ D E F G H K L M N O h g j k l
    refine ⟨by simp,?_⟩
    intro a ha b hb ne hc
    simp only [Finset.mem_product] at ha hb
    apply ne
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_) ?_
    · by_contra e;exact h _ ha.1.1.1.1 _ hb.1.1.1.1 e hc.1.1.1.1
    · by_contra e;exact g _ ha.1.1.1.2 _ hb.1.1.1.2 e hc.1.1.1.2
    · by_contra e;exact j _ ha.1.1.2 _ hb.1.1.2 e hc.1.1.2
    · by_contra e;exact k _ ha.1.2 _ hb.1.2 e hc.1.2
    · by_contra e;exact l _ ha.2 _ hb.2 e hc.2
  · intro X _ _ _ R hr K S hk hs
    let f : X × X → X := fun p => p.2 + p.1
    have h : Set.InjOn f ↑(S ×ˢ K) := by
      intro a ha b hb e
      obtain ⟨u,v⟩ := Finset.mem_product.mp ha
      obtain ⟨w,z⟩ := Finset.mem_product.mp hb
      have h2 : a.2 = b.2 := by
        by_contra hn
        exact hk _ v _ z hn (hr _ _ _ _ e.symm (hs _ u _ w))
      change a.2 + a.1 = b.2 + b.1 at e
      rw [h2] at e
      exact Prod.ext (add_left_cancel e) h2
    constructor
    · intro v hv w hw ne
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hz
      obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hz'
      have e : (v,a) = (w,b) := h (Finset.mem_product.mpr ⟨hv,ha⟩) (Finset.mem_product.mpr ⟨hw,hb⟩) (ea.trans eb.symm)
      exact ne (congrArg Prod.fst e)
    simpa only [Finset.card_image_of_injOn h, Finset.card_product] using Finset.card_le_univ ((S ×ˢ K).image f)
  have low {X : Type} {D : X → X → Prop} {n : ℕ} (h : ∃ K : Finset X, K.card = n ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ D a b) : ∃ K : Finset X, n ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ D a b := by
    obtain ⟨K,e,g⟩ := h
    exact ⟨K,e.ge,g⟩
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
  refine ⟨low (mul (mul b (mul b a)) (mul (mul b b) b)).1,?_,low (mul (mul (mul b b) b) (mul (mul b b) (mul b a))).1,?_,low (mul (mul (mul b b) (mul b a)) (mul (mul b b) (mul b b))).1,?_,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · intro K h;have t := up (mul (mul b (mul b a)) (mul (mul b b) b)) K h;simp [ZMod.card] at t;omega
  · intro K h;have t := up (mul (mul (mul b b) b) (mul (mul b b) (mul b a))) K h;simp [ZMod.card] at t;omega
  · intro K h;have t := up (mul (mul (mul b b) (mul b a)) (mul (mul b b) (mul b b))) K h;simp [ZMod.card] at t;omega
