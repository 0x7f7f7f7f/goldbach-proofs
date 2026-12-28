import Mathlib

theorem Conjectures.ZeroErrorCodes.MarzipanObservatoryCertificate : ((∃ K : Finset (((((Fin 18 → (ZMod 7 × ZMod 7)) × (Fin 2 → ZMod 7)) × (Fin 8 → ZMod 7)) × (Fin 15 → ZMod 7)) × (Fin 20 → ZMod 7)), 2954312706550833698643000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((∀ i : Fin 18, ((b.1.1.1.1 i).1 - (a.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1 i).2 - (a.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 2, b.1.1.1.2 j - a.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 8, b.1.1.2 k - a.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 15, b.1.2 l - a.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ q : Fin 20, b.2 q - a.2 q ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset (((((Fin 18 → (ZMod 7 × ZMod 7)) × (Fin 2 → ZMod 7)) × (Fin 8 → ZMod 7)) × (Fin 15 → ZMod 7)) × (Fin 20 → ZMod 7)), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((∀ i : Fin 18, ((b.1.1.1.1 i).1 - (a.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1 i).2 - (a.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 2, b.1.1.1.2 j - a.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 8, b.1.1.2 k - a.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 15, b.1.2 l - a.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ q : Fin 20, b.2 q - a.2 q ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 117357700768796209441607566907317963587997485) ∧ 3 ^ 81 < 2954312706550833698643000000000000000000 ∧ 2954312706550833698643000000000000000000 ≤ 117357700768796209441607566907317963587997485) := by
  classical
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
  have power (d : ℕ) {X : Type} {P : X → X → Prop} {n k : ℕ} (p : Pack P n k) :
      Pack (fun v w : Fin d → X => ∀ i, P (v i) (w i)) (n ^ d) (k ^ d) := by
    obtain ⟨⟨A,x,r⟩,f,c,h⟩ := p
    refine ⟨⟨Fintype.piFinset (fun _ : Fin d => A),by rw [Fintype.card_piFinset_const,x],?_⟩,
      fun v => Fintype.piFinset (fun i => f (v i)),?_,?_⟩
    · intro v hv w hw ne t
      apply ne
      funext i
      by_contra u
      exact r _ (Fintype.mem_piFinset.mp hv i) _ (Fintype.mem_piFinset.mp hw i) u (t i)
    · intro v
      simp [Fintype.card_piFinset,c]
    · intro v w t hv hw i
      exact h _ _ _ (Fintype.mem_piFinset.mp hv i) (Fintype.mem_piFinset.mp hw i)
  have result := (mul (mul (mul (mul (power 18 b) (power 2 a)) (power 8 a)) (power 15 a)) (power 20 a))
  refine ⟨?_,?_,by decide,by decide⟩
  · obtain ⟨A,x,r⟩ := result.1
    exact ⟨A,by rw [x]; decide,r⟩
  · intro K h
    have t := up result K h
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] at t
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2417851639229258349412352)).2 t
