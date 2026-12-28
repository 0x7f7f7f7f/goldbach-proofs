import Mathlib

theorem Conjectures.ZeroErrorCodes.PairJumpOneHundredFiftyFirstSqueezeCertificate : ((∃ K : Finset (((((((Fin 23 → (ZMod 7 × ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) × (Fin 15 → ZMod 7)), 12523673753787875344186005453304596926661212784624300000000000000000000000 ≤ K.card ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((((∀ i : Fin 23, ((b.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 20, b.1.1.1.1.1.2 j - a.1.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 19, b.1.1.1.1.2 k - a.1.1.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 18, b.1.1.1.2 l - a.1.1.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ m : Fin 17, b.1.1.2 m - a.1.1.2 m ∈ ({0, 1, 6} : Finset _))) ∧ (∀ n : Fin 16, b.1.2 n - a.1.2 n ∈ ({0, 1, 6} : Finset _))) ∧ (∀ o : Fin 15, b.2 o - a.2 o ∈ ({0, 1, 6} : Finset _)))) ∧ (∀ K : Finset (((((((Fin 23 → (ZMod 7 × ZMod 7)) × (Fin 20 → ZMod 7)) × (Fin 19 → ZMod 7)) × (Fin 18 → ZMod 7)) × (Fin 17 → ZMod 7)) × (Fin 16 → ZMod 7)) × (Fin 15 → ZMod 7)), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ (((((((∀ i : Fin 23, ((b.1.1.1.1.1.1 i).1 - (a.1.1.1.1.1.1 i).1 ∈ ({0, 1, 6} : Finset _)) ∧ ((b.1.1.1.1.1.1 i).2 - (a.1.1.1.1.1.1 i).2 ∈ ({0, 1, 6} : Finset _))) ∧ (∀ j : Fin 20, b.1.1.1.1.1.2 j - a.1.1.1.1.1.2 j ∈ ({0, 1, 6} : Finset _))) ∧ (∀ k : Fin 19, b.1.1.1.1.2 k - a.1.1.1.1.2 k ∈ ({0, 1, 6} : Finset _))) ∧ (∀ l : Fin 18, b.1.1.1.2 l - a.1.1.1.2 l ∈ ({0, 1, 6} : Finset _))) ∧ (∀ m : Fin 17, b.1.1.2 m - a.1.1.2 m ∈ ({0, 1, 6} : Finset _))) ∧ (∀ n : Fin 16, b.1.2 n - a.1.2 n ∈ ({0, 1, 6} : Finset _))) ∧ (∀ o : Fin 15, b.2 o - a.2 o ∈ ({0, 1, 6} : Finset _)))) → K.card ≤ 14265095941254894420274522896226377686909604706110353417100761311172366169806025031) ∧ 3 ^ 151 < 12523673753787875344186005453304596926661212784624300000000000000000000000 ∧ 12523673753787875344186005453304596926661212784624300000000000000000000000 ≤ 14265095941254894420274522896226377686909604706110353417100761311172366169806025031) := by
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
  have low {X : Type} {R : X → X → Prop} {n k : ℕ} (a : Pack R n k) {m : ℕ} (b : m ≤ n) :
      ∃ K : Finset X, m ≤ K.card ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ R x y := by
    obtain ⟨K,h,t⟩ := a.1
    exact ⟨K,b.trans h,t⟩
  have a : Pack R 3 2 := by
    refine ⟨⟨{0,2,4},by decide,by unfold R;decide +kernel⟩,fun x => {x,x+1},?_,?_⟩
    · decide +kernel
    · unfold R;decide +kernel
  have b : Pack (prod R R) 10 4 := by
    refine ⟨⟨{(0,0),(0,2),(1,4),(2,0),(2,2),(3,4),(4,1),(4,6),(5,3),(6,5)},by decide +kernel,by unfold prod R;decide +kernel⟩,(mul a a).2⟩
  have pw {X : Type} {S : X → X → Prop} {m k : ℕ} (t : Pack S m k) (d : ℕ) :
      Pack (fun a b : Fin d → X => ∀ i, S (a i) (b i)) (m ^ d) (k ^ d) := by
    obtain ⟨⟨A,ha,hi⟩,f,hf,hg⟩ := t
    refine ⟨⟨Fintype.piFinset (fun _ : Fin d => A),?_,?_⟩,fun a => Fintype.piFinset (fun i => f (a i)),?_,?_⟩
    · simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left ha d
    · intro x hx y hy ne h
      apply ne
      funext i
      by_contra hn
      exact hi _ (Fintype.mem_piFinset.mp hx i) _ (Fintype.mem_piFinset.mp hy i) hn (h i)
    · intro x
      simp [Fintype.card_piFinset,hf]
    · intro x y z hx hy i
      exact hg _ _ _ (Fintype.mem_piFinset.mp hx i) (Fintype.mem_piFinset.mp hy i)
  refine ⟨low (mul (mul (mul (mul (mul (mul (pw b 23) (pw a 20)) (pw a 19)) (pw a 18)) (pw a 17)) (pw a 16)) (pw a 15)) (by decide),?_,by decide,by decide⟩
  intro K h
  have t := up (mul (mul (mul (mul (mul (mul (pw b 23) (pw a 20)) (pw a 19)) (pw a 18)) (pw a 17)) (pw a 16)) (pw a 15)) K h
  norm_num [Fintype.card_fun, Fintype.card_prod, ZMod.card] at t
  omega


