import Mathlib

theorem Conjectures.SampleCompression.HsSingleErrorLists : (by
  classical
  let one (Y : Type) (H : Set (Y → Bool)) (B : Finset Y) : Prop :=
    (∃! t : Y → Bool, t ∈ H ∧ ∀ y ∈ B, t y = false) ∧
    (∀ u ∈ H, ∀ y ∈ B, ∀ z ∈ B, u y = true → u z = true → y = z)
  let owns (Y : Type) (B : Finset Y) (y : Y) (u : Y → Bool) : Prop :=
    u y = true ∧ ∀ z ∈ B, z ≠ y → u z = false
  let hides (Y : Type) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)) (k M : ℕ) : Prop :=
    ∀ menu : Finset Y → Finset (Y → Bool), (∀ D, (menu D).card ≤ M) →
      ∃ B ∈ Bs, ∃ t ∈ H, (∀ y ∈ B, t y = false) ∧ ∀ D ⊆ B, D.card < k → t ∉ menu D
  exact ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, 1 ≤ M →
    ∃ (Y : Type) (_ : Fintype Y) (H : Set (Y → Bool)) (Bs : Finset (Finset Y)),
      (∀ B ∈ Bs, B.card = (4^k-1)/3 ∧ one Y H B ∧
        ∃ F ⊆ B, k ≤ F.card ∧ ∀ y ∈ F, ∃ u ∈ H, owns Y B y u) ∧ hides Y H Bs k M) := by
  classical
  intro one owns hides k hk M hm
  let n := (4^k-1)/3
  have kn : k ≤ n := by
    have h (j : ℕ) : 3*j+1 ≤ 4^j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ]; omega
    have v := h k
    unfold n
    omega
  let I := Fin n
  let J := Fin (2^n*M+1)
  let j₀ : J := ⟨0,by omega⟩
  let T := Option (I × J)
  let Y := Finset T
  let P := Equiv.Perm T
  let f := fun t : T => fun y : Y => decide (t ∈ y)
  have fi : Function.Injective f := by
    intro t u e
    have z := congrFun e ({t} : Y)
    by_contra h
    simp only [f,decide_eq_decide] at z
    exact h (Finset.mem_singleton.mp (z.mp (Finset.mem_singleton_self t))).symm
  let B := fun (σ : P) (i : I) => (Finset.univ : Finset J).image (fun j => σ (some (i,j)))
  let D := fun (σ : P) (A : Finset I) => A.image (B σ)
  have mem (σ : P) (i : I) (t : T) : σ t ∈ B σ i ↔ ∃ j : J, t = some (i,j) := by
    simp [B,σ.injective.eq_iff,eq_comm]
  have bi (σ : P) : Function.Injective (B σ) := by
    intro i l e
    have z := (mem σ i (some (i,j₀))).2 ⟨_,rfl⟩
    rw [e,mem] at z
    obtain ⟨j,t⟩ := z
    simpa using congrArg (Option.map Prod.fst) t
  have cnt (σ : P) (A : Finset I) : (D σ A).card = A.card :=
    Finset.card_image_of_injective _ (bi σ)
  have full (σ : P) : (D σ Finset.univ).card = n := by
    rw [cnt,Finset.card_univ]
    exact Fintype.card_fin _
  have ok (σ : P) : ∀ y ∈ D σ Finset.univ, f (σ none) y = false := by
    intro y m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    simp [f,mem]
  refine ⟨Y,inferInstance,Set.range f,(Finset.univ : Finset P).image (fun σ => D σ Finset.univ),?_,?_⟩
  · intro Z z
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp z
    refine ⟨full σ,⟨?_,?_⟩,D σ Finset.univ,Finset.Subset.refl _,by rw [full];exact kn,?_⟩
    · refine ⟨f (σ none),⟨⟨_,rfl⟩,ok σ⟩,?_⟩
      rintro _ ⟨⟨t,rfl⟩,g⟩
      obtain ⟨s,rfl⟩ := σ.surjective t
      rcases s with _|⟨i,j⟩
      · rfl
      · have m := g (B σ i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        have u := (mem σ i (some (i,j))).2 ⟨j,rfl⟩
        simp [f,u] at m
    · rintro _ ⟨t,rfl⟩ y e w g a b
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp g
      obtain ⟨s,rfl⟩ := σ.surjective t
      obtain ⟨j,rfl⟩ := (mem σ i s).mp (of_decide_eq_true a)
      obtain ⟨q,r⟩ := (mem σ l _).mp (of_decide_eq_true b)
      have eq : i = l := by simpa using congrArg (Option.map Prod.fst) r
      rw [eq]
    · intro y m
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      refine ⟨f (σ (some (i,j₀))),⟨_,rfl⟩,decide_eq_true ((mem σ i _).mpr ⟨_,rfl⟩),?_⟩
      intro z h ne
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
      apply decide_eq_false
      intro a
      obtain ⟨j,e⟩ := (mem σ l _).mp a
      exact ne (congrArg (B σ) (by simpa using (congrArg (Option.map Prod.fst) e).symm))
  · intro menu bound
    by_contra no
    have bad (σ : P) : ∃ A : Finset I, A.card < k ∧ f (σ none) ∈ menu (D σ A) := by
      by_contra good
      apply no
      refine ⟨D σ Finset.univ,Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩,f (σ none),⟨_,rfl⟩,ok σ,?_⟩
      intro Z sub small hit
      let A := Finset.univ.filter fun i => B σ i ∈ Z
      have eq : D σ A = Z := by
        ext z
        constructor
        · intro m
          obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp m
          exact (Finset.mem_filter.mp a).2
        · intro m
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (sub m)
          exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,rfl⟩
      exact good ⟨A,by rw [← cnt σ A,eq];exact small,by rw [eq];exact hit⟩
    choose A small hit using bad
    have miss (σ : P) : ∃ i : I, i ∉ A σ := by
      by_contra! all
      have z := Finset.card_le_card (show (Finset.univ : Finset I) ⊆ A σ from fun i _ => all i)
      rw [Finset.card_univ] at z
      have r : Fintype.card I = n := Fintype.card_fin _
      have t := small σ
      omega
    choose i avoid using miss
    let swap := fun (σ : P) (j : J) => Equiv.swap (none : T) (some (i σ,j))
    let changeP := fun (σ : P) (j : J) => (swap σ j).trans σ
    have keep (σ : P) (j : J) : D (changeP σ j) (A σ) = D σ (A σ) := by
      apply Finset.image_congr
      intro l m
      apply Finset.image_congr
      intro r _
      have ne : l ≠ i σ := fun e => avoid σ (e ▸ m)
      change σ (Equiv.swap (none : T) (some (i σ,j)) (some (l,r))) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [ne])]
    have emb (Z : Finset Y) : Nonempty (↥(menu Z) ↪ Fin M) :=
      Function.Embedding.nonempty_of_card_le (by simpa using bound Z)
    let idx := fun (Z : Finset Y) (g : Y → Bool) =>
      if h : g ∈ menu Z then (emb Z).some ⟨g,h⟩ else (⟨0,hm⟩ : Fin M)
    have uniq (Z : Finset Y) (g h : Y → Bool) (u : g ∈ menu Z) (v : h ∈ menu Z)
        (e : idx Z g = idx Z h) : g = h := by
      simp only [idx,dif_pos u,dif_pos v] at e
      exact congrArg Subtype.val ((emb Z).some.injective e)
    let code : P × J → P × Finset I × Fin M := fun z =>
      (changeP z.1 z.2,A z.1,idx (D z.1 (A z.1)) (f (z.1 none)))
    have inj : Function.Injective code := by
      rintro ⟨σ,j⟩ ⟨ρ,l⟩ eq
      simp only [code,Prod.mk.injEq] at eq
      obtain ⟨a,b,e⟩ := eq
      have key : D σ (A σ) = D ρ (A ρ) := by rw [← keep σ j,a,b,keep]
      rw [key] at e
      have target := fi (uniq _ _ _ (key ▸ hit σ) (hit ρ) e)
      have state (τ : P) (r : J) : changeP τ r (some (i τ,r)) = τ none := by
        simp [changeP,swap]
      have pos : some (i σ,j) = some (i ρ,l) := by
        apply (changeP ρ l).injective
        rw [state,← a,state,target]
      have back (τ : P) (r : J) (x : T) : changeP τ r (swap τ r x) = τ x := by simp [changeP,swap]
      have s : swap σ j = swap ρ l := by unfold swap;rw [pos]
      have g : σ = ρ := by
        ext x
        rw [← back σ j x,a,s,back]
      have v := congrArg Prod.snd (Option.some.inj pos)
      exact Prod.ext g v
    have z := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_finset] at z
    have u := Nat.le_of_mul_le_mul_left z (Fintype.card_pos (α := P))
    simp only [I,J,Fintype.card_fin] at u
    omega
