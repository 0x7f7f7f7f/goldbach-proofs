import Mathlib

lemma hjUnique {A ι : Type} [Nontrivial A] (l m : Combinatorics.Line A ι)
    {x y u v : A} (h1 : l x = m u) (h2 : l y = m v) (hne : l x ≠ l y) : l = m := by
  have hxy : x ≠ y := fun e => hne (congrArg l e)
  have huv : u ≠ v := fun e => hne (h1.trans ((congrArg m e).trans h2.symm))
  apply Combinatorics.Line.ext
  funext i
  have hp := congrFun h1 i
  have hq := congrFun h2 i
  cases hl : l.idxFun i with
  | none =>
    cases hm : m.idxFun i with
    | none => rfl
    | some b =>
      simp [hl, hm] at hp hq
      exact (hxy (hp.trans hq.symm)).elim
  | some a =>
    cases hm : m.idxFun i with
    | none =>
      simp [hl, hm] at hp hq
      exact (huv (hp.symm.trans hq)).elim
    | some b =>
      simp [hl, hm] at hp
      exact congrArg some hp

lemma hjInj {A ι : Type} (l : Combinatorics.Line A ι) : Function.Injective l := by
  intro x y h
  obtain ⟨i, hi⟩ := l.proper
  simpa [hi] using congrFun h i



noncomputable def hjRow {A ι : Type} (K : A → Fin 5 → Bool) (w : ι → A)
    (p : Combinatorics.Line A ι × Fin 5) : Bool := by
  classical
  exact decide (∃ x, p.1 x = w ∧ K x p.2 = true)

lemma hjOn {A ι : Type} (K : A → Fin 5 → Bool) (l : Combinatorics.Line A ι)
    (x : A) (i : Fin 5) : hjRow K (l x) (l,i) = K x i := by
  classical
  simp [hjRow, (hjInj l).eq_iff]

lemma hjVC {A ι : Type} [Nontrivial A] (K : A → Fin 5 → Bool)
    (hz : ∃ a, ∀ i, K a i = false)
    (hK : ∀ i j k : Fin 5, i < j → j < k →
      ∃ a b c : Bool, ∀ t : A, ¬ (K t i = a ∧ K t j = b ∧ K t k = c))
    (D : Finset (Combinatorics.Line A ι × Fin 5))
    (hs : ∀ f : (Combinatorics.Line A ι × Fin 5) → Bool,
      ∃ h ∈ Set.range (hjRow K), ∀ x ∈ D, h x = f x) : D.card ≤ 2 := by
  classical
  by_contra hcard
  have hthree : 3 ≤ D.card := by omega
  have onLine (w : ι → A) (p : Combinatorics.Line A ι × Fin 5)
      (hp : hjRow K w p = true) : ∃ x, p.1 x = w := by
    unfold hjRow at hp
    obtain ⟨x, hx, _⟩ := of_decide_eq_true hp
    exact ⟨x, hx⟩
  have same : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 := by
    intro p hp q hq
    have hother : ∃ r ∈ D, r ≠ p ∧ r ≠ q := by
      by_contra! hbad
      have hsub : D ⊆ ({p,q} : Finset _) := by
        intro r hr
        by_cases heq : r = p
        · simp [heq]
        · simp [hbad r hr heq]
      have hle := Finset.card_le_card hsub
      have htwo : ({p,q} : Finset _).card ≤ 2 := by
        exact (Finset.card_insert_le p {q}).trans (by simp)
      omega
    obtain ⟨r, hr, hrp, hrq⟩ := hother
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hs (fun _ => true)
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hs (fun z => if z = r then false else true)
    obtain ⟨x, hx⟩ := onLine w p (hw p hp)
    obtain ⟨u, hu⟩ := onLine w q (hw q hq)
    obtain ⟨y, hy⟩ := onLine v p (by simpa [Ne.symm hrp] using hv p hp)
    obtain ⟨z, hz'⟩ := onLine v q (by simpa [Ne.symm hrq] using hv q hq)
    apply hjUnique p.1 q.1 (hx.trans hu.symm) (hy.trans hz'.symm)
    intro he
    have hwv := hx.symm.trans (he.trans hy)
    have hfalse : hjRow K v r = false := by simpa using hv r hr
    have htrue : hjRow K w r = true := hw r hr
    rw [hwv, hfalse] at htrue
    contradiction
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hsize : (D.image Prod.snd).card = D.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    exact Prod.ext (same x hx y hy) he
  obtain ⟨E, hE, hc⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (D.image Prod.snd).card by rw [hsize]; exact hthree)
  let u := E.orderEmbOfFin hc
  have hm (t : Fin 3) : (p.1, u t) ∈ D := by
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp (hE (E.orderEmbOfFin_mem hc t))
    have hpair : q = (p.1, u t) := Prod.ext (same q hq p hp) he
    exact hpair ▸ hq
  have h01 : u 0 < u 1 := u.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : u 1 < u 2 := u.strictMono (by decide : (1 : Fin 3) < 2)
  obtain ⟨a,b,c,hn⟩ := hK _ _ _ h01 h12
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hs (fun z =>
    if z.2 = u 0 then a else if z.2 = u 1 then b else c)
  have hwK : ∃ t, ∀ i, hjRow K w (p.1,i) = K t i := by
    by_cases h : ∃ t, p.1 t = w
    · obtain ⟨t, rfl⟩ := h
      exact ⟨t, hjOn K p.1 t⟩
    obtain ⟨t, ht⟩ := hz
    refine ⟨t, fun i => ?_⟩
    rw [ht]
    cases he : hjRow K w (p.1,i) with
    | false => rfl
    | true => exact False.elim (h (onLine w (p.1,i) he))
  obtain ⟨t, ht⟩ := hwK
  apply hn t
  refine ⟨?_,?_,?_⟩
  · simpa [ht] using hw _ (hm 0)
  · simpa [ht, ne_of_gt h01] using hw _ (hm 1)
  · simpa [ht, ne_of_gt h12, ne_of_gt (h01.trans h12)] using hw _ (hm 2)

def karow : Fin 10 → Fin 5 → Bool :=
  ![![false, false, false, false, false],
    ![true, false, false, true, true],
    ![true, true, true, true, false],
    ![false, false, true, true, true],
    ![true, false, false, false, true],
    ![false, true, true, false, true],
    ![false, false, true, true, false],
    ![false, true, false, false, false],
    ![true, true, true, false, true],
    ![true, true, false, true, false]]

set_option maxHeartbeats 400000 in
lemma kaSmall : ∀ i j k : Fin 5, i < j → j < k →
    ∃ a b c : Bool, ∀ t : Fin 10, ¬ (karow t i = a ∧ karow t j = b ∧ karow t k = c) := by
  decide +kernel

def nearThree (a b c u v w : Bool) : Prop :=
  (a = u ∧ b = v) ∨ (a = u ∧ c = w) ∨ (b = v ∧ c = w)

lemma kaChoice : ∀ a b c d e : Bool,
    nearThree a b c true false true ∨
    nearThree a b d false true true ∨
    nearThree a b e true false false ∨
    nearThree a c e false false true := by
  intro a b c d e
  unfold nearThree
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

def kaFill (i j k : Fin 5) (u v w : Bool) : Prop :=
  ∀ x y z : Bool, (x = u ∧ y = v ∧ z = w) ∨
    ∃ t : Fin 10, karow t i = x ∧ karow t j = y ∧ karow t k = z

lemma kaFill0 : kaFill 0 1 2 true false true := by
  unfold kaFill
  decide +kernel

lemma kaFill1 : kaFill 0 1 3 false true true := by
  unfold kaFill
  decide +kernel

lemma kaFill2 : kaFill 0 1 4 true false false := by
  unfold kaFill
  decide +kernel

lemma kaFill3 : kaFill 0 2 4 false false true := by
  unfold kaFill
  decide +kernel

def kaAug {X : Type} (H : Set (X → Bool)) (a : X → Bool) : Set (X → Bool) := by
  classical
  exact {g | g ∈ H ∨ g = a ∨ ∃ x, g = fun y => if y = x then !a y else a y}

def kaGood {X : Type} (H : Set (X → Bool)) : Prop :=
  ∃ a : X → Bool, ∀ D : Finset X,
    (∀ f : X → Bool, ∃ h ∈ kaAug H a, ∀ x ∈ D, h x = f x) → D.card ≤ 2

lemma kaNear {X : Type} (H : Set (X → Bool)) (a f : X → Bool) (x y z : X)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hn : nearThree (a x) (a y) (a z) (f x) (f y) (f z)) :
    ∃ g ∈ kaAug H a, g x = f x ∧ g y = f y ∧ g z = f z := by
  classical
  have aux (v : X) (hv : a v ≠ f v) : (!a v) = f v := by
    cases ha : a v <;> cases hf : f v <;> simp [ha,hf] at hv ⊢
  rcases hn with ⟨h1,h2⟩ | ⟨h1,h3⟩ | ⟨h2,h3⟩
  · by_cases h3 : a z = f z
    · exact ⟨a,Or.inr (Or.inl rfl),h1,h2,h3⟩
    refine ⟨_,Or.inr (Or.inr ⟨z,rfl⟩),?_⟩
    simp [hxz,hyz,h1,h2,aux z h3]
  · by_cases h2 : a y = f y
    · exact ⟨a,Or.inr (Or.inl rfl),h1,h2,h3⟩
    refine ⟨_,Or.inr (Or.inr ⟨y,rfl⟩),?_⟩
    simp [hxy,hyz.symm,h1,h3,aux y h2]
  · by_cases h1 : a x = f x
    · exact ⟨a,Or.inr (Or.inl rfl),h1,h2,h3⟩
    refine ⟨_,Or.inr (Or.inr ⟨x,rfl⟩),?_⟩
    simp [hxy.symm,hxz.symm,h2,h3,aux x h1]

lemma kaImpossible {ι : Type} (l : Combinatorics.Line (Fin 10) ι)
    (H : Set ((Combinatorics.Line (Fin 10) ι × Fin 5) → Bool))
    (hm : ∀ t, hjRow karow (l t) ∈ H) : ¬ kaGood H := by
  classical
  rintro ⟨a,hvc⟩
  let p := fun i : Fin 5 => (l,i)
  have kill {i j k : Fin 5} {u v w : Bool} (hij : i < j) (hjk : j < k)
      (hfill : kaFill i j k u v w)
      (hn : nearThree (a (p i)) (a (p j)) (a (p k)) u v w) : False := by
    have hxy : p i ≠ p j := fun h => hij.ne (congrArg Prod.snd h)
    have hxz : p i ≠ p k := fun h => (hij.trans hjk).ne (congrArg Prod.snd h)
    have hyz : p j ≠ p k := fun h => hjk.ne (congrArg Prod.snd h)
    have hcard := hvc {p i,p j,p k} (by
      intro f
      have hex : ∃ g ∈ kaAug H a, g (p i) = f (p i) ∧ g (p j) = f (p j) ∧ g (p k) = f (p k) := by
        rcases hfill (f (p i)) (f (p j)) (f (p k)) with ⟨h1,h2,h3⟩ | ⟨t,h1,h2,h3⟩
        · exact kaNear H a f _ _ _ hxy hxz hyz (by rw [h1,h2,h3]; exact hn)
        · exact ⟨hjRow karow (l t),Or.inl (hm t),(hjOn karow l t i).trans h1,
            (hjOn karow l t j).trans h2,(hjOn karow l t k).trans h3⟩
      obtain ⟨g,hg,hi,hj,hk⟩ := hex
      refine ⟨g,hg,?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk)
    simp [hxy,hxz,hyz] at hcard
  rcases kaChoice (a (p 0)) (a (p 1)) (a (p 2)) (a (p 3)) (a (p 4)) with h | h | h | h
  · exact kill (by decide) (by decide) kaFill0 h
  · exact kill (by decide) (by decide) kaFill1 h
  · exact kill (by decide) (by decide) kaFill2 h
  · exact kill (by decide) (by decide) kaFill3 h

theorem Conjectures.Cuts.Refute40ccefdc924ed5cb5cd685e6 : ¬ (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let Aug (X : Type) (H : Set (X → Bool)) (a : X → Bool) : Set (X → Bool) :=
    {g | g ∈ H ∨ g = a ∨ ∃ x, g = fun y => if y = x then !a y else a y}
  let Good (X : Type) (H : Set (X → Bool)) :=
    ∃ a : X → Bool, vc X (Aug X H a) 2
  exact ∀ (X : Type), Finite X → ∀ H : Set (X → Bool), vc X H 2 → ¬ Good X H →
    ∃ H₀ H₁ : Set (X → Bool), H = H₀ ∪ H₁ ∧ Good X H₀ ∧ Good X H₁) := by
  classical
  intro hall
  obtain ⟨ι,fi,hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 10) Bool
  let X := Combinatorics.Line (Fin 10) ι × Fin 5
  haveI : Finite (Combinatorics.Line (Fin 10) ι) :=
    Finite.of_injective (fun l : Combinatorics.Line (Fin 10) ι => l.idxFun)
      (fun _ _ h => Combinatorics.Line.ext h)
  let H : Set (X → Bool) := Set.range (hjRow karow)
  have noPair : ¬ ∃ U V : Set (X → Bool), H = U ∪ V ∧ kaGood U ∧ kaGood V := by
    rintro ⟨U,V,he,hU,hV⟩
    obtain ⟨l,c,hc⟩ := hj (fun w => decide (hjRow karow w ∈ U))
    cases c with
    | true =>
      exact kaImpossible l U (fun t => of_decide_eq_true (hc t)) hU
    | false =>
      apply kaImpossible l V _ hV
      intro t
      have ht : hjRow karow (l t) ∈ H := ⟨l t,rfl⟩
      rw [he] at ht
      exact Or.resolve_left ht (of_decide_eq_false (hc t))
  have hn : ¬ kaGood H := fun h => noPair ⟨H,H,(Set.union_self H).symm,h,h⟩
  exact noPair (hall X (by unfold X; infer_instance) H
    (hjVC karow ⟨0,by decide⟩ kaSmall) hn)
