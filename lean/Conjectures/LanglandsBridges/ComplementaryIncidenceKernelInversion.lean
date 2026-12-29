import Mathlib

private theorem ciAffine (k : Type) [Field k] [IsAlgClosed k] (N : ℕ) (hN : 1 ≤ N) : (by
  classical
  exact
      let V := Fin N → k
      let D := Module.Dual k V
      let d := N - 1
      let U := fun a : D => {x : V | a x = 1}
      let W := fun a b : D => {x : V | a x = 1 ∧ b x = 0}
      let aff := fun (s : Set V) (r : ℕ) =>
        ∃ (x : V) (M : Submodule k V), Module.finrank k ↥M = r ∧
          (∀ y : V, (y ∈ s ↔ y - x ∈ M))
      let same := fun a b : D => ∃ t : k, t ≠ 0 ∧ b = t • a
      (∀ (a : D) (x : V), (a x ≠ 0 →
        (∃! t : k, t • x ∈ U a) ∧
        ∀ r s : k, (r ≠ 0 → s ≠ 0 →
          ((r • a) (s • x))⁻¹ • (s • x) = r⁻¹ • ((a x)⁻¹ • x)))) ∧
      (∀ a b : D, a ≠ 0 → b ≠ 0 →
        aff (U a) d ∧ ((same a b ∧ W a b = ∅) ∨
          (¬same a b ∧ 0 < d ∧ aff (W a b) (d-1))))) := by
  intro V D d U W aff same
  have hdim : Module.finrank k V = N := by simp [V]
  have hker (f : D) (hf : f ≠ 0) : 1 + Module.finrank k ↥f.ker = N := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hf),
      finrank_top, Module.finrank_self, hdim] at h
    exact h
  constructor
  · intro a x hx
    constructor
    · refine ⟨(a x)⁻¹, ?_, ?_⟩
      · change a ((a x)⁻¹ • x) = 1
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
      · intro t ht
        change a (t • x) = 1 at ht
        rw [map_smul, smul_eq_mul] at ht
        exact eq_inv_of_mul_eq_one_left ht
    · intro r s _ hs
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_smul, smul_smul]
      congr 1
      rw [mul_inv_rev, mul_inv_rev]
      calc
        (a x)⁻¹ * s⁻¹ * r⁻¹ * s = r⁻¹ * (a x)⁻¹ * (s⁻¹ * s) := by ac_rfl
        _ = r⁻¹ * (a x)⁻¹ := by rw [inv_mul_cancel₀ hs, mul_one]
  intro a b ha hb
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero ha 1
  have ha' := hker a ha
  constructor
  · refine ⟨v, a.ker, by unfold d; omega, fun y => ?_⟩
    change a y = 1 ↔ _
    rw [LinearMap.mem_ker, map_sub, hv, sub_eq_zero]
  by_cases hs : same a b
  · refine Or.inl ⟨hs, Set.eq_empty_of_forall_notMem ?_⟩
    obtain ⟨t, ht, rfl⟩ := hs
    rintro y ⟨hy, hy'⟩
    rw [LinearMap.smul_apply, smul_eq_mul, hy, mul_one] at hy'
    exact ht hy'
  -- If a vanished on ker b, it would be a scalar multiple of b.
  have hw : ∃ w : V, b w = 0 ∧ a w ≠ 0 := by
    by_contra! hn
    obtain ⟨u, hu⟩ := LinearMap.surjective_of_ne_zero hb 1
    have he : a = a u • b := by
      apply LinearMap.ext
      intro y
      have hy := hn (y - b y • u) (by simp [hu])
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hy
      rw [LinearMap.smul_apply, smul_eq_mul, hy, mul_comm]
    have hne : a u ≠ 0 := fun h => ha (he.trans (by rw [h, zero_smul]))
    exact hs ⟨(a u)⁻¹, inv_ne_zero hne, by
      calc
        b = (a u)⁻¹ • (a u • b) := (inv_smul_smul₀ hne b).symm
        _ = (a u)⁻¹ • a := congrArg (fun z : D => (a u)⁻¹ • z) he.symm⟩
  obtain ⟨w, hbw, haw⟩ := hw
  let x := (a w)⁻¹ • w
  have hax : a x = 1 := by unfold x; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ haw]
  have hbx : b x = 0 := by simp [x, hbw]
  have hsup : a.ker ⊔ b.ker = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro y
    exact Submodule.mem_sup.mpr ⟨y - a y • x, by simp [hax], a y • x,
      by simp [hbx], sub_add_cancel _ _⟩
  have hdim' := Submodule.finrank_sup_add_finrank_inf_eq a.ker b.ker
  rw [hsup, finrank_top, hdim] at hdim'
  have hb' := hker b hb
  refine Or.inr ⟨hs, by unfold d; omega,
    x, a.ker ⊓ b.ker, by unfold d; omega, fun y => ?_⟩
  change (a y = 1 ∧ b y = 0) ↔ _
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, map_sub, map_sub,
    hax, hbx, sub_zero, sub_eq_zero]

private theorem ciExact {E : Type} [Field E] (d : ℕ) (n u w : ℤ → ℕ) :
    let H := fun m : ℕ => Fin m → E
    ∀ (f : ∀ i : ℤ, H (if i = 0 then 1 else 0) →ₗ[E] H (u i))
      (g : ∀ i : ℤ, H (if i = 0 then 1 else 0) →ₗ[E] H (w i))
      (res : ∀ i, H (u i) →ₗ[E] H (w i))
      (p : ∀ i, H (n (i-2*(d:ℤ))) →ₗ[E] H (u i))
      (δ : ∀ i, H (w i) →ₗ[E] H (n (i+1-2*(d:ℤ)))),
      (∀ i, Function.Bijective (f i)) → (∀ i, Function.Bijective (g i)) →
      (∀ i, (res i).comp (f i) = g i ∧
        LinearMap.range (p i) = LinearMap.ker (res i) ∧
        LinearMap.range (res i) = LinearMap.ker (δ i) ∧
        LinearMap.range (δ i) = LinearMap.ker (p (i+1))) →
      ∀ i, Subsingleton (H (n i)) := by
  intro H f g res p δ hf hg h
  have hr (i : ℤ) : Function.Bijective (res i) := by
    apply (Function.Bijective.of_comp_iff (res i) (hf i)).mp
    change Function.Bijective ((res i).comp (f i))
    rw [(h i).1]
    exact hg i
  have hz (i : ℤ) : p i = 0 :=
    LinearMap.range_eq_bot.mp ((h i).2.1.trans (LinearMap.ker_eq_bot.mpr (hr i).1))
  have hd (i : ℤ) : δ i = 0 :=
    LinearMap.ker_eq_top.mp ((h i).2.2.1.symm.trans (LinearMap.range_eq_top.mpr (hr i).2))
  have hs (i : ℤ) : Subsingleton (H (n (i+1-2*(d:ℤ)))) := by
    have hi : Function.Injective (p (i+1)) :=
      LinearMap.ker_eq_bot.mp ((h i).2.2.2.symm.trans (LinearMap.range_eq_bot.mpr (hd i)))
    constructor
    intro x y
    apply hi
    rw [hz]
    rfl
  intro i
  have he : i + 2*(d:ℤ) - 1 + 1 - 2*(d:ℤ) = i := by omega
  exact he ▸ hs (i + 2*(d:ℤ) - 1)

theorem Conjectures.LanglandsBridges.ComplementaryIncidenceKernelInversion : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [CharZero E]
      (N : ℕ), 1 ≤ N →
      let V := Fin N → k
      let D := Module.Dual k V
      let d := N - 1
      let U := fun a : D => {x : V | a x = 1}
      let W := fun a b : D => {x : V | a x = 1 ∧ b x = 0}
      let aff := fun (s : Set V) (r : ℕ) =>
        ∃ (x : V) (M : Submodule k V), Module.finrank k ↥M = r ∧
          (∀ y : V, (y ∈ s ↔ y - x ∈ M))
      let same := fun a b : D => ∃ t : k, t ≠ 0 ∧ b = t • a
      (∀ (a : D) (x : V), (a x ≠ 0 →
        (∃! t : k, t • x ∈ U a) ∧
        ∀ r s : k, (r ≠ 0 → s ≠ 0 →
          ((r • a) (s • x))⁻¹ • (s • x) = r⁻¹ • ((a x)⁻¹ • x)))) ∧
      (∀ a b : D, a ≠ 0 → b ≠ 0 →
        aff (U a) d ∧ ((same a b ∧ W a b = ∅) ∨
          (¬same a b ∧ 0 < d ∧ aff (W a b) (d-1)))) ∧
      ∀ (A B K : Type) [CategoryTheory.Category.{0} A]
        [CategoryTheory.Category.{0} B] [CategoryTheory.Category.{0} K]
        (T : CategoryTheory.Functor A B) (R : CategoryTheory.Functor B A)
        (actA : CategoryTheory.Functor K (CategoryTheory.Functor A A))
        (actB : CategoryTheory.Functor K (CategoryTheory.Functor B B))
        (P I : K) (f : Quiver.Hom P I),
        Nonempty (CategoryTheory.Iso (actA.obj P) (T.comp R)) →
        Nonempty (CategoryTheory.Iso (actB.obj P) (R.comp T)) →
        Nonempty (CategoryTheory.Iso (actA.obj I) (CategoryTheory.Functor.id A)) →
        Nonempty (CategoryTheory.Iso (actB.obj I) (CategoryTheory.Functor.id B)) →
        let H := fun n : ℕ => Fin n → E
        ∀ (n : Bool → D → D → ℤ → ℕ)
          (u v : Set V → ℤ → ℕ)
          (unitMap : ∀ s i, H (if i = (0 : ℤ) then 1 else 0) →ₗ[E] H (u s i))
          (tr : ∀ s i, H (v s i) →ₗ[E] H (if i = (0 : ℤ) then 1 else 0)),
          (∀ s r, aff s r → ∀ i, Function.Bijective (unitMap s i)) →
          (∀ s, aff s d → ∀ i, Function.Bijective (tr s i)) →
          let F := fun j a b i => H (n j a b i)
          let G := fun (a b : D) (i : ℤ) =>
            H (if same a b ∧ i = 0 then 1 else 0)
          ∀ st : ∀ j a b i, F j a b i →ₗ[E] G a b i,
            ((∀ j a b i, (a ≠ 0 → b ≠ 0 → Function.Bijective (st j a b i))) →
              CategoryTheory.IsIso f) →
            (∀ j a b i, a ≠ 0 → b ≠ 0 → same a b →
              ∃ (x : F j a b i ≃ₗ[E] H (v (U a) i))
                (y : G a b i ≃ₗ[E] H (if i = 0 then 1 else 0)),
                ∀ z, y (st j a b i z) = tr (U a) i (x z)) →
            (∀ j a b, a ≠ 0 → b ≠ 0 → ¬same a b →
              ∃ (res : ∀ i, H (u (U a) i) →ₗ[E] H (u (W a b) i))
                (p : ∀ i, F j a b (i-2*(d:ℤ)) →ₗ[E] H (u (U a) i))
                (δ : ∀ i, H (u (W a b) i) →ₗ[E] F j a b (i+1-2*(d:ℤ))),
                ∀ i, (res i).comp (unitMap (U a) i) = unitMap (W a b) i ∧
                  LinearMap.range (p i) = LinearMap.ker (res i) ∧
                  LinearMap.range (res i) = LinearMap.ker (δ i) ∧
                  LinearMap.range (δ i) = LinearMap.ker (p (i+1))) →
            CategoryTheory.IsIso f ∧
            Nonempty (CategoryTheory.Iso (T.comp R) (CategoryTheory.Functor.id A)) ∧
            Nonempty (CategoryTheory.Iso (R.comp T) (CategoryTheory.Functor.id B)) ∧
            ∀ (C : A) (L : B), (Nonempty (CategoryTheory.Iso L (T.obj C)) →
              Nonempty (CategoryTheory.Iso C (R.obj L)))) := by
  classical
  intro k E _ _ _ _ N hN V D d U W aff same
  obtain ⟨hscale, hgeom⟩ := ciAffine k N hN
  refine ⟨hscale, hgeom, ?_⟩
  intro A B K _ _ _ T R actA actB P I f ha hb hc hd H n u v unitMap tr
    hunit htrace F G st hcriterion hon hoff
  have hf : CategoryTheory.IsIso f := by
    apply hcriterion
    intro j a b i ha' hb'
    obtain ⟨hU, hs | hns⟩ := hgeom a b ha' hb'
    · obtain ⟨x, y, he⟩ := hon j a b i ha' hb' hs.1
      apply (y.bijective.of_comp_iff' _).mp
      have heq : y ∘ st j a b i = tr (U a) i ∘ x := funext he
      rw [heq]
      exact (htrace (U a) hU i).comp x.bijective
    · obtain ⟨hneq, _, hW⟩ := hns
      obtain ⟨res, p, δ, hex⟩ := hoff j a b ha' hb' hneq
      have h1 : Subsingleton (F j a b i) :=
        ciExact d (n j a b) (u (U a)) (u (W a b)) (unitMap (U a)) (unitMap (W a b))
          res p δ (hunit (U a) d hU) (hunit (W a b) (d-1) hW) hex i
      have h2 : Subsingleton (G a b i) := by
        change Subsingleton (H (if same a b ∧ i = 0 then 1 else 0))
        rw [ite_eq_right (fun h => hneq h.1)]
        exact inferInstanceAs (Subsingleton (Fin 0 → E))
      exact ⟨fun _ _ _ => h1.elim _ _, fun _ => ⟨0, h2.elim _ _⟩⟩
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := hb
  obtain ⟨c⟩ := hc
  obtain ⟨e⟩ := hd
  let x := (a.symm.trans (actA.mapIso (CategoryTheory.asIso f))).trans c
  let y := (b.symm.trans (actB.mapIso (CategoryTheory.asIso f))).trans e
  refine ⟨hf, ⟨x⟩, ⟨y⟩, ?_⟩
  rintro C L ⟨h⟩
  exact ⟨(x.app C).symm.trans (R.mapIso h.symm)⟩
