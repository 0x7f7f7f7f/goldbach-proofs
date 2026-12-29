import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory

theorem Conjectures.LanglandsBridges.MissingDirectionIncidenceProjectiveReduction : (by
  classical
  exact
    ∀ (E C D J : Type) [Field E] [CharZero E]
      [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D]
      (F : CategoryTheory.Functor C D) (N : ℕ), 1 ≤ N →
      let Hom := fun {L : Type} [CategoryTheory.Category.{0} L] (X Y : L) =>
        Quiver.Hom X Y
      let c := fun {L : Type} [CategoryTheory.Category.{0} L]
        {X Y Z : L} (f : Hom X Y) (g : Hom Y Z) =>
          CategoryTheory.CategoryStruct.comp f g
      let nil := fun X : D => CategoryTheory.CategoryStruct.id X = 0
      let ex := fun {X Y Z : D} (f : Hom X Y) (g : Hom Y Z) =>
        ∀ (W : D) (v : Hom W Y), (c v g = 0 ↔ ∃ r : Hom W X, c r f = v)
      ∀ (A B Q R : C) (U : D) (α : Hom A B) (β : Hom B Q) (f : Hom Q R)
        (γ : Hom (F.obj Q) U)
        (T : J → C → Type) [∀ j X, AddCommGroup (T j X)] [∀ j X, Module E (T j X)]
        [∀ j X, FiniteDimensional E (T j X)]
        (r : ∀ j, ∀ X Y : C, Hom X Y → (T j X →ₗ[E] T j Y))
        (zero : J → Prop) [DecidablePred zero],
        (∀ X Y : C, ∀ g : Hom X Y,
          ((∀ j, Function.Bijective (r j X Y g)) → CategoryTheory.IsIso g)) →
        (∀ j,
              let a := r j A B α
              let b := r j B Q β
              let h := r j Q R f
              let n := if zero j then N else N-1
              ∃ (u : Fin (N-1) → T j A) (v : ℕ → T j B) (d : T j Q →ₗ[E] T j A),
                Submodule.span E (Set.range u) = ⊤ ∧ LinearIndependent E u ∧
                Submodule.span E (Set.range fun i : Fin n => v i.val) = ⊤ ∧
                LinearIndependent E (fun i : Fin n => v i.val) ∧
                (∀ i, a (u i) = v i.val) ∧
                LinearMap.range a = LinearMap.ker b ∧
                LinearMap.range b = LinearMap.ker d ∧
                LinearMap.range d = LinearMap.ker a ∧
                Module.finrank E (T j R) = (if zero j then 1 else 0) ∧
                (zero j → h (b (v (N-1))) ≠ 0)) →
        (∀ X Y : C, F.map (0 : Hom X Y) = 0) →
        nil (F.obj A) → nil U →
        ex (F.map α) (F.map β) → ex (F.map β) γ →
        CategoryTheory.IsIso f ∧
        CategoryTheory.IsIso (F.map β) ∧
        CategoryTheory.IsIso (c (F.map β) (F.map f))) := by
  classical
  intro E C D J _ _ _ _ _ _ F N hN
  dsimp only
  intro A B Q R U α β f γ T _ _ _ r zero _ h1 h2 hzero hnilA hnilU hex1 hex2
  have hbij : ∀ j, Function.Bijective (r j Q R f) := by
    intro j
    have hj := h2 j
    obtain ⟨u, v, d, hu_span, hu_li, hv_span, hv_li, huv, hker_b, hker_d, hker_a, hfinR, hcond⟩ := hj
    set a := r j A B α
    set b := r j B Q β
    set h := r j Q R f
    set n := (if zero j then N else N - 1)
    have hfinA : Module.finrank E (T j A) = N - 1 := by
      have h := finrank_span_eq_card (R := E) (M := T j A) (b := u) hu_li
      rw [hu_span] at h
      simpa using h
    have hfinB : Module.finrank E (T j B) = n := by
      have h := finrank_span_eq_card (R := E) (M := T j B) (b := fun i : Fin n => v i.val) hv_li
      rw [hv_span] at h
      simpa using h
    have hn : n = N - 1 + (if zero j then 1 else 0) := by
      dsimp only [n]
      split_ifs with hz
      · omega
      · omega
    have hle_n : N - 1 ≤ n := by
      dsimp only [n]
      split_ifs <;> omega
    have hli_sub : LinearIndependent E (fun i : Fin (N-1) => v i.val) := by
      have hcomp := hv_li.comp (fun i : Fin (N-1) => (⟨i.val, lt_of_lt_of_le i.isLt hle_n⟩ : Fin n))
        (by
          intro i k hik
          exact Fin.ext (by simpa using congrArg Fin.val hik))
      exact hcomp
    have hrange_a : LinearMap.range a = Submodule.span E (Set.range fun i : Fin (N-1) => v i.val) := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        have hx : x ∈ Submodule.span E (Set.range u) := by rw [hu_span]; trivial
        refine Submodule.span_induction (p := fun x _ => a x ∈ Submodule.span E (Set.range fun i : Fin (N-1) => v i.val)) ?_ ?_ ?_ ?_ hx
        · intro z hz'
          rcases hz' with ⟨i, rfl⟩
          rw [huv i]
          exact Submodule.subset_span ⟨i, rfl⟩
        · rw [map_zero]
          exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          rw [map_add]
          exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          rw [map_smul]
          exact Submodule.smul_mem _ c hx
      · rintro y hy
        refine Submodule.span_induction (p := fun y _ => y ∈ LinearMap.range a) ?_ ?_ ?_ ?_ hy
        · rintro z ⟨i, rfl⟩
          exact ⟨u i, huv i⟩
        · exact ⟨0, map_zero a⟩
        · rintro x y _ _ ⟨x', rfl⟩ ⟨y', rfl⟩
          exact ⟨x' + y', map_add a x' y'⟩
        · rintro c x _ ⟨x', rfl⟩
          exact ⟨c • x', map_smul a c x'⟩
    have hfin_range_a : Module.finrank E (LinearMap.range a) = N - 1 := by
      rw [hrange_a, finrank_span_eq_card hli_sub]
      simp
    have hfin_ker_b : Module.finrank E (LinearMap.ker b) = N - 1 := by
      rw [← hker_b]
      exact hfin_range_a
    have hfin_range_b : Module.finrank E (LinearMap.range b) = (if zero j then 1 else 0) := by
      have h := b.finrank_range_add_finrank_ker
      rw [hfin_ker_b, hfinB, hn] at h
      by_cases hz : zero j
      · simp [hz] at h ⊢
        omega
      · simp [hz] at h ⊢
        omega
    have hfin_ker_d : Module.finrank E (LinearMap.ker d) = (if zero j then 1 else 0) := by
      rw [← hker_d]
      exact hfin_range_b
    have hfin_ker_a : Module.finrank E (LinearMap.ker a) = 0 := by
      have h := a.finrank_range_add_finrank_ker
      rw [hfin_range_a, hfinA] at h
      omega
    have hfin_Q : Module.finrank E (T j Q) = (if zero j then 1 else 0) := by
      have h := d.finrank_range_add_finrank_ker
      rw [hker_a, ← hker_d, hfin_ker_a, hfin_range_b] at h
      omega
    have hQR : Module.finrank E (T j Q) = Module.finrank E (T j R) := by
      rw [hfin_Q, hfinR]
    have hinj : Function.Injective h := by
      by_cases hz : zero j
      · have hcond' : h (b (v (N-1))) ≠ 0 := hcond hz
        have hbv_ne : b (v (N-1)) ≠ 0 := by
          intro hbv0
          apply hcond'
          rw [hbv0, map_zero]
        have hrange_b : LinearMap.range b = Submodule.span E {b (v (N-1))} := by
          apply le_antisymm
          · rintro y ⟨x, rfl⟩
            have hx : x ∈ Submodule.span E (Set.range fun i : Fin n => v i.val) := by
              rw [hv_span]; trivial
            refine Submodule.span_induction (p := fun x _ => b x ∈ Submodule.span E {b (v (N-1))}) ?_ ?_ ?_ ?_ hx
            · intro z hz'
              rcases hz' with ⟨i, rfl⟩
              have hnN : n = N := by dsimp only [n]; simp [hz]
              rcases Nat.lt_or_ge i.val (N-1) with hlt | hge
              · have hv_mem : v i.val ∈ LinearMap.range a := by
                  rw [hrange_a]
                  exact Submodule.subset_span ⟨⟨i.val, hlt⟩, rfl⟩
                have hb_zero : b (v i.val) = 0 := by
                  have hmem : v i.val ∈ LinearMap.ker b := by
                    rw [← hker_b]; exact hv_mem
                  simpa using hmem
                rw [hb_zero]
                exact Submodule.zero_mem _
              · have hi : i.val = N - 1 := by omega
                dsimp only
                rw [hi]
                exact Submodule.subset_span (Set.mem_singleton _)
            · rw [map_zero]
              exact Submodule.zero_mem _
            · intro x y _ _ hx hy
              rw [map_add]
              exact Submodule.add_mem _ hx hy
            · intro c x _ hx
              rw [map_smul]
              exact Submodule.smul_mem _ c hx
          · rintro y hy
            refine Submodule.span_induction (p := fun y _ => y ∈ LinearMap.range b) ?_ ?_ ?_ ?_ hy
            · intro z hz'
              rw [Set.mem_singleton_iff] at hz'
              subst hz'
              exact ⟨v (N-1), rfl⟩
            · exact ⟨0, map_zero b⟩
            · rintro x y _ _ ⟨x', rfl⟩ ⟨y', rfl⟩
              exact ⟨x' + y', map_add b x' y'⟩
            · rintro c x _ ⟨x', rfl⟩
              exact ⟨c • x', map_smul b c x'⟩
        have hspan_top : Submodule.span E {b (v (N-1))} = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_singleton hbv_ne, hfin_Q, if_pos hz]
        have hker_triv : ∀ x : T j Q, h x = 0 → x = 0 := by
          intro x hx
          have hxmem : x ∈ Submodule.span E {b (v (N-1))} := by rw [hspan_top]; trivial
          rw [Submodule.mem_span_singleton] at hxmem
          obtain ⟨c, rfl⟩ := hxmem
          have hsm : c • h (b (v (N-1))) = 0 := by
            rw [← map_smul]
            exact hx
          have hc : c = 0 := by
            rcases smul_eq_zero.mp hsm with hc | hw
            · exact hc
            · exact absurd hw hcond'
          rw [hc, zero_smul]
        intro x y hxy
        have hsub : h (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        have hzero' : x - y = 0 := hker_triv (x - y) hsub
        exact sub_eq_zero.mp hzero'
      · have hQ0 : Module.finrank E (T j Q) = 0 := by rw [hfin_Q, if_neg hz]
        have hzero_all : ∀ x : T j Q, x = 0 := finrank_zero_iff_forall_zero.mp hQ0
        intro x y _
        rw [hzero_all x, hzero_all y]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := h) hQR).mp hinj⟩
  have hf_iso : IsIso f := h1 Q R f hbij
  have hFα0 : F.map α = 0 := by
    calc F.map α = 𝟙 (F.obj A) ≫ F.map α := (CategoryTheory.Category.id_comp (F.map α)).symm
      _ = (0 : F.obj A ⟶ F.obj A) ≫ F.map α := by rw [hnilA]
      _ = 0 := CategoryTheory.Limits.zero_comp
  have hE1 : ∀ (W : D) (v : W ⟶ F.obj B), v ≫ F.map β = 0 ↔ v = 0 := by
    intro W v
    have h := hex1 W v
    rw [hFα0] at h
    have h' : (∃ r : W ⟶ F.obj A, r ≫ (0 : F.obj A ⟶ F.obj B) = v) ↔ v = 0 := by
      constructor
      · rintro ⟨r, hr⟩
        rw [CategoryTheory.Limits.comp_zero] at hr
        exact hr.symm
      · intro hv
        exact ⟨0, by rw [CategoryTheory.Limits.comp_zero, hv]⟩
    exact h.trans h'
  have hγ0 : γ = 0 := by
    calc γ = γ ≫ 𝟙 U := (CategoryTheory.Category.comp_id γ).symm
      _ = γ ≫ (0 : U ⟶ U) := by rw [hnilU]
      _ = 0 := CategoryTheory.Limits.comp_zero
  have hE2 : ∀ (W : D) (v : W ⟶ F.obj Q), ∃ r : W ⟶ F.obj B, r ≫ F.map β = v := by
    intro W v
    have h := hex2 W v
    rw [hγ0] at h
    exact h.mp CategoryTheory.Limits.comp_zero
  obtain ⟨r, hr⟩ := hE2 (F.obj Q) (𝟙 (F.obj Q))
  have hb_left : F.map β ≫ r = 𝟙 (F.obj B) := by
    have h := hE1 (F.obj B) (𝟙 (F.obj B) - F.map β ≫ r)
    have hzero_v : (𝟙 (F.obj B) - F.map β ≫ r) ≫ F.map β = 0 := by
      rw [CategoryTheory.Preadditive.sub_comp]
      rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.assoc, hr, CategoryTheory.Category.comp_id, sub_self]
    have hv0 : 𝟙 (F.obj B) - F.map β ≫ r = 0 := h.mp hzero_v
    exact (sub_eq_zero.mp hv0).symm
  have hisoβ : IsIso (F.map β) :=
    CategoryTheory.IsIso.mk ⟨r, hb_left, hr⟩
  haveI : IsIso f := hf_iso
  have hisoβf : IsIso (F.map β ≫ F.map f) :=
    CategoryTheory.IsIso.comp_isIso' hisoβ (CategoryTheory.Functor.map_isIso F f)
  exact ⟨hf_iso, hisoβ, hisoβf⟩
