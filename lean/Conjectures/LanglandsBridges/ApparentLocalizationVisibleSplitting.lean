import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open CategoryTheory

theorem Conjectures.LanglandsBridges.ApparentLocalizationVisibleSplitting : (by
  classical
  exact
    ∀ (X Y E J : Type) [CategoryTheory.Category.{0} X] [CategoryTheory.Preadditive X]
      [CategoryTheory.Category.{0} Y] [CategoryTheory.Preadditive Y]
      [PartialOrder E] [BoundedOrder E] (D : CategoryTheory.Functor X Y)
      (B : E → X) (P : J → X) (d : ℕ),
      let H := fun i j : X => Quiver.Hom i j
      let c : {i j l : X} → H i j → H j l → H i l :=
        fun {i j l} f g => CategoryTheory.CategoryStruct.comp f g
      let atom := fun x : E => x ≠ ⊥ ∧ ∀ z, (z ≤ x → z = ⊥ ∨ z = x)
      let F := B ⊤
      ∀ (inc : ∀ x, H (B x) F)
        (eig : ∀ j x, Set (H (P j) (B x)))
        (S : X) (s : H S F) (p : H F S),
        (⊥ : E) ≠ ⊤ →
        (∀ n (f : Fin (n+1) → E), (StrictMono f → n ≤ d)) →
        inc ⊤ = CategoryTheory.CategoryStruct.id F →
        (∀ x, (x ≠ ⊥ → inc x ≠ 0)) →
        (∀ i j (f : H i j), (D.map f = 0 ↔ f = 0)) →
        (∀ x, (atom x → ∃ (j : J) (u : CategoryTheory.Iso (P j) (B x)), u.hom ∈ eig j x)) →
        (d = 1 → c s p = CategoryTheory.CategoryStruct.id S ∧
          CategoryTheory.CategoryStruct.id S ≠ 0) →
        ∃ (x : E) (j : J) (u : CategoryTheory.Iso (P j) (B x))
          (f : H (P j) F),
          atom x ∧ u.hom ∈ eig j x ∧ f = c u.hom (inc x) ∧
          f ≠ 0 ∧ D.map f ≠ 0 ∧
          (atom ⊤ →
            x = ⊤ ∧ f ∈ eig j ⊤ ∧
            (∃ r : CategoryTheory.Iso (P j) F, r.hom = f) ∧
            (∃ r : CategoryTheory.Iso (D.obj (P j)) (D.obj F), r.hom = D.map f)) ∧
          (d = 1 → atom ⊤ ∧ ∃ (l : H (P j) S) (r : H S (P j)),
            l = c f p ∧ c r f = s ∧ l ≠ 0 ∧ r ≠ 0 ∧
            c r l = CategoryTheory.CategoryStruct.id S ∧
            D.map l ≠ 0 ∧ D.map r ≠ 0 ∧
            CategoryTheory.CategoryStruct.comp (D.map r) (D.map l) =
              CategoryTheory.CategoryStruct.id (D.obj S))) := by
  classical
  intro X Y E J _ _ _ _ _ _ D B P d H c atom F inc eig S s p hnt hlen hi hn hz he hs
  have ex : ∃ x, atom x := by
    by_contra hx
    let A := {z : E // z ≠ ⊥}
    have h : ∀ x : A, ∃ y : A, y < x := by
      intro x
      by_contra bad
      refine hx ⟨x.val,x.property,fun z hzx => or_iff_not_imp_left.mpr (fun h => ?_)⟩
      by_contra hne
      exact bad ⟨⟨z,h⟩,(show z < x.val from lt_of_le_of_ne hzx hne)⟩
    choose step hstep using h
    let seq : ℕ → A := Nat.rec (motive := fun _ => A) ⟨⊤,hnt.symm⟩ (fun _ => step)
    have hdown : StrictAnti seq := strictAnti_nat_of_succ_lt (fun m => hstep (seq m))
    have hle := hlen (d+1) (fun i => (seq (d+1-i.val)).val) (by
      intro i j hij
      change seq (d+1-i.val) < seq (d+1-j.val)
      exact hdown (by omega))
    omega
  obtain ⟨x,hx⟩ := ex
  have htop : d = 1 → atom ⊤ := by
    intro hd
    refine ⟨hnt.symm,fun z _ => ?_⟩
    by_contra! h
    have h1 : (⊥ : E) < z := bot_lt_iff_ne_bot.mpr h.1
    have h2 : z < ⊤ := lt_top_iff_ne_top.mpr h.2
    have hle := hlen 2 ![⊥,z,⊤] (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact h1
      · exact h2)
    omega
  have xtop : atom ⊤ → x = ⊤ := fun ht => (ht.2 x le_top).resolve_left hx.1
  obtain ⟨j,u,hu⟩ := he x hx
  have hf : u.hom ≫ inc x ≠ 0 := by
    intro h
    apply hn x hx.1
    simpa using congrArg (fun w => u.inv ≫ w) h
  refine ⟨x,j,u,u.hom ≫ inc x,hx,hu,rfl,hf,mt (hz _ _ _).mp hf,?_,?_⟩
  · intro ht
    have := xtop ht
    subst x
    rw [hi,Category.comp_id]
    exact ⟨rfl,hu,⟨u,rfl⟩,⟨D.mapIso u,rfl⟩⟩
  · intro hd
    have := xtop (htop hd)
    subst x
    rw [hi,Category.comp_id]
    have heq : (s ≫ u.inv) ≫ (u.hom ≫ p) = 𝟙 S := by
      simpa using (show s ≫ p = 𝟙 S from (hs hd).1)
    have hl : u.hom ≫ p ≠ 0 := fun h => (hs hd).2 (by rw [← heq,h,Limits.comp_zero])
    have hr : s ≫ u.inv ≠ 0 := fun h => (hs hd).2 (by rw [← heq,h,Limits.zero_comp])
    refine ⟨htop hd,u.hom ≫ p,s ≫ u.inv,rfl,?_,hl,hr,heq,
      mt (hz _ _ _).mp hl,mt (hz _ _ _).mp hr,?_⟩
    · change (s ≫ u.inv) ≫ u.hom = s
      simp
    · rw [← D.map_comp,heq,D.map_id]
