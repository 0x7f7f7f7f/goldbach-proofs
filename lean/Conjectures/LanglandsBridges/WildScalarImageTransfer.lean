import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem Conjectures.LanglandsBridges.WildScalarImageTransfer : (by
  classical
  exact
    ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Abelian C],
      let H : C → C → Type := fun X Y => Quiver.Hom X Y
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      let mono := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Z X), (c g f = c h f → g = h)
      let epi := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Y Z), (c f g = c f h → g = h)
      let weight := fun w : C → ℕ =>
        ∀ (X Y : C) (f : H X Y),
          (mono f → w X ≤ w Y) ∧ (epi f → w Y ≤ w X)
      let sub := fun I P : C =>
        ∃ W : C, ∃ (a : H W P) (b : H W I), mono a ∧ epi b
      ∀ (X Y I L M T A B Q₁ Q₀ P : C)
        (u : H X M) (v : H M Y) (r : H X I) (j : H I Y)
        (l : H L M) (t : H M T) (k : H A M) (p : H M B)
        (a : H Q₁ A) (b : H B Q₀) (s : H Q₁ P) (e : H P Q₀),
        c u v = c r j → epi r → mono j →
        c u t = 0 → c l v = 0 →
        (∀ (Z : C) (f : H Z M), (c f t = 0 → ∃ g : H Z A, c g k = f)) →
        (∀ (Z : C) (f : H M Z), (c l f = 0 → ∃ g : H B Z, c p g = f)) →
        epi a → mono b → epi s → mono e →
        c s e = c a (c k (c p b)) →
        sub I P ∧
        (∀ (w : C → ℕ) (h d : ℕ), (weight w → h * d ≤ w I → h * d ≤ w P)) ∧
        (∀ (w : C → ℕ) (P' : C) (h r₀ : ℕ),
          (weight w → w P' = w P → h ≤ w I → r₀ ≤ h → r₀ ≤ w P'))) := by
  intro C _ _ H c mo ep weight sub X Y I L M T A B Q₁ Q₀ P u v r j l t k p a b s e
    huv hr hj hut hlv hker hcok ha hb hs he hse
  have : Epi a := ⟨fun {Z} => ha Z⟩
  have : Epi s := ⟨fun {Z} => hs Z⟩
  have : Epi r := ⟨fun {Z} => hr Z⟩
  have : Mono b := ⟨fun {Z} => hb Z⟩
  have : Mono e := ⟨fun {Z} => he Z⟩
  have : Mono j := ⟨fun {Z} => hj Z⟩
  obtain ⟨f,hf⟩ := hker X u hut
  obtain ⟨g,hg⟩ := hcok Y v hlv
  change f ≫ k = u at hf
  change p ≫ g = v at hg
  change u ≫ v = r ≫ j at huv
  change s ≫ e = a ≫ k ≫ p ≫ b at hse
  have h₁ : kernel.ι a ≫ s = 0 := by
    apply (cancel_mono e).mp
    rw [Category.assoc,hse,← Category.assoc (kernel.ι a),kernel.condition,zero_comp,zero_comp]
  have h₂ : kernel.ι s ≫ (a ≫ k ≫ p) = 0 := by
    apply (cancel_mono b).mp
    simp only [Category.assoc,← hse,← Category.assoc (kernel.ι s) s, kernel.condition,zero_comp]
  let f' := Abelian.epiDesc a s h₁
  let g' := Abelian.epiDesc s (a ≫ k ≫ p) h₂
  have fac : f' ≫ g' = k ≫ p := by
    apply (cancel_epi a).mp
    rw [← Category.assoc]
    simp [f',g']
  let F := f ≫ f'
  let G := g' ≫ g
  have hFG : F ≫ G = r ≫ j := by
    dsimp only [F,G]
    rw [Category.assoc,← Category.assoc f' g',fac,Category.assoc k,hg,← Category.assoc,hf,huv]
  have hk : kernel.ι (factorThruImage F) ≫ r = 0 := by
    apply (cancel_mono j).mp
    rw [Category.assoc, ← hFG, ← Category.assoc,zero_comp]
    have hz : kernel.ι (factorThruImage F) ≫ F = 0 := by
      calc
        _ = kernel.ι (factorThruImage F) ≫ (factorThruImage F ≫ image.ι F) := by rw [image.fac]
        _ = 0 := by rw [← Category.assoc,kernel.condition,zero_comp]
    rw [hz,zero_comp]
  let q := Abelian.epiDesc (factorThruImage F) r hk
  have hq : Epi q := epi_of_epi_fac (Abelian.comp_epiDesc (factorThruImage F) r hk)
  have lift : sub I P :=
    ⟨image F, image.ι F, q, fun _ _ _ => (cancel_mono _).mp, fun _ _ _ => (cancel_epi q).mp⟩
  have cmp (w : C → ℕ) (hw : weight w) : w I ≤ w P := by
    obtain ⟨D,i,y,hi,hy⟩ := lift
    exact ((hw D I y).2 hy).trans ((hw D P i).1 hi)
  exact ⟨lift,fun w _ _ h e' => e'.trans (cmp w h),
    fun w _ _ _ h eq le le' => le'.trans (le.trans ((cmp w h).trans_eq eq.symm))⟩
