import Mathlib
namespace RFOrd
theorem length {n d : ℕ} (r : Fin (n+1) → ℕ) (hr : StrictMono r) (hd : ∀ i, r i ≤ d) :
    n ≤ d := by
  let f : Fin (n+1) → Fin (d+1) := fun i => ⟨r i, Nat.lt_succ_of_le (hd i)⟩
  have hi : Function.Injective f := fun i j h => hr.injective (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective f hi

variable {O Z : Type*} [Lattice O] [BoundedOrder O]
  (T : Set O) (a : Z → O)
  (hm : ∀ x y z : O, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z)
  (hb : ⊥ ∈ T) (ht : ∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T ∧ x ⊓ y ∈ T)
  (ha : ∀ z, a z ∈ T ∧ a z ≠ ⊥ ∧ ∀ x ∈ T, x ≤ a z → x = ⊥ ∨ x = a z)
include hb ht ha
theorem contains (S : Finset Z) : S.sup a ∈ T := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | @insert j U hj hU =>
    rw [Finset.sup_insert]
    exact (ht _ (ha j).1 _ hU).1

include hm
theorem rank (S : Finset Z) : ∃ r : O → ℕ, (∀ x, r x ≤ S.card) ∧
    ∀ x ∈ T, ∀ y ∈ T, y ≤ S.sup a → x < y → r x < r y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_⟩
    intro x _ y _ hy h
    rw [Finset.sup_empty] at hy
    exact False.elim (h.not_ge (hy.trans bot_le))
  | @insert i S hi ih =>
    obtain ⟨r,hr,hs⟩ := ih
    let V := S.sup a
    have hV : V ∈ T := contains T a hb ht ha S
    rw [Finset.card_insert_of_notMem hi, Finset.sup_insert]
    refine ⟨fun x => r (x ⊓ V) + if x ≤ V then 0 else 1, ?_, ?_⟩
    · intro x
      exact Nat.add_le_add (hr _) (by split <;> omega)
    intro x hx y hy hy' h
    have he : x ⊓ V ≤ y ⊓ V := inf_le_inf h.le le_rfl
    change r (x ⊓ V) + (if x ≤ V then 0 else 1) <
      r (y ⊓ V) + (if y ≤ V then 0 else 1)
    rcases he.eq_or_lt with e|e
    · rw [e]
      have hxv : x ≤ V := by
        by_contra hn
        have hI := (ht _ (ha i).1 _ (ht _ hV _ hx).1).2
        rcases (ha i).2.2 _ hI inf_le_left with he'|he'
        · have eq := hm V (a i) (V ⊔ x) le_sup_left
          rw [he', sup_bot_eq, sup_comm V (a i), inf_eq_right.mpr
            (show V ⊔ x ≤ a i ⊔ V from sup_le le_sup_right (h.le.trans hy'))] at eq
          exact hn (le_sup_right.trans eq.ge)
        · have ht' := inf_eq_left.mp he'
          have eq := hm x V y h.le
          rw [inf_comm V y, ← e, sup_inf_self, sup_comm x V, inf_eq_right.mpr
            (show y ≤ V ⊔ x from hy'.trans (sup_le ht' le_sup_left))] at eq
          exact h.ne eq
      have hyv : ¬y ≤ V := by
        intro h'
        rw [inf_eq_left.mpr hxv, inf_eq_left.mpr h'] at e
        exact h.ne e
      simp [hxv,hyv]
    · have hr' := hs _ (ht _ hx _ hV).2 _ (ht _ hy _ hV).2 inf_le_right e
      have imp : y ≤ V → x ≤ V := fun h' => h.le.trans h'
      split_ifs <;> first | omega | tauto

theorem compl (x : O) (hx : x ∈ T) (S : Finset Z) :
    ∃ y ∈ T, x ⊓ y = ⊥ ∧ S.sup a ≤ x ⊔ y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊥, hb, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨y,hy,hxy,hS⟩ := ih
    rw [Finset.sup_insert]
    have hI := (ht _ (ha i).1 _ (ht _ hx _ hy).1).2
    rcases (ha i).2.2 _ hI inf_le_left with e|e
    · refine ⟨y ⊔ a i,(ht _ hy _ (ha i).1).1,?_,
        sup_le (le_sup_right.trans le_sup_right) (hS.trans (sup_le_sup le_rfl le_sup_left))⟩
      have eq := hm y (a i) (x ⊔ y) le_sup_right
      rw [e, sup_bot_eq] at eq
      have hv : x ⊓ (y ⊔ a i) ≤ y :=
        (le_inf inf_le_right (inf_le_left.trans le_sup_left)).trans eq.ge
      exact bot_unique ((le_inf inf_le_left hv).trans hxy.le)
    · exact ⟨y,hy,hxy,sup_le (inf_eq_left.mp e) hS⟩
end RFOrd

theorem Conjectures.LanglandsBridges.RegularFlagOrdinarySemisimplicity : (by
  classical
  exact
    ∀ (k E O Z V : Type*) [Field k] [Lattice E] [BoundedOrder E]
      [Lattice O] [BoundedOrder O] [Group Z] [Fintype Z]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (mu : E → Submodule k V),
      let simple := (⊥ : E) ≠ ⊤ ∧ ∀ x : E, x = ⊥ ∨ x = ⊤
      mu ⊥ = ⊥ → mu ⊤ = ⊤ → Monotone mu →
      (∀ x y, x ≤ y → mu x = mu y → x = y) →
      (∀ (n : ℕ) (f : Fin (n + 1) → E), StrictMono f → n ≤ Module.finrank k V) ∧
      (Module.finrank k V = 1 → simple) ∧
      (simple →
        ∀ (s c : O) (T : Set O) (a : Z → O) (J : O → O),
          (∀ x y z : O, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) →
          ⊥ ∈ T → ⊤ ∈ T →
          (∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T ∧ x ⊓ y ∈ T) →
          (∀ z, a z ∈ T ∧ a z ≠ ⊥ ∧ ∀ x ∈ T, x ≤ a z → x = ⊥ ∨ x = a z) →
          Finset.univ.sup a = ⊤ →
          s ⊓ c = ⊥ → s ⊔ c = ⊤ →
          (∀ x y, x ≤ y → y ≤ s → J x ≤ J y) →
          (∀ x, x ≤ s → J x ∈ T ∧ J x ⊓ s = x ∧ J x = x ⊔ (J x ⊓ c)) →
          (∀ (n : ℕ) (f : Fin (n + 1) → O),
            StrictMono f → (∀ i, f i ≤ s) → n ≤ Fintype.card Z) ∧
          (∀ x, x ≤ s → ∃ y : O, x ⊓ y = ⊥ ∧ x ⊔ y = s))) := by
  classical
  intro k E O Z V _ _ _ _ _ _ _ _ _ _ mu simple hbot htop hmon href
  let r := fun x : E => Module.finrank k (mu x)
  have hr : StrictMono r := by
    intro x y h
    exact Submodule.finrank_lt_finrank_of_lt ((hmon h.le).lt_of_ne
      (fun e => h.ne (href x y h.le e)))
  have hb : r ⊥ = 0 := by simp [r, hbot]
  have ht : r ⊤ = Module.finrank k V := by unfold r; rw [htop]; simp
  refine ⟨fun n f hf => RFOrd.length (fun i => r (f i)) (hr.comp hf)
    (fun i => (hr.monotone le_top).trans ht.le), ?_, ?_⟩
  · intro hd
    rw [hd] at ht
    refine ⟨fun e => by rw [e,ht] at hb; contradiction, ?_⟩
    intro x
    by_cases e : x = ⊥
    · exact Or.inl e
    right
    by_contra h
    have h1 := hr (bot_lt_iff_ne_bot.mpr e)
    have h2 := hr (lt_top_iff_ne_top.mpr h)
    omega
  intro _ s c T a J hm hB _ hT ha ht' hsc _ hJ hJ'
  constructor
  · intro n f hf hs
    obtain ⟨q,hq,hqq⟩ := RFOrd.rank T a hm hB hT ha Finset.univ
    rw [ht'] at hqq
    refine RFOrd.length (fun i => q (J (f i))) ?_ (fun i => by simpa using hq (J (f i)))
    intro i j hij
    apply hqq _ (hJ' _ (hs i)).1 _ (hJ' _ (hs j)).1 le_top
    refine (hJ _ _ (hf hij).le (hs j)).lt_of_ne ?_
    intro e
    exact (hf hij).ne <| (hJ' _ (hs i)).2.1.symm.trans
      ((congrArg (fun x => x ⊓ s) e).trans (hJ' _ (hs j)).2.1)
  · intro x hx
    obtain ⟨hz,he,hz'⟩ := hJ' x hx
    obtain ⟨y,_,hy,hu⟩ := RFOrd.compl T a hm hB hT ha _ hz Finset.univ
    rw [ht'] at hu
    let z := (J x ⊓ c) ⊔ y
    have hz1 : z ⊓ J x = J x ⊓ c := by
      unfold z
      rw [← hm _ _ _ inf_le_left, inf_comm y, hy, sup_bot_eq]
    have hz2 : x ⊔ z = ⊤ := by
      unfold z
      rw [← sup_assoc, ← hz']
      exact top_unique hu
    refine ⟨z ⊓ s, ?_, by rw [hm _ _ _ hx, hz2, top_inf_eq]⟩
    have hxx : x ≤ J x := he.ge.trans inf_le_left
    have hh : x ⊓ (z ⊓ s) ≤ z ⊓ J x := le_inf
      (inf_le_right.trans inf_le_left) (inf_le_left.trans hxx)
    rw [hz1] at hh
    exact bot_unique ((le_inf (inf_le_left.trans hx) (hh.trans inf_le_right)).trans hsc.le)
