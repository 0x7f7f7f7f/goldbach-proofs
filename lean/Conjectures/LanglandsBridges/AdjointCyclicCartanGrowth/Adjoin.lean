import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts

noncomputable section
open scoped Classical
namespace ACG
namespace Adjoin

variable {A : Type} {N : A → A → Prop} {x : A}

/-- The part after a letter below x remains strictly below x. -/
private theorem tail_avoid (hp : Poset N) (hu : ∀ y, N x y ∨ N y x)
    {a : A} {l : List A} (ha : N a x) (hn : normal N (a :: l)) : x ∉ l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have hxb : ¬ N x b := fun h => List.IsChain.rel hn (hp.trans ha h)
    have hb := (hu b).resolve_left hxb
    have hne : x ≠ b := by
      intro he
      subst b
      exact hxb hb
    exact fun h => (List.mem_cons.mp h).elim hne (ih hb (List.IsChain.of_cons hn))

variable [DecidableEq A]

private theorem erase_normal (hp : Poset N) (hu : ∀ y, N x y ∨ N y x)
    {l : List A} (hn : normal N l) : normal N (l.erase x) ∧ x ∉ l.erase x := by
  induction l with
  | nil => simp [normal]
  | cons a l ih =>
    by_cases ha : a = x
    · subst a
      rw [List.erase_cons_head]
      exact ⟨List.IsChain.of_cons hn, tail_avoid hp hu ((hu x).elim id id) hn⟩
    rw [List.erase_cons_tail (by simpa using ha)]
    obtain ⟨hn', hx⟩ := ih (List.IsChain.of_cons hn)
    refine ⟨?_, fun h => (List.mem_cons.mp h).elim (Ne.symm ha) hx⟩
    cases l with
    | nil => simp [normal]
    | cons b l =>
      by_cases hb : b = x
      · subst b
        rw [List.erase_cons_head]
        cases l with
        | nil => simp [normal]
        | cons c l =>
          have hxa := (hu a).resolve_right (List.IsChain.rel hn)
          have htail := List.IsChain.of_cons hn
          exact List.isChain_cons_cons.mpr ⟨fun hac => List.IsChain.rel htail (hp.trans hxa hac),
            List.IsChain.of_cons htail⟩
      · rw [List.erase_cons_tail (by simpa using hb)] at hn' ⊢
        exact List.isChain_cons_cons.mpr ⟨List.IsChain.rel hn, hn'⟩

private theorem restore {l : List A} (hx : x ∈ l) :
    (l.erase x).insertIdx (l.idxOf x) x = l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases ha : a = x
    · subst a
      simp
    have hn := (List.mem_cons.mp hx).resolve_left (Ne.symm ha)
    simp [ha, ih hn]

private theorem only_smaller {J : Finset A} {l : List A} (hx : x ∉ J)
    (ho : only (insert x J) l) : only J l ↔ x ∉ l := by
  refine ⟨fun h hm => hx (h (List.mem_toFinset.mpr hm)), ?_⟩
  intro hm y hy
  exact Finset.mem_of_mem_insert_of_ne (ho hy) (fun he => hm (he ▸ List.mem_toFinset.mp hy))

private abbrev NW (N : A → A → Prop) (J : Finset A) (n : ℕ) :=
  {l : List A // l.length = n ∧ only J l ∧ normal N l}

private theorem nw_finite [Fintype A] (N : A → A → Prop) (J : Finset A) (n : ℕ) :
    Finite (NW N J n) := by
  have h : {l : List A | l.length = n ∧ only J l ∧ normal N l}.Finite :=
    (List.finite_length_eq A n).subset (fun _ hl => hl.1)
  exact h.to_subtype

end Adjoin

open Adjoin
variable {A : Type} [Fintype A] [DecidableEq A]

theorem numN_mono (N : A → A → Prop) {J L : Finset A} (h : J ⊆ L) (n : ℕ) :
    numN N J n ≤ numN N L n := by
  let _ := nw_finite N L n
  let f (w : NW N J n) : NW N L n :=
    ⟨w.val, w.property.1, Finset.Subset.trans w.property.2.1 h, w.property.2.2⟩
  exact Nat.card_le_card_of_injective f (fun _ _ he =>
    Subtype.ext (congrArg (fun w : NW N L n => w.val) he))

/-- Adjoining a universally comparable letter contributes at most one
marked position to each of the shorter normal words. -/
theorem numN_add {N : A → A → Prop} {S : Finset A} (hp : Poset N) (hu : universal N S)
    (J : Finset A) {x : A} (hx : x ∉ S) (hx' : x ∉ J) (n : ℕ) :
    numN N (insert x J) (n + 1) ≤ numN N J (n + 1) + (n + 1) * numN N J n := by
  let _ := nw_finite N J n
  let _ := nw_finite N J (n + 1)
  let T := NW N J (n + 1) ⊕ Fin (n + 1) × NW N J n
  let decode : T → List A := Sum.elim Subtype.val (fun p => p.2.val.insertIdx p.1.val x)
  have hcover : ∀ w : NW N (insert x J) (n + 1), ∃ t : T, decode t = w.val := by
    rintro ⟨l, hlen, ho, hn⟩
    by_cases hm : x ∈ l
    · obtain ⟨hn', hxm⟩ := erase_normal hp (hu x hx) hn
      have ho' : only (insert x J) (l.erase x) := by
        intro y hy
        exact ho (List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hy)))
      have hlen' : (l.erase x).length = n := by rw [List.length_erase_of_mem hm, hlen]; rfl
      have hidx : l.idxOf x < n + 1 := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hm
      exact ⟨.inr (⟨l.idxOf x, hidx⟩, ⟨_, hlen', (only_smaller hx' ho').mpr hxm, hn'⟩), restore hm⟩
    · exact ⟨.inl ⟨l, hlen, (only_smaller hx' ho).mpr hm, hn⟩, rfl⟩
  choose f hf using hcover
  have hinj : Function.Injective f := by
    intro w v he
    exact Subtype.ext ((hf w).symm.trans ((congrArg decode he).trans (hf v)))
  have hc := Nat.card_le_card_of_injective f hinj
  unfold T at hc
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin] at hc
  exact hc

end ACG
