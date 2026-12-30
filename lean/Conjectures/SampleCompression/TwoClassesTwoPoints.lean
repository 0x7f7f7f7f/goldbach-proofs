import Mathlib
-- Source: https://www.goldbach.tech/problems/sample-compression/?lang=zh&lemma=L-sample-compression-two-classes-three-points
-- A singleton scheme on complemented labels supplies a valid representative for the common labels.

namespace SC22
open Classical
noncomputable section
variable {X : Type}
abbrev Pt (X : Type) := X × Bool
abbrev Dec (X : Type) := Finset (X × Bool) → X → Bool
def fits (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
  ∀ p ∈ S, f p.1 = p.2
def real (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
  ∃ f ∈ H, fits f S
def proper (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
  ∀ S, real H S → D S ∈ H ∧ fits (D S) S
def scheme (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) (k : ℕ) : Prop :=
  proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
def has (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
def ok (f : X → Bool) (p : X × Bool) : Prop := f p.1 = p.2
def wins (D : Dec X) (p : X × Bool) (S : Finset (X × Bool)) : Prop := p ∈ S ∧ fits (D {p}) S

def key (a b : X → Bool) (p : Pt X) : Prop := ok b p ∧ ¬ok a p

structure Rules (A : Set (X → Bool)) (D : Dec X) (b : X → Bool) (F : Dec X) : Prop where
  nil : F ∅ = D ∅
  both : ∀ p q : Pt X, p ≠ q → key (D ∅) b p → ok b q →
    F {p,q} = if real A {p,q} ∧ ok (D ∅) q ∧ ¬ ok (D {p}) q ∧ ok (D {q}) p then D {q} else b
  clash : ∀ p q : Pt X, p ≠ q → ok b p → ok b q →
    ¬ ok (D {p}) q → ¬ ok (D {q}) p → F {p,q} = b
  top : ∀ p q : Pt X, p ≠ q → real A {p,q} → key (D ∅) b p → ¬ ok b q →
    ok (D {p}) q → F {p,q} = D {p}
  force : ∀ p q : Pt X, p ≠ q → real A {p,q} → ¬ key (D ∅) b p →
    ok (D {p}) q → ¬ ok (D {q}) p → F {p,q} = D {p}
  win : ∀ p q : Pt X, p ≠ q → real A {p,q} → ¬ key (D ∅) b p → ¬ key (D ∅) b q →
    ok (D {p}) q → ok (D {q}) p → F {p,q} = D {p} ∨ F {p,q} = D {q}
  first : ∀ p q : Pt X, p ≠ q → real A {p,q} → ¬ ok (D ∅) p → ¬ ok b p →
    ok (D ∅) q → ok (D {p}) q → F {p,q} = D {p}

end
end SC22

namespace SC22
open Classical
noncomputable section
variable {X : Type} {A B : Set (X → Bool)} {D E : Dec X} {p q : Pt X} {S : Finset (Pt X)}
def rank (a b : X → Bool) (p : Pt X) : ℕ :=
  if key a b p then 2 else if ok a p then 0 else 1
def emit (D : Dec X) (b : X → Bool) (S : Finset (Pt X)) (p : Pt X) : X → Bool :=
  if key (D ∅) b p ∧ fits b S then b else D {p}
def best (D : Dec X) (b : X → Bool) (S : Finset (Pt X)) (p : Pt X) : Prop :=
  wins D p S ∧ ∀ q, wins D q S → rank (D ∅) b q ≤ rank (D ∅) b p
def decode (A B : Set (X → Bool)) (D E : Dec X) (S : Finset (Pt X)) : X → Bool :=
  if S = ∅ then D ∅ else
  if S.card = 1 ∧ real B S then E S else
  if h : real A S ∧ ∃ p, best D (E ∅) S p then emit D (E ∅) S h.2.choose else
  if fits (E ∅) S then E ∅ else
  if h : real (A ∪ B) S then h.choose else D ∅
theorem subreal (h : real A S) {T : Finset (Pt X)} (ht : T ⊆ S) : real A T := by
  obtain ⟨f,hf,w⟩ := h
  exact ⟨f,hf,fun p hp => w p (ht hp)⟩

end
end SC22

namespace SC22
open Classical
noncomputable section
variable {X : Type} {A B : Set (X → Bool)} {D E : Dec X} {p q : Pt X} {S : Finset (Pt X)}

theorem getBest (b : X → Bool) (h : ∃ p, wins D p S) : ∃ p, best D b S p := by
  let W := S.filter fun p => fits (D {p}) S
  have hw : W.Nonempty := by
    obtain ⟨p,hp⟩ := h
    exact ⟨p, Finset.mem_filter.mpr hp⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image W (rank (D ∅) b) hw
  exact ⟨p,Finset.mem_filter.mp hp, fun q hq => hmax q (Finset.mem_filter.mpr hq)⟩

theorem dtwo (hpq : p ≠ q) : ({p,q} : Finset (Pt X)).card = 2 := by simp [hpq]
theorem onpair (f : X → Bool) (p q : Pt X) :
    fits f {p,q} ↔ ok f p ∧ ok f q := by simp [fits,ok]

theorem miss {T : Finset (Pt X)} (hc : T.card = 2) (hf : fits (E ∅) T)
    (h : real A T → ∀ u, ¬wins D u T) : decode A B D E T = E ∅ := by
  have ht : T ≠ ∅ := by intro w; simp [w] at hc
  rw [decode,ite_eq_right ht,ite_eq_right (by simp [hc]),dite_eq_right,ite_eq_left hf]
  rintro ⟨ha,u,hu⟩
  exact h ha u hu.1

theorem pick (hd : scheme A D 1) (B : Set (X → Bool)) (E : Dec X)
    (hne : p ≠ q) (h : real A {p,q}) (x : ok (D {p}) q) :
    decode A B D E {p,q} = emit D (E ∅) {p,q} p ∨
     (ok (D {q}) p ∧ rank (D ∅) (E ∅) p ≤ rank (D ∅) (E ∅) q ∧
      decode A B D E {p,q} = emit D (E ∅) {p,q} q) := by
  have hp : p ∈ ({p,q} : Finset (Pt X)) := by simp
  have hw : wins D p {p,q} :=
    ⟨hp,(onpair _ _ _).mpr ⟨(hd.1 _ (subreal h (Finset.singleton_subset_iff.mpr hp))).2 p (by simp),x⟩⟩
  have h' : real A {p,q} ∧ ∃ u, best D (E ∅) {p,q} u := ⟨h,getBest _ ⟨p,hw⟩⟩
  have hu := h'.2.choose_spec
  rw [decode,ite_eq_right (by simp),ite_eq_right (by simp [dtwo hne]),dite_eq_left h']
  rcases Finset.mem_insert.mp hu.1.1 with he|he
  · left; rw [he]
  · right
    have hq := Finset.mem_singleton.mp he
    have h1 := hu.1.2
    have h2 := hu.2 p hw
    rw [hq] at h1 h2 ⊢
    exact ⟨h1 p hp,h2,rfl⟩

end
end SC22

namespace SC22
open Classical
noncomputable section
variable {X : Type} {A B : Set (X → Bool)} {D E : Dec X} {p q : Pt X} {S : Finset (Pt X)}

theorem clashRule (ne : p ≠ q) (bp : ok (E ∅) p) (bq : ok (E ∅) q)
    (x : ¬ ok (D {p}) q) (y : ¬ ok (D {q}) p) : decode A B D E {p,q} = E ∅ := by
  apply miss (dtwo ne) ((onpair _ _ _).mpr ⟨bp,bq⟩)
  rintro _ u ⟨hu,hf⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact x (hf _ (by simp))
  · exact y (hf _ (by simp))

theorem upKey {a b : X → Bool} (k : key a b p) (h : rank a b p ≤ rank a b q) : key a b q := by
  by_contra bad
  simp [rank,k,bad] at h
  split at h <;> omega

theorem rulesOf (hd : scheme A D 1) (B : Set (X → Bool)) (E : Dec X) :
    Rules A D (E ∅) (decode A B D E) where
  nil := by simp [decode]
  clash := fun _ _ => clashRule
  both := by
    intro p q ne k bq
    have f : fits (E ∅) {p,q} := (onpair _ _ _).mpr ⟨k.1,bq⟩
    by_cases h : real A {p,q}
    · by_cases x : ok (D {p}) q
      · rw [ite_eq_right (fun r => r.2.2.1 x)]
        rcases pick hd B E ne h x with r | ⟨_,h',r⟩
        · simp [r,emit,k,f]
        · simp [r,emit,upKey k h',f]
      · by_cases y : ok (D {q}) p
        · have h' : real A {q,p} := by rwa [Finset.pair_comm]
          have r := (pick hd B E ne.symm h' y).resolve_right (fun t => x t.1)
          rw [Finset.pair_comm] at r
          by_cases w : ok (D ∅) q
          · rw [ite_eq_left ⟨h,w,x,y⟩,r,emit,ite_eq_right (fun z => z.1.2 w)]
          · rw [ite_eq_right (fun z => w z.2.1),r,emit,ite_eq_left ⟨⟨bq,w⟩,f⟩]
        · rw [ite_eq_right (fun z => y z.2.2.2)]
          exact clashRule ne k.1 bq x y
    · rw [ite_eq_right (fun z => h z.1)]
      exact miss (dtwo ne) f (fun u => (h u).elim)
  top := by
    intro p q ne h k bq x
    have r := (pick hd B E ne h x).resolve_right (fun t => bq (upKey k t.2.1).1)
    rw [r,emit,ite_eq_right (fun z => bq (z.2 q (by simp)))]
  force := by
    intro p q ne h k x y
    have r := (pick hd B E ne h x).resolve_right (fun t => y t.1)
    simp [r,emit,k]
  win := by
    intro p q ne h k l x _
    rcases pick hd B E ne h x with r|⟨_,_,r⟩
    · exact Or.inl (by simp [r,emit,k])
    · exact Or.inr (by simp [r,emit,l])
  first := by
    intro p q ne h ap bp aq x
    have k : ¬ key (D ∅) (E ∅) p := fun z => bp z.1
    have l : ¬ key (D ∅) (E ∅) q := fun z => z.2 aq
    rcases pick hd B E ne h x with r|⟨_,w,_⟩
    · simp [r,emit,k]
    · simp [rank,k,l,ap,aq] at w

end
end SC22

namespace SC22
open Classical
noncomputable section

theorem dproper {X : Type} {A B : Set (X → Bool)} {D E : Dec X}
    (d : scheme A D 1) (e : scheme B E 1) (ha : A.Nonempty) (hb : B.Nonempty) :
    proper (A ∪ B) (decode A B D E) := by
  have ha0 : real A ∅ := ⟨ha.choose, ha.choose_spec, by simp [fits]⟩
  have hb0 : real B ∅ := ⟨hb.choose, hb.choose_spec, by simp [fits]⟩
  have eb := (e.1 ∅ hb0).1
  intro S hr
  unfold decode
  split
  next h =>
    subst S
    exact ⟨Or.inl (d.1 ∅ ha0).1, (d.1 ∅ ha0).2⟩
  next =>
    split
    next h =>
      exact ⟨Or.inr (e.1 S h.2).1, (e.1 S h.2).2⟩
    next =>
      split
      next hx =>
        have hw := hx.2.choose_spec.1
        unfold emit
        split
        next h => exact ⟨Or.inr eb, h.2⟩
        next =>
          have hs : real A {hx.2.choose} := subreal hx.1 (Finset.singleton_subset_iff.mpr hw.1)
          exact ⟨Or.inl (d.1 _ hs).1, hw.2⟩
      next =>
        split
        next h => exact ⟨Or.inr eb, h⟩
        next =>
          exact hr.choose_spec

theorem dsingle {X : Type} {A B : Set (X → Bool)} {D E : Dec X}
    (S : Finset (Pt X)) (hs : S.card = 1) (hr : real B S) :
    decode A B D E S = E S := by
  have hn : S ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at hs
    omega
  simp [decode,hn,hs,hr]

end
end SC22

namespace SC22
open Classical
noncomputable section

variable {X : Type} {H : Set (X → Bool)} {D : Dec X}

private def oppositePt (i : Pt X) : Pt X := (i.1, !i.2)

private theorem opp_ok {f : X → Bool} {i : Pt X} :
    ok f (oppositePt i) ↔ ¬ ok f i := by
  change f i.1 = (!i.2) ↔ ¬ f i.1 = i.2
  cases f i.1 <;> cases i.2 <;> decide

private theorem cp_witness (hd : scheme H D 1) {S : Finset (Pt X)}
    (hr : real H S) (hf : ¬ fits (D ∅) S) :
    ∃ i ∈ S, fits (D {i}) S := by
  obtain ⟨T,hT,hc,hw⟩ := hd.2 S hr
  have ht : T ≠ ∅ := by
    intro he
    rw [he] at hw
    exact hf hw
  have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  exact ⟨i, hT (Finset.mem_singleton_self _), hw⟩

private theorem cp_root {C : Finset (Pt X)} (hd : scheme H D 1)
    (ha : fits (D ∅) C) (hne : H.Nonempty) {i : Pt X} (hi : i ∈ C) :
    D {i} ∈ H ∧ ok (D {i}) i := by
  obtain ⟨h,hh⟩ := hne
  have h0 := (hd.1 ∅ ⟨h,hh, by simp [fits]⟩).1
  have hr : real H {i} := ⟨D ∅,h0, by simpa [fits] using ha i hi⟩
  obtain ⟨h₁,h₂⟩ := hd.1 {i} hr
  exact ⟨h₁,h₂ _ (Finset.mem_singleton_self _)⟩

theorem complement (hd : scheme H D 1) {C : Finset (Pt X)} (hne : C.Nonempty)
    (ha : fits (D ∅) C) (hx : ∃ h ∈ H, ∀ i ∈ C, ¬ ok h i)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ok (D {i}) j ∨ ok (D {j}) i) :
    ∃ i ∈ C, fits (D {i}) C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    obtain ⟨h,hh,hmiss⟩ := hx
    have hr : real H (C.image oppositePt) := by
      refine ⟨h,hh,?_⟩
      intro p hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      exact opp_ok.mpr (hmiss x hx)
    have hf : ¬ fits (D ∅) (C.image oppositePt) := by
      intro hc
      obtain ⟨z,hz⟩ := hne
      exact opp_ok.mp (hc _ (Finset.mem_image_of_mem _ hz)) (ha _ hz)
    obtain ⟨b,hb,hbfit⟩ := cp_witness hd hr hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    by_contra hnone
    have hn : ¬ fits (D {i}) C := fun hfits => hnone ⟨i,hi,hfits⟩
    unfold fits at hn
    push Not at hn
    obtain ⟨j,hj,hij⟩ := hn
    have hneij : i ≠ j := by
      rintro rfl
      exact hij (cp_root hd ha ⟨h,hh⟩ hi).2
    have hji := (hpair i hi j hj hneij).resolve_left hij
    have hj' : j ∈ C.erase i := Finset.mem_erase.mpr ⟨hneij.symm,hj⟩
    have hsub := Finset.erase_subset i C
    obtain ⟨k,hk,hkfit⟩ := ih (C.erase i) (Finset.erase_ssubset hi) ⟨j,hj'⟩
      (fun p hp => ha p (hsub hp)) ⟨h,hh,fun p hp => hmiss p (hsub hp)⟩
      (fun p hp q hq => hpair p (hsub hp) q (hsub hq))
    have hki : ¬ ok (D {k}) i := by
      intro hok
      refine hnone ⟨k,hsub hk,?_⟩
      intro p hp
      by_cases hpi : p = i
      · subst p
        exact hok
      · exact hkfit p (Finset.mem_erase.mpr ⟨hpi,hp⟩)
    have hreal : real H {oppositePt i,j} := by
      refine ⟨D {k}, (cp_root hd ha ⟨h,hh⟩ (hsub hk)).1, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with hpi | hpj
      · subst p
        exact opp_ok.mpr hki
      · obtain rfl := Finset.mem_singleton.mp hpj
        exact hkfit _ hj'
    have hbad : ¬ fits (D ∅) {oppositePt i,j} := fun hf' =>
      opp_ok.mp (hf' _ (Finset.mem_insert_self _ _)) (ha i hi)
    obtain ⟨t,ht,hfit⟩ := cp_witness hd hreal hbad
    rcases Finset.mem_insert.mp ht with ht | ht
    · subst t
      exact opp_ok.mp (hbfit _ (Finset.mem_image_of_mem _ hj))
        (hfit j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · obtain rfl := Finset.mem_singleton.mp ht
      exact opp_ok.mp (hfit _ (Finset.mem_insert_self _ _)) hji

end
end SC22

namespace SC22
open Classical

theorem monotone {X : Type} {H : Set (X → Bool)} (h : has H 1) : has H 2 := by
  obtain ⟨D,hp,hc⟩ := h
  refine ⟨D,hp,?_⟩
  intro S hr
  obtain ⟨T,ht,hn,hf⟩ := hc S hr
  exact ⟨T,ht,by omega,hf⟩

theorem assemble {X : Type} {A B : Set (X → Bool)} {E F : Dec X}
    (he : scheme B E 1) (hf : proper (A ∪ B) F)
    (hs : ∀ S : Finset (Pt X), S.card = 1 → real B S → F S = E S)
    (ca : ∀ {S : Finset (Pt X)}, real A S → 2 ≤ S.card → ∃ T ⊆ S, T.card ≤ 2 ∧ fits (F T) S)
    (cb : ∀ {S : Finset (Pt X)}, fits (E ∅) S → 2 ≤ S.card → ∃ T ⊆ S, T.card ≤ 2 ∧ fits (F T) S) :
    has (A ∪ B) 2 := by
  refine ⟨F,hf,?_⟩
  intro S hr
  by_cases hsmall : S.card ≤ 2
  · exact ⟨S,Finset.Subset.refl S,hsmall,(hf S hr).2⟩
  obtain ⟨f,hfmem,hfit⟩ := hr
  rcases hfmem with hA | hB
  · exact ca ⟨f,hA,hfit⟩ (by omega)
  obtain ⟨T,ht,hn,hw⟩ := he.2 S ⟨f,hB,hfit⟩
  by_cases hz : T.card = 0
  · rw [Finset.card_eq_zero.mp hz] at hw
    exact cb hw (by omega)
  refine ⟨T,ht,by omega,?_⟩
  rw [hs T (by omega) ⟨f,hB,fun p hp => hfit p (ht hp)⟩]
  exact hw

end SC22

namespace SC22
open Classical
noncomputable section
variable {X : Type}

theorem coverRoot {A : Set (X → Bool)} {D F : Dec X} {b : X → Bool}
    (hcomp : scheme A D 1 → ∀ {C : Finset (Pt X)}, C.Nonempty → fits (D ∅) C →
      (∃ f ∈ A, ∀ i ∈ C, ¬ok f i) →
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → ok (D {i}) j ∨ ok (D {j}) i) →
      ∃ i ∈ C, fits (D {i}) C)
    (hA : scheme A D 1) (hr : Rules A D b F) {S : Finset (Pt X)}
    (h : fits b S) (hsize : 2 ≤ S.card) :
    ∃ T ⊆ S, T.card ≤ 2 ∧ fits (F T) S := by
  by_cases he : fits (D ∅) S
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rw [hr.nil]
    exact he
  obtain ⟨i, hi, hi0⟩ : ∃ i ∈ S, ¬ok (D ∅) i := by
    by_contra! hh
    exact he (fun p hp => hh p hp)
  by_contra hn
  have hbad : ∀ x ∈ S, ∀ y ∈ S, ¬fits (F {x,y}) S := by
    intro x hx y hy hg
    apply hn
    refine ⟨{x,y}, ?_, ?_, hg⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl|rfl <;> assumption
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
  let C := S.erase i
  have hc : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hzero
    have hcard : C.card = 0 := Finset.card_eq_zero.mpr hzero
    dsimp [C] at hcard
    rw [Finset.card_erase_of_mem hi] at hcard
    omega
  have hC : ∀ j ∈ C, j ≠ i ∧ j ∈ S := fun j hj => Finset.mem_erase.mp hj
  have hno : ∀ x ∈ S, ∀ y ∈ S, F {x,y} ≠ b := by
    intro x hx y hy heq
    apply hbad x hx y hy
    rw [heq]
    exact h
  have hh : ∀ j ∈ C, (real A {i,j} ∧ ok (D ∅) j ∧ ¬ok (D {i}) j ∧ ok (D {j}) i)
      ∧ F {i,j} = D {j} := by
    intro j hj
    obtain ⟨hne,hj'⟩ := hC j hj
    have hr' := hr.both i j hne.symm ⟨h i hi,hi0⟩ (h j hj')
    split at hr'
    · exact ⟨by assumption, hr'⟩
    · exact False.elim (hno i hi j hj' hr')
  have hiA : D {i} ∈ A := by
    obtain ⟨j,hj⟩ := hc
    obtain ⟨f,hf,hf'⟩ := (hh j hj).1.1
    refine (hA.1 {i} ?_).1
    refine ⟨f,hf,fun p hp => hf' p ?_⟩
    rw [Finset.mem_singleton.mp hp]
    exact Finset.mem_insert_self _ _
  have hpairs : ∀ j ∈ C, ∀ k ∈ C, j ≠ k → ok (D {j}) k ∨ ok (D {k}) j := by
    intro j hj k hk hne
    by_contra! hbad'
    have hj' := (hC j hj).2
    have hk' := (hC k hk).2
    exact hno j hj' k hk' (hr.clash j k hne (h j hj') (h k hk') hbad'.1 hbad'.2)
  obtain ⟨j,hj,hwin⟩ := hcomp hA hc (fun p hp => (hh p hp).1.2.1)
    ⟨D {i},hiA,fun p hp => (hh p hp).1.2.2.1⟩ hpairs
  apply hbad i hi j (hC j hj).2
  rw [(hh j hj).2]
  intro p hp
  by_cases hpi : p = i
  · subst p
    exact (hh j hj).1.2.2.2
  · exact hwin p (Finset.mem_erase.mpr ⟨hpi,hp⟩)

theorem aOnePoint {A : Set (X → Bool)} {D : Dec X}
    (hd : scheme A D 1) {S : Finset (Pt X)} (hs : real A S) :
    fits (D ∅) S ∨ ∃ p, wins D p S := by
  obtain ⟨T,ht,hc,hf⟩ := hd.2 S hs
  rcases Nat.eq_zero_or_pos T.card with he|he
  · rw [Finset.card_eq_zero.mp he] at hf
    exact Or.inl hf
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (show T.card=1 by omega)
    exact Or.inr ⟨p,ht (Finset.mem_singleton_self _),hf⟩

theorem coverA {A : Set (X → Bool)} {D F : Dec X} {b : X → Bool}
    (hA : scheme A D 1) (hr : Rules A D b F) {S : Finset (Pt X)}
    (h : real A S) (hsize : 2 ≤ S.card) :
    ∃ T ⊆ S, T.card ≤ 2 ∧ fits (F T) S := by
  by_cases hdef : fits (D ∅) S
  · exact ⟨∅,Finset.empty_subset _,by simp,by rw [hr.nil]; exact hdef⟩
  have pairSub (p q : Pt X) (hp : p ∈ S) (hq : q ∈ S) : ({p,q} : Finset (Pt X)) ⊆ S :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have pairReal (p q : Pt X) (hp : p ∈ S) (hq : q ∈ S) : real A {p,q} := by
    obtain ⟨f,hf,hfit⟩ := h
    exact ⟨f,hf,fun i hi => hfit i (pairSub p q hp hq hi)⟩
  have other (p : Pt X) (hp : p ∈ S) : ∃ q ∈ S, p ≠ q := by
    have hne : (S.erase p).Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hp]; omega)
    obtain ⟨q,hq⟩ := hne
    obtain ⟨hqp,hqm⟩ := Finset.mem_erase.mp hq
    exact ⟨q,hqm,hqp.symm⟩
  by_cases hk : ∃ p, wins D p S ∧ key (D ∅) b p
  · obtain ⟨p,⟨hp,hpfit⟩,hkey⟩ := hk
    by_cases hb : fits b S
    · obtain ⟨q,hq,hne⟩ := other p hp
      refine ⟨{p,q},pairSub p q hp hq,by simp [hne],?_⟩
      rw [hr.both p q hne hkey (hb q hq),ite_eq_right (fun hs => hs.2.2.1 (hpfit q hq))]
      exact hb
    · have hbad : ∃ q ∈ S, ¬ok b q := by
        by_contra! hno
        exact hb hno
      obtain ⟨q,hq,hbadq⟩ := hbad
      have hne : p ≠ q := fun he => hbadq (he ▸ hkey.1)
      refine ⟨{p,q},pairSub p q hp hq,by simp [hne],?_⟩
      rw [hr.top p q hne (pairReal p q hp hq) hkey hbadq (hpfit q hq)]
      exact hpfit
  obtain ⟨p,hp,hpfit⟩ := (aOnePoint hA h).resolve_left hdef
  have hpk : ¬key (D ∅) b p := fun he => hk ⟨p,⟨hp,hpfit⟩,he⟩
  have hres : real A (S.erase p) := by
    obtain ⟨f,hf,hfit⟩ := h
    exact ⟨f,hf,fun i hi => hfit i (Finset.mem_erase.mp hi).2⟩
  rcases aOnePoint hA hres with hroot|⟨q,hq,hqfit⟩
  · have hbad : ¬ok (D ∅) p := by
      intro he
      apply hdef
      intro r hr'
      by_cases heq : r=p
      · exact heq.symm ▸ he
      · exact hroot r (Finset.mem_erase.mpr ⟨heq,hr'⟩)
    have hb : ¬ok b p := fun he => hpk ⟨he,hbad⟩
    obtain ⟨q,hq,hne⟩ := other p hp
    refine ⟨{p,q},pairSub p q hp hq,by simp [hne],?_⟩
    rw [hr.first p q hne (pairReal p q hp hq) hbad hb
      (hroot q (Finset.mem_erase.mpr ⟨hne.symm,hq⟩)) (hpfit q hq)]
    exact hpfit
  · obtain ⟨hqp,hqm⟩ := Finset.mem_erase.mp hq
    have hne := hqp.symm
    refine ⟨{p,q},pairSub p q hp hqm,by simp [hne],?_⟩
    by_cases hqok : ok (D {q}) p
    · have hfull : fits (D {q}) S := by
        intro r hr'
        by_cases heq : r=p
        · exact heq.symm ▸ hqok
        · exact hqfit r (Finset.mem_erase.mpr ⟨heq,hr'⟩)
      have hqk : ¬key (D ∅) b q := fun he => hk ⟨q,⟨hqm,hfull⟩,he⟩
      rcases hr.win p q hne (pairReal p q hp hqm) hpk hqk (hpfit q hqm) hqok with he|he
      · exact he.symm ▸ hpfit
      · exact he.symm ▸ hfull
    · rw [hr.force p q hne (pairReal p q hp hqm) hpk (hpfit q hqm) hqok]
      exact hpfit

theorem result {X : Type} (A B : Set (X → Bool)) (ha : has A 1) (hb : has B 1) :
    has (A ∪ B) 2 := by
  rcases Set.eq_empty_or_nonempty A with hA | ha'
  · rw [hA,Set.empty_union]
    exact monotone hb
  rcases Set.eq_empty_or_nonempty B with hB | hb'
  · rw [hB,Set.union_empty]
    exact monotone ha
  obtain ⟨D,hd⟩ := ha
  obtain ⟨E,he⟩ := hb
  have hr := rulesOf hd B E
  refine assemble (A:=A) (B:=B) (E:=E) (F:=decode A B D E) he
    (dproper hd he ha' hb') ?_ ?_ ?_
  · intro S hs hreal
    exact dsingle (A:=A) (B:=B) (D:=D) (E:=E) S hs hreal
  · intro S hreal hs
    exact coverA hd hr hreal hs
  · intro S hfit hs
    exact coverRoot (A:=A) (D:=D) (complement (H:=A) (D:=D)) hd hr hfit hs

end
end SC22

theorem Conjectures.SampleCompression.TwoClassesTwoPoints : (by
  classical
  let fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) : Prop :=
    ∀ p ∈ S, f p.1 = p.2
  let real {X : Type} (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ f ∈ H, fits f S
  let proper {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool) : Prop :=
    ∀ S, real H S → D S ∈ H ∧ fits (D S) S
  let scheme {X : Type} (H : Set (X → Bool)) (D : Finset (X × Bool) → X → Bool)
      (k : ℕ) : Prop :=
    proper H D ∧ ∀ S, real H S → ∃ T ⊆ S, T.card ≤ k ∧ fits (D T) S
  let has {X : Type} (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool, scheme H D k
  exact ∀ (X : Type) [Finite X] (A B : Set (X → Bool)),
    has A 1 → has B 1 → has (A ∪ B) 2) := by
  classical
  exact fun _ _ A B ha hb => SC22.result A B ha hb
