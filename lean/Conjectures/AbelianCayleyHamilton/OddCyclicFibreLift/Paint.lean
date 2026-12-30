import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen.Switching

-- Generalized from roadtoagi's HamSix.Horizontal, using roadtoagi's HamOdd switching lemmas.
open Equiv
namespace Fibre
def arc {A : Type} [AddCommGroup A] {t : ℕ} (a : A) (p : Fin t → Perm A) : Option (Fin t) → A → A
  | none, x => x+a
  | some i, x => p i x

open HamOdd HamDecomp SimpleGraph

section
variable {A : Type} [AddCommGroup A] {t : ℕ} {τ : A} {p : Fin t → Perm A}
    {M : Fin t → A → Prop}

private def ArcUnique (a : A) (p : Fin t → Perm A) : Prop :=
  ∀ c d x y, s(x,arc a p c x) = s(y,arc a p d y) → c = d ∧ x = y

private def Legal (τ : A) (p : Fin t → Equiv.Perm A) (M : Fin t → A → Prop) : Prop :=
  (∀ i x, M i x → p i x + τ = p i (x+τ)) ∧
  (∀ i x, M i x → ¬M i (x+τ)) ∧
  (∀ i j x y z, M i x → M j y → (x=z ∨ p i x=z) →
    (y=z ∨ p j y=z) → i=j ∧ x=y)

private def panel (τ : A) (p : Fin t → Equiv.Perm A) (i : Fin t) (x : A) :
    Tile (A) (Option (Fin t)) :=
  ⟨x,p i x,(fun t => t+τ) x,(fun t => t+τ) (p i x),some i,none⟩

private lemma ArcUnique.same_edge (hu : ArcUnique τ p) (c d : Option (Fin t)) (x y : A) :
    s(x,arc τ p c x) = s(y,arc τ p d y) ↔ c = d ∧ x = y := by
  exact ⟨hu _ _ _ _,fun ⟨h,e⟩ => by rw [h,e]⟩

private lemma Legal.classify (leg : Legal τ p M) (hu : ArcUnique τ p) {i : Fin t} {x : A}
    (hm : M i x) (c : Option (Fin t)) (u : A) :
    (panel τ p i x).touch u (arc τ p c u) ↔
      (c = some i ∧ (u = x ∨ u = (fun t => t+τ) x)) ∨
      (c = none ∧ (u = x ∨ u = p i x)) := by
  rw [Tile.touch_iff]
  simp only [panel]
  have ha := hu.same_edge c (some i) u x
  have hb := hu.same_edge c (some i) u ((fun t => t+τ) x)
  have hc := hu.same_edge c none u x
  have hd := hu.same_edge c none u (p i x)
  simp only [arc] at ha hb hc hd ⊢
  rw [leg.1 _ _ hm,ha,hb,hc]
  rw [← leg.1 _ _ hm,hd]
  tauto

private lemma Legal.same_mark (leg : Legal τ p M) (hu : ArcUnique τ p)
    {i j : Fin t} {x y : A} (hi : M i x) (hj : M j y)
    (c : Option (Fin t)) (u : A)
    (a : (panel τ p i x).touch u (arc τ p c u))
    (b : (panel τ p j y).touch u (arc τ p c u)) : i = j ∧ x = y := by
  rw [leg.classify hu hi] at a
  rw [leg.classify hu hj] at b
  cases c with
  | none =>
    simp only [reduceCtorEq,false_and,true_and,false_or] at a b
    exact leg.2.2 i j x y u hi hj (a.imp Eq.symm Eq.symm) (b.imp Eq.symm Eq.symm)
  | some t =>
    simp only [Option.some.injEq,reduceCtorEq,false_and,or_false] at a b
    obtain ⟨rfl,a⟩ := a
    obtain ⟨rfl,b⟩ := b
    refine ⟨rfl,?_⟩
    rcases a with a|a <;> rcases b with b|b
    · exact a.symm.trans b
    · exact (leg.2.1 _ _ hj ((a.symm.trans b) ▸ hi)).elim
    · exact (leg.2.1 _ _ hi ((b.symm.trans a) ▸ hj)).elim
    · exact add_right_cancel (a.symm.trans b)

private lemma Legal.unique (leg : Legal τ p M) (hu : ArcUnique τ p)
    {i j : Fin t} {x y : A} (hi : M i x) (hj : M j y)
    (u v : A) (a : (panel τ p i x).touch u v)
    (b : (panel τ p j y).touch u v) : i = j ∧ x = y := by
  have reprEdge : ∃ c w, s(u,v) = s(w,arc τ p c w) := by
    rw [Tile.touch_iff] at a
    simp only [panel] at a
    rcases a with a|a|a|a
    · exact ⟨some i,x,a⟩
    · exact ⟨some i,(fun t => t+τ) x,by rw [leg.1 _ _ hi] at a; exact a⟩
    · exact ⟨none,x,a⟩
    · exact ⟨none,p i x,a⟩
  obtain ⟨c,w,e⟩ := reprEdge
  apply leg.same_mark hu hi hj c w
  · rwa [Tile.touch_iff,e,← Tile.touch_iff] at a
  · rwa [Tile.touch_iff,e,← Tile.touch_iff] at b

end

theorem paint {A : Type} [AddCommGroup A] [Fintype A] {t : ℕ} (a : A)
    (p : Fin t → Perm A) (G : SimpleGraph A) (M : Fin t → A → Prop)
    (hit : ∀ x c d, arc a p c x = arc a p d x → c = d)
    (back : ∀ x c d, arc a p c (arc a p d x) ≠ x)
    (graph : ∀ x y, G.Adj x y ↔ ∃ c, arc a p c x = y ∨ arc a p c y = x)
    (comm : ∀ i x, p i x + a = p i (x+a))
    (noc : ∀ i x, M i x → ¬ M i (x+a))
    (sep : ∀ i j x y z, M i x → M j y → (x=z ∨ p i x=z) →
          (y=z ∨ p j y=z) → i=j ∧ x=y)
    (hh : ∀ i, ∀ f : A → ℤ, (∀ x, ¬ M i x → ¬ M i (x-a) → f x = f (p i x)) →
        (∀ x, M i x → f x = f (x+a)) → (∀ x, M i x → f (p i x) = f (p i x+a)) →
        ∀ x y, f x = f y)
    (hv : ∀ f : A → ℤ, (∀ x, (∀ i y, M i y → y ≠ x ∧ p i y ≠ x) → f x = f (x+a)) →
      (∀ i x, M i x → f x = f (p i x)) →
      (∀ i x, M i x → f (x+a) = f (p i x+a)) → ∀ x y, f x = f y) :
    HamDecomp.PermDecomp G (t+1) := by
  classical
  have hu : ArcUnique a p := by
    intro c d x y e
    rcases Sym2.eq_iff.mp e with ⟨rfl,u⟩|⟨u,v⟩
    · exact ⟨hit _ _ _ u,rfl⟩
    · exact (back x d c (by rw [v,u.symm])).elim
  have inj (c : Option (Fin t)) : Function.Injective (arc a p c) := by
    cases c with
    | none => exact fun _ _ e => add_right_cancel e
    | some i => exact (p i).injective
  obtain ⟨F,ha⟩ := paint_by_arcs (arc a p) (fun c => Finite.surjective_of_injective (inj c))
    inj hit back graph
  have legal : Legal a p M := ⟨fun i x _ => comm i x, noc, sep⟩
  let I := {u : Fin t × (A) // M u.1 u.2}
  let r : I → Tile (A) (Option (Fin t)) := fun u => panel a p u.val.1 u.val.2
  have ready : ∀ t, (r t).painted F (r t).h (r t).v := by
    rintro ⟨⟨i,x⟩,hx⟩
    refine ⟨ha (some i) x,?_,ha none x,ha none (p i x)⟩
    change (F.factor (some i)).Adj ((fun t => t+a) x) ((fun t => t+a) (p i x))
    dsimp only
    rw [legal.1 i x hx]
    exact ha (some i) _
  have dis : ∀ i j x y, (r i).touch x y → (r j).touch x y → i = j := by
    rintro ⟨⟨i,z⟩,hz⟩ ⟨⟨j,w⟩,hw⟩ x y a b
    obtain ⟨e,u⟩ := legal.unique hu (i:=i) (j:=j) (x:=z) (y:=w) hz hw x y a b
    exact Subtype.ext (Prod.ext e u)
  obtain ⟨E,done,keep⟩ := flip_all F r ready dis
  have changed (i) (x) (m : M i x) :
      (panel a p i x).painted E none (some i) := done ⟨(i,x),m⟩
  have unchanged (c : Option (Fin t)) (x : A)
      (h : ∀ i y, M i y → ¬ ((c = some i ∧ (x = y ∨ x = (fun t => t+a) y)) ∨
        (c = none ∧ (x = y ∨ x = p i y)))) : (E.factor c).Adj x (arc a p c x) := by
    refine ⟨(ha c x).1,(keep x (arc a p c x) ?_).trans (ha c x).2⟩
    rintro ⟨⟨i,y⟩,m⟩ ht
    exact h i y m ((legal.classify hu (i:=i) (x:=y) m c x).mp ht)
  apply E.perm (finSuccEquiv t)
  intro c
  apply int_connected
  intro f hf
  cases c with
  | none =>
    apply hv f
    · intro x h
      apply hf
      apply unchanged none x
      intro i y m eq
      rcases eq with ⟨e,_⟩|⟨_,e|e⟩
      · cases e
      · exact (h i y m).1 e.symm
      · exact (h i y m).2 e.symm
    · exact fun i x m => hf _ _ (changed i x m).1
    · intro i x m
      exact hf _ _ (changed i x m).2.1
  | some i =>
    apply hh i f
    · intro x n h
      apply hf
      apply unchanged (some i) x
      intro j y m eq
      rcases eq with ⟨e,u⟩|⟨e,_⟩
      · obtain rfl := Option.some.inj e
        rcases u with rfl|u
        · exact n m
        · exact h ((show y=x-a from (eq_sub_iff_add_eq.mpr u.symm)) ▸ m)
      · cases e
    · exact fun x m => hf _ _ (changed i x m).2.2.1
    · exact fun x m => hf _ _ (changed i x m).2.2.2

end Fibre
