import Mathlib
import Conjectures.FiveFlow.GirthTwelveOddnessSixEndpoint

set_option maxHeartbeats 400000 in

theorem Conjectures.FiveFlow.WeakOddnessSixFrontierAssembly : (by
  classical
  let K : Type := ZMod 5
  let ZI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) (x : V) : ℤ :=
    ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))
  let IntGood (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → ℤ) : Prop :=
    (∀ e : E, (1 : ℤ) ≤ |f e| ∧ |f e| ≤ (4 : ℤ)) ∧ ∀ v : V, ZI V E t h f v = (0 : ℤ)
  let BI (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
    ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ f : E → K, (∀ v : V, BI V E t h f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, (Cut V E t h S).card ≠ 1
  let Deg (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
  let Cubic (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ v : V, Deg V E t h v = 3
  let Circ2 (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
    ∀ v : V, (∑ e : E, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
    ∃ g : E → ZMod 2, (∃ e : E, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : E, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 V E t h g
  let CycConn (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ S : Finset V, HasCycle V E t h S →
      HasCycle V E t h ((Finset.univ : Finset V) \ S) → r ≤ (Cut V E t h S).card
  let GirthGe (V E : Type) [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
    ∀ g : E → ZMod 2, Circ2 V E t h g → (∃ e : E, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset E).filter (fun e : E => g e ≠ (0 : ZMod 2))).card
  let DegC (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (col : Fin 4) (v : V) : ℕ :=
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ t e = v)).card +
    ((Finset.univ : Finset E).filter (fun e : E => c e = col ∧ h e = v)).card
  let AdjF2 (V E : Type) (t h : E → V) (c : E → Fin 4) (x y : V) : Prop :=
    ∃ e : E, c e ≠ (1 : Fin 4) ∧ ((t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y))
  let CanonColor (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (c : E → Fin 4) (Z : Finset V) : Prop :=
    (∀ v : V, DegC V E t h c (1 : Fin 4) v = 1) ∧
    (∀ v : V, v ∉ Z → DegC V E t h c (2 : Fin 4) v = 1 ∧
      DegC V E t h c (0 : Fin 4) v + DegC V E t h c (3 : Fin 4) v = 1) ∧
    (∀ z ∈ Z, DegC V E t h c (2 : Fin 4) z = 0 ∧
      DegC V E t h c (0 : Fin 4) z = 1 ∧ DegC V E t h c (3 : Fin 4) z = 1) ∧
    (∀ e : E, c e = (0 : Fin 4) → ¬ (t e ∈ Z ↔ h e ∈ Z)) ∧
    (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, Relation.ReflTransGen (AdjF2 V E t h c) z₁ z₂ → z₁ = z₂)
  let Arc (V E : Type) (t h : E → V) (p q : E → Prop) (x y : V) : Prop :=
    ∃ e : E, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Alt (V E : Type) (t h : E → V) : Prop :=
    ∀ d : E, Relation.ReflTransGen (Arc V E t h (fun e => e ≠ d) (fun e => e ≠ d)) (h d) (t d)
  let DegIn (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (F : Finset E) (v : V) : ℕ :=
    (F.filter (fun e : E => t e = v)).card + (F.filter (fun e : E => h e = v)).card
  let FAdj (V E : Type) (t h : E → V) (F : Finset E) (x y : V) : Prop :=
    ∃ e ∈ F, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)
  let Comp (V E : Type) [Fintype V] (t h : E → V) (F : Finset E) (v : V) : Finset V :=
    (Finset.univ : Finset V).filter (fun w : V => Relation.ReflTransGen (FAdj V E t h F) v w)
  let WeakOddLe4 (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∃ F : Finset E, (∀ v : V, Even (DegIn V E t h F v)) ∧
      (((Finset.univ : Finset V).image (Comp V E t h F)).filter (fun C : Finset V => Odd C.card)).card ≤ 4
  let WeakOddFourThm : Prop :=
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      Closed V E t h → Cubic V E t h → WeakOddLe4 V E t h → Full V E t h
  exact
    WeakOddFourThm →
    ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Closed V E t h → Cubic V E t h →
        (∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 4) →
        Full V E t h) ∧
     ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 12 t h →
        ¬ WeakOddLe4 V E t h →
        (¬ CycConn V E 12 t h ∨ ¬ ∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
        Full V E t h) →
      (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Alt V E t h → ∃ r : E → ℤ, IntGood V E t h r)) ∧
     ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 6 t h →
        ¬ WeakOddLe4 V E t h →
        (∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
        Full V E t h) ↔
      (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Closed V E t h → Cubic V E t h → CycConn V E 6 t h → GirthGe V E 6 t h →
        (∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
        Full V E t h)) ∧
     ((∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Closed V E t h → Cubic V E t h → CycConn V E 8 t h → GirthGe V E 8 t h →
        ¬ WeakOddLe4 V E t h →
        (∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
        Full V E t h) ↔
      (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
        Closed V E t h → Cubic V E t h → CycConn V E 8 t h → GirthGe V E 8 t h →
        (∃ (c : E → Fin 4) (Z : Finset V), CanonColor V E t h c Z ∧ Z.card ≤ 6) →
        Full V E t h)))) := by
  classical
  intro K ZI IntGood BI Full Cut Closed Deg Cubic Circ2 HasCycle CycConn GirthGe DegC AdjF2
    CanonColor Arc Alt DegIn FAdj Comp WeakOddLe4 WeakOddFourThm H
  refine ⟨?_,?_,?_,?_⟩
  · intro V E _ _ _ _ t h hcl hcu hc
    obtain ⟨c,Z,hcan,hZ⟩ := hc
    let F := Finset.univ.filter (fun e : E => c e ≠ 1)
    apply H V E t h hcl hcu
    refine ⟨F, ?_, ?_⟩
    · intro v
      have split (u : E → V) :
          (F.filter (fun e => u e = v)).card +
            (Finset.univ.filter (fun e => c e = 1 ∧ u e = v)).card =
            (Finset.univ.filter (fun e => u e = v)).card := by
        have hs := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (fun e => u e = v)) (fun e => c e = 1)
        simpa only [F, Finset.filter_filter, ne_eq, and_comm, Nat.add_comm] using hs
      have h1 := hcan.1 v
      have h3 := hcu v
      unfold DegC at h1
      unfold Deg at h3
      unfold DegIn
      have ht := split t
      have hh := split h
      exact ⟨1, by omega⟩
    · refine le_trans (Finset.card_le_card (t := Z.image (Comp V E t h F)) ?_)
        (Finset.card_image_le.trans hZ)
      intro C hC
      obtain ⟨hCi,hOdd⟩ := Finset.mem_filter.mp hC
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hCi
      let S := Comp V E t h F x
      let R := FAdj V E t h F
      have mem (v : V) : v ∈ S ↔ Relation.ReflTransGen R x v :=
        Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
      have rev {a b : V} (p : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
        induction p with
        | refl => exact .refl
        | tail _ he ih =>
          obtain ⟨e,he,hpair⟩ := he
          rcases hpair with ⟨hu,hv⟩ | ⟨hu,hv⟩
          · exact Relation.ReflTransGen.head ⟨e,he,Or.inr ⟨hv,hu⟩⟩ ih
          · exact Relation.ReflTransGen.head ⟨e,he,Or.inl ⟨hv,hu⟩⟩ ih
      by_cases hmeet : ∃ z ∈ Z, z ∈ S
      · obtain ⟨z,hz,hzs⟩ := hmeet
        refine Finset.mem_image.mpr ⟨z,hz,?_⟩
        have hpath := (mem z).mp hzs
        ext y
        simp only [Comp,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun p => hpath.trans p,fun p => (rev hpath).trans p⟩
      have hinside (e : E) (he : c e = 2) : t e ∈ S ↔ h e ∈ S := by
        have hef : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; decide⟩
        rw [mem,mem]
        exact ⟨fun p => p.tail ⟨e,hef,Or.inl ⟨rfl,rfl⟩⟩,
          fun p => p.tail ⟨e,hef,Or.inr ⟨rfl,rfl⟩⟩⟩
      have cnt (u : E → V) :
          (∑ v ∈ S, (Finset.univ.filter (fun e => c e = 2 ∧ u e = v)).card) =
          ∑ e : E, if c e = 2 ∧ u e ∈ S then 1 else 0 := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : c e = 2
        · simp [he, Finset.sum_ite_eq]
        · simp [he]
      have hcnt : (∑ v ∈ S, DegC V E t h c 2 v) = S.card := by
        calc
          _ = ∑ _v ∈ S, (1 : ℕ) := Finset.sum_congr rfl fun v hv =>
            (hcan.2.1 v (fun hz => hmeet ⟨v,hz,hv⟩)).1
          _ = _ := by simp
      unfold DegC at hcnt
      rw [Finset.sum_add_distrib,cnt t,cnt h] at hcnt
      have ce : (∑ e : E, if c e = 2 ∧ t e ∈ S then 1 else 0 : ℕ) =
          ∑ e : E, if c e = 2 ∧ h e ∈ S then 1 else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : c e = 2
        · simp [he,hinside e he]
        · simp [he]
      rw [ce] at hcnt
      have hev : Even S.card := ⟨_,hcnt.symm⟩
      exact absurd hev (Nat.not_even_iff_odd.mpr hOdd)
  · intro hyp
    apply Conjectures.FiveFlow.GirthTwelveOddnessSixEndpoint
    intro V E _ _ _ _ t h hcl hcu hc hg _ hrest
    by_cases hw : WeakOddLe4 V E t h
    · exact H V E t h hcl hcu hw
    · exact hyp V E t h hcl hcu hc hg hw hrest
  · constructor
    · intro hyp V E _ _ _ _ t h hcl hcu hc hg hcol
      by_cases hw : WeakOddLe4 V E t h
      · exact H V E t h hcl hcu hw
      · exact hyp V E t h hcl hcu hc hg hw hcol
    · intro hyp V E _ _ _ _ t h hcl hcu hc hg _ hcol
      exact hyp V E t h hcl hcu hc hg hcol
  · constructor
    · intro hyp V E _ _ _ _ t h hcl hcu hc hg hcol
      by_cases hw : WeakOddLe4 V E t h
      · exact H V E t h hcl hcu hw
      · exact hyp V E t h hcl hcu hc hg hw hcol
    · intro hyp V E _ _ _ _ t h hcl hcu hc hg _ hcol
      exact hyp V E t h hcl hcu hc hg hcol


