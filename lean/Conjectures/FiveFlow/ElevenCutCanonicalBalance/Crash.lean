import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Cells
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Escape

-- Mixed diagonal argument in the public eleven-cut route after Mazzuoccolo and Steffen.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

omit [Fintype V] [DecidableEq E] in
private lemma no_bridge {A B X Y : Finset V} (ax : A ⊆ X) (by' : B ⊆ Y)
    (hn : (bridge t h X Y).card = 0) : (bridge t h A B).card = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← hn]
  apply card_le_card
  intro e he
  rw [br_mem] at he ⊢
  exact he.imp (fun p => ⟨ax p.1, by' p.2⟩) (fun p => ⟨by' p.1, ax p.2⟩)

private lemma mixed (s : C → Finset V) (a b i j : C) (z : M) :
    let Q := cell s a b z
    let P := cell s i j z
    ((Cut t h (Q ∩ P) ∩ Cut t h Q) ∩ Cut t h P).card ≤
      (diag t h s a i z).card + (diag t h s a j z).card +
      (diag t h s b i z).card + (diag t h s b j z).card := by
  intro Q P
  let F := diag t h s a i z ∪ diag t h s a j z
  let G := F ∪ diag t h s b i z
  have cover : (Cut t h (Q ∩ P) ∩ Cut t h Q) ∩ Cut t h P ⊆ G ∪ diag t h s b j z := by
    intro e he
    simp only [mem_inter, cut_mem] at he
    have step (x y : V) (hx : x ∈ Q ∧ x ∈ P) (hq : y ∉ Q) (hp : y ∉ P)
        (link : ∀ X Y : Finset V, x ∈ X → y ∈ Y → e ∈ bridge t h X Y) :
        e ∈ G ∪ diag t h s b j z := by
      have mk (u v : C) (hu : x ∈ side s u z) (hv : x ∈ side s v z)
          (nu : y ∉ side s u z) (nv : y ∉ side s v z) : e ∈ diag t h s u v z :=
        link _ _ (mem_inter.mpr ⟨hu,hv⟩)
          (mem_sdiff.mpr ⟨mem_univ _, fun hy => (mem_union.mp hy).elim nu nv⟩)
      simp only [Q, P, cell, mem_inter] at hx hq hp
      simp only [G, F, mem_union]
      rcases not_and_or.mp hq with ha | hb <;> rcases not_and_or.mp hp with hi | hj
      · exact .inl (.inl (.inl (mk a i hx.1.1 hx.2.1 ha hi)))
      · exact .inl (.inl (.inr (mk a j hx.1.1 hx.2.2 ha hj)))
      · exact .inl (.inr (mk b i hx.1.2 hx.2.1 hb hi))
      · exact .inr (mk b j hx.1.2 hx.2.2 hb hj)
    by_cases ht : t e ∈ Q ∧ t e ∈ P
    · exact step _ _ ht (fun v => he.1.2 (iff_of_true ht.1 v))
        (fun v => he.2 (iff_of_true ht.2 v)) (fun _ _ u v => (br_mem t h).mpr (.inl ⟨u,v⟩))
    · have hh : h e ∈ Q ∧ h e ∈ P := by
        by_contra hn
        exact he.1.1 (iff_of_false ht hn)
      exact step _ _ hh (fun v => he.1.2 (iff_of_true v hh.1))
        (fun v => he.2 (iff_of_true v hh.2)) (fun _ _ u v => (br_mem t h).mpr (.inr ⟨v,u⟩))
  have hF : F.card ≤ _ := card_union_le (diag t h s a i z) (diag t h s a j z)
  have hG : G.card ≤ _ := card_union_le F (diag t h s b i z)
  have hx := (card_le_card cover).trans (card_union_le _ _)
  omega

theorem crash (H : Hyp t h c Z) {m : M → V} {s : C → Finset V}
    (W : Config t h c Z m s) {a b i j : C} {z : M}
    (hab : a ≠ b) (hij : i ≠ j) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    (ua : (group a b z).card = 2) (ui : (group i j z).card = 2)
    (qa : (cell s a b z).card ≤ 8) (qi : (cell s i j z).card ≤ 8)
    (xa : 9 ≤ (Finset.univ \ cell s a b z).card) (xi : 9 ≤ (Finset.univ \ cell s i j z).card)
    (da : (diag t h s a b z).card = 0) (di : (diag t h s i j z).card = 0)
    (ac : (diag t h s a i z).card ≤ rate a i z)
    (ad : (diag t h s a j z).card ≤ rate a j z)
    (bc : (diag t h s b i z).card ≤ rate b i z)
    (bd : (diag t h s b j z).card ≤ rate b j z) : False := by
  obtain ⟨⟨u, hu, hu'⟩, bound⟩ := partner z a b i j hab hij hai haj hbi hbj ua ui
  obtain ⟨v, hv, hv'⟩ := (partner z i j a b hij hab hai.symm hbi.symm haj.symm hbj.symm ui ua).1
  let Q := cell s a b z
  let P := cell s i j z
  let A := Q ∩ P
  let B := Q ∩ other s i j z
  let D := P ∩ other s a b z
  have rs (k : C) : RC t h c (side s k z) := by
    unfold side
    split
    · exact W.closed k
    · exact rc_inv t h c (W.closed k)
  have rq : RC t h c Q := rc_cap t h c (rs a) (rs b)
  have rp : RC t h c P := rc_cap t h c (rs i) (rs j)
  have rb : RC t h c B := rc_cap t h c rq (rc_opp t h c (rs i) (rs j))
  have rd : RC t h c D := rc_cap t h c rp (rc_opp t h c (rs a) (rs b))
  have mark (w : M) : m w ∈ Z := (W.onto _).mpr ⟨w,rfl⟩
  have atSide (w : M) (k : C) : m w ∈ side s k z ↔ sig w k = sig z k := by
    rw [side_mem, W.code]
    cases sig w k <;> cases sig z k <;> simp
  have atCell {w : M} {k l : C} (hw : w ∈ group k l z) : m w ∈ cell s k l z := by
    simp only [cell, mem_inter, atSide]
    exact (mem_filter.mp hw).2
  have atOther {w : M} {k l : C} (hw : w ∈ anti k l z) : m w ∈ other s k l z := by
    simp only [other, mem_sdiff, mem_univ, true_and, mem_union, atSide, not_or]
    exact (mem_filter.mp hw).2
  have pa : 1 ≤ (Z ∩ A).card := by
    apply card_pos.mpr
    exact ⟨m z, mem_inter.mpr ⟨mark z, mem_inter.mpr
      ⟨atCell (by simp [group]), atCell (by simp [group])⟩⟩⟩
  have pb : 1 ≤ (Z ∩ B).card := card_pos.mpr
    ⟨m u, mem_inter.mpr ⟨mark u, mem_inter.mpr ⟨atCell hu, atOther hu'⟩⟩⟩
  have pd : 1 ≤ (Z ∩ D).card := card_pos.mpr
    ⟨m v, mem_inter.mpr ⟨mark v, mem_inter.mpr ⟨atCell hv, atOther hv'⟩⟩⟩
  have sep (k l : C) : Disjoint (cell s k l z) (other s k l z) := by
    exact disjoint_left.mpr fun _ x y =>
      (mem_sdiff.mp y).2 (mem_union.mpr (.inl (mem_inter.mp x).1))
  have ab : Disjoint A B := (sep i j).mono inter_subset_right inter_subset_right
  have ax : Disjoint A D := (sep a b).mono inter_subset_left inter_subset_right
  have nb : (bridge t h A B).card = 0 := no_bridge t h inter_subset_right inter_subset_right di
  have nd : (bridge t h A D).card = 0 := no_bridge t h inter_subset_left inter_subset_right da
  have low := escape t h c Z H (rc_cap t h c rq rp) rq rp rb rd inter_subset_left
    inter_subset_right inter_subset_left inter_subset_left ab ax pa pb pd qa qi xa xi nb nd
  have large := low.trans (mixed t h s a b i j z)
  omega

end FourShore
