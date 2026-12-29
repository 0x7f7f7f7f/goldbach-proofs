import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Defs

-- Eleven-cut canonical balance route after Mazzuoccolo and Steffen.
-- Counting lemmas from the public Canonical Flow Partition Switching proof.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

private theorem total (H : Hyp t h c Z) (S : Finset V) :
    S.card * 3 = 2 * (univ.filter (fun e => t e ∈ S ∧ h e ∈ S)).card +
      (Cut t h S).card := by
  have a := handshaking_filter t h (fun _ => True) S
  simp only [true_and, filter_true] at a
  rw [← a]
  exact (sum_const_nat (fun v _ => H.cubic v)).symm

private theorem forest (H : Hyp t h c Z) (S : Finset V) (pos : S.Nonempty)
    (hn : ¬HasCycle t h S) : S.card + 2 ≤ (Cut t h S).card := by
  let F := univ.filter (fun e => t e ∈ S ∧ h e ∈ S)
  have a := forest_card_add_comps t h S hn F (fun _ he => (mem_filter.mp he).2)
  have b := card_pos.mpr (pos.image (fun v => S.filter fun u => ReachIn t h F v u))
  have d : S.card * 3 = 2 * F.card + (Cut t h S).card := total t h c Z H S
  omega

private theorem redCount (H : Hyp t h c Z) (S : Finset V) :
    S.card + (Z ∩ S).card =
      2 * (univ.filter (fun e => (c e = 0 ∨ c e = 3) ∧ t e ∈ S ∧ h e ∈ S)).card +
      ((Cut t h S).filter (fun e => c e = 0 ∨ c e = 3)).card := by
  have splitEnd (f : E → V) (v : V) :
      (univ.filter (fun e => (c e = 0 ∨ c e = 3) ∧ f e = v)).card =
      (univ.filter (fun e => c e = 0 ∧ f e = v)).card +
      (univ.filter (fun e => c e = 3 ∧ f e = v)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext e
      simp only [mem_union, mem_filter, mem_univ, true_and, or_and_right]
    · apply disjoint_left.mpr
      intro e a b
      have x := (mem_filter.mp a).2.1
      have y := (mem_filter.mp b).2.1
      exact absurd (x.symm.trans y) (by decide)
  rw [← handshaking_filter t h (fun e => c e = 0 ∨ c e = 3) S]
  calc
    _ = ∑ v ∈ S, (1 + if v ∈ Z then 1 else 0 : ℕ) := by
      rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_comm Z S]
      simp
    _ = _ := by
      apply sum_congr rfl
      intro v _
      rw [splitEnd, splitEnd, add_add_add_comm]
      change _ = DegC t h c 0 v + DegC t h c 3 v
      by_cases hv : v ∈ Z
      · rw [ite_eq_left hv, (H.can.2.2.1 v hv).2.1, (H.can.2.2.1 v hv).2.2]
      · rw [ite_eq_right hv, (H.can.2.1 v hv).2]

private theorem noMarked (H : Hyp t h c Z) (e : E) (a : c e = 0 ∨ c e = 3)
    (b : t e ∈ Z) (d : h e ∈ Z) : False := by
  rcases a with a | a
  · exact H.can.2.2.2.1 e a (iff_of_true b d)
  · apply ne_of_degC_eq_one t h c a (H.can.2.2.1 _ b).2.2
    apply H.can.2.2.2.2 _ b _ d
    exact Relation.ReflTransGen.single ⟨e, by rw [a]; decide, Or.inl ⟨rfl, rfl⟩⟩

theorem mass (H : Hyp t h c Z) {S : Finset V} (r : RC t h c S) :
    3 * (Z ∩ S).card ≤ S.card ∧
    (Cut t h S).card % 2 = (Z ∩ S).card % 2 ∧
    (Cut t h S).card + (Z ∩ S).card ≤ 2 * S.card ∧
    (S.Nonempty → 2 ≤ S.card) := by
  let P := fun e => c e = 0 ∨ c e = 3
  let F := univ.filter fun e => P e ∧ t e ∈ S ∧ h e ∈ S
  have s0 : (Cut t h S).filter P = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨a, b⟩ := mem_filter.mp he
    exact (mem_filter.mp a).2 (r e b)
  have hs : S.card + (Z ∩ S).card = 2 * F.card := by
    have a := redCount t h c Z H S
    rw [s0, card_empty, add_zero] at a
    exact a
  have z0 : (univ.filter fun e => P e ∧ t e ∈ Z ∩ S ∧ h e ∈ Z ∩ S) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨a, b, d⟩ := (mem_filter.mp he).2
    exact noMarked t h c Z H e a (mem_inter.mp b).1 (mem_inter.mp d).1
  have hz : (Z ∩ S).card + (Z ∩ S).card = ((Cut t h (Z ∩ S)).filter P).card := by
    have a := redCount t h c Z H (Z ∩ S)
    rw [z0, card_empty, mul_zero, zero_add, ← inter_assoc, inter_self] at a
    exact a
  have sub : (Cut t h (Z ∩ S)).filter P ⊆ F := by
    intro e he
    obtain ⟨a, b⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _, b, ?_⟩
    have d := (mem_filter.mp a).2
    by_cases u : t e ∈ S
    · exact ⟨u, (r e b).mp u⟩
    · have v := mt (r e b).mpr u
      exact False.elim (d (by simp [u, v]))
  have sub' : F ⊆ univ.filter (fun e => t e ∈ S ∧ h e ∈ S) := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.2⟩
  have h1 := card_le_card sub
  have h2 := card_le_card sub'
  have h3 := total t h c Z H S
  have h4 : 3 * (Z ∩ S).card ≤ S.card := by omega
  refine ⟨h4, by omega, by omega, fun pos => ?_⟩
  have := card_pos.mpr pos
  omega

theorem small (H : Hyp t h c Z) {S : Finset V} (pos : S.Nonempty)
    (he : 9 ≤ (Finset.univ \ S).card) (hd : (Cut t h S).card ≤ 10) :
    S.card + 2 ≤ (Cut t h S).card := by
  apply forest t h c Z H S pos
  intro a
  have b : ¬HasCycle t h (univ \ S) := fun d => (by have := H.cyc S a d; omega)
  have e := forest t h c Z H (univ \ S) (card_pos.mp (by omega)) b
  have eq : Cut t h (univ \ S) = Cut t h S := by
    ext i
    simp [Cut, not_iff_not]
  rw [eq] at e
  omega

end FourShore
