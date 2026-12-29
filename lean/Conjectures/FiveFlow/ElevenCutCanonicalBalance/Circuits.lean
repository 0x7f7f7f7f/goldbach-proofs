import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Defs

-- Marked circuits in the eleven-cut route after Mazzuoccolo and Steffen.
-- The handshaking and forest counts are from Canonical Flow Partition Switching.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

private def sealedF (S : Finset V) : Prop :=
  ∀ e, c e ≠ 1 → (t e ∈ S ↔ h e ∈ S)

private def acrossF (S : Finset V) : Finset E :=
  (Cut t h S).filter (fun e => c e ≠ 1)

private lemma factorCount (H : Hyp t h c Z) (S : Finset V) :
    2 * S.card =
      2 * (univ.filter (fun e => c e ≠ 1 ∧ t e ∈ S ∧ h e ∈ S)).card +
        (acrossF t h c S).card := by
  have split (f : E → V) (v : V) :
      (univ.filter (fun e => c e = 1 ∧ f e = v)).card +
      (univ.filter (fun e => c e ≠ 1 ∧ f e = v)).card =
      (univ.filter (fun e => f e = v)).card := by
    simpa only [filter_filter, and_comm, ne_eq] using
      card_filter_add_card_filter_not (s := univ.filter (fun e => f e = v)) (fun e => c e = 1)
  have hd (v : V) (_ : v ∈ S) :
      (univ.filter (fun e => c e ≠ 1 ∧ t e = v)).card +
        (univ.filter (fun e => c e ≠ 1 ∧ h e = v)).card = 2 := by
    have h3 := H.cubic v
    have h1 := H.can.1 v
    unfold Deg at h3
    unfold DegC at h1
    have := split t v
    have := split h v
    omega
  have hs := handshaking_filter t h (fun e => c e ≠ 1) S
  rw [sum_congr rfl hd, sum_const, smul_eq_mul, mul_comm] at hs
  exact hs

private lemma hasFactorCycle (H : Hyp t h c Z) (S : Finset V) (hs : sealedF t h c S)
    (hne : S.Nonempty) : HasCycle t h S := by
  by_contra hn
  let B := univ.filter (fun e => c e ≠ 1 ∧ t e ∈ S ∧ h e ∈ S)
  have hf := forest_card_add_comps t h S hn B (fun _ he => (mem_filter.mp he).2.2)
  have hp := card_pos.mpr (hne.image (fun v => S.filter (fun u => ReachIn t h B v u)))
  have he : acrossF t h c S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he, hc⟩ := mem_filter.mp he
    exact (mem_filter.mp he).2 (hs e hc)
  have hc := factorCount t h c Z H S
  rw [he, card_empty, add_zero] at hc
  change 2 * S.card = 2 * B.card at hc
  omega

private lemma factorLarge (H : Hyp t h c Z) (S : Finset V) (hs : sealedF t h c S)
    (hne : S.Nonempty) (hco : (univ \ S).Nonempty) : 11 ≤ S.card := by
  have hs' : sealedF t h c (univ \ S) := by
    intro e he
    simp only [mem_sdiff, mem_univ, true_and, hs e he]
  have hc := H.cyc S (hasFactorCycle t h c Z H S hs hne)
    (hasFactorCycle t h c Z H _ hs' hco)
  have hu : (Cut t h S).filter (fun e => c e = 1) = Cut t h S := by
    apply filter_eq_self.mpr
    intro e he
    by_contra hn
    exact (mem_filter.mp he).2 (hs e hn)
  have hb := handshaking_filter t h (fun e => c e = 1) S
  have hd : ∀ v ∈ S, DegC t h c 1 v = 1 := fun v _ => H.can.1 v
  unfold DegC at hd
  rw [sum_congr rfl hd, sum_const, smul_eq_mul, mul_one, hu] at hb
  omega

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private lemma flipReach {x y : V} (hr : Relation.ReflTransGen (AdjF2 t h c) x y) :
    Relation.ReflTransGen (AdjF2 t h c) y x := by
  induction hr with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨a, ha, he⟩ := e
    exact .head ⟨a, ha, he.symm.imp And.symm And.symm⟩ ih

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private lemma stayReach (S : Finset V) (hs : sealedF t h c S) {x y : V}
    (hr : Relation.ReflTransGen (AdjF2 t h c) x y) (hx : x ∈ S) : y ∈ S := by
  induction hr with
  | refl => exact hx
  | tail _ e ih =>
    rcases e with ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hs a ha).mp ih
    · exact (hs a ha).mpr ih

private lemma smallSplit (H : Hyp t h c Z) (S : Finset V)
    (hs : RC t h c S) (hfour : ((Cut t h S).filter (fun e => c e = 2)).card = 4)
    (F : Fin 6 → Finset V) (hf : ∀ z, sealedF t h c (F z))
    (hd : ∀ z w, z ≠ w → Disjoint (F z) (F w)) :
    ∃ D : Finset (Fin 6), D.card ≤ 2 ∧ ∀ z, z ∉ D → sealedF t h c (F z ∩ S) := by
  let B := fun z => acrossF t h c (F z ∩ S)
  let D := univ.filter (fun z => (B z).Nonempty)
  have located (z : Fin 6) (e : E) (he : e ∈ B z) :
      t e ∈ F z ∧ e ∈ (Cut t h S).filter (fun a => c a = 2) := by
    obtain ⟨hcut, hne⟩ := mem_filter.mp he
    have hc := (mem_filter.mp hcut).2
    have ht : t e ∈ F z := by
      by_contra hn
      exact hc (by simp [hn, mt (hf z e hne).mpr hn])
    have hu := (hf z e hne).mp ht
    have cross : ¬ (t e ∈ S ↔ h e ∈ S) := by
      simpa only [mem_inter, ht, hu, true_and] using hc
    refine ⟨ht, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, cross⟩, ?_⟩⟩
    have hx : ¬ (c e = 0 ∨ c e = 3) := fun h03 => cross (hs e h03)
    omega
  have dis : (D : Set (Fin 6)).PairwiseDisjoint B := by
    intro z _ w _ hzw
    exact disjoint_left.mpr fun e hz hw =>
      disjoint_left.mp (hd z w hzw) (located z e hz).1 (located w e hw).1
  have sub : D.biUnion B ⊆ (Cut t h S).filter (fun a => c a = 2) := by
    intro e he
    obtain ⟨z, _, hz⟩ := mem_biUnion.mp he
    exact (located z e hz).2
  have upper := card_le_card sub
  rw [card_biUnion dis, hfour] at upper
  have lower : ∑ _z ∈ D, 2 ≤ ∑ z ∈ D, (B z).card := by
    refine sum_le_sum fun z hz => ?_
    have hp : 0 < (B z).card := card_pos.mpr (mem_filter.mp hz).2
    have hc := factorCount t h c Z H (F z ∩ S)
    dsimp only [B] at hp ⊢
    omega
  rw [sum_const, smul_eq_mul] at lower
  refine ⟨D, by omega, ?_⟩
  intro z hz e he
  by_contra hn
  exact hz (mem_filter.mpr ⟨mem_univ _, e,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hn⟩, he⟩⟩)

theorem circuits (H : Hyp t h c Z) {m : Fin 6 → V} {s : Fin 4 → Finset V}
    (W : Config t h c Z m s) :
    ∃ (F : Fin 6 → Finset V) (D : Fin 4 → Finset (Fin 6)),
      (∀ z, 11 ≤ (F z).card) ∧ (∀ z, m z ∈ F z) ∧
      (∀ z, RC t h c (F z)) ∧ (∀ z w, z ≠ w → Disjoint (F z) (F w)) ∧
      (∀ i, (D i).card ≤ 2) ∧
      ∀ z i, z ∉ D i → ∀ v ∈ F z, (v ∈ s i ↔ sig z i = true) := by
  let F := fun z => univ.filter (Relation.ReflTransGen (AdjF2 t h c) (m z))
  have memF (z : Fin 6) : m z ∈ F z := mem_filter.mpr ⟨mem_univ _, .refl⟩
  have closedF (z : Fin 6) : sealedF t h c (F z) := by
    intro e he
    constructor
    · intro ht
      exact mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp ht).2
        ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · intro hh
      exact mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hh).2
        ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  have mark (z : Fin 6) : m z ∈ Z := (W.onto _).mpr ⟨z, rfl⟩
  have dis (z w : Fin 6) (hne : z ≠ w) : Disjoint (F z) (F w) := by
    refine disjoint_left.mpr fun v hz hw => hne (W.inj ?_)
    apply H.can.2.2.2.2 _ (mark z) _ (mark w)
    exact Relation.ReflTransGen.trans (mem_filter.mp hz).2
      (flipReach t h c (mem_filter.mp hw).2)
  choose D size outside using
    fun i => smallSplit t h c Z H (s i) (W.closed i) (W.two i) F closedF dis
  refine ⟨F, D, ?_, memF, ?_, dis, size, ?_⟩
  · intro z
    obtain ⟨w, hw⟩ := exists_ne z
    exact factorLarge t h c Z H (F z) (closedF z) ⟨m z, memF z⟩
      ⟨m w, mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (dis w z hw) (memF w)⟩⟩
  · intro z e hc
    exact closedF z e (by omega)
  · intro z i hz v hv
    have cl := outside i z hz
    have hr := (mem_filter.mp hv).2
    rw [← W.code z i]
    constructor
    · intro hs
      exact (mem_inter.mp (stayReach t h c _ cl (flipReach t h c hr)
        (mem_inter.mpr ⟨hv, hs⟩))).2
    · intro hs
      exact (mem_inter.mp (stayReach t h c _ cl hr (mem_inter.mpr ⟨memF z, hs⟩))).2

end FourShore
