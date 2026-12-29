import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Defs

-- Eleven-cut route after Mazzuoccolo and Steffen. Uses CanonicalFlowPartitionSwitching
-- and adapts the mark-count argument of OddnessSixFourProfileScreen.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)

private lemma mark_eq (H : Hyp t h c Z) {A : Finset V} (ha : FlowPart t h c A) :
    (Z ∩ A).card = (Z \ A).card := by
  have pair := fun z hz => z_pairing_of_flowPart t h c Z H.can ha (z := z) hz
  let f (z : V) := if hz : z ∈ Z then (pair z hz).choose else z
  have spec (z : V) (hz : z ∈ Z) :
      f z ∈ Z ∧ f z ≠ z ∧ ReachH t h c z (f z) ∧ ¬ (z ∈ A ↔ f z ∈ A) ∧
        ∀ u ∈ Z, ReachH t h c z u → u = z ∨ u = f z := by
    simpa only [f, dite_eq_left hz] using (pair z hz).choose_spec
  have inv (z : V) (hz : z ∈ Z) : f (f z) = z := by
    obtain ⟨hf, hn, hr, _⟩ := spec z hz
    exact ((spec (f z) hf).2.2.2.2 z hz (reachH_symm t h c hr)).resolve_left
      (Ne.symm hn) |>.symm
  apply card_bij (fun z _ => f z)
  · intro z hz
    obtain ⟨hZ, hA⟩ := mem_inter.mp hz
    have hs := spec z hZ
    exact mem_sdiff.mpr ⟨hs.1, fun hh => hs.2.2.2.1 (iff_of_true hA hh)⟩
  · intro x hx y hy he
    simpa only [inv x (mem_inter.mp hx).1, inv y (mem_inter.mp hy).1] using congrArg f he
  · intro y hy
    obtain ⟨hZ, hA⟩ := mem_sdiff.mp hy
    have hs := spec y hZ
    refine ⟨f y, mem_inter.mpr ⟨hs.1, ?_⟩, inv y hZ⟩
    by_contra hn
    exact hs.2.2.2.1 (iff_of_false hA hn)

private lemma shore (H : Hyp t h c Z) (hZ : Z.card ≤ 6)
    (bad : ¬ ∃ A : Finset V, FlowPart t h c A ∧ bal t h A)
    {A : Finset V} (ha : FlowPart t h c A) :
    (Z ∩ A).card = 3 ∧ ∃ S : Finset V, (∀ v ∈ Z, v ∈ S ↔ v ∈ A) ∧
      RC t h c S ∧ (Cut t h S).card = 11 ∧
      ((Cut t h S).filter (fun e => c e = 2)).card = 4 := by
  have hb : ¬ bal t h A := fun b => bad ⟨A, ha, b⟩
  obtain ⟨S, hs⟩ := not_forall.mp hb
  have hv := lt_of_not_ge hs
  have hc := cyclic_of_violating_cut t h c Z H.cubic H.can ha S hv
  have hd := H.cyc S hc.1 hc.2
  have prof := (Conjectures.FiveFlow.OddnessSixFourProfileScreen V E t h c Z H.cubic
    (fun s x y => le_trans (by decide : 6 ≤ 11) (H.cyc s x y)) H.can hZ).1 A ha S hv
  have full : |(((S ∩ Z) ∩ A).card : ℤ) - (((S ∩ Z) \ A).card : ℤ)| = 3 ∧
      (Cut t h S).card = 11 ∧ ((Cut t h S).filter (fun e => c e = 1)).card = 7 ∧
      ((Cut t h S).filter (fun e => c e = 2)).card = 4 := by
    rcases prof with p | p | p | p
    · exact False.elim ((by decide : ¬ 11 ≤ 6) (p.2.1 ▸ hd))
    · exact False.elim ((by decide : ¬ 11 ≤ 6) (p.2.1 ▸ hd))
    · exact False.elim ((by decide : ¬ 11 ≤ 7) (p.2.1 ▸ hd))
    · exact p
  obtain ⟨hq, hdS, h1, h2⟩ := full
  have closed : RC t h c S := by
    let C := Cut t h S
    have dis : Disjoint (C.filter fun e => c e = 1) (C.filter fun e => c e = 2) := by
      rw [disjoint_left]
      intro e he he'
      exact (by decide : (1 : Fin 4) ≠ 2) ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2)
    have cover : (C.filter fun e => c e = 1) ∪ (C.filter fun e => c e = 2) = C := by
      apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      rw [card_union_of_disjoint dis]
      unfold C
      omega
    intro e he
    by_contra hno
    have hmem : e ∈ C := mem_filter.mpr ⟨mem_univ _, hno⟩
    rw [← cover, mem_union] at hmem
    rcases hmem with m | m <;> have := (mem_filter.mp m).2 <;> omega
  have eq := mark_eq t h c Z H ha
  have tot := card_inter_add_card_sdiff Z A
  have pos : (S ∩ Z) ∩ A ⊆ Z ∩ A := by
    intro v hv
    simp only [mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have neg : (S ∩ Z) \ A ⊆ Z \ A := by
    intro v hv
    simp only [mem_sdiff, mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have hp := card_le_card pos
  have hn := card_le_card neg
  rw [abs_eq (by decide : (0 : ℤ) ≤ 3)] at hq
  refine ⟨by omega, ?_⟩
  by_cases hp3 : ((S ∩ Z) ∩ A).card = 3
  · have pe := eq_of_subset_of_card_le pos (by omega)
    have ne : (S ∩ Z) \ A = ∅ := card_eq_zero.mp (by omega)
    refine ⟨S, ?_, closed, hdS, h2⟩
    intro v hz
    have a := Finset.ext_iff.mp pe v
    have b := Finset.ext_iff.mp ne v
    simp only [mem_inter, mem_sdiff, hz, notMem_empty] at a b
    clear * - a b
    tauto
  · have pe : (S ∩ Z) ∩ A = ∅ := card_eq_zero.mp (by omega)
    have ne := eq_of_subset_of_card_le neg (by omega)
    have co : Cut t h (univ \ S) = Cut t h S := by
      ext e
      simp only [Cut, mem_filter, mem_sdiff, mem_univ, true_and]
      clear * - t h S e
      tauto
    refine ⟨univ \ S, ?_, ?_, by rw [co]; exact hdS, by rw [co]; exact h2⟩
    · intro v hz
      have a := Finset.ext_iff.mp pe v
      have b := Finset.ext_iff.mp ne v
      simp only [mem_inter, mem_sdiff, hz, notMem_empty, mem_univ] at a b ⊢
      clear * - a b
      tauto
    · intro e he
      simpa only [mem_sdiff, mem_univ, true_and] using not_congr (closed e he)

private lemma signatures :
    ∀ x y : Fin 6, (∀ i, sig x i = true ↔ sig y i = true) → x = y := by
  decide

private lemma label (H : Hyp t h c Z) {A : Finset V} (ha : FlowPart t h c A)
    (hc : (Z ∩ A).card = 3) :
    ∃ (m : Fin 6 → V) (B : Fin 4 → Finset V), (∀ z, m z ∈ Z) ∧
      (∀ i, FlowPart t h c (B i)) ∧ (∀ z i, m z ∈ B i ↔ sig z i = true) := by
  let e : Fin 3 ≃ ↥(Z ∩ A) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hc])
  let p : Fin 3 → V := fun i => (e i).val
  have hp (i) : p i ∈ Z ∧ p i ∈ A := mem_inter.mp (e i).property
  have hi : Function.Injective p := fun _ _ he => e.injective (Subtype.ext he)
  have hpz (i) := (hp i).1
  have hpa (i) := (hp i).2
  choose n hn hne hr hnA hall using
    fun i => z_pairing_of_flowPart t h c Z H.can ha (hpz i)
  have hna (i) : n i ∉ A := fun hh => hnA i (iff_of_true (hpa i) hh)
  have hpp (i j) : ReachH t h c (p i) (p j) ↔ j = i := by
    refine ⟨fun hij => ?_, fun eq => eq.symm ▸ Relation.ReflTransGen.refl⟩
    rcases hall i (p j) (hpz j) hij with he | he
    · exact hi he
    · exact (hna i (he ▸ hpa j)).elim
  have hpn (i j) : ReachH t h c (p i) (n j) ↔ j = i := by
    constructor
    · intro hij
      exact (hpp i j).mp (Relation.ReflTransGen.trans hij (reachH_symm t h c (hr j)))
    · rintro rfl
      exact hr _
  let sw (i : Fin 3) (D : Finset V) := univ.filter fun v =>
    if ReachH t h c (p i) v then v ∉ D else v ∈ D
  have hs (i : Fin 3) {D} (hD : FlowPart t h c D) : FlowPart t h c (sw i D) :=
    flowPart_switch t h c Z H.can hD (p i)
  let B : Fin 4 → Finset V := ![A, sw 2 A, sw 1 A, sw 1 (sw 2 A)]
  let m : Fin 6 → V := ![p 0, n 0, p 1, n 1, p 2, n 2]
  refine ⟨m, B, ?_, ?_, ?_⟩
  · intro z
    fin_cases z <;> simp [m, hpz, hn]
  · intro i
    fin_cases i
    · exact ha
    · exact hs 2 ha
    · exact hs 1 ha
    · exact hs 1 (hs 2 ha)
  · intro z i
    fin_cases z <;> fin_cases i <;> simp [m, B, sig, sw, hpp, hpn, hpa, hna]

theorem config (H : Hyp t h c Z) (hZ : Z.card ≤ 6)
    (bad : ¬ ∃ A : Finset V, FlowPart t h c A ∧ bal t h A) :
    ∃ m s, Config t h c Z m s := by
  obtain ⟨A, ha⟩ := exists_flowPart t h c Z H.can
  obtain ⟨m, B, hm, hB, code⟩ := label t h c Z H ha (shore t h c Z H hZ bad ha).1
  choose s hs hrc hd ht using fun i => (shore t h c Z H hZ bad (hB i)).2
  have inj : Function.Injective m := by
    intro x y he
    apply signatures x y
    intro i
    rw [← code x i, ← code y i, he]
  refine ⟨m, s, inj, ?_, fun z i => (hs i _ (hm z)).trans (code z i), hrc, hd, ht⟩
  have full : univ.image m = Z := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨z, _, rfl⟩ := mem_image.mp hv
      exact hm z
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
      exact hZ
  intro v
  rw [← full]
  simp

end FourShore
