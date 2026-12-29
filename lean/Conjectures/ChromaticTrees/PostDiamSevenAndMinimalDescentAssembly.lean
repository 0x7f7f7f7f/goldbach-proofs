import Mathlib
import Conjectures.ChromaticTrees.PostFiveProperCoreAndSixAssembly
import Conjectures.ChromaticTrees.DiameterSevenReconstruction
import Conjectures.ChromaticTrees.CaterpillarReconstruction
import Conjectures.ChromaticTrees.MultiplicityIsolatedProperReconstruction

open SimpleGraph Finset
open scoped Classical

namespace ChMinimal

open SpineCuts SpineCuts.ForestSignature in
theorem shortIso {n m : ℕ} {G : SimpleGraph (Fin n)} {J : SimpleGraph (Fin m)}
    (h : G.IsTree) (k : J.IsTree) (hb : 6 ≤ (univ.filter fun v => 3 ≤ G.degree v).card)
    (hd : 8 ≤ G.diam) (hn : n < 16)
    (e : SpineCuts.UniformPendant.same G J) : Nonempty (G ≃g J) := by
  have eq := SpineCuts.ForestSignature.same_order (G := G) (H := J) e
  subst m
  have a : 3 ≤ n := by
    have le := card_le_univ (univ.filter fun v => 3 ≤ G.degree v)
    rw [Fintype.card_fin] at le
    omega
  have edge := h.card_edgeFinset
  rw [Fintype.card_fin] at edge
  have u : ∑ x, ((1 + if 2 ≤ G.degree x then 1 else 0) +
        if 3 ≤ G.degree x then 1 else 0) ≤ ∑ x, G.degree x := by
    apply sum_le_sum
    intro x _
    have := SpineCuts.ForestSignature.degree_pos h (by omega) x
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    G.sum_degrees_eq_twice_card_edges] at u
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at u
  have d : (coreV G).card + 1 ≤ G.diam := by
    unfold coreV
    omega
  let : NeZero n := ⟨by omega⟩
  have z := recover h k e
  have st := stats h k z
  have sameCore : (coreV G).card = (coreV J).card := st.degrees (2 ≤ ·)
  have d' := diam_transfer h k st
  obtain ⟨p⟩ := rowOfDiam h a d
  obtain ⟨q⟩ := rowOfDiam k a (by omega)
  obtain ⟨B⟩ := bandOfRow h a p
  obtain ⟨F⟩ := bandOfRow k a q
  obtain ⟨L,_,_⟩ := B.pair
  obtain ⟨R,R',fl⟩ := F.pair
  exact identify h k L R R' fl z

open UniformPendant ForestSignature UniformCoreStep
open Conjectures.ChromaticTrees

-- Adapted from the uniform expansions and pullback in PostFiveProperCoreAndSixAssembly.
set_option maxHeartbeats 400000 in
theorem largeLift (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (hg : G.IsTree) (hh : H.IsTree) (hn : 4 ≤ n) (hd : 9 ≤ G.diam) (e : same G H)
    (solve : ∀ (a b : ℕ) (X : SimpleGraph (Fin a)) (Y : SimpleGraph (Fin b)),
      X.IsTree → Y.IsTree → Wtree.IsTwoWeightedProper X → Wtree.IsTwoWeightedProper Y → 7 ≤ cb X → 7 ≤ cb Y →
      11 ≤ X.diam → 36 ≤ a → ¬ Wtree.CoreIsCaterpillar X → ¬ Wtree.CoreIsCaterpillar Y → ¬ Wtree.CoreIsMultiplicityIsolatedProper X → ¬ Wtree.CoreIsMultiplicityIsolatedProper Y →
      same X Y → Nonempty (X ≃g Y)) : Nonempty (G ≃g H) := by
  have hm : 4 ≤ m := (same_order e) ▸ hn
  obtain ⟨bg,cg,pg⟩ := expanded hg hn
  obtain ⟨bh,ch,ph⟩ := expanded hh hm
  have tg := treeStar G hg 3
  have th := treeStar H hh 3
  have ug := treeStar _ tg 3
  have uh := treeStar _ th 3
  have e1 := (same_star_iff G H (by decide : 1 ≤ 3)).mp e
  have e2 := (same_star_iff _ _ (by decide : 1 ≤ 3)).mp e1
  have e3 := (same_star_iff _ _ (le_refl 1)).mp e2
  have d : 11 ≤ (star (star (star G 3) 3) 1).diam := by
    rw [diamStar _ ug le_rfl (by omega),diamStar _ tg (by decide) (by omega),
        diamStar G hg (by decide) (by omega)]
    omega
  apply (iso_iff G H hg (by decide : 1 ≤ 3)).mpr
  apply (iso_iff _ _ tg (by decide : 1 ≤ 3)).mpr
  apply (iso_iff _ _ ug (le_refl 1)).mpr
  exact solve _ _ _ _ (treeStar _ ug 1) (treeStar _ uh 1)
    (properStar _ le_rfl) (properStar _ le_rfl) bg bh d (by omega) cg ch pg ph e3

set_option maxHeartbeats 400000 in
theorem pullTen (n m k : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (hk : 2 ≤ k) (hg : G.IsTree) (hh : H.IsTree) (hw : good G ∧ Uniform G (k-1)) (e : same G H)
    (hd : G.diam ≤ 10)
    (hs : ∀ (a b : ℕ) (X : SimpleGraph (Fin a)) (Y : SimpleGraph (Fin b)), X.IsTree → Y.IsTree →
        X.diam = 8 → same X Y → Nonempty (X ≃g Y)) : Nonempty (G ≃g H) := by
  have upto := WaveTwoLosslessCoreAssembly.2.2 FourBranchingReconstruction FiveBranchingReconstruction
  by_cases hn : 3 ≤ n
  · have hm : 3 ≤ m := (same_order e) ▸ hn
    have hr : 1 ≤ k - 1 := by omega
    have hu : Uniform G (k-1) := hw.2
    obtain ⟨a,X,hx,ex,⟨i⟩⟩ := unpack hg hn hu
    obtain ⟨b,Y,hy,_,⟨j⟩⟩ := unpack hh hm (transfer hg hh e hw.1 hu)
    have ei := BranchAssembly.invariance i
    have ej := BranchAssembly.invariance j
    have eq : same X Y :=
      (same_star_iff X Y hr).mpr (fun l => (ei l).trans ((e l).trans (ej l).symm))
    have core : Nonempty (X ≃g Y) := by
      by_cases hb : bc X ≤ 5
      · exact upto a b X Y hx hy hb eq
      have ha : 2 ≤ a := by have := bc_le X; omega
      have dx : (star X (k-1)).diam = G.diam :=
        ((Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine _ _ _ _
          (treeStar _ hx _) hg).2 ei).2.2.2.2.2.1
      rw [diamStar _ hx hr ha] at dx
      by_cases hd8 : X.diam = 8
      · exact hs a b X Y hx hy hd8 eq
      by_cases hd7 : X.diam = 7
      · exact DiameterSevenReconstruction a b X Y hx hy hd7 eq
      · exact DiameterSixAndProperEightPullback.1 a b X Y hx hy (by omega) eq
    obtain ⟨f⟩ := (iso_iff X Y hx hr).mp core
    exact ⟨(i.symm.trans f).trans j⟩
  · exact upto n m G H hg hh (show bc G ≤ 5 from (bc_le G).trans (by omega)) e

end ChMinimal

open Conjectures.ChromaticTrees

set_option maxHeartbeats 400000 in
theorem Conjectures.ChromaticTrees.PostDiamSevenAndMinimalDescentAssembly : (by
  classical
  let csf {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let CSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, csf T k = csf T' k
  let brc {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  let lnc {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let Proper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let KProper {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    Proper T ∧ ∀ v : Fin n, (2 ≤ T.degree v → lnc T v = k - 1)
  let Cat {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, (2 ≤ T.degree v →
      (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card ≤ 2)
  let MIProp {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    Proper T ∧
    ∀ v : Fin n, (2 ≤ T.degree v ∧
      2 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card →
      ∀ w : Fin n, (2 ≤ T.degree w ∧ lnc T w = lnc T v → w = v))
  let cdeg {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card
  let cbrc {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n =>
      2 ≤ T.degree v ∧ 3 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card).card
  let clnc {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ cdeg T u = 1).card
  let CCat {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, (2 ≤ T.degree v ∧ 2 ≤ cdeg T v →
      (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ cdeg T u).card ≤ 2)
  let CMIProp {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    (∀ v : Fin n, (2 ≤ T.degree v →
      cdeg T v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ 2 ≤ T.degree u ∧ cdeg T u = 1)) ∧
    ∀ v : Fin n, (2 ≤ T.degree v ∧ 2 ≤ cdeg T v ∧
      2 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ cdeg T u).card →
      ∀ w : Fin n, (2 ≤ T.degree w ∧ 2 ≤ cdeg T w ∧ clnc T w = clnc T v → w = v))
  let side {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n) : ℕ :=
    (Finset.univ.filter fun z : Fin n => (T.deleteEdges {s(u, v)}).Reachable v z).card
  let ssz {n : ℕ} (T : SimpleGraph (Fin n)) : Sym2 (Fin n) → ℕ :=
    Sym2.lift ⟨fun u v => min (side T u v) (side T v u), fun _ _ => min_comm _ _⟩
  let msplit {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (T.edgeFinset.filter fun e => ∀ f ∈ T.edgeFinset, ssz T f ≤ ssz T e).card
  let Subdiv {n r : ℕ} (b : ℕ) (T : SimpleGraph (Fin n)) (G : SimpleGraph (Fin r)) : Prop :=
    ∃ (old : Fin r → Fin n) (pt : G.edgeSet → ℕ → Fin n) (src dst : G.edgeSet → Fin r),
      (∀ e : G.edgeSet, s(src e, dst e) = e.1) ∧ (∀ e : G.edgeSet, pt e 0 = old (src e)) ∧
      (∀ e : G.edgeSet, pt e b = old (dst e)) ∧
      Function.Bijective (fun z : Fin r ⊕ (G.edgeSet × Fin (b - 1)) =>
        match z with | Sum.inl v => old v | Sum.inr (e, i) => pt e (i.1 + 1)) ∧
      (∀ s : Sym2 (Fin n), s ∈ T.edgeSet ↔
        ∃ (e : G.edgeSet) (i : ℕ), i < b ∧ s = s(pt e i, pt e (i + 1)))
  let RProd {r q : ℕ} (G : SimpleGraph (Fin r)) (B : SimpleGraph (Fin q)) (r0 : Fin q) :
      SimpleGraph (Fin r × Fin q) :=
    SimpleGraph.fromRel fun a b =>
      (a.1 = b.1 ∧ B.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = r0 ∧ b.2 = r0)
  let Parent : Prop :=
    ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → CSFEq T T' → Nonempty (T ≃g T')
  let ProperCore (b0 d0 n0 : ℕ) : Prop :=
    ∀ (n m : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      P.IsTree → P'.IsTree → KProper P 2 → KProper P' 2 →
      b0 ≤ cbrc P → b0 ≤ cbrc P' → d0 ≤ P.diam → n0 ≤ n →
      ¬ CCat P → ¬ CCat P' → ¬ CMIProp P → ¬ CMIProp P' →
      CSFEq P P' → Nonempty (P ≃g P')
  let ThreeMS : Prop :=
    ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → 3 ≤ msplit T → CSFEq T T' → Nonempty (T ≃g T')
  let SubDesc : Prop :=
    ∀ (n m r b : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) (G : SimpleGraph (Fin r)),
      2 ≤ b → 2 ≤ r → T.IsTree → T'.IsTree → G.IsTree → Subdiv b T G → CSFEq T T' →
      r < n ∧ ∃ G' : SimpleGraph (Fin r),
        G'.IsTree ∧ Subdiv b T' G' ∧ CSFEq G G' ∧ (Nonempty (T ≃g T') ↔ Nonempty (G ≃g G'))
  let ProdDesc : Prop :=
    ∀ (n m r q : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m))
        (G : SimpleGraph (Fin r)) (B : SimpleGraph (Fin q)) (r0 : Fin q),
      2 ≤ r → 2 ≤ q → T.IsTree → T'.IsTree → G.IsTree → B.IsTree →
      Nonempty (T ≃g RProd G B r0) → CSFEq T T' →
      r < n ∧ ∃ G' : SimpleGraph (Fin r),
        G'.IsTree ∧ Nonempty (T' ≃g RProd G' B r0) ∧ CSFEq G G' ∧ (Nonempty (T ≃g T') ↔ Nonempty (G ≃g G'))
  let SixB : Prop :=
    ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → brc T = 6 → CSFEq T T' → Nonempty (T ≃g T')
  let Diam8 : Prop :=
    ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → T.diam = 8 → CSFEq T T' → Nonempty (T ≃g T')
  exact
    ((∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
        T.IsTree → T'.IsTree → T.diam ≤ 7 → CSFEq T T' → Nonempty (T ≃g T')) ∧
     (∀ (n m k : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
        2 ≤ k → P.IsTree → P'.IsTree → KProper P k → P.diam ≤ 9 → CSFEq P P' → Nonempty (P ≃g P'))) ∧
    (ProperCore 6 10 32 ↔ Parent) ∧
    (ThreeMS → SubDesc → ProdDesc →
      ((∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
          T.IsTree → T'.IsTree → 16 ≤ n → 8 ≤ T.diam → 6 ≤ brc T →
          msplit T ≤ 2 → ¬ Cat T → ¬ MIProp T →
          (∀ (r b : ℕ) (G : SimpleGraph (Fin r)), 2 ≤ b → 2 ≤ r → G.IsTree → ¬ Subdiv b T G) →
          (∀ (r q : ℕ) (G : SimpleGraph (Fin r)) (B : SimpleGraph (Fin q)) (r0 : Fin q),
            2 ≤ r → 2 ≤ q → G.IsTree → B.IsTree → ¬ Nonempty (T ≃g RProd G B r0)) →
          CSFEq T T' → Nonempty (T ≃g T')) ↔ Parent)) ∧
    (ThreeMS →
      ((∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
          T.IsTree → T'.IsTree → brc T = 6 → 8 ≤ T.diam → 16 ≤ n →
          msplit T ≤ 2 → ¬ Cat T → ¬ MIProp T → CSFEq T T' → Nonempty (T ≃g T')) ↔ SixB)) ∧
    (Diam8 →
      (∀ (n m k : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
        2 ≤ k → P.IsTree → P'.IsTree → KProper P k → P.diam ≤ 10 → CSFEq P P' → Nonempty (P ≃g P')) ∧
      (SixB → ProperCore 7 11 36 → Parent)) ∧
    (Parent → Diam8)) := by
  classical
  intro csf CSFEq brc lnc Proper KProper Cat MIProp cdeg cbrc clnc CCat CMIProp
    side ssz msplit Subdiv RProd Parent ProperCore ThreeMS SubDesc ProdDesc SixB Diam8
  have up7 (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      (g : G.IsTree) (h : H.IsTree) (d : G.diam ≤ 7) (e : CSFEq G H) : Nonempty (G ≃g H) := by
    rcases d.eq_or_lt with he|he
    · exact DiameterSevenReconstruction n m G H g h he e
    · exact DiameterSixAndProperEightPullback.1 n m G H g h (Nat.le_of_lt_succ he) e
  have pc : ProperCore 7 11 36 → Parent := by
    intro solve
    apply WaveTwoLosslessCoreAssembly.1.mp
    intro n m G H hg hh _ _ bg _ hd _ _ _ _ _ e
    exact ChMinimal.largeLift n m G H hg hh (le_trans bg (UniformCoreStep.cb_le G)) hd e solve
  have restrict (ms : ThreeMS) (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      (g : G.IsTree) (h : H.IsTree) (b : 6 ≤ brc G) (e : CSFEq G H)
      (useCore : 8 ≤ G.diam → 16 ≤ n → msplit G ≤ 2 → ¬ Cat G → ¬ MIProp G →
        Nonempty (G ≃g H)) : Nonempty (G ≃g H) := by
    by_cases d : G.diam ≤ 7
    · exact up7 _ _ G H g h d e
    have hd : 8 ≤ G.diam := by omega
    by_cases hn : n < 16
    · exact ChMinimal.shortIso g h b hd hn e
    by_cases t : 3 ≤ msplit G
    · exact ms _ _ G H g h t e
    by_cases c : Cat G
    · exact CaterpillarReconstruction _ _ G H g h c e
    by_cases p : MIProp G
    · exact MultiplicityIsolatedProperReconstruction _ _ G H g h p e
    exact useCore hd (le_of_not_gt hn) (by omega) c p
  refine ⟨⟨up7, PostFiveProperCoreAndSixAssembly.2.2.2.1 DiameterSevenReconstruction⟩,
    ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    apply pc
    intro n m G H g j w y bg bh hd hn
    exact h n m G H g j w y (le_trans (by decide : 6 ≤ 7) bg)
      (le_trans (by decide : 6 ≤ 7) bh) (by omega) (by omega)
  · intro h n m G H g j _ _ _ _ _ _ _ _ _ _ e
    exact h _ _ G H g j e
  · intro ms sd pd
    constructor
    · intro solve n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro m G H g h e
        by_cases b : 6 ≤ brc G
        · apply restrict ms n m G H g h b e
          intro hd hn t c p
          by_contra neg
          apply neg
          refine solve n m G H g h hn hd b t c p ?_ ?_ e
          · intro r b X hb hr hx hs
            obtain ⟨lt,Y,hy,_,eq,iffIso⟩ := sd n m r b G H X hb hr g h hx hs e
            exact neg (iffIso.mpr (ih r lt r X Y hx hy eq))
          · intro r q X B o hr hq hx hB hs
            obtain ⟨lt,Y,hy,_,eq,iffIso⟩ := pd n m r q G H X B o hr hq g h hx hB hs e
            exact neg (iffIso.mpr (ih r lt r X Y hx hy eq))
        · exact WaveTwoLosslessCoreAssembly.2.2 FourBranchingReconstruction
            FiveBranchingReconstruction n m G H g h (show brc G ≤ 5 by omega) e
    · intro h n m G H g j _ _ _ _ _ _ _ _ e
      exact h _ _ G H g j e
  · intro ms
    constructor
    · intro solve n m G H g h b e
      apply restrict ms n m G H g h b.ge e
      exact fun hd hn t c p => solve n m G H g h b hd hn t c p e
    · intro h n m G H g j b _ _ _ _ _ e
      exact h _ _ G H g j b e
  · intro d
    exact ⟨fun n m k G H hk g h w hd e => ChMinimal.pullTen n m k G H hk g h w e hd d,
      fun _ => pc⟩
  · intro h n m G H g j _ e
    exact h _ _ G H g j e

