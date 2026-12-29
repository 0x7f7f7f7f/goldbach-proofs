import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Ports

namespace CyclePartitionProof

/-!
# Demand accounting for an edge-disjoint collection of quotient cycles

Charges are actual incident edges, with no multiplier for the size of the
quotient fiber. The bounds apply simultaneously to all cycles.
-/

open Finset SimpleGraph

namespace PrefixSelection.Lift

open PrefixSelection.Routing

variable {W V : Type*} [DecidableEq V] [DecidableEq W] {H : SimpleGraph W}
    {π : V → W} {R : Finset (Sym2 V)} {m : ℕ}

structure Ring (H : SimpleGraph W) (π : V → W) (R : Finset (Sym2 V)) where
  root : W
  walk : H.Walk root root
  cycle : walk.IsCycle
  ports : Ports walk π R
  outside : ∀ i ∉ walk.support, ports.entry i = ports.exit i

omit [DecidableEq V] in
theorem ring_of_cycle {C : Finset (Sym2 W)} (hc : Cycle H C)
    (hs : Function.Surjective π) (hrep : ∀ e ∈ C, ∃ r ∈ R, Sym2.map π r = e) :
    ∃ r : Ring H π R, used r.walk = C := by
  obtain ⟨u,p,hp,rfl⟩ := hc
  obtain ⟨P⟩ := ports hp hs hrep
  let stop (i) := if i ∈ p.support then P.exit i else P.entry i
  have hl : Function.RightInverse stop π := by
    intro i
    unfold stop
    split
    · exact P.last i
    · exact P.first i
  have he (d : H.Dart) (hd : d ∈ p.darts) : s(stop d.fst,P.entry d.snd) ∈ R := by
    rw [show stop d.fst = P.exit d.fst from ite_eq_left
      (p.dart_fst_mem_support_of_mem_darts hd)]
    exact P.edges d hd
  exact ⟨⟨u,p,hp,⟨P.entry,stop,P.first,hl,he⟩,fun i hi => (ite_eq_right hi).symm⟩,rfl⟩

namespace Ring

abbrev Family (H : SimpleGraph W) (π : V → W) (R : Finset (Sym2 V)) (m : ℕ) :=
  Fin m → Ring H π R

def different (J : Family H π R m) (a : Fin m × W) : Prop :=
  (J a.1).ports.entry a.2 ≠ (J a.1).ports.exit a.2

instance (J : Family H π R m) : DecidablePred (different J) :=
  fun _ => inferInstanceAs (Decidable (_ ≠ _))

abbrev Request (J : Family H π R m) := {a // different J a}

def job (J : Family H π R m) (a : Request J) : Demand V (Fin m) :=
  ⟨_,_,a.property,(J a.val.1).ports.ends,a.val.1⟩

variable {J : Family H π R m}

omit [DecidableEq V] [DecidableEq W] in
lemma on_cycle (a : Request J) : a.val.2 ∈ (J a.val.1).walk.support :=
  Classical.byContradiction fun h => a.property ((J a.val.1).outside a.val.2 h)

lemma charged (a : Request J) {v : V} (h : v = (job J a).src ∨ v = (job J a).dst) :
    π v = a.val.2 ∧ ∃ w, s(v,w) ∈ R ∧
        Sym2.map π s(v,w) ∈ used (J a.val.1).walk :=
  (J a.val.1).ports.charge (J a.val.1).cycle (on_cycle a) h

variable [Fintype V]

/-- Every request occurrence at v can be charged to a different neighbor
in the retained graph. This also holds on any subfamily of requests. -/
theorem load_bound (hd : Pairwise fun i j => Disjoint (used (J i).walk) (used (J j).walk))
    (S : Finset (Request J)) (v : V) :
    hits (job J) S v ≤ (adjacentIn R v).card := by
  let T := S.filter fun a => v = (job J a).src ∨ v = (job J a).dst
  let _ : Nonempty V := ⟨v⟩
  have pick (a : Request J) (ha : a ∈ T) :=
    (charged a (mem_filter.mp ha).2).2
  choose! w hw using pick
  have hsub : T.image w ⊆ adjacentIn R v := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_adjacentIn.mpr (hw a ha).1
  have inj : Set.InjOn w T := by
    intro a ha b hb he
    have h1 := (hw a ha).2
    rw [he] at h1
    have same : a.val.1 = b.val.1 := by
      by_contra h
      exact Finset.disjoint_left.mp (hd h) h1 (hw b hb).2
    exact Subtype.ext (Prod.ext same
      ((charged a (mem_filter.mp ha).2).1.symm.trans (charged b (mem_filter.mp hb).2).1))
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card hsub)

omit [Fintype V] in
lemma team_size [Fintype W] (S : Finset (Request J)) (a : Request J) :
    (S.filter fun b => (job J a).team = (job J b).team).card ≤ Fintype.card W := by
  let T := S.filter fun b => (job J a).team = (job J b).team
  have inj : Set.InjOn (fun b : Request J => b.val.2) T := by
    intro b hb c hc he
    exact Subtype.ext (Prod.ext ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2) he)
  exact (card_image_of_injOn inj).symm.le.trans (card_le_univ _)

def starts (J : Family H π R m) (v : V) :=
  ∃ a : Request J, v = (job J a).src ∨ v = (job J a).dst

theorem loads (hd : Pairwise fun i j => Disjoint (used (J i).walk) (used (J j).walk))
    {k : ℕ} (bound : ∀ v, starts J v → (adjacentIn R v).card ≤ k)
    (S : Finset (Request J)) (v : V) :
    hits (job J) S v ≤ k := by
  by_cases h : starts J v
  · exact (load_bound hd S v).trans (bound v h)
  · have h0 : S.filter (fun a => v = (job J a).src ∨ v = (job J a).dst) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun a ha => h ⟨a,(mem_filter.mp ha).2⟩
    simp [hits,h0]

omit [Fintype V] in
theorem volume (S : Finset (Request J)) (X : Finset V)
    {k : ℕ} (cap : ∀ v, hits (job J) S v ≤ k)
    (sub : ∀ a ∈ S, (job J a).src ∈ X) :
    S.card ≤ X.card*k := by
  have hs (a) (ha : a ∈ S) : (∑ v ∈ X,
      if v = (job J a).src ∨ v = (job J a).dst then 1 else 0) ≥ 1 := by
    apply le_trans _ (single_le_sum (s := X) (f := fun v =>
      if v = (job J a).src ∨ v = (job J a).dst then 1 else 0)
      (fun _ _ => Nat.zero_le _) (sub a ha))
    simp
  calc
    _ = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ v ∈ X, hits (job J) S v := by
      simp only [hits,card_filter]
      rw [sum_comm]
      exact sum_le_sum hs
    _ ≤ ∑ _ ∈ X, k := sum_le_sum fun v _ => cap v
    _ = _ := by simp

end Ring
end PrefixSelection.Lift

end CyclePartitionProof
