import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Arms

namespace CyclePartitionProof

/-!
# Global cancellation across an exchange chain

The incidence identities are kept over natural numbers. This prevents
implicit cancellation of missing edges at an intermediate endpoint.
-/

open Finset SimpleGraph

namespace PrefixSelection.Exchange

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {m : ℕ} {P : Fin m → Track G} {E : Finset (Sym2 V)} {x y : V}

def degree (P : Fin m → Track G) (v : V) : ℕ := ∑ i, occ (P i) v
def counts (P : Fin m → Track G) (e : Sym2 V) : ℕ := ∑ i, useEdge (P i) e

def Part (E : Finset (Sym2 V)) (P : Fin m → Track G) : Prop :=
  ∀ e, counts P e = if e ∈ E then 1 else 0

lemma Part.mem (h : Part E P) {i : Fin m} {e : Sym2 V} (he : e ∈ (P i).walk.edges) :
    e ∈ E := by
  have hp : 0 < counts P e :=
    ((used_pos _ _).mpr he).trans_le (single_le_sum
      (f := fun j => useEdge (P j) e) (fun _ _ => Nat.zero_le _) (mem_univ i))
  by_contra hn
  rw [h e,ite_eq_right hn] at hp
  omega

lemma Part.unique (h : Part E P) {i j : Fin m} {e : Sym2 V}
    (hi : e ∈ (P i).walk.edges) (hj : e ∈ (P j).walk.edges) : i = j := by
  by_contra hn
  have hle : ∑ t ∈ ({i,j} : Finset _), useEdge (P t) e ≤ counts P e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [sum_pair hn, (count_iff _ _).mpr hi, (count_iff _ _).mpr hj, h e] at hle
  split at hle <;> omega

lemma Part.has (h : Part E P) {e : Sym2 V} (he : e ∈ E) :
    ∃ i, e ∈ (P i).walk.edges := by
  by_contra! hn
  have hz : counts P e = 0 := Finset.sum_eq_zero fun i _ =>
    Nat.eq_zero_of_not_pos (fun hp => hn i ((used_pos _ _).mp hp))
  rw [h e,ite_eq_left he] at hz
  omega

set_option maxHeartbeats 650000 in
theorem flow (h : Part E P) (hxy : G.Adj x y) (hfree : s(x,y) ∉ E) :
    ∃ (z : V) (Q : Fin m → Track G), G.Adj x z ∧
      (∀ v, degree Q v + bit y v = degree P v + bit z v) ∧
      (∀ e, counts Q e + bit s(x,z) e = counts P e + bit s(x,y) e) ∧
      ∀ i, 0 < occ (P i) z → x ∉ (Q i).walk.support ∧ 0 < occ (Q i) z := by
  let F (i : Fin m) := Classical.choice (make_recipe (P i) x)
  let H := univ.biUnion (fun i => (F i).rows)
  have lift {j : V × V} (hj : j ∈ H) : ∃ i, s(x,j.2) ∈ (P i).walk.edges := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact ⟨i,(F i).in_path j hi⟩
  have inj : Set.InjOn (fun j : V × V => j.2) H := by
    intro j hj k hk he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hk
    change j.2 = k.2 at he
    have hi' := (F i).in_path j hi
    rw [he] at hi'
    obtain rfl := h.unique hi' ((F l).in_path k hl)
    exact (F i).inject hi hl he
  have miss (j) (hj : j ∈ H) : j.2 ≠ y := by
    obtain ⟨i,hi⟩ := lift hj
    exact fun he => hfree (he ▸ h.mem hi)
  have valid {z} (hz : Seen H y z) : G.Adj x z := by
    rcases hz with rfl | ⟨j,hj,rfl⟩
    · exact hxy
    · obtain ⟨i,hi⟩ := lift hj
      exact (P i).walk.adj_of_mem_edges hi
  obtain ⟨R,hR,z,hz,hstop,hbegin,stat⟩ := chain H y inj miss
  let U (i : Fin m) := R ∩ (F i).rows
  have localAct (i : Fin m) := (F i).action (U i) inter_subset_right
    (fun j hj => valid (hbegin j (mem_inter.mp hj).1))
  choose Q hQ using localAct
  have pair : Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) U := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun a hi hj => hij ?_
    exact h.unique ((F i).in_path a (mem_inter.mp hi).2)
      ((F j).in_path a (mem_inter.mp hj).2)
  have tot : univ.biUnion U = R := by
    ext j
    constructor
    · intro hj
      obtain ⟨_,_,hi⟩ := mem_biUnion.mp hj
      exact (mem_inter.mp hi).1
    · intro hj
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hR hj)
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hj,hi⟩⟩
  have flat (f : V × V → ℕ) :
      (∑ i, ∑ j ∈ U i, f j) = ∑ j ∈ R, f j := by
    rw [← sum_biUnion pair,tot]
  refine ⟨z,Q,valid hz,?_,?_,?_⟩
  · intro v
    have hv := Finset.sum_congr (s₁ := univ) rfl (fun i _ => (hQ i).2.1 v)
    rw [sum_add_distrib,sum_add_distrib,flat,flat] at hv
    have hh := stat (fun w => bit w v)
    unfold degree
    omega
  · intro e
    have he := Finset.sum_congr (s₁ := univ) rfl (fun i _ => (hQ i).2.2 e)
    rw [sum_add_distrib,sum_add_distrib,flat,flat] at he
    have hh := stat (fun w => bit s(x,w) e)
    unfold counts
    omega
  · intro i hi
    have hx : x ∉ (P i).walk.support := by
      intro hx
      obtain ⟨j,hj,he⟩ := (F i).cover z (valid hz).ne.symm hi hx
      exact hstop _ (mem_biUnion.mpr ⟨i,mem_univ _,hj⟩) he
    rw [(hQ i).1 hx]
    exact ⟨hx,hi⟩

end PrefixSelection.Exchange

end CyclePartitionProof
