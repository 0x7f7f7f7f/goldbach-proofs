import Conjectures.OddPerfect.ZelinskyZ12First313.Branch
import Conjectures.OddPerfect.ZelinskyZ12First103.Checked103
import Conjectures.OddPerfect.ZelinskyZ12First103.Defs103

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Z12Gen.Example103
open Z12Reduce

def ClosedAll : Prop := ∀ b ∈ boxes, Closed b

theorem no1399_of_closed (hc : ClosedAll) {n y u v : ℕ}
    (hn : 2 ≤ n) (ho : Odd n) (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p)
    (hl : [3,5,19,103,1399,y,u,v].toFinset = n.primeFactors)
    (hord : [3,5,19,103,1399,y,u,v].Pairwise (· < ·)) : False := by
  have h := case_of valid103 hn ho hk hpr hb hl hord
  obtain ⟨b,hm,ht⟩ := restrict103 hn ho hk hpr hb hl hord
  simp [List.pairwise_cons] at hord
  exact hc b hm h (by omega) (by omega) ht

def Target1399 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → Primitive n →
    First n.primeFactors {3,5,19,103,1399} 5 → ∃ p ∈ n.primeFactors, P n p < 2*rad n

theorem solve1399_of_closed (hc : ClosedAll) : Target1399 := by
  intro n hn ho _ hk hp hf
  by_contra! hb
  have ht : ∃ l : List ℕ, l.toFinset = n.primeFactors \ {3,5,19,103,1399} ∧
      l.Pairwise (· < ·) ∧ (∀ p ∈ l, 1399 < p) ∧ l.length = 3 := by
    let J := n.primeFactors \ {3,5,19,103,1399}
    have hJ : J.sort.toFinset = J := by ext x; simp
    have hj := J.sortedLT_sort.pairwise
    refine ⟨J.sort,hJ,hj,?_,?_⟩
    · intro p h
      exact hf.2.2 1399 (by simp) p (show p ∈ J by rw [← hJ]; exact List.mem_toFinset.mpr h)
    · rw [← List.toFinset_card_of_nodup hj.nodup,hJ]
      unfold J
      rw [Finset.card_sdiff_of_subset hf.1,hk,hf.2.1]
  obtain ⟨l,hl,hsort,hmem,hlen⟩ := ht
  obtain ⟨y,u,v,rfl⟩ : ∃ y u v : ℕ, l = [y,u,v] := by
    match l with
    | [y,u,v] => exact ⟨y,u,v,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hlen
  apply no1399_of_closed hc (y:=y) (u:=u) (v:=v) hn ho hk hp hb
  · calc
      _ = ({3,5,19,103,1399} : Finset ℕ) ∪ [y,u,v].toFinset := by
        ext q
        simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
          Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc]
      _ = _ := by rw [hl,Finset.union_sdiff_of_subset hf.1]
  · have := hmem y (by simp)
    simp [List.pairwise_cons] at hsort ⊢
    omega

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
