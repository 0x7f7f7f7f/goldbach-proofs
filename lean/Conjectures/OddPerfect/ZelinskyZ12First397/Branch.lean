import Conjectures.OddPerfect.ZelinskyZ12First397.ZelinskyFinite
import Conjectures.OddPerfect.ZelinskyZ12First397.Pair

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! A branch theorem keeps n and its primitive nondeficiency hypotheses
and takes just the ordered first four primes. This is independent of Z11. -/
namespace Z12Branch
open Z12Reduce Z12Pair

def NoTail (c d : ℕ) : Prop :=
  ∀ {n x y u v : ℕ}, 2 ≤ n → Odd n → n.primeFactors.card = 8 → Primitive n →
    (∀ p ∈ n.primeFactors, 2*rad n ≤ P n p) →
    [3,5,c,d,x,y,u,v].toFinset = n.primeFactors →
    [3,5,c,d,x,y,u,v].Pairwise (· < ·) →
    rad n = 15*c*d*x*y*u*v →
    Tail (15*c*d) (16*(c-1)*(d-1)) d 4 [x,y,u,v] → False

def Solved (c d : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → Primitive n →
    First n.primeFactors {3,5,c,d} 4 → ∃ p ∈ n.primeFactors, P n p < 2*rad n

theorem of_noTail {c d : ℕ} (hc : 5 < c) (hd : c < d)
    (h : NoTail c d) : Solved c d := by
  intro n hn ho h3 hk hp hf
  by_contra! hb
  obtain ⟨_,hor,hs,_,hkr,hf'⟩ := rad_facts hn ho h3 hk
  have hg := gap_three hn ho h3 hk hp hb
  rw [← hf'] at hf
  obtain ⟨l,hl,hr,hsort,hmem,hlen,he⟩ :=
    tail_certificate (m:=d) hor hs hkr hg hf (by simp)
  obtain ⟨x,y,u,v,rfl⟩ : ∃ x y u v : ℕ, l = [x,y,u,v] := by
    match l with
    | [x,y,u,v] => exact ⟨x,y,u,v,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hlen
  have hA : (∏ p ∈ ({3,5,c,d} : Finset ℕ), p) = 15*c*d := by
    simp [show 3 ≠ c by omega,show 3 ≠ d by omega,show 5 ≠ c by omega,
      show 5 ≠ d by omega,hd.ne]
    ring
  have hB : (2*∏ p ∈ ({3,5,c,d} : Finset ℕ), (p-1)) = 16*(c-1)*(d-1) := by
    simp [show 3 ≠ c by omega,show 3 ≠ d by omega,show 5 ≠ c by omega,
      show 5 ≠ d by omega,hd.ne]
    ring
  rw [hA] at hr he
  rw [hB] at he
  apply h (x:=x) (y:=y) (u:=u) (v:=v) hn ho hk hp hb
  · calc
      _ = ({3,5,c,d} : Finset ℕ) ∪ [x,y,u,v].toFinset := by
        ext q
        simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
          Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc]
      _ = _ := by rw [hl,Finset.union_sdiff_of_subset hf.1,hf']
  · have := (hmem x (by simp)).2.2
    simp [List.pairwise_cons] at hsort ⊢
    omega
  · simpa only [List.prod_cons,List.prod_nil,mul_one,← mul_assoc] using hr.symm
  · exact ⟨hsort,hmem,hlen,he⟩

end Z12Branch

end Conjectures.OddPerfect.ZelinskyZ12First397
