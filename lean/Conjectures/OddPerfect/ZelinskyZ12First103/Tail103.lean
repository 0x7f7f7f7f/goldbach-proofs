import Conjectures.OddPerfect.ZelinskyZ12First103.FifthBranch
import Conjectures.OddPerfect.ZelinskyZ12First103.Bound
import Conjectures.OddPerfect.ZelinskyZ12First313.Bands

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace Finish103
open Z12Branch
open Z12Reduce Z12Pair Zed08 Z12Gen.Example103

theorem bounds103 {x y u v : ℕ} (ht : Tail 29355 29376 103 4 [x,y,u,v]) :
    1399 ≤ x ∧ x ≤ 4196 := by
  obtain ⟨ho,hp,_,he⟩ := ht
  obtain ⟨_,hodd,hx⟩ := hp x List.mem_cons_self
  have hb := lowerNext (P:=29355) (T:=29376) (by decide) (by decide) (by decide)
    hodd (by omega) (List.pairwise_cons.mp ho).1 (by simp) (by omega)
  simp [List.pairwise_cons] at ho
  refine ⟨by omega,fifth_leFor103 (c:=19) (d:=103) (x:=x) (y:=y) (u:=u) (v:=v)
    boundCert (by omega) (by omega) (by omega) (fun p h => (hp p h).1) ?_⟩
  simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
    mul_one,← mul_assoc] at he
  exact he

theorem finish103 (h₁ : ClosedAll) (h₂ : Z12Bands.Clear 29355 29376 1399 4196 0 0) :
    NoTail 19 103 := by
  intro n x y u v hn ho hk hp hb hl hs _ ht
  obtain ⟨hlo,hhi⟩ := bounds103 ht
  rcases hlo.eq_or_lt with he|hx
  · subst x
    exact no1399_of_closed h₁ hn ho hk hp hb hl hs
  obtain ⟨hs',hpr,hlen,hgap⟩ := ht
  refine h₂ x y u v hx hhi (by have := (hpr y (by simp)).1.pos; omega) (.inl rfl)
    ⟨hs',?_,hlen,hgap⟩
  intro p h
  obtain ⟨hpr',hodd,_⟩ := hpr p h
  exact ⟨hpr',hodd,by
    simp [List.pairwise_cons] at hs'
    simp at h
    omega⟩
end Finish103

end Conjectures.OddPerfect.ZelinskyZ12First103
