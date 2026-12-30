import Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Sound

namespace Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374
namespace Z12Delta

abbrev Pair := Nat × Nat
abbrev Index := Nat × List Pair

def Allowed (x : Nat) (p : Pair) := HalfFast.Ys (65535*x) (65536*(x-1)) p.1 (p.2+1)
inductive Stretches (x : Nat) : List Pair → Prop
  | nil : Stretches x []
  | more {p ps} : Allowed x p → Stretches x ps → Stretches x (p::ps)
inductive Block : List Index → Prop
  | nil : Block []
  | more {x ps xs} : Stretches x ps → Block xs → Block ((x,ps)::xs)

theorem Block.join {rs ts : List Index} (hr : Block rs) (ht : Block ts) : Block (rs ++ ts) := by
  induction hr with
  | nil => exact ht
  | more hx _ ih => exact .more hx ih

theorem covered {xs : List Index} (h : Block xs) :
    ∀ x ps, (x,ps) ∈ xs → ∀ p ∈ ps, Allowed x p := by
  intro x ps hm
  induction h with
  | nil => cases hm
  | more hx _ ih =>
    rcases List.mem_cons.mp hm with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      clear ih hm he
      induction hx with
      | nil => intro p hp; cases hp
      | more a _ tail =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl|h'
        · exact a
        exact tail p h'
    exact ih he
end Z12Delta
namespace Z12Delta
open Zed08
theorem clear {g : List Index} (h : Block g) :
    ∀ (x : ℕ) (ps : List (ℕ × ℕ)), (x,ps) ∈ g → ∀ p ∈ ps,
 ∀ y u v : ℕ, p.1 ≤ y → y ≤ p.2 → 75000 ≤ x → x < y → y < u → u < v →
 x.Prime → y.Prime → u.Prime → v.Prime →
 65535*x*y*u*v ≠ 65536*(x-1)*(y-1)*(u-1)*(v-1)+3 := by
  intro x ps hm p hp y u v hy hy' lx hxy hyu huv px py pu pv he
  have hc : HalfFast.Ys (65535*x) (65536*(x-1)) p.1 (p.2+1) := covered h x ps hm p hp
  have field : Z11Compact.Field (65535*x) (65536*(x-1)) x :=
    ⟨(show Odd 65535 from ⟨32767,by decide⟩).mul (px.odd_of_ne_two (by omega)),
      (show Even 65536 from ⟨32768,by decide⟩).mul_right _,by omega,by omega,by omega⟩
  apply hc.block (m:=x) y hy (Nat.lt_succ_of_le hy') [u,v] field
  refine ⟨?_,?_,rfl,?_⟩
  · simp [List.pairwise_cons]
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hpr : i.Prime := by rcases hi with rfl|rfl|rfl <;> assumption
    exact ⟨hpr,hpr.odd_of_ne_two (by omega),by omega⟩
  · simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
      mul_one,← mul_assoc]
    exact he
end Z12Delta

end Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013
