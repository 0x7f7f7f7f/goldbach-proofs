import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Arithmetic

namespace Conjectures.OddPerfect.ZelinskyZ12Tail283Part2674Part2678Upper4441527

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.SmallRows
open Conjectures.OddPerfect.ZelinskyZ12First313.Z12Pair
open Zed08

def CorrectRow (d x t p a : ℕ) :=
  let P := baseP 17 d*x
  let T := baseT 17 d*(x-1)
  T = t ∧ P = 3*p ∧ 1 < p ∧ Nat.gcd p 3 = 1 ∧
  512 < a ∧ Odd (baseP 17 d) ∧ Even (baseT 17 d) ∧
  baseP 17 d < baseT 17 d ∧ 2 ≤ baseT 17 d ∧ 256 < x

theorem excludeRow {d x y u v t p a b : ℕ}
    (h : CorrectRow d x t p a)
    (r : WideRows.Chain t p a b)
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (px : x.Prime) (py : y.Prime) (pu : u.Prime) (pv : v.Prime)
    (bound : let P := baseP 17 d*x
             let T := baseT 17 d*(x-1)
             max (x+1) (T/(T-P)+1) ≤ y → y ≤ (3*T-1)/(T-P) → a ≤ y ∧ y < b) :
    baseP 17 d*x*y*u*v ≠ baseT 17 d*(x-1)*(y-1)*(u-1)*(v-1)+3 := by
  intro he
  obtain ⟨hts,hps,hlp,hgp,ha,hp,ht,hpt,ht',hm⟩ := h
  have hs : Tail (baseP 17 d) (baseT 17 d) 256 4 [x,y,u,v] := by
    refine ⟨?_,?_,rfl,?_⟩
    · simp [List.pairwise_cons]
      omega
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have hpr : i.Prime := by rcases hi with rfl|rfl|rfl|rfl <;> assumption
      exact ⟨hpr,hpr.odd_of_ne_two (by omega),by omega⟩
    · simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
        mul_one,← mul_assoc]
      exact he
  obtain ⟨_,_,hpx,_,hs'⟩ := step_bounds (n:=2) hp ht hpt ht' (by decide) hs
  have hxo := px.odd_of_ne_two (by omega)
  have hT := ht'.trans (Nat.le_mul_of_pos_right (baseT 17 d) (show 0 < x-1 by omega))
  obtain ⟨hl,hr,_,hgy,_⟩ := step_bounds (n:=1) (hp.mul hxo) (ht.mul_right _) hpx hT (by omega) hs'
  have h₂ : y ≤ (3*(baseT 17 d*(x-1))-1)/(baseT 17 d*(x-1)-baseP 17 d*x) := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hpx)).mpr
    rw [mul_comm]
    omega
  obtain ⟨hya,hyb⟩ := bound (max_le hxy (Nat.div_lt_of_lt_mul hl)) h₂
  exact r.sound y hya hyb
    (WideRows.hit hts hps hlp hgp (ha.trans_le hya) hyu huv py pu pv (Nat.dvd_of_mod_eq_zero hgy) he)

end Conjectures.OddPerfect.ZelinskyZ12Tail283Part2674Part2678Upper4441527
