import Conjectures.OddPerfect.ZelinskyZ12First397.Branch
import Conjectures.OddPerfect.ZelinskyZ12First397.Middle397
import Conjectures.OddPerfect.ZelinskyZ12First397.Sweep
import Conjectures.OddPerfect.ZelinskyZ12First397.Rects397
import Conjectures.OddPerfect.ZelinskyZ12First397.Rect7

namespace Conjectures.OddPerfect.ZelinskyZ12First397

namespace Z12Branch
open Z12Reduce Z12Pair Zed08 Z12Sweep Z12Box397

theorem fifth_bounds {x y u v : ℕ} (ht : Tail 101235 101376 397 4 [x,y,u,v]) :
    719 ≤ x ∧ x ≤ 1399 := by
  have hb := (step_bounds (n:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) ht).1
  obtain ⟨ho,hp,_,he⟩ := ht
  simp [List.pairwise_cons] at ho
  refine ⟨by omega,fifth_le_397 (y:=y) (u:=u) (v:=v) (by omega) (by omega)
    (by omega) (fun p h => (hp p h).1) ?_⟩
  simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
    mul_one,← mul_assoc] at he
  exact he

theorem tail719 {y u v : ℕ} (ht : Tail 101235 101376 397 4 [719,y,u,v]) :
    Possible 24262655 24262656 y ∧ y < u ∧ u < v ∧
    72787965*y*u*v = 72787968*(y-1)*(u-1)*(v-1)+3 := by
  have ht' : Tail 72787965 72787968 719 3 [y,u,v] :=
    (step_bounds (n:=2) (by decide) (by decide) (by decide) (by decide) (by decide) ht).2.2.2.2
  obtain ⟨_,_,hlt,_,ht''⟩ := step_bounds (n:=1) (by decide) (by decide) (by decide)
    (by decide) (by decide) ht'
  have ht0 : 2 ≤ 72787968*(y-1) :=
    (show 2 ≤ 72787968 by decide).trans (Nat.le_mul_of_pos_right _ (by
      have := (ht'.2.1 y (by simp)).1.one_lt;omega))
  obtain ⟨hyp,hyo,hy⟩ := ht'.2.1 y (by simp)
  have ht1 := (step_bounds (n:=0) ((show Odd 72787965 by decide).mul hyo)
    ((show Even 72787968 by decide).mul_right _) hlt ht0 (by omega) ht'').1
  obtain ⟨ho,hp,_,he⟩ := ht'
  simp [List.pairwise_cons] at ho
  simp only [List.prod_cons,List.prod_nil,mProd_cons,show mProd [] = 1 by rfl,
    mul_one,← mul_assoc] at he
  refine ⟨⟨hyp,hyo,u,v,(hp u (by simp)).1,(hp v (by simp)).1,
    by omega,by omega,?_,?_,?_⟩,by omega,by omega,he⟩
  · omega
  · have hh : 72787968*(y-1)-72787965*y =
        3*(24262656*(y-1)-24262655*y) := by omega
    rw [hh,mul_assoc] at ht1
    omega
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [Nat.mul_add]
    simp only [← mul_assoc]
    exact he

end Z12Branch

end Conjectures.OddPerfect.ZelinskyZ12First397
