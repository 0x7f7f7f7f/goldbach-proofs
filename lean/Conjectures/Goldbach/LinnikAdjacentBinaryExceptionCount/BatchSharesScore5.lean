import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesGeometry5
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesProgram5

section FileSharesScore5

/-! Interpretation of the five-coordinate evaluator.
The lower marks are the pullbacks of the four-coordinate decision tree. -/
namespace AdjacentPair.Shares.Cone.Five
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone.Expr
open scoped Classical Topology
noncomputable section
variable {u : Fin 5 → ℝ}

theorem lin_factor (a b : ℤ) (f : Form 5) (hs : ∑ i, u i = 1) :
    linear (factor a b f) u = a + b * linear f u := by
  simp [linear,factor,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hs]

theorem ev_basic (hs : ∑ i, u i = 1) (a : ℤ) :
    (basic a).eval u = a := by
  simp [basic,eval,linear,← mul_sum,hs]

theorem ev_add (a b : Expr 5) : (a+b).eval u = a.eval u + b.eval u := rfl

theorem unused (i j l : Fin 5) : ∃ r, i ≠ r ∧ j ≠ r ∧ l ≠ r := by
  revert i j l
  decide

theorem other_ne (i j : Fin 5) : i ≠ other i j ∧ j ≠ other i j := by
  revert i j
  decide

theorem sum_group (hs : ∑ i, u i = 1) (i j l : Fin 5) :
    ∑ a, restrict (group i j l) u a = 1 := by
  simp [restrict_group hs,Fin.sum_univ_four]

theorem ev_single (hf : Fresh u) (hs : ∑ i, u i = 1) (i : Fin 5) :
    (single i).eval u = 800*(if u i < 1/2 then pair (u i) - 1 else 0) := by
  let j : Fin 5 := if i = 0 then 1 else 0
  have hij : i ≠ j := by unfold j; split <;> omega
  have hf' := group_fresh hf hij (other_ne i j).2 (other_ne i j).1 (unused _ _ _)
  have ht := sum_group hs i j (other i j)
  have hp := Four.ev_pair ht (Four.axis 0) 1 (Four.generic_coordinate hf' ht
    (show Four.axis 0 1 = 0 by decide))
  rw [Four.lin_axis,restrict_group hs] at hp
  change (branch (factor 1 (-2) (limb i))
    ((Four.pairExpr (Four.axis 0) 1).pull (group i j (other i j)) + basic (-800)) (basic 0)).eval u = _
  rw [eval,lin_factor _ _ _ hs,limb_linear,ev_add,pull_eval,restrict_group hs,hp,
    ev_basic hs,ev_basic hs]
  norm_num
  split_ifs <;> linarith

theorem ev_double (hf : Fresh u) (hs : ∑ i, u i = 1) (i j : Fin 5) (hi : i < j) :
    (double i j).eval u = 800*Four.contribution (u i) (u j) := by
  have hf' := group_fresh hf hi.ne (other_ne i j).2 (other_ne i j).1 (unused _ _ _)
  rw [double,pull_eval,Four.ev_two hf' (sum_group hs _ _ _) _ _ (by decide),restrict_group hs]
  rfl

theorem ev_triple (hf : Fresh u) (hs : ∑ i, u i = 1) (i j l : Fin 5)
    (hi : i < j) (hj : j < l) (hx : 1/9 < u i) (hy : u i < u j) (hz : u j < u l) :
    (triple i j l).eval u = 800*subtractLower twoMarks 3 (fun _ => 0) ![u i,u j,u l] := by
  have hf' := group_fresh hf hi.ne hj.ne (hi.trans hj).ne (unused _ _ _)
  have he : restrict (group i j l) u = complete ![u i,u j,u l] := by
    rw [restrict_group hs]
    funext a
    fin_cases a
    · rfl
    · rfl
    · rfl
    · change 1-u i-u j-u l = complete ![u i,u j,u l] (Fin.last 3)
      simp [complete,Fin.sum_univ_three]
      ring
  rw [he] at hf'
  rw [triple,pull_eval,he]
  exact Four.ev_third hf' hx hy hz

theorem wall_pair (hf : Fresh u) (hs : ∑ i, u i = 1) (i j : Fin 5) (hi : i < j) :
    u i + u j ≠ 5/9 := by
  have hf' := group_fresh hf hi.ne (other_ne i j).2 (other_ne i j).1 (unused _ _ _)
  have h := Four.wall_pair hf' (sum_group hs _ _ _) 0 1
  rw [restrict_group hs] at h
  exact h

def indexTriple (k : ℕ) : (Fin 3 ↪o Fin k) ≃
    {p : Fin k × Fin k × Fin k // p.1 < p.2.1 ∧ p.2.1 < p.2.2} where
  toFun t := ⟨(t 0,t 1,t 2),t.strictMono (by decide),t.strictMono (by decide)⟩
  invFun p := .ofStrictMono ![p.1.1,p.1.2.1,p.1.2.2] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact p.2.1
    · exact p.2.1.trans p.2.2
    · exact p.2.2)
  left_inv t := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl

theorem lift_three {k : ℕ} (hk : 3 < k) (x : Fin k → ℝ) (F : (Fin 3 → ℝ) → ℝ) :
    lift F k x =
      ∑ i, ∑ j, ∑ l, if i < j ∧ j < l then F ![x i,x j,x l] else 0 := by
  let f (p : Fin k × Fin k × Fin k) := F ![x p.1,x p.2.1,x p.2.2]
  let a (p : Fin k × Fin k × Fin k) := p.1 < p.2.1 ∧ p.2.1 < p.2.2
  have hm : (∑ p, if a p then f p else 0) =
      ∑ i, ∑ j, ∑ l, if i < j ∧ j < l then F ![x i,x j,x l] else 0 := by
    simp only [Fintype.sum_prod_type,a,f]
  rw [← hm,lift,ite_eq_left hk,← sum_filter, sum_subtype (p := a) _ (fun _ => by simp) f]
  refine Fintype.sum_equiv (indexTriple k) _ _ ?_
  intro t
  change F (x ∘ t) = F ![x (t 0),x (t 1),x (t 2)]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem lift_two {k : ℕ} (hk : 2 < k) (x : Fin k → ℝ) (hx : StrictMono x)
    (hy : ∀ i, 1/9 < x i) (hw : ∀ i j, i < j → x i + x j ≠ 5/9) :
    lift (subtractLower oneMark 2 (fun z => Shares.triple (z 0) (z 1))) k x =
      ∑ i, ∑ j, if i < j then Four.contribution (x i) (x j) else 0 := by
  let f (p : Fin k × Fin k) := Four.contribution (x p.1) (x p.2)
  simp only [lift,hk,ite_true]
  rw [← Fintype.sum_prod_type' (fun i j => if i < j then Four.contribution (x i) (x j) else 0)]
  change _ = ∑ p : Fin k × Fin k, if p.1 < p.2 then f p else 0
  rw [← sum_filter, sum_subtype (p := fun p : Fin k × Fin k => p.1 < p.2) _
    (fun _ => by simp) f]
  refine Fintype.sum_equiv (Four.indexPair k) _ _ ?_
  intro t
  exact Four.two_eq_any (z := x ∘ t) (hy _) (hx (t.strictMono (by decide)))
    (hw _ _ (t.strictMono (by decide)))

set_option maxHeartbeats 5000000 in
theorem ev_hidden (hf : Fresh u) (hs : ∑ i, u i = 1)
    (hx : StrictMono u) (hy : ∀ i, 1/9 < u i) :
    hidden.eval u = 800*(1+threeMarks 5 u) := by
  have h₂ (i j : Fin 5) (h : i < j) := ev_double hf hs i j h
  have h₃ (i j l : Fin 5) (h : i < j) (h' : j < l) :=
    ev_triple hf hs i j l h h' (hy _) (hx h) (hx h')
  rw [threeMarks,step,Pi.add_apply,Pi.add_apply,
    lift_three (by decide),twoMarks,step,Pi.add_apply,Pi.add_apply,
    lift_two (by decide) _ hx hy (wall_pair hf hs),Four.single_eq (by decide) hy]
  simp only [hidden,ev_add,ev_basic hs,ev_single hf hs]
  simp (disch := decide) only [h₂,h₃]
  norm_num [Fin.sum_univ_five,mul_add,mul_ite,twoMarks,step]
  ring


variable {z : Fin 4 → ℝ}

theorem row (hz : z ∈ domain (1/9) 4) :
    1/9 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2 ∧ z 2 < z 3 ∧ z 3 < complete z 4 ∧
      z 0 + z 1 + z 2 + z 3 + complete z 4 = 1 :=
  ⟨hz.2 0,hz.1 (show (0:Fin 5) < 1 by decide),hz.1 (show (1:Fin 5) < 2 by decide),
    hz.1 (show (2:Fin 5) < 3 by decide),hz.1 (show (3:Fin 5) < 4 by decide),
    by
      have h : ∑ i : Fin 5, complete z i = 1 := sum_complete z
      rw [Fin.sum_univ_five] at h
      exact h⟩

theorem row_pos (hz : z ∈ domain (1/9) 4) : ∀ i, 0 < z i ∧ z i < 1 := by
  obtain ⟨hx,hy,hu,hv,hr,hs⟩ := row hz
  intro i
  fin_cases i <;> simp <;> constructor <;> linarith

theorem gates_open (hz : z ∈ domain (1/9) 4) (hr : complete z 4 ≤ 2/5)
    (_hr' : 13/36 < complete z 4) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (ht' : t ≠ univ)
    (hl : 1-2*complete z 4 < ∑ i ∈ t, z i) (hu : 27*(∑ i ∈ t, z i) < 1+18*complete z 4) :
    z ∈ region 4 := by
  obtain ⟨hx,hy,hz',hw,hv,hs⟩ := row hz
  refine mem_region_long (by decide) (by decide) (row_pos hz) ht ht' ?_
  simp only [LongInside,Fin.sum_univ_four]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith,?_⟩
  intro i _
  have hi : 1/9 < z i := by simpa [complete] using hz.2 i.castSucc
  linarith

theorem high_open (hz : z ∈ domain (1/9) 4) (hf : Fresh (complete z))
    (hr : 2/5 < complete z 4) : z ∈ region 4 := by
  obtain ⟨hx,hy,hz',hw,hv,hs⟩ := row hz
  have hn : complete z 4 ≠ 4/9 := by
    have h := hf (factor (-4) 9 (limb 4)) ⟨Pi.single 0 1,
      by norm_num [linear,factor,limb,Fin.sum_univ_five,Pi.single_apply]⟩
    rw [lin_factor _ _ _ (sum_complete z),limb_linear] at h
    push_cast at h
    intro he;exact h (by linarith)
  rcases lt_or_gt_of_ne hn with hr' | hr'
  swap
  · exact mem_region_short (by decide) (by decide) (row_pos hz)
      (by rw [Fin.sum_univ_four]; linarith)
  by_cases hj : 1-2*complete z 4 < z 2
  · refine mem_region_long (t := {2}) (by decide) (by decide) (row_pos hz)
      (by simp) (by decide) ?_
    simp only [LongInside,Fin.sum_univ_four,sum_singleton,mem_singleton,forall_eq]
    split_ands <;> linarith
  · refine mem_region_long (t := {0,1}) (by decide) (by decide) (row_pos hz)
      (by simp) (by decide) ?_
    simp only [LongInside,Fin.sum_univ_four,sum_pair (show (0:Fin 4) ≠ 1 by decide),
      mem_insert,mem_singleton]
    refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
      by linarith,?_⟩
    rintro i (rfl | rfl) <;> linarith

def test (u : Fin 5 → ℝ) (t : Form 5) : Prop :=
  1-2*u 4 < linear t u ∧ 27*linear t u < 1+18*u 4

theorem ev_gates (hs : ∑ i, u i = 1) (e f : Expr 5) (ts : List (Form 5)) :
    (gates e f ts).eval u = if ∃ t ∈ ts, test u t then e.eval u else f.eval u := by
  induction ts with
  | nil => simp [gates]
  | cons t ts ih =>
    have h₁ : 0 < linear (factor (-1) 2 (limb 4)+t) u ↔ 1-2*u 4 < linear t u := by
      rw [linear_add,LinearMap.add_apply,lin_factor _ _ _ hs,limb_linear]
      push_cast
      constructor <;> intro <;> linarith
    have h₂ : 0 < linear (factor 1 18 (limb 4)+factor 0 (-27) t) u ↔
        27*linear t u < 1+18*u 4 := by
      rw [linear_add,LinearMap.add_apply,lin_factor _ _ _ hs,lin_factor _ _ _ hs,limb_linear]
      push_cast
      constructor <;> intro <;> linarith
    simp only [gates,eval,ih,h₁,h₂,List.mem_cons,exists_eq_or_imp]
    unfold test
    split_ifs <;> grind

set_option maxHeartbeats 1000000 in
theorem menu_mem (z : Fin 4 → ℝ) {t : Finset (Fin 4)} (ht : t.Nonempty)
    (ht' : t ≠ univ) : ∃ a ∈ menu, linear a (complete z) = ∑ i ∈ t, z i := by
  have h : ∀ t : Finset (Fin 4), t.Nonempty → t ≠ univ →
      t ∈ [{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3}] := by decide
  have he := h t ht ht'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨limb 0,by simp [menu],by simp [limb_linear];rfl⟩
  · exact ⟨limb 1,by simp [menu],by simp [limb_linear];rfl⟩
  · exact ⟨limb 2,by simp [menu],by simp [limb_linear];rfl⟩
  · exact ⟨limb 3,by simp [menu],by simp [limb_linear];rfl⟩
  · exact ⟨limb 0+limb 1,by simp [menu],by simp [linear_add,limb_linear];rfl⟩
  · exact ⟨limb 0+limb 2,by simp [menu],by simp [linear_add,limb_linear];rfl⟩
  · exact ⟨limb 0+limb 3,by simp [menu],by simp [linear_add,limb_linear];rfl⟩
  · exact ⟨limb 1+limb 2,by simp [menu],by simp [linear_add,limb_linear];rfl⟩
  · exact ⟨limb 1+limb 3,by simp [menu],by simp [linear_add,limb_linear];rfl⟩
  · exact ⟨limb 2+limb 3,by simp [menu],by simp [linear_add,limb_linear];rfl⟩
  · exact ⟨limb 0+limb 1+limb 2,by simp [menu],by simp [linear_add,limb_linear,add_assoc];rfl⟩
  · exact ⟨limb 0+limb 1+limb 3,by simp [menu],by simp [linear_add,limb_linear,add_assoc];rfl⟩
  · exact ⟨limb 0+limb 2+limb 3,by simp [menu],by simp [linear_add,limb_linear,add_assoc];rfl⟩
  · exact ⟨limb 1+limb 2+limb 3,by simp [menu],by simp [linear_add,limb_linear,add_assoc];rfl⟩
set_option maxHeartbeats 4000000 in
theorem menu_gate (hz : z ∈ domain (1/9) 4) (hr : complete z 4 ≤ 2/5) :
    z ∈ region 4 ↔ 13/36 < complete z 4 ∧ ∃ t ∈ menu, test (complete z) t := by
  have hw : ∑ i, z i + complete z 4 = 1 := by
    rw [Fin.sum_univ_four]
    exact (row hz).2.2.2.2.2
  constructor
  · rintro ⟨b,⟨δ,hδ,_,_,_,h⟩,hb⟩
    have hc : b.col.contains z := fun i => ⟨(hb i).1.le,(hb i).2.le⟩
    rcases h with hs | ⟨t,ht,ht',hl⟩
    · have h := hs _ hc
      change 2 * (∑ i, z i) + δ ≤ 1 + 1/9 at h
      linarith
    · let tt : Finset (Fin 4) := t
      obtain ⟨a,ha,he⟩ := menu_mem z (t := tt) ht ht'
      have ⟨_,h1,h2,_,_,h4,_⟩ := hl _ hc
      change (∑ i, z i) + δ ≤ 23/36 at h1
      change δ ≤ (∑ i ∈ tt, z i) - (2 * (∑ i, z i) - 1) at h2
      change 2 * (∑ i, z i) - 1 + 3 * (∑ i ∈ tt, z i) - 1 + δ ≤ 1/9 at h4
      refine ⟨by linarith,a,ha,?_⟩
      rw [test,he]
      constructor <;> linarith
  rintro ⟨h,t,ht,hh⟩
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at ht
  unfold test at hh
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gates_open hz hr h {0} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {1} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {2} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {3} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {0,1} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {0,2} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {0,3} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {1,2} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {1,3} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {2,3} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {0,1,2} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {0,1,3} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {0,2,3} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)
  · exact gates_open hz hr h {1,2,3} (by simp) (by decide)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.1)
      (by simpa [linear_add,limb_linear,add_assoc] using! hh.2)

theorem ev_select (hz : z ∈ domain (1/9) 4) (hf : Fresh (complete z)) (e f : Expr 5) :
    (select e f).eval (complete z) =
      if z ∈ region 4 then e.eval (complete z) else f.eval (complete z) := by
  simp only [select,eval,lin_factor _ _ _ (sum_complete z),limb_linear,
    ev_gates (sum_complete z)]
  push_cast
  split
  · next h =>
    simp [high_open hz hf (by linarith)]
  · next h =>
    simp only [menu_gate hz (by linarith)]
    split_ifs <;> first | rfl | exfalso; grind

theorem at_row (hz : z ∈ domain (1/9) 4) (hf : Fresh (complete z)) :
    main.eval (complete z) / 800 = value 4 z := by
  rw [value,Pi.add_apply,Pi.add_apply,Pi.one_apply,Pi.one_apply,fiveMarks,
    step_small (by decide),fourMarks,add_comm (_:ℝ) 1,step_current hz,
    main,ev_select hz hf,ev_basic (sum_complete z),ev_hidden hf (sum_complete z) hz.1 hz.2]
  split <;> norm_num

theorem in_walls (hz : z ∈ domain (1/9) 4) : ∀ i ∈ walls, 0 ≤ linear i (complete z) := by
  intro i hi
  simp only [walls,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [lin_factor _ _ _ (sum_complete z),limb_linear]
    push_cast
    linarith [hz.2 0]
  · rw [sub_linear,limb_linear,limb_linear]
    exact sub_nonneg.mpr (hz.1 (by decide : (0:Fin 5)<1)).le
  · rw [sub_linear,limb_linear,limb_linear]
    exact sub_nonneg.mpr (hz.1 (by decide : (1:Fin 5)<2)).le
  · rw [sub_linear,limb_linear,limb_linear]
    exact sub_nonneg.mpr (hz.1 (by decide : (2:Fin 5)<3)).le
  · rw [sub_linear,limb_linear,limb_linear]
    exact sub_nonneg.mpr (hz.1 (by decide : (3:Fin 5)<4)).le

end
end AdjacentPair.Shares.Cone.Five

end FileSharesScore5

section FileSharesFive

/-! Connection between the signed evaluator and the fifth degree cost. -/
namespace AdjacentPair.Shares.Cone.Five
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone.Expr
open Packed

theorem start : (scope 0x165615535f85).map chart.T.form = walls ∧
    ∀ i ∈ scope 0x165615535f85, i < chart.T.n := by decide +kernel

theorem part_four (h : Win 0x165615535f85 12838226969653068008163745) :
    part 4 ≤ 17831/1000000 := by
  have H := (Chart.simple chart_sound same.1 same.2 start.2 h).part (d := 4) (by
    filter_upwards [ae_fresh 4] with z hf
    intro hz _
    refine ⟨⟨⟨hf,sum_complete z⟩,?_⟩,?_⟩
    · intro i hi
      apply in_walls hz
      rw [← start.1]
      exact List.mem_map.mpr ⟨i,hi,rfl⟩
    · rw [at_row hz hf])
  norm_num [Nat.factorial,scale] at H
  linarith only [H]

end AdjacentPair.Shares.Cone.Five

end FileSharesFive

section FileSharesProjection

/-! A permutation of the full shares preserves the affine volume used in
the cost. Lift to one extra variable and remove the resulting shear. -/
namespace AdjacentPair.Shares.Projection
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone
open scoped Classical Topology
noncomputable section
variable {d : ℕ}

def change (p : Equiv.Perm (Fin (d+1))) (z : Fin d → ℝ) (i : Fin d) : ℝ :=
  complete z (p i.castSucc)

theorem change_complete (p : Equiv.Perm (Fin (d+1))) (z : Fin d → ℝ) :
    complete (change p z) = complete z ∘ p := by
  funext i
  induction i using Fin.lastCases with
  | cast => simp [complete,change]
  | last =>
    have hs := Equiv.sum_comp p (complete z)
    rw [Fin.sum_univ_castSucc,sum_complete] at hs
    simp only [complete,Fin.snoc_last,Function.comp_apply]
    exact sub_eq_of_eq_add' hs.symm

theorem measurable_change (p : Equiv.Perm (Fin (d+1))) :
    Measurable (change p) := by
  unfold change
  exact Measurable.of_eval fun _ => (measurable_pi_apply _).comp continuous_complete.measurable

def shift (p : Equiv.Perm (Fin (d+1))) (t : ℝ) : Fin d → ℝ :=
  fun i => if p i.castSucc = Fin.last d then 1-t else 0

theorem shear (p : Equiv.Perm (Fin (d+1))) :
    MeasurePreserving (fun z : (Fin d → ℝ) × ℝ => (z.1 + shift p z.2,z.2)) := by
  have hS : Measurable (shift p) := by
    refine Measurable.of_eval fun i => ?_
    unfold shift
    by_cases h : p i.castSucc = Fin.last d <;> simp [h]
    fun_prop
  have hm : MeasurePreserving
      (fun z : ℝ × (Fin d → ℝ) => (z.1,z.2+shift p z.1)) :=
    MeasurePreserving.skew_product (g := fun t x => x + shift p t)
      (MeasurePreserving.id volume) (by
        unfold Function.uncurry
        exact measurable_snd.add (hS.comp measurable_fst))
      (Eventually.of_forall fun t => (measurePreserving_add_right volume (shift p t)).map_eq)
  exact Measure.measurePreserving_swap.comp (hm.comp Measure.measurePreserving_swap)


theorem change_preserving (p : Equiv.Perm (Fin (d+1))) :
    MeasurePreserving (change p) := by
  have h₁ : MeasurePreserving (fun x : Fin (d+1) → ℝ => x ∘ p) := by
    convert volume_measurePreserving_piCongrLeft (fun _ => ℝ) p.symm using 1
    funext x j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) p.symm x (p j)
    simpa using h.symm
  let f := fun z : (Fin d → ℝ) × ℝ => (change p z.1,z.2)
  have hm : Measurable f := ((measurable_change p).comp measurable_fst).prodMk measurable_snd
  have h₂ : MeasurePreserving (f ∘ split) := by
    convert (shear p).comp (preserving.comp h₁) using 1
    funext x
    have hs := Equiv.sum_comp p x
    apply Prod.ext
    · funext i
      simp only [f,split,Function.comp_apply,change,Pi.add_apply,shift,hs]
      generalize hi : p i.castSucc = j
      induction j using Fin.lastCases with
      | cast j => simp [complete]
      | last =>
        simp [complete,Fin.sum_univ_castSucc]
        ring
    · exact hs.symm
  have h₃ : MeasurePreserving f := by
    refine ⟨hm,?_⟩
    calc
      _ = Measure.map f (Measure.map (split (d := d)) volume) := by rw [preserving.map_eq]
      _ = _ := by rw [Measure.map_map hm preserving.measurable,h₂.map_eq]
  refine ⟨measurable_change p,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_change p) hs]
  have h := h₃.measure_preimage (hs.prod (measurableSet_Ioc (a := (0:ℝ)) (b := 1))).nullMeasurableSet
  change volume ((change p ⁻¹' s) ×ˢ Set.Ioc (0:ℝ) 1) =
    volume (s ×ˢ Set.Ioc (0:ℝ) 1) at h
  simpa [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc] using h

theorem change_inv (p : Equiv.Perm (Fin (d+1))) (z : Fin d → ℝ) :
    change p.symm (change p z) = z := by
  funext i
  rw [change,change_complete]
  simp [complete]

def action (p : Equiv.Perm (Fin (d+1))) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun := change p
  invFun := change p.symm
  left_inv := change_inv p
  right_inv := change_inv p.symm
  measurable_toFun := measurable_change p
  measurable_invFun := measurable_change _

theorem change_equiv (p : Equiv.Perm (Fin (d+1))) : MeasurePreserving (action p) :=
  change_preserving p

theorem unique_sort {p q : Equiv.Perm (Fin (d+1))} {z : Fin d → ℝ}
    (hp : change p.symm z ∈ domain (1/9) d) (hq : change q.symm z ∈ domain (1/9) d) :
    p = q := by
  have h := hp.1
  have g := hq.1
  rw [change_complete] at h g
  let e (i) := p (q.symm i)
  have he : StrictMono e := by
    intro a b hab
    apply (h.lt_iff_lt).mp
    simpa [e] using g hab
  have hc : (univ : Finset (Fin (d+1))).card = d+1 := by simp
  have h₁ := Finset.orderEmbOfFin_unique hc (f := e) (fun _ => mem_univ _) he
  have h₂ := Finset.orderEmbOfFin_unique hc (f := id) (fun _ => mem_univ _) strictMono_id
  apply Equiv.ext
  intro i
  simpa [e] using congrFun (h₁.trans h₂.symm) (q i)

variable {n : ℕ}

def marks (t : Fin 4 ↪o Fin (4+n)) := univ.map t.toEmbedding

theorem marks_mem (t : Fin 4 ↪o Fin (4+n)) (i : Fin 4) : t i ∈ marks t :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem marks_card (t : Fin 4 ↪o Fin (4+n)) : (marks t)ᶜ.card = n := by
  simp [marks,card_compl]

def rest (t : Fin 4 ↪o Fin (4+n)) := (marks t)ᶜ.orderEmbOfFin (marks_card t)

theorem rest_mem (t : Fin 4 ↪o Fin (4+n)) (i : Fin n) : rest t i ∉ marks t :=
  mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)

theorem append_inj (t : Fin 4 ↪o Fin (4+n)) :
    Function.Injective (Fin.append (⇑t) (⇑(rest t))) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right]
  · intro h;rw [t.injective h]
  · intro h;exact False.elim (rest_mem _ _ (h ▸ marks_mem _ _))
  · intro h;exact False.elim (rest_mem _ _ (h.symm ▸ marks_mem _ _))
  · intro h;rw [(rest t).injective h]

def order (t : Fin 4 ↪o Fin (4+n)) : Equiv.Perm (Fin (4+n)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (append_inj t))

theorem order_first (t : Fin 4 ↪o Fin (4+n)) (i : Fin 4) : order t (Fin.castAdd n i) = t i :=
  Fin.append_left _ _ _

theorem order_last (t : Fin 4 ↪o Fin (4+n)) (i : Fin n) : order t (Fin.natAdd 4 i) = rest t i :=
  Fin.append_right _ _ _

theorem order_inj : Function.Injective (order (n := n)) := by
  intro t t' h
  ext i
  rw [← order_first,← order_first t',h]

theorem lower_bound {f g : (Fin (4+n) → ℝ) → ℝ} (hg : Integrable g)
    (hgn : ∀ z, 0 ≤ g z)
    (h : ∀ z ∈ domain (1/9) (4+n), f z ≤
      ∑ t : Fin 4 ↪o Fin (4+(n+1)), g (change (order t) z)) :
    (∫ z in domain (1/9) (4+n), f z) ≤ ∫ z, g z := by
  let D := domain (1/9) (4+n)
  have hD := measurableSet_domain (1/9) (4+n)
  let G (t : Fin 4 ↪o Fin (4+(n+1))) := (change (order t).symm ⁻¹' D).indicator g
  have h₁ (t) : Integrable (G t) :=
    hg.indicator (hD.preimage (measurable_change _))
  have h₂ (t : Fin 4 ↪o Fin (4+(n+1))) : Integrable (D.indicator (g ∘ change (order t))) :=
    ((change_preserving (d := 4+n) (order t)).integrable_comp hg.aestronglyMeasurable |>.mpr hg).indicator hD
  have he (t : Fin 4 ↪o Fin (4+(n+1))) :
      (∫ z, D.indicator (g ∘ change (order t)) z) = ∫ z, G t z := by
    refine Eq.trans ?_ ((change_equiv (d := 4+n) (order t)).integral_comp' (G t))
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ D
    · simp [G,action,hz,change_inv]
    · simp [G,action,hz,change_inv]
  have h₃ : Integrable (fun z => ∑ t, G t z) := integrable_finsetSum _ fun t _ => h₁ t
  have h₄ : Integrable (fun z => ∑ t : Fin 4 ↪o Fin (4+(n+1)),
      D.indicator (g ∘ change (order t)) z) := integrable_finsetSum _ fun t _ => h₂ t
  rw [← integral_indicator hD]
  by_cases hf : Integrable (D.indicator f)
  swap
  · rw [integral_undef hf]
    exact integral_nonneg hgn
  apply le_trans (integral_mono hf h₄ ?_)
  · rw [integral_finsetSum _ (fun t _ => h₂ t)]
    simp_rw [he]
    rw [← integral_finsetSum _ (fun t _ => h₁ t)]
    refine integral_mono h₃ hg ?_
    intro z
    by_cases hz : ∃ t : Fin 4 ↪o Fin (4+(n+1)), change (order t).symm z ∈ D
    · obtain ⟨t,ht⟩ := hz
      change (∑ i, G i z) ≤ g z
      rw [sum_eq_single t]
      · exact le_of_eq (Set.indicator_of_mem (show z ∈ change (order t).symm ⁻¹' D from ht) g)
      · intro b _ hbt
        apply Set.indicator_of_notMem (s := change (order b).symm ⁻¹' D)
        intro hb
        exact hbt (order_inj (unique_sort hb ht))
      · simp
    · push Not at hz
      simp [G,hz,hgn]
  · intro z
    by_cases hz : z ∈ D
    · simpa [hz] using h z hz
    · simp [hz]

variable {j k : ℕ}

def chosen (t : Fin j ↪o Fin k) := univ.map t.toEmbedding

theorem chosen_mem (t : Fin j ↪o Fin k) (i : Fin j) : t i ∈ chosen t :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem chosen_card (t : Fin j ↪o Fin k) : (chosen t).card = j := by
  simp [chosen]

theorem chosen_inj : Function.Injective (chosen (j := j) (k := k)) := by
  intro t u he
  have hc := chosen_card t
  have hu : ∀ i, u i ∈ chosen t := by rw [he];exact chosen_mem u
  have ht' := orderEmbOfFin_unique hc (chosen_mem t) t.strictMono
  have hu' := orderEmbOfFin_unique hc hu u.strictMono
  exact DFunLike.ext' (ht'.trans hu'.symm)

theorem chosen_onto (s : Finset (Fin k)) (hs : s.card = j) :
    chosen (s.orderEmbOfFin hs) = s := map_orderEmbOfFin_univ s hs

theorem chosen_all (j k : ℕ) :
    (univ : Finset (Fin j ↪o Fin k)).image chosen = univ.powersetCard j := by
  ext s
  rw [mem_image,mem_powersetCard]
  constructor
  · rintro ⟨t,_,rfl⟩
    exact ⟨subset_univ _,chosen_card _⟩
  · rintro ⟨_,hs⟩
    exact ⟨s.orderEmbOfFin hs,mem_univ _,chosen_onto s hs⟩

theorem card_embeddings (j k : ℕ) :
    Fintype.card (Fin j ↪o Fin k) = k.choose j := by
  rw [← card_univ,← card_image_of_injective _ chosen_inj,chosen_all]
  simp

theorem extensions (u : Fin j ↪o Fin k) (n : ℕ) (h : j ≤ n) :
    #{t : Fin n ↪o Fin k | chosen u ⊆ chosen t} = (k-j).choose (n-j) := by
  rw [← card_image_of_injective _ chosen_inj]
  have he : (univ.filter fun t : Fin n ↪o Fin k => chosen u ⊆ chosen t).image chosen =
      (univ.powersetCard n).filter (chosen u ⊆ ·) := by
    rw [← chosen_all]
    ext s
    simp only [mem_image,mem_filter,mem_univ,true_and]
    grind
  rw [he,card_filter_powersetCard_subset _ _ n (subset_univ _) (by simpa [chosen_card] using h)]
  simp [chosen_card]

theorem chosen_trans (t : Fin n ↪o Fin k) (a : Fin j ↪o Fin n) :
    chosen (a.trans t) ⊆ chosen t := by
  intro i hi
  obtain ⟨b,_,rfl⟩ := mem_map.mp hi
  exact chosen_mem t (a b)

theorem chosen_split (t : Fin n ↪o Fin k) (u : Fin j ↪o Fin k)
    (h : chosen u ⊆ chosen t) : ∃ a : Fin j ↪o Fin n, a.trans t = u := by
  have hm (i) : ∃ b, t b = u i := by
    obtain ⟨b,_,hb⟩ := mem_map.mp (h (chosen_mem u i))
    exact ⟨b,hb⟩
  choose a ha using hm
  have ht : StrictMono a := by
    intro i j hij
    exact (t.lt_iff_lt).mp (by rw [ha,ha]; exact u.strictMono hij)
  exact ⟨.ofStrictMono a ht,DFunLike.ext _ _ ha⟩

theorem inside_sum (t : Fin n ↪o Fin k) (F : (Fin j ↪o Fin k) → ℝ) :
    (∑ a : Fin j ↪o Fin n, F (a.trans t)) =
      ∑ u, if chosen u ⊆ chosen t then F u else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun a _ => a.trans t) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _,chosen_trans _ _⟩
  · intro a _ b _ hab
    exact DFunLike.ext _ _ fun i => t.injective (DFunLike.congr_fun hab i)
  · intro u hu
    obtain ⟨a,ha⟩ := chosen_split t u (mem_filter.mp hu).2
    exact ⟨a,mem_univ _,ha⟩

theorem nested_sum (h : j ≤ n) (F : (Fin j ↪o Fin k) → ℝ) :
    (∑ t : Fin n ↪o Fin k, ∑ a : Fin j ↪o Fin n, F (a.trans t)) =
      ((k-j).choose (n-j):ℝ) * ∑ u, F u := by
  simp_rw [inside_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,extensions _ _ h]

def jump (v : ℝ) : ℝ :=
  (if 37/100 < v then 18/5 else 0) + (if 44/100 < v then -(3/2) else 0) +
  (if 50/100 < v then 3/4 else 0)

def fix (z : Fin 4 → ℝ) : ℝ :=
  let r := 1 - ∑ i, z i
  (-(53/2))*(1-3*r) + (∑ a : Fin 2 ↪o Fin 4, jump (z (a 0)+z (a 1))) - 6*jump r

theorem jump_cancel (x : Fin 6 → ℝ) (hs : ∑ i, x i = 1) :
    (∑ t : Fin 4 ↪o Fin 6, jump (1 - ∑ i, (x ∘ t) i)) =
      ∑ b : Fin 2 ↪o Fin 6, jump (x (b 0)+x (b 1)) := by
  let inv (t : Fin 4 ↪o Fin 6) := (chosen t)ᶜ.orderEmbOfFin
    (show (chosen t)ᶜ.card = 2 by simp [card_compl,chosen_card])
  have he (t) : chosen (inv t) = (chosen t)ᶜ := chosen_onto _ _
  have hi : Function.Injective inv := by
    intro t t' h
    apply chosen_inj
    apply compl_injective
    rw [← he,← he,h]
  have hb : Function.Bijective inv := by
    apply (Fintype.bijective_iff_injective_and_card inv).mpr
    exact ⟨hi,by rw [card_embeddings,card_embeddings];decide⟩
  refine Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ ?_
  intro t
  have h := sum_add_sum_compl (chosen t) x
  rw [hs,← he] at h
  simp only [chosen,sum_map] at h
  rw [Fin.sum_univ_two] at h
  exact congrArg jump (sub_eq_of_eq_add' h.symm)

theorem fix_cancel (x : Fin 6 → ℝ) (hs : ∑ i, x i = 1) :
    (∑ t : Fin 4 ↪o Fin 6, fix (x ∘ t)) = 0 := by
  have h₁ := nested_sum (n := 4) (j := 1) (by decide)
    (fun b : Fin 1 ↪o Fin 6 => x (b 0))
  have h₂ := nested_sum (n := 4) (j := 2) (by decide)
    (fun b : Fin 2 ↪o Fin 6 => jump (x (b 0)+x (b 1)))
  have he {m : ℕ} (y : Fin m → ℝ) : (∑ a : Fin 1 ↪o Fin m, y (a 0)) = ∑ i, y i :=
    Fintype.sum_equiv (singleIndex m) _ _ (fun _ => rfl)
  have h₁' : (∑ t : Fin 4 ↪o Fin 6, ∑ i, (x ∘ t) i) = 10 := by
    rw [he,hs] at h₁
    norm_num [Nat.choose] at h₁
    refine Eq.trans ?_ h₁
    exact sum_congr rfl (fun t _ => (he (x ∘ t)).symm)
  norm_num [Nat.choose] at h₂
  simp only [fix,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,
    card_univ,card_embeddings,nsmul_eq_mul,h₁',jump_cancel x hs]
  rw [show Nat.choose 6 4 = 15 by decide]
  change -(53/2:ℝ)*(15*(1:ℝ)-3*(15*(1:ℝ)-10))+
    (∑ t : Fin 4 ↪o Fin 6, ∑ a : Fin 2 ↪o Fin 4,
      jump (x (t (a 0))+x (t (a 1)))) - _ = 0
  rw [h₂]
  ring

def two := subtractLower oneMark 2 (fun z => triple (z 0) (z 1))
def three := subtractLower twoMarks 3 (fun _ => 0)
def four := subtractLower threeMarks 4 (fun _ => 0)

def signed (k : ℕ) (z : Fin 4 → ℝ) : ℝ :=
  1 / k.choose 4 + oneMark 4 z / (k-1).choose 3 +
    lift two 4 z / (k-2).choose 2 + lift three 4 z / (k-3).choose 1 +
    four z + if k = 6 then fix z / 15 else 0

theorem aggregate (x : Fin k → ℝ) (F : (Fin j → ℝ) → ℝ) (hk : 4 < k) (hj : j < 4) :
    (∑ t : Fin 4 ↪o Fin k, lift F 4 (x ∘ t) / (k-j).choose (4-j)) = lift F k x := by
  have hp : (0:ℝ) < (k-j).choose (4-j) := by
    exact_mod_cast Nat.choose_pos (by omega : 4-j ≤ k-j)
  rw [← sum_div]
  simp only [lift,hj,hj.trans hk,↓reduceIte]
  rw [div_eq_iff hp.ne',mul_comm]
  exact nested_sum hj.le (fun b : Fin j ↪o Fin k => F (x ∘ b))

theorem signed_sum (x : Fin k → ℝ) (hk : 4 < k) (hs : ∑ i, x i = 1) :
    (∑ t : Fin 4 ↪o Fin k, signed k (x ∘ t)) = 1 + fourMarks k x := by
  have hp : (0:ℝ) < k.choose 4 := by exact_mod_cast Nat.choose_pos hk.le
  have h₁ : (∑ t : Fin 4 ↪o Fin k, oneMark 4 (x ∘ t) / (k-1).choose 3) =
      oneMark k x := by
    simp only [oneMark,step,Pi.add_apply,Pi.zero_apply,zero_add]
    exact aggregate x _ hk (by decide)
  have he : (∑ t : Fin 4 ↪o Fin k, if k = 6 then fix (x ∘ t) / 15 else 0) = 0 := by
    by_cases h : k = 6
    · subst k; simp [← sum_div,fix_cancel x hs]
    · simp [h]
  simp only [signed,sum_add_distrib,sum_const,card_univ,card_embeddings,nsmul_eq_mul,
    he,add_zero,h₁]
  rw [aggregate (j := 2) x two hk (by decide),aggregate (j := 3) x three hk (by decide),
    mul_one_div_cancel hp.ne']
  change 1+oneMark k x+lift two k x+lift three k x+_ =
    1+(oneMark k x+lift two k x+lift three k x+lift four k x)
  simp only [lift,hk,↓reduceIte,add_assoc]

theorem realizable_three : Realizable threeMarks :=
  realizable_zero_step realizable_twoMarks 3

theorem realizable_four : Realizable fourMarks :=
  realizable_zero_step realizable_three 4

def Small (f : (Fin 4 → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ z ∈ Set.Icc 0 1, |f z| ≤ C

namespace Small
variable {f g : (Fin 4 → ℝ) → ℝ}

theorem add (hf : Small f) (hg : Small g) : Small (fun z => f z + g z) := by
  obtain ⟨hf,C,hC⟩ := hf
  obtain ⟨hg,D,hD⟩ := hg
  exact ⟨hf.add hg,C+D,fun z hz => (abs_add_le ..).trans (add_le_add (hC z hz) (hD z hz))⟩

theorem sub (hf : Small f) (hg : Small g) : Small (fun z => f z - g z) := by
  obtain ⟨hf,C,hC⟩ := hf
  obtain ⟨hg,D,hD⟩ := hg
  exact ⟨hf.sub hg,C+D,fun z hz => (abs_sub ..).trans (add_le_add (hC z hz) (hD z hz))⟩

theorem div (hf : Small f) (a : ℝ) : Small (fun z => f z / a) := by
  obtain ⟨hf,C,hC⟩ := hf
  refine ⟨hf.div_const a,C / |a|,?_⟩
  intro z hz
  rw [abs_div]
  exact div_le_div_of_nonneg_right (hC _ hz) (abs_nonneg _)

theorem const (a : ℝ) : Small (fun _ => a) :=
  ⟨measurable_const, |a|,fun _ _ => le_rfl⟩

theorem weight {g : Weight} (h : Realizable g) : Small (g 4) := by
  obtain ⟨hm,C,hC⟩ := h.1 4
  exact ⟨hm,C,fun z _ => hC z⟩

end Small

theorem fix_small : Small fix := by
  have hj : Measurable jump := by
    unfold jump
    exact ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const).add
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)).add
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  have hJ (x) : |jump x| ≤ 6 := by unfold jump;split_ifs <;> norm_num
  refine ⟨?_,400,?_⟩
  · unfold fix
    dsimp only
    exact ((Measurable.add (by fun_prop)
      (Finset.measurable_fun_sum _ fun i _ => hj.comp (by fun_prop))).sub
      (measurable_const.mul (hj.comp (by fun_prop))))
  intro z hz
  have hs : |∑ a : Fin 2 ↪o Fin 4, jump (z (a 0)+z (a 1))| ≤ 36 := by
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (fun i _ => hJ _)).trans ?_
    rw [sum_const,card_univ,card_embeddings,nsmul_eq_mul]
    norm_num [Nat.choose]
  have h0 : 0 ≤ ∑ i, z i := sum_nonneg fun i _ => hz.1 i
  have h1 : ∑ i, z i ≤ 4 := by simpa using sum_le_sum (s := univ) (fun i _ => hz.2 i)
  unfold fix
  dsimp only
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  norm_num
  have h₂ := hJ (1-∑ i, z i)
  have h₃ : |1-3*(1-∑ i, z i)| ≤ 10 := abs_le.mpr (by constructor <;> linarith)
  linarith

theorem signed_small (k : ℕ) : Small (signed k) := by
  have h₁ := Small.weight realizable_oneMark
  have h₂ : Small (lift two 4) := by
    have h := (Small.weight realizable_twoMarks).sub h₁
    simpa only [twoMarks,step,Pi.add_apply,add_sub_cancel_left,two] using h
  have h₃ : Small (lift three 4) := by
    have h := (Small.weight realizable_three).sub (Small.weight realizable_twoMarks)
    simpa only [threeMarks,step,Pi.add_apply,add_sub_cancel_left,three] using h
  have h₄ : Small four := by
    obtain ⟨hg,C,hC⟩ := realizable_three.1 5
    refine ⟨(measurable_const.sub (measurable_const.add
      (hg.comp continuous_complete.measurable))).indicator (measurableSet_available 4),1+|C|,?_⟩
    intro z _
    unfold four subtractLower
    by_cases hz : z ∈ available 4
    · rw [Set.indicator_of_mem hz,zero_sub,abs_neg]
      refine (abs_add_le ..).trans ?_
      rw [abs_one]
      exact add_le_add le_rfl ((hC _).trans (le_abs_self C))
    · rw [Set.indicator_of_notMem hz,abs_zero];positivity
  have h₅ : Small (fun z => if k = 6 then fix z / 15 else 0) := by
    by_cases h : k = 6
    · simp only [h,↓reduceIte];exact fix_small.div 15
    · simp only [h,↓reduceIte];exact Small.const _
  exact (((((Small.const _).add (h₁.div _)).add (h₂.div _)).add (h₃.div _)).add h₄).add h₅

end
end AdjacentPair.Shares.Projection

end FileSharesProjection

section FileSharesProjected

/-! Separate the four selected shares and the remaining ordered simplex. -/
namespace AdjacentPair.Shares.Projection
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone
open scoped Classical Topology
noncomputable section
variable {m n : ℕ}

def separate (z : Fin (m+n) → ℝ) : (Fin m → ℝ) × (Fin n → ℝ) :=
  (fun i => z (Fin.castAdd n i),fun i => z (Fin.natAdd m i))

theorem sep_volume : MeasurePreserving (separate (m := m) (n := n)) := by
  have h : MeasurePreserving (fun x : Fin (m+n) → ℝ => x ∘ finSumFinEquiv (m := m) (n := n)) := by
    convert volume_measurePreserving_piCongrLeft (fun _ => ℝ)
      (finSumFinEquiv (m := m) (n := n)).symm using 1
    funext x j
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
      finSumFinEquiv.symm x (finSumFinEquiv j)
    simpa using he.symm
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)).comp h

def residual (x : Fin 4 → ℝ) := 1-∑ i, x i

def window : Set (Fin 4 → ℝ) :=
  {x | StrictMono x ∧ (∀ i, 1/9 < x i) ∧ 2/9 < residual x}

def finish (r : ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.snoc y (r-∑ i, y i)

def tails (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | StrictMono (finish r y) ∧ ∀ i, 1/9 < finish r y i}

def both (n : ℕ) : Set ((Fin 4 → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 ∈ window ∧ p.2 ∈ tails n (residual p.1)}

def ration (n : ℕ) : (Fin 4 → ℝ) × (Fin n → ℝ) → ℝ :=
  (both n).indicator fun p => |signed (4+(n+1)) p.1| /
    (∏ i, p.1 i) / ∏ i, finish (residual p.1) p.2 i

theorem sum_finish (r : ℝ) (y : Fin n → ℝ) : ∑ i, finish r y i = r := by
  simp [Fin.sum_univ_castSucc,finish]

theorem window_meas : MeasurableSet window := by
  simp only [window,StrictMono,Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.iInter; intro
  all_goals apply measurableSet_lt <;> first | fun_prop | unfold residual; fun_prop

theorem finish_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => finish p.1 p.2) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases <;> simp [finish] <;> fun_prop

theorem pair_cont : Continuous
    (fun p : (Fin 4 → ℝ) × (Fin n → ℝ) => finish (residual p.1) p.2) :=
  finish_cont.comp (show Continuous (fun p : (Fin 4 → ℝ) × (Fin n → ℝ) =>
    (residual p.1,p.2)) by unfold residual; fun_prop)

theorem both_meas : MeasurableSet (both n) := by
  unfold both
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (window_meas.preimage measurable_fst) ?_
  simp only [tails,Set.mem_ofPred_eq]
  simp only [StrictMono,Set.ofPred_and,Set.ofPred_forall]
  have hm (i : Fin (n+1)) := (measurable_pi_apply i).comp (pair_cont (n := n)).measurable
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.iInter; intro
  all_goals apply measurableSet_lt <;> first | exact hm _ | exact measurable_const

theorem ration_meas : Measurable (ration n) := by
  have hm : Measurable (fun p : (Fin 4 → ℝ) × (Fin n → ℝ) => 
      (∏ i, p.1 i)) := Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).comp measurable_fst
  unfold ration
  apply Measurable.indicator _ both_meas
  apply Measurable.div
  · exact (((signed_small _).1.comp measurable_fst).abs.div hm)
  · have h : Measurable (fun p : (Fin 4 → ℝ) × (Fin n → ℝ) =>
        ∏ i, finish (residual p.1) p.2 i) := Finset.measurable_fun_prod _ fun i _ =>
          (measurable_pi_apply i).comp (pair_cont (n := n)).measurable
    exact h

theorem split_complete (z : Fin (4+n) → ℝ) :
    let p := separate (m := 4) (n := n) z
    complete z = Fin.append p.1 (finish (residual p.1) p.2) := by
  change (complete z : Fin (4+(n+1)) → ℝ) = _
  funext i
  induction i using Fin.addCases (m := 4) (n := n+1) with
  | left i =>
    rw [Fin.append_left]
    change complete z (Fin.castSucc (Fin.castAdd n i)) = _
    simp [complete,separate]
  | right i =>
    rw [Fin.append_right]
    induction i using Fin.lastCases with
    | cast i =>
      change complete z (Fin.castSucc (Fin.natAdd 4 i)) = _
      simp only [complete,finish,separate,Fin.snoc_castSucc]
    | last =>
      change complete z (Fin.last (4+n)) = _
      simp [complete,separate,finish,residual,Fin.sum_univ_add]
      ring

theorem both_bounds {p : (Fin 4 → ℝ) × (Fin n → ℝ)} (hp : p ∈ both n) :
    p ∈ Set.Icc 0 1 := by
  obtain ⟨⟨_,hx,hr⟩,_,hy⟩ := hp
  have h₁ : ∀ i, 0 ≤ p.1 i := fun i => le_trans (by norm_num) (hx i).le
  have h₂ : ∀ i, 0 ≤ finish (residual p.1) p.2 i := fun i => le_trans (by norm_num) (hy i).le
  have h₃ : 0 ≤ ∑ i, p.1 i := sum_nonneg fun i _ => h₁ i
  refine ⟨⟨h₁,?_⟩,⟨?_,?_⟩⟩
  · intro i
    simpa [finish] using h₂ i.castSucc
  · intro i
    refine (single_le_sum (s := univ) (f := p.1) (fun j _ => h₁ j) (mem_univ i)).trans ?_
    unfold residual at hr
    change _ ≤ 1
    linarith
  · intro i
    have h := single_le_sum (s := univ) (f := finish (residual p.1) p.2)
      (fun j _ => h₂ j) (mem_univ i.castSucc)
    rw [sum_finish,finish,Fin.snoc_castSucc] at h
    unfold residual at h
    change p.2 i ≤ 1
    linarith

theorem ration_nonneg (p : (Fin 4 → ℝ) × (Fin n → ℝ)) : 0 ≤ ration n p := by
  unfold ration
  by_cases hp : p ∈ both n
  · rw [Set.indicator_of_mem hp]
    exact div_nonneg (div_nonneg (abs_nonneg _) (prod_nonneg fun i _ =>
      le_trans (by norm_num) (hp.1.2.1 i).le)) (prod_nonneg fun i _ =>
        le_trans (by norm_num) (hp.2.2 i).le)
  · rw [Set.indicator_of_notMem hp]

theorem ration_integrable (n : ℕ) : Integrable (ration n) := by
  obtain ⟨C,hC⟩ := (signed_small (4+(n+1))).2
  let B := C / ((1:ℝ)/9)^4 / ((1:ℝ)/9)^(n+1)
  have h : IntegrableOn (fun _ => B) (both n) := integrableOn_const
    (ne_of_lt ((measure_mono (fun _ hp => both_bounds hp)).trans_lt isCompact_Icc.measure_lt_top))
  apply Integrable.mono' ((integrable_indicator_iff both_meas).mpr h)
    ration_meas.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (ration_nonneg _)]
  by_cases hp : p ∈ both n
  · rw [Set.indicator_of_mem hp,ration,Set.indicator_of_mem hp]
    have hx : |signed (4+(n+1)) p.1| ≤ C := hC p.1
      ⟨(both_bounds hp).1.1,(both_bounds hp).2.1⟩
    have h₁ : ((1:ℝ)/9)^4 ≤ ∏ i, p.1 i := by
      simpa using (prod_le_prod₀ (s := univ) (f := fun _ => (1:ℝ)/9)
        (g := p.1) (by intros;norm_num) (fun i _ => (hp.1.2.1 i).le))
    have h₂ : ((1:ℝ)/9)^(n+1) ≤ ∏ i, finish (residual p.1) p.2 i := by
      simpa using (prod_le_prod₀ (s := univ) (f := fun _ => (1:ℝ)/9)
        (g := finish (residual p.1) p.2) (by intros;norm_num) (fun i _ => (hp.2.2 i).le))
    exact div_le_div₀ (div_nonneg ((abs_nonneg _).trans hx) (by positivity))
      (div_le_div₀ ((abs_nonneg _).trans hx) hx (by positivity) h₁) (by positivity) h₂
  · simp [ration,hp]

def lump (d : ℕ) : ℝ :=
  ∫ z in domain (1/9) d, |1 + fourMarks (d+1) (complete z)| / ∏ i, complete z i

theorem through {z : Fin (4+n) → ℝ} (hz : z ∈ domain (1/9) (4+n)) (hn : 1 ≤ n)
    (t : Fin 4 ↪o Fin (4+(n+1))) :
    ration n (separate (change (order t) z)) =
      |signed (4+(n+1)) (complete z ∘ t)| / ∏ i, complete z i := by
  let p := separate (m := 4) (n := n) (change (order t) z)
  have he : Fin.append p.1 (finish (residual p.1) p.2) = complete z ∘ order t :=
    (split_complete _).symm.trans (change_complete _ _)
  have he₁ : p.1 = complete z ∘ t := by
    funext i
    have h := congrFun he (Fin.castAdd (n+1) i)
    rw [Fin.append_left,Function.comp_apply,order_first] at h
    exact h
  have he₂ : finish (residual p.1) p.2 = complete z ∘ rest t := by
    funext i
    have h := congrFun he (Fin.natAdd 4 i)
    rw [Fin.append_right,Function.comp_apply,order_last] at h
    exact h
  have hm (i) : 1/9 < finish (residual p.1) p.2 i := by rw [he₂];exact hz.2 _
  have hr : 2/9 < residual p.1 := by
    have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => hm i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_finish] at h
    have hn' : (2:ℝ) ≤ ↑(n+1) := by exact_mod_cast Nat.succ_le_succ hn
    linarith
  have hp : p ∈ both n := by
    refine ⟨⟨?_,?_,hr⟩,?_,hm⟩
    · rw [he₁]; exact hz.1.comp t.strictMono
    · rw [he₁];exact fun _ => hz.2 _
    · rw [he₂];exact hz.1.comp (rest t).strictMono
  have hπ : (∏ i, p.1 i) * (∏ i, finish (residual p.1) p.2 i) = ∏ i, complete z i := by
    have h := Equiv.prod_comp (order t) (complete z)
    rw [Fin.prod_univ_add] at h
    rw [he₂,he₁]
    simp only [order_first,order_last] at h
    exact h
  change ration n p = _
  rw [ration,Set.indicator_of_mem hp,← he₁]
  rw [← hπ]
  ring

theorem projection_bound (n : ℕ) (hn : 1 ≤ n) :
    lump (4+n) ≤ ∫ p, ration n p := by
  have h := sep_volume (m := 4) (n := n)
  have hg := ration_integrable n
  have he : (∫ z, ration n (separate z)) = ∫ p, ration n p := by
    rw [← integral_map h.measurable.aemeasurable ration_meas.aestronglyMeasurable,h.map_eq]
  rw [← he]
  refine lower_bound ((h.integrable_comp hg.aestronglyMeasurable).mpr hg)
    (fun _ => ration_nonneg _) ?_
  intro z hz
  simp only [through hz hn,← sum_div]
  refine div_le_div_of_nonneg_right ?_ ((show (0:ℝ) ≤ ((1:ℝ)/9)^(4+n+1) by positivity).trans
    (prod_lower (by norm_num : (0:ℝ) < 1/9) hz))
  have he := signed_sum (k := 4+(n+1)) (complete z) (by omega) (sum_complete z)
  exact (congrArg abs he.symm).le.trans (abs_sum_le_sum_abs ..)

def tailWeight (n : ℕ) (r : ℝ) :=
  ∫ y in tails n r, (1:ℝ) / ∏ i, finish r y i

def piece (n : ℕ) (x : Fin 4 → ℝ) := ∫ y, ration n (x,y)

def high (x : Fin 4 → ℝ) := piece 1 x + piece 2 x + piece 3 x

theorem high_nonneg (x) : 0 ≤ high x := add_nonneg
  (add_nonneg (integral_nonneg fun _ => ration_nonneg _) (integral_nonneg fun _ => ration_nonneg _))
  (integral_nonneg fun _ => ration_nonneg _)

theorem piece_meas (n) : Measurable (piece n) :=
  (ration_meas (n := n)).stronglyMeasurable.integral_prod_right'.measurable

theorem high_meas : Measurable high := ((piece_meas 1).add (piece_meas 2)).add (piece_meas 3)

theorem piece_integrable (n) : Integrable (piece n) := by
  have h := ration_integrable n
  rw [Measure.volume_eq_prod] at h
  exact h.integral_prod_left

theorem tails_meas (n r) : MeasurableSet (tails n r) := by
  have h : Continuous (finish (n := n) r) :=
    finish_cont.comp (show Continuous fun y => (r,y) by fun_prop)
  have hm (i) := (measurable_pi_apply i).comp h.measurable
  simp only [tails,StrictMono,Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply MeasurableSet.inter | apply MeasurableSet.iInter; intro
  all_goals apply measurableSet_lt <;> first | exact hm _ | exact measurable_const

theorem piece_eq (n : ℕ) {x : Fin 4 → ℝ} (hx : x ∈ window) :
    piece n x = |signed (4+(n+1)) x| / (∏ i, x i) * tailWeight n (residual x) := by
  rw [piece,tailWeight,← integral_indicator (tails_meas n _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tails n (residual x)
  · simp [ration,both,hx,hy,div_eq_mul_inv]
  · simp [ration,both,hx,hy]

theorem piece_empty (n : ℕ) {x : Fin 4 → ℝ} (hx : x ∉ window) : piece n x = 0 := by
  simp [piece,ration,both,hx]

theorem piece_ge (n : ℕ) (hn : 1 ≤ n) : lump (4+n) ≤ ∫ x, piece n x := by
  refine (projection_bound n hn).trans_eq ?_
  have h := ration_integrable n
  rw [Measure.volume_eq_prod] at h ⊢
  exact integral_prod _ h

theorem high_ge : lump 5 + lump 6 + lump 7 ≤ ∫ x, high x := by
  unfold high
  have hi : Integrable (fun x => piece 1 x + piece 2 x) := (piece_integrable 1).add (piece_integrable 2)
  rw [integral_add hi (piece_integrable 3),
    integral_add (piece_integrable 1) (piece_integrable 2)]
  exact add_le_add (add_le_add (piece_ge 1 le_rfl) (piece_ge 2 (by decide))) (piece_ge 3 (by decide))

theorem lump_eq {d : ℕ} (hd : d ≤ 4) : lump d = part d := by
  unfold lump part
  apply setIntegral_congr_fun (measurableSet_domain _ _)
  intro z _
  simp only [Pi.add_apply,Pi.one_apply,fiveMarks,step_small (show d+1 ≤ 5 by omega)]
  rw [add_comm (1:ℝ)]

theorem witness_of_high (h : (∫ x, high x) < 15028/1000000)
    (h₄ : part 4 ≤ 17831/1000000) : Witness := by
  apply witness_of_charge realizable_four
  have he : charge (fourMarks + 1) = ∑ d ∈ Icc 1 7, lump d := by
    unfold charge lump
    apply sum_congr rfl
    intro d _
    apply setIntegral_congr_fun (measurableSet_domain _ _)
    intro z _
    simp only [Pi.add_apply,Pi.one_apply]
    rw [add_comm (1:ℝ)]
  rw [he,show (Icc 1 7 : Finset ℕ) = {1,2,3,4,5,6,7} by decide]
  norm_num [lump_eq (d := 1) (by decide),lump_eq (d := 2) (by decide),
    lump_eq (d := 3) (by decide),lump_eq (d := 4) le_rfl]
  linarith only [h,high_ge,h₄,Four.part_three,Three.part_two,part_one]

theorem witness_of_ratio {B : (Fin 5 → ℝ) → Prop} {F : (Fin 5 → ℝ) → ℝ} {M a : ℕ}
    (h : RatioBound B F M a)
    (hc : ∀ᵐ z, z ∈ window → B (complete z) ∧ high z ≤ F (complete z))
    (ha : (a:ℝ) / M < 720 * (15028/1000000))
    (h₄ : part 4 ≤ 17831/1000000) : Witness := by
  apply witness_of_high _ h₄
  obtain ⟨g,hg,hgn,hp,hg'⟩ := h
  suffices h' : ∀ᵐ x, ray 2 high (split x) ≤ g x by
    have he := (radial_bound 2 high_meas high_nonneg hg h').trans_lt (hp.trans_lt ha)
    norm_num [Nat.factorial] at he
    linarith
  filter_upwards [ae_norm hc] with x hx
  let r := (split x).2
  let z := r⁻¹ • (split x).1
  have hn : 0 ≤ g x := hgn x
  change kernel 2 r * high z ≤ _
  by_cases hr : 0 < r
  swap
  · have hk : kernel 2 r = 0 := by
      rcases (le_of_not_gt hr).eq_or_lt with h | h
      · simp [kernel,h]
      · simp [kernel,h.not_ge]
    simpa only [hk,zero_mul] using hn
  by_cases hz : z ∈ window
  swap
  · simp only [high,piece_empty _ hz,add_zero,mul_zero]
    exact hn
  obtain ⟨hz',hF⟩ := hx hr hz
  refine (mul_le_mul_of_nonneg_left hF ?_).trans ?_
  · simp only [kernel,hr.le,ite_true]
    positivity
  have hxr : x = r • complete z := unsplit hr
  change kernel 2 r * F (complete z) ≤ g x
  rw [hxr]
  exact hg' _ hz' r hr

end
end AdjacentPair.Shares.Projection

end FileSharesProjected
