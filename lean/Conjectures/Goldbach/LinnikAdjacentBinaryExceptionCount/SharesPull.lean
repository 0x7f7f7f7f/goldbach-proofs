import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesFour
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesCodec

/-! Pullback of the four-coordinate expressions along a choice of three
singletons. The fourth coordinate is the combined residual share. -/
namespace AdjacentPair.Shares.Cone
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace Expr

variable {k : ℕ}

def pullForm (t : Fin 4 → Form k) (a : Form 4) : Form k :=
  fun j => a 0*t 0 j + a 1*t 1 j + a 2*t 2 j + a 3*t 3 j

def pull (t : Fin 4 → Form k) : Expr 4 → Expr k
  | .atom a => .atom (pullForm t a)
  | .add e e' => .add (pull t e) (pull t e')
  | .branch f l r => .branch (pullForm t f) (pull t l) (pull t r)

def negate : Expr k → Expr k
  | .atom a => .atom (-a)
  | .add e e' => .add e.negate e'.negate
  | .branch f l r => .branch f l.negate r.negate

noncomputable section

def restrict (t : Fin 4 → Form k) (x : Fin k → ℝ) : Fin 4 → ℝ :=
  fun i => linear (t i) x

theorem pullForm_linear (t : Fin 4 → Form k) (a : Form 4) (x : Fin k → ℝ) :
    linear (pullForm t a) x = linear a (restrict t x) := by
  change _ = ∑ i : Fin 4, (a i:ℝ) * linear (t i) x
  rw [Fin.sum_univ_four]
  simp only [pullForm,linear,LinearMap.coe_mk,AddHom.coe_mk,
    Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum]

theorem pull_eval (t : Fin 4 → Form k) (e : Expr 4) (x : Fin k → ℝ) :
    (e.pull t).eval x = e.eval (restrict t x) := by
  induction e with
  | atom a => exact pullForm_linear t a x
  | add a b ih ih' => rw [pull,eval,eval,ih,ih']
  | branch f l r ih ih' => rw [pull,eval,eval,pullForm_linear,ih,ih']

theorem negate_eval (e : Expr k) (x : Fin k → ℝ) :
    e.negate.eval x = -e.eval x := by
  induction e with
  | atom a => rw [negate,eval,eval,linear_neg,LinearMap.neg_apply]
  | add a b ih ih' => rw [negate,eval,eval,ih,ih',neg_add]
  | branch f l r ih ih' => rw [negate,eval,eval,ih,ih']; split <;> rfl

theorem pull_fresh {t : Fin 4 → Form k} {x : Fin k → ℝ} (hx : Fresh x)
    (hn : ∀ a : Form 4, (∀ j, pullForm t a j = 0) → ∀ i, a i = 0) :
    Fresh (restrict t x) := by
  intro a ha
  rw [← pullForm_linear]
  refine hx _ ?_
  by_contra! h
  have he : ∀ j, pullForm t a j = 0 := by
    intro j
    simpa [linear,Pi.single_apply] using h (Pi.single j 1)
  obtain ⟨y,hy⟩ := ha
  exact hy (by simp [linear,hn a he])

end

def limb (i : Fin k) : Form k := fun j => if i = j then 1 else 0

def one (k : ℕ) : Form k := fun _ => 1

def group (i j l : Fin k) : Fin 4 → Form k :=
  ![limb i,limb j,limb l,one k - limb i - limb j - limb l]

theorem limb_linear (i : Fin k) (x : Fin k → ℝ) : linear (limb i) x = x i := by
  simp [linear,limb,ite_mul]

theorem sub_linear (a b : Form k) (x : Fin k → ℝ) :
    linear (a-b) x = linear a x - linear b x := by
  rw [sub_eq_add_neg,linear_add,linear_neg,LinearMap.add_apply,LinearMap.neg_apply,sub_eq_add_neg]

theorem restrict_group {x : Fin k → ℝ} (hs : ∑ i, x i = 1) (i j l : Fin k) :
    restrict (group i j l) x = ![x i,x j,x l,1-x i-x j-x l] := by
  have ho : linear (one k) x = 1 := by simpa [linear,one] using hs
  funext a
  fin_cases a <;> simp [restrict,group,sub_linear,limb_linear,ho]

theorem group_fresh {x : Fin k → ℝ} (hf : Fresh x) {i j l : Fin k}
    (hi : i ≠ j) (hj : j ≠ l) (hl : i ≠ l)
    (h : ∃ r, i ≠ r ∧ j ≠ r ∧ l ≠ r) : Fresh (restrict (group i j l) x) := by
  obtain ⟨r,hr,hr',hr''⟩ := h
  refine pull_fresh hf ?_
  intro a ha s
  fin_cases s
  · simpa [group,pullForm,one,limb,hi.symm,hl.symm] using ha i
  · simpa [group,pullForm,one,limb,hi,hj.symm] using ha j
  · simpa [group,pullForm,one,limb,hl,hj] using ha l
  · simpa [group,pullForm,one,limb,hr,hr',hr''] using ha r

end Expr
namespace Four
open AdjacentPair.Shares.Cone.Expr
noncomputable section
variable {u : Fin 4 → ℝ}

theorem two_eq_any {z : Fin 2 → ℝ} (hx : 1/9 < z 0) (hy : z 0 < z 1)
    (hw : z 0+z 1 ≠ 5/9) :
    subtractLower oneMark 2 (fun a => triple (a 0) (a 1)) z =
      contribution (z 0) (z 1) := by
  by_cases hu : z 1 < 1/2
  · exact two_eq hx hy hu hw
  have hn : ¬ z 1 < 1-z 0-z 1 := by linarith
  have he : z ∉ available 2 := by
    intro h
    have hh := h.1.1 (Fin.castSucc_lt_last (1:Fin 2))
    rw [complete,Fin.snoc_castSucc,Fin.snoc_last,Fin.sum_univ_two] at hh
    linarith
  simp [subtractLower,contribution,Set.indicator_of_notMem he,hn]

theorem all_hidden (hf : Fresh u) (hs : ∑ i, u i = 1)
    (hx : StrictMono u) (hy : ∀ i, 1/9 < u i) :
    1+twoMarks 4 u = hiddenScore u + (if u 3 < 1/2 then 0 else 1-pair (u 3)) := by
  have hu : u 2 < 1/2 := by
    rw [Fin.sum_univ_four] at hs
    linarith [hy 0,hy 1,hx (by decide : (2:Fin 4)<3)]
  let f (p : Fin 4 × Fin 4) := contribution (u p.1) (u p.2)
  have hm : lift (subtractLower oneMark 2 (fun z => triple (z 0) (z 1))) 4 u =
      ∑ i, ∑ j, if i < j then contribution (u i) (u j) else 0 := by
    simp only [lift,show 2<4 by decide,ite_true]
    rw [← Fintype.sum_prod_type' (fun i j => if i < j then contribution (u i) (u j) else 0)]
    change _ = ∑ p : Fin 4 × Fin 4, if p.1 < p.2 then f p else 0
    rw [← sum_filter, sum_subtype (p := fun p : Fin 4 × Fin 4 => p.1 < p.2) _
      (fun _ => by simp) f]
    refine Fintype.sum_equiv (indexPair 4) _ _ ?_
    intro t
    exact two_eq_any (z := u ∘ t) (hy _) (hx (t.strictMono (by decide))) (wall_pair hf hs _ _)
  rw [twoMarks,step,Pi.add_apply,Pi.add_apply,hm,single_eq (by decide) hy,Fin.sum_univ_four]
  simp only [(hx (by decide : (0:Fin 4)<2)).trans hu,(hx (by decide : (1:Fin 4)<2)).trans hu,
    hu,↓reduceIte]
  norm_num [Fin.sum_univ_four,hiddenScore]
  split <;> ring

end

def menu : List (Form 4) :=
  [axis 0,axis 1,axis 2,axis 0+axis 1,axis 0+axis 2,axis 1+axis 2]

def gates (e : Expr 4) : List (Form 4) → Expr 4
  | [] => val 0
  | t :: ts =>
    branch (aff (-1) 2 (axis 3) + t)
      (branch (aff 1 18 (axis 3) + aff 0 (-27) t) e (gates e ts)) (gates e ts)

def chooseVisible (e : Expr 4) : Expr 4 :=
  branch (aff (-2) 5 (axis 3)) e
    (branch (aff (-13) 36 (axis 3)) (gates e menu) (val 0))

def fullHidden : Expr 4 :=
  hidden + branch (aff 1 (-2) (axis 3)) (val 0) (val 800 + pairExpr (axis 3) (-1))

def third : Expr 4 :=
  branch (axis 3 - axis 2) (chooseVisible fullHidden.negate) (val 0)

noncomputable section
variable {u : Fin 4 → ℝ} {z : Fin 3 → ℝ}

def test (u : Fin 4 → ℝ) (t : Form 4) : Prop :=
  1-2*u 3 < linear t u ∧ 27*linear t u < 1+18*u 3

theorem ev_gates (hs : ∑ i, u i = 1) (e : Expr 4) (ts : List (Form 4)) :
    (gates e ts).eval u = if ∃ t ∈ ts, test u t then e.eval u else 0 := by
  induction ts with
  | nil => simp [gates,ev_val hs]
  | cons t ts ih =>
    have h₁ : 0 < linear (aff (-1) 2 (axis 3)+t) u ↔ 1-2*u 3 < linear t u := by
      rw [linear_add,LinearMap.add_apply,lin_aff _ _ _ hs,lin_axis]
      push_cast
      constructor <;> intro <;> linarith
    have h₂ : 0 < linear (aff 1 18 (axis 3)+aff 0 (-27) t) u ↔
        27*linear t u < 1+18*u 3 := by
      rw [linear_add,LinearMap.add_apply,lin_aff _ _ _ hs,lin_aff _ _ _ hs,lin_axis]
      push_cast
      constructor <;> intro <;> linarith
    simp only [gates,eval,ih,h₁,h₂,List.mem_cons,exists_eq_or_imp]
    unfold test
    split_ifs <;> grind

theorem menu_mem (z : Fin 3 → ℝ) {t : Finset (Fin 3)} (ht : t.Nonempty)
    (ht' : t ≠ univ) : ∃ a ∈ menu, linear a (complete z) = ∑ i ∈ t, z i := by
  have h : ∀ t : Finset (Fin 3), t.Nonempty → t ≠ univ →
      t ∈ [{0},{1},{2},{0,1},{0,2},{1,2}] := by decide
  have he := h t ht ht'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨axis 0,by simp [menu],by rw [lin_axis,sum_singleton];rfl⟩
  · exact ⟨axis 1,by simp [menu],by rw [lin_axis,sum_singleton];rfl⟩
  · exact ⟨axis 2,by simp [menu],by rw [lin_axis,sum_singleton];rfl⟩
  · exact ⟨axis 0+axis 1,by simp [menu],by simp [linear_add,lin_axis];rfl⟩
  · exact ⟨axis 0+axis 2,by simp [menu],by simp [linear_add,lin_axis];rfl⟩
  · exact ⟨axis 1+axis 2,by simp [menu],by simp [linear_add,lin_axis];rfl⟩

theorem menu_gate (hz : z ∈ domain (1/9) 3) (hr : complete z 3 ≤ 2/5) :
    z ∈ region 3 ↔ 13/36 < complete z 3 ∧ ∃ t ∈ menu, test (complete z) t := by
  have hw : ∑ i, z i + complete z 3 = 1 := by
    rw [Fin.sum_univ_three]
    exact (row hz).2.2.2.2
  constructor
  · rintro ⟨b,⟨δ,hδ,_,_,_,h⟩,hb⟩
    have hc : b.col.contains z := fun i => ⟨(hb i).1.le,(hb i).2.le⟩
    rcases h with hs | ⟨t,ht,ht',hl⟩
    · have h := hs _ hc
      change 2 * (∑ i, z i) + δ ≤ 1 + 1/9 at h
      linarith
    · let tt : Finset (Fin 3) := t
      obtain ⟨a,ha,he⟩ := menu_mem z (t := tt) ht ht'
      have ⟨_,h1,h2,_,_,h3,_⟩ := hl _ hc
      change (∑ i, z i) + δ ≤ 23/36 at h1
      change δ ≤ (∑ i ∈ tt, z i) - (2 * (∑ i, z i) - 1) at h2
      change 2 * (∑ i, z i) - 1 + 3 * (∑ i ∈ tt, z i) - 1 + δ ≤ 1/9 at h3
      refine ⟨by linarith,a,ha,?_⟩
      rw [test,he]
      constructor <;> linarith
  rintro ⟨h,t,ht,hh⟩
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at ht
  unfold test at hh
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gates_open hz hr h {0} (by simp) (by decide)
      (by simpa only [sum_singleton,lin_axis] using! hh.1)
      (by simpa only [sum_singleton,lin_axis] using! hh.2)
  · exact gates_open hz hr h {1} (by simp) (by decide)
      (by simpa only [sum_singleton,lin_axis] using! hh.1)
      (by simpa only [sum_singleton,lin_axis] using! hh.2)
  · exact gates_open hz hr h {2} (by simp) (by decide)
      (by simpa only [sum_singleton,lin_axis] using! hh.1)
      (by simpa only [sum_singleton,lin_axis] using! hh.2)
  · exact gates_open hz hr h {0,1} (by simp) (by decide)
      (by simpa [linear_add,lin_axis] using! hh.1)
      (by simpa [linear_add,lin_axis] using! hh.2)
  · exact gates_open hz hr h {0,2} (by simp) (by decide)
      (by simpa [linear_add,lin_axis] using! hh.1)
      (by simpa [linear_add,lin_axis] using! hh.2)
  · exact gates_open hz hr h {1,2} (by simp) (by decide)
      (by simpa [linear_add,lin_axis] using! hh.1)
      (by simpa [linear_add,lin_axis] using! hh.2)

theorem ev_visible (hz : z ∈ domain (1/9) 3) (hf : Fresh (complete z)) (e : Expr 4) :
    (chooseVisible e).eval (complete z) =
      if z ∈ region 3 then e.eval (complete z) else 0 := by
  simp only [chooseVisible,eval,lin_aff _ _ _ (sum_complete z),lin_axis,
    ev_gates (sum_complete z),ev_val (sum_complete z)]
  push_cast
  split
  · next h =>
    simp [high_open hz hf (by linarith)]
  · next h =>
    simp only [menu_gate hz (by linarith)]
    split_ifs <;> first | rfl | exfalso; grind

theorem ev_full (hf : Fresh u) (hs : ∑ i, u i = 1)
    (hx : StrictMono u) (hy : ∀ i, 1/9 < u i) :
    fullHidden.eval u = 800*(1+twoMarks 4 u) := by
  have hp := ev_pair hs (axis 3) (-1) (generic_coordinate hf hs
    (show axis 3 0 = 0 by decide))
  simp only [fullHidden,ev_add,ev_hidden hf hs,eval,lin_aff _ _ _ hs,
    ev_val hs,hp,lin_axis,all_hidden hf hs hx hy]
  push_cast
  split_ifs <;> first | ring1 | exfalso; linarith

theorem ev_third {z : Fin 3 → ℝ} (hf : Fresh (complete z))
    (hx : 1/9 < z 0) (hy : z 0 < z 1) (hw : z 1 < z 2) :
    third.eval (complete z) = 800*subtractLower twoMarks 3 (fun _ => 0) z := by
  rw [third,eval,lin_sub,lin_axis,lin_axis]
  simp only [sub_pos]
  split
  · next hr =>
    have hd : z ∈ domain (1/9) 3 := by
      have h : StrictMono (complete z) := by
        change complete z 0 < complete z 1 at hy
        change complete z 1 < complete z 2 at hw
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
      exact ⟨h,fun i => lt_of_lt_of_le (show 1/9 < complete z 0 from hx)
        (h.monotone (Fin.zero_le i))⟩
    rw [ev_visible hd hf,negate_eval,ev_full hf (sum_complete z) hd.1 hd.2,subtractLower]
    by_cases hn : z ∈ region 3
    · rw [Set.indicator_of_mem (show z ∈ available 3 from ⟨hd,hn⟩)]
      simp only [hn,↓reduceIte]
      ring
    · simp [Set.indicator_of_notMem (show z ∉ available 3 from fun h => hn h.2),hn]
  · next hn =>
    have hd : z ∉ available 3 := fun h => hn (h.1.1 (by decide))
    simp [ev_val (sum_complete z),subtractLower,Set.indicator_of_notMem hd]

end
end Four
end AdjacentPair.Shares.Cone
