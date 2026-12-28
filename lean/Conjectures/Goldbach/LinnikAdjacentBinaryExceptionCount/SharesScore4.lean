import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesGeometry4

/-! Evaluation of the four-factor decision tree as an ordinary marked score. -/
namespace AdjacentPair.Shares.Cone.Four
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone.Expr
open scoped Classical Topology
noncomputable section

variable {u : Fin 4 → ℝ}

theorem lin_aff (c b : ℤ) (t : Form 4) (hs : ∑ i, u i = 1) :
    linear (aff c b t) u = c + (b:ℝ) * linear t u := by
  simp only [aff,linear,LinearMap.coe_mk,AddHom.coe_mk,Int.cast_add,Int.cast_mul, add_mul,
    mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hs,mul_one]

theorem lin_const (c : ℤ) (hs : ∑ i, u i = 1) : linear (const c) u = c := by
  simp [const,linear,← Finset.mul_sum,hs]

theorem lin_axis (i : Fin 4) : linear (axis i) u = u i := by
  simp [axis,linear,ite_mul]

theorem lin_sub (f g : Form 4) : linear (f-g) u = linear f u - linear g u := by
  rw [sub_eq_add_neg,linear_add,linear_neg,LinearMap.add_apply,LinearMap.neg_apply,sub_eq_add_neg]

theorem fresh_ne {i : Fin 4} {f : Form 4} (hi : f i = 0) (hf : Fresh u)
    (hs : ∑ j, u j = 1) (a b : ℤ) (ha : a ≠ 0) : (a:ℝ) + b * linear f u ≠ 0 := by
  rw [← lin_aff _ _ _ hs]
  refine hf _ ⟨Pi.single i 1,?_⟩
  rw [lin_aff _ _ _ (by simp)]
  simpa [linear,Pi.single_apply,hi] using ha

theorem ev_add (e f : Expr 4) : (e+f).eval u = e.eval u + f.eval u := rfl

theorem ev_val (hs : ∑ i, u i = 1) (c : ℤ) : (val c).eval u = c :=
  lin_const c hs

theorem ev_pair (hs : ∑ i, u i = 1) (t : Form 4) (w : ℤ)
    (hne : linear t u ≠ 37/100) :
    (pairExpr t w).eval u = 800*w*pair (linear t u) := by
  simp only [pairExpr,eval,lin_aff _ _ _ hs,val,lin_const _ hs,pair]
  push_cast
  split_ifs with h₁ h₂ h₃ h₄ <;>
    try first | exfalso; linarith | exfalso; apply hne; linarith
  all_goals
    first | rw [max_eq_left (by linarith : 0 ≤ linear t u - 2/5)]
          | rw [max_eq_right (by linarith : linear t u - 2/5 ≤ 0)]
    first | rw [max_eq_left (by linarith : 0 ≤ linear t u - 9/20)]
          | rw [max_eq_right (by linarith : linear t u - 9/20 ≤ 0)]
    ring

theorem ev_middle (hs : ∑ i, u i = 1) (x y z : Form 4)
    (hz : linear z u = 1 - linear x u - linear y u) :
    (middleExpr x y z).eval u = 800*Three.middle (linear x u) (linear y u) := by
  simp only [middleExpr,ev_add,eval,lin_aff _ _ _ hs,linear_add,LinearMap.add_apply,
    val,lin_const _ hs,Three.middle,hz]
  push_cast
  have H (v a b : ℝ) (ha : 0 < a) :
      (if 0 < a*v then b*v else 0) = b*max v 0 := by
    split
    · rw [max_eq_left (by nlinarith : 0 ≤ v)]
    · rw [max_eq_right (by nlinarith : v ≤ 0),mul_zero]
  have h₁ := H (linear x u-9/40) 40 7400 (by norm_num)
  have h₂ := H (linear y u-7/20) 20 3800 (by norm_num)
  have h₃ := H (47/100-(1-linear x u-linear y u)) 100 6000 (by norm_num)
  have h₄ := H (1-linear x u-linear y u-27/50) 50 (-3600) (by norm_num)
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  linarith

theorem ev_triple (hs : ∑ i, u i = 1) (x y z : Form 4)
    (hz : linear z u = 1 - linear x u - linear y u) (hn : linear y u ≠ 7/25)
    (hn' : linear y u ≠ 1/4) :
    (tripleExpr x y z).eval u = 800*triple (linear x u) (linear y u) := by
  simp only [tripleExpr,eval,lin_aff _ _ _ hs,val,lin_const _ hs,
    ev_middle hs x y z hz,hz,triple]
  push_cast
  have h₁ : 0 < 1 + -4 * linear y u ↔ linear y u ≤ 1/4 := by
    rcases lt_or_gt_of_ne hn' with h | h <;> constructor <;> intro <;> linarith
  have h₂ : 0 < -7 + 25 * linear y u ↔ 7/25 ≤ linear y u := by
    rcases lt_or_gt_of_ne hn with h | h <;> constructor <;> intro <;> linarith
  simp only [h₁,h₂]
  split_ifs <;> first | ring1 | exfalso; grind | simp only [Three.middle]

def contribution (x y : ℝ) : ℝ :=
  let z := 1-x-y
  if y < z ∧ 27*x < 1+18*z then
    1 - pair x - pair y + triple x y + (if z < 1/2 then 1 - pair z else 0)
  else 0

theorem generic_coordinate (hf : Fresh u) (hs : ∑ i, u i = 1)
    {t : Form 4} {i : Fin 4} (hi : t i = 0) : linear t u ≠ 37/100 := by
  have h := fresh_ne hi hf hs (-37) 100 (by decide)
  push_cast at h
  intro he
  exact h (by linarith)

theorem ev_two (hf : Fresh u) (hs : ∑ i, u i = 1)
    (i j : Fin 4) (hi : i < j) :
    (twoExpr (axis i) (axis j)).eval u = 800*contribution (u i) (u j) := by
  let x := axis i
  let y := axis j
  let z := const 1 - x - y
  have hxi : x j = 0 := by simp [x,axis,hi.ne]
  have hyi : y i = 0 := by simp [y,axis,hi.ne']
  have hzi : z i = 0 := by simp [z,x,y,const,axis,hi.ne']
  have hz : linear z u = 1-linear x u-linear y u := by
    simp only [z,lin_sub,lin_const _ hs,Int.cast_one]
  have h₁ : linear y u ≠ 7/25 := by
    have h := fresh_ne hyi hf hs (-7) 25 (by decide)
    push_cast at h
    intro hh; exact h (by linarith)
  have h₂ : linear y u ≠ 1/4 := by
    have h := fresh_ne hyi hf hs (-1) 4 (by decide)
    push_cast at h
    intro hh; exact h (by linarith)
  have he : twoExpr (axis i) (axis j) = twoExpr x y := rfl
  rw [he]
  unfold twoExpr
  change (branch (z-y) (branch (aff 1 18 z + aff 0 (-27) x)
    (val 800 + pairExpr x (-1) + pairExpr y (-1) + tripleExpr x y z +
      branch (aff 1 (-2) z) (val 800 + pairExpr z (-1)) (val 0)) (val 0))
    (val 0)).eval u = _
  simp only [eval,lin_sub,linear_add,LinearMap.add_apply,lin_aff _ _ _ hs,
    ev_val hs,ev_triple hs x y z hz h₁ h₂,ev_pair hs _ _ (generic_coordinate hf hs hxi),
    ev_pair hs _ _ (generic_coordinate hf hs hyi),ev_pair hs _ _ (generic_coordinate hf hs hzi),
    hz,show linear x u = u i from lin_axis _,show linear y u = u j from lin_axis _,contribution]
  push_cast
  split_ifs <;> first | ring1 | exfalso; grind

def hiddenScore (u : Fin 4 → ℝ) :=
  -3 + pair (u 0) + pair (u 1) + pair (u 2) + pair (u 3) +
  contribution (u 0) (u 1) + contribution (u 0) (u 2) + contribution (u 0) (u 3) +
  contribution (u 1) (u 2) + contribution (u 1) (u 3) + contribution (u 2) (u 3)

theorem ev_hidden (hf : Fresh u) (hs : ∑ i, u i = 1) :
    hidden.eval u = 800*hiddenScore u := by
  have hp (i : Fin 4) : (pairExpr (axis i) 1).eval u = 800*pair (u i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    have h := ev_pair hs (axis i) 1 (generic_coordinate hf hs
      (show axis i j = 0 by simp [axis,hj.symm]))
    simpa [lin_axis] using h
  simp (disch := decide) only [hidden,hiddenScore,ev_add,ev_val hs,hp,ev_two hf hs]
  push_cast
  ring

theorem ev_gate (hs : ∑ i, u i = 1)
    (t : Form 4) (e : Expr 4)
    (h : ¬(1-2*u 3 < linear t u ∧ 27 * linear t u < 1+18*u 3)) :
    (gate t e).eval u = e.eval u := by
  simp only [gate,eval,linear_add,LinearMap.add_apply,lin_aff _ _ _ hs,lin_axis]
  push_cast
  split_ifs <;> first | rfl | exfalso; exact h ⟨by linarith,by linarith⟩

theorem ev_main (hs : ∑ i, u i = 1)
    (hr : u 3 ≤ 2/5)
    (h : 13/36 < u 3 → ∀ t ∈ [axis 0,axis 1,axis 2,axis 0+axis 1,axis 0+axis 2,axis 1+axis 2],
      ¬(1-2*u 3 < linear t u ∧ 27 * linear t u < 1+18*u 3)) :
    main.eval u = hidden.eval u := by
  simp only [main,eval,lin_aff _ _ _ hs,lin_axis]
  push_cast
  split
  · exfalso; linarith
  split
  swap
  · rfl
  specialize h (by linarith)
  rw [ev_gate hs _ _ (h _ (by simp)),ev_gate hs _ _ (h _ (by simp)),
    ev_gate hs _ _ (h _ (by simp)),ev_gate hs _ _ (h _ (by simp)),
    ev_gate hs _ _ (h _ (by simp)),ev_gate hs _ _ (h _ (by simp))]

theorem wall_pair (hf : Fresh u) (hs : ∑ i, u i = 1) (i j : Fin 4) :
    u i + u j ≠ 5/9 := by
  obtain ⟨k,hk,hk'⟩ : ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> decide
  have h := fresh_ne (show (axis i + axis j) k = 0 by simp [axis,hk,hk']) hf hs
    (-5) 9 (by decide)
  rw [linear_add,LinearMap.add_apply,lin_axis,lin_axis] at h
  push_cast at h
  intro he; exact h (by linarith)

theorem wall_three (hf : Fresh u) (hs : ∑ i, u i = 1) : u 3 ≠ 4/9 := by
  have h := fresh_ne (show axis 3 0 = 0 by decide) hf hs (-4) 9 (by decide)
  rw [lin_axis] at h
  push_cast at h
  intro he; exact h (by linarith)

theorem single_eq {k : ℕ} {x : Fin k → ℝ} (hk : 1 < k) (hx : ∀ i, 1/9 < x i) :
    oneMark k x = ∑ i, if x i < 1/2 then pair (x i) - 1 else 0 := by
  simp only [oneMark,step,Pi.add_apply,Pi.zero_apply,zero_add,lift,hk,ite_true]
  apply Fintype.sum_equiv (singleIndex k)
  intro t
  have h0 : complete (x ∘ t) 0 = x (t 0) := by
    simpa using (show complete (x ∘ t) (Fin.castSucc 0) = x (t 0) by simp [complete])
  have h1 : complete (x ∘ t) 1 = 1 - x (t 0) := by
    change complete (x ∘ t) (Fin.last 1) = _
    simp only [complete, Fin.snoc_last, Fin.sum_univ_one, Function.comp_apply]
  change _ = if x (t 0) < 1/2 then pair (x (t 0)) - 1 else 0
  by_cases hu : x (t 0) < 1/2
  · have hz : x ∘ t ∈ domain (1/9) 1 := by
      constructor
      · intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢
        rw [h0,h1]
        linarith
      · intro i
        fin_cases i
        · exact (show 1/9 < complete (x ∘ t) 0 by rw [h0]; exact hx _)
        · rw [show (⟨1,by decide⟩ : Fin 2) = 1 by rfl, h1]
          linarith
    rw [subtractLower, Set.indicator_of_mem (show x ∘ t ∈ available 1 from ⟨hz,first_visible hz⟩)]
    simp only [hu,↓reduceIte,Function.comp_apply,Pi.zero_apply,add_zero]
  · have hz : x ∘ t ∉ available 1 := by
      intro h
      have hh := h.1.1 (show (0:Fin 2)<1 by decide)
      rw [h0,h1] at hh
      linarith
    rw [subtractLower,Set.indicator_of_notMem hz]
    simp only [hu,↓reduceIte]

theorem triple_forbidden {z : Fin 2 → ℝ} (hz : z ∈ domain (1/9) 2)
    (hu : 1+18*(1-z 0-z 1) ≤ 27*z 0) : z ∉ region 2 := by
  rintro ⟨b,⟨δ,hδ,_,_,_,h⟩,hb⟩
  have hc : b.col.contains z := fun i => ⟨(hb i).1.le,(hb i).2.le⟩
  have hy : z 1 < 1-(z 0 + z 1) := by
    simpa only [complete,Fin.snoc_castSucc,Fin.snoc_last,Fin.sum_univ_two] using
      hz.1 (Fin.castSucc_lt_last (1 : Fin 2))
  have hxy : z 0 < z 1 := by
    simpa only [complete,Fin.snoc_castSucc] using hz.1
      (Fin.castSucc_lt_castSucc_iff.mpr (show (0 : Fin 2) < 1 by decide))
  rcases h with hs | ⟨t,⟨i,hi⟩,_,hl⟩
  · have h := hs _ hc
    change 2 * (∑ i, z i) + δ ≤ 1 + 1/9 at h
    rw [Fin.sum_univ_two] at h
    linarith
  · have h := (hl _ hc).2.2.2.2.2.1
    change 2 * (∑ i, z i) - 1 + 3 * (∑ i ∈ t, z i) - 1 + δ ≤ 1/9 at h
    rw [Fin.sum_univ_two] at h
    let tt : Finset (Fin 2) := t
    let ii : Fin 2 := i
    change 2 * (z 0 + z 1) - 1 + 3 * (∑ i ∈ tt, z i) - 1 + δ ≤ 1/9 at h
    have hl' : z ii ≤ ∑ i ∈ tt, z i := single_le_sum (f := z)
      (fun j _ => (domain_bounds hz j).1) hi
    have hl'' : z 0 ≤ z ii := by
      have hf := hz.1.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le ii))
      simpa only [complete,Fin.snoc_castSucc] using hf
    linarith

theorem two_eq {z : Fin 2 → ℝ} (hx : 1/9 < z 0) (hy : z 0 < z 1) (hu : z 1 < 1/2)
    (hw : z 0+z 1 ≠ 5/9) :
    subtractLower oneMark 2 (fun a => triple (a 0) (a 1)) z =
      contribution (z 0) (z 1) := by
  have h0 : complete z 0 = z 0 := by simp [complete]
  have h1 : complete z 1 = z 1 := rfl
  have h2 : complete z 2 = 1-z 0-z 1 := by
    change complete z (Fin.last 2) = _
    rw [complete,Fin.snoc_last,Fin.sum_univ_two]
    ring
  unfold subtractLower contribution
  by_cases hz : z 1 < 1-z 0-z 1
  swap
  · have h : z ∉ available 2 := by
      intro h
      have he := h.1.1 (show (1:Fin 3)<2 by decide)
      rw [h1,h2] at he
      contradiction
    simp [Set.indicator_of_notMem h,hz]
  have hd : z ∈ domain (1/9) 2 := by
    have hs : StrictMono (complete z) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [h0,h1,h2] at h ⊢ <;> linarith
    exact ⟨hs,fun i => lt_of_lt_of_le (h0.symm ▸ hx) (hs.monotone (Fin.zero_le i))⟩
  by_cases hn : 27*z 0 < 1 + 18*(1-z 0-z 1)
  · rw [Set.indicator_of_mem (show z ∈ available 2 from ⟨hd,triple_visible hd hw hn⟩),
      single_eq (by decide) hd.2,Fin.sum_univ_three,h0,h1,h2]
    simp only [hz,hn,true_and,↓reduceIte,hu,hy.trans hu]
    split <;> ring
  · have h : z ∉ available 2 := fun h => triple_forbidden hd (le_of_not_gt hn) h.2
    simp [Set.indicator_of_notMem h,hn]

def indexPair (k : ℕ) : (Fin 2 ↪o Fin k) ≃ {p : Fin k × Fin k // p.1 < p.2} where
  toFun t := ⟨(t 0,t 1),t.strictMono (by decide)⟩
  invFun p := .ofStrictMono ![p.1.1,p.1.2] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact p.2)
  left_inv t := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl

theorem hidden_eq (hf : Fresh u) (hs : ∑ i, u i = 1)
    (hx : StrictMono u) (hy : ∀ i, 1/9 < u i) (hr : u 3 ≤ 2/5) :
    1+twoMarks 4 u = hiddenScore u := by
  have hu : ∀ i, u i < 1/2 := by
    intro i
    have h := hx.monotone (Fin.le_last i)
    change u i ≤ u 3 at h
    linarith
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
    exact two_eq (z := u ∘ t) (hy _) (hx (t.strictMono (by decide))) (hu _)
      (wall_pair hf hs _ _)
  rw [twoMarks,step,Pi.add_apply,Pi.add_apply,hm,oneMark_eq (by decide) hy hu]
  norm_num [Fin.sum_univ_four,hiddenScore]
  ring

end
end AdjacentPair.Shares.Cone.Four
