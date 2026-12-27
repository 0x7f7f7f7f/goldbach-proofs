import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup051InfinityBranch

section zBatchShear

/-! Both constant shears preserve any positive-height packet. A left shear moves the exceptional cell to a nonzero pivot. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

open Arr

lemma right_shear (h : M ∈ batch (s+1) n G) (r : K) :
    M * upper (C r) ∈ batch (s+1) n G := by
  obtain ⟨hs,hg⟩ := in_batch.mp h
  obtain ⟨ht,he⟩ := constant_upper (Nat.succ_pos s) 0 r
  rw [in_batch,det_mul,det_upper,mul_one,edge_mul hs ht,he,mul_one]
  exact ⟨hs.mul ht,hg⟩

lemma left_shear (h : M ∈ batch (s+1) n G) (r : K) :
    upper (C r) * M ∈ batch (s+1) n G := by
  obtain ⟨hs,hg⟩ := in_batch.mp h
  obtain ⟨ht,he⟩ := constant_upper (Nat.succ_pos s) n r
  rw [in_batch,det_mul,det_upper,one_mul,edge_mul ht hs,he,one_mul]
  exact ⟨ht.mul hs,hg⟩

def Avoids (G : K[X] → Arr K → Prop) (a : K) :=
  ∀ H D, G H D → eval a H ≠ 0

omit [Fintype K] in
lemma Avoids.pivot (hg : Avoids G a) (h : G M.det (edge (s+n) n s 0 M))
    (ha : eval a M.a=0) : eval a M.c ≠ 0 := by
  intro hc
  exact hg _ _ h (by simp [det,ha,hc])

omit [Fintype K] in
lemma Avoids.diagonal (hg : Avoids G a) (h : G M.det (edge (s+n) n s 0 M))
    (hb : eval a M.b=0) : eval a M.a ≠ 0 := by
  intro ha
  exact hg _ _ h (by simp [det,ha,hb])

def restore (a : K) (f : Arr K[X] → ℝ) (M : Arr K[X]) :=
  f M + if eval a M.a = eval a M.c then f (upper (C (-1)) * M) else 0

lemma other_cell (hg : Avoids G a) (s n : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ batch (s+1) n G with eval a M.a=0, f M) =
    ∑ M ∈ batch (s+1) n G with eval a M.a≠0 ∧ eval a M.a=eval a M.c,
      f (upper (C (-1))*M) := by
  refine sum_nbij' (upper (C 1) * ·) (upper (C (-1)) * ·) ?_ ?_ ?_ ?_ ?_
  · intro M h
    obtain ⟨hm,ha⟩ := mem_filter.mp h
    have hc := hg.pivot (in_batch.mp hm).2 ha
    exact mem_filter.mpr ⟨left_shear hm _,by simp [upper,ha,hc]⟩
  · intro M h
    obtain ⟨hm,_,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨left_shear hm _,by simp [upper,he]⟩
  all_goals intro M _; simp [← mul_assoc]

end DSWBlock.Balanced

end

end zBatchShear

section zBatchPivot

/-! A disjoint two-cell decomposition followed by the unique shear making the upper right entry vanish. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

open Arr
lemma sum_restore (hg : Avoids G a) (s n : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ batch (s+1) n G, f M) =
      ∑ M ∈ batch (s+1) n G with eval a M.a ≠ 0, restore a f M := by
  rw [← sum_filter_add_sum_filter_not _ (fun M => eval a M.a=0) f,other_cell hg,add_comm]
  simp only [restore,sum_add_distrib,← sum_filter,filter_filter]

lemma shear_slices (a : K) (G : K[X] → Arr K → Prop) (s n : ℕ)
    (f : Arr K[X] → ℝ) (x : K) :
    (∑ M ∈ batch (s+1) n G with eval a M.b=0, f (M*upper (C x))) =
      ∑ M ∈ batch (s+1) n G with eval a M.b=eval a M.a*x, f M := by
  refine sum_nbij' (· * upper (C x)) (· * upper (C (-x))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M h
    obtain ⟨hm,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨right_shear hm _,by simp [upper,hb]⟩
  · intro M h
    obtain ⟨hm,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨right_shear hm _,by simp [upper,hb]⟩
  all_goals intro M _; simp [mul_assoc]

def picked (a : K) (f : Arr K[X] → ℝ) (M : Arr K[X]) :=
  ∑ x : K, restore a f (M*upper (C x))

lemma sum_picked (hg : Avoids G a) (s n : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ batch (s+1) n G, f M) =
      ∑ M ∈ batch (s+1) n G with eval a M.b=0, picked a f M := by
  rw [sum_restore hg]
  unfold picked
  conv_rhs => rw [sum_comm]
  simp_rw [shear_slices a]
  simp_rw [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun M hm => ?_
  by_cases ha : eval a M.a=0
  · have hb : eval a M.b≠0 := fun h => hg.diagonal (in_batch.mp hm).2 h ha
    simp [ha,hb]
  simp_rw [ite_eq_left ha,show ∀ x, eval a M.b=eval a M.a*x ↔ eval a M.b / eval a M.a = x by
    intro x; rw [div_eq_iff ha,mul_comm x]]
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]

end DSWBlock.Balanced

end

end zBatchPivot

section zBatchSwitch

/-! Move one degree of the off-diagonal entries between the two columns at a chosen linear polynomial. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

def goDown (a : K) (M : Arr K[X]) : Arr K[X] :=
  ⟨M.a,M.b/(X-C a),(X-C a)*M.c,M.d⟩

def goUp (a : K) (M : Arr K[X]) : Arr K[X] :=
  ⟨M.a,(X-C a)*M.b,M.c/(X-C a),M.d⟩

structure Switch (a : K) (A B : Arr K[X]) : Prop where
  same : A.a = B.a
  top : A.b = (X-C a)*B.b
  low : (X-C a)*A.c = B.c
  last : A.d = B.d

section
omit [Fintype K]

lemma switched_down (h : eval a A.b=0) : Switch a A (goDown a A) :=
  ⟨rfl,(EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero a) (dvd_iff_isRoot.mpr h)).symm,
    rfl,rfl⟩

lemma switched_up (h : eval a B.c=0) : Switch a (goUp a B) B :=
  ⟨rfl,rfl,EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero a) (dvd_iff_isRoot.mpr h),rfl⟩

lemma Switch.det (h : Switch a A B) : A.det=B.det := by
  rw [Arr.det,Arr.det,h.same,h.last,h.top,← h.low]
  ring

lemma Switch.up (h : Switch a A B) : goUp a B=A := by
  apply Arr.ext
  · exact h.same.symm
  · exact h.top.symm
  · rw [goUp,← h.low]
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    exact EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero a) (dvd_mul_right _ _)
  exact h.last.symm

lemma Switch.down (h : Switch a A B) : goDown a A=B := by
  apply Arr.ext
  · exact h.same
  · rw [goDown,h.top]
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    exact EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero a) (dvd_mul_right _ _)
  · exact h.low
  exact h.last

lemma Switch.top_zero (h : Switch a A B) : eval a A.b=0 := by simp [h.top]
lemma Switch.low_zero (h : Switch a A B) : eval a B.c=0 := by simp [← h.low]

end

end DSWBlock.Balanced

end

end zBatchSwitch

section zBatchLower

/-! The exact degree-lowering transformation preserves the full leading frame. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

lemma batch_pins :
    M ∈ batch s n G ↔ ∃ D : Arr K, G M.det D ∧
      Pin (s+n) s D.a M.a ∧ Pin (s+n) 0 D.b M.b ∧ Pin n s D.c M.c ∧ Pin n 0 D.d M.d := by
  rw [in_batch]
  constructor
  · rintro ⟨hm,hg⟩
    exact ⟨_,hg,⟨hm.a,rfl⟩,⟨hm.b,rfl⟩,⟨hm.c,rfl⟩,⟨hm.d,rfl⟩⟩
  rintro ⟨D,hg,ha,hb,hc,hd⟩
  exact ⟨⟨ha.1,hb.1,hc.1,hd.1⟩,by rw [show edge (s+n) n s 0 M = D from
    Arr.ext ha.2 hb.2 hc.2 hd.2]; exact hg⟩

lemma Switch.batch (he : Switch a A B) :
    A ∈ Balanced.batch (s+1) n G ↔ B ∈ Balanced.batch s n G := by
  rw [batch_pins,batch_pins,he.det,he.same,he.top,← he.low,he.last,
    show s+1+n=s+n+1 by omega]
  refine exists_congr fun D => ?_
  rw [pin_shift,pin_div (monic_X_sub_C a),pin_div (monic_X_sub_C a),
    natDegree_X_sub_C,zero_add,pin_shift]

def lowerTest (a : K) (f : Arr K[X] → ℝ) (B : Arr K[X]) :=
  if eval a B.c=0 then picked a f (goUp a B) else 0

lemma sum_lower (hg : Avoids G a) (s n : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ batch (s+1) n G, f M) =
      ∑ B ∈ batch s n G, lowerTest a f B := by
  rw [sum_picked hg]
  unfold lowerTest
  rw [← sum_filter]
  refine sum_nbij' (goDown a) (goUp a) ?_ ?_ ?_ ?_ ?_
  · intro M h
    obtain ⟨hm,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(switched_down hb).batch.mp hm,(switched_down hb).low_zero⟩
  · intro M h
    obtain ⟨hm,hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(switched_up hc).batch.mpr hm,(switched_up hc).top_zero⟩
  · exact fun _ h => (switched_down (mem_filter.mp h).2).up
  · exact fun _ h => (switched_up (mem_filter.mp h).2).down
  · intro M h
    rw [(switched_down (mem_filter.mp h).2).up]

end DSWBlock.Balanced

end

end zBatchLower

section zBatchPeriod

/-! Each switch increases a period by at most one copy of the chosen linear factor. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

def Period (Q : K[X]) (f : Arr K[X] → ℝ) :=
  ∀ A B : Arr K[X], A.map (mk Q) = B.map (mk Q) → f A = f B

variable {f : Arr K[X] → ℝ}

omit [Fintype K] in
lemma project {p r : K[X]} (h : U ∣ Q) (he : mk Q p = mk Q r) : mk U p = mk U r :=
  mk_eq_mk.mpr (dvd_trans h (mk_eq_mk.mp he))

omit [Fintype K] in
lemma project_mat (h : U ∣ Q) (he : A.map (mk Q) = B.map (mk Q)) :
    A.map (mk U) = B.map (mk U) := by
  rw [Arr.ext_iff] at he
  exact Arr.ext (project h he.1) (project h he.2.1) (project h he.2.2.1) (project h he.2.2.2)

omit [Fintype K] in
lemma eval_of_dvd {p r : K[X]} (h : X-C a ∣ Q) (he : mk Q p = mk Q r) :
    eval a p=eval a r := by
  have e : eval a (p-r)=0 := dvd_iff_isRoot.mp (dvd_trans h (mk_eq_mk.mp he))
  simpa [sub_eq_zero] using e

omit [Fintype K] in
lemma Period.restore (hp : Period Q f) (hd : X-C a ∣ Q) : Period Q (Balanced.restore a f) := by
  intro M N h
  have ha : mk Q M.a=mk Q N.a := congrArg Arr.a h
  have hc : mk Q M.c=mk Q N.c := congrArg Arr.c h
  rw [Balanced.restore,Balanced.restore,hp M N h,eval_of_dvd hd ha,eval_of_dvd hd hc,
    hp (Arr.upper (C (-1))*M) (Arr.upper (C (-1))*N) (by rw [Arr.map_mul,Arr.map_mul,h])]

lemma Period.picked (hp : Period Q f) (hd : X-C a ∣ Q) : Period Q (Balanced.picked a f) := by
  intro M N h
  exact sum_congr rfl fun x _ => hp.restore hd _ _ (by rw [Arr.map_mul,Arr.map_mul,h])

end DSWBlock.Balanced

end

end zBatchPeriod

section zBatchFlatten

/-! The same transformation of the test works at every degree and for every leading condition. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

variable {f : Arr K[X] → ℝ}

omit [Fintype K] in
lemma project_switch (h : A.map (mk ((X-C a)*Q)) = B.map (mk ((X-C a)*Q)))
    (ha : eval a A.c=0) (hb : eval a B.c=0) :
    (goUp a A).map (mk Q) = (goUp a B).map (mk Q) := by
  have ht := project_mat (dvd_mul_left Q (X-C a)) h
  have hc : (X-C a)*Q ∣ A.c-B.c :=
    mk_eq_mk.mp (show mk _ A.c=mk _ B.c from congrArg Arr.c h)
  have he : mk Q (goUp a A).c=mk Q (goUp a B).c := by
    apply mk_eq_mk.mpr
    apply (mul_dvd_mul_iff_left (X_sub_C_ne_zero a)).mp
    rwa [mul_sub,(switched_up ha).low,(switched_up hb).low]
  have ea : mk Q A.a=mk Q B.a := congrArg Arr.a ht
  have ed : mk Q A.d=mk Q B.d := congrArg Arr.d ht
  refine Arr.ext ea ?_ he ed
  have h' : mk Q A.b=mk Q B.b := congrArg Arr.b ht
  simp only [Arr.map,goUp,map_mul,h']

lemma Period.lower (hp : Period Q f) (hd : X-C a ∣ Q) :
    Period ((X-C a)*Q) (lowerTest a f) := by
  intro A B h
  have e := eval_of_dvd (dvd_mul_right (X-C a) Q)
    (show mk _ A.c = mk _ B.c from congrArg Arr.c h)
  rw [lowerTest,lowerTest,e]
  split
  · rename_i hb
    exact hp.picked hd _ _ (project_switch h (e.trans hb) hb)
  rfl

def flatten (a : K) (s : ℕ) (f : Arr K[X] → ℝ) := (lowerTest a)^[s] f

lemma Period.flatten (hp : Period Q f) (hd : X-C a ∣ Q) (s : ℕ) :
    Period ((X-C a)^s*Q) (Balanced.flatten a s f) := by
  induction s with
  | zero => simpa [Balanced.flatten]
  | succ s ih =>
    rw [pow_succ',mul_assoc,Balanced.flatten,Function.iterate_succ_apply']
    exact ih.lower (hd.trans (dvd_mul_left _ _))

lemma sum_flatten (hg : Avoids G a) (s n : ℕ) (f : Arr K[X] → ℝ) :
    (∑ M ∈ batch s n G, f M) =
      ∑ M ∈ batch 0 n G, flatten a s f M := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    rw [sum_lower hg,ih,show flatten a (s+1) f = flatten a s (lowerTest a f) from
      Function.iterate_succ_apply _ _ _]

end DSWBlock.Balanced

end

end zBatchFlatten

section zRetag

/-! Change just the short representatives of the four entries. The high parts are untouched. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

def low (hU : U≠0) (x : AdjoinRoot U) := ((residueEquiv hU).symm x).val

lemma low_mk (hU : U≠0) (x : AdjoinRoot U) : mk U (low hU x) = x :=
  (residueEquiv hU).apply_symm_apply x

lemma low_slot (hU : U≠0) (h : j+U.natDegree ≤ i) (x : AdjoinRoot U) :
    Slot i j (low hU x) := (pin_low ((residueEquiv hU).symm x).property h).1

def retag (hU : U≠0) (M : Arr K[X]) (B : Arr (AdjoinRoot U)) : Arr K[X] :=
  ⟨M.a - low hU (mk U M.a) + low hU B.a, M.b - low hU (mk U M.b) + low hU B.b,
   M.c - low hU (mk U M.c) + low hU B.c, M.d - low hU (mk U M.d) + low hU B.d⟩

lemma retag_map (hU : U≠0) (M : Arr K[X]) (B : Arr (AdjoinRoot U)) :
    (retag hU M B).map (mk U) = B := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [retag,Arr.map,low_mk]

lemma retag_back (hU : U≠0) (M : Arr K[X]) (B : Arr (AdjoinRoot U)) :
    retag hU (retag hU M B) (M.map (mk U)) = M := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [retag,Arr.map,low_mk]

lemma retag_shape (hU : U≠0) (h : s+U.natDegree ≤ n)
    (hM : Shape (s+n) n s 0 M) (B : Arr (AdjoinRoot U)) :
    Shape (s+n) n s 0 (retag hU M B) :=
  ⟨(hM.a.sub (low_slot hU (by omega) _)).add (low_slot hU (by omega) _),
   (hM.b.sub (low_slot hU (by omega) _)).add (low_slot hU (by omega) _),
   (hM.c.sub (low_slot hU h _)).add (low_slot hU h _),
   (hM.d.sub (low_slot hU (by omega) _)).add (low_slot hU (by omega) _)⟩

end DSWBlock.Balanced

end

end zRetag

section zReturnShift

/-! Right multiplication acts by permutations on the determinant classes of the comparison boxes. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

def compareSet (U H : K[X]) (s n : ℕ) := batch s n (fun h _ => mk U h = mk U H)

lemma compare_mem :
    M ∈ compareSet U H s n ↔ Shape (s+n) n s 0 M ∧ mk U M.det = mk U H :=
  in_batch

def changeBase (hU : U≠0) (B M : Arr K[X]) := retag hU M ((M*B).map (mk U))

lemma change_map (hU : U≠0) (B M : Arr K[X]) :
    (changeBase hU B M).map (mk U) = (M*B).map (mk U) := retag_map _ _ _

lemma change_inverse (hU : U≠0) (e : A*B = 1) (M : Arr K[X]) :
    changeBase hU B (changeBase hU A M) = M := by
  rw [changeBase,Arr.map_mul,change_map,← Arr.map_mul,mul_assoc,e,mul_one,changeBase,retag_back]

lemma change_mem (hU : U≠0) (hn : s+U.natDegree ≤ n) (hb : B.det=1)
    (hM : M ∈ compareSet U H s n) : changeBase hU B M ∈ compareSet U H s n := by
  obtain ⟨hs,he⟩ := compare_mem.mp hM
  refine compare_mem.mpr ⟨retag_shape hU hn hs _,?_⟩
  rw [← Arr.det_map,change_map,Arr.det_map,Arr.det_mul,hb,mul_one,he]

lemma compare_invar {E : Type} [AddCommMonoid E] (hU : U≠0) (hn : s+U.natDegree ≤ n)
    (hb : B.det=1) (H : K[X]) {f : Arr K[X] → E}
    (hf : ∀ M N, M.map (mk U) = N.map (mk U) → f M = f N) :
    (∑ M ∈ compareSet U H s n, f (M*B)) = ∑ M ∈ compareSet U H s n, f M := by
  refine sum_nbij' (changeBase hU B) (changeBase hU B.adj)
    (fun _ => change_mem hU hn hb) (fun _ => change_mem hU hn (B.det_adj.trans hb))
    (fun M _ => change_inverse hU (by simp [hb]) M)
    (fun M _ => change_inverse hU (by simp [hb]) M)
    fun M _ => hf _ _ (change_map hU B M).symm

end DSWBlock.Balanced

end

end zReturnShift

section zCompareOp

/-! The mean-zero regular representation averages to zero on a complete determinant class. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

lemma compare_unit (hd : Q ∣ U) (hh : IsCoprime Q H) (hM : M ∈ compareSet U H s n) :
    IsUnit (mk Q M.det) := (project hd (compare_mem.mp hM).2).symm ▸ unit_mk hh

lemma compare_op (hU : U≠0) (hd : Q ∣ U) (hn : s+U.natDegree ≤ n)
    (hb : B.det=1) (H : K[X]) (F : Vec (AdjoinRoot Q)) :
    op (mk Q) B (∑ M ∈ compareSet U H s n, op (mk Q) M F) =
      ∑ M ∈ compareSet U H s n, op (mk Q) M F := by
  simp only [map_sum,← op_mul]
  refine compare_invar hU hn hb H (f := fun M => op (mk Q) M F) ?_
  intro M N e
  rw [op,op,project_mat hd e]

variable [Fintype (AdjoinRoot Q)] [Nontrivial (AdjoinRoot Q)]

lemma compare_annihilate (hU : U≠0) (hd : Q ∣ U) (hn : s+U.natDegree ≤ n)
    (hh : IsCoprime Q H) {F : Vec (AdjoinRoot Q)} (hf : Regular F) (hz : total F = 0) :
    (∑ M ∈ compareSet U H s n, op (mk Q) M F) = 0 := by
  let Y := ∑ M ∈ compareSet U H s n, op (mk Q) M F
  have hy : Regular Y := Regular.sum fun M _ => hf.op _ _
  have ht : total Y = 0 := by
    rw [show Y = _ from rfl,map_sum]
    refine sum_eq_zero fun M hM => ?_
    rw [total_op _ (compare_unit hd hh hM),hz]
  have hw : W Y = Y := by
    simpa only [op_turn] using compare_op hU hd hn Arr.det_turn H F
  have ha : Plane.A Y = Y := by
    apply A_fix
    intro x
    obtain ⟨t,rfl⟩ := mk_surjective x
    simpa only [op_upper] using compare_op hU hd hn (Arr.det_upper t) H F
  have hh' := mix_finite ((mk Q).comp C) Y hy ht ha
  rw [hw,ha] at hh'
  have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  apply norm_eq_zero.mp
  change ‖Y‖=0
  by_contra h
  exact (not_lt_of_ge hh') (lt_mul_of_one_lt_left (lt_of_le_of_ne' (norm_nonneg Y) h) hq)

end DSWBlock.Balanced

end

end zCompareOp

section zCompareTrace

/-! Centering on the free determinant classes survives all height changes. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

def Neutral (U : K[X]) (f : Arr K[X] → ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ H, IsCoprime U H →
    (∑ M ∈ compareSet U H 0 n, f M) = 0

omit [Fintype K] in
lemma avoids_compare (hd : X-C a ∣ U) (hh : IsCoprime U H) :
    Avoids (fun h _ => mk U h = mk U H) a := by
  intro g _ e
  rw [eval_of_dvd hd e]
  intro h
  obtain ⟨x,y,hxy⟩ := hh
  have hx : eval a U = 0 := dvd_iff_isRoot.mp hd
  have ht := congrArg (eval a) hxy
  simp [hx,h] at ht

variable [Fintype (AdjoinRoot Q)] [Nontrivial (AdjoinRoot Q)]

lemma compare_trace (hU : U≠0) (hd : Q ∣ U) (hn : s+U.natDegree ≤ n)
    (hh : IsCoprime Q H) :
    (∑ M ∈ compareSet U H s n, deviation (M.map (mk Q))) = 0 := by
  calc
    _ = ∑ M ∈ compareSet U H s n, ∑ x ∈ prims (AdjoinRoot Q),
          (op (mk Q) M (pulse x) x).re :=
      sum_congr rfl fun M hM => (pulse_trace (compare_unit hd hh hM)).symm
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun x hx => ?_
      have he := compare_annihilate hU hd hn hh
        (pulse_regular (mem_filter.mp hx).2) (pulse_total x)
      rw [← Complex.re_sum,← eval_sum,he]
      rfl

lemma flatten_neutral (hU : U≠0) (hd : Q ∣ U) (ha : X-C a ∣ U) (s : ℕ) :
    Neutral U (flatten a s (fun M => deviation (M.map (mk Q)))) := by
  refine ⟨s+U.natDegree,fun n hn H hh => ?_⟩
  rw [compareSet,← sum_flatten (avoids_compare ha hh)]
  refine compare_trace hU hd hn ?_
  obtain ⟨g,rfl⟩ := hd
  exact hh.of_mul_left_left

end DSWBlock.Balanced

end

end zCompareTrace

section zHighPeriod

/-! Choose a place away from a given prime and absorb the height into the period of a centered test. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open scoped Classical
namespace DSWBlock.Balanced
open Plane Transfer
variable {K : Type} [Field K] [Fintype K] {Q U P H g : K[X]} {a : K}
  {s n m i j : ℕ} {A B M : Arr K[X]} {G : K[X] → Arr K → Prop}

def raised (Q : K[X]) (a : K) (s : ℕ) := (X-C a)^s * ((X-C a)*Q)

omit [Fintype K] in
lemma raised_dvd (Q : K[X]) (a : K) (s : ℕ) : Q ∣ raised Q a s :=
  (dvd_mul_left _ _).trans (dvd_mul_left _ _)

omit [Fintype K] in
lemma raised_extra (Q : K[X]) (a : K) (s : ℕ) : X-C a ∣ raised Q a s :=
  (dvd_mul_right _ _).trans (dvd_mul_left _ _)

omit [Fintype K] in
lemma raised_ne (hQ : Q≠0) (a : K) (s : ℕ) : raised Q a s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (mul_ne_zero (X_sub_C_ne_zero _) hQ)

omit [Fintype K] in
lemma raised_coprime (hc : IsCoprime Q P) (ha : eval a P≠0) (s : ℕ) :
    IsCoprime (raised Q a s) P := by
  have hx := (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ha)
  exact hx.pow_left.mul_left (hx.mul_left hc)

omit [Fintype K] in
lemma away_exists (hp : Irreducible P) : ∃ a, eval a P≠0 := by
  by_cases h : eval 0 P=0
  · obtain ⟨g,e⟩ := dvd_iff_isRoot.mpr h
    have hu := (hp.isUnit_or_isUnit e).resolve_left (not_isUnit_X_sub_C _)
    have hn : eval 1 g ≠ 0 := (hu.map (evalRingHom 1)).ne_zero
    refine ⟨1,?_⟩
    simp [e,hn]
  exact ⟨0,h⟩

variable [Fintype (AdjoinRoot Q)]

def test (Q : K[X]) [Fintype (AdjoinRoot Q)] (a : K) (s : ℕ) :=
  flatten a s (fun M => deviation (M.map (mk Q)))

lemma test_period (Q : K[X]) [Fintype (AdjoinRoot Q)] (a : K) (s : ℕ) :
    Period (raised Q a s) (test Q a s) := by
  apply Period.flatten _ (dvd_mul_right _ _)
  intro M N h
  exact congrArg deviation (project_mat (dvd_mul_left Q _) h)

lemma test_neutral [Nontrivial (AdjoinRoot Q)] (hQ : Q≠0) (a : K) (s : ℕ) :
    Neutral (raised Q a s) (test Q a s) :=
  flatten_neutral (raised_ne hQ a s) (raised_dvd _ _ _) (raised_extra _ _ _) s

end DSWBlock.Balanced

end

end zHighPeriod
