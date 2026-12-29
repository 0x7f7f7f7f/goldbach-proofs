import Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer.Group

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 35.11(1), pp. 1917–1921. -/

namespace ThreeB
theorem dot_top (x : H) : dot x top = 2 * (x 6 + x 7) := by
  simp [top,dot,Fin.sum_univ_succ]
  ring
theorem top_rt : rt top := by unfold rt dot;decide
theorem pair_low {x y : H} (hx : wt x) (hy : wt y) (hn : x+y ≠ top) :
    dot (x-y) (x-y) ≤ 16 := by
  have h1 := dot_top (x+y)
  rw [Pi.add_apply,Pi.add_apply] at h1
  have h2 := hx.2
  have h3 := hy.2
  have hp : 0 < dot (x+y-top) (x+y-top) := by
    have hf : dot (x+y-top) (x+y-top) ≠ 0 := fun h => hn (sub_eq_zero.mp (norm_zero h))
    exact lt_of_le_of_ne (norm_pos _) (Ne.symm hf)
  have hd := lat_dot (rt_lat hx.1) (rt_lat hy.1)
  rw [norm_sub,norm_add,top_rt.1,hx.1.1,hy.1.1] at hp
  rw [norm_sub,hx.1.1,hy.1.1]
  omega
theorem bound4 {x : ℤ} (hx : 4 ∣ x) (hn : x*x ≤ 16) :
    x = 0 ∨ (x*x = 16 ∧ (x = -4 ∨ x = 4)) := by
  have he : x ≥ -4 ∧ x ≤ 4 := by constructor <;> nlinarith
  have h : x = 0 ∨ x = -4 ∨ x = 4 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide
theorem even4 {x : ℤ} (hx : 4 ∣ x - 2) : 4 ≤ x*x := by
  have ht : x ≥ 2 ∨ x ≤ -2 := by omega
  rcases ht with h|h <;> nlinarith
set_option maxHeartbeats 500000 in
theorem short_sep (x : H) (hx : x 6 + x 7 = 0) (hn : dot x x ≤ 16)
    (h : ∀ y, levi y → 8 ∣ dot x y) : x = 0 := by
  have m1 := h ![2, -2, 0, 0, 0, 0, 0, 0] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at m1
  have p1 := h ![2, 2, 0, 0, 0, 0, 0, 0] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at p1
  have m2 := h ![2, 0, -2, 0, 0, 0, 0, 0] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at m2
  have m3 := h ![2, 0, 0, -2, 0, 0, 0, 0] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at m3
  have m4 := h ![2, 0, 0, 0, -2, 0, 0, 0] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at m4
  have m5 := h ![2, 0, 0, 0, 0, -2, 0, 0] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at m5
  have ms := h ![1,1,1,1,1,-1,1,-1] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at ms hn
  have hn6 := mul_self_nonneg (x 6)
  have hn7 := mul_self_nonneg (x 7)
  have ht : 4 ∣ x 0 := by
    by_contra he
    have e0 := even4 (x := x 0) (by omega)
    have e1 := even4 (x := x 1) (by omega)
    have e2 := even4 (x := x 2) (by omega)
    have e3 := even4 (x := x 3) (by omega)
    have e4 := even4 (x := x 4) (by omega)
    have e5 := even4 (x := x 5) (by omega)
    omega
  have hn0 := mul_self_nonneg (x 0)
  have hn1 := mul_self_nonneg (x 1)
  have hn2 := mul_self_nonneg (x 2)
  have hn3 := mul_self_nonneg (x 3)
  have hn4 := mul_self_nonneg (x 4)
  have hn5 := mul_self_nonneg (x 5)
  have f0 : x 0 = 0 := by
    rcases bound4 (x := x 0) (by omega) (by omega) with h0|⟨h1,h2⟩
    · exact h0
    have g1 : x 1 = 0 := by nlinarith only [hn,h1,hn1,hn2,hn3,hn4,hn5,hn6,hn7]
    have g2 : x 2 = 0 := by nlinarith only [hn,h1,hn1,hn2,hn3,hn4,hn5,hn6,hn7]
    have g3 : x 3 = 0 := by nlinarith only [hn,h1,hn1,hn2,hn3,hn4,hn5,hn6,hn7]
    have g4 : x 4 = 0 := by nlinarith only [hn,h1,hn1,hn2,hn3,hn4,hn5,hn6,hn7]
    have g5 : x 5 = 0 := by nlinarith only [hn,h1,hn1,hn2,hn3,hn4,hn5,hn6,hn7]
    have g6 : x 6 = 0 := by nlinarith only [hn,h1,hn1,hn2,hn3,hn4,hn5,hn6,hn7]
    have g7 : x 7 = 0 := by nlinarith only [hn,h1,hn1,hn2,hn3,hn4,hn5,hn6,hn7]
    omega
  have f1 : x 1 = 0 := by
    rcases bound4 (x := x 1) (by omega) (by omega) with h0|⟨h1,h2⟩
    · exact h0
    have g2 : x 2 = 0 := by nlinarith only [hn,h1,hn0,hn2,hn3,hn4,hn5,hn6,hn7]
    have g3 : x 3 = 0 := by nlinarith only [hn,h1,hn0,hn2,hn3,hn4,hn5,hn6,hn7]
    have g4 : x 4 = 0 := by nlinarith only [hn,h1,hn0,hn2,hn3,hn4,hn5,hn6,hn7]
    have g5 : x 5 = 0 := by nlinarith only [hn,h1,hn0,hn2,hn3,hn4,hn5,hn6,hn7]
    have g6 : x 6 = 0 := by nlinarith only [hn,h1,hn0,hn2,hn3,hn4,hn5,hn6,hn7]
    have g7 : x 7 = 0 := by nlinarith only [hn,h1,hn0,hn2,hn3,hn4,hn5,hn6,hn7]
    omega
  have f2 : x 2 = 0 := by
    rcases bound4 (x := x 2) (by omega) (by omega) with h0|⟨h1,h2⟩
    · exact h0
    have g3 : x 3 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn3,hn4,hn5,hn6,hn7]
    have g4 : x 4 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn3,hn4,hn5,hn6,hn7]
    have g5 : x 5 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn3,hn4,hn5,hn6,hn7]
    have g6 : x 6 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn3,hn4,hn5,hn6,hn7]
    have g7 : x 7 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn3,hn4,hn5,hn6,hn7]
    omega
  have f3 : x 3 = 0 := by
    rcases bound4 (x := x 3) (by omega) (by omega) with h0|⟨h1,h2⟩
    · exact h0
    have g4 : x 4 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn4,hn5,hn6,hn7]
    have g5 : x 5 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn4,hn5,hn6,hn7]
    have g6 : x 6 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn4,hn5,hn6,hn7]
    have g7 : x 7 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn4,hn5,hn6,hn7]
    omega
  have f4 : x 4 = 0 := by
    rcases bound4 (x := x 4) (by omega) (by omega) with h0|⟨h1,h2⟩
    · exact h0
    have g5 : x 5 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn3,hn5,hn6,hn7]
    have g6 : x 6 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn3,hn5,hn6,hn7]
    have g7 : x 7 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn3,hn5,hn6,hn7]
    omega
  have f5 : x 5 = 0 := by
    rcases bound4 (x := x 5) (by omega) (by omega) with h0|⟨h1,h2⟩
    · exact h0
    have g6 : x 6 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn3,hn4,hn6,hn7]
    have g7 : x 7 = 0 := by nlinarith only [hn,h1,hn0,hn1,hn2,hn3,hn4,hn6,hn7]
    omega
  have h6 : x 6 = 0 := by
    have hs : x 6*x 6 + x 7*x 7 ≤ 16 := by omega
    rw [show x 7 = -x 6 by omega,neg_mul_neg] at hs
    have he : x 6 * x 6 ≤ 8 := by omega
    have hf := tiny _ he
    omega
  have h7 : x 7 = 0 := by omega
  funext i
  fin_cases i <;> first | exact f0 | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact h6 | exact h7
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y : H}
def coeffr (k : Type) [Field k] (x y : H) := ((dot x y / 4 : ℤ) : k)
theorem coeffr_sub (hx : wt x) (hy : wt y) {z : H} (hz : levi z) :
    coeffr k x z + coeffr k y z = coeffr k (x-y) z := by
  have he : dot (x-y) z / 4 = dot x z / 4 - dot y z / 4 := by
    rw [dot_sub]
    have hd := lat_dot (rt_lat hy.1) (rt_lat hz.1)
    omega
  unfold coeffr
  rw [he,Int.cast_sub,sub_eq_add_neg,neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero _)]
theorem detect (hx : x 6 + x 7 = 0) (hn : dot x x ≤ 16) (hne : x ≠ 0) (hl : lattice x) :
    ∃ y, levi y ∧ coeffr k x y ≠ 0 := by
  by_contra! h
  apply hne
  refine short_sep x hx hn (fun y hy => ?_)
  have ht := h y hy
  unfold coeffr at ht
  rw [CharP.intCast_eq_zero_iff k 2] at ht
  have hd := lat_dot hl (rt_lat hy.1)
  norm_num at ht
  omega
theorem torus_entry (Y : M k) {r : H} (hr : levi r) {i j : I} (hi : wt (a i)) (hj : wt (a j)) :
    (Y * coroot k a r + coroot k a r * Y) i j = coeffr k (a i - a j) r * Y i j := by
  rw [Matrix.add_apply,coroot,Matrix.mul_diagonal,Matrix.diagonal_mul,← coeffr_sub hi hj hr,add_mul,add_comm]
  unfold coeffr
  ring
theorem tangent_eq (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) {i j p q : I}
    (hr : levi (a i - a j)) (he : a i - a j = a p - a q) : Y i j = Y p q := by
  have hw (m : I) : wt (a m) := (ha _).mp ⟨m,rfl⟩
  have hn : a i - a j ≠ 0 := by
    intro h
    have hd := hr.1.1
    rw [h] at hd
    simp [dot] at hd
  obtain ⟨r,hr',hcoeff⟩ := detect (k := k) hr.2 (by rw [hr.1.1];decide) hn (rt_lat hr.1)
  have hij : i ≠ j := by intro h;subst j; exact hn (sub_self _)
  have hpq : p ≠ q := by intro h;subst q;exact hn (he.trans (sub_self _))
  have h := normal_same hinj ha hY (D_lie hr') hij hpq he
  rw [torus_entry _ hr' (hw i) (hw j),torus_entry _ hr' (hw p) (hw q),← he] at h
  exact mul_left_cancel₀ hcoeff h
theorem tangent_short (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) {i j : I} (hn : i ≠ j) (he : ¬ levi (a i - a j))
    (hc : a i + a j ≠ top) : Y i j = 0 := by
  have hi := (ha _).mp ⟨i,rfl⟩
  have hj := (ha _).mp ⟨j,rfl⟩
  have hz : (a i - a j) 6 + (a i - a j) 7 = 0 := by
    simp only [Pi.sub_apply];have ht := hi.2;have hu := hj.2;omega
  obtain ⟨r,hr,hcoeff⟩ := detect (k := k) hz (pair_low hi hj hc) (sub_ne_zero.mpr (hinj.ne hn))
    (lat_sub (rt_lat hi.1) (rt_lat hj.1))
  have h := normal_zero hinj ha hY (D_lie hr) hn he
  rw [torus_entry _ hr hi hj] at h
  exact (mul_eq_zero.mp h).resolve_left hcoeff
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y : H}
theorem a_step (hx : wt x) : ∃ r, levi r ∧ dot x r = -4 := by
  by_contra! h
  have hz (r : H) (hr : levi r) : dot x r = 0 := by
    have h1 := h r hr
    have h2 := h _ (levi_neg hr)
    rw [dot_neg'] at h2
    rcases wt_string hx hr with h3|h3|h3 <;> omega
  have h1 := hz ![0,0,0,0,0,0,2,-2] (by unfold levi rt dot;decide)
  have h2 := hz ![2,2,0,0,0,0,0,0] (by unfold levi rt dot;decide)
  have h3 := hz ![2,-2,0,0,0,0,0,0] (by unfold levi rt dot;decide)
  simp [dot,Fin.sum_univ_succ] at h1 h2 h3
  have h0 := hx.2
  rcases classify x hx.1 with he|ho
  · specialize he 6;omega
  · specialize ho 0;omega
theorem step_comp (hx : wt x) (hy : wt y) (hc : x+y = top) {r : H}
    (hr : levi r) (hd : dot x r = -4) :
    ¬wt (y+r) ∧ x+r ≠ y ∧ ¬ levi (x+r-y) := by
  have he : dot y r = 4 := by
    have h0 := dot_top r
    rw [← hc,dot_add',dot_symm r x,dot_symm r y,hr.2] at h0
    omega
  have hxy : dot x y = -4 := by
    have ht : dot (x+y) (x+y) = 8 := by rw [hc,top_rt.1]
    rw [norm_add,hx.1.1,hy.1.1] at ht
    omega
  have hs : dot (x+r) y = 0 := by rw [dot_add,dot_symm r y,hxy,he];decide
  refine ⟨mt (wt_add hy hr).mp (by omega),?_,?_⟩
  · intro h
    rw [h,hy.1.1] at hs
    contradiction
  · intro h
    have hh := (rt_sub ((wt_add hx hr).mpr hd).1 hy.1).mp h.1
    omega
theorem e_mul_entry (hinj : Function.Injective a) (Y : M k) {r : H} {i j l : I}
    (he : a i = a l + r) : (e k a r * Y) i j = Y l j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single l]
  · simp [e,E,he]
  · intro m _ hm
    simp [e,E,he,hinj.ne (Ne.symm hm)]
  · simp
theorem mul_e_entry (hinj : Function.Injective a) (Y : M k) {r : H} {i j l : I}
    (he : a l = a j + r) : (Y * e k a r) i j = Y i l := by
  rw [Matrix.mul_apply,Finset.sum_eq_single l]
  · simp [e,E,he]
  · intro m _ hm
    simp [e,E,← he,hinj.ne hm]
  · simp
theorem tangent_zero (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) {i j : I} (hn : i ≠ j) (he : ¬levi (a i - a j)) :
    Y i j = 0 := by
  by_cases hc : a i + a j = top
  · have hi := (ha _).mp ⟨i,rfl⟩
    have hj := (ha _).mp ⟨j,rfl⟩
    obtain ⟨r,hr,hd⟩ := a_step hi
    obtain ⟨l,hl⟩ := (ha _).mpr ((wt_add hi hr).mpr hd)
    obtain ⟨hm,hne,hr'⟩ := step_comp hi hj hc hr hd
    rw [← hl] at hne hr'
    have he' := normal_zero hinj ha hY (e_lie hr) (ne_of_apply_ne a hne) hr'
    have h0 : (Y * e k a r) l j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro m _
      have hm' : a m ≠ a j + r := fun h => hm ((ha _).mp ⟨m,h⟩)
      simp [e,E,hm']
    rw [Matrix.add_apply,h0,zero_add,e_mul_entry hinj Y hl] at he'
    exact he'
  · exact tangent_short hinj ha hY hn he hc
theorem diag_same (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) {i j p q : I}
    (hr : levi (a i - a j)) (he : a i - a j = a p - a q) :
    Y i i + Y j j = Y p p + Y q q := by
  have hn : a i - a j ≠ 0 := by
    intro h
    have hd := hr.1.1
    rw [h] at hd
    simp [dot] at hd
  have hij : i ≠ j := by intro h;subst j; exact hn (sub_self _)
  have hpq : p ≠ q := by intro h;subst q;exact hn (he.trans (sub_self _))
  have h := normal_same hinj ha hY (e_lie hr) hij hpq he
  have e1 : a i = a j + (a i - a j) := by abel
  have e2 : a p = a q + (a i - a j) := by rw [he];abel
  rw [Matrix.add_apply,Matrix.add_apply,mul_e_entry hinj Y e1,e_mul_entry hinj Y e1,
    mul_e_entry hinj Y e2,e_mul_entry hinj Y e2] at h
  exact h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H}
theorem wt_comp {x : H} (h : wt x) : wt (top-x) := by
  have hd : dot top x = 4 := by rw [dot_symm,dot_top,h.2]; decide
  refine ⟨(rt_sub top_rt h.1).mpr hd,?_⟩
  simp [top]; have he := h.2;omega
def comp (a : I → H) (i : I) := if h : ∃ j, a j = top - a i then h.choose else i
theorem a_comp (ha : ∀ x, x ∈ Set.range a ↔ wt x) (i : I) : a (comp a i) = top - a i := by
  have h : ∃ j, a j = top - a i := (ha _).mpr (wt_comp ((ha _).mp ⟨i,rfl⟩))
  rw [comp,dif_pos h]
  exact h.choose_spec
theorem comp2 (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    Function.Involutive (comp a) := by
  intro i
  apply hinj
  rw [a_comp ha,a_comp ha,sub_sub_cancel]
def flip (a : I → H) (g : M S) : M S := Matrix.of fun i j => g (comp a j) (comp a i)
theorem flip_mul (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (g h : M S) : flip a (g*h) = flip a h * flip a g := by
  ext i j
  simp only [flip,Matrix.of_apply,Matrix.mul_apply]
  symm
  apply Fintype.sum_equiv (comp2 hinj ha).toPerm
  intro l
  exact mul_comm _ _
theorem flip_X (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (r : H) (s : S) : flip a (X a r s) = X a r s := by
  ext i j
  have he : top - a j = top - a i + r ↔ a i = a j + r := by
    constructor
    · intro h
      calc
        a i = a j + (top - a j - (top - a i)) := by abel
        _ = _ := by rw [h];abel
    · intro h
      rw [h];abel
  simp only [flip,Matrix.of_apply,X,Matrix.add_apply,Matrix.one_apply,E,a_comp ha,he,
    (comp2 hinj ha).injective.eq_iff,eq_comm (a := j) (b := i)]
theorem G_flip [CharP k 2] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M k} (hg : g ∈ G k a) : g * flip a g = 1 := by
  induction hg using Submonoid.closure_induction with
  | one =>
    rw [one_mul]
    ext i j
    simp [flip,Matrix.one_apply,(comp2 hinj ha).injective.eq_iff,eq_comm]
  | mem g h =>
    obtain ⟨y,hy,s,rfl⟩ := h
    rw [flip_X hinj ha,X_sq ha hy]
  | mul g h _ _ ig ih =>
    rw [flip_mul hinj ha,mul_assoc,← mul_assoc h,ih,one_mul,ig]
theorem flip_rev [CharP k 2] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {i j : I} : rev (vars k) i j - gen k (comp a j) (comp a i) ∈ J k a := by
  apply Ideal.mem_iInf.mpr
  intro g
  rw [RingHom.mem_ker,map_sub,gen,MvPolynomial.eval_X,sub_eq_zero]
  have h : rev g.val = flip a g.val := left_inv_eq_right_inv (G_inv ha g.property).2 (G_flip hinj ha g.property)
  rw [← vars_k g.val] at h
  rw [← map_rev,vars_k] at h
  exact congrArg (fun m : M k => m i j) h
theorem tangent_comp [CharP k 2] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) (i j : I) : Y i j = Y (comp a j) (comp a i) := by
  have h := mem_tang.mp hY _ (flip_rev hinj ha (i := i) (j := j))
  rw [df_sub,df_gen,sub_eq_zero] at h
  conv => lhs;rw [← dmat_rev ha hY,dmat,Matrix.of_apply]
  exact h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H}
def idx (a : I → H) (x : H) : I := if h : ∃ j, a j = x then h.choose else 0
theorem idx_eq (ha : ∀ x, x ∈ Set.range a ↔ wt x) (hx : wt x) : a (idx a x) = x := by
  have h : ∃ j, a j = x := (ha _).mpr hx
  rw [idx,dite_eq_left h]
  exact h.choose_spec
theorem idx_a (hinj : Function.Injective a) (i : I) : idx a (a i) = i := by
  apply hinj
  have h : ∃ j, a j = a i := ⟨i,rfl⟩
  rw [idx,dite_eq_left h]
  exact h.choose_spec
def dv (a : I → H) (Y : M k) (x : H) := Y (idx a x) (idx a x)
theorem dv_comp (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) (hx : wt x) : dv a Y (top-x) = dv a Y x := by
  have he : idx a (top-x) = comp a (idx a x) := by
    apply hinj
    rw [idx_eq ha (wt_comp hx),a_comp ha,idx_eq ha hx]
  rw [dv,dv,he]
  exact (tangent_comp hinj ha hY _ _).symm
theorem wt_levi_sub (hx : wt x) (hy : wt y) : levi (x-y) ↔ dot x y = 4 := by
  have h : (x-y) 6 + (x-y) 7 = 0 := by
    simp only [Pi.sub_apply];have h1 := hx.2;have h2 := hy.2;omega
  exact (and_iff_left h).trans (rt_sub hx.1 hy.1)
theorem wt_gr (hx : wt x) : gr x = -2 ∨ gr x = 0 ∨ gr x = 2 ∨ gr x = 4 := by
  have h := hx.2
  unfold gr
  rcases classify x hx.1 with he|ho
  · have h5 := he 5;have h6 := he 6;have h7 := he 7;omega
  · have h5 := ho 5;have h6 := ho 6;have h7 := ho 7;omega
theorem q_gr (hx : wt x) (hg : gr x = 2) : ∃ i, x = b - q i := by
  have h : dot b x = 4 := by rw [dot_symm,dot_gr,hg];decide
  have hr := (wt_levi_sub wt_b hx).mpr h
  have hd : dot (b-x) b = 4 := by rw [dot_sub,wt_b.1.1,dot_gr,hg];decide
  obtain ⟨i,hi⟩ := (q_iff _).mpr ⟨hr,hd⟩
  exact ⟨i,by rw [hi,sub_sub_cancel]⟩
theorem wt_cases (hx : wt x) :
    x = b ∨ top-x = b ∨ (∃ i, x = b - q i) ∨ (∃ i, top-x = b - q i) := by
  have hc : gr (top-x) = 2 - gr x := by simp [gr,top];ring
  rcases wt_gr hx with h|h|h|h
  · exact Or.inr (Or.inl (gr_top (wt_comp hx) (by omega)))
  · exact Or.inr (Or.inr (Or.inr (q_gr (wt_comp hx) (by omega))))
  · exact Or.inr (Or.inr (Or.inl (q_gr hx h)))
  · exact Or.inl (gr_top hx h)
theorem triple (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a))
    (hx : wt x) (hy : wt y) (hz : wt z) (hg : gr x = 2)
    (he : x+y+z = b+top) :
    dv a Y b + dv a Y x = dv a Y y + dv a Y z := by
  have hr : levi (a (idx a (top-b)) - a (idx a (top-x))) := by
    rw [idx_eq ha (wt_comp wt_b),idx_eq ha (wt_comp hx),
      show top-b-(top-x) = x-b by abel,wt_levi_sub hx wt_b,dot_gr,hg]
    decide
  have hs : a (idx a (top-b)) - a (idx a (top-x)) = a (idx a (top-y)) - a (idx a z) := by
    rw [idx_eq ha (wt_comp wt_b),idx_eq ha (wt_comp hx),idx_eq ha (wt_comp hy),idx_eq ha hz]
    calc
      _ = x-b := by abel
      _ = (x+y+z)-b-y-z := by abel
      _ = _ := by rw [he];abel
  rw [← dv_comp hinj ha hY wt_b,← dv_comp hinj ha hY hx,← dv_comp hinj ha hY hy]
  exact diag_same hinj ha hY hr hs
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H}
def freePt : Fin 4 → H := ![b-q 1,b-q 3,b-q 5,b-q 11]
theorem diag_zero (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) (hd : ∀ i, dv a Y (d i) = 0)
    (hf : ∀ i, dv a Y (freePt i) = 0) (l : I) : Y l l = 0 := by
  let D := fun i => dv a Y (b - q i)
  have ht (i j m : Fin 27) (he : (b-q i)+(b-q j)+(b-q m) = b+top) :
      dv a Y b + D i = D j + D m := by
    have hg : gr (b - q i) = 2 := by
      have h := gr_add (b-q i) (q i)
      rw [sub_add_cancel,gr_b,gr_q] at h
      omega
    exact triple hinj ha hY (wt_bq i) (wt_bq j) (wt_bq m) hg he
  have h11 : D 10 = 0 := by unfold D;rw [show b-q 10 = d 0 by decide,hd]
  have h1 : D 0 = 0 := by unfold D;rw [show b-q 0 = d 1 by decide,hd]
  have h10 : D 9 = 0 := by unfold D;rw [show b-q 9 = d 2 by decide,hd]
  have h2 : D 1 = 0 := hf 0
  have h4 : D 3 = 0 := hf 1
  have h6 : D 5 = 0 := hf 2
  have h12 : D 11 = 0 := hf 3
  have h0 : dv a Y b = 0 := by
    have h := ht 10 9 0 (by decide)
    simpa only [h11,add_zero,h10,h1,add_zero] using h
  have h3 : D 2 = 0 := by
    have h := ht 2 1 0 (by decide)
    simpa only [h0,zero_add,h2,h1,add_zero] using h
  have h5 : D 4 = 0 := by
    have h := ht 4 3 0 (by decide)
    simpa only [h0,zero_add,h4,h1,add_zero] using h
  have h7 : D 6 = 0 := by
    have h := ht 6 5 0 (by decide)
    simpa only [h0,zero_add,h6,h1,add_zero] using h
  have h19 : D 18 = 0 := by
    have h := ht 18 11 2 (by decide)
    simpa only [h0,zero_add,h12,h3,add_zero] using h
  have h24 : D 23 = 0 := by
    have h := ht 23 18 3 (by decide)
    simpa only [h0,zero_add,h19,h4,add_zero] using h
  have h23 : D 22 = 0 := by
    have h := ht 22 23 1 (by decide)
    simpa only [h0,zero_add,h24,h2,add_zero] using h
  have h18 : D 17 = 0 := by
    have h := ht 17 22 5 (by decide)
    simpa only [h0,zero_add,h23,h6,add_zero] using h
  have h13 : D 12 = 0 := by
    have h := ht 12 17 2 (by decide)
    simpa only [h0,zero_add,h18,h3,add_zero] using h
  have h25 : D 24 = 0 := by
    have h := ht 24 17 3 (by decide)
    simpa only [h0,zero_add,h18,h4,add_zero] using h
  have h22 : D 21 = 0 := by
    have h := ht 21 24 1 (by decide)
    simpa only [h0,zero_add,h25,h2,add_zero] using h
  have h26 : D 25 = 0 := by
    have h := ht 25 12 9 (by decide)
    simpa only [h0,zero_add,h13,h10,add_zero] using h
  have h21 : D 20 = 0 := by
    have h := ht 20 25 1 (by decide)
    simpa only [h0,zero_add,h26,h2,add_zero] using h
  have h17 : D 16 = 0 := by
    have h := ht 16 25 3 (by decide)
    simpa only [h0,zero_add,h26,h4,add_zero] using h
  have h14 : D 13 = 0 := by
    have h := ht 13 16 2 (by decide)
    simpa only [h0,zero_add,h17,h3,add_zero] using h
  have h27 : D 26 = 0 := by
    have h := ht 26 13 5 (by decide)
    simpa only [h0,zero_add,h14,h6,add_zero] using h
  have h20 : D 19 = 0 := by
    have h := ht 19 26 1 (by decide)
    simpa only [h0,zero_add,h27,h2,add_zero] using h
  have h16 : D 15 = 0 := by
    have h := ht 15 26 3 (by decide)
    simpa only [h0,zero_add,h27,h4,add_zero] using h
  have h15 : D 14 = 0 := by
    have h := ht 14 15 2 (by decide)
    simpa only [h0,zero_add,h16,h3,add_zero] using h
  have h8 : D 7 = 0 := by
    have h := ht 7 26 12 (by decide)
    simpa only [h0,zero_add,h27,h13,add_zero] using h
  have h9 : D 8 = 0 := by
    have h := ht 8 7 0 (by decide)
    simpa only [h0,zero_add,h8,h1,add_zero] using h
  have hq (i : Fin 27) : D i = 0 := by
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
    · exact h17
    · exact h18
    · exact h19
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact h27
  have h (x : H) (hx : wt x) : dv a Y x = 0 := by
    rcases wt_cases hx with e|e|⟨i,e⟩|⟨i,e⟩
    · rw [e,h0]
    · rw [← dv_comp hinj ha hY hx,e,h0]
    · rw [e];exact hq i
    · rw [← dv_comp hinj ha hY hx,e];exact hq i
  simpa only [dv,idx_a hinj] using h _ ((ha _).mp ⟨l,rfl⟩)
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x : H}
theorem coroot_tang [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) : coroot k a x ∈ tang (J k a) := by
  let g := X a x (1:k)
  have hg : g ∈ G k a := Submonoid.subset_closure ⟨x,hx,1,rfl⟩
  have ht : g * e k a (-x) * g ∈ tang (J k a) := by
    apply line_tang
    intro s
    have hh : X a (-x) s ∈ G k a := Submonoid.subset_closure ⟨_,levi_neg hx,s,rfl⟩
    have hm := (G k a).mul_mem ((G k a).mul_mem hg hh) hg
    rw [XX,mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul,
      show g*g=1 from X_sq ha hx _] at hm
    exact hm
  have hp : e k a x * e k a (-x) * e k a x = e k a x := by
    have h := congrArg (· * e k a x) (root_opposite hinj ha hx)
    rw [add_mul,mul_assoc (e k a (-x)),e_sq ha hx,mul_zero,add_zero,De hinj ha hx] at h
    exact h
  unfold g at ht
  rw [XX,one_smul,add_mul,one_mul,mul_add,mul_one,add_mul,hp,← add_assoc, add_assoc (e k a (-x)),root_opposite hinj ha hx] at ht
  have he : e k a x ∈ tang (J k a) := root_tang hx
  have he' : e k a (-x) ∈ tang (J k a) := root_tang (levi_neg hx)
  have ht' : e k a (-x) + coroot k a x ∈ tang (J k a) := ((tang (J k a)).add_mem_iff_left he).mp ht
  exact ((tang (J k a)).add_mem_iff_right he').mp ht'
def sample (i : Fin 7) := if h : i.val < 3 then d ⟨i.val,h⟩ else freePt ⟨i.val-3,by omega⟩
theorem sample_wt (i : Fin 7) : wt (sample i) := by
  unfold wt rt dot
  fin_cases i <;> decide
def rA : Fin 7 → H := ![
  ![-2,0,0,0,0,-2,0,0],![0,0,0,2,0,-2,0,0],![1,1,1,-1,-1,-1,1,-1],
  ![-2,0,0,2,0,0,0,0],![0,-2,0,2,0,0,0,0],![0,0,-2,2,0,0,0,0],![2,0,0,0,0,-2,0,0]]
def rB : Fin 7 → H := ![![1,-1,-1,-1,-1,-1,-1,1],0,0,0,0,0,![-2,0,0,0,0,-2,0,0]]
theorem rA_levi (i : Fin 7) : levi (rA i) := by unfold levi rt dot;fin_cases i <;> decide
theorem rB_levi (i : Fin 7) : rB i = 0 ∨ levi (rB i) := by unfold levi rt dot;fin_cases i <;> decide
set_option maxHeartbeats 600000 in
theorem parity (i j : Fin 7) :
    2 ∣ (dot (sample j) (rA i) / 4 + dot (sample j) (rB i) / 4 - if i=j then (1:ℤ) else 0) := by
  fin_cases i <;> fin_cases j <;> decide
def tor (k : Type) [Field k] (a : I → H) (i : Fin 7) := coroot k a (rA i) + coroot k a (rB i)
theorem tor_mem [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (i : Fin 7) : tor k a i ∈ tang (J k a) := by
  apply Submodule.add_mem _ (coroot_tang hinj ha (rA_levi i))
  rcases rB_levi i with h|h
  · rw [h,show coroot k a 0 = 0 by simp [coroot,dot]]
    exact Submodule.zero_mem _
  · exact coroot_tang hinj ha h
theorem tor_sample (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (i j : Fin 7) : dv a (tor k a i) (sample j) = if i=j then 1 else 0 := by
  have h := (CharP.intCast_eq_zero_iff k 2 _).mpr (by exact_mod_cast parity i j :
    (2:ℤ) ∣ dot (sample j) (rA i) / 4 + dot (sample j) (rB i) / 4 - if i=j then (1:ℤ) else 0)
  rw [dv,tor,Matrix.add_apply,coroot,coroot,diagonal_apply_eq,diagonal_apply_eq,idx_eq ha (sample_wt j)]
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_eq_zero] using h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {Y : M k}
def val (a : I → H) (Y : M k) (x y : H) := Y (idx a x) (idx a y)
theorem val_zero (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (J k a)) (hx : wt x) (hy : wt y)
    (hn : x ≠ y) (he : dot x y ≠ 4) : val a Y x y = 0 := by
  apply tangent_zero hinj ha hY
  · intro h
    exact hn (by rw [← idx_eq ha hx,h,idx_eq ha hy])
  · rw [idx_eq ha hx,idx_eq ha hy,wt_levi_sub hx hy]
    exact he
theorem val_eq (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (J k a)) {u : H} (hx : wt x) (hy : wt y) (hz : wt z) (hu : wt u)
    (hd : dot x y = 4) (he : x-y = z-u) : val a Y x y = val a Y z u := by
  apply tangent_eq hinj ha hY
  · rw [idx_eq ha hx,idx_eq ha hy,wt_levi_sub hx hy]
    exact hd
  · rw [idx_eq ha hx,idx_eq ha hy,idx_eq ha hz,idx_eq ha hu,he]
theorem val_w (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (Y : M k) (x : H) (hy : wt y) :
    Y.mulVec (w k a y) (idx a x) = val a Y x y := by
  have h : w k a y = Pi.single (idx a y) 1 := by
    conv => lhs;rw [← idx_eq ha hy,w_basis hinj]
  simp [h,val,mulVec,dotProduct,Pi.single_apply]
theorem vrow (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {c : k} (hv : Y.mulVec (v k a) = c • v k a) (hx : wt x) :
    val a Y x (d 0) + val a Y x (d 1) + val a Y x (d 2) =
      if x ∈ Set.range d then c else 0 := by
  have he := congrFun hv (idx a x)
  conv at he => lhs; rw [w_sum,mulVec_add,mulVec_add,Pi.add_apply,Pi.add_apply,
    val_w hinj ha _ _ (wt_d 0),val_w hinj ha _ _ (wt_d 1),val_w hinj ha _ _ (wt_d 2)]
  rw [Pi.smul_apply,v,idx_eq ha hx] at he
  rw [he]
  split <;> simp
theorem d_ne {i j : Fin 3} (h : i ≠ j) : d i ≠ d j ∧ dot (d i) (d j) ≠ 4 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide
theorem dv_d (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (J k a)) {c : k} (hv : Y.mulVec (v k a) = c • v k a) (i : Fin 3) :
    dv a Y (d i) = c := by
  have h := vrow hinj ha hv (wt_d i)
  rw [ite_eq_left (Set.mem_range_self i)] at h
  have hz (j m : Fin 3) (hne : j ≠ m) := val_zero hinj ha hY (wt_d j) (wt_d m) (d_ne hne).1 (d_ne hne).2
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at h ⊢
  · rw [hz 0 1 (by decide),hz 0 2 (by decide),add_zero,add_zero] at h;exact h
  · rw [hz 1 0 (by decide),hz 1 2 (by decide),zero_add,add_zero] at h;exact h
  · rw [hz 2 0 (by decide),hz 2 1 (by decide),zero_add,zero_add] at h;exact h
theorem dv_b (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (J k a)) {c : k} (hv : Y.mulVec (v k a) = c • v k a) : dv a Y b = c := by
  have h := triple hinj ha hY (wt_d 0) (wt_d 1) (wt_d 2) (gr_d 0) (by decide)
  rw [dv_d hinj ha hY hv,dv_d hinj ha hY hv,dv_d hinj ha hY hv] at h
  exact add_right_cancel h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {Y : M k}
theorem d_sum : d 0 + d 1 + d 2 = b + top := by decide
theorem d_orth {i j : Fin 3} (h : i ≠ j) : dot (d i) (d j) = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide
theorem dot_d_b (i : Fin 3) : dot (d i) b = 4 := by rw [dot_gr,gr_d];decide
theorem d_missing (hx : wt x) (hn : x ∉ Set.range d) (hd : dot x b = 4) :
    ∃ i, dot x (d i) = 0 := by
  have hs : dot x (d 0) + dot x (d 1) + dot x (d 2) = 8 := by
    rw [← dot_add',← dot_add',d_sum,dot_add',hd,dot_top,hx.2];decide
  have ht (i : Fin 3) : dot x (d i) = 4 ∨ dot x (d i) = 0 ∨ dot x (d i) = -4 := by
    rcases strings hx.1 (wt_d i).1 with h|h|h
    · exact (hn ⟨i,h.symm⟩).elim
    · have h' := hx.2
      rw [h,Pi.neg_apply,Pi.neg_apply] at h'
      have hh := (wt_d i).2
      omega
    · exact h
  by_contra! h
  have h0 := ht 0;have h1 := ht 1;have h2 := ht 2
  have h3 := h 0;have h4 := h 1;have h5 := h 2
  omega
theorem nonactive (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (J k a)) {c : k} (hv : Y.mulVec (v k a) = c • v k a)
    (hx : wt x) (hn : x ∉ Set.range d) (hd : dot x b = 4) : val a Y x b = 0 := by
  obtain ⟨i,hi⟩ := d_missing hx hn hd
  let y := d i + (x-b)
  have hr := (wt_levi_sub hx wt_b).mpr hd
  have hy : wt y := by
    apply (wt_add (wt_d i) hr).mpr
    rw [dot_sub',dot_symm (d i) x,hi,dot_d_b];decide
  have hg : gr y = 0 := by
    have he : dot y b = 0 := by
      rw [show y = d i + (x-b) from rfl,dot_add,dot_sub,
      dot_d_b,hd,wt_b.1.1];decide
    rw [dot_gr] at he;omega
  have hn' : y ∉ Set.range d := by rintro ⟨m,hm⟩;rw [← hm,gr_d] at hg;contradiction
  have h := vrow hinj ha hv hy
  rw [ite_eq_right hn'] at h
  have hz (m : Fin 3) (he : i ≠ m) : val a Y y (d m) = 0 := by
    apply val_zero hinj ha hY hy (wt_d m) (fun h => hn' ⟨m,h.symm⟩)
    unfold y
    rw [dot_add,dot_sub,d_orth he,dot_symm b,dot_d_b]
    intro h'
    have h0 : x = d m := sub_eq_zero.mp (norm_zero (by rw [norm_sub,hx.1.1,(wt_d m).1.1];omega))
    exact hn ⟨m,h0.symm⟩
  rw [val_eq hinj ha hY hx wt_b hy (wt_d i) hd (by unfold y;abel)]
  fin_cases i
  · rw [hz 1 (by decide),hz 2 (by decide),add_zero,add_zero] at h;exact h
  · rw [hz 0 (by decide),hz 2 (by decide),zero_add,add_zero] at h;exact h
  · rw [hz 0 (by decide),hz 1 (by decide),zero_add,zero_add] at h;exact h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {Y : M k}
theorem active_eq (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (J k a)) {c : k} (hv : Y.mulVec (v k a) = c • v k a)
    (i : Fin 3) : val a Y (d i) b = val a Y (d 0) b := by
  have h (m : Fin 3) := vrow hinj ha hv (wt_comp (wt_d m))
  have hz (m : Fin 3) : top - d m ∉ Set.range d := by
    rintro ⟨j,hj⟩
    fin_cases m <;> fin_cases j <;> revert hj <;> decide
  have he (m : Fin 3) : val a Y (top-d m) (d m) = 0 := by
    apply val_zero hinj ha hY (wt_comp (wt_d m)) (wt_d m) (fun h => hz m ⟨m,h.symm⟩)
    fin_cases m <;> decide
  have hf (l m n : Fin 3) (hr : d l - b = top - d m - d n) :=
    val_eq hinj ha hY (wt_d l) wt_b (wt_comp (wt_d m)) (wt_d n) (dot_d_b l) hr
  fin_cases i
  · rfl
  · have hh := h 2
    rw [ite_eq_right (hz _),he,add_zero,← hf 1 2 0 (by decide),← hf 0 2 1 (by decide)] at hh
    exact add_right_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)
  · have hh := h 1
    rw [ite_eq_right (hz _),he,add_zero,← hf 2 1 0 (by decide),← hf 0 1 2 (by decide)] at hh
    exact add_right_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)
theorem action_B (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hY : Y ∈ tang (J k a)) {c : k} (hv : Y.mulVec (v k a) = c • v k a) :
    Y.mulVec (B k a) = val a Y (d 0) b • v k a + c • B k a := by
  have h (x : H) (hx : wt x) : val a Y x b =
      val a Y (d 0) b * (if x ∈ Set.range d then 1 else 0) + c * (if x = b then 1 else 0) := by
    by_cases hb : x = b
    · subst x
      rw [ite_eq_right b_not_d,ite_eq_left rfl,mul_zero,zero_add,mul_one]
      exact dv_b hinj ha hY hv
    rw [ite_eq_right hb,mul_zero,add_zero]
    split
    next hn =>
      obtain ⟨i,rfl⟩ := hn
      rw [mul_one]
      exact active_eq hinj ha hY hv i
    next hn =>
      rw [mul_zero]
      by_cases hd : dot x b = 4
      · exact nonactive hinj ha hY hv hx hn hd
      · exact val_zero hinj ha hY hx wt_b hb hd
  funext i
  have hi := (ha _).mp ⟨i,rfl⟩
  have ht := val_w hinj ha Y (a i) wt_b
  rw [h _ hi,idx_a hinj] at ht
  exact ht
theorem plane_result [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {l : Bool} (hY : Y ∈ tang (A k a l)) :
    ∃ c u : k, (l = false → c = 0) ∧ Y.mulVec (v k a) = c • v k a ∧
      Y.mulVec (B k a) = u • v k a + c • B k a ∧ (u = 0 ↔ Y ∈ tang (C k a l)) ∧
      (Y*Y = Y → u = 0) ∧
      ∀ (P : M k) (t : I → k), IsUnit P → Y * P = P * Matrix.diagonal t → u = 0 :=
  full_plane ha hY (fun _ hv => ⟨_,action_B hinj ha (tang_sup.mp hY).1 hv⟩)
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H} {Y : M k}
theorem tang_L {l : Bool} : Y ∈ tang (L k a l) ↔ Y ∈ tang (C k a l) ∧ block a Y := by
  let s := {p : R k | ∃ i j, dot (a i) b ≠ dot (a j) b ∧ p = gen k i j}
  have hs : ∀ p ∈ s, ε p = 0 := by
    rintro _ ⟨i,j,hij,rfl⟩
    have hn : i ≠ j := fun h => hij (by rw [h])
    simp [gen,ε,coord,Matrix.one_apply,hn]
  rw [L,tang_sup,tang_span hs]
  apply and_congr_right
  intro _
  constructor
  · intro h i j hij
    have hd : dot (a i) b ≠ dot (a j) b := by rw [dot_gr,dot_gr];omega
    rw [← df_gen Y i j]
    exact h _ ⟨i,j,hd,rfl⟩
  · rintro h _ ⟨i,j,hd,rfl⟩
    rw [dot_gr,dot_gr] at hd
    rw [df_gen]
    exact h i j (by omega)
theorem gr_sub (x y : H) : gr (x-y) = gr x - gr y := by simp [gr];ring
theorem wt_low {x : H} (hx : wt x) : gr x ≤ 4 := gr_le hx
theorem e_block (k : Type) [Field k] (a : I → H) (h : dot x b = 0) : block a (e k a x) := by
  intro i j hij
  have he : a i ≠ a j + x := by
    intro he
    rw [he,gr_add] at hij
    rw [dot_gr] at h
    omega
  simp [e,E,he]
theorem e_B (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (h : dot x b = 0) : (e k a x).mulVec (B k a) = 0 := by
  change (e k a x).mulVec (w k a b) = _
  rw [e_w hinj ha _ wt_b,e_miss ha wt_b hx (by rw [dot_symm,h];decide)]
theorem to_L {l : Bool} (hJ : Y ∈ tang (J k a)) (hB : Y.mulVec (B k a) = 0)
    (hv : Y.mulVec (v k a) = 0) (hb : block a Y) : Y ∈ tang (L k a l) := by
  rw [tang_L,C,tang_sup,A,tang_sup,tang_held_true,hB]
  refine ⟨⟨⟨hJ,?_⟩,by simp⟩,hb⟩
  cases l
  · exact (tang_held_false _).mpr hv
  · rw [tang_held_true,hv];simp
def secondary (x : H) := wt x ∧ gr x = 2 ∧ x ∉ Set.range d
theorem sec_pair (hx : secondary x) :
    ∃ i j m : Fin 3, i ≠ j ∧ i ≠ m ∧ j ≠ m ∧
      dot x (d i) = 4 ∧ dot x (d j) = 4 ∧ dot x (d m) = 0 := by
  have hb : dot x b = 4 := by rw [dot_gr,hx.2.1];decide
  have hs : dot x (d 0) + dot x (d 1) + dot x (d 2) = 8 := by
    rw [← dot_add',← dot_add',d_sum,dot_add',hb,dot_top,hx.1.2];decide
  have ht (i : Fin 3) : dot x (d i) ≤ 4 := by
    rcases strings hx.1.1 (wt_d i).1 with h|h|h
    · exact (hx.2.2 ⟨i,h.symm⟩).elim
    · rw [h,dot_neg,(wt_d i).1.1];decide
    · omega
  have h0 := ht 0;have h1 := ht 1;have h2 := ht 2
  obtain ⟨i,hi⟩ := d_missing hx.1 hx.2.2 hb
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at hi
  · exact ⟨1,2,0,by decide,by decide,by decide,by omega,by omega,hi⟩
  · exact ⟨0,2,1,by decide,by decide,by decide,by omega,by omega,hi⟩
  · exact ⟨0,1,2,by decide,by decide,by decide,by omega,by omega,hi⟩
end
end ThreeB
