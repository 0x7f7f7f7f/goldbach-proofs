import Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer.Levi

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 35.11(1), pp. 1917–1921. -/

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H}
def ev (k : Type) [Field k] [Algebra k S] (g : M S) := MvPolynomial.eval₂Hom (algebraMap k S) (coord g)
theorem transfer {g : M S} (hg : pt (J k a) g) {f : R k}
    (hf : ∀ z ∈ G k a, MvPolynomial.eval (coord z) f = 0) : ev k g f = 0 := by
  apply hg
  apply Ideal.mem_iInf.mpr
  intro z
  exact RingHom.mem_ker.mpr (hf z z.property)
theorem pass_eq {g : M S} (hg : pt (J k a) g) {f h : R k}
    (hf : ∀ z ∈ G k a, MvPolynomial.eval (coord z) f = MvPolynomial.eval (coord z) h) :
    ev k g f = ev k g h := by
  rw [← sub_eq_zero,← map_sub]
  exact transfer hg (fun z hz => by rw [map_sub,hf _ hz,sub_self])
theorem passMat {g : M S} (hg : pt (J k a) g) {p q : M (R k)}
    (hf : ∀ z ∈ G k a, (MvPolynomial.eval (coord z)).mapMatrix p = (MvPolynomial.eval (coord z)).mapMatrix q) :
    (ev k g).mapMatrix p = (ev k g).mapMatrix q := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply]
  apply pass_eq hg
  intro z hz
  exact congrArg (fun m : M k => m i j) (hf z hz)
theorem J_inv (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M S} (hg : pt (J k a) g) :
    g * rev g = 1 ∧ rev g * g = 1 := by
  have hv : (ev k g).mapMatrix (vars k) = g := vars_eval _
  have h1 := passMat (p := vars k * rev (vars k)) (q := 1) hg (fun z hz =>
    by rw [map_mul,map_rev,vars_k,map_one,(G_inv ha hz).1])
  have h2 := passMat (p := rev (vars k) * vars k) (q := 1) hg (fun z hz =>
    by rw [map_mul,map_rev,vars_k,map_one,(G_inv ha hz).2])
  rw [map_mul,map_rev,hv,map_one] at h1 h2
  exact ⟨h1,h2⟩
theorem J_flip (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) : rev g = flip a g := by
  ext i j
  have h := hg _ (flip_rev hinj ha (i := i) (j := j))
  rw [map_sub,gen,MvPolynomial.eval₂Hom_X',sub_eq_zero] at h
  have hh := congrArg (fun m : M S => m i j) (map_rev (MvPolynomial.eval₂Hom (algebraMap k S) (coord g)) (vars k))
  rw [vars_eval] at hh
  exact hh.symm.trans h
theorem J_rev (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) : pt (J k a) (rev g) := by
  intro f hf
  let p := MvPolynomial.eval₂Hom MvPolynomial.C (coord (rev (vars k))) f
  have h : ev k g p = 0 := by
    apply transfer hg
    intro z hz
    have hc : (MvPolynomial.eval (coord z)).comp MvPolynomial.C = RingHom.id k := by ext;simp
    rw [show p = MvPolynomial.eval₂Hom MvPolynomial.C (coord (rev (vars k))) f by rfl,
      ev_map,hc,map_rev,vars_k]
    exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp hf ⟨_,(G_stable hinj ha hz).1⟩)
  have hc : (ev k g).comp MvPolynomial.C = algebraMap k S := by ext;simp [ev]
  have hv : (ev k g).mapMatrix (vars k) = g := vars_eval _
  unfold p at h
  rw [ev_map,hc,map_rev,hv] at h
  exact h
def reg (a : I → H) (Y : M S) :=
  (∀ i j, i ≠ j → ¬levi (a i - a j) → Y i j = 0) ∧
  (∀ i j p q, i ≠ j → p ≠ q → a i - a j = a p - a q → Y i j = Y p q)
theorem J_reg (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) {Z : M k} (hZ : Z ∈ lie k a) :
    reg a (g * (algebraMap k S).mapMatrix Z * rev g) := by
  have hv : (ev k g).mapMatrix (vars k) = g := vars_eval _
  have hc : (ev k g).comp MvPolynomial.C = algebraMap k S := by ext;simp [ev]
  have hh : (ev k g).mapMatrix (adpol Z) = g * (algebraMap k S).mapMatrix Z * rev g := by
    rw [adpol,map_mul,map_mul,map_rev,hv,← RingHom.comp_apply,RingHom.mapMatrix_comp,hc]
  rw [← hh]
  constructor
  · intro i j hn he
    rw [RingHom.mapMatrix_apply,Matrix.map_apply]
    apply transfer hg
    intro z hz
    have h := lie_zero ((G_stable hinj ha hz).2 _ hZ) hn he
    rw [← adpol_ev,RingHom.mapMatrix_apply,Matrix.map_apply] at h
    exact h
  · intro i j p q hn ho he
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.map_apply]
    apply pass_eq hg
    intro z hz
    have h := lie_same ((G_stable hinj ha hz).2 _ hZ) hn ho he
    rw [← adpol_ev,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.map_apply] at h
    exact h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H} {x y : H}
def W (S : Type) [CommRing S] (a : I → H) (x : H) (i : I) := if a i = x then (1:S) else 0
theorem W_basis (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : wt x) : W S a x = Pi.single (idx a x) 1 := by
  conv => lhs; rw [← idx_eq ha hx]
  funext i
  simp [W,hinj.eq_iff,Pi.single_apply]
theorem mul_W (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : wt x) (g : M S) (i : I) : g.mulVec (W S a x) i = g i (idx a x) := by
  rw [W_basis hinj ha hx]
  simp [mulVec,dotProduct,Pi.single_apply]
theorem W_sum : v S a = W S a (d 0) + W S a (d 1) + W S a (d 2) := by
  funext i
  by_cases h : a i ∈ Set.range d
  · obtain ⟨j,hj⟩ := h
    have hd : a i ∈ Set.range d := ⟨j,hj⟩
    rw [v,ite_eq_left hd]
    simp only [Pi.add_apply,W,← hj]
    fin_cases j <;> norm_num [show d 0 ≠ d 1 by decide,show d 0 ≠ d 2 by decide,
      show d 1 ≠ d 0 by decide,show d 1 ≠ d 2 by decide,show d 2 ≠ d 0 by decide,show d 2 ≠ d 1 by decide]
  · have hn (j : Fin 3) : a i ≠ d j := fun he => h ⟨_,he.symm⟩
    rw [v,ite_eq_right h]
    simp [W,hn]
theorem regB (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M S} (h : reg a Y) {i : I} (hi : gr (a i) < 2) : Y.mulVec (B S a) i = 0 := by
  change Y.mulVec (W S a b) i = _
  rw [mul_W hinj ha wt_b]
  apply h.1
  · intro e;rw [e,idx_eq ha wt_b,gr_b] at hi;omega
  · rw [idx_eq ha wt_b,wt_levi_sub ((ha _).mp ⟨i,rfl⟩) wt_b,dot_gr]
    omega
theorem regv (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M S} (h : reg a Y) : Y.mulVec (v S a) (idx a (top-b)) = 0 := by
  have hz (m : Fin 3) : Y.mulVec (W S a (d m)) (idx a (top-b)) = 0 := by
    rw [mul_W hinj ha (wt_d m)]
    apply h.1
    · intro e
      have he : top-b = d m := by rw [← idx_eq ha (wt_comp wt_b),e,idx_eq ha (wt_d m)]
      fin_cases m <;> revert he <;> decide
    · rw [idx_eq ha (wt_comp wt_b),idx_eq ha (wt_d m),wt_levi_sub (wt_comp wt_b) (wt_d m)]
      fin_cases m <;> decide
  rw [W_sum,mulVec_add,mulVec_add,Pi.add_apply,Pi.add_apply,hz,hz,hz,add_zero,add_zero]
theorem J_rev2 (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hinj : Function.Injective a) {g : M S} (hg : pt (J k a) g) : rev (rev g) = g :=
  left_inv_eq_right_inv (J_inv ha (J_rev hinj ha hg)).2 (J_inv ha hg).2
theorem W_map (k : Type) [Field k] [Algebra k S] (x : H) :
    algebraMap k S ∘ w k a x = W S a x := by
  funext i
  simp [w,W,apply_ite (algebraMap k S)]
theorem A_vinv (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} {l : Bool} (hg : pt (A k a l) g) :
    ∃ c : S, IsUnit c ∧ g.mulVec (v S a) = c • v S a := by
  obtain ⟨hJ,c,_,hc⟩ := (pt_A ha).mp hg
  have h := congrArg (rev g).mulVec hc
  rw [mulVec_mulVec,(J_inv ha hJ).2,one_mulVec,mulVec_smul] at h
  obtain ⟨i,_,hi⟩ := v_coord (S := S) ha
  have he := congrFun h i
  rw [hi,Pi.smul_apply,smul_eq_mul] at he
  exact ⟨c,IsUnit.of_mul_eq_one _ he.symm,hc⟩
theorem orbit_zero (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} {l : Bool} (hg : pt (A k a l) g) {Z : M k} (hZ : Z ∈ lie k a) :
    (rev g).mulVec (algebraMap k S ∘ Z.mulVec (v k a)) (idx a (top-b)) = 0 := by
  have hJ := ((pt_A ha).mp hg).1
  obtain ⟨c,hc,he⟩ := A_vinv hinj ha hg
  have h := regv hinj ha (J_reg hinj ha (J_rev hinj ha hJ) hZ)
  rw [J_rev2 ha hinj hJ,← mulVec_mulVec,← mulVec_mulVec,he,mulVec_smul,mulVec_smul,
    Pi.smul_apply,smul_eq_mul,← v_alg (k := k),map_action] at h
  exact hc.mul_left_cancel (h.trans (mul_zero c).symm)
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H} {x : H}
theorem tor_lie (a : I → H) (i : Fin 7) : tor k a i ∈ lie k a := by
  apply Submodule.add_mem _ (D_lie (rA_levi i))
  rcases rB_levi i with h|h
  · rw [h,show coroot k a 0 = 0 by simp [coroot,dot]]
    exact Submodule.zero_mem _
  · exact D_lie h
theorem tor_v [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (m : Fin 3) : (tor k a ⟨m.val,by omega⟩).mulVec (v k a) = w k a (d m) := by
  have hd (i : Fin 3) : dv a (tor k a ⟨m.val,by omega⟩) (d i) = if m = i then 1 else 0 := by
    simpa [sample,i.isLt,Fin.ext_iff] using tor_sample (k := k) ha ⟨m.val,by omega⟩ ⟨i.val,by omega⟩
  rw [w_sum,mulVec_add,mulVec_add,diag_action hinj ha (tor_off _ _ _) (wt_d 0),
    diag_action hinj ha (tor_off _ _ _) (wt_d 1),diag_action hinj ha (tor_off _ _ _) (wt_d 2),hd,hd,hd]
  fin_cases m <;> simp
theorem sec_other (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : secondary x) {m : Fin 3} (hm : dot x (d m) = 0) :
    levi (top-x-d m) ∧ (e k a (top-x-d m)).mulVec (v k a) = w k a (top-x) := by
  have hc := wt_comp hx.1
  have h (i : Fin 3) : dot (top-x) (d i) = 4 - dot x (d i) := by
    rw [dot_sub,dot_symm top,dot_top,(wt_d i).2];ring
  have hr := (wt_levi_sub hc (wt_d m)).mpr (by rw [h,hm];decide)
  refine ⟨hr,?_⟩
  have he (j : Fin 3) : w k a (d j+(top-x-d m)) = if j=m then w k a (top-x) else 0 := by
    split
    next h => rw [h,add_sub_cancel]
    next hn =>
      apply e_miss ha (wt_d j) hr
      rw [dot_sub',d_orth hn,dot_symm (d j),h]
      obtain ⟨i,l,n,hil,hin,hln,hi,hl,hh⟩ := sec_pair hx
      rcases fin3 hil hin hln j with rfl|rfl|rfl <;> omega
  rw [w_sum,mulVec_add,mulVec_add,e_w hinj ha _ (wt_d 0),e_w hinj ha _ (wt_d 1),
    e_w hinj ha _ (wt_d 2),he,he,he]
  fin_cases m <;> simp
theorem orbit_point [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : wt x) (hn : x ≠ top-b) (hd : top-x ∉ Set.range d) :
    ∃ Z ∈ lie k a, Z.mulVec (v k a) = w k a x := by
  rcases wt_cases hx with e|e|⟨i,e⟩|⟨i,e⟩
  · subst x
    refine ⟨_,e_lie (q_valid 0).1,?_⟩
    have h := qv (k := k) hinj ha 0
    rw [ite_eq_left (show b-q 0 ∈ Set.range d from ⟨1,by decide⟩)] at h
    exact h
  · exact (hn (by rw [← e,sub_sub_cancel])).elim
  · by_cases h : x ∈ Set.range d
    · obtain ⟨m,rfl⟩ := h
      exact ⟨_,tor_lie _ _,tor_v hinj ha m⟩
    have hs : secondary x := ⟨hx,by rw [e,gr_sub,gr_b,gr_q];decide,h⟩
    obtain ⟨j,_,_,_,_,_,hj,_,_⟩ := sec_pair hs
    exact ⟨_,e_lie (lift_sec hs hj).1,sec_act hinj ha hs hj⟩
  · have hs : secondary (top-x) := ⟨wt_comp hx,by rw [e,gr_sub,gr_b,gr_q];decide,hd⟩
    obtain ⟨_,_,m,_,_,_,_,_,hm⟩ := sec_pair hs
    obtain ⟨hr,h⟩ := sec_other (k := k) hinj ha hs hm
    rw [sub_sub_cancel] at h hr
    exact ⟨_,e_lie hr,h⟩
theorem flip_W (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hx : wt x) :
    (rev g).mulVec (W S a x) (idx a (top-b)) = g.mulVec (B S a) (idx a (top-x)) := by
  change _ = g.mulVec (W S a b) _
  rw [mul_W hinj ha hx,mul_W hinj ha wt_b,J_flip hinj ha hg,flip,Matrix.of_apply]
  have he (y : H) (hy : wt y) : comp a (idx a y) = idx a (top-y) := by
    apply hinj
    rw [a_comp ha,idx_eq ha hy,idx_eq ha (wt_comp hy)]
  rw [he _ hx,he _ (wt_comp wt_b),sub_sub_cancel]
theorem gB_zero [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} {l : Bool} (hg : pt (A k a l) g) (hx : wt x) (hb : x ≠ b) (hd : x ∉ Set.range d) :
    g.mulVec (B S a) (idx a x) = 0 := by
  obtain ⟨Z,hZ,he⟩ := orbit_point (k := k) hinj ha (wt_comp hx) (fun h => hb (sub_right_inj.mp h))
    (by rw [sub_sub_cancel];exact hd)
  have h := orbit_zero hinj ha hg hZ
  rw [he,W_map,flip_W hinj ha ((pt_A ha).mp hg).1 (wt_comp hx),sub_sub_cancel] at h
  exact h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H}
theorem r_act (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (j : Fin 3) (hj : 0 ≠ j) :
    levi (r 0 j) ∧ (e k a (r 0 j)).mulVec (v k a) = w k a (top-d 0) + w k a (top-d j) := by
  unfold r
  rw [w_sum,mulVec_add,mulVec_add,e_w hinj ha _ (wt_d 0),e_w hinj ha _ (wt_d 1),e_w hinj ha _ (wt_d 2)]
  fin_cases j <;> simp only [Fin.reduceFinMk,Fin.zero_eta]
  · contradiction
  · refine ⟨by unfold levi rt dot;decide,?_⟩
    rw [w_zero ha (x := d 2 + (top-d 0-d 1)) (by unfold wt rt dot;decide),add_zero,
      show d 0 + (top-d 0-d 1) = top-d 1 by abel,show d 1 + (top-d 0-d 1) = top-d 0 by abel,add_comm]
  · refine ⟨by unfold levi rt dot;decide,?_⟩
    rw [w_zero ha (x := d 1 + (top-d 0-d 2)) (by unfold wt rt dot;decide),add_zero,
      show d 0 + (top-d 0-d 2) = top-d 2 by abel,show d 2 + (top-d 0-d 2) = top-d 0 by abel,add_comm]
theorem gB_eq (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} {l : Bool} (hg : pt (A k a l) g) (i : Fin 3) :
    g.mulVec (B S a) (idx a (d i)) = g.mulVec (B S a) (idx a (d 0)) := by
  by_cases hi : 0 = i
  · subst i;rfl
  obtain ⟨hr,he⟩ := r_act (k := k) hinj ha i hi
  have h := orbit_zero hinj ha hg (e_lie hr)
  have hh := ((pt_A ha).mp hg).1
  have hadd (x y : I → k) : algebraMap k S ∘ (x+y) = (algebraMap k S ∘ x) + (algebraMap k S ∘ y) := by
    funext j;simp
  rw [he,hadd,W_map,W_map,mulVec_add,Pi.add_apply,flip_W hinj ha hh (wt_comp (wt_d 0)),
    flip_W hinj ha hh (wt_comp (wt_d i)),sub_sub_cancel,sub_sub_cancel] at h
  exact add_left_cancel (h.trans (twice (k := k) _).symm)
theorem stable [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} {l : Bool} (hg : pt (A k a l) g) :
    ∃ t c : S, g.mulVec (B S a) = c • B S a + t • v S a := by
  refine ⟨g.mulVec (B S a) (idx a (d 0)),g.mulVec (B S a) (idx a b),?_⟩
  funext i
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have hb : B S a i = if a i = b then 1 else 0 := rfl
  have hv : v S a i = if a i ∈ Set.range d then 1 else 0 := rfl
  rw [hb,hv]
  have ht := (ha _).mp ⟨i,rfl⟩
  by_cases h : a i = b
  · rw [h,ite_eq_left rfl,ite_eq_right b_not_d,mul_one,mul_zero,add_zero,← h,idx_a hinj]
  rw [ite_eq_right h,mul_zero,zero_add]
  split
  next hd =>
    obtain ⟨m,hm⟩ := hd
    rw [mul_one,← gB_eq hinj ha hg m,hm,idx_a hinj]
  next hd =>
    rw [mul_zero]
    simpa only [idx_a hinj] using gB_zero hinj ha hg ht h hd
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H} {x : H}
def sympl (a : I → H) (x y : I → S) := ∑ i, x i * y (comp a i)
theorem sympl_move (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (g : M S) (u v : I → S) : sympl a (g.mulVec u) v = sympl a u ((flip a g).mulVec v) := by
  simp only [sympl,mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,flip,Matrix.of_apply,comp2 hinj ha _]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (comp2 hinj ha).toPerm
  intro j
  change g j i * u i * v (comp a j) = u i * (g (comp a (comp a j)) i * v (comp a j))
  rw [comp2 hinj ha j]
  ring
theorem sympl_inv (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (u v : I → S) :
    sympl a (g.mulVec u) (g.mulVec v) = sympl a u v := by
  rw [sympl_move hinj ha,← J_flip hinj ha hg,mulVec_mulVec,(J_inv ha hg).2,one_mulVec]
theorem cone (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) {Y Z : M k} (hY : Y ∈ lie k a) (hZ : Z ∈ lie k a) :
    sympl a (((algebraMap k S).mapMatrix Y).mulVec (g.mulVec (B S a)))
      (((algebraMap k S).mapMatrix Z).mulVec (g.mulVec (B S a))) = 0 := by
  have hr := J_rev hinj ha hg
  rw [← sympl_inv hinj ha hr,mulVec_mulVec,mulVec_mulVec,mulVec_mulVec,mulVec_mulVec]
  have h (Z : M k) (hz : Z ∈ lie k a) := J_reg hinj ha hr hz
  simp only [J_rev2 ha hinj hg] at h
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : gr (a i) < 2
  · exact mul_eq_zero_of_left (regB hinj ha (h _ hY) hi) _
  · have hh : gr (a (comp a i)) < 2 := by
      rw [a_comp ha,gr_sub,show gr top = 2 by decide]
      omega
    exact mul_eq_zero_of_right _ (regB hinj ha (h _ hZ) hh)
theorem sympl_W (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : wt x) (u : I → S) : sympl a (W S a x) u = u (idx a (top-x)) := by
  rw [sympl,W_basis hinj ha hx,Finset.sum_eq_single (idx a x)]
  · have he : comp a (idx a x) = idx a (top-x) := by
      apply hinj;rw [a_comp ha,idx_eq ha hx,idx_eq ha (wt_comp hx)]
    simp [he]
  · intro i _ hi;simp [Pi.single_apply,hi]
  · simp
theorem sympl_smul (a : I → H) (s : S) (u v : I → S) :
    sympl a (s • u) v = s * sympl a u v := by
  simp [sympl,Finset.mul_sum,mul_assoc]
theorem sympl_add (a : I → H) (u v w : I → S) :
    sympl a (u+v) w = sympl a u w + sympl a v w := by
  simp [sympl,add_mul,Finset.sum_add_distrib]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [Infinite k] [CommRing S] [Algebra k S] {a : I → H} {g : M S}
theorem sq_zero (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hg : pt (J k a) g) {c t : S} (he : g.mulVec (B S a) = c • B S a + t • v S a) :
    t^2 = 0 := by
  obtain ⟨hr,hrv⟩ := r_act (k := k) hinj ha 1 (by decide)
  have hrB : (e k a (r 0 1)).mulVec (B k a) = w k a (d 2) := by
    change (e k a (r 0 1)).mulVec (w k a b) = _
    rw [e_w hinj ha _ wt_b,show b + r 0 1 = d 2 by decide]
  have htv : (tor k a 0).mulVec (v k a) = w k a (d 0) := tor_v hinj ha 0
  have htB : (tor k a 0).mulVec (B k a) = dv a (tor k a 0) b • B k a :=
    diag_action hinj ha (tor_off _ _ _) wt_b
  have hc := cone hinj ha hg (tor_lie a 0) (e_lie hr)
  have hadd (x y : I → k) : algebraMap k S ∘ (x+y) = (algebraMap k S ∘ x) + (algebraMap k S ∘ y) := by
    funext j;simp
  have hsm (s : k) : algebraMap k S ∘ (s • B k a) = algebraMap k S s • W S a b := by
    rw [← W_map k];funext j;simp [B,w,apply_ite (algebraMap k S)]
  rw [he,← B_alg (k := k),← v_alg (k := k),mulVec_add,mulVec_add,
    mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,map_action,map_action,map_action,map_action,
    htv,htB,hrB,hrv,hadd,hsm,W_map,W_map,W_map,W_map,
    sympl_add,sympl_smul,sympl_smul,sympl_smul,sympl_W hinj ha wt_b,sympl_W hinj ha (wt_d 0)] at hc
  simp only [Pi.add_apply,Pi.smul_apply,W,idx_eq ha (wt_comp wt_b),idx_eq ha (wt_comp (wt_d 0)),
    ite_eq_right (show top-b ≠ d 2 by decide),ite_eq_right (show top-b ≠ top-d 0 by decide),
    ite_eq_right (show top-b ≠ top-d 1 by decide),ite_eq_right (show top-d 0 ≠ d 2 by decide),
    ite_eq_right (show top-d 0 ≠ top-d 1 by decide),ite_true,smul_eq_mul,mul_zero,mul_one, add_zero,zero_add] at hc
  rw [pow_two]
  exact hc
theorem plane_unit (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hg : pt (J k a) g) {c t : S} (he : g.mulVec (B S a) = c • B S a + t • v S a)
    (ht : t^2 = 0) : IsUnit c := by
  have h := congrArg (rev g).mulVec he
  rw [mulVec_mulVec,(J_inv ha hg).2,one_mulVec,mulVec_add,mulVec_smul,mulVec_smul] at h
  obtain ⟨i,hb,_⟩ := B_coord (S := S) ha
  have hh := congrFun h i
  rw [hb,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  let x := (rev g).mulVec (B S a) i
  let y := (rev g).mulVec (v S a) i
  change 1 = c*x + t*y at hh
  apply IsUnit.of_mul_eq_one (x*(1+t*y))
  calc
    _ = (1-t*y)*(1+t*y) := by rw [← mul_assoc,show c*x = 1-t*y from eq_sub_of_add_eq hh.symm]
    _ = 1-t^2*y^2 := by ring
    _ = 1 := by rw [ht,zero_mul,sub_zero]
theorem layer_two (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (g : M S) : pt (A k a l) g ↔
    ∃! p : S × M S, p.1^2 = 0 ∧ pt (C k a l) p.2 ∧ n a p.1 * p.2 = g := by
  rw [split_n hinj ha]
  refine ⟨fun hg => ⟨hg,?_⟩,fun h => h.1⟩
  obtain ⟨t,c,he⟩ := stable hinj ha hg
  have hJ := ((pt_A ha).mp hg).1
  have ht := sq_zero hinj ha hJ he
  obtain ⟨u,rfl⟩ := plane_unit ha hJ he ht
  refine ⟨u.inv*t,u.val,by rw [mul_pow,ht,mul_zero],?_⟩
  rw [he,smul_add,smul_smul,← mul_assoc,u.val_inv,one_mul]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H}
def fix (a : I → H) (g : M S) := ∃ c : S, IsUnit c ∧ g.mulVec (B S a) = c • B S a
def high (a : I → H) (g : M S) := ∀ i j, 2 ≤ gr (a j) → gr (a i) ≠ gr (a j) → g i j = 0
theorem fixC (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M S} {l : Bool}
    (hg : pt (C k a l) g) : fix a g := by
  obtain ⟨hA,c,hc⟩ := (pt_C ha).mp hg
  have h := congrArg (rev g).mulVec hc
  rw [mulVec_mulVec,(J_inv ha ((pt_A ha).mp hA).1).2,one_mulVec,mulVec_smul] at h
  obtain ⟨i,hb,_⟩ := B_coord (S := S) ha
  have he := congrFun h i
  rw [hb,Pi.smul_apply,smul_eq_mul] at he
  exact ⟨c,IsUnit.of_mul_eq_one _ he.symm,hc⟩
theorem fix_rev (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M S}
    (hg : pt (J k a) g) (hf : fix a g) : fix a (rev g) := by
  obtain ⟨c,⟨u,rfl⟩,hc⟩ := hf
  have h := congrArg (rev g).mulVec hc
  rw [mulVec_mulVec,(J_inv ha hg).2,one_mulVec,mulVec_smul] at h
  refine ⟨u.inv,Units.isUnit u⁻¹,?_⟩
  have he := congrArg (u.inv • ·) h
  rw [smul_smul,u.inv_val,one_smul] at he
  exact he.symm
theorem fix_entry (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hf : fix a g) {i j : I} (hj : gr (a j) = 4) (hi : gr (a i) ≠ 4) : g i j = 0 := by
  obtain ⟨c,_,hc⟩ := hf
  have ht := congrFun hc i
  change g.mulVec (W S a b) i = c • B S a i at ht
  have h : a i ≠ b := fun he => hi (by rw [he,gr_b])
  have he : idx a b = j := by rw [← gr_top ((ha _).mp ⟨j,rfl⟩) hj,idx_a hinj]
  rw [mul_W hinj ha wt_b,he,B,ite_eq_right h,smul_zero] at ht
  exact ht
theorem high_le (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) {i j : I}
    (hj : gr (a j) = 2) (hi : gr (a i) < 2) : g i j = 0 := by
  obtain ⟨m,hm⟩ := q_gr ((ha _).mp ⟨j,rfl⟩) hj
  obtain ⟨c,hc,he⟩ := fix_rev ha hg hf
  have hr := levi_neg (q_valid m).1
  have hu : (e k a (-q m)).mulVec (B k a) = w k a (a j) := by
    change (e k a (-q m)).mulVec (w k a b) = _
    rw [e_w hinj ha _ wt_b,hm,sub_eq_add_neg]
  have ht := regB hinj ha (J_reg hinj ha hg (e_lie hr)) hi
  rw [← mulVec_mulVec,← mulVec_mulVec,he,mulVec_smul,mulVec_smul,Pi.smul_apply,smul_eq_mul,
    ← B_alg (k := k),map_action,hu,W_map,mul_W hinj ha ((ha _).mp ⟨j,rfl⟩),idx_a hinj] at ht
  exact hc.mul_left_cancel (ht.trans (mul_zero _).symm)
theorem gr_compl (ha : ∀ x, x ∈ Set.range a ↔ wt x) (i : I) :
    gr (a (comp a i)) = 2 - gr (a i) := by rw [a_comp ha,gr_sub,show gr top = 2 by decide]
theorem triangular (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) {i j : I}
    (h : gr (a i) < gr (a j)) : g i j = 0 := by
  have hi := wt_gr ((ha _).mp ⟨i,rfl⟩)
  have hj := wt_gr ((ha _).mp ⟨j,rfl⟩)
  by_cases h4 : gr (a j) = 4
  · exact fix_entry hinj ha hf h4 (by omega)
  by_cases h2 : gr (a j) = 2
  · exact high_le hinj ha hg hf h2 (by omega)
  have hh := fix_entry hinj ha (fix_rev ha hg hf) (i := comp a j) (j := comp a i)
    (by rw [gr_compl ha];omega) (by rw [gr_compl ha];omega)
  rw [J_flip hinj ha hg,flip,Matrix.of_apply,comp2 hinj ha i,comp2 hinj ha j] at hh
  exact hh
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [Infinite k] [CommRing S] [Algebra k S] {a : I → H}
theorem high_of_row (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g)
    (hr : ∀ j, gr (a j) = 2 → g (idx a b) j = 0) : high a g := by
  intro i j hj he
  have ht := wt_gr ((ha _).mp ⟨j,rfl⟩)
  by_cases h : gr (a j) = 4
  · exact fix_entry hinj ha hf h (by omega)
  have hu := wt_gr ((ha _).mp ⟨i,rfl⟩)
  by_cases h' : gr (a i) = 4
  · have h0 := hr j (by omega)
    rw [← gr_top ((ha _).mp ⟨i,rfl⟩) h',idx_a hinj] at h0
    exact h0
  · exact triangular hinj ha hg hf (by omega)
theorem high_mul {g h : M S} (hg : high a g) (hh : high a h) : high a (g*h) := by
  intro i j hj he
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : gr (a l) = gr (a j)
  · rw [hg i l (by omega) (by omega),zero_mul]
  · rw [hh l j hj hl,mul_zero]
theorem high_rev (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g) : high a (rev g) := by
  have hr := J_rev hinj ha hg
  have hf' := fix_rev ha hg hf
  apply high_of_row hinj ha hr hf'
  intro j hj
  obtain ⟨c,hc,he⟩ := hf
  have hb : gr (a (idx a b)) = 4 := by rw [idx_eq ha wt_b,gr_b]
  have hn : idx a b ≠ j := by intro e;rw [e] at hb;omega
  have h := congrArg (fun Y : M S => Y (idx a b) j) (J_inv ha hg).1
  change (g * rev g) (idx a b) j = (1:M S) (idx a b) j at h
  rw [Matrix.mul_apply,Matrix.one_apply,ite_eq_right hn,Finset.sum_eq_single (idx a b)] at h
  · have hc' := congrFun he (idx a b)
    change g.mulVec (W S a b) _ = _ at hc'
    rw [mul_W hinj ha wt_b,Pi.smul_apply,B,idx_eq ha wt_b,ite_eq_left rfl,smul_eq_mul,mul_one] at hc'
    rw [hc'] at h
    exact hc.mul_left_cancel (h.trans (mul_zero _).symm)
  · intro m _ hm
    by_cases h2 : 2 ≤ gr (a m)
    · have hn' : gr (a m) ≠ 4 := by
        intro h
        apply hm
        apply hinj
        rw [idx_eq ha wt_b,gr_top ((ha _).mp ⟨m,rfl⟩) h]
      rw [hh _ _ h2 (by omega),zero_mul]
    · rw [triangular hinj ha hr hf' (i := m) (j := j) (by omega),mul_zero]
  · simp
theorem normalize (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) : ∃ t : Fin 27 → S, high a (un a t * g) := by
  obtain ⟨c,hc,he⟩ := hf
  let t := fun m => c * rev g (idx a b) (idx a (b-q m))
  have hf' : fix a g := ⟨c,hc,he⟩
  have hrev := J_rev hinj ha hg
  have hf'' := fix_rev ha hg hf'
  have hB : fix a (un a t * g) := by
    exact ⟨c,hc,by rw [← mulVec_mulVec,he,mulVec_smul,un_B ha]⟩
  have hrow (m : I) (hm : 2 ≤ gr (a m)) : un a t (idx a b) m = c * rev g (idx a b) m := by
    have hwt := (ha _).mp ⟨m,rfl⟩
    have hgr := wt_gr hwt
    by_cases h : gr (a m) = 4
    · have h' := gr_top hwt h
      have hi : m = idx a b := by rw [← h',idx_a hinj]
      have hv := congrArg (rev g).mulVec he
      rw [mulVec_mulVec,(J_inv ha hg).2,one_mulVec,mulVec_smul] at hv
      have hh := congrFun hv (idx a b)
      change B S a _ = c • (rev g).mulVec (W S a b) _ at hh
      rw [mul_W hinj ha wt_b,B,idx_eq ha wt_b,ite_eq_left rfl] at hh
      rw [hi,un_low t _ _ le_rfl,Matrix.one_apply,ite_eq_left rfl]
      exact hh
    obtain ⟨n,hn⟩ := q_gr hwt (by omega)
    rw [extract t n _ _ (idx_eq ha wt_b) hn]
    unfold t
    rw [← hn,idx_a hinj]
  refine ⟨t,high_of_row hinj ha (un_translate hg t) hB ?_⟩
  intro j hj
  have hn : idx a b ≠ j := by
    intro h
    have h' := idx_eq ha wt_b
    rw [h] at h'
    rw [h',gr_b] at hj
    contradiction
  calc
    _ = c * (rev g * g) (idx a b) j := by
      rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : 2 ≤ gr (a m)
      · rw [hrow m h,mul_assoc]
      · rw [triangular hinj ha hg hf' (i := m) (j := j) (by omega),mul_zero,mul_zero,mul_zero]
    _ = 0 := by rw [(J_inv ha hg).2,Matrix.one_apply,ite_eq_right hn,mul_zero]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [Infinite k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H}
theorem reg_high (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hr : reg a g) (hh : high a g) : block a g := by
  intro i j he
  have hn : i ≠ j := fun e => he (by rw [e])
  by_cases h : levi (a i-a j)
  · have wt' := (ha _).mp ⟨j,rfl⟩
    rcases wt_string wt_b h with hp|hz|hm
    · have hw := (wt_sub wt_b h).mpr hp
      obtain ⟨p,hp'⟩ := (ha _).mpr wt_b
      obtain ⟨q,hq⟩ := (ha _).mpr hw
      have h1 : gr (a p) = 4 := by rw [hp',gr_b]
      have h2 : gr (a q) = 2 := by
        rw [hq,gr_sub,gr_b]
        rw [dot_symm,dot_gr] at hp;omega
      have hpq : p ≠ q := by intro e;subst q;omega
      rw [hr.2 _ _ p q hn hpq (by rw [hp',hq,sub_sub_cancel])]
      exact hh _ _ h2.ge (by omega)
    · rw [dot_symm,dot_gr,gr_sub] at hz;omega
    · have hw := (wt_add wt_b h).mpr hm
      obtain ⟨p,hp'⟩ := (ha _).mpr hw
      obtain ⟨q,hq⟩ := (ha _).mpr wt_b
      have h1 : gr (a p) = 2 := by
        rw [hp',gr_add,gr_b]
        rw [dot_symm,dot_gr] at hm;omega
      have h2 : gr (a q) = 4 := by rw [hq,gr_b]
      have hpq : p ≠ q := by intro e;subst q;omega
      rw [hr.2 _ _ p q hn hpq (by rw [hp',hq,add_sub_cancel_left])]
      exact hh _ _ (by omega) (by omega)
  · exact hr.1 i j hn h
def Pr (S : Type) [CommRing S] (a : I → H) : M S :=
  diagonal fun i => if gr (a i) = 2 then 1 else 0
def conjPr (a : I → H) (g : M S) := rev g * Pr S a * g
theorem pr_comm {Z : M S} (hb : block a Z) : Pr S a * Z = Z * Pr S a := by
  ext i j
  rw [Pr,diagonal_mul,mul_diagonal]
  by_cases h : gr (a i) = gr (a j)
  · rw [h,mul_comm]
  · rw [hb _ _ h,mul_zero,zero_mul]
theorem commute_pr (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g)
    {Z : M k} (hz : Z ∈ lie k a) (hb : block a Z) :
    conjPr a g * (algebraMap k S).mapMatrix Z = (algebraMap k S).mapMatrix Z * conjPr a g := by
  let W := (algebraMap k S).mapMatrix Z
  have hw : high a W := by
    intro i j _ he
    simp [W,hb i j he]
  have h := pr_comm (reg_high hinj ha (J_reg hinj ha hg hz)
    (high_mul (high_mul hh hw) (high_rev hinj ha hg hf hh)))
  have h' := congrArg (fun m : M S => rev g * m * g) h
  simp only [mul_assoc,(J_inv ha hg).2,mul_one] at h'
  rw [← mul_assoc (rev g) g,(J_inv ha hg).2,one_mul] at h'
  simpa only [conjPr,mul_assoc] using h'
theorem pr_diag (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g)
    {i j : I} (hi : gr (a i) = 2) (hj : gr (a j) < 2) (hne : a i+a j ≠ top) :
    conjPr a g i j = 0 := by
  have hw (m : I) : wt (a m) := (ha _).mp ⟨m,rfl⟩
  have hn : a i-a j ≠ 0 := sub_ne_zero.mpr (fun he => by rw [he] at hi;omega)
  have he : (a i-a j) 6 + (a i-a j) 7 = 0 := by
    simp only [Pi.sub_apply];have hh1 := (hw i).2;have hh2 := (hw j).2;omega
  obtain ⟨r,hr,hz⟩ := detect (k := k) he (pair_low (hw i) (hw j) hne) hn
    (lat_sub (rt_lat (hw i).1) (rt_lat (hw j).1))
  have h := commute_pr hinj ha hg hf hh (D_lie hr) (by
    intro m n h
    exact diagonal_apply_ne _ (fun e => h (by rw [e])))
  have hm : (algebraMap k S).mapMatrix (coroot k a r) =
      diagonal (fun i => algebraMap k S (coeffr k (a i) r)) := by
    ext u v
    by_cases h : u=v
    · subst u;simp [coroot,coeffr]
    · simp [coroot,diagonal_apply_ne _ h]
  rw [hm] at h
  have heq := congrArg (fun m : M S => m i j) h
  simp only [mul_diagonal,diagonal_mul] at heq
  have hu := (isUnit_iff_ne_zero.mpr hz).map (algebraMap k S)
  apply hu.mul_left_cancel
  rw [mul_zero,← coeffr_sub (hw i) (hw j) hr,map_add,add_mul,← heq,mul_comm (conjPr a g i j),twice (k := k)]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [Infinite k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H}
theorem step2 {x : H} (hx : wt x) (hh : gr x = 2) : ∃ r, levi r ∧ dot r b = 0 ∧ dot x r = -4 := by
  by_cases h : x ∈ Set.range d
  · obtain ⟨i,rfl⟩ := h
    have ht : ∃ n, dot (sec n) (d i) = 4 := by fin_cases i <;> decide
    obtain ⟨n,hn⟩ := ht
    obtain ⟨hr,hb,_⟩ := lift_sec (sec_valid n).1 hn
    exact ⟨_,hr,hb,by rw [dot_sub',dot_symm (d i),hn,(wt_d i).1.1];decide⟩
  have hs : secondary x := ⟨hx,hh,h⟩
  obtain ⟨i,_,_,_,_,_,hi,_,_⟩ := sec_pair hs
  obtain ⟨hr,hb,_⟩ := lift_sec hs hi
  exact ⟨_,levi_neg hr,by rw [dot_neg,hb,neg_zero],by rw [dot_neg',dot_sub',hx.1.1,hi];decide⟩
theorem pr_comp (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g)
    {i j : I} (hi : gr (a i) = 2) (he : a i+a j = top) : conjPr a g i j = 0 := by
  have hi' := (ha _).mp ⟨i,rfl⟩
  have hj' := (ha _).mp ⟨j,rfl⟩
  obtain ⟨r,hr,hb,hd⟩ := step2 hi' hi
  obtain ⟨m,hm⟩ := (ha _).mpr ((wt_add hi' hr).mpr hd)
  have hz := (step_comp hi' hj' he hr hd).1
  have h := commute_pr hinj ha hg hf hh (e_lie hr) (e_block _ _ hb)
  have heq := congrArg (fun Y : M S => Y m j) h
  let Z := (algebraMap k S).mapMatrix (e k a r)
  change (conjPr a g * Z) m j = (Z * conjPr a g) m j at heq
  have h0 : (conjPr a g * Z) m j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    have hn : a l ≠ a j + r := fun e => hz ((ha _).mp ⟨l,e⟩)
    simp [Z,e,E,hn]
  rw [h0,Matrix.mul_apply,Finset.sum_eq_single i] at heq
  · simpa [Z,e,E,hm] using heq.symm
  · intro l _ hn;simp [Z,e,E,hm,hinj.ne (Ne.symm hn)]
  · simp
theorem pr_eq (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g) :
    conjPr a g = Pr S a := by
  ext i j
  by_cases hj : gr (a j) = 2
  · have h : conjPr a g i j = (rev g * g) i j := by
      rw [conjPr,Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro m _
      rw [Pr,Matrix.mul_diagonal]
      split
      next => rw [mul_one]
      next he => rw [hh _ _ hj.ge (by omega),mul_zero,mul_zero]
    rw [h,(J_inv ha hg).2,Pr]
    by_cases hij : i=j
    · subst i;simp [hj]
    · simp [diagonal_apply_ne _ hij,hij]
  have h0 : Pr S a i j = 0 := by
    by_cases hij : i=j
    · subst i;simp [Pr,hj]
    · exact diagonal_apply_ne _ hij
  rw [h0]
  by_cases hi : gr (a i) = 2
  · by_cases hu : gr (a j) < 2
    · by_cases he : a i + a j = top
      · exact pr_comp hinj ha hg hf hh hi he
      · exact pr_diag hinj ha hg hf hh hi hu he
    have hp : high a (Pr S a) := by
      intro u v _ he
      exact diagonal_apply_ne _ (fun h => he (by rw [h]))
    exact high_mul (high_mul (high_rev hinj ha hg hf hh) hp) hh _ _ (by omega) (by omega)
  · rw [conjPr,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    rw [Pr,mul_diagonal]
    split
    next h => rw [high_rev hinj ha hg hf hh i m (by omega) (by omega),zero_mul,zero_mul]
    next => rw [mul_zero,zero_mul]
theorem middle (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g)
    {i j : I} (hi : gr (a i) = 2) (hj : gr (a j) ≠ 2) : g i j = 0 := by
  have h := congrArg (g * ·) (pr_eq hinj ha hg hf hh)
  rw [conjPr,← mul_assoc,← mul_assoc,(J_inv ha hg).1,one_mul] at h
  have he := congrArg (fun Y : M S => Y i j) h
  simp only [Pr,mul_diagonal,diagonal_mul,ite_eq_left hi,ite_eq_right hj,one_mul,mul_zero] at he
  exact he
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [Infinite k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H}
theorem extreme (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g)
    {i j : I} (hi : gr (a i) = 4) (hj : gr (a j) = -2) : g i j = 0 := by
  have hi' := gr_top ((ha _).mp ⟨i,rfl⟩) hi
  obtain ⟨m,hm⟩ := (ha _).mpr (wt_bq 0)
  have hm' : gr (a m) = 2 := by rw [hm,gr_sub,gr_b,gr_q];decide
  have h1 : a m = a i + -q 0 := by rw [hi',hm,sub_eq_add_neg]
  let Z := (algebraMap k S).mapMatrix (e k a (-q 0))
  let T := rev g * Z * g
  have hT : reg a T := by
    have h := J_reg hinj ha (J_rev hinj ha hg) (e_lie (levi_neg (q_valid 0).1))
    rw [J_rev2 ha hinj hg] at h
    exact h
  have he : g * T = Z * g := by rw [show T = rev g * Z * g from rfl,← mul_assoc,← mul_assoc,(J_inv ha hg).1,one_mul]
  have hz : (g * T) m j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : gr (a l) = 2
    · have hl' : l ≠ j := by intro h;subst l;omega
      have hne : ¬levi (a l-a j) := by
        intro h
        have hd := wt_string wt_b h
        rw [dot_symm,dot_gr,gr_sub] at hd
        omega
      rw [hT.1 _ _ hl' hne,mul_zero]
    · rw [middle hinj ha hg hf hh hm' hl,zero_mul]
  rw [he,Matrix.mul_apply,Finset.sum_eq_single i] at hz
  · simpa [Z,e,E,h1] using hz
  · intro l _ hl;simp [Z,e,E,h1,hinj.ne (Ne.symm hl)]
  · simp
theorem high_block (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) (hf : fix a g) (hh : high a g) : block a g := by
  intro i j he
  have ht := wt_gr ((ha _).mp ⟨i,rfl⟩)
  have hu := wt_gr ((ha _).mp ⟨j,rfl⟩)
  by_cases hj : 2 ≤ gr (a j)
  · exact hh _ _ hj he
  by_cases hi : gr (a i) = 2
  · exact middle hinj ha hg hf hh hi (by omega)
  by_cases h0 : gr (a j) = 0
  · have h := middle hinj ha (J_rev hinj ha hg) (fix_rev ha hg hf) (high_rev hinj ha hg hf hh)
      (i := comp a j) (j := comp a i) (by rw [gr_compl ha];omega) (by rw [gr_compl ha];omega)
    rw [J_flip hinj ha hg,flip,Matrix.of_apply,comp2 hinj ha i,comp2 hinj ha j] at h
    exact h
  by_cases hu' : gr (a i) = 0
  · have h := high_rev hinj ha hg hf hh (comp a j) (comp a i)
      (by rw [gr_compl ha];omega) (by rw [gr_compl ha,gr_compl ha];omega)
    rw [J_flip hinj ha hg,flip,Matrix.of_apply,comp2 hinj ha i,comp2 hinj ha j] at h
    exact h
  exact extreme hinj ha hg hf hh (by omega) (by omega)
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CharP k 2] [Infinite k] [CommRing S] {a : I → H}
theorem q_comm (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (i j : Fin 27) :
    Commute (e k a (q i)) (e k a (q j)) := by
  have hn : q i ≠ -q j := by
    intro h
    have he := (q_valid i).2
    rw [h,dot_neg,(q_valid j).2] at he
    contradiction
  have hd : dot (q i) (q j) ≠ -4 := by
    intro h
    have he := wt_string wt_b ((levi_add (q_valid i).1 (q_valid j).1).mpr h)
    rw [dot_symm,dot_add,(q_valid i).2,(q_valid j).2] at he
    omega
  have ht := root_pair (k := k) hinj ha (q_valid i).1 (q_valid j).1 hn
  rw [ite_eq_right hd] at ht
  exact add_right_cancel (ht.trans (mat2 _).symm)
theorem un_sq [Algebra k S] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (t : Fin 27 → S) : un a t * un a t = 1 := by
  let F := fun i => X a (q i) (t i)
  have hf (i j : Fin 27) : Commute (F i) (F j) := by
    unfold F
    rw [mapN (k := k),mapN (k := k)]
    exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
      ((((q_comm (k := k) hinj ha i j).map (algebraMap k S).mapMatrix).smul_left _).smul_right _))
  have hs (i : Fin 27) : F i * F i = 1 := by
    have h : E a (q i) (t i) + E a (q i) (t i) = 0 := by
      ext p m;exact twice (k := k) _
    unfold F
    rw [X,add_mul,one_mul,mul_add,mul_one,E_sq ha (q_valid i).1,add_zero,add_assoc,h,add_zero]
  unfold un
  rw [List.ofFn_eq_map]
  generalize List.finRange 27 = l
  change (l.map F).prod * (l.map F).prod = 1
  induction l with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (l.map F).prod (F i) := by
      apply Commute.list_prod_left
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact hf _ _
    rw [List.map_cons,List.prod_cons,hc.mul_mul_mul_comm,hs,ih,one_mul]
theorem layer_one [Algebra k S] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (g : M S) : pt (C k a l) g ↔
    ∃! p : (Fin 27 → S) × M S, L₀ S p.1 = 0 ∧ pt (L k a l) p.2 ∧ un a p.1 * p.2 = g := by
  rw [split_un hinj ha]
  refine ⟨fun hg => ⟨hg,?_⟩,fun h => h.1⟩
  have hA := ((pt_C ha).mp hg).1
  have hJ := ((pt_A ha).mp hA).1
  have hf := fixC ha hg
  obtain ⟨t,ht⟩ := normalize hinj ha hJ hf
  have hB : fix a (un a t * g) := by
    obtain ⟨c,hc,he⟩ := hf
    exact ⟨c,hc,by rw [← mulVec_mulVec,he,mulVec_smul,un_B ha]⟩
  have hu := un_translate hJ t
  have hb := high_block hinj ha hu hB ht
  have he : un a t * (un a t * g) = g := by rw [← mul_assoc,un_sq (k := k) hinj ha,one_mul]
  have hd : diag a g = un a t * g := (congrArg (diag a) he).symm.trans (diag_prod t hb)
  rw [hd]
  refine ⟨?_,t,he⟩
  obtain ⟨_,c,hc,hv⟩ := (pt_A ha).mp hA
  obtain ⟨d,_,hd⟩ := hB
  rw [pt_L,pt_C ha,pt_A ha]
  refine ⟨⟨⟨hu,c,hc,?_⟩,d,hd⟩,hb⟩
  funext i
  by_cases hi : gr (a i) = 2
  · rw [← mulVec_mulVec,hv,mulVec_smul,un_action hinj ha,Pi.smul_apply,Pi.smul_apply,
      Pi.add_apply,Pi.smul_apply,B,ite_eq_right (show a i ≠ b by intro h;rw [h,gr_b] at hi;omega),
      smul_zero,add_zero]
  · have hz (j : I) (hj : gr (a j) ≠ 2) : v S a j = 0 := by
      rw [v,ite_eq_right]
      rintro ⟨m,hm⟩
      exact hj (by rw [← hm,gr_d])
    rw [Pi.smul_apply,hz i hi,smul_zero,mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : gr (a j) = 2
    · rw [hb _ _ (by omega),zero_mul]
    · rw [hz j hj,mul_zero]
end
end ThreeB
