import Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer.Weights

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 35.11(1), pp. 1917–1921. -/

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H}
theorem no_chain {x y z r : H} (hx : rt x) (hy : rt y) (hz : rt z) (hr : rt r)
    (e : x = y+r) (f : y = z+r) : False := by
  have he : dot x x + dot z z = 2 * dot y y + 2 * dot r r := by
    rw [e,f]
    simp only [dot,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hx.1,hy.1,hz.1,hr.1] at he
  omega
theorem E_sq (ha : ∀ x, x ∈ Set.range a ↔ wt x) {r : H} (hr : levi r) (s : S) :
    E a r s * E a r s = 0 := by
  have ht (i : I) := ((ha _).mp ⟨i,rfl⟩).1
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases h : a i = a m + r
  · have hn : a m ≠ a j + r := no_chain (ht i) (ht m) (ht j) hr.1 h
    simp [E,hn]
  · simp [E,h]
theorem X_sq [CharP k 2] (ha : ∀ x, x ∈ Set.range a ↔ wt x) {r : H} (hr : levi r) (s : k) :
    X a r s * X a r s = 1 := by
  have hh : E a r s + E a r s = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  rw [X,add_mul,one_mul,mul_add,mul_one,E_sq ha hr,add_zero,add_assoc,hh,add_zero]
theorem G_det [CharP k 2] (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M k} (hg : g ∈ G k a) : g.det^2 = 1 := by
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨r,hr,s,rfl⟩ := hg
    rw [pow_two,← det_mul,X_sq ha hr,det_one]
  | one => rw [det_one,one_pow]
  | mul x y _ _ hx hy => rw [det_mul,mul_pow,hx,hy,one_mul]
def vars (k : Type) [Field k] : M (R k) := Matrix.of (gen k)
theorem vars_eval [Algebra k S] (g : M S) :
    (MvPolynomial.eval₂Hom (algebraMap k S) (coord g)).mapMatrix (vars k) = g := by
  ext i j
  simp [vars,gen,coord]
theorem vars_k (g : M k) : (MvPolynomial.eval (coord g)).mapMatrix (vars k) = g := by
  ext i j
  simp [vars,gen,coord]
theorem J_unit [CharP k 2] [Algebra k S] (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (J k a) g) : IsUnit g := by
  have hf : (vars k).det^2 - 1 ∈ J k a := by
    apply Ideal.mem_iInf.mpr
    intro h
    rw [RingHom.mem_ker,map_sub,map_pow,map_one,RingHom.map_det,vars_k,G_det ha h.property,sub_self]
  have h := hg _ hf
  rw [map_sub,map_pow,map_one,RingHom.map_det,vars_eval,sub_eq_zero,pow_two] at h
  exact (Matrix.isUnit_iff_isUnit_det g).mpr (IsUnit.of_mul_eq_one _ h)
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H}
def trpol (a : I → H) (r : H) (f : R k) : Polynomial (R k) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (coord (X a r Polynomial.X * Polynomial.C.mapMatrix (vars k))) f
theorem specialize (φ : R k →+* S) (s : S) (r : H) (f : R k) :
    Polynomial.eval s (Polynomial.map φ (trpol a r f)) =
    MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C) (coord (X a r s * φ.mapMatrix (vars k))) f := by
  let ψ := (Polynomial.evalRingHom s).comp (Polynomial.mapRingHom φ)
  have hC : ψ.comp Polynomial.C = φ := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply] <;>
      change Polynomial.eval s (Polynomial.map φ (Polynomial.C _)) = _ <;>
      rw [Polynomial.map_C,Polynomial.eval_C]
  have hX : ψ Polynomial.X = s := by
    change Polynomial.eval s (Polynomial.map φ Polynomial.X) = _
    rw [Polynomial.map_X,Polynomial.eval_X]
  change ψ (trpol a r f) = _
  rw [trpol,ev_map,map_mul,map_X,hX,← RingHom.comp_apply ψ.mapMatrix Polynomial.C.mapMatrix,
    RingHom.mapMatrix_comp,hC,← RingHom.comp_assoc,hC]
theorem trpol_mem [Infinite k] {r : H} (hr : levi r) {f : R k} (hf : f ∈ J k a) (m : ℕ) :
    (trpol a r f).coeff m ∈ J k a := by
  apply Ideal.mem_iInf.mpr
  intro g
  let φ := MvPolynomial.eval (coord g.val)
  have he : Polynomial.map φ (trpol a r f) = 0 := by
    apply Polynomial.funext
    intro s
    have hc : φ.comp MvPolynomial.C = RingHom.id k := by ext; simp [φ]
    rw [specialize,hc,Polynomial.eval_zero]
    have hg : φ.mapMatrix (vars k) = g.val := vars_k _
    rw [hg]
    have hx : X a r s ∈ G k a := Submonoid.subset_closure ⟨_,hr,s,rfl⟩
    exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp hf ⟨_,(G k a).mul_mem hx g.property⟩)
  change φ _ = 0
  rw [← Polynomial.coeff_map,he,Polynomial.coeff_zero]
theorem translate [Infinite k] [Algebra k S] {r : H} (hr : levi r)
    {g : M S} (hg : pt (J k a) g) (s : S) : pt (J k a) (X a r s * g) := by
  intro f hf
  let φ := MvPolynomial.eval₂Hom (algebraMap k S) (coord g)
  have he : Polynomial.map φ (trpol a r f) = 0 := by
    ext m
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    exact hg _ (trpol_mem hr hf _)
  have h := specialize (a := a) φ s r f
  have hc : φ.comp MvPolynomial.C = algebraMap k S := by ext; simp [φ]
  have hd : φ.mapMatrix (vars k) = g := vars_eval _
  rw [he,Polynomial.eval_zero,hc,hd] at h
  exact h.symm
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H}
def n (a : I → H) (s : S) := X a (r 0 1) s * X a (r 0 2) s * X a (r 1 2) s
theorem n_J [Infinite k] [Algebra k S] {g : M S} (hg : pt (J k a) g) (s : S) :
    pt (J k a) (n a s * g) := by
  rw [n,mul_assoc,mul_assoc]
  apply translate (by unfold levi rt dot; decide)
  apply translate (by unfold levi rt dot; decide)
  exact translate (by unfold levi rt dot; decide) hg _
theorem mapN [Algebra k S] (s : S) (y : H) :
    X a y s = 1 + s • (algebraMap k S).mapMatrix (E a y (1 : k)) := by
  ext i j
  simp [X,E]
theorem mult_sq {s : S} (hs : s^2 = 0) (Y Z : M S) :
    (1 + s • Y)*(1 + s • Z) = 1 + s • (Y+Z) := by
  rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← pow_two,hs,zero_smul,add_zero,add_assoc,add_comm (s • Z),smul_add]
theorem n_eq [Algebra k S] {s : S} (hs : s^2 = 0) :
    n a s = 1 + s • (algebraMap k S).mapMatrix (N k a) := by
  simp only [n,mapN (k := k),mult_sq hs,N,map_add]
theorem twice [CharP k 2] [Algebra k S] (x : S) : x+x = 0 := by
  have h : (1 : k) + 1 = 0 := CharTwo.add_self_eq_zero _
  apply_fun algebraMap k S at h
  rw [map_add,map_one,map_zero] at h
  simpa [add_mul] using congrArg (fun y => y*x) h
theorem n_sq [CharP k 2] [Algebra k S] {s : S} (hs : s^2 = 0) : n a s * n a s = 1 := by
  rw [n_eq (k := k) hs,mult_sq hs]
  have h (Z : M S) : Z + Z = 0 := by ext i j; exact twice (k := k) _
  rw [h,smul_zero,add_zero]
theorem B_alg [Algebra k S] : algebraMap k S ∘ B k a = B S a := by
  funext i
  simp [B,apply_ite (algebraMap k S)]
theorem map_action [Algebra k S] (Y : M k) (x : I → k) :
    ((algebraMap k S).mapMatrix Y).mulVec (algebraMap k S ∘ x) = algebraMap k S ∘ Y.mulVec x := by
  funext i
  simp [mulVec,dotProduct]
theorem n_act [Algebra k S] {s : S} (hs : s^2 = 0) (x : I → k) :
    (n a s).mulVec (algebraMap k S ∘ x) =
    (algebraMap k S ∘ x) + s • (algebraMap k S ∘ (N k a).mulVec x) := by
  rw [n_eq (k := k) hs,add_mulVec,one_mulVec,smul_mulVec,map_action]
theorem n_v [CharP k 2] [Algebra k S] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {s : S} (hs : s^2 = 0) : (n a s).mulVec (v S a) = v S a := by
  rw [← v_alg (k := k),n_act hs,N_v hinj ha]
  simp
theorem n_B [Algebra k S] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {s : S} (hs : s^2 = 0) : (n a s).mulVec (B S a) = B S a + s • v S a := by
  rw [← B_alg (k := k),n_act hs,N_B hinj ha,v_alg]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H}
theorem B_coord (ha : ∀ x, x ∈ Set.range a ↔ wt x) : ∃ i, B S a i = 1 ∧ v S a i = 0 := by
  obtain ⟨i,hi⟩ := (ha _).mpr wt_b
  exact ⟨i,by simp [B,hi],by rw [v,hi,ite_eq_right b_not_d]⟩
theorem v_coord (ha : ∀ x, x ∈ Set.range a ↔ wt x) : ∃ i, B S a i = 0 ∧ v S a i = 1 := by
  obtain ⟨i,hi⟩ := (ha _).mpr (wt_d 0)
  exact ⟨i,by rw [B,hi,ite_eq_right (show d 0 ≠ b by decide)],
    by rw [v,ite_eq_left (show a i ∈ Set.range d from ⟨0,hi.symm⟩)]⟩
variable [Algebra k S] {g : M S} {l : Bool}
theorem held_line {x : I → k} {y : I → S} (hy : algebraMap k S ∘ x = y) (h : ∃ i, y i = 1) :
    pt (held x true) g ↔ ∃ c : S, g.mulVec y = c • y := by
  obtain ⟨i,hi⟩ := h
  rw [held_true]
  simp only [← Function.comp_apply (f := algebraMap k S) (g := x),hy]
  constructor
  · intro ht
    refine ⟨g.mulVec y i,?_⟩
    funext j
    simpa [hi] using ht j i
  · rintro ⟨c,hc⟩ m n
    rw [hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
theorem pt_A (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    pt (A k a l) g ↔ pt (J k a) g ∧ ∃ c : S, (l = false → c = 1) ∧ g.mulVec (v S a) = c • v S a := by
  rw [A,pt_sup]
  obtain ⟨i,_,hi⟩ := v_coord (S := S) ha
  cases l
  · rw [held_false,v_alg]
    simp
  · rw [held_line v_alg ⟨i,hi⟩]
    simp
theorem pt_C (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    pt (C k a l) g ↔ pt (A k a l) g ∧ ∃ c : S, g.mulVec (B S a) = c • B S a := by
  obtain ⟨i,hi,_⟩ := B_coord (S := S) ha
  rw [C,pt_sup,held_line B_alg ⟨i,hi⟩]
variable [CharP k 2] [Infinite k]
theorem n_A (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {s : S} (hs : s^2 = 0) (hg : pt (A k a l) g) : pt (A k a l) (n a s * g) := by
  rw [pt_A ha] at hg ⊢
  obtain ⟨hJ,c,hc,hv⟩ := hg
  exact ⟨n_J hJ _,c,hc,by rw [← mulVec_mulVec,hv,mulVec_smul,n_v (k := k) hinj ha hs]⟩
theorem n_repr (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {s : S} (hs : s^2 = 0) (hg : pt (C k a l) g) :
    ∃ c : S, IsUnit c ∧ (n a s * g).mulVec (B S a) = c • (B S a + s • v S a) := by
  obtain ⟨hA,c,hc⟩ := (pt_C ha).mp hg
  obtain ⟨p,hp⟩ := J_unit ha ((pt_A ha).mp hA).1
  have h := congrArg (p.inv.mulVec) hc
  rw [mulVec_smul,mulVec_mulVec,← hp,p.inv_val,one_mulVec] at h
  obtain ⟨i,hi,_⟩ := B_coord (S := S) ha
  have he := congrFun h i
  rw [hi,Pi.smul_apply,smul_eq_mul] at he
  refine ⟨c,IsUnit.of_mul_eq_one _ he.symm,?_⟩
  rw [← mulVec_mulVec,hc,mulVec_smul,n_B (k := k) hinj ha hs]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H} [Algebra k S] [CharP k 2] [Infinite k]
theorem split_n (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (g : M S) :
    (∃! p : S × M S, p.1^2 = 0 ∧ pt (C k a l) p.2 ∧ n a p.1 * p.2 = g) ↔
    pt (A k a l) g ∧ ∃ s c : S, s^2 = 0 ∧ g.mulVec (B S a) = c • (B S a + s • v S a) := by
  constructor
  · rintro ⟨⟨s,h⟩,⟨hs,hc,he⟩,_⟩
    change n a s * h = g at he
    subst g
    obtain ⟨c,_,he⟩ := n_repr hinj ha hs hc
    exact ⟨n_A hinj ha hs ((pt_C ha).mp hc).1,s,c,hs,he⟩
  · rintro ⟨hA,s,c,hs,hg⟩
    have he : n a s * (n a s * g) = g := by rw [← mul_assoc,n_sq (k := k) hs,one_mul]
    have hc : pt (C k a l) (n a s * g) := by
      rw [pt_C ha]
      refine ⟨n_A hinj ha hs hA,c,?_⟩
      rw [← mulVec_mulVec,hg,mulVec_smul,← n_B (k := k) hinj ha hs,
        mulVec_mulVec,n_sq (k := k) hs,one_mulVec]
    refine ⟨(s,n a s * g),⟨hs,hc,he⟩,?_⟩
    rintro ⟨t,h⟩ ⟨ht,hC,hg'⟩
    change n a t * h = g at hg'
    obtain ⟨z,hz,hr⟩ := n_repr hinj ha ht hC
    rw [hg',hg] at hr
    obtain ⟨i,hi,hv⟩ := B_coord (S := S) ha
    obtain ⟨j,hj,hw⟩ := v_coord (S := S) ha
    have hz' : c = z := by simpa [hi,hv] using congrFun hr i
    subst c
    have hh : z * s = z * t := by simpa [hj,hw] using congrFun hr j
    have hst := hz.mul_left_cancel hh
    subst t
    have he' := congrArg (n a s * ·) hg'
    rw [← mul_assoc,n_sq (k := k) hs,one_mul] at he'
    exact Prod.ext rfl he'
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H}
def L (k : Type) [Field k] (a : I → H) (l : Bool) :=
  C k a l ⊔ Ideal.span {z | ∃ i j, dot (a i) b ≠ dot (a j) b ∧ z = gen k i j}
def block (a : I → H) (g : M S) := ∀ i j, gr (a i) ≠ gr (a j) → g i j = 0
def diag (a : I → H) (g : M S) : M S :=
  Matrix.of fun i j => if gr (a i) = gr (a j) then g i j else 0
theorem dot_gr (x : H) : dot x b = 2 * gr x := by
  simp [gr,dot,b,Fin.sum_univ_succ]
  ring
theorem pt_L [Algebra k S] {l : Bool} {g : M S} :
    pt (L k a l) g ↔ pt (C k a l) g ∧ block a g := by
  rw [L,pt_sup]
  apply and_congr_right
  intro _
  let φ := MvPolynomial.eval₂Hom (algebraMap k S) (coord g)
  rw [show ∀ (s : Set (R k)), pt (Ideal.span s) g ↔ s ⊆ ↑(RingHom.ker φ) from
    fun s => Ideal.span_le (s := s) (I := RingHom.ker φ)]
  constructor
  · intro h i j hij
    have hd : dot (a i) b ≠ dot (a j) b := by rw [dot_gr,dot_gr];omega
    simpa [φ,gen,coord] using RingHom.mem_ker.mp (h (show gen k i j ∈ _ from ⟨i,j,hd,rfl⟩))
  · rintro h _ ⟨i,j,hd,rfl⟩
    rw [dot_gr,dot_gr] at hd
    change φ (gen k i j) = 0
    rw [show φ (gen k i j) = g i j from MvPolynomial.eval₂Hom_X' _ _ _]
    exact h i j (by omega)
theorem un_low (t : Fin 27 → S) (i j : I) (h : gr (a i) ≤ gr (a j)) :
    un a t i j = (1 : M S) i j := by
  rw [entry t i j (by omega)]
  have hz : ∑ r, E a (q r) (t r) i j = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    have hn : a i ≠ a j + q r := by
      intro e
      rw [e,gr_add,gr_q] at h
      omega
    simp [E,hn]
  rw [hz,add_zero]
theorem diag_prod (t : Fin 27 → S) {g : M S} (hg : block a g) :
    diag a (un a t * g) = g := by
  ext i j
  rw [diag,Matrix.of_apply]
  split
  next h =>
    conv => rhs; rw [← Matrix.one_mul g]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : gr (a m) = gr (a j)
    · rw [un_low t i m (by omega)]
    · rw [hg m j hm,mul_zero,mul_zero]
  next h => exact (hg i j h).symm
theorem un_B (ha : ∀ x, x ∈ Set.range a ↔ wt x) (t : Fin 27 → S) :
    (un a t).mulVec (B S a) = B S a := by
  funext i
  conv => rhs; rw [← one_mulVec (B S a)]
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : a j = b
  · rw [un_low t i j (by rw [hj,gr_b];exact gr_le ((ha _).mp ⟨i,rfl⟩))]
  · simp [B,hj]
theorem un_translate [Infinite k] [Algebra k S] {g : M S} (hg : pt (J k a) g)
    (t : Fin 27 → S) : pt (J k a) (un a t * g) := by
  rw [un,List.ofFn_eq_map]
  generalize List.finRange 27 = l
  induction l with
  | nil => simpa using hg
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc]
    exact translate (q_valid i).1 ih _
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H} [Algebra k S] [CharP k 2] [Infinite k]
theorem prod_C (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {l : Bool} {t : Fin 27 → S} {g : M S} (ht : L₀ S t = 0) (hg : pt (L k a l) g) :
    pt (C k a l) (un a t * g) := by
  obtain ⟨hA,c,hc⟩ := (pt_C ha).mp (pt_L.mp hg).1
  obtain ⟨hJ,d,hd,hv⟩ := (pt_A ha).mp hA
  rw [pt_C ha,pt_A ha]
  refine ⟨⟨un_translate hJ _,d,hd,?_⟩,c,?_⟩
  · rw [← mulVec_mulVec,hv,mulVec_smul,un_action hinj ha,ht,zero_smul,add_zero]
  · rw [← mulVec_mulVec,hc,mulVec_smul,un_B ha]
theorem prod_unique (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {l : Bool} {t u : Fin 27 → S} {g h : M S} (hg : pt (L k a l) g) (hh : pt (L k a l) h)
    (he : un a t * g = un a u * h) : t = u ∧ g = h := by
  obtain ⟨hc,hb⟩ := pt_L.mp hg
  obtain ⟨_,hb'⟩ := pt_L.mp hh
  have hgh : g = h := by rw [← diag_prod t hb,he,diag_prod u hb']
  subst h
  have hv := J_unit ha ((pt_A ha).mp ((pt_C ha).mp hc).1).1
  exact ⟨un_inj ha (hv.mul_right_cancel he),rfl⟩
theorem split_un (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (g : M S) :
    (∃! p : (Fin 27 → S) × M S, L₀ S p.1 = 0 ∧ pt (L k a l) p.2 ∧ un a p.1 * p.2 = g) ↔
    pt (C k a l) g ∧ pt (L k a l) (diag a g) ∧ ∃ t : Fin 27 → S, un a t * diag a g = g := by
  constructor
  · rintro ⟨⟨t,h⟩,⟨ht,hh,he⟩,_⟩
    change un a t * h = g at he
    subst g
    rw [diag_prod t (pt_L.mp hh).2]
    exact ⟨prod_C hinj ha ht hh,hh,t,rfl⟩
  · rintro ⟨hc,hd,t,ht⟩
    have hz : L₀ S t = 0 := by
      obtain ⟨hA,_⟩ := (pt_C ha).mp hc
      obtain ⟨_,z,_,hg⟩ := (pt_A ha).mp hA
      have hdi : (diag a g).mulVec (v S a) = z • v S a := by
        funext i
        by_cases hi : gr (a i) = 2
        · rw [← hg]
          simp only [mulVec,dotProduct]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : a j ∈ Set.range d
          · obtain ⟨m,hm⟩ := hj
            simp [diag,hi,← hm,gr_d]
          · simp [v,hj]
        · have hv : v S a i = 0 := by
            rw [v,ite_eq_right]
            rintro ⟨m,hm⟩
            exact hi (hm ▸ gr_d m)
          rw [Pi.smul_apply,hv,smul_zero,mulVec,dotProduct]
          apply Finset.sum_eq_zero
          intro j _
          by_cases hj : a j ∈ Set.range d
          · obtain ⟨m,hm⟩ := hj
            simp [diag,← hm,gr_d,hi]
          · simp [v,hj]
      have hv := J_unit ha ((pt_A ha).mp hA).1
      have he : (un a t).mulVec (v S a) = v S a := by
        have heq := congrArg (fun Y : M S => Y.mulVec (v S a)) ht
        change (un a t * diag a g).mulVec (v S a) = g.mulVec (v S a) at heq
        rw [← mulVec_mulVec,hdi,mulVec_smul,hg] at heq
        obtain ⟨p,hp⟩ := hv
        have hc' := congrArg (p.inv.mulVec) hg
        rw [mulVec_smul,mulVec_mulVec,← hp,p.inv_val,one_mulVec] at hc'
        obtain ⟨i,_,hi⟩ := v_coord (S := S) ha
        have h' := congrFun hc' i
        rw [hi,Pi.smul_apply,smul_eq_mul] at h'
        have hu := IsUnit.of_mul_eq_one _ h'.symm
        funext j
        exact hu.mul_left_cancel (congrFun heq j)
      obtain ⟨i,hb,hv⟩ := B_coord (S := S) ha
      rw [un_action hinj ha] at he
      simpa [hb,hv] using congrFun he i
    refine ⟨(t,diag a g),⟨hz,hd,ht⟩,?_⟩
    rintro ⟨u,h⟩ ⟨_,hh,he⟩
    have h' := prod_unique ha hh hd (he.trans ht.symm)
    exact Prod.ext h'.1 h'.2
end
end ThreeB

namespace ThreeB
open scoped Classical
def lattice (x : H) := ((∀ i, Even (x i)) ∨ (∀ i, Odd (x i))) ∧ 4 ∣ ∑ i, x i
theorem dot_symm (x y : H) : dot x y = dot y x := by simp [dot,mul_comm]
theorem dot_add (x y z : H) : dot (x+y) z = dot x z + dot y z := by simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_sub (x y z : H) : dot (x-y) z = dot x z - dot y z := by simp [dot,sub_mul,Finset.sum_sub_distrib]
theorem dot_add' (x y z : H) : dot x (y+z) = dot x y + dot x z := by simp [dot,mul_add,Finset.sum_add_distrib]
theorem dot_sub' (x y z : H) : dot x (y-z) = dot x y - dot x z := by simp [dot,mul_sub,Finset.sum_sub_distrib]
theorem dot_neg (x y : H) : dot (-x) y = -dot x y := by simp [dot,Finset.sum_neg_distrib]
theorem dot_neg' (x y : H) : dot x (-y) = -dot x y := by simp [dot,Finset.sum_neg_distrib]
theorem rt_lat {x : H} (hx : rt x) : lattice x := by
  rcases hx.2 with he|ho
  · refine ⟨Or.inl he,?_⟩
    have h : 8 ∣ ∑ i, (x i*x i - 2*x i) := by
      apply Finset.dvd_sum
      intro i _
      obtain ⟨z,hz⟩ := he i
      rcases Int.even_or_odd z with hh|hh
      · obtain ⟨n,rfl⟩ := hh
        exact ⟨2*n^2 - n,by rw [hz];ring⟩
      · obtain ⟨n,rfl⟩ := hh
        exact ⟨2*n^2 + n,by rw [hz];ring⟩
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at h
    change 8 ∣ dot x x - 2*∑ i, x i at h
    rw [hx.1] at h
    omega
  · exact ⟨Or.inr ho.1,ho.2⟩
theorem lat_repr {x : H} (hx : lattice x) :
    ∃ c : ℤ, ∀ i, ∃ n : ℤ, x i = 2*n+c := by
  rcases hx.1 with he|ho
  · refine ⟨0,fun i => ?_⟩
    obtain ⟨n,hn⟩ := he i
    exact ⟨n,by omega⟩
  · exact ⟨1,ho⟩
theorem lat_add {x y : H} (hx : lattice x) (hy : lattice y) : lattice (x+y) := by
  refine ⟨?_,by simp only [Pi.add_apply,Finset.sum_add_distrib];exact dvd_add hx.2 hy.2⟩
  obtain ⟨c,hc⟩ := lat_repr hx
  obtain ⟨d,hd⟩ := lat_repr hy
  rcases Int.even_or_odd (c+d) with h|h
  · left
    obtain ⟨m,hm⟩ := h
    intro i
    obtain ⟨u,hu⟩ := hc i
    obtain ⟨v,hv⟩ := hd i
    exact ⟨m+u+v,by rw [Pi.add_apply]; omega⟩
  · right
    obtain ⟨m,hm⟩ := h
    intro i
    obtain ⟨u,hu⟩ := hc i
    obtain ⟨v,hv⟩ := hd i
    exact ⟨m+u+v,by rw [Pi.add_apply]; omega⟩
theorem lat_neg {x : H} (hx : lattice x) : lattice (-x) := by
  refine ⟨?_,by simp [Finset.sum_neg_distrib,hx.2]⟩
  rcases hx.1 with he|ho
  · exact Or.inl fun i => (he i).neg
  · exact Or.inr fun i => (ho i).neg
theorem lat_sub {x y : H} (hx : lattice x) (hy : lattice y) : lattice (x-y) := by
  rw [sub_eq_add_neg]
  exact lat_add hx (lat_neg hy)
theorem lat_dot {x y : H} (hx : lattice x) (hy : lattice y) : 4 ∣ dot x y := by
  obtain ⟨c,hc⟩ := lat_repr hx
  obtain ⟨d,hd⟩ := lat_repr hy
  have h : 4 ∣ ∑ i, (x i*y i - c*y i - d*x i + c*d) := by
    apply Finset.dvd_sum
    intro i _
    obtain ⟨u,hu⟩ := hc i
    obtain ⟨v,hv⟩ := hd i
    exact ⟨u*v,by rw [hu,hv];ring⟩
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have h1 := dvd_mul_of_dvd_right hy.2 c
  have h2 := dvd_mul_of_dvd_right hx.2 d
  unfold dot
  norm_num at h
  have h3 : 4 ∣ c * (8*d) := ⟨c*(2*d),by ring⟩
  omega
theorem lat_rt {x : H} (h : lattice x) (he : dot x x = 8) : rt x :=
  ⟨he,h.1.imp_right fun ho => ⟨ho,h.2⟩⟩
end ThreeB

namespace ThreeB
open scoped Classical
variable {x y z : H}
theorem norm_pos (x : H) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _
theorem norm_zero (h : dot x x = 0) : x = 0 := by
  funext i
  have he : x i * x i ≤ 0 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  change x i = 0
  nlinarith
theorem norm_sub (x y : H) : dot (x-y) (x-y) = dot x x + dot y y - 2*dot x y := by
  rw [dot_sub,dot_sub',dot_sub',dot_symm y x]
  ring
theorem norm_add (x y : H) : dot (x+y) (x+y) = dot x x + dot y y + 2*dot x y := by
  rw [dot_add,dot_add',dot_add',dot_symm y x]
  ring
theorem strings (hx : rt x) (hy : rt y) :
    x=y ∨ x = -y ∨ dot x y = 4 ∨ dot x y = 0 ∨ dot x y = -4 := by
  have h1 := norm_pos (x-y)
  have h2 := norm_pos (x+y)
  have h3 := lat_dot (rt_lat hx) (rt_lat hy)
  rw [norm_sub,hx.1,hy.1] at h1
  rw [norm_add,hx.1,hy.1] at h2
  by_cases e : dot x y = 8
  · left
    apply sub_eq_zero.mp
    exact norm_zero (by rw [norm_sub,hx.1,hy.1,e];decide)
  by_cases f : dot x y = -8
  · right;left
    apply eq_neg_of_add_eq_zero_left
    exact norm_zero (by rw [norm_add,hx.1,hy.1,f];decide)
  omega
theorem rt_add (hx : rt x) (hy : rt y) : rt (x+y) ↔ dot x y = -4 := by
  constructor
  · intro h
    have hn := h.1
    rw [norm_add,hx.1,hy.1] at hn
    omega
  · intro h
    exact lat_rt (lat_add (rt_lat hx) (rt_lat hy)) (by rw [norm_add,hx.1,hy.1,h];decide)
theorem rt_sub (hx : rt x) (hy : rt y) : rt (x-y) ↔ dot x y = 4 := by
  constructor
  · intro h
    have hn := h.1
    rw [norm_sub,hx.1,hy.1] at hn
    omega
  · intro h
    exact lat_rt (lat_sub (rt_lat hx) (rt_lat hy)) (by rw [norm_sub,hx.1,hy.1,h];decide)
theorem levi_neg (hx : levi x) : levi (-x) :=
  ⟨lat_rt (lat_neg (rt_lat hx.1)) (by rw [dot_neg,dot_neg',neg_neg,hx.1.1]),
    by simp only [Pi.neg_apply];have h := hx.2;omega⟩
theorem levi_add (hx : levi x) (hy : levi y) : levi (x+y) ↔ dot x y = -4 := by
  have h : (x+y) 6 + (x+y) 7 = 0 := by simp only [Pi.add_apply]; have h1 := hx.2;have h2 := hy.2;omega
  exact (and_iff_left h).trans (rt_add hx.1 hy.1)
theorem wt_add (hx : wt x) (hy : levi y) : wt (x+y) ↔ dot x y = -4 := by
  have h : (x+y) 6 + (x+y) 7 = 2 := by simp only [Pi.add_apply]; have h1 := hx.2;have h2 := hy.2;omega
  exact (and_iff_left h).trans (rt_add hx.1 hy.1)
theorem wt_string (hx : wt x) (hy : levi y) : dot x y = 4 ∨ dot x y = 0 ∨ dot x y = -4 := by
  have he := hx.2
  have hf := hy.2
  rcases strings hx.1 hy.1 with h|h|h
  · subst x;omega
  · rw [h,Pi.neg_apply,Pi.neg_apply] at he;omega
  · exact h
theorem wt_sub (hx : wt x) (hy : levi y) : wt (x-y) ↔ dot x y = 4 := by
  rw [sub_eq_add_neg,wt_add hx (levi_neg hy),dot_neg',neg_inj]
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] {a : I → H} {x y : H}
theorem w_basis (hinj : Function.Injective a) (i : I) : w k a (a i) = Pi.single i 1 := by
  funext j
  simp [w,hinj.eq_iff,Pi.single_apply]
theorem ext_w (hinj : Function.Injective a) {M N : ThreeB.M k}
    (h : ∀ x, wt x → M.mulVec (w k a x) = N.mulVec (w k a x))
    (ha : ∀ x, x ∈ Set.range a ↔ wt x) : M = N := by
  ext i j
  have e := h _ ((ha _).mp ⟨j,rfl⟩)
  rw [w_basis hinj] at e
  simpa [mulVec,dotProduct,Pi.single_apply] using congrFun e i
def coroot (k : Type) [Field k] (a : I → H) (x : H) : M k :=
  diagonal fun i => ((dot (a i) x / 4 : ℤ) : k)
theorem D_w (x y : H) :
    (coroot k a y).mulVec (w k a x) = ((dot x y / 4 : ℤ) : k) • w k a x := by
  funext i
  by_cases h : a i = x
  · simp [coroot,mulVec_diagonal,w,h]
  · simp [coroot,mulVec_diagonal,w,h]
def e (k : Type) [Field k] (a : I → H) (x : H) := E a x (1:k)
theorem e_w (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (y : H) {x : H} (hx : wt x) : (e k a y).mulVec (w k a x) = w k a (x+y) :=
  E_w hinj ha y hx
theorem e_miss (ha : ∀ x, x ∈ Set.range a ↔ wt x) (hx : wt x) (hy : levi y)
    (h : dot x y ≠ -4) : w k a (x+y) = 0 := w_zero ha (mt (wt_add hx hy).mp h)
theorem e_two (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (y : H) {x z : H} (hx : wt x) (hz : levi z) :
    (e k a y * e k a z).mulVec (w k a x) =
      if dot x z = -4 then w k a (x+z+y) else 0 := by
  rw [← mulVec_mulVec,e_w hinj ha _ hx]
  split
  next h => exact e_w hinj ha _ ((wt_add hx hz).mpr h)
  next h => rw [e_miss ha hx hz h,mulVec_zero]
theorem e_sq (ha : ∀ x, x ∈ Set.range a ↔ wt x) (hy : levi y) : e k a y * e k a y = 0 :=
  E_sq ha hy _
theorem XX (s : k) : X a y s = 1 + s • e k a y := by
  ext i j
  simp [X,e,E]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y z : H}
theorem vec2 (v : I → k) : v + v = 0 := by funext i;exact CharTwo.add_self_eq_zero _
theorem mat2 (v : M k) : v + v = 0 := by ext i j;exact CharTwo.add_self_eq_zero _
theorem wt_triple (hx : levi x) (hy : levi y) (hz : wt z) (h : wt (z+(x+y))) :
    dot z x + dot z y + dot x y = -8 := by
  have he := h.1.1
  rw [norm_add,norm_add,dot_add',hx.1.1,hy.1.1,hz.1.1] at he
  omega
theorem root_pair (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (hy : levi y) (ho : x ≠ -y) :
    e k a x * e k a y + e k a y * e k a x =
      if dot x y = -4 then e k a (x+y) else 0 := by
  apply ext_w hinj _ ha
  intro z hz
  rw [add_mulVec,e_two hinj ha _ hz hy,e_two hinj ha _ hz hx,add_assoc,add_assoc,add_comm y x]
  have he : (if dot x y = -4 then e k a (x+y) else 0).mulVec (w k a z) =
      if dot x y = -4 then w k a (z+(x+y)) else 0 := by
    split
    · exact e_w hinj ha _ hz
    · exact zero_mulVec _
  rw [he]
  by_cases h : wt (z + (x+y))
  · have h0 := wt_triple hx hy hz h
    have h1 := wt_string hz hx
    have h2 := wt_string hz hy
    have h3 : dot x y = 8 ∨ dot x y = 4 ∨ dot x y = 0 ∨ dot x y = -4 := by
      rcases strings hx.1 hy.1 with hh|hh|hh
      · rw [hh,hy.1.1];exact Or.inl rfl
      · contradiction
      · exact Or.inr hh
    split_ifs <;> simp only [vec2,zero_add,add_zero] <;> omega
  · simp [w_zero ha h]
theorem root_opposite (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) :
    e k a x * e k a (-x) + e k a (-x) * e k a x = coroot k a x := by
  apply ext_w hinj _ ha
  intro z hz
  rw [add_mulVec,e_two hinj ha _ hz (levi_neg hx),e_two hinj ha _ hz hx,dot_neg',D_w]
  have h : -(1:k) = 1 := neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero _)
  rcases wt_string hz hx with h1|h1|h1 <;> norm_num [h1,h]
  exact (neg_eq_of_add_eq_zero_right (vec2 _)).symm
theorem torus_pair (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (hy : levi y) :
    e k a x * coroot k a y + coroot k a y * e k a x =
      ((dot x y / 4 : ℤ) : k) • e k a x := by
  apply ext_w hinj _ ha
  intro z hz
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,D_w,mulVec_smul,smul_mulVec,e_w hinj ha _ hz,D_w]
  have he : (dot (z+x) y / 4 : ℤ) = dot z y / 4 + dot x y / 4 := by
    have hd := lat_dot (rt_lat hz.1) (rt_lat hy.1)
    rw [dot_add];omega
  rw [he,Int.cast_add,add_smul,← add_assoc,vec2,zero_add]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : I → H} {x y : H}
def lie (k : Type) [Field k] (a : I → H) :=
  Submodule.span k {m : M k | ∃ y, levi y ∧ (m = e k a y ∨ m = coroot k a y)}
theorem e_lie (hy : levi y) : e k a y ∈ lie k a := Submodule.subset_span ⟨y,hy,Or.inl rfl⟩
theorem D_lie (hy : levi y) : coroot k a y ∈ lie k a := Submodule.subset_span ⟨y,hy,Or.inr rfl⟩
theorem e_vanish (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (hy : levi y) (hp : dot x y > 0) :
    e k a y * e k a x = 0 := by
  apply ext_w hinj _ ha
  intro z hz
  rw [e_two hinj ha _ hz hx,zero_mulVec]
  split
  · rw [add_assoc]
    apply w_zero ha
    intro h
    have h1 := wt_triple hx hy hz h
    have h2 := wt_string hz hy
    omega
  · rfl
theorem De (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) : coroot k a x * e k a x = e k a x := by
  apply ext_w hinj _ ha
  intro z hz
  rw [← mulVec_mulVec,e_w hinj ha _ hz,D_w]
  by_cases h : dot z x = -4
  · rw [dot_add,h,hx.1.1]
    norm_num
  · rw [e_miss ha hz hx h,smul_zero]
theorem on_gen (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (m : M k) (hm : ∃ y, levi y ∧ (m = e k a y ∨ m = coroot k a y)) :
    e k a x * m + m * e k a x ∈ lie k a ∧ (e k a x * m + m * e k a x) * e k a x ∈ lie k a := by
  obtain ⟨y,hy,he⟩ := hm
  rcases he with rfl|rfl
  · by_cases h : x = -y
    · have h' : y = -x := by rw [h,neg_neg]
      rw [h',root_opposite hinj ha hx,De hinj ha hx]
      exact ⟨D_lie hx,e_lie hx⟩
    · rw [root_pair hinj ha hx hy h]
      split
      next hd =>
        have hxy := (levi_add hx hy).mpr hd
        rw [e_vanish hinj ha hx hxy (by rw [dot_add',hx.1.1,hd];decide)]
        exact ⟨e_lie hxy,Submodule.zero_mem _⟩
      next => rw [zero_mul]; exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  · rw [torus_pair hinj ha hx hy,Matrix.smul_mul,e_sq ha hx,smul_zero]
    exact ⟨Submodule.smul_mem _ _ (e_lie hx),Submodule.zero_mem _⟩
theorem adj_X (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hx : levi x) (s : k) {m : M k} (hm : m ∈ lie k a) :
    X a x s * m * X a x s ∈ lie k a := by
  induction hm using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv =>
    rw [mul_add,add_mul]
    exact Submodule.add_mem _ hu hv
  | smul c v _ hv =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact Submodule.smul_mem _ _ hv
  | mem m h =>
    obtain ⟨h1,h2⟩ := on_gen hinj ha hx m h
    rw [add_mul,mul_assoc m,e_sq ha hx,mul_zero,add_zero] at h2
    rw [XX,add_mul,one_mul,mul_add,mul_one,add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_smul,Matrix.smul_mul]
    have h3 := (lie k a).smul_mem s h1
    rw [smul_add] at h3
    rw [← add_assoc,add_assoc m]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span h) h3)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h2))
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] {a : I → H}
def rev (g : M S) := g.det • g.adjugate
theorem map_rev {T : Type} [CommRing T] (φ : S →+* T) (x : M S) :
    φ.mapMatrix (rev x) = rev (φ.mapMatrix x) := by
  rw [rev,rev,← RingHom.map_det,← RingHom.map_adjugate]
  ext i j
  simp
theorem rev_one : rev (1 : M S) = 1 := by rw [rev,det_one,one_smul,adjugate_one]
theorem G_inv [CharP k 2] (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M k} (hg : g ∈ G k a) : g * rev g = 1 ∧ rev g * g = 1 := by
  rw [rev,Matrix.mul_smul,Matrix.smul_mul,mul_adjugate,adjugate_mul,
    smul_smul,← pow_two,G_det ha hg,one_smul]
  exact ⟨rfl,rfl⟩
theorem G_stable [CharP k 2] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M k} (hg : g ∈ G k a) :
    rev g ∈ G k a ∧ ∀ m ∈ lie k a, g * m * rev g ∈ lie k a := by
  induction hg using Submonoid.closure_induction with
  | one =>
    rw [rev_one]
    exact ⟨(G k a).one_mem,fun m hm => by rw [one_mul,mul_one];exact hm⟩
  | mem g h =>
    obtain ⟨y,hy,s,rfl⟩ := h
    have hx : X a y s ∈ G k a := Submonoid.subset_closure ⟨y,hy,s,rfl⟩
    have he : rev (X a y s) = X a y s :=
      left_inv_eq_right_inv (G_inv ha hx).2 (X_sq ha hy s)
    rw [he]
    exact ⟨hx,fun m hm => adj_X hinj ha hy s hm⟩
  | mul g h hg hh ig ih =>
    have he : rev (g*h) = rev h * rev g := by
      apply left_inv_eq_right_inv (G_inv ha ((G k a).mul_mem hg hh)).2
      rw [mul_assoc,← mul_assoc h,(G_inv ha hh).1,one_mul,(G_inv ha hg).1]
    rw [he]
    refine ⟨(G k a).mul_mem ih.1 ig.1,fun m hm => ?_⟩
    simpa only [mul_assoc] using ig.2 _ (ih.2 m hm)
def dmat (Y : M k) (p : M (R k)) : M k := Matrix.of fun i j => df Y (p i j)
theorem dmat_mul (Y : M k) (p q : M (R k)) :
    dmat Y (p*q) = dmat Y p * ε.mapMatrix q + ε.mapMatrix p * dmat Y q := by
  ext i j
  have h (s : Finset I) : df Y (∑ l ∈ s, p i l * q l j) = ∑ l ∈ s, df Y (p i l * q l j) := by
    induction s using Finset.induction_on with
    | empty => simp [df]
    | @insert l s hl ih => rw [Finset.sum_insert hl,df_add,ih,Finset.sum_insert hl]
  simp only [dmat,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply,h,df_mul,
    Finset.sum_add_distrib,RingHom.mapMatrix_apply,Matrix.map_apply]
theorem dmat_vars (Y : M k) : dmat Y (vars k) = Y := by ext i j;rw [dmat,Matrix.of_apply,vars,Matrix.of_apply,df_gen]
theorem dmat_const (Y Z : M k) : dmat Y (MvPolynomial.C.mapMatrix Z) = 0 := by
  ext i j
  rw [dmat,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply,df_C,Matrix.zero_apply]
theorem ev_const (φ : R k →+* k) (h : φ.comp MvPolynomial.C = RingHom.id k) (Z : M k) :
    φ.mapMatrix (MvPolynomial.C.mapMatrix Z) = Z := by
  rw [← RingHom.comp_apply,RingHom.mapMatrix_comp,h]
  rfl
theorem dmat_rev [CharP k 2] (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) : dmat Y (rev (vars k)) = Y := by
  have h : dmat Y (vars k * rev (vars k)) = 0 := by
    ext i j
    have he : (vars k * rev (vars k)) i j - MvPolynomial.C ((1 : M k) i j) ∈ J k a := by
      apply Ideal.mem_iInf.mpr
      intro g
      rw [RingHom.mem_ker,map_sub,MvPolynomial.eval_C,sub_eq_zero]
      have hg : (MvPolynomial.eval (coord g.val)).mapMatrix (vars k * rev (vars k)) = 1 := by
        rw [map_mul,map_rev,vars_k,(G_inv ha g.property).1]
      exact congrArg (fun m : M k => m i j) hg
    have hh := mem_tang.mp hY _ he
    rw [df_sub,df_C,sub_zero] at hh
    rw [dmat,Matrix.of_apply,Matrix.zero_apply,hh]
  have hε : ε.mapMatrix (vars k) = 1 := vars_k _
  rw [dmat_mul,dmat_vars,map_rev,hε,rev_one,mul_one,one_mul] at h
  exact add_left_cancel (h.trans (mat2 Y).symm)
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] {a : I → H}
theorem lie_zero {m : M k} (hm : m ∈ lie k a) {i j : I} (hn : i ≠ j) (he : ¬levi (a i - a j)) :
    m i j = 0 := by
  induction hm using Submodule.span_induction with
  | zero => rfl
  | add u v _ _ hu hv => rw [Matrix.add_apply,hu,hv,add_zero]
  | smul c u _ hu => rw [Matrix.smul_apply,hu,smul_zero]
  | mem m h =>
    obtain ⟨y,hy,rfl|rfl⟩ := h
    · have hne : a i ≠ a j + y := by
        intro h
        exact he (by rw [h,add_sub_cancel_left];exact hy)
      simp [e,E,hne]
    · exact diagonal_apply_ne _ hn
theorem lie_same {m : M k} (hm : m ∈ lie k a) {i j p q : I} (hn : i ≠ j)
    (ho : p ≠ q) (he : a i - a j = a p - a q) : m i j = m p q := by
  induction hm using Submodule.span_induction with
  | zero => rfl
  | add u v _ _ hu hv => rw [Matrix.add_apply,Matrix.add_apply,hu,hv]
  | smul c u _ hu => rw [Matrix.smul_apply,Matrix.smul_apply,hu]
  | mem m h =>
    obtain ⟨y,hy,rfl|rfl⟩ := h
    · have h' : a i = a j + y ↔ a p = a q + y := by
        rw [add_comm (a j),add_comm (a q),← sub_eq_iff_eq_add,← sub_eq_iff_eq_add,he]
      simp only [e,E,Matrix.of_apply,h']
    · rw [coroot,diagonal_apply_ne _ hn,diagonal_apply_ne _ ho]
def adpol (Z : M k) := vars k * MvPolynomial.C.mapMatrix Z * rev (vars k)
theorem adpol_ev (g Z : M k) : (MvPolynomial.eval (coord g)).mapMatrix (adpol Z) = g * Z * rev g := by
  rw [adpol,map_mul,map_mul,map_rev,vars_k,ev_const _ (by ext; simp)]
variable [CharP k 2]
theorem adpol_d (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y : M k} (hY : Y ∈ tang (J k a)) (Z : M k) :
    dmat Y (adpol Z) = Y * Z + Z * Y := by
  have hε : ε.mapMatrix (vars k) = 1 := vars_k _
  rw [adpol,dmat_mul,dmat_mul,dmat_vars,dmat_const,map_mul,map_rev,hε,rev_one,
    dmat_rev ha hY,ev_const _ (by ext; simp [ε]),one_mul,one_mul,add_zero,mul_one]
theorem normal_zero (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y Z : M k} (hY : Y ∈ tang (J k a)) (hZ : Z ∈ lie k a) {i j : I}
    (hn : i ≠ j) (he : ¬levi (a i - a j)) : (Y*Z+Z*Y) i j = 0 := by
  rw [← adpol_d ha hY,dmat,Matrix.of_apply]
  apply mem_tang.mp hY
  apply Ideal.mem_iInf.mpr
  intro g
  rw [RingHom.mem_ker]
  have h := lie_zero ((G_stable hinj ha g.property).2 Z hZ) hn he
  rw [← adpol_ev,RingHom.mapMatrix_apply,Matrix.map_apply] at h
  exact h
theorem normal_same (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {Y Z : M k} (hY : Y ∈ tang (J k a)) (hZ : Z ∈ lie k a) {i j p q : I}
    (hn : i ≠ j) (ho : p ≠ q) (he : a i - a j = a p - a q) :
    (Y*Z+Z*Y) i j = (Y*Z+Z*Y) p q := by
  rw [← adpol_d ha hY,dmat,Matrix.of_apply,Matrix.of_apply,← sub_eq_zero,← df_sub]
  apply mem_tang.mp hY
  apply Ideal.mem_iInf.mpr
  intro g
  rw [RingHom.mem_ker,map_sub,sub_eq_zero]
  have h := lie_same ((G_stable hinj ha g.property).2 Z hZ) hn ho he
  rw [← adpol_ev,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.map_apply] at h
  exact h
end
end ThreeB
