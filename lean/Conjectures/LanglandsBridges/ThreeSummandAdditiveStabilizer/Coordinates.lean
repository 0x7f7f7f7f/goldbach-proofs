import Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer.Fibres
import Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer.Dimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 35.11(1), pp. 1917–1921. -/

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [Infinite k] [CharP k 2] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
theorem J_one (k : Type) [Field k] (a : I → H) : pt (J k a) (1 : M k) := by
  intro p hp
  have he : MvPolynomial.eval₂Hom (algebraMap k k) (coord 1) p =
      MvPolynomial.eval (coord 1) p := by exact congrFun (MvPolynomial.aeval_eq_eval (coord (1:M k))) p
  rw [he]
  exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp hp ⟨1,(G k a).one_mem⟩)
theorem C_one (k : Type) [Field k] (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    pt (C k a l) (1 : M k) := by
  rw [pt_C ha,pt_A ha]
  exact ⟨⟨J_one _ _,1,fun _ => rfl,by simp⟩,1,by simp⟩
theorem C_J (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M S} (hg : pt (C k a l) g) : pt (J k a) g :=
  ((pt_A ha).mp ((pt_C ha).mp hg).1).1
theorem C_rev (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} (hg : pt (C k a l) g) : pt (C k a l) (rev g) := by
  have hJ := C_J ha hg
  obtain ⟨d,_,hd⟩ := fix_rev ha hJ (fixC ha hg)
  have hA := ((pt_C ha).mp hg).1
  rw [pt_C ha,pt_A ha]
  refine ⟨⟨J_rev hinj ha hJ,?_⟩,d,hd⟩
  cases l
  · obtain ⟨_,c,hc,hv⟩ := (pt_A ha).mp hA
    rw [hc rfl,one_smul] at hv
    have ht := congrArg (rev g).mulVec hv
    rw [mulVec_mulVec,(J_inv ha hJ).2,one_mulVec] at ht
    exact ⟨1,fun _ => rfl,by rw [one_smul];exact ht.symm⟩
  · obtain ⟨c,⟨u,rfl⟩,he⟩ := A_vinv hinj ha hA
    have hh := congrArg (rev g).mulVec he
    rw [mulVec_mulVec,(J_inv ha hJ).2,one_mulVec,mulVec_smul] at hh
    have h := congrArg (u.inv • ·) hh
    rw [smul_smul,u.inv_val,one_smul] at h
    exact ⟨u.inv,by simp,h.symm⟩
theorem G_left {g h : M k} (hg : g ∈ G k a) (hh : pt (J k a) h) :
    pt (J k a) (g*h) := by
  induction hg using Submonoid.closure_induction generalizing h with
  | one => simpa using hh
  | mul x y _ _ hx hy => rw [mul_assoc];exact hx (hy hh)
  | mem x hx =>
    obtain ⟨r,hr,s,rfl⟩ := hx
    exact translate hr hh _
theorem J_right {g : M S} {h : M k} (hg : pt (J k a) g) (hh : pt (J k a) h) :
    pt (J k a) (g * (algebraMap k S).mapMatrix h) := by
  intro p hp
  let f := MvPolynomial.eval₂Hom MvPolynomial.C (coord (vars k * MvPolynomial.C.mapMatrix h)) p
  have hf : f ∈ J k a := by
    apply Ideal.mem_iInf.mpr
    intro z
    have hc : (MvPolynomial.eval (coord z.val)).comp MvPolynomial.C = RingHom.id k := by ext;simp
    rw [RingHom.mem_ker]
    unfold f
    rw [ev_map,map_mul,vars_k,ev_const _ hc,hc]
    exact G_left z.property hh _ hp
  have he := hg _ hf
  have hc : (MvPolynomial.eval₂Hom (algebraMap k S) (coord g)).comp MvPolynomial.C = algebraMap k S := by ext;simp
  unfold f at he
  rw [ev_map,map_mul,vars_eval,← RingHom.comp_apply _ MvPolynomial.C.mapMatrix,RingHom.mapMatrix_comp,hc] at he
  exact he
theorem C_right (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M S} {h : M k} (hg : pt (C k a l) g) (hh : pt (C k a l) h) :
    pt (C k a l) (g * (algebraMap k S).mapMatrix h) := by
  rw [pt_C ha,pt_A ha] at hg hh ⊢
  obtain ⟨⟨h1,c,hc,hv⟩,d,hd⟩ := hg
  obtain ⟨⟨h2,e,he,hw⟩,f,hf⟩ := hh
  have hs (r : k) (x : I → k) : algebraMap k S ∘ (r • x) = algebraMap k S r • (algebraMap k S ∘ x) := by
    funext i;simp
  refine ⟨⟨J_right h1 h2,algebraMap k S e * c,fun hl => by rw [he hl,hc hl,map_one,mul_one],?_⟩,
    algebraMap k S f * d,?_⟩
  · rw [← mulVec_mulVec,← v_alg (k := k),map_action,hw,hs,v_alg,mulVec_smul,hv,smul_smul]
  · rw [← mulVec_mulVec,← B_alg (k := k),map_action,hf,hs,B_alg,mulVec_smul,hd,smul_smul]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
abbrev Q (k : Type) [Field k] (a : I → H) (l : Bool) := R k ⧸ C k a l
def ptMap {g : M S} (hg : pt (C k a l) g) : Q k a l →ₐ[k] S :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (coord g)) hg
theorem ptMap_comp {g : M S} (hg : pt (C k a l) g) :
    (ptMap hg).comp (Ideal.Quotient.mkₐ k _) = MvPolynomial.aeval (coord g) :=
  Ideal.Quotient.liftₐ_comp _ _ _
def universal (k : Type) [Field k] (a : I → H) (l : Bool) :=
  (Ideal.Quotient.mk (C k a l)).mapMatrix (vars k)
theorem map_pt {g : M S} (hg : pt (C k a l) g) :
    (ptMap hg).toRingHom.mapMatrix (universal k a l) = g := by
  rw [universal,← RingHom.comp_apply,RingHom.mapMatrix_comp]
  change ((ptMap hg).comp (Ideal.Quotient.mkₐ k _)).toRingHom.mapMatrix (vars k) = _
  rw [ptMap_comp]
  exact vars_eval _
theorem univ_eval :
    (MvPolynomial.aeval (coord (universal k a l)) : R k →ₐ[k] Q k a l) = Ideal.Quotient.mkₐ k _ := by
  ext i
  rw [MvPolynomial.aeval_X]
  rfl
theorem univ_pt : pt (C k a l) (universal k a l) := by
  intro f hf
  change MvPolynomial.aeval (coord (universal k a l)) f = 0
  rw [univ_eval,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  exact hf
def trans (a : I → H) (l : Bool) (g : M k) : M (Q k a l) :=
  universal k a l * (algebraMap k (Q k a l)).mapMatrix (rev g)
theorem trans_pt [CharP k 2] [Infinite k] (hinj : Function.Injective a)
    (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M k} (hg : pt (C k a l) g) :
    pt (C k a l) (trans a l g) := C_right ha univ_pt (C_rev hinj ha hg)
theorem trans_eval {g : M k} {u : M S} (hu : pt (C k a l) u) :
    (ptMap hu).toRingHom.mapMatrix (trans a l g) = u * (algebraMap k S).mapMatrix (rev g) := by
  have he : (ptMap hu).toRingHom.comp (algebraMap k (Q k a l)) = algebraMap k S := by
    apply RingHom.ext;intro x;exact (ptMap hu).commutes x
  rw [trans,map_mul,map_pt,← RingHom.comp_apply _ (algebraMap k (Q k a l)).mapMatrix,
    RingHom.mapMatrix_comp,he]
theorem trans_at [Infinite k] [CharP k 2] (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M k}
    (hg : pt (C k a l) g) : (ptMap hg).toRingHom.mapMatrix (trans a l g) = 1 := by
  rw [trans_eval]
  exact (J_inv ha (C_J ha hg)).1
abbrev present (a : I → H) (l : Bool) (g : M k) :=
  (MvPolynomial.aeval (coord (trans a l g)) : R k →ₐ[k] Q k a l)
theorem present_surj [Infinite k] [CharP k 2] (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M k}
    (hg : pt (C k a l) g) : Function.Surjective (present a l g) := by
  let ψ : R k →ₐ[k] R k := MvPolynomial.aeval (coord (vars k * MvPolynomial.C.mapMatrix g))
  have hc : (present a l g).toRingHom.comp MvPolynomial.C = algebraMap k (Q k a l) := by
    apply RingHom.ext;intro x;exact (present a l g).commutes x
  have hv : (present a l g).toRingHom.mapMatrix (vars k) = trans a l g := vars_eval _
  have h : (present a l g).comp ψ = Ideal.Quotient.mkₐ k (C k a l) := by
    have he : (present a l g).toRingHom.mapMatrix (vars k * MvPolynomial.C.mapMatrix g) = universal k a l := by
      rw [map_mul,hv,← RingHom.comp_apply _ MvPolynomial.C.mapMatrix,RingHom.mapMatrix_comp,hc,trans,
        mul_assoc,← map_mul,(J_inv ha (C_J ha hg)).2,map_one,mul_one]
    ext i
    rw [AlgHom.comp_apply,show ψ (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ i]
    exact congrArg (fun m : M (Q k a l) => coord m i) he
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (C k a l) y
  exact ⟨ψ x,by rw [← AlgHom.comp_apply,h]⟩
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] {a : I → H} {l : Bool}
theorem closed_point [IsAlgClosed k] (p : Ideal (Q k a l)) (hp : p.IsMaximal) :
    ∃ g : M k, ∃ hg : pt (C k a l) g, p = RingHom.ker (ptMap hg) := by
  let T := Ideal.Quotient.mkₐ k (C k a l)
  let P := p.comap T
  have hP : P.IsMaximal := Ideal.comap_isMaximal_of_surjective T (Ideal.Quotient.mkₐ_surjective k _)
  have hn : (MvPolynomial.zeroLocus k P).Nonempty := by
    by_contra h
    have ho : 1 ∈ P.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
      exact MvPolynomial.mem_vanishingIdeal_iff.mpr (fun x hx => (h ⟨x,hx⟩).elim)
    rw [hP.isPrime.radical] at ho
    exact hP.ne_top (Ideal.eq_top_iff_one _ |>.mpr ho)
  obtain ⟨x,hx⟩ := hn
  let g : M k := of fun i j => x (i,j)
  have he := MvPolynomial.mem_zeroLocus_iff.mp hx
  have hg : pt (C k a l) g := by
    intro f hf
    apply he f
    change T f ∈ p
    rw [show T f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact p.zero_mem
  refine ⟨g,hg,hp.eq_of_le (RingHom.ker_ne_top _) ?_⟩
  intro y hy
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (C k a l) y
  change (ptMap hg).comp T f = 0
  rw [show (ptMap hg).comp T = _ from ptMap_comp hg]
  exact he f hy
variable [CharP k 2] [Infinite k]
set_option maxRecDepth 5000 in
theorem pres_at (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M k}
    (hg : pt (C k a l) g) (f : R k) : ptMap hg (present a l g f) = ε f := by
  have h : (ptMap hg).comp (present a l g) = MvPolynomial.aeval (coord (1:M k)) := by
    ext i
    rw [AlgHom.comp_apply,present,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact congrArg (fun m : M k => coord m i) (trans_at ha hg)
  rw [← AlgHom.comp_apply,h,MvPolynomial.aeval_eq_eval];rfl
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2] [Infinite k] {a : I → H} {l : Bool}
variable {g : M k}
abbrev shift (a : I → H) (l : Bool) (g : M k) (f : R k) :=
  present a l g f - algebraMap k (Q k a l) (ε f)
abbrev obs (a : I → H) (l : Bool) (g : M k) (sel : ι → I × I) (i : ι) :=
  shift a l g (MvPolynomial.X (sel i))
theorem shift_mem (ha : ∀ x, x ∈ Set.range a ↔ wt x) (hg : pt (C k a l) g)
    (f : R k) : shift a l g f ∈ RingHom.ker (ptMap hg) := by
  rw [RingHom.mem_ker,shift,map_sub,pres_at ha hg,AlgHom.commutes];exact sub_self _
set_option maxHeartbeats 800000 in
theorem chart (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hg : pt (C k a l) g) {sel : ι → I × I}
    (hs : ∀ Y ∈ tang (C k a l), (∀ i, coord Y (sel i) = 0) → Y = 0) :
    ArtB.Chart k (RingHom.ker (ptMap hg)) (obs a l g sel) := by
  refine ⟨fun i => shift_mem ha hg _,fun x => ⟨ptMap hg x,?_⟩,?_⟩
  · rw [RingHom.mem_ker,map_sub,AlgHom.commutes];exact sub_self _
  let p := RingHom.ker (ptMap hg)
  let U := Ideal.span (Set.range (obs a l g sel)) ⊔ p^2
  intro x hx
  change x ∈ U.restrictScalars k
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U.restrictScalars k),Submodule.mem_dualCoannihilator]
  intro φ hφ
  have hu : ∀ z ∈ U, φ z = 0 := fun z hz => ((Submodule.mem_dualAnnihilator φ).mp hφ) z hz
  let δ := shift a l g
  let Y : M k := of fun i j => φ (δ (gen k i j))
  have hd (f : R k) : df Y f = φ (δ f) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [df_C]
      simp [δ,shift,present,ε]
    | add x y hx hy =>
      rw [df_add,hx,hy,show δ (x+y) = δ x + δ y by simp only [δ,shift,map_add];ring,map_add]
    | mul_X x i hx =>
      let z : R k := MvPolynomial.X i
      have hz : df Y z = φ (δ z) := df_gen Y i.1 i.2
      have hm : φ (δ x * δ z) = 0 := by
        apply hu
        apply le_sup_right (a := Ideal.span (Set.range (obs a l g sel))) (b := p^2)
        rw [pow_two]
        exact Ideal.mul_mem_mul (shift_mem ha hg _) (shift_mem ha hg _)
      have hi : δ (x*z) = δ x*δ z + ε z • δ x + ε x • δ z := by
        have hm (c : k) (u : Q k a l) : c • u = algebraMap k (Q k a l) c * u := Algebra.smul_def c u
        rw [hm,hm];simp only [δ,shift,map_mul];ring
      change df Y (x*z) = φ (δ (x*z))
      rw [df_mul,hx,hz,hi,map_add,map_add,hm,map_smul,map_smul,zero_add,smul_eq_mul,
        smul_eq_mul,mul_comm (ε z)]
  have ht : Y ∈ tang (C k a l) := by
    apply mem_tang.mpr
    intro f hf
    have ho : ε f = 0 := C_one k ha l f hf
    have ht : present a l g f = 0 := trans_pt hinj ha hg f hf
    rw [hd];simp [δ,shift,ho,ht]
  have hy : Y = 0 := hs Y ht (fun i => hu _ (show obs a l g sel i ∈ U from
    (show Ideal.span (Set.range (obs a l g sel)) ≤ U from le_sup_left)
      (Ideal.subset_span ⟨i,rfl⟩)))
  obtain ⟨f,rfl⟩ := present_surj ha hg x
  rw [RingHom.mem_ker,pres_at ha hg] at hx
  have hh := hd f
  rw [hy,show δ f = present a l g f by simp [δ,shift,hx]] at hh
  rw [← hh];simp [df,coord]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [Infinite k] {a : I → H} {l : Bool}
abbrev TorI (l : Bool) := Fin 4 ⊕ Fin (if l then 1 else 0)
abbrev Axis (l : Bool) := TorI l ⊕ (Dir ⊕ Fin 26)
def torPt {l : Bool} : TorI l → H := Sum.elim freePt (fun _ => d 0)
def select (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) : Axis l → I × I :=
  Sum.elim (fun i => (idx a (torPt i),idx a (torPt i))) (Sum.elim
    (fun i => (pick_edge ha (dir_root i)).choose) (fun i => (idx a b,idx a (b-q i.succ))))
theorem axis_inj (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (Y : M k) (hY : Y ∈ tang (C k a l)) (hz : ∀ i, coord Y (select ha l i) = 0) : Y = 0 := by
  have hL := tang_L.mpr ⟨hY,C_block hinj ha hY (fun i => hz (.inr (.inr i)))⟩
  ext i j
  by_cases h : i = j
  · subst j
    obtain ⟨c,hc,hv⟩ := L_v hinj ha hL
    have hd := dv_d hinj ha (L_J hL) hv
    have he : c = 0 := by
      cases l
      · exact hc rfl
      · exact (hd 0).symm.trans (hz (.inl (.inr ⟨0,by decide⟩)))
    exact diag_zero hinj ha (L_J hL) (fun m => (hd m).trans he)
      (fun m => hz (.inl (.inl m))) i
  change Y i j = 0
  by_contra hy
  have hl := L_support hinj ha hL h hy
  obtain ⟨m,hm⟩ := dir_cover (lift_root hl)
  have hp := (pick_edge ha (dir_root m)).choose_spec
  have hp2 := (show ∀ β γ x, β = γ → lift γ x → lift β x from fun β γ x h ht => h.symm ▸ ht) _ _ _ hm hp
  exact hy ((lift_same hinj ha hL hl hp2).trans (hz (.inr (.inl m))))
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S ι : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
def near (N : Ideal S) (U : M S) := ∀ p, coord (U-1) p ∈ N
theorem near_mul {N : Ideal S} {U V : M S} (hu : near N U) (hv : near N V) :
    near N (U*V) ∧ ∀ p, coord (U*V-1) p - (coord (U-1) p + coord (V-1) p) ∈ N^2 := by
  have he (p : I × I) : coord (U*V-1) p - (coord (U-1) p + coord (V-1) p) ∈ N^2 := by
    change ((U*V-1)-((U-1)+(V-1))) p.1 p.2 ∈ _
    rw [show U*V-1-((U-1)+(V-1)) = (U-1)*(V-1) by rw [sub_mul,mul_sub,one_mul,mul_one];abel,Matrix.mul_apply,pow_two]
    exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_mul (hu (p.1,i)) (hv (i,p.2)))
  refine ⟨fun p => ?_,he⟩
  have h : N^2 ≤ N := by rw [pow_two];exact Ideal.mul_le_left
  simpa using N.add_mem (h (he p)) (N.add_mem (hu p) (hv p))
def leftC (k : Type) [Field k] [Algebra k S] (a : I → H) (l : Bool) (U : M S) :=
  ∀ V : M S, pt (C k a l) V → pt (C k a l) (U*V)
theorem left_make (ha : ∀ x, x ∈ Set.range a ↔ wt x) {U : M S}
    (h : ∀ V : M S, pt (J k a) V → pt (J k a) (U*V))
    {c e : S} (hc : l = false → c = 1) (hv : U.mulVec (v S a) = c • v S a)
    (hb : U.mulVec (B S a) = e • B S a) : leftC k a l U := by
  intro V hV
  rw [pt_C ha,pt_A ha] at hV ⊢
  obtain ⟨⟨hj,y,hy,hyv⟩,z,hzb⟩ := hV
  refine ⟨⟨h _ hj,y*c,fun hl => by rw [hc hl,hy hl,mul_one],?_⟩,z*e,?_⟩
  · rw [← mulVec_mulVec,hyv,mulVec_smul,hv,smul_smul]
  · rw [← mulVec_mulVec,hzb,mulVec_smul,hb,smul_smul]
theorem one_C (k : Type) [Field k] [Algebra k S] (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) : pt (C k a l) (1 : M S) := by
  intro f hf
  have h := congrArg (algebraMap k S) (C_one k ha l f hf)
  rw [ev_map,map_one,map_zero] at h
  exact h
def arcs (k : Type) [Field k] [Algebra k S] (a : I → H) (l : Bool) (N : Ideal S)
    (sel : ι → I × I) (t : S) (i : ι) :=
  ∃ U : M S, leftC k a l U ∧ near N U ∧
    ∀ j, coord (U-1) (sel j) - (if i=j then t else 0) ∈ N^2
theorem combine [Fintype ι] (k : Type) [Field k] [Algebra k S]
    (ha : ∀ x, x ∈ Set.range a ↔ wt x) {N : Ideal S} {sel : ι → I × I} {t : ι → S}
    (hs : ∀ i, arcs k a l N sel (t i) i) :
    ∃ U : M S, pt (C k a l) U ∧ near N U ∧ ∀ j, coord (U-1) (sel j) - t j ∈ N^2 := by
  suffices ∀ s : Finset ι, ∃ U : M S, pt (C k a l) U ∧ near N U ∧
      ∀ j, coord (U-1) (sel j) - (if j ∈ s then t j else 0) ∈ N^2 by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_C k ha l,by simp [near,coord],by simp [coord]⟩
  | @insert i s hi ih =>
    obtain ⟨U,hU,hu,he⟩ := hs i
    obtain ⟨V,hV,hv,hf⟩ := ih
    obtain ⟨hm,hd⟩ := near_mul hu hv
    refine ⟨U*V,hU _ hV,hm,fun j => ?_⟩
    have h := (N^2).add_mem (hd (sel j)) ((N^2).add_mem (he j) (hf j))
    rw [sub_add_sub_comm,sub_add_sub_cancel] at h
    by_cases hij : i = j
    · subst j;simpa [hi] using h
    · simpa [hij,Ne.symm hij] using h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
theorem Xmap (k : Type) [Field k] [Algebra k S] (a : I → H) (r : H) (t : S) (x : I → k) :
    (X a r t).mulVec (algebraMap k S ∘ x) = algebraMap k S ∘ x +
        t • (algebraMap k S ∘ (e k a r).mulVec x) := by
  rw [mapN (k:=k),add_mulVec,one_mulVec,smul_mulVec,map_action];rfl
theorem Xfix {x : I → k} {y : I → S} (h : algebraMap k S ∘ x = y)
    {r : H} (he : (e k a r).mulVec x = 0) (t : S) : (X a r t).mulVec y = y := by
  rw [← h,Xmap,he,show algebraMap k S ∘ (0 : I → k) = 0 by funext i;simp,smul_zero,add_zero]
theorem Xvec {x z : I → k} {y u : I → S} (h : algebraMap k S ∘ x = y)
    (hu : algebraMap k S ∘ z = u) {r : H} (he : (e k a r).mulVec x = z) (t : S) :
    (X a r t).mulVec y = y + t • u := by rw [← h,Xmap,he,hu]
def linearAt (N : Ideal S) (U : M S) (t : S) (Y : M k) :=
  near N U ∧ ∀ p, coord (U-1) p - t * algebraMap k S (coord Y p) ∈ N^2
variable {N : Ideal S} {t : S}
theorem Xlinear (k : Type) [Field k] [Algebra k S] (a : I → H) (r : H) (ht : t ∈ N) :
    linearAt N (X a r t) t (e k a r) := by
  rw [mapN (k:=k)]
  constructor
  · intro p;rw [add_sub_cancel_left];exact Ideal.mul_mem_right _ _ ht
  · intro p;rw [add_sub_cancel_left]
    change t * algebraMap k S (coord (e k a r) p) - _ ∈ _
    rw [sub_self];exact Ideal.zero_mem _
theorem linearAt.mul {U V : M S} {Y Z : M k}
    (hu : linearAt N U t Y) (hv : linearAt N V t Z) : linearAt N (U*V) t (Y+Z) := by
  obtain ⟨hm,hd⟩ := near_mul hu.1 hv.1
  refine ⟨hm,fun p => ?_⟩
  have h := (N^2).add_mem (hd p) ((N^2).add_mem (hu.2 p) (hv.2 p))
  rw [sub_add_sub_comm,sub_add_sub_cancel,← mul_add,← map_add] at h
  exact h
variable [CharP k 2] [Infinite k]
theorem pairCurve (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) {r s : H} (hr : levi r) (hs : levi s)
    (hb : (e k a r).mulVec (B k a) = 0) (hc : (e k a s).mulVec (B k a) = 0)
    {x : I → k} (hv : (e k a r).mulVec (v k a) = x)
    (hw : (e k a s).mulVec (v k a) = x) (hx : (e k a r).mulVec x = 0)
    (t : S) : leftC k a l (X a r t * X a s t) := by
  apply left_make ha (c:=1) (e:=1) _ (fun _ => rfl)
  · rw [one_smul,← mulVec_mulVec,Xvec v_alg rfl hw,mulVec_add,mulVec_smul,
      Xvec v_alg rfl hv,Xfix rfl hx,add_assoc]
    have h2 (u : I → S) : u + u = 0 := by funext i;exact twice (k:=k) (u i)
    rw [h2,add_zero]
  · rw [one_smul,← mulVec_mulVec,Xfix B_alg hc,Xfix B_alg hb]
  · intro V hV;rw [mul_assoc];exact translate hr (translate hs hV _) _
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
variable {N : Ideal S} {t : S}
theorem applyArc {U : M S} {Y : M k} {sel : Axis l → I × I} {i : Axis l}
    (h : leftC k a l U) (hl : linearAt N U t Y)
    (hy : ∀ j, coord Y (sel j) = if i=j then 1 else 0) :
    arcs k a l N sel t i := by
  refine ⟨U,h,hl.1,fun j => ?_⟩
  have he := hl.2 (sel j)
  rw [hy] at he
  split at he <;> simp_all only [map_zero,map_one,mul_one,mul_zero,if_true,if_false]
theorem pos_dot (ha : ∀ x, x ∈ Set.range a ↔ wt x) (j : Fin 27) :
    dot (a (idx a b)-a (idx a (b-q j))) b = 4 := by
  rw [idx_eq ha wt_b,idx_eq ha (wt_bq j),sub_sub_cancel,(q_valid j).2]
variable [CharP k 2] [Infinite k]
theorem singleCurve (k : Type) [Field k] [Infinite k] [Algebra k S]
    (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) {r : H} (hr : levi r)
    (hb : (e k a r).mulVec (B k a) = 0) (hv : (e k a r).mulVec (v k a) = 0)
    (t : S) : leftC k a l (X a r t) := by
  apply left_make ha (c:=1) (e:=1) (fun V h => translate hr h _) (fun _ => rfl)
  · rw [one_smul,Xfix v_alg hv]
  · rw [one_smul,Xfix B_alg hb]
theorem rowArc (k : Type) [Field k] [CharP k 2] [Infinite k] [Algebra k S]
    (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (ht : t ∈ N) (i : Dir) :
    arcs k a l N (select ha l) t (.inr (.inl i)) := by
  have hy (j : Axis l) : coord (row k a (dir i)) (select ha l j) =
      if (.inr (.inl i) : Axis l)=j then 1 else 0 := by
    rcases j with j|j|j
    · simp [select,coord,row,levi,rt,dot]
    · obtain ⟨hr,hb,he⟩ := (pick_edge ha (dir_root j)).choose_spec
      simp [select,coord,row,hr,hb,he,dir_inj.eq_iff,eq_comm]
    · simp [select,coord,row,pos_dot ha]
  suffices ∃ U : M S, leftC k a l U ∧ linearAt N U t (row k a (dir i)) by
    obtain ⟨U,h,hl⟩ := this;exact applyArc h hl hy
  rcases i with n|n
  · have hx := (sec_valid n).1
    obtain ⟨i,j,m,hij,_,_,hi,hj,_⟩ := sec_pair hx
    obtain ⟨hr,hb,_⟩ := lift_sec hx hi
    obtain ⟨hs,hc,_⟩ := lift_sec hx hj
    change ∃ U : M S, leftC k a l U ∧ linearAt N U t (row k a (cut (sec n)))
    rw [row_pair (is_pair hx hij hi hj)]
    refine ⟨_,pairCurve hinj ha l hr hs (e_B hinj ha hr hb) (e_B hinj ha hs hc)
      (sec_act hinj ha hx hi) (sec_act hinj ha hx hj) ?_ t,(Xlinear k a _ ht).mul (Xlinear k a _ ht)⟩
    rw [e_w hinj ha _ hx.1,e_miss ha hx.1 hr (by rw [dot_sub',hx.1.1.1,hi];decide)]
  · obtain ⟨hr,hb,_,he⟩ := long_valid n
    change ∃ U : M S, leftC k a l U ∧ linearAt N U t (row k a (cut (long n)))
    rw [row_one (fun _ => long_lift n)]
    refine ⟨_,singleCurve k ha l hr (e_B hinj ha hr hb) ?_ t,Xlinear k a _ ht⟩
    have hw (i : Fin 3) : w k a (d i+long n) = 0 :=
      e_miss ha (wt_d i) hr (by rw [dot_symm,he];decide)
    rw [w_sum,mulVec_add,mulVec_add,e_w hinj ha _ (wt_d 0),e_w hinj ha _ (wt_d 1),
      e_w hinj ha _ (wt_d 2),hw,hw,hw,add_zero,add_zero]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
variable {N : Ideal S} {t : S}
theorem pos_zero (ha : ∀ x, x ∈ Set.range a ↔ wt x) (r : Fin 27)
    (i : TorI l ⊕ Dir) : coord (e k a (q r)) (select ha l (Sum.map id Sum.inl i)) = 0 := by
  suffices ∀ p : I × I, dot (a p.1-a p.2) b = 0 → coord (e k a (q r)) p = 0 by
    apply this
    cases i with
    | inl i => simp [select,dot]
    | inr j => exact (pick_edge ha (dir_root j)).choose_spec.2.1
  intro p hp
  have hn : a p.1 ≠ a p.2 + q r := by
    intro he
    rw [he,add_sub_cancel_left,(q_valid r).2] at hp
    contradiction
  simp [coord,e,E,hn]
theorem posArc (k : Type) [Field k] [CharP k 2] [Infinite k] [Algebra k S]
    (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (ht : t ∈ N) (i : Fin 26) :
    arcs k a l N (select ha l) t (.inr (.inr i)) := by
  have hm : b - q 0 ∈ Set.range d := ⟨1,by decide⟩
  have hz (r : Fin 27) (p : TorI l ⊕ Dir) := pos_zero (k:=k) ha r p
  by_cases h : b - q i.succ ∈ Set.range d
  · apply applyArc (pairCurve hinj ha l (q_valid i.succ).1 (q_valid 0).1
      (qB (k:=k) hinj ha _) (qB hinj ha _) (x:=B k a)
      (by rw [qv hinj ha,ite_eq_left h]) (by rw [qv hinj ha,ite_eq_left hm]) (qB hinj ha _) t)
      ((Xlinear k a _ ht).mul (Xlinear k a _ ht))
    rintro (j|j|j)
    · exact (congrArg₂ (· + ·) (hz i.succ (.inl j)) (hz 0 (.inl j))).trans (add_zero _)
    · exact (congrArg₂ (· + ·) (hz i.succ (.inr j)) (hz 0 (.inr j))).trans (add_zero _)
    · change qt a (e k a (q i.succ)) j.succ + qt a (e k a (q 0)) j.succ = _
      simp [qt_e ha,Ne.symm (Fin.succ_ne_zero j)]
  · apply applyArc (singleCurve k ha l (q_valid i.succ).1 (qB hinj ha _)
      (by rw [qv hinj ha,ite_eq_right h]) t) (Xlinear k a _ ht)
    rintro (j|j|j)
    · exact hz i.succ (.inl j)
    · exact hz i.succ (.inr j)
    · change qt a (e k a (q i.succ)) j.succ = _
      simp [qt_e ha]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {r z : H}
def flipX (a : I → H) (r : H) (u : Sˣ) :=
  X a r (u:S) * X a (-r) (↑(u⁻¹):S) * X a r (u:S)
def spin (a : I → H) (r : H) (u : Sˣ) := flipX a r u * flipX a r (1:Sˣ)
theorem flipJ [Infinite k] (hr : levi r) (u : Sˣ) {V : M S} (hv : pt (J k a) V) :
    pt (J k a) (flipX a r u * V) := by
  rw [flipX,mul_assoc,mul_assoc];exact translate hr (translate (levi_neg hr) (translate hr hv _) _) _
theorem spinJ [Infinite k] (hr : levi r) (u : Sˣ) {V : M S} (hv : pt (J k a) V) :
    pt (J k a) (spin a r u * V) := by rw [spin,mul_assoc];exact flipJ hr _ (flipJ hr _ hv)
theorem flip_pair (k : Type) [Field k] [CharP k 2] [Algebra k S]
    (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hz : wt z) (hr : levi r) (h : dot z r = -4) (u : Sˣ) :
    (flipX a r u).mulVec (W S a z) = (u:S) • W S a (z+r) ∧
    (flipX a r u).mulVec (W S a (z+r)) = (↑(u⁻¹):S) • W S a z := by
  have hz' := (wt_add hz hr).mpr h
  have he : dot (z+r) r = 4 := by rw [dot_add,h,hr.1.1];decide
  have A (s : S) := Xvec (W_map k z) (W_map k (z+r)) (e_w hinj ha r hz) s
  have B (s : S) := Xfix (W_map k z)
    ((e_w hinj ha (-r) hz).trans (e_miss ha hz (levi_neg hr) (by rw [dot_neg',h];decide))) s
  have C (s : S) := Xfix (W_map k (z+r))
    ((e_w hinj ha r hz').trans (e_miss ha hz' hr (by rw [he];decide))) s
  have D (s : S) := Xvec (W_map k (z+r)) (W_map k z)
    ((e_w hinj ha (-r) hz').trans (by rw [add_neg_cancel_right])) s
  have h2 (v : I → S) : v+v = 0 := by funext i;exact twice (k:=k) (v i)
  constructor
  · rw [flipX,← mulVec_mulVec,← mulVec_mulVec,A,mulVec_add,B,mulVec_smul,D,smul_add,
      smul_smul,Units.mul_inv,one_smul,add_left_comm,h2,add_zero,mulVec_smul,C]
  · rw [flipX,← mulVec_mulVec,← mulVec_mulVec,C,D,mulVec_add,C,mulVec_smul,A,smul_add,
      smul_smul,Units.inv_mul,one_smul,add_left_comm,h2,add_zero]
theorem spinW (k : Type) [Field k] [CharP k 2] [Algebra k S]
    (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hz : wt z) (hr : levi r) (u : Sˣ) :
    (spin a r u).mulVec (W S a z) = (↑(u ^ (dot z r / 4)):S) • W S a z := by
  rw [spin,← mulVec_mulVec]
  rcases wt_string hz hr with h|h|h
  · have hw := (wt_add hz (levi_neg hr)).mpr (by rw [dot_neg',h])
    have he : dot (z + -r) r = -4 := by rw [dot_add,dot_neg,h,hr.1.1];decide
    have hh (s : Sˣ) := flip_pair k hinj ha hw hr he s
    simp only [neg_add_cancel_right] at hh
    rw [(hh 1).2,inv_one,Units.val_one,one_smul,(hh u).1,h,show (4:ℤ)/4 = 1 by decide,zpow_one]
  · have A (s : S) := Xfix (W_map k z)
      ((e_w hinj ha r hz).trans (e_miss ha hz hr (by rw [h];decide))) s
    have B (s : S) := Xfix (W_map k z)
      ((e_w hinj ha (-r) hz).trans (e_miss ha hz (levi_neg hr) (by rw [dot_neg',h];decide))) s
    simp only [flipX,← mulVec_mulVec,A,B,h,Int.zero_ediv,zpow_zero,Units.val_one,one_smul]
  · rw [(flip_pair k hinj ha hz hr h (1:Sˣ)).1,Units.val_one,one_smul,
      (flip_pair k hinj ha hz hr h u).2,h,show (-4:ℤ)/4 = -1 by decide,zpow_neg_one]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool} {z : H}
def spins (a : I → H) (L : List H) (u : Sˣ) := (L.map fun r => spin a r u).prod
def degree (L : List H) (z : H) := (L.map fun r => dot z r / 4).sum
theorem spinsJ [Infinite k] {L : List H} (hl : ∀ r ∈ L, levi r) (u : Sˣ)
    {V : M S} (hv : pt (J k a) V) : pt (J k a) (spins a L u * V) := by
  induction L with
  | nil => simpa [spins]
  | cons r L ih =>
    rw [spins,List.map_cons,List.prod_cons,mul_assoc]
    exact spinJ (hl r (by simp)) _ (ih (fun x hx => hl x (by simp [hx])))
theorem spinsW (k : Type) [Field k] [CharP k 2] [Algebra k S]
    (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (hz : wt z) {L : List H} (hl : ∀ r ∈ L, levi r) (u : Sˣ) :
    (spins a L u).mulVec (W S a z) = (↑(u ^ (degree L z)):S) • W S a z := by
  induction L with
  | nil => simp [spins,degree]
  | cons r L ih =>
    rw [show spins a (r::L) u = spin a r u * spins a L u by simp [spins],
      ← mulVec_mulVec,ih (fun x hx => hl x (by simp [hx])),mulVec_smul,
      spinW k hinj ha hz (hl r (by simp)),smul_smul]
    simp only [degree,List.map_cons,List.sum_cons,zpow_add,Units.val_mul,mul_comm]
def torRoots : Fin 5 → List H := ![
  [![2,0,0,-2,0,0,0,0]], [![0,2,0,-2,0,0,0,0]], [![0,0,2,-2,0,0,0,0]],
  [![2,0,0,2,0,0,0,0],![-2,0,0,2,0,0,0,0]],
  [![-2,-2,0,0,0,0,0,0],![0,0,-2,2,0,0,0,0],q 0,
    ![2,0,0,0,0,2,0,0],![-2,0,0,0,0,2,0,0]]]
def torLabel : TorI l → Fin 5 := Sum.elim Fin.castSucc (fun _ => 4)
def torWeight (i : Fin 5) := if h : i.val < 4 then freePt ⟨i.val,h⟩ else d 0
theorem torValid (i : Fin 5) : ∀ r ∈ torRoots i, levi r := by
  fin_cases i <;> simp [torRoots] <;> unfold levi rt dot <;> decide
theorem torD (i : Fin 5) (j : Fin 3) :
    degree (torRoots i) (d j) = if i=4 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide
set_option maxHeartbeats 800000 in
theorem torEntry (i j : Fin 5) :
    degree (torRoots i) (torWeight j) = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide
theorem torLabel_inj : Function.Injective (torLabel (l:=l)) := by
  intro i j h
  cases l <;>
    rcases i with i|i <;> rcases j with j|j <;> simp [torLabel,Fin.ext_iff] at * <;>
      omega
theorem torMatch (i : TorI l) : torWeight (torLabel i) = torPt i := by
  cases i with
  | inl i => simp [torWeight,torLabel,torPt,i.isLt]
  | inr i => rfl
theorem torWt (i : TorI l) : wt (torPt i) := by
  rw [← torMatch];generalize torLabel i = j
  unfold wt rt dot;fin_cases j <;> decide
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
variable {N : Ideal S} {t : S}
theorem powNear {u : Sˣ} (hu : (u:S) - 1 ∈ N) (n : ℤ) : (↑(u^n):S) - 1 ∈ N := by
  let f := (Ideal.Quotient.mk N).toMonoidHom
  have h : Units.map f u = 1 := Units.ext ((Ideal.Quotient.eq.mpr hu).trans (map_one _))
  apply Ideal.Quotient.eq.mp
  change f (↑(u^n):S) = f 1
  rw [← Units.coe_map,map_zpow,h,one_zpow,Units.val_one,map_one]
theorem torArc (k : Type) [Field k] [CharP k 2] [Infinite k] [Algebra k S]
    (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (ht : t ∈ N) (hnt : IsNilpotent t) (i : TorI l) :
    arcs k a l N (select ha l) t (.inl i) := by
  obtain ⟨u,hu⟩ := hnt.isUnit_one_add
  let L := torRoots (torLabel i)
  let U := spins a L u
  let c : S := ↑(u ^ (if torLabel i=4 then (1:ℤ) else 0))
  have hw {z : H} (hz : wt z) :
      U.mulVec (W S a z) = (↑(u ^ (degree L z)):S) • W S a z :=
    spinsW k hinj ha hz (torValid _) u
  have hd (j : Fin 3) : U.mulVec (W S a (d j)) = c • W S a (d j) := by
    rw [hw (wt_d j),show degree L (d j) = _ from torD _ j]
  have hc : l = false → c = 1 := by
    intro h
    have he : torLabel i ≠ 4 := by
      rcases i with i|i
      · simp [torLabel,Fin.ext_iff];omega
      · have he : (if l=true then 1 else 0 : ℕ) = 0 := by simp [h]
        have hh := i.isLt;omega
    simp [c,he]
  have huC : leftC k a l U := by
    apply left_make ha (fun V hV => spinsJ (torValid _) u hV) hc (e:=↑(u ^ (degree L b)))
    · rw [W_sum,mulVec_add,mulVec_add,hd,hd,hd,smul_add,smul_add]
    · exact hw wt_b
  have hen {z : H} (hz : wt z) (p : I) : U p (idx a z) =
      (↑(u ^ (degree L z)):S) * (if p=idx a z then 1 else 0) := by
    rw [← mul_W hinj ha hz U p,hw hz,W_basis hinj ha hz,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  have he (p j : I) : U p j =
      (↑(u ^ (degree L (a j))):S) * (if p=j then 1 else 0) := by
    simpa only [idx_a hinj] using hen ((ha _).mp (Set.mem_range_self j)) p
  refine ⟨U,huC,?_,?_⟩
  · rintro ⟨p,j⟩
    simp only [coord,Matrix.sub_apply,he,Matrix.one_apply]
    split
    · rw [mul_one];exact powNear (u:=u) (by rw [hu,add_sub_cancel_left];exact ht) _
    · simp
  have hoff {p j : I} (h : p ≠ j) : (U-1) p j = 0 := by simp [he,Matrix.one_apply,h]
  rintro (j|j|j)
  · have he' : degree L (torPt j) = if i=j then 1 else 0 := by
      rw [← torMatch];simp [L,torEntry,torLabel_inj.eq_iff]
    simp only [coord,select,Sum.elim_inl,Matrix.sub_apply,hen (torWt j),he',
      Matrix.one_apply_eq,ite_true,mul_one,Sum.inl.injEq]
    split <;> simp [hu]
  · let p := (pick_edge ha (dir_root j)).choose
    have h : p.1 ≠ p.2 := by
      have he : dot (a p.1-a p.2) (a p.1-a p.2) = 8 := (pick_edge ha (dir_root j)).choose_spec.1.1.1
      intro heq;rw [heq,sub_self] at he;simp [dot] at he
    change (U-1) p.1 p.2 - _ ∈ _
    simp [hoff h]
  · have h : idx a b ≠ idx a (b-q j.succ) := by
      have he := pos_dot ha j.succ
      intro heq;rw [heq,sub_self] at he;simp [dot] at he
    simp [coord,select,hoff h]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H} {l : Bool}
variable [CharP k 2] [Infinite k]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem jet_map (ha : ∀ x, x ∈ Set.range a ↔ wt x) {g : M k}
    (hg : pt (C k a l) g) {U : M S} (hu : pt (C k a l) U)
    {N : Ideal S} (hn : near N U) :
    ∃ f : Q k a l →ₐ[k] S, (∀ x ∈ RingHom.ker (ptMap hg), f x ∈ N) ∧
      ∀ i, f (obs a l g (select ha l) i) = coord (U-1) (select ha l i) := by
  let f := ptMap (C_right ha hu hg)
  have hm : f.toRingHom.mapMatrix (trans a l g) = U := by
    unfold f
    rw [trans_eval,mul_assoc,← map_mul,(J_inv ha (C_J ha hg)).1,map_one,mul_one]
  let F := f.comp (present a l g)
  let G := (Algebra.ofId k S).comp (ptMap hg) |>.comp (present a l g)
  have he (i : I × I) : F (MvPolynomial.X i) - G (MvPolynomial.X i) = coord (U-1) i := by
    have he1 : F (MvPolynomial.X i) = coord U i := by
      rw [show F = f.comp (present a l g) from rfl,AlgHom.comp_apply,present,MvPolynomial.aeval_X]
      exact congrArg (fun m : M S => coord m i) hm
    rw [he1]
    have he2 : G (MvPolynomial.X i) = coord (1:M S) i := by
      change algebraMap k S (ptMap hg (present a l g (MvPolynomial.X i))) = _
      rw [pres_at ha hg,ε,MvPolynomial.eval_X]
      simp [coord,Matrix.one_apply,apply_ite (algebraMap k S)]
    rw [he2];rfl
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := present_surj ha hg x
    have h := ArtB.diff_const (f:=F) (g:=G) (q:=N) (fun i => by rw [he];exact hn i) z
    have h0 : G z = 0 := by
      change algebraMap k S (ptMap hg (present a l g z)) = 0
      rw [RingHom.mem_ker] at hx;rw [hx,map_zero]
    rw [h0,sub_zero] at h;exact h
  · intro i
    rw [obs,shift,map_sub,AlgHom.commutes,← pres_at ha hg]
    exact he _
set_option maxHeartbeats 800000 in
theorem smooth (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {g : M k} (hg : pt (C k a l) g) :
    ArtB.lifts k (RingHom.ker (ptMap hg)) (obs a l g (select ha l)) := by
  intro m
  let N := ArtB.N (Axis l) k m
  let t := fun i => ArtB.π (Axis l) k m (MvPolynomial.X i)
  have ht (i : Axis l) : t i ∈ N := Ideal.mem_map_of_mem _ (ArtB.X_mem _)
  have hn (i : Axis l) : IsNilpotent (t i) := by
    have h := Ideal.pow_mem_pow (ht i) m
    unfold N at h;rw [ArtB.nilN,Submodule.mem_bot] at h
    exact ⟨m,h⟩
  have hs (i : Axis l) : arcs k a l N (select ha l) (t i) i := by
    rcases i with i|i|i
    · exact torArc k hinj ha l (ht _) (hn _) i
    · exact rowArc k hinj ha l (ht _) i
    · exact posArc k hinj ha l (ht _) i
  obtain ⟨U,hu,hv,he⟩ := combine k ha hs
  obtain ⟨f,hf,hd⟩ := jet_map ha hg hu hv
  exact ⟨f,hf,fun i => by rw [hd];exact he i⟩
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] [Infinite k] {a : I → H}
theorem geometry (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] [Infinite k]
    (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    (A k a l).radical = C k a l ∧
    ringKrullDim (Q k a l) = (↑((78 + (if l then 1 else 0) : ℕ) : ENat) : WithBot ENat) := by
  have h (g : M k) (hg : pt (C k a l) g) :=
    And.intro (chart hinj ha hg (axis_inj hinj ha)) (smooth hinj ha hg)
  have h0 := h 1 (C_one k ha l)
  obtain ⟨hDim,hRed⟩ := ArtB.global (k:=k) (A:=Q k a l) (ι:=Axis l)
    ⟨_,_,h0⟩ (by
      intro p hp
      obtain ⟨g,hg,rfl⟩ := closed_point p hp
      exact ⟨_,h g hg⟩)
  rw [show Fintype.card (Axis l) = 78 + (if l then 1 else 0) by cases l <;> simp [Axis,TorI,Dir]] at hDim
  refine ⟨le_antisymm ?_ ?_,hDim⟩
  · rintro f ⟨m,hm⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hRed
    refine ⟨m,?_⟩
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact (show A k a l ≤ C k a l from le_sup_left) hm
  · rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K:=k)]
    intro f hf
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro x hx
    let g : M k := of fun i j => x (i,j)
    have hg : pt (A k a l) g := MvPolynomial.mem_zeroLocus_iff.mp hx
    obtain ⟨⟨s,V⟩,⟨hs,hV,he⟩,_⟩ := (layer_two hinj ha l g).mp hg
    change s^2 = 0 at hs
    have hz : s = 0 := by rw [pow_two] at hs; exact mul_self_eq_zero.mp hs
    have hX (r : H) : X a r (0:k) = 1 := by rw [XX,zero_smul,add_zero]
    change n a s * V = g at he
    rw [hz,n,hX,hX,hX,one_mul,one_mul,one_mul] at he
    have ht : pt (C k a l) g := by rw [← he];exact hV
    exact ht f hf
end
end ThreeB
