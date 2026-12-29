import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D039
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D040
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open Module NumberField
lemma extend_character {A B:Type} [AddCommGroup A] [AddCommGroup B]
  (f:A →+B) (χ:A →+UnitAddCircle) (h: ∀a,f a=0→χ a=0):
  ∃ψ:B →+UnitAddCircle, ∀a,ψ (f a)= χ a:=by
 let u:=QuotientAddGroup.lift f.ker χ (fun _=>h _)
 have:=(Baer.of_divisible UnitAddCircle).injective
 obtain ⟨v,hv⟩:=Injective.out (QuotientAddGroup.kerLift f).toIntLinearMap
  (QuotientAddGroup.kerLift_injective f) u.toIntLinearMap
 exact ⟨v.toAddMonoidHom,fun a=>hv (a:A ⧸ f.ker)⟩
section normed
variable {E:Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
lemma detect_one (x:E) (hx:2≤ ‖x‖) (c:UnitAddCircle):
   ∃ψ:E →+UnitAddCircle,ψ x=c∧ ∀y, ‖ψ y‖ ≤ ‖y‖ /2:=by
 obtain ⟨g,hg,hxg⟩:=exists_dual_vector ℝ x (by linarith only [hx])
 change g x= ‖x‖ at hxg
 let r:ℝ:=AddCircle.equivIco 1 0 c
 have hr:0≤r∧r<0+1:=(AddCircle.equivIco 1 0 c).property
 let u:=r/ ‖x‖
 refine ⟨res.comp ((AddMonoidHom.mulLeft u).comp g.toLinearMap.toAddMonoidHom), ?_, ?_⟩
 · change res (u*g x)=_
   rw [hxg,show u* ‖x‖ =r from by exact div_mul_cancel₀ _ (by linarith only [hx])]
   exact AddCircle.coe_equivIco
 intro y
 have h:=g.le_opNorm y;rw [Real.norm_eq_abs,hg] at h
 apply (norm_res (u*g y)).trans
 rw [abs_mul,abs_of_nonneg (by exact div_nonneg hr.1 (norm_nonneg x):0≤u)]
 have:u≤1/2:=by unfold u;rw [div_le_iff₀ (by linarith)];linarith only [hr.2,hx]
 linarith only [mul_le_mul_of_nonneg_right this (abs_nonneg (g y)),h]
lemma extend_spaced {A:Type} [AddCommGroup A] [FiniteDimensional ℝ E]
   (n:ℕ) (hn:finrank ℝ E≤n)
   (f:A →+E) (χ:A →+UnitAddCircle)
   (h: ∀a, ‖f a‖ <16^n→f a=0∧χ a=0):
   ∃ψ:E →+UnitAddCircle,(∀a,ψ (f a)= χ a)∧ ∀y, ‖ψ y‖ ≤ ‖y‖ :=by
 induction n using Nat.strong_induction_on generalizing E χ with
 | ind n ih=>
 by_cases trivial: ∀a,f a=0
 · exact ⟨0,fun a=>(h a (by rw [trivial,norm_zero];(first | linarith | positivity | ring_nf<;>linarith))).2.symm,fun y=>by simp⟩
 push Not at trivial
 let R:={r | ∃a,f a≠0∧r= ‖f a‖}
 let d:=sInf R
 have low: ∀r∈R,16^n≤r:=by
   rintro _ ⟨a,ha,rfl⟩
   exact not_lt.mp fun hh=>ha (h a hh).1
 have ne:R.Nonempty:=⟨_,trivial.choose,trivial.choose_spec,rfl⟩
 have hd:16^n≤d:=le_csInf ne low
 have short y (hy: ‖f y‖ <d):f y=0:=
   by_contradiction fun h=>not_le.mpr hy (csInf_le ⟨_,low⟩ ⟨y,h,rfl⟩)
 obtain ⟨_,⟨a,ha,rfl⟩,hshort⟩:=exists_lt_of_csInf_lt ne (by linarith:d<d+1)
 let D:=ℝ ∙ f a
 have dim:finrank ℝ (E ⧸ D)<n:=by
   have hr:finrank ℝ D=1:=finrank_span_singleton ha
   have:=D.finrank_quotient_add_finrank
   omega
 let m:=n-1
 have ex:(16:ℝ)^n=16^m*16:=by rw [←pow_succ,show m+1=n by omega]
 have ep:(1:ℝ)≤16^m:=one_le_pow₀ (by norm_num)
 obtain ⟨u,hu,bnd⟩:=detect_one (f a) (by (first | linarith [low _ ⟨a,ha,rfl⟩] | positivity | nlinarith [low _ ⟨a,ha,rfl⟩])) (χ a)
 let π:=((1/2:ℝ)•D.mkQ).toAddMonoidHom
 have normπ y: ‖π y‖ = ‖D.mkQ y‖ /2:=by
   change ‖(1/2:ℝ)•D.mkQ y‖ =_
   rw [norm_smul,Real.norm_eq_abs]
   (first | linarith | positivity | ring_nf<;>linarith)
 suffices ok: ∀y, ‖(π.comp f) y‖ <16^m→
     (π.comp f) y=0∧(χ-u.comp f) y=0 by
   obtain ⟨v,hv,bv⟩:=ih m (by omega) (E:=E ⧸ D) (by omega) (π.comp f) (χ-u.comp f) ok
   refine ⟨u+v.comp π,fun y=> ?_,fun y=> ?_⟩
   · exact (add_eq_of_eq_sub' (hv y))
   apply (norm_add_le _ _).trans ((add_le_add (bnd y) (bv _)).trans ?_)
   rw [normπ]
   have: ‖D.mkQ y‖ ≤ ‖y‖ :=Submodule.Quotient.norm_mk_le _ _
   (first | linarith | positivity | ring_nf<;>linarith)
 intro y hy
 rw [AddMonoidHom.coe_comp,Function.comp_apply,normπ] at hy
 obtain ⟨z,hz,bz⟩:=Submodule.Quotient.norm_mk_lt (D.mkQ (f y)) zero_lt_one
 have he:f y-z∈D:=(Submodule.Quotient.eq _).mp hz.symm
 obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp he
 let b:=y-round r•a
 have hz' :f b=0:=by
   apply short
   have ee:f b=z+(r-round r)•f a:=by
     rw [sub_smul,hr,Int.cast_smul_eq_zsmul]
     simp only [b,map_sub,map_zsmul]
     abel
   rw [ee]
   apply (norm_add_le ..).trans_lt
   rw [norm_smul,Real.norm_eq_abs]
   (first | linarith [abs_sub_round r,norm_nonneg (f a)] | positivity | nlinarith [abs_sub_round r,norm_nonneg (f a)])
 have hb:=(h b (by rw [hz',norm_zero];(first | linarith | positivity | ring_nf<;>linarith))).2
 have e:f y=round r•f a:=
   sub_eq_zero.mp (by rwa [←map_zsmul, ←map_sub])
 have e' :χ y=round r• χ a:=
   sub_eq_zero.mp (by rwa [←map_zsmul, ←map_sub])
 have p0:π (f a)=0:=by
   change (1/2:ℝ)•D.mkQ (f a)=_
   have:D.mkQ (f a)=0:=(Submodule.Quotient.mk_eq_zero ..).mpr (Submodule.mem_span_singleton_self _)
   rw [this,smul_zero]
 constructor
 · rw [AddMonoidHom.comp_apply,e,map_zsmul,p0,zsmul_zero]
 simp [e,e',hu]
end normed
def ball (p:Nat.Primes) (β:ℝ):AddSubgroup (Cp p):={
 carrier:={x | ‖x‖ <exp (-β)}
,add_mem' {x y} hx hy:=(IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
 zero_mem' :=by simp [Real.exp_pos]
 neg_mem' :=by simp }
abbrev LocalCode (p:Nat.Primes) (β:ℝ):=Cp p ⧸ ball p β
def localMap (p:Nat.Primes) (β:ℝ):Cp p →+LocalCode p β:=QuotientAddGroup.mk' _
lemma local_zero (p:Nat.Primes) (β:ℝ) (x:Cp p):
  localMap p β x=0↔ ‖x‖ <exp (-β):=
 QuotientAddGroup.eq_zero_iff _
lemma local_admits {p:Nat.Primes} {β:ℝ} (χ:LocalCode p β →+UnitAddCircle):
   Admits (NormedField.toAbsoluteValue _) (χ.comp (localMap p β)) β:=by
 intro x
 change ‖χ (localMap p β x)‖ ≤exp β* ‖x‖
 rcases lt_or_ge ‖x‖ (exp (-β)) with h|h
 · rw [(local_zero ..).mpr h,map_zero,norm_zero]
   positivity
 rw [Real.exp_neg] at h
 exact (circle_le_one _).trans ((inv_mul_cancel₀ (Real.exp_pos β).ne').symm.le.trans
   ((mul_le_mul_of_nonneg_right h (Real.exp_pos β).le).trans_eq (mul_comm ..)))
lemma local_test (p:Nat.Primes):
  ∃χ:Cp p →+UnitAddCircle,Admits (NormedField.toAbsoluteValue _) χ 0∧1/8< ‖χ 1‖ :=by
 let k:=round ((p.val:ℝ)/2)
 let r:=(k:ℝ)/p.val
 let χ:=res.comp ((AddMonoidHom.mulLeft r).comp (Int.castRingHom ℝ).toAddMonoidHom)
 let f:=(localMap p 0).comp (Int.castRingHom _).toAddMonoidHom
 have hp:2≤(p.val:ℝ):=by exact_mod_cast p.prop.two_le
 have sep:1/8< ‖χ 1‖ :=by
  change 1/8< ‖((r*((1:ℤ):ℝ):ℝ):UnitAddCircle)‖
  rw [Int.cast_one,mul_one,UnitAddCircle.norm_eq]
  have hp' :0<(p.val:ℝ):=by linarith
  have hk: |(p.val:ℝ)/2-(k:ℝ)| ≤1/2:=abs_sub_round _
  have hr:1/4≤r:=(le_div_iff₀ hp').mpr (by linarith only [hp,(abs_le.mp hk).2])
  have hu:r≤3/4:=(div_le_iff₀ hp').mpr (by linarith only [hp,(abs_le.mp hk).1])
  rcases le_or_gt (round r) 0 with h|h
  · have h' :(round r:ℝ)≤0:=by exact_mod_cast h
    linarith only [hr,h',le_abs_self (r-(round r:ℝ))]
  · have h' :1≤(round r:ℝ):=by exact_mod_cast (show 1≤round r by omega)
    linarith only [hu,h',neg_le_abs (r-(round r:ℝ))]
 have kernel (n:ℤ) (hn:f n=0):χ n=0:=by
  have h:=(local_zero p 0 n).mp hn;rw [neg_zero,Real.exp_zero] at h
  obtain ⟨t,rfl⟩:=not_not.mp (mt cp_norm_int_unit.mpr h.ne)
  change ((r*(((p.val:ℤ)*t:ℤ):ℝ):ℝ):UnitAddCircle)=0
  rw [show r*(((p.val:ℤ)*t:ℤ):ℝ)=(((k*t:ℤ)):ℝ) from by
    have hp' :0<(p.val:ℝ):=by linarith
    unfold r;push_cast;field_simp]
  rw [←norm_eq_zero,UnitAddCircle.norm_eq,round_intCast,sub_self,abs_zero]
 obtain ⟨ψ,hψ⟩:=extend_character f χ kernel
 exact ⟨_,local_admits ψ,by simpa [←hψ,f] using sep⟩
structure Air (K:Type) [Field K] where
 L:Type
 [field:Field L]
 σ:K →+* L
 v:AbsoluteValue L ℝ
 na:Bool
 nat:na= true→ ∀n:ℕ,v n≤1
 arch:na= false→ ∀n:ℕ,v n=n
 test: ∃χ:L →+UnitAddCircle,Admits v χ 0∧1/8< ‖χ 1‖
instance cabLaunchInst1323x1:(fun {t:Sort _} (_:t)=>t) (@Air.field):= @Air.field
def warm:Place K→Air K
 | .arch σ=>
  { L:=ℂ
    σ:=σ
    v:=NormedField.toAbsoluteValue ℂ
    na:=false
    nat:=by simp
    arch:=fun _ n=>Complex.norm_natCast n
    test:=⟨fourier (1/3),by
     intro z
     change ‖res (1/3*z.re)‖ ≤exp 0* ‖z‖
     rw [Real.exp_zero]
     exact (norm_res _).trans (by
      rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<1/3)]
      linarith only [Complex.abs_re_le_norm z,norm_nonneg z]),fourier_test⟩ }
 | .fin e=>
  { L:=Cp e.1
    σ:=e.2
    v:=cpAbsoluteValue e.1
    na:=true
    nat:=fun _=>cpAbsoluteValue_nat_le_one e.1
    arch:=by simp
    test:=local_test _ }
variable [NumberField K]
def arch0 (K:Type) [Field K] [NumberField K]:Arch K:=Classical.ofNonempty
def cold (K:Type) [Field K] [NumberField K]:Air K where
 L:=ℂ
 σ:=arch0 K
 v:=OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ
 na:=true
 nat:=by
  intro _ n
  rcases eq_or_ne n 0 with rfl|h<;> simp [OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV, *]
 arch:=by simp
 test:=⟨_,admits_trivial _,fourier_test⟩
private def ia:Arch K ↪ Place K:=⟨_,fun _ _=>Place.arch.inj⟩
private def ip:FinPlace K ↪ Place K:=⟨_,fun _ _=>Place.fin.inj⟩
def spots (s:Finset (FinPlace K)):Finset (Place K):=
 Finset.disjUnion (Finset.univ.map ia) (s.map ip) (by simp [Finset.disjoint_left,ia,ip])
lemma sum_spots {G:Type*} [AddCommMonoid G] (s:Finset (FinPlace K)) (f:Place K→G):
  ∑w∈ spots s,f w=(∑σ,f (.arch σ))+ ∑v∈ s,f (.fin v):=by
 erw [spots,Finset.sum_disjUnion]
 exact congrArg₂ (· + ·) (Finset.sum_map Finset.univ ia f) (Finset.sum_map s ip f)
@[simp] lemma spots_arch (s:Finset (FinPlace K)) (σ:Arch K): .arch σ∈ spots s:=by
 exact Finset.mem_disjUnion.mpr (.inl (Finset.mem_map.mpr ⟨σ,Finset.mem_univ _,rfl⟩))
@[simp] lemma spots_fin (s:Finset (FinPlace K)) (v:FinPlace K):
   .fin v∈ spots s↔v∈ s:=by
 constructor
 · intro h
   rcases Finset.mem_disjUnion.mp h with a|a
   · obtain ⟨σ,_,ha⟩:=Finset.mem_map.mp a
     change Place.arch σ=Place.fin v at ha
     cases ha
   · obtain ⟨w,hw,ha⟩:=Finset.mem_map.mp a
     exact Place.fin.inj ha ▸ hw
 · intro h
   exact Finset.mem_disjUnion.mpr (.inr (Finset.mem_map.mpr ⟨v,h,rfl⟩))
lemma spots_ne (s:Finset (FinPlace K)):(spots s).Nonempty:=⟨_,spots_arch s (arch0 K)⟩
lemma spots_log_nonneg (s:Finset (FinPlace K)) (x:𝓞 K):
  0≤ ∑w∈ spots s,log (w.abs x):=by
 classical
 let f (w:Place K):=log (w.abs x)
 have hf:(Function.support f).Finite:=cofinite_log _
 let t:=spots s∪hf.toFinset
 have e: ∑w∈ t,f w=0:=
  (finsum_eq_sum_of_support_subset f fun _ h=>Finset.mem_union_right _
    (hf.mem_toFinset.mpr h)).symm.trans (finsum_log _)
 have hh: ∑w∈ t \ spots s,f w≤0:=by
  apply Finset.sum_nonpos
  rintro (σ|v) h
  · simp at h
  exact Real.log_nonpos ((Place.fin v).abs.nonneg _) (finEmb_norm_le_one v.2 x)
 rw [Finset.sum_sdiff_eq_sub (show spots s⊆ t from Finset.subset_union_left),e] at hh
 exact sub_nonpos.mp hh
def gap (K:Type) [Field K] [NumberField K]:ℝ:=
 16^finrank ℝ (Arch K→ℂ)
private def assemble (a:Arch K→ℂ →+UnitAddCircle)
  (b: ∀v:FinPlace K,Cp v.1 →+UnitAddCircle):
  ∀w:Place K,(warm w).L →+UnitAddCircle
 | .arch σ=>a σ
 | .fin e=>b e
lemma decompose (s:Finset (FinPlace K)) (β:Place K→ℝ)
   (hb: ∑_∈ spots s,log (gap K)≤ ∑w∈ spots s,β w)
   (χ:𝓞 K →+UnitAddCircle):
   ∃ψ: ∀w:Place K,(warm w).L →+UnitAddCircle,
     (∀w∈ spots s,Admits (warm w).v (ψ w) (β w))∧
     ∀x, ∑w∈ spots s,ψ w ((warm w).σ (x:𝓞 K))= χ x:=by
 classical
 let D (σ:Arch K):=AddMonoidHom.mulLeft (exp (β (.arch σ)):ℂ)
 let inc:=(algebraMap (𝓞 K) K).toAddMonoidHom
 let F:𝓞 K →+(Arch K→ℂ):=
   .pi fun σ=>(D σ).comp (σ.toAddMonoidHom.comp inc)
 let loc (v:s):=localMap v.val.1 (β (.fin v))
 let G:=AddMonoidHom.pi fun v=>(loc v).comp (v.val.2.toAddMonoidHom.comp inc)
 have sep (x:𝓞 K) (hx:G x=0) (hx' : ‖F x‖ < gap K):x=0:=by
   by_contra ne
   have hg:1≤ gap K:=one_le_pow₀ (by norm_num)
   have:(∑w∈ spots s,(log (w.abs x)+ β w))< ∑_∈ spots s,log (gap K):=by
     apply Finset.sum_lt_sum_of_nonempty (spots_ne s)
     intro w hw
     rw [add_comm, ←Real.exp_lt_exp,Real.exp_add,Real.exp_log (by linarith only [hg]:0< gap K),
      Real.exp_log (show 0<w.abs (x:K) from w.abs.pos (fun h=>ne (Subtype.ext h)))]
     cases w with
     | arch σ=>
      have:=(norm_le_pi_norm (F x) σ).trans_lt hx'
      change ‖(exp (β (.arch σ)):ℂ)* σ x‖ < gap K at this
      rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at this
     | fin v=>
      have:=(local_zero _ (β (.fin v)) (v.2 x)).mp
       (congrFun hx ⟨v,(spots_fin ..).mp hw⟩)
      rw [Real.exp_neg] at this
      rw [Place.fin_abs]
      apply lt_of_lt_of_le _ hg
      exact (mul_lt_mul_of_pos_left this (Real.exp_pos _)).trans_eq
       (mul_inv_cancel₀ (Real.exp_pos _).ne')
   rw [Finset.sum_add_distrib] at this
   (first | linarith [spots_log_nonneg s x] | positivity | nlinarith [spots_log_nonneg s x])
 let i:=G.ker.subtype
 obtain ⟨u,hu,bu⟩:=extend_spaced _ le_rfl (F.comp i) (χ.comp i) (fun a h=>by
   have:a=0:=Subtype.ext (sep a a.property h)
   simp [this])
 obtain ⟨v,hv⟩:=extend_character G (χ-u.comp F)
   (fun x hx=>sub_eq_zero.mpr (hu ⟨x,hx⟩).symm)
 let a σ:=u.comp ((AddMonoidHom.single (fun _=>ℂ) σ).comp (D σ))
 let b (e:s):=
   (v.comp (AddMonoidHom.single
     (fun i:s=>LocalCode i.val.1 (β (.fin i))) e)).comp (loc e)
 let ψ:=assemble a (fun e=>if h:e∈ s then b ⟨e,h⟩ else 0)
 refine ⟨ψ, ?_,fun x=> ?_⟩
 · rintro (σ|e) h
   · intro z;change ℂ at z
     apply (bu (Pi.single σ (D σ z))).trans
     rw [Pi.norm_single]
     change ‖(exp (β (.arch σ)):ℂ)*(z:ℂ)‖ ≤_
     rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
     exact le_rfl
   dsimp only [ψ,assemble]
   rw [dite_eq_left ((spots_fin ..).mp h)]
   apply local_admits
 rw [sum_spots, ←s.sum_attach]
 refine Eq.trans ?_ (show u (F x)+v (G x)= χ x from add_eq_of_eq_sub' (hv x))
 congr 1
 · rw [←Finset.univ_sum_single (F x),map_sum];rfl
 rw [←Finset.univ_sum_single (G x),map_sum]
 apply Finset.sum_congr rfl
 intro e _
 dsimp only [ψ,assemble]
 rw [dite_eq_left e.property]
 rfl
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
namespace Pattern
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {v:AbsoluteValue K ℝ} {na k} {I:Type} [Fintype I]
def cost (D:Pattern V) (p:QPrice V v na k):ℝ:=
 p.real D.L (D.asTensor K)
lemma val (D:Pattern V) (p:QPrice V v na k):
  p.val D.L (D.asTensor K)= ↑(D.cost p):=
 p.val_eq_real _ (D.nz K)
lemma value_place (D:Pattern V) (p:QPrice S v na k) (g:V→S):
  value p (D.place K g)=D.cost (p.pull g):=
 value_pack p _ _
def base (D:Pattern V):D.Y:=D.hits.choose
@[simp] lemma pat_base (D:Pattern V):D.pat D.base=1:=D.hits.choose_spec
def pi (D:I→Pattern V):Pattern V where
 Y:=(i:I)→(D i).Y
 L:=Layout.pi (fun i=>(D i).L)
 pat:=tpi (fun i=>(D i).pat)
 bit:=fun _=>Finset.prod_le_one (fun i _=>(D i).bit _)
 hits:=⟨fun i=>(D i).base,by simp⟩
lemma cost_pi (p:QPrice V v na k) (D:I→Pattern V):
  (pi D).cost p= ∑i,(D i).cost p:=by
 have e:(pi D).asTensor K= tpi (fun i=>(D i).asTensor K):=by
  funext x
  change ((∏i,(D i).pat (x i):ℕ):K)= ∏i,((D i).pat (x i):K)
  exact Nat.cast_prod _ _
 rw [cost,e]
 exact p.real_tpi _ (fun i=>(D i).nz K)
def line (a b:V) (k:ℕ):Pattern V where
 Y:=Fin (2^k)×Fin (2^k)
 L:=Layout.wire a b _
 pat:=wire _ ℕ
 bit:=by intro y;unfold wire;split<;>decide
 hits:=⟨(0,0),by simp [wire]⟩
lemma cost_line (p:QPrice V v na k) (a b:V) (n:ℕ):
  (line a b n).cost p= p.dist a b*(n*log 2):=by
 have e:(line a b n).asTensor K=wire _ K:=by
  funext x;simp [line,asTensor,wire]
 apply WithBot.coe_eq_coe.mp
 rw [←val,e]
 simpa [line,Real.log_pow] using p.val_wire a b (Fin (2^n))
variable (D:I→Pattern V)
abbrev Shape:=I×((i:I)→(D i).Y)
def frame (i) (y:(D i).Y):Shape D:=
 (i,Function.update (fun j=>(D j).base) i y)
omit [Fintype I] in lemma fetch (i y):(frame D i y).2 i=y:=by simp [frame]
variable [Nonempty V] [Nonempty I]
def group:Pattern V where
 Y:=Shape D
 L:=(Layout.atom (Classical.arbitrary V) I).prod (pi D).L
 pat x:=if frame D x.1 (x.2 x.1)=x then (D x.1).pat (x.2 x.1) else 0
 bit:=by intro x;split;exact (D _).bit _;decide
 hits:=by
  let i:=Classical.arbitrary I
  exact ⟨frame D i (D i).base,by simp [frame]⟩
lemma local_frame (i):(D i).L.Local (group D).L (frame D i):=by
 intro v x y h
 refine ⟨Layout.refl ..,fun j=> ?_⟩
 obtain rfl|hne:=eq_or_ne j i
 · simpa [pi,frame]
 · simp [frame,hne]
lemma le_group (p:QPrice V v na k) (i):
  (D i).cost p≤(group D).cost p:=by
 rw [←WithBot.coe_le_coe, ←val, ←val]
 have hi:Function.LeftInverse (fun x=>x.2 i) (frame D i):=fetch D i
 exact p.val_le_of_pull (local_frame D i) hi.injective (by simp [asTensor,group,frame])
lemma group_le [Fintype V] (p:QPrice V v na k)
   {b:ℝ} (h: ∀i,(D i).cost p≤b):
   (group D).cost p≤b+p.width Finset.univ*log (Fintype.card I):=by
 let block (i:I) (x:Shape D):K:=
   if frame D i (x.2 i)=x then (D i).pat (x.2 i) else 0
 have e:(group D).asTensor K= ∑i,block i:=by
   funext x
   change Shape D at x
   erw [Finset.sum_apply,Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
   · simp [asTensor,group,block]
   · intro i _ hi
     exact ite_eq_right (fun h=>hi (congrArg Prod.fst h))
 rw [←WithBot.coe_le_coe, ←val,e,WithBot.coe_add]
 refine p.val_sum_le Finset.univ_nonempty (by simp) (fun i=> ?_)
 have hi:p.val (D i).L ((D i).asTensor K)≤ ↑b:=by rw [val];exact_mod_cast h i
 refine le_trans (p.val_le_of_push (local_frame D i) ?_) hi
 intro x
 rw [Finset.sum_eq_single_of_mem (x.2 i) (Finset.mem_univ _)]
 · unfold block
   split_ifs<;> first | rfl | contradiction
 · intro y _ hy
   exact ite_eq_right (by rintro rfl;exact hy (fetch D i y).symm)
end Pattern
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
lemma wire_nz (K:Type) [Field K]:wire Bool K≠0:=
 Function.ne_iff.mpr ⟨(true,true),by simp [wire]⟩
def cable (K:Type) [Field K] (a b:S):Stock (Goods S K):=
 (log 2)⁻¹•lot (pack (Layout.wire a b Bool) (wire_nz K))
def net (K:Type) [Field K] [Fintype V] (i:V→S)
  (y:V×V→ℝ):Stock (Goods S K):=
 ∑e,y e•cable K (i e.1) (i e.2)
variable [Fintype V]
lemma net_nn (K:Type) [Field K] (i:V→S) {y} (h:0≤y):
  0≤net K i y:=
 Finset.sum_nonneg (fun e _=>
  smul_nonneg (h e) (smul_nonneg (inv_nonneg.mpr log2pos.le) (lot_nn _)))
section
variable {v:AbsoluteValue K ℝ} {na k} (p:QPrice S v na k)
lemma value_cable (a b):bill (value p) (cable K a b)= p.dist a b:=by
 rw [cable,map_smul,bill_lot,value_pack,QPrice.real,p.val_wire]
 simp only [WithBot.unbotD_coe,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat,
  smul_eq_mul]
 have hl:=log2pos
 field_simp
lemma value_net (i:V→S) (y):
  bill (value p) (net K i y)= ∑e,y e*p.dist (i e.1) (i e.2):=by
 simp [net,value_cable]
end
structure Calibrated (P:Market V S) (d:V→V→ℝ) (δ:ℝ):Prop where
 upper (y) (lo:0≤y) (hi: ∀e,y e≤2):
  P.cold.Q (net ℂ P.inc y)≤(∑e,y e*d e.1 e.2)+ δ
 lower:
  (∑e:V×V,d e.1 e.2)- δ≤P.cold.Q (net ℂ P.inc 1)
open Filter
private lemma degrees {I:Type} [Fintype I] {d:I→ℝ} (h: ∀e,0≤d e)
   (hs:0< ∑e,d e) {η:ℝ} (hη:0< η) (b:ℝ):
   ∃(n:ℕ) (m:ℝ) (k:I→ℕ),0<n∧0< m∧m=n*log 2* ∑e,d e∧
    ∀e,0<k e∧d e*(k e*log 2)≤ m-b∧m≤(d e+ η)*(k e*log 2):=by
 let f (n:ℕ):=n*log 2* ∑e,d e
 have tf:Tendsto f atTop atTop:=
   (tendsto_natCast_atTop_atTop.atTop_mul_const log2pos).atTop_mul_const hs
 let k n e:= ⌈f n/((d e+ η)*log 2)⌉₊
 have ev: ∀ᶠ n in atTop, ∀e,b+d e*log 2≤
    f n/((d e+ η)*log 2)*(η*log 2):=by
   refine eventually_all.mpr (fun e=> ?_)
   exact ((tf.atTop_div_const (by exact mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos)).atTop_mul_const (by exact mul_pos hη log2pos)).eventually
    (eventually_ge_atTop _)
 obtain ⟨n,hlo,hn,hf⟩:=(ev.and ((eventually_gt_atTop 0).and
   (tf.eventually (eventually_gt_atTop 0)))).exists
 refine ⟨n,f n,k n,hn,hf,rfl,fun e=> ?_⟩
 have eq:=div_mul_cancel₀ (f n) (show (d e+ η)*log 2≠0 by exact (mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos).ne')
 dsimp only [k]
 refine ⟨Nat.ceil_pos.mpr (by exact div_pos hf (mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos)), ?_, ?_⟩
 · have hd:=h e
   have hlog:=log2pos
   have u:=Nat.ceil_lt_add_one (show 0≤ f n/((d e+ η)*log 2) by positivity)
   linarith only [eq,hlo e,mul_le_mul_of_nonneg_right u.le (mul_nonneg hd hlog.le)]
 · have pd:=mul_pos (add_pos_of_nonneg_of_pos (h e) hη) log2pos
   rw [mul_left_comm]
   exact (div_le_iff₀ pd).mp (Nat.le_ceil (f n/((d e+ η)*log 2)))
variable [Nonempty V] [Fintype S] [Nonempty S]
theorem calibrate (i:V→S) (hi: ∃f,f∘i= id)
   {d} (hd:Modular.Distances V d) (hs:0< ∑e:V×V,d e.1 e.2)
   {δ:ℝ} (hδ:0< δ):
   ∃P:Market V S,P.inc= i∧Calibrated P d δ:=by
 obtain ⟨W,q,hq,eq⟩:=hd
 let p:=QPrice.ofUnitPrice q
 have hp a b:p.dist a b=d a b:=by
   rw [eq,p.dist_eq]
   exact QPrice.ofPrice_width _ _ _ (by simp)
 have hc:(0:ℝ)< Fintype.card (V×V):=by positivity
 let η:=δ/(2*(Fintype.card (V×V):ℝ))
 have hη:0< η:=by unfold η;positivity
 let b:=p.width Finset.univ*log (Fintype.card (V×V))+1
 obtain ⟨n,m,k,hn,hm,em,hk⟩:=
   degrees (d:=fun e:V×V=>d e.1 e.2)
     (fun e=>by rw [←hp];exact p.dist_nonneg ..) hs hη b
 let A (e:V×V):=Pattern.line e.1 e.2 (k e)
 let D:=Pattern.pi (fun e:V×V=>Pattern.line e.1 e.2 n)
 let Y:=Pattern.group A
 have hD:D.cost p= m:=by
   simp only [D,Pattern.cost_pi,Pattern.cost_line,hp, ←Finset.sum_mul]
   rw [em];ring
 have hY:Y.cost p< m:=by
   have ha e:(A e).cost p≤ m-b:=by
     simpa [A,Pattern.cost_line,hp] using (hk e).2.1
   exact lt_of_le_of_lt (Pattern.group_le A p ha) (by unfold b;linarith)
 have hsep: ¬Modular.Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ):=by
   intro h
   have:D.cost p≤Y.cost p:=by
     rw [←WithBot.coe_le_coe, ←Pattern.val, ←Pattern.val]
     exact hq h
   linarith
 let r:=((n:ℝ)*log 2)⁻¹
 have hr:0<r:=by unfold r;positivity
 obtain ⟨P,eY,ei,ePm,v⟩:=Market.separate hsep hm hr hδ i hi
 refine ⟨P,ei, ?_⟩
 constructor
 · intro y hlo hhi
   let k' (e:V×V):=k e*log 2
   have kp e:0<k' e:=by exact mul_pos (Nat.cast_pos.mpr (hk e).1) log2pos
   let t:= ∑e,y e/k' e
   have yp e:0≤y e:=hlo e
   have tp:0≤ t:=Finset.sum_nonneg (fun e _=>div_nonneg (yp e) (kp e).le)
   calc
     _≤P.cold.Q (t•lot (Y.place ℂ P.inc)):=by
      apply P.cold.mono (net_nn ℂ _ hlo) (smul_nonneg tp (lot_nn _))
      intro z
      rw [value_net,map_smul,bill_lot,Pattern.value_place,smul_eq_mul,
       show t= ∑e,y e/k' e from rfl,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e _
      have h:(A e).cost (z.pull P.inc)≤Y.cost (z.pull P.inc):=
       Pattern.le_group ..
      simp only [A,Pattern.cost_line,QPrice.pull_dist] at h
      change _*k' e≤_ at h
      have he:=kp e
      rw [div_mul_eq_mul_div,le_div_iff₀ he]
      linarith only [mul_le_mul_of_nonneg_left h (yp e)]
     _≤ m*t:=by
      rw [←eY, ←ePm];exact P.cold.Q_pattern rfl tp
     _≤ ∑e,(y e*d e.1 e.2+2*η):=by
      unfold t
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      have h:m≤(d e.1 e.2+ η)*k' e:=(hk e).2.2
      have he:=kp e
      rw [←mul_div_assoc,div_le_iff₀ he]
      linarith only [mul_le_mul_of_nonneg_right h (yp e),mul_le_mul_of_nonneg_right (hhi e) (mul_pos hη he).le]
     _=_:=by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold η;field_simp<;>ring
 · have e:r*m= ∑e:V×V,d e.1 e.2:=by rw [em];unfold r;field_simp
   rw [←e,ei]
   refine v.trans (P.cold.mono (smul_nonneg hr.le (lot_nn _))
     (net_nn _ _ (fun _=>zero_le_one)) ?_)
   intro z
   simp only [map_smul,bill_lot,Pattern.value_place,D,Pattern.cost_pi,Pattern.cost_line,
     QPrice.pull_dist,←Finset.sum_mul,smul_eq_mul,value_net,Pi.one_apply,one_mul]
   unfold r;field_simp<;>linarith
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice NumberField Filter Topology
def domestic (S K:Type) [Field K]:Submonoid (Goods S K) where
 carrier:={g | ∃(X:Type) (_:Fintype X) (L:Layout S X) (T:X→K) (h:T≠0),
  g= pack L h∧ ∀x,IsIntegral ℤ (T x)}
 one_mem' :=⟨Unit,inferInstance, .subsingle ..,fun _=>1,
  Function.ne_iff.mpr ⟨(),one_ne_zero⟩,rfl,fun _=>isIntegral_one⟩
 mul_mem' :=by
  rintro _ _ ⟨X,_,L,T,h,rfl,ht⟩ ⟨Y,_,M,U,i,rfl,hu⟩
  exact ⟨_,inferInstance,L.prod M,tmul T U,OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero h i,rfl,
   fun x=>(ht x.1).mul (hu x.2)⟩
abbrev Domestic (S K:Type) [Field K]:=(domestic S K:Type _)
def dpack [Finite X] (L:Layout S X) {T:X→K} (h:T≠0)
   (ht: ∀x,IsIntegral ℤ (T x)):Domestic S K:=
 ⟨pack L h,_,Fintype.ofFinite _,L,T,h,rfl,ht⟩
lemma domestic_presentation (g:Domestic S K):
  ∃(X:Type) (_:Fintype X) (L:Layout S X) (T:X→K) (h:T≠0), ∃ht,
   g=dpack L h ht:=by
 obtain ⟨X,_,L,T,h,e,ht⟩:=g.property
 exact ⟨X,inferInstance,L,T,h,ht,Subtype.ext e⟩
namespace Air
variable (a:Air K)
lemma nz {T:X→K} (h:T≠0):a.σ∘T≠0:=by
 obtain ⟨x,hx⟩:=Function.ne_iff.mp h
 exact Function.ne_iff.mpr ⟨x,(map_ne_zero a.σ).mpr hx⟩
def embed:Domestic S K →*Goods S a.L:=
 ((Obj.base a.σ).toMonoidHom.comp
  ((goods _ _).subtype.comp (domestic _ _).subtype)).codRestrict (goods ..)
  (fun g=>mt (Obj.base_eq_zero _ _).mp g.val.property)
lemma embed_pack [Finite X] (L:Layout S X) {T:X→K} (h:T≠0) (ht):
 a.embed (dpack L h ht)= pack L (a.nz h):=rfl
end Air
def bulk:Stock (Domestic S K)→ₗ[ℝ] ℝ:=bill (fun x=>size x.val)
lemma bulk_nn {x:Stock (Domestic S K)} (hx:0≤x):0≤bulk x:=
 bill_nn hx (fun _=>size_nonneg _)
lemma bulk_pack [Finite X] (L:Layout S X) {T:X→K} (h:T≠0) (ht):
 bulk (lot (dpack L h ht))= fmt X:=(bill_lot ..).trans (size_pack L h)
abbrev Temp (P:Market V S):=Set.Icc 0 P.μ
def Market.frozen (P:Market V S):Temp P:=⟨0,le_rfl,P.μpos.le⟩
def Market.tax (P:Market V S):=1+2*P.m*P.c/(P.μ*log 2)
lemma Market.tax_pos (P:Market V S):0<P.tax:=by
 unfold tax
 have hm:=P.mpos
 have hμ:=P.μpos
 have hl:=log2pos
 positivity
namespace Air
variable (a:Air K) (k:Temp P)
lemma bulk_eq (x:Stock (Domestic S K)):
  bill size (ship a.embed x)=bulk x:=by
 rw [bill_ship]
 unfold bulk
 congr 2
 funext g
 obtain ⟨X,_,L,T,h,ht,rfl⟩:=domestic_presentation g
 exact (size_pack L (a.nz h)).trans (size_pack L h).symm
def session:Session P a.L where
 v:=a.v
 na:=a.na
 k:=k
 knn:=k.property.1
 kle:=k.property.2
 nat:=a.nat
 arch:=a.arch
 test:=a.test
lemma session_k:(a.session k).k=k:=rfl
def Q (x:Stock (Domestic S K)):ℝ:=
 (a.session k).Q (ship a.embed x)
def height:Stock (Domestic S K)→ₗ[ℝ] ℝ:=
 (bill (a.session k).high).comp (ship a.embed)
lemma height_pack [Finite X] (L:Layout S X) {T:X→K} (h:T≠0) (ht):
  a.height k (lot (dpack L h ht))=(a.session k).ht (a.σ∘T):=by
 rw [height,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,Session.high_pack]
def raw (g:Domestic S K):=(a.session k).raw (a.embed g)
variable [Fintype V] [Nonempty V]
lemma raw_pack [Fintype X] (L:Layout S X) {T:X→K} (h:T≠0) (ht):
  a.raw k (dpack L h ht)=(a.session k).q L (a.σ∘T):=
 (a.session k).raw_pack L (a.nz h)
lemma limit {g:ℕ→Domestic S K} {x} (hg:Rate P g x):
  Tendsto (fun n=>P.ρ n*a.raw k (g n)) P.ultra (𝓝 (a.Q k x)):=
 (a.session k).limit (hg.map a.embed)
lemma Q_inc {x y:Stock (Domestic S K)} (hx:0≤x) (hy:0≤y):
  k.val*a.height k y≤a.Q k (x+y)-a.Q k x∧
   a.Q k (x+y)-a.Q k x≤k.val*a.height k y+P.spread*bulk y:=by
 unfold Q
 rw [map_add, ←a.bulk_eq]
 exact (a.session k).Q_inc (ship_nn _ hx) (ship_nn _ hy)
variable [NumberField K]
lemma raw_upper (g:Domestic S K):
   a.raw k g≤(cold K).raw P.frozen g+k.val*
    ((a.session k).high (a.embed g)+P.tax*size (a.embed g)+3*log 2):=by
 obtain ⟨X,_,L,T,h,ht,rfl⟩:=domestic_presentation g
 rw [raw_pack,raw_pack,embed_pack,size_pack,Session.high_pack]
 let a₀:=cold K
 let s₀:=a₀.session P.frozen
 let q:=s₀.q L (a₀.σ∘T)
 have zero:s₀.k=0:=rfl
 have low: -(P.μ*3*log 2)≤q:=by
   have:=(s₀.good L (a₀.nz h)).lower (a₀.nz h)
   rw [zero] at this
   unfold q
   linarith only [this]
 let H:=(a.session k).ht (a.σ∘T)
 change _≤q+k.val*(H+_+_)
 refine (a.session k).upper (a.nz h) ?_
 intro A M f hf χ β hχ τ
 by_cases tiny:Tiny (reply f χ (a.σ∘T)) τ
 · exact .inl tiny
 have fee:0≤H+ β+ τ*log 2+fmt X:=Session.fee (a.nz h) hf hχ tiny
 obtain ⟨ψ,hψ⟩:=extend_character a₀.σ.toAddMonoidHom (χ.comp a.σ.toAddMonoidHom)
   (fun x hx=>by rw [(map_eq_zero a₀.σ).mp hx,map_zero])
 rw [session_k]
 let cap:=(P.tax-1)*fmt X+3*log 2
 have pos:0≤k.val:=k.property.1
 rcases le_total (τ*log 2) cap with short|long
 · change ∀x,ψ (a₀.σ x)= χ (a.σ x) at hψ
   have hc:=s₀.ask (a₀.nz h) hf (admits_trivial ψ) τ
   rw [show reply f χ (a.σ∘T)=reply f ψ (a₀.σ∘T) by
    funext;simp [reply,hψ]]
   apply hc.mono
   rw [mul_zero]
   change q+0+_≤_
   have u:=mul_le_mul_of_nonneg_left short pos
   unfold cap at u
   linarith only [mul_nonneg pos fee,u]
 · have hh:P.m*P.c*bits X≤P.μ*(cap-3*log 2):=by
    apply (mul_le_mul_of_nonneg_left (show (bits X:ℝ)≤2*fmt X/log 2 from
     by exact (le_div_iff₀ log2pos).mpr (bits_le X))
     (show 0≤P.m*P.c from mul_nonneg P.mpos.le (Nat.cast_nonneg _))).trans
    unfold cap Market.tax
    have hl:=log2pos
    have hμ:=P.μpos
    apply le_of_eq
    field_simp
    <;>ring
   apply (Session.direct hf χ _ τ).mono
   have u:=mul_nonneg (sub_nonneg.mpr k.property.2) (sub_nonneg.mpr long)
   unfold cap at u hh
   linarith only [low,hh,u,mul_nonneg pos fee]
lemma Q_upper {x:Stock (Domestic S K)} (hx:0≤x):
  a.Q k x≤(cold K).Q P.frozen x+k.val*(a.height k x+P.tax*bulk x):=by
 obtain ⟨g,hg⟩:=P.realize hx
 have hfmt:=((hg.map a.embed).cost _ size_mul).const_mul P.tax
 rw [a.bulk_eq] at hfmt
 have h:=(((hg.map a.embed).cost _ (a.session k).high_mul).add hfmt).add
  (P.ρsmall.mul_const (3*log 2))
 rw [zero_mul,add_zero] at h
 apply le_of_tendsto_of_tendsto' (a.limit k hg)
  (((cold K).limit _ hg).add (h.const_mul k.val))
 intro n
 linarith only [mul_le_mul_of_nonneg_left (a.raw_upper k (g n)) (P.ρpos n).le]
lemma raw_product (hk:0<k.val) (s:Finset (FinPlace K)) (g:Domestic S K):
   ∑_∈ spots s,(cold K).raw P.frozen g≤
    ∑w∈ spots s,((warm w).raw k g+
     (P.fee*bits (spots s)+1+k.val*log (gap K))):=by
 let a₀:=cold K
 obtain ⟨X,_,L,T,h,ht,rfl⟩:=domestic_presentation g
 let q (w:Place K):=(warm w).raw k (dpack L h ht)
 let q₀:=(a₀.session P.frozen).q L (a₀.σ∘T)
 let d:=P.fee*bits (spots s)
 rw [raw_pack]
 change ∑_∈_,q₀≤ ∑w∈_,(q w+(d+1+_))
 let β w:=(q₀-d-1-q w)/k.val
 have eq w:q w+k.val* β w=q₀-d-1:=by
   unfold β
   rw [mul_div_cancel₀ _ hk.ne']
   ring
 suffices lo: ∑w∈ spots s,β w< ∑_∈ spots s,log (gap K) by
   have better: ∑w∈ spots s,k.val* β w≤ ∑_∈ spots s,k.val*log (gap K):=by
    rw [←Finset.mul_sum, ←Finset.mul_sum,mul_le_mul_iff_right₀ hk]
    exact lo.le
   simp_rw [←add_assoc]
   rw [Finset.sum_add_distrib]
   apply (add_le_add (le_refl _) better).trans'
   rw [←Finset.sum_add_distrib]
   exact Finset.sum_le_sum fun w _=>by (first | linarith [eq w] | positivity | nlinarith [eq w])
 by_contra! hi
 suffices q₀≤q₀-1 from by linarith
 apply (a₀.session P.frozen).upper (a₀.nz h)
 intro A M f hf χ b _
 obtain ⟨ψ,hψ,sum⟩:=decompose s β hi
   ((χ.comp a₀.σ.toAddMonoidHom).comp (algebraMap (𝓞 K) K).toAddMonoidHom)
 have warm_q (w:spots s):P.Quote M (reply f (ψ w) ((warm w.val).σ∘T)) (q₀-d-1):=by
   rw [←eq w.val];dsimp only [q];rw [raw_pack]
   exact ((warm w.val).session k).ask ((warm w.val).nz h) hf (hψ w w.property)
 apply (Market.quote_sum (card_le_bits _) warm_q).adjust
 · intro y
   simp only [reply,Function.comp_apply]
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro x _
   rw [←Finset.smul_sum]
   have hh:=sum ⟨_,ht x⟩
   rw [←Finset.sum_attach] at hh
   exact congrArg _ hh.symm
 · rw [show (a₀.session P.frozen).k=0 from rfl]
   (first | linarith | positivity | ring_nf<;>linarith)
lemma Q_product (hk:0<k.val) (s:Finset (FinPlace K))
  {x:Stock (Domestic S K)} (hx:0≤x):
  ∑_∈ spots s,(cold K).Q P.frozen x≤ ∑w∈ spots s,(warm w).Q k x:=by
 obtain ⟨g,hg⟩:=P.realize hx
 let C:=P.fee*bits (spots s)+1+k.val*log (gap K)
 have h (w:Place K):
    Tendsto (fun n=>P.ρ n*((warm w).raw k (g n)+C))
     P.ultra (𝓝 ((warm w).Q k x)):=by
  simpa only [zero_mul,add_zero,mul_add] using
    ((warm w).limit k hg).add (P.ρsmall.mul_const C)
 apply le_of_tendsto_of_tendsto'
  (tendsto_finsetSum _ (fun _ _=>(cold K).limit _ hg))
  (tendsto_finsetSum _ (fun w _=>h w))
 intro n
 rw [←Finset.mul_sum, ←Finset.mul_sum]
 exact mul_le_mul_of_nonneg_left (raw_product k hk s _) (P.ρpos n).le
end Air
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
structure Chart (S:Scene) where
 V:Finset S.Site
 H:Finset ℝ
 R:ℝ
 ε:ℝ
 d:V→V→ℝ
 P:Market V (V⊕H)
 big:2≤R
 pos:0< ε
 small:ε<1
 left:S.core (-R)∈V
 right:S.core R∈V
 named (x:H):S.core x∈V
 lo (x:H): -R<x.val
 hi (x:H):x.val<R-1
 exact_d (x y:V) (r):Scene.Step x.val y.val r→d x y=r
 inc:P.inc= Sum.inl
 calibrated:Calibrated P d (ε/100)
namespace Chart
open scoped Classical
variable (C:Chart S)
def L:C.V:=⟨_,C.left⟩
def U:C.V:=⟨_,C.right⟩
abbrev Site:=C.V⊕C.H
instance:Nonempty C.V:=⟨C.L⟩
def A:=2*C.R-C.ε
lemma Apos:0<C.A:=by unfold A;linarith only [C.big,C.small]
lemma length:C.d C.L C.U=2*C.R:=by
 rw [C.exact_d C.L C.U _ (Scene.Step.core (-C.R) C.R),Real.dist_eq]
 rw [abs_of_nonpos (by linarith only [C.big])];ring
def visible (x:S.Site):C.V:=if h:x∈C.V then ⟨x,h⟩ else C.L
lemma visible_val (x:S.Site) (h:x∈C.V):(C.visible x).val=x:=by
 simp [visible,h]
def name (x:S.Site):C.Site:=
 if h:x.1∈C.H∧x∈ Set.range S.core then Sum.inr ⟨x.1,h.1⟩
 else Sum.inl (C.visible x)
lemma name_core (x:ℝ) (h:x∈C.H):C.name (S.core x)= Sum.inr ⟨x,h⟩:=by
 rw [name,dite_eq_left (show (S.core x).1∈C.H∧_ from ⟨h,x,rfl⟩)]
 rfl
lemma name_off (x:S.Site) (h:x∉ Set.range S.core):
 C.name x= Sum.inl (C.visible x):=by simp [name,h]
lemma exists_chart (h:S.ModularPrices) (s:Finset S.Site) (H:Finset ℝ)
  (r:ℝ) {δ:ℝ} (hδ:0< δ):
  ∃C:Chart S,s⊆C.V∧C.H=H∧r≤C.R∧C.ε*C.R≤ δ:=by
 obtain ⟨b,hb⟩:=(Set.finite_range (fun x:H=> |x.val|)).bddAbove
 let R:=max (max r 2) (b+2)
 have big:2≤R:=le_trans (le_max_right ..) (le_max_left ..)
 have hbR:b+2≤R:=le_max_right ..
 have hR:0<R:=by linarith only [big]
 let ε:=min (1/2) (δ/R)
 have pos:0< ε:=by (first | positivity | linarith)
 let V:=insert (S.core (-R)) (insert (S.core R) (s∪H.image S.core))
 let L:V:=⟨S.core (-R),by simp [V]⟩
 let U:V:=⟨S.core R,by simp [V]⟩
 obtain ⟨d,hd,ex⟩:=h V
 have hs:0< ∑e:V×V,d e.1 e.2:=by
  obtain ⟨_,p,_,eq⟩:=hd
  apply Finset.sum_pos'
  · intro e _
    rw [eq];exact p.width_nonneg _ (by simp)
  · refine ⟨(L,U),Finset.mem_univ _,?_⟩
    rw [ex L U _ (Scene.Step.core (-R) R),Real.dist_eq]
    rw [abs_of_nonpos (by linarith only [big]: -R-R≤0)];linarith only [big]
 have:Nonempty V:=⟨L⟩
 obtain ⟨P,i,cal⟩:=calibrate (Sum.inl:V→V⊕H)
  ⟨Sum.elim id (fun _=>L),rfl⟩ hd hs (by positivity:0< ε/100)
 have named (x:H):S.core x∈V:=by
  have:S.core x∈H.image S.core:=Finset.mem_image_of_mem _ x.property
  simp only [V,Finset.mem_insert,Finset.mem_union,this,or_true]
 have bx (x:H): |x.val| ≤b:=hb (Set.mem_range_self x)
 refine ⟨⟨V,H,R,ε,d,P,big,pos,lt_of_le_of_lt (min_le_left ..) (by norm_num),L.prop,U.prop,named,
  fun x=>by linarith only [(abs_le.mp (bx x)).1,hbR],
  fun x=>by linarith only [(abs_le.mp (bx x)).2,hbR],ex,i,cal⟩,
  (show s⊆V from fun x hx=>by simp [V,hx]),rfl,
  (show r≤R from le_trans (le_max_left ..) (le_max_left ..)),
  (show ε*R≤ δ from (le_div_iff₀ hR).mp (min_le_right ..))⟩
end Chart
structure Atlas (S:Scene) where
 u:Ultrafilter (Chart S)
 visible (x:S.Site): ∀ᶠ C in u.toFilter,x∈C.V
 hidden (x:ℝ): ∀ᶠ C in u.toFilter,x∈C.H
 large (r): ∀ᶠ C in u.toFilter,r≤C.R
 precise (δ:ℝ) (h:0< δ): ∀ᶠ C in u.toFilter,C.ε*C.R≤ δ
lemma atlas (h:S.ModularPrices):Nonempty (Atlas S):=by
 classical
 let I:=Finset S.Site×Finset ℝ× ℝ
 choose C v hd l p using fun i:I=>
   Chart.exists_chart h i.1 i.2.1 i.2.2 (by positivity:0<1/max 1 i.2.2)
 let u:Ultrafilter I:=Ultrafilter.of atTop
 have tails (i): ∀ᶠ j in u.toFilter,i≤j:=Ultrafilter.of_le _ (eventually_ge_atTop _)
 refine ⟨u.map C,fun x=> ?_,fun x=> ?_,fun r=> ?_,fun δ hδ=> ?_⟩
 · exact (tails ({x},∅,0)).mono fun i hi=>v i (hi.1 (Finset.mem_singleton_self _))
 · change ∀ᶠ i in u.toFilter,x∈(C i).H
   simp only [hd]
   exact (tails (∅,{x},0)).mono fun i hi=>hi.2.1 (Finset.mem_singleton_self _)
 · change ∀ᶠ i in u.toFilter,r≤(C i).R
   exact (tails (∅,∅,r)).mono fun i hi=>le_trans hi.2.2 (l i)
 · change ∀ᶠ i in u.toFilter,(C i).ε*(C i).R≤ δ
   filter_upwards [tails (∅,∅,δ⁻¹)] with i hi
   have:δ⁻¹≤ i.2.2:=hi.2.2
   apply (p i).trans
   rw [one_div]
   exact inv_le_of_inv_le₀ hδ (this.trans (le_max_right ..))
end OAI.NumberTheory.RankCircuits.PF
end
end
end
section
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Rebase.Global and the first four Glaze results come from B070Parts.
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj VF
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} [C.Rolls]
variable {X Y:C.Obj} {U D:X.Sub} {V:Y.Sub} {B k m:G.R}
set_option synthInstance.maxSize 2048 in
theorem free_projected {p:(HX.Hom (X) (X))} (h:p.Projector)
  (fu:U.Free B k) (i:p.image U≤U) (d:(p.image U).dim=B*m):
  (p.image U).Free B m:=by
 have e:U= p.image U⊔(Hom.id X-p).image U:=by
  refine le_antisymm (h.le_sup_compl U) (sup_le i ?_)
  rw [Hom.image_le];intro _ x hx
  rw [Hom.mem_preimage,Hom.sub_apply,Hom.id_apply]
  exact U.sub_mem hx (i (p.mem_image_of_mem hx))
 rw [e] at fu
 exact Sub.free_of_summand fu (h.inf_compl ..) d
set_option synthInstance.maxSize 2048 in
theorem sub_saturation (f:(HX.Hom (X) (Y)))
  (fd:D.Free B k) (fy:Y.Free B k)
  (fu:U.Free B m) (fv:V.Free B m) (ud:U≤D)
  {c} (cb:c<B) (j:Y.rollIm c≤ f.image D)
  (i:f.image U≤V):
  f.image U=V⊓f.image D:=by
 have h:D.inc.image (D.inc.preimage U)=U:=by
  rw [Hom.image_preimage,D.inc_range];simp [inf_eq_right.mpr ud]
 have g:(f.comp D.inc).range= f.image D:=by
  rw [Hom.range,Hom.image_comp,Hom.image_top,D.inc_range]
 rw [←h] at fu i ⊢
 rw [←Hom.image_comp] at i ⊢
 rw [←g] at j ⊢
 exact Hom.saturation (Sub.free_obj.mpr fd) fy
  ((Sub.free_image_iff D.inc_injective).mp fu) fv cb j i
end
namespace Params.Pairing
variable {z:Params} {s t p k} (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
theorem ratioBands:t.b/t.a= s.b/s.a:=by
 have p0:0< p.num^k:=by
  by_contra! e
  exact (not_le.mpr t.a_pos) (h.left.le.trans (mul_nonpos_of_nonpos_of_nonneg e s.a_pos.le))
 rw [h.left,h.right,mul_div_mul_left _ _ p0.ne']
set_option synthInstance.maxSize 2048 in
theorem bands:s.ell= t.ell:=by
 have w (s:Slot):s.ell=hlog (s.b/s.a):=by
  apply mul_left_cancel₀ s.t_pos.ne'
  exact s.muOn_full.symm.trans s.full.muOn
 rw [w,w,h.ratioBands]
end Params.Pairing
private lemma d64 (z:Plates true):z.d≤z.G:=
 (B35.gap z.gaps_d.2 z.on_r.2).trans z.rG.le
private lemma mm64 {z:Plates true} {s:Slot} (l:z.Live s):z.G.Mod s.mu:=
 (Slot.mu35 l.mod).mono (d64 z)
private lemma slim64 {z:Plates true} {s t:Slot} {p:HPrime} {k}
  (h:z.Pairing s t p k):z.Slim ((s.t+t.t)*p.log):=by
 have a:z.u.mid (z.u.mid z.basic)<z.u.mid z.basic:=z.gaps_slotCap.2.2
 have b:z.u.mid z.basic<z.basic:=z.ledge_gaps.2.1
 have c:z.basic<z.basic.mid (z.basic.mid z.bigger):=z.ledge_gaps.2.2.1
 have m:z.basic.Mod z.slotCap:=Scale.le_def.mp (a.trans b).le
 have n:=((m.of_between s.t_pos.le h.low.2.2).add (m.of_between t.t_pos.le h.high.2.2)).mul
  ((z.log_mod p h.has).mono z.gaps_basic.1.le)
 exact ⟨(mul_pos (add_pos s.t_pos t.t_pos) p.log_pos).le,(B35.far n (Scale.lt_def.mp c)
  (z.basic.mid (z.basic.mid z.bigger)).v_pos).le⟩
private lemma bar64 {z:Plates true} {x:Hy ℝ} (m:z.d.Mod x):z.G.res x≤z.B/2:=by
 apply (le_div_iff₀ (by norm_num:(0:z.G.R)<2)).mpr
 rw [mul_two,←Scale.res_add (m.mono (d64 z)) (m.mono (d64 z))]
 exact (Scale.res_le_iff ((m.add m).mono (d64 z)) (z.on_r.2.mono z.rG.le)).mpr
  (AlmostLE.of_le (B35.far (m.add m) z.gaps_d.2 z.gaps.2.2.1).le)
namespace Plates
variable (z:Plates true) [Rooted z]
variable {s t p k} (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
theorem half_joint:
  ((HX.Obj.prod ((z.Y s p .canon)) ((z.Y t p .canon)))).rollIm (z.B/2)≤
   ((z.lo s t p).copair (-(z.hi s t p))).ker:=by
 have l:=h.low
 have r:=h.high
 have hp:=h.has
 have nil:(z.Lens s t p).rollIm (z.B/2)= ⊥ :=by
  rw [rollIm,←(z.lo_surj h).range,←Hom.image_rollIm]
  apply bot_unique
  rw [Hom.image_le]
  refine le_trans ?_ (z.le_lo_ker h)
  apply Sub.roll_anti
  apply bar64
  rw [div_eq_mul_inv]
  exact (((r.mod.2.2.add l.mod.2.2).mul ((z.log_mod p hp).mono z.gaps_d.1.le)).mul r.mod.2.1)
 rw [Hom.ker,←Hom.image_le,Hom.image_rollIm]
 exact le_trans (Sub.roll_le_rollIm ..) nil.le
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
include u
set_option synthInstance.maxSize 2048 in
theorem arc_free {x p a b} (hp:z.Has p) (hx:z.Slim x) (r:SliceOK p a b):
  ((z.arc p x a b).image (z.bind U p x)).Free z.B
   (z.mass U*z.G.res (x*share p a b)):=by
 have w:=z.slim_width hx
 refine free_projected ((z.arc_on hp w r.1).proj b)
  (u.free_bind hp w) (u.arc hp hx r.1 b) ?_
 rw [←Plates.heat,u.heat_eq hp hx r,
  Scale.res_mul (w.2.mono (d64 z)) (r.share_mod _)]
 ring
variable {s t p k} (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
theorem joint {x} (e:(s.t+t.t)*p.log=x):
   ((z.ey s p x).pair (z.ey t p x)).image
     ((z.arc p x s.a s.b).image (z.bind U p x))=
    (z.knot U s p .canon).prod (z.knot U t p .canon)⊓
     ((z.lo s t p).copair (-(z.hi s t p))).ker:=by
 have l:=h.low
 have r:=h.high
 have hp:=h.has
 have hx:z.Slim x:=e ▸ slim64 h
 have w:=z.slim_width hx
 have arc:=slot_slice p s
 have share_eq (m:z.G.R):m*z.G.res (x*share p s.a s.b)=
    m*z.G.res s.mu+m*z.G.res t.mu:=by
   have same:share p t.a t.b= share p s.a s.b:=by unfold share;rw [h.ratioBands]
   rw [←mul_add,←Scale.res_add (mm64 l) (mm64 r),←slot_share p s,←slot_share p t,
    same,←e,add_mul,add_mul]
 rw [←z.ey_joint h w e]
 refine sub_saturation _ (z.arc_free_mass hp w s.a_pos s.lt.le arc.2.2) ?_
   (u.arc_free hp hx arc) ?_ (Hom.image_le_range ..)
   (half_lt_self z.B_pos) ?_ ?_
 · change Obj.Free _ _ (_*z.G.res (x*share p s.a s.b))
   rw [share_eq]
   exact Free.prod (z.free_Y_mass l hp z.valid_canon) (z.free_Y_mass r hp z.valid_canon)
 · rw [share_eq]
   exact (u.free_knot l hp _).prod (u.free_knot r hp _)
 · rw [z.ey_joint h w e];exact z.half_joint h
 apply le_trans (Hom.image_mono _ (u.arc hp hx s.a_pos s.b))
 rw [Hom.image_le];intro _ y hy
 rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
 simp
 exact ⟨u.ey l hp w (Hom.mem_image_of_mem _ hy),u.ey r hp w (Hom.mem_image_of_mem _ hy)⟩
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real
structure Scan where
 b:Band
 w:ℝ
 g:ℝ
 hg:10≤ g
namespace Scan
variable (s:Scan)
def u:=s.b.a⁻¹
def v:=s.b.b⁻¹
lemma hu:0< s.u:=inv_pos.mpr s.b.pos
lemma hv:0< s.v:=inv_pos.mpr s.b.pos'
lemma huv:s.v< s.u:=sub_pos.mp s.b.mu_pos
def r:=s.w-log (s.b.mu/s.u)/2
def theta:=s.b.mu/2+3*s.u*exp (-s.g)
def lhs (x:ℝ):=
 s.r*x+s.u*gauge (2*s.g) (x/s.u)+x*exp (-s.g)
def rhs (x:ℝ):=
 -s.r*x-s.u*gauge s.g (x/s.u)+s.u*(2*exp (-s.g))
def fee:=s.b.feeG s.w+100/s.b.a*exp (-s.g)
open scoped NNReal
private lemma lip (c:ℝ):LipschitzWith ‖c‖₊ (fun x↦c*x):=
 lipschitzWith_smul (β:=ℝ) c
lemma gauge_lhs:Config.Gauge s.lhs:=by
 unfold lhs
 simp_rw [div_eq_inv_mul,mul_comm _ (exp _)]
 exact gauge_lipschitzWith (((lip s.r).add ((lip s.u).comp
  ((gauge_lipschitz (show 0≤2*s.g by linarith [s.hg])).comp (lip s.u⁻¹)))).add
  (lip (exp (-s.g))))
lemma gauge_rhs:Config.Gauge s.rhs:=by
 unfold rhs
 simp_rw [div_eq_inv_mul]
 exact gauge_lipschitzWith (((lip (-s.r)).sub ((lip s.u).comp
  ((gauge_lipschitz (show 0≤ s.g by linarith [s.hg])).comp (lip s.u⁻¹)))).add
  (LipschitzWith.const _))
def rate:=s.b.mu*(s.w-1/2)+s.b.edge
lemma free_eq {x:ℝ} (hx:0<x):
  s.r*(s.u*x-s.v*x)+s.u*(free x-free (s.v*x/s.u))=
   s.rate*x+s.b.mu/2*(x*log x):=by
 have hu:=s.hu.ne'
 unfold r free
 rw [log_div s.b.mu_pos.ne' hu,log_div (mul_ne_zero s.hv.ne' hx.ne') hu,
  log_mul s.hv.ne' hx.ne']
 field_simp
 unfold rate Band.edge Band.mu u v
 ring
lemma point_bound {x:ℝ} (hx:0<x):
  s.lhs (s.u*x)+s.rhs (s.v*x)≤
   3*s.u*exp (-s.g)+(s.rate+s.u*exp (-s.g))*x+
    s.u*exp (-s.g)*x^2+s.b.mu/2*(x*log x):=by
 unfold lhs rhs
 rw [mul_div_cancel_left₀ _ s.hu.ne']
 have hp:0< s.v*x/s.u:=div_pos (mul_pos s.hv hx) s.hu
 have hq:free (s.v*x/s.u)≤ gauge s.g (s.v*x/s.u)+exp (-s.g)*(1+x^2)/2:=by
  refine (free_le_gauge (show 0≤ s.g by linarith [s.hg]) hp).trans ?_
  have:s.v*x/s.u≤x:=by
   rw [div_le_iff₀ s.hu,mul_comm x]
   exact mul_le_mul_of_nonneg_right s.huv.le hx.le
  gcongr
 have m:=mul_pos s.hu (exp_pos (-s.g))
 linarith only [s.free_eq hx,mul_le_mul_of_nonneg_left hq s.hu.le,
  mul_le_mul_of_nonneg_left (gauge_le_free (show 0≤2*s.g by linarith [s.hg]) hx) s.hu.le,
  m,mul_nonneg m.le (sq_nonneg x)]
lemma bound:
  s.theta+(Config.expAvg s.b.a s.lhs+Config.expAvg s.b.b s.rhs)≤ s.fee:=by
 have h:=((mean_gauge s.b.pos s.gauge_lhs).add (mean_gauge s.b.pos' s.gauge_rhs)).le
  (mean_moment _ _ _ _) (fun _ hx↦s.point_bound hx)
 unfold fee Band.feeG theta
 rw [div_eq_mul_inv (100:ℝ)]
 unfold rate at h
 have m:=mul_pos s.hu (exp_pos (-s.g))
 unfold u at*
 linarith only [h,m]
def scale (z:ℂ):=(exp (-s.r):ℂ)*z
lemma wr:s.w≤ s.r:=by
 have h:=log_nonpos (div_nonneg s.b.mu_pos.le s.hu.le)
  ((div_le_one s.hu).mpr (show s.b.mu≤ s.u from sub_le_self _ s.hv.le))
 unfold r
 linarith
lemma scale_norm (z:ℂ): ‖s.scale z‖ =exp (-s.r)* ‖z‖ :=by
 rw [scale,norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
lemma unscale (z c:ℂ):
  z=exp s.r*(s.scale (z-c)+s.scale c):=by
 rw [scale,scale,←mul_add,sub_add_cancel,←mul_assoc,
  ←Complex.ofReal_mul,exp_pair,Complex.ofReal_one,one_mul]
lemma scale_small {z:ℂ} (hz: ‖z‖ ≤2*exp (s.w+s.g)):
  ‖s.scale z‖ ≤2*exp s.g:=by
 rw [scale_norm]
 refine (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans ?_
 rw [mul_left_comm,←exp_add]
 gcongr;linarith [s.wr]
variable {t:ℝ}
def Core (t:ℝ) (z:ℂ):=core (t*s.u) s.g (s.scale z)
def Left (t:ℝ) (c:ℂ):=left (t*s.u) s.g s.r (s.scale c)
def Right (t:ℝ) (z:ℂ):=right (t*s.u) s.g s.r (s.scale z)
lemma factor_scan (z c:ℂ) (j k:ℕ):
  (j.choose k:ℂ)*z^(j-k)=
   ∑p∈ Finset.range (j+1),∑q∈ Finset.range (k+1),
    s.Core t (z-c) p q*s.Left t c j p*s.Right t (z-c) k q:=
 factor (s.unscale z c) j k
lemma factor_left (ht:0< t) {d ε:ℝ} (hε:0< ε) {c:ℂ}
   (hc: ‖c‖ ≤exp (s.w+d*s.b.a-3*s.g)) {p j:ℕ} (hp:p≤j):
   ‖s.Left t c j p‖ ≤exp (d*s.b.a*(j-p:ℝ)+t*(s.lhs (j/t)+ ε)):=by
 have hv: ‖s.scale c‖ ≤exp (d*s.b.a-3*s.g):=by
   rw [scale_norm]
   refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
   rw [←exp_add,exp_le_exp]
   linarith [s.wr]
 unfold Left
 refine (left_bound (mul_pos ht s.hu) s.hg s.r hv hp).trans ?_
 rw [exp_le_exp,lhs,div_div]
 unfold G
 apply le_trans (b:=d*s.b.a*(j-p:ℝ)+t*s.lhs (j/t))
 · rw [lhs]
   exact le_of_eq (by rw [div_div];field_simp)
 · rw [lhs,div_div]
   linarith only [mul_pos ht hε]
lemma factor_right (ht:0< t) {ε reach:ℝ} (hε:0< ε) (hr:3*s.g≤reach)
  {z:ℂ} (hz: ‖z‖ ≤2*exp (s.w+s.g)) {q k:ℕ} (hq:q≤k):
  ‖s.Right t z k q‖ ≤exp (reach*(k-q:ℝ)+t*(s.rhs (k/t)+ ε)):=by
 unfold Right
 refine (right_bound (mul_pos ht s.hu) s.hg s.r (s.scale_small hz) hq).trans ?_
 rw [exp_le_exp,rhs,div_div]
 unfold G
 have qk:(q:ℝ)≤k:=by exact_mod_cast hq
 refine (add_le_add (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr qk)) le_rfl).trans ?_
 have he:=mul_pos ht hε
 rw [mul_add t _ ε]
 refine add_le_add le_rfl (le_add_of_le_of_nonneg ?_ he.le)
 exact le_of_eq (by field_simp)
lemma exp_gap:(exp (-s.r)*exp s.w)^2= s.b.mu/s.u:=by
 have hp:=div_pos s.b.mu_pos s.hu
 rw [←exp_add,pow_two,←exp_add,show-s.r+s.w+(-s.r+s.w)=
  log (s.b.mu/s.u) by unfold r;ring,exp_log hp]
lemma rms_value:
  (exp (-s.r)*(exp s.w+exp (s.w-s.g)))^2≤ s.b.mu/s.u+3*exp (-s.g):=by
 rw [sub_eq_add_neg,exp_add,←mul_one_add,←mul_assoc,mul_pow,s.exp_gap]
 have h:s.b.mu/s.u≤1:=(div_le_one s.hu).mpr (sub_le_self _ s.hv.le)
 have hg:exp (-s.g)≤1:=exp_le_one_iff.mpr (by linarith [s.hg])
 have m:=exp_pos (-s.g)
 have z:0≤(1+exp (-s.g))^2-1:=by nlinarith
 linarith only [mul_le_mul_of_nonneg_right h z,mul_le_mul_of_nonneg_right hg m.le]
variable {L:Type} [Fintype L]
lemma sum_cost {z:L→ℂ} (hr:RMS z (exp s.w+exp (s.w-s.g))):
  ∑l,(‖s.scale (z l)‖^2+exp (-s.g))≤
   Fintype.card L*(s.b.mu/s.u+4*exp (-s.g)):=by
 simp_rw [scale_norm,mul_pow,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
  Finset.card_univ,nsmul_eq_mul]
 have a:=mul_le_mul_of_nonneg_left hr.bound (sq_nonneg (exp (-s.r)))
 have b:=mul_le_mul_of_nonneg_left s.rms_value (Nat.cast_nonneg (α:=ℝ) (Fintype.card L))
 rw [mul_pow] at b
 linarith only [a,b]
lemma factor_core (ht:0< t) {z:L→ℂ} (hr:RMS z (exp s.w+exp (s.w-s.g)))
  (hz: ∀l,‖z l‖ ≤2*exp (s.w+s.g)) (p q:L→ℕ):
  ∏l,‖s.Core t (z l) (p l) (q l)‖ ≤exp (t*(Fintype.card L*s.theta)):=by
 unfold Core
 refine (Finset.prod_le_prod₀ (fun _ _↦norm_nonneg _) (fun l _↦
  core_bound (mul_pos ht s.hu) s.hg (s.scale_small (hz l)) (p l) (q l))).trans ?_
 rw [←exp_sum,←Finset.sum_div,←Finset.mul_sum,exp_le_exp]
 refine (div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (s.sum_cost hr) (mul_pos ht s.hu).le) (by simp)).trans ?_
 unfold theta
 have h:=mul_nonneg (mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card L)))
  (mul_nonneg s.hu.le (exp_pos (-s.g)).le)
 have q:=congrArg (fun x:ℝ=>t*(Fintype.card L:ℝ)*x) (div_mul_cancel₀ s.b.mu s.hu.ne')
 linarith only [h,q]
end Scan
end OAI.NumberTheory.RankCircuits.GScan
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
open HX.Obj
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {V:H.Obj}
set_option synthInstance.maxSize 2048 in
def gain (Δ d:G.R) (Y Z L:V.Flag):G.R:=
 Z.nd L^2-Y.nd L^2+2*d*(Z.ntr-Y.ntr- Δ)
set_option synthInstance.maxSize 2048 in
theorem legal_gain:Legal (@gain G _ H):=by
 refine legal_fun fun _ _ i=>plot_fun fun _ r _ a=>plot_fun fun _ s _ b=>
  plot_fun fun _ t _ y=>plot_fun fun _ u _ z=>plot_fun fun J w _ l=>?_
 have o:=((((i.reindex r).reindex s).reindex t).reindex u).reindex w
 have D:=(((a.reindex s).reindex t).reindex u).reindex w
 have d:=((b.reindex t).reindex u).reindex w
 have Y:=(y.reindex u).reindex w
 have Z:=z.reindex w
 have m:=Flag.legal_nd.map o
 have n:=Flag.legal_ntr.map o
 exact (Scale.legal_add.map ((Scale.legal_sub.map ((Scale.legal_pow 2).map ((m.app Z).app l))).app
  ((Scale.legal_pow 2).map ((m.app Y).app l)))).app
  ((Scale.legal_mul.map ((Scale.legal_mul.map (legal_auto (2:G.R) J)).app d)).app
   ((Scale.legal_sub.map ((Scale.legal_sub.map (n.app Z)).app (n.app Y))).app D))
set_option synthInstance.maxSize 2048 in
structure Cellar (V:H.Obj) where
 ε:G.R
 h:G.R
 ν:G.R
 c:G.R
 ρ:G.R
 Δ:G.R
 η:G.R
 B:V.Flag
 A:V.Flag
 r:G.R
namespace Cellar
variable (t:Cellar V)
set_option synthInstance.maxSize 2048 in
def Scales:=
 0< t.h∧0< t.ε∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (t.h) (t.ε)∧
 0< t.ν∧0< t.c∧t.c≤ t.ν∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((t.ν-t.c)*t.ε) (t.ν*t.h)∧
 0≤ t.η∧OAI.NumberTheory.RankCircuits.Growth.Grow (2) (t.η) (1)∧0≤ t.ρ∧OAI.NumberTheory.RankCircuits.Growth.Grow (2) (t.ρ) (t.h)
set_option synthInstance.maxSize 2048 in
structure Sound:Prop where
 scales:t.Scales
 unit:V.volumeUnit=V.dim
 close:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.h) (t.A.nd t.B) (2*t.ρ)
 trace:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (t.A.ntr-t.B.ntr-t.Δ) (t.h)
set_option synthInstance.maxSize 2048 in
def Radius (d:G.R):Prop:=0<d∧OAI.NumberTheory.RankCircuits.Growth.Grow (2) (d) (t.ε)∧OAI.NumberTheory.RankCircuits.Growth.Grow (2) (t.ε) (d)
set_option synthInstance.maxSize 2048 in
def stain (C:V.Flag):=t.A.nd C^2-t.B.nd C^2
variable {κD:HX.Sig G} {D:HX G κD} {U:D.Obj}
set_option synthInstance.maxSize 2048 in
structure Run (Y Z L:U.Flag) (C:V.Flag) (d:G.R):Prop where
 radius:t.Radius d
 unit:U.volumeUnit=U.dim
 bounded:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (Y.nd L) (t.ε)
 trace:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (Y.ntr-L.ntr) (t.h)
 trace_C:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (t.B.ntr-C.ntr) (t.h)
 power:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ε*t.h) (Y.nd L^2) (t.B.nd C^2)
 left:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (t.B.ntail C (-d)) (t.h)
 right:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (C.ntail t.B (-d)) (t.h)
 fee {s} (lo: -d≤ s) (hi:s≤d):OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ν*t.h) (t.c*t.A.nowe C s) (t.ν*Z.nowe L s+t.r)
set_option synthInstance.maxSize 2048 in
structure Coupe (C E P:V.Flag) (d e:G.R) (u:(NSA.fixed ℝ)):Prop where
 nn:0≤u
 le:u≤1
 ratio:G.res u=d/(d+e)
 gap:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (Prism.gap t.B C E u) (t.ε*t.h)
 bary:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ε) ((C.seg E u).nd (t.B+P)) (t.η*min d e)
 neutral:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (t.A.npair P-t.B.npair P) (t.ε*t.h)
set_option synthInstance.maxSize 2048 in
structure Win (C:V.Flag) (d x:G.R):Prop where
 radius:t.Radius d
 paid:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ν*t.ε*t.h) (t.c*t.stain C) (t.ν*x+4*d*t.r)
end Cellar
end OAI.NumberTheory.RankCircuits.Square.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glissando
open NSA Growth Square Curve Curve.Bundle HX HX.Obj
set_option synthInstance.maxSize 2048 in
lemma leak_congr {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} (gg:g≤ G)
  (R:X.Sub) {V V':X.Sub} (e:(HX.EqAt (NSA.Scale.eye (g) _) (V) (V'))):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) (R.leak V) (R.leak V'):=by
 have step (x y u:G.R) (h:x≤y+u) (h0:g.Tiny u.val):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) x y:=by
  have c:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) u 0:=by
   apply (C38.same gg).mpr
   rw [Scale.R.val_zero]
   change ¬Grow g.v 1 (u.val-0)
   rw [sub_zero]
   exact h0
  have j:=AlmostLE.add (AlmostLE.refl y) (AlmostEq.le c)
  rw [add_zero] at j
  exact AlmostLE.trans (AlmostLE.of_le h) j
 exact AlmostLE.antisymm (step _ _ _ (R.leak_triangle V' V) e.2.tiny)
  (step _ _ _ (R.leak_triangle V V') e.1.tiny)
variable {z:Station} {s:Slot} {M:Swatch} {g:Scale}
 {w D:(NSA.fixed ℝ)} {p:HPrime} {e:(NSA.fixed ℕ)}
 {f:(HX.Hom (z.X s) (z.X s))} {U V V':(z.X s).Sub}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 640000 in
theorem site_lower (hm:z.Worn M) (r:z.Room g s p e) (mc:M p= .canon)
  (su:z.Stable s g (f.image U)) (sv:z.Stable s g V) (eq:(HX.EqAt (NSA.Scale.eye (g) _) (V') (V))):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) ((z.G.res (z.fare p e))*(z.G.res s.b⁻¹)*((f.image U)).leak V-
    (z.etch s p e (f.image U)).leak (z.etch s p e V)) (
     ((z.slot s 0 M)).refund (z.slot s w M) f U V' p):=by
 have k:=refund_lower (z.slot s 0 M) (z.slot s w M) f U V' r.hp
 rw [z.slot_red r.live r.hp _ (hm p r.hp),mc] at k
 have gg:=r.gu.trans z.ug35
 have v':=sv.congr eq.symm
 have inv:g.Mod s.b⁻¹:=r.sm.2.1.of_between (inv_pos.mpr s.b_pos).le
  (by simpa only [one_div] using one_div_le_one_div_of_le s.a_pos s.lt.le)
 have small:Grow (z.G.res g.v) (z.G.res (z.fare p e)*z.G.res s.b⁻¹) 1:=by
  have km:Grow (z.G.res g.v) (z.G.res s.b⁻¹) 1:=
   (C38.changeG gg).mpr (B35.resMod gg inv)
  simpa only [one_mul] using Grow.mul r.fare_mod km
 have ll:=AlmostEq.mul_left (leak_congr gg (f.image U) eq.symm) small
 have ww:=leak_congr gg (z.etch s p e (f.image U)) (r.agree eq.symm)
 refine AlmostLE.trans (AlmostEq.le (AlmostEq.sub ll ww)) ?_
 refine AlmostLE.trans ?_ (AlmostLE.of_le ((projection_bound (z.vl s p e)
  (z.paint s p .canon (f.image U⊔V')) (z.paint s p .canon (f.image U))
  (z.paint s p .canon V')).trans k))
 rw [Sub.leak_eq]
 exact almost_shift (r.gap_lower v' (su.sup v') le_sup_right) (AlmostLE.refl (0:z.G.R)) (by unfold Station.etch;abel)
set_option synthInstance.maxSize 2048 in
private theorem single (hs:z.Live s) (hm:z.Worn M) (mc:M (z.q)= .canon)
   (ht:z.Worn (M.twist (z.q) e)):
   ((z.slot s w M)).Shrink (z.slot s w (M.twist (z.q) e)) ((fun p=>z.changeY s p ((M.twist (z.q) e) p) (M p)))∧ ∀L,(fee (z.slot s w M) ((fun p=>z.changeY s p ((M.twist (z.q) e) p) (M p))) L)=(z.etch s (z.q) e L).dim:=by
 have under:z.Under s (M.twist (z.q) e) M:=by
   intro p hp
   rw [Swatch.twist_at]
   split
   · exact z.sub_twist ..
   · exact z.sub_refl ..
 have sh:=z.slot_shrink hs w ht hm under
 refine ⟨sh,fun L=> ?_⟩
 have vm:=hm _ z.q_mem
 have vt:=ht _ z.q_mem
 rw [Swatch.twist_at_self] at vt
 refine Eq.trans (b:=((z.slot s w M)).wear ((fun p=>z.changeY s p ((M.twist (z.q) e) p) (M p))) L (z.q)) ?_ ?_
 · refine Eq.trans ?_ (Scale.sumOn_spike _ z.q_mem _)
   apply Scale.sumOn_congr
   · exact sh.legal_wear_p L
   · exact Scale.legal_spike _ _
   intro p hp
   split
   next h=>rw [h]
   next h=>
     have away:(((fun p=>z.changeY s p ((M.twist (z.q) e) p) (M p))) p).Surjective:=by
      dsimp
      rw [Swatch.twist_at_ne _ (Ne.symm h),z.changeY_self hs hp (hm p hp)]
      intro _ y;exact ⟨y,by simp⟩
     rw [wear,away.range]
     simp
 · simp only [wear]
   rw [z.slot_red hs z.q_mem w vm,Swatch.twist_at_self,
     ←z.range_powY hs z.q_mem vm vt,mc,z.dim_etch_eq]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 520000 in
private theorem delta64 (r:z.Room g s z.q e) (su:z.Stable s g (f.image U)) (sv:z.Stable s g V)
 (eq:HX.EqAt (g.eye _) V' V):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) ((z.etch s (z.q) e ((f.image U)⊔V')).dim-(z.etch s (z.q) e V').dim) (
    (z.G.res (z.fare ((z.q)) e))*(z.G.res s.a⁻¹)*((f.image U)).leak V):=by
 have v':=sv.congr eq.symm
 have l:=r.leak_contract (su.sup v') v'
 have sub:=z.etch_mono s e r.hp (show V'≤(f.image U)⊔V' from le_sup_right)
 rw [Sub.leak_eq,sup_eq_left.mpr sub,
  show ((f.image U)⊔V').leak V'=((f.image U)).leak V' by rw [Sub.leak_eq,sup_assoc,sup_idem,Sub.leak_eq]] at l
 have gg:=r.gu.trans z.ug35
 have m:Grow (z.G.res g.v) (z.G.res (z.fare z.q e)*z.G.res s.a⁻¹) 1:=by
  have km:Grow (z.G.res g.v) (z.G.res s.a⁻¹) 1:=
   (C38.changeG gg).mpr (B35.resMod gg r.sm.2.1)
  simpa only [one_mul] using Grow.mul r.fare_mod km
 exact AlmostLE.trans l (AlmostEq.le (AlmostEq.mul_left (leak_congr gg (f.image U) eq) m))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 920000 in
theorem coupon (md:g.Mod D) (r:z.Room g s (z.q) e) (mw:g.Mod w)
  (fare:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.u.v) (0+z.fare (z.q) e) (w))
  (hm:z.Worn M) (mc:M (z.q)= .canon)
  (su:z.Stable s g (f.image U)) (sv:z.Stable s g V)
  (cost:((z.slot s 0 M)).Budget z.u (z.slot s w M) f D)
  (xa: ∀L,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) ((((z.slot s 0 M)).d L:(NSA.fixed ℝ))) (D))
  (ua:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) (-D) ((((z.slot s 0 M)).d U:(NSA.fixed ℝ)))) (va:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) (-D) ((((z.slot s 0 M)).d V:(NSA.fixed ℝ))))
  [z.G.Light z.primes]:
  ∃k:HPrime→z.G.R,Legal k∧(∀p,0≤k p)∧
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (Scale.sumOn z.primes k) (5*z.G.res D+(z.G.res (z.fare ((z.q)) e))*(z.G.res s.a⁻¹)*((f.image U)).leak V)∧
   ∀{p i},z.Room g s p i→M p= .canon→
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) ((z.G.res (z.fare p i))*(z.G.res s.b⁻¹)*((f.image U)).leak V-(z.etch s p i (f.image U)).leak (z.etch s p i V)) (k p):=by
 let v:=z.ver s (z.powMat (z.q) e)
 let y:=z.ver s (z.powMat (z.q) (-e))
 let V':=v.image V
 have act:=(z.action r.live).toVertAction
 have eq:(HX.EqAt (NSA.Scale.eye (g) _) (V') (V)):=sv.scalar.pow_eq act r.gd r.mf
 refine ⟨((z.slot s 0 M)).refund (z.slot s w M) f U V',((z.slot s 0 M)).legal_refund_p (z.slot s w M) f U V',fun _=>((z.slot s 0 M)).refund_nonneg ..,
  ?_,fun r' canon=>site_lower hm r' canon su sv eq⟩
 have ht:z.Worn (M.twist (z.q) e):=by
  apply hm.twist
  have m:=r.mf
  rw [z.fare_eq] at m
  exact (B35.fareUndo z.q.log_bounds.1 m).mono r.gd
 obtain ⟨sh,hf⟩:=single (w:=w) r.live hm mc ht
 have sm:s.Mod z.u:=Slot.later35 r.sm r.gu
 have zero:z.u.Mod 0:=z.u.mod_zero
 have ms:=mw.mono r.gu
 have forward:=(z.slot_twist (e:=e) sm z.q_mem zero ms hm fare).coarsen r.gu
 have reverse:=(z.slot_twist_back (e:=e) sm z.q_mem zero ms hm fare).coarsen r.gu
 have vi:v.Injective:=(act.pow_bijective (z.fee35 (r.mf.mono r.gd))).1
 have yi:y.Injective:=by
  have h:v.comp y=Hom.id _:=(z.turn_inverse r.live (r.mf.mono r.gd)).1
  intro s a b heq
  have h':v.comp y a=v.comp y b:=by simp [heq]
  simpa [h] using h'
 have vb:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) (-D) ((((z.slot s w (M.twist (z.q) e))).d V':(NSA.fixed ℝ))):=by
  have i:=forward.push_inj vi V
  rw [add_zero] at i
  exact AlmostLE.trans va i
 have xb (L):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) ((((z.slot s w (M.twist (z.q) e))).d L:(NSA.fixed ℝ))) (D):=by
  have t:=reverse.push_inj yi L
  rw [add_zero] at t
  exact AlmostLE.trans t (xa _)
 have b:=rebate_upper (U:=U) (V:=V') (f:=f) (σ:=g) md (cost.coarsen r.gu) sh xa xb ua vb
 unfold Curve.Bundle.rebate at b
 refine AlmostLE.trans b ?_
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (5*z.G.res D+((fee (z.slot s w M) ((fun p=>z.changeY s p ((M.twist (z.q) e) p) (M p))) ((f.image U)⊔V'))-(fee (z.slot s w M) ((fun p=>z.changeY s p ((M.twist (z.q) e) p) (M p))) V'))) (_)
 rw [hf,hf]
 exact AlmostLE.add (AlmostLE.refl _) (delta64 r su sv eq)
end OAI.NumberTheory.RankCircuits.Glissando
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise
variable {S:Scene} {a:Chart S ι} {T:Tint}
open Filter Topology
namespace Beacon
open Mist
variable (B:Beacon A a)
def depth (i:A.Wire):=(2*beat)/B.T.minima i
namespace Good
variable {B} (g:B.Good)
include g
lemma base_pos (i:A.Wire):0<B.T.minima i:=by
 cases i
 · exact zero_lt_one
 · exact g.tint.δ_pos
lemma depth_pos (i:A.Wire):0<B.depth i:=
 div_pos (mul_pos (by norm_num) beat_pos) (g.base_pos i)
def band (i:A.Wire):Band:=
 ⟨B.T.minima i,2*B.T.minima i,g.base_pos i,by linarith [g.base_pos i]⟩
lemma depth_start (i:A.Wire):B.depth i*(g.band i).a=2*beat:=
 div_mul_cancel₀ _ (g.base_pos i).ne'
lemma depth_end (i:A.Wire):B.depth i*(g.band i).b=4*beat:=by
 change _*(2*(g.band i).a)=_
 rw [mul_left_comm,g.depth_start];ring
lemma ell (i:A.Wire):(g.band i).ell=Real.log 2:=by
 rw [Band.ell,band]
 dsimp
 rw [mul_div_cancel_right₀ _ (g.base_pos i).ne']
def area (d:ℝ) (i:A.Wire):=(frame a).slab (g.band i)∩halo (A.color i) d
lemma moment_limit (i:A.Wire):
  Tendsto (fun d=>(frame a).moment (g.area d i)) (𝓝[>] 0)
   (𝓝 (Real.log 2*(A.color i).mass)):=by
 rw [←g.ell i]
 exact through_limit ..
variable {d:ℝ}
def desk (hd:0<d):Desk (frame a) A.Wire B.G.Port where
 U:=g.area d
 win i:=⟨((frame a).slab_cell (g.band i)).inter (halo_cell _ hd),
  g.band i,inter_subset_left⟩
 tag:=B.G.mark
 d:=2*beat
lemma fits (hd:0<d):B.J.Fits (g.desk hd) where
 cover s p hp:=by
  obtain ⟨i,e,cone,r⟩:=g.cover s p hp
  exact ⟨i,e,r,halo_cover _ hd cone⟩
 low:=g.low
 pos:=mul_pos (by norm_num) beat_pos
end Good
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise
variable {S:Scene} {a:Chart S ι} {T:Tint}
namespace Prism.Valid
open Laser
variable {P:Prism A} {r:ℝ} (g:P.Valid r)
include g
lemma edge (j s t) (h:Fleet.kept j s t):(g.stencil a).has j s t:=by
 obtain ⟨i,rfl,rfl⟩:=h
 exact (g.facet j.1.2).edge j.2.1 i j.2.2
lemma sum (j s t) (h:Fleet.kept j s t):
  P.D s+P.D t⊆P.Z j:=by
 obtain ⟨i,rfl,rfl⟩:=h
 rintro _ ⟨p,hp,q,hq,rfl⟩
 change u j.1.1 (p+q)∈ interior (P.screen j).D
 rw [u_add]
 have e:=(g.facet j.1.2).exact_match j.2.1 i j.2.2
 have sub:interior ((P.F j.1.2).x i j.2.2).D+interior ((P.F j.1.2).y j.2.1 i).D
   ⊆(P.screen j).D:=Set.add_subset_iff.mpr fun _ hx _ hy=>
    (e _ (interior_subset hx) _ (interior_subset hy)).1
 exact interior_maximal sub isOpen_interior.add_right (Set.add_mem_add hp hq)
lemma agree (j s t) (h:Fleet.kept j s t) (p q)
  (hp:p∈P.D s) (hq:q∈P.D t):
  P.slot_score s p+P.slot_score t q=P.out_score j (p+q):=by
 obtain ⟨i,rfl,rfl⟩:=h
 have e:=(g.facet j.1.2).exact_match j.2.1 i j.2.2
  (u j.1.1 p) (interior_subset hp) (u j.1.1 q) (interior_subset hq)
 rw [←u_add] at e
 exact Prod.ext (ray_add j.1.1 _ _ _) (Prod.ext e.2.1 e.2.2)
lemma gap (j s t) (h:(g.stencil a).has j s t) (nk: ¬Fleet.kept j s t)
   (p) (hp:p∈closure (P.D s)) (q) (hq:q∈closure (P.D t))
   (hz:p+q∈closure (P.Z j)):
   Tone.Up (P.slot_score s p+P.slot_score t q-P.out_score j (p+q)):=by
 have hx:u s.1.1 p∈(P.bulb s).D:=home _ (g.bulb_good _) hp
 have hy:u t.1.1 q∈(P.bulb t).D:=home _ (g.bulb_good _) hq
 have hc:u j.1.1 (p+q)∈(P.screen j).D:=home _ (g.gz _).toGood hz
 rcases s with ⟨⟨i,x⟩,⟨l,b⟩|_⟩
 case inr=>exact False.elim h
 rcases t with ⟨⟨i',y⟩,_ | ⟨n,l'⟩⟩
 · exact False.elim h
 rcases j with ⟨⟨k,z⟩,n',b'⟩
 obtain ⟨fx,fy⟩:=g.chi x y z l b n l' n' b' h
 dsimp only [slot_score,out_score,score,Tone.Up,
   Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
 rw [fx,fy]
 simp only [sub_nonpos,sub_eq_zero,sub_pos]
 intro e
 have gx:=(g.facet x).gx l b
 have gy:=(g.facet y).gy n l'
 rw [fx] at gx
 rw [fy] at gy
 obtain ⟨ix,iy⟩:=Laser.trace (i:=i) (j:=i') (k:=k) (p:=p) (q:=q)
   g.tint gx gy ((g.facet z).gz n' b') hx hy hc e
 subst i
 subst i'
 refine ⟨ray_add k _ _ _,?_⟩
 change u k (p+q)∈_ at hc
 rw [u_add] at hc ⊢
 intro hs
 obtain ⟨s0,s1⟩:=g.select x y z l b n l' n' b' h _ hx _ hy hc hs
 refine ⟨s0,lt_of_not_ge fun ht=>nk ?_⟩
 obtain ⟨ex,ey,el,en,eb⟩:=s1 ht
 subst x
 subst y
 cases el
 cases en
 cases eb
 exact ⟨_,rfl,rfl⟩
lemma scores:Nonempty (g.stencil a).Scores:=
 Stencil.tunes (fun s=>compact_zone _ (g.bulb_good s)) P.slot_score P.out_score
  (fun s=>score_cont _ _ _ (g.bulb_good s))
  (fun j=>score_cont _ _ _ (g.gz j).toGood) g.agree g.gap
end Prism.Valid
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W' :Type*} {α:W→Type} {β:W'→Type} {ι:Type}
variable {P:Ports}
namespace Block
def Same (A B:Block α P):Prop:=
 ∃r:Ctx.Reindex A.c B.c,(∀i,A.s i=B.s (r.a i))∧
  AntisymmRel (· ≤ ·) A.t (B.t.pull r.b)
namespace Same
variable {A B C D:Block α P}
theorem of_eq (r:Ctx.Reindex A.c B.c)
   (hs: ∀i,A.s i=B.s (r.a i)) (ht:A.t=B.t.pull r.b):Same A B:=
 ⟨r,hs,ht.le,ht.ge⟩
theorem refl (A:Block α P):Same A A:=
 of_eq (.refl _) (fun _=>rfl) (Test.pull_id A.t).symm
theorem symm (h:Same A B):Same B A:=by
 obtain ⟨r,s,t⟩:=h
 refine ⟨r.symm,?_,?_⟩
 · intro i
   exact (show A.s (r.a.symm i)=B.s i by rw [s,r.a.apply_symm_apply]).symm
 · have h:=And.intro (Test.pull_mono t.2 r.b.symm) (Test.pull_mono t.1 r.b.symm)
   rw [Test.pull_pull,show r.b∘r.b.symm= id from funext (fun _=>r.b.apply_symm_apply _),
    Test.pull_id] at h
   exact h
theorem trans (h:Same A B) (k:Same B C):Same A C:=by
 obtain ⟨r,s,t⟩:=h
 obtain ⟨r',s',t'⟩:=k
 refine ⟨r.trans r',fun i=>(s i).trans (s' _),t.trans ?_⟩
 have h:=And.intro (Test.pull_mono t'.1 r.b) (Test.pull_mono t'.2 r.b)
 rw [Test.pull_pull] at h
 exact h
theorem prod (h:Same A B) (k:Same C D):
   Same (A.prod C) (B.prod D):=by
 obtain ⟨r,s,t⟩:=h
 obtain ⟨r',s',t'⟩:=k
 refine ⟨r.prod r',?_,?_⟩
 · rintro (i|i);exact s i;exact s' i
 · have h:AntisymmRel (· ≤ ·)
      (A.t.pull Prod.fst+C.t.pull Prod.snd)
      (((B.t.pull Prod.fst)+D.t.pull Prod.snd).pull (r.b.prodCongr r'.b)):=by
    rw [Test.add_pull,Test.pull_pull,Test.pull_pull]
    change AntisymmRel (· ≤ ·) _ (B.t.pull (r.b∘Prod.fst)+D.t.pull (r'.b∘Prod.snd))
    rw [←Test.pull_pull, ←Test.pull_pull]
    exact ⟨add_le_add (Test.pull_mono t.1 _) (Test.pull_mono t'.1 _),
     (add_le_add) (Test.pull_mono t.2 _) (Test.pull_mono t'.2 _)⟩
   exact h
theorem map (h:Same A B) (ρ:Rename α β):
  Same (A.map ρ) (B.map ρ):=by
 obtain ⟨r,s,t⟩:=h
 exact ⟨r.map ρ,s,t⟩
theorem bag (h:Same A B):A.slots.bag=B.slots.bag:=
 h.elim fun r _=>r.bag
theorem size (h:Same A B):A.slots.size=B.slots.size:=by
 simpa only [SlotList.card_bag] using congrArg Multiset.card h.bag
theorem cost {K:Clock} {v} {A B:Block α (K.ports v)}
  (h:Same A B) {p:Db α K} (hp:p.Invariant):
  p.cost v A= p.cost v B:=by
 obtain ⟨r,s,t⟩:=h
 unfold Db.cost
 rw [←hp.reindex r,(show A.s=B.s∘r.a from funext s)]
 exact le_antisymm (hp.mono _ _ (add_le_add le_rfl t.1)) (hp.mono _ _ (add_le_add le_rfl t.2))
end Same
theorem prod_comm (A B:Block α P):
  Same (A.prod B) (B.prod A):=by
 refine Same.of_eq
  ⟨Equiv.sumComm A.c.I B.c.I,Equiv.prodComm A.c.Ω B.c.Ω,
   by rintro (_|_)<;>rfl,by rintro (_|_) x<;>rfl⟩
  (by rintro (_|_)<;>rfl) ?_
 change A.t.pull Prod.fst+B.t.pull Prod.snd=
  (B.t.pull Prod.fst+A.t.pull Prod.snd).pull Prod.swap
 rw [Test.add_pull,Test.pull_pull,Test.pull_pull]
 exact add_comm ..
theorem prod_assoc (A B C:Block α P):
  Same ((A.prod B).prod C) (A.prod (B.prod C)):=by
 refine Same.of_eq
  ⟨Equiv.sumAssoc A.c.I B.c.I C.c.I,Equiv.prodAssoc A.c.Ω B.c.Ω C.c.Ω,
   by rintro ((_|_)|_)<;>rfl,by rintro ((_|_)|_) x<;>rfl⟩
  (by rintro ((_|_)|_)<;>rfl) ?_
 change (A.t.pull Prod.fst+B.t.pull Prod.snd).pull Prod.fst+C.t.pull Prod.snd=
  (A.t.pull Prod.fst+(B.t.pull Prod.fst+C.t.pull Prod.snd).pull Prod.snd).pull
    (Equiv.prodAssoc _ _ _)
 simp only [Test.add_pull,Test.pull_pull]
 exact add_assoc ..
local instance:Unique (nil:Block α P).c.Ω:=
 ⟨⟨fun i=>Empty.elim i⟩,fun _=>funext fun i=>Empty.elim i⟩
theorem prod_nil (A:Block α P):Same (A.prod .nil) A:=by
 let Ω:=(nil:Block α P).c.Ω
 let e:A.c.Ω× Ω≃A.c.Ω:=
  ⟨Prod.fst,fun x=>(x,default),
    fun _=>Prod.ext rfl (Subsingleton.elim ..),fun _=>rfl⟩
 refine Same.of_eq
  ⟨Equiv.sumEmpty A.c.I Empty,e,
    by rintro (_|i);rfl;exact Empty.elim i,
    by rintro (_|i) x;rfl;exact Empty.elim i⟩
  (by rintro (_|i);rfl;exact Empty.elim i) ?_
 exact add_zero (A.t.pull (Prod.fst:A.c.Ω× Ω→_))
theorem nil_prod (A:Block α P):Same (nil.prod A) A:=
 (prod_comm ..).trans (prod_nil ..)
end Block
end OAI.NumberTheory.EllipticRank.Gems
end
end
-- Rebase.Count and the two local matrix laws come from B070Counts.
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable (z:Plates true) [Rooted z]
variable {s t p k} (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
theorem res_lo_ker {r w} (lr:r≤ s) (lw:w≤ t) (hr:z.Pairing r w p k):
  (z.resY s r p .canon).image (z.lo s t p).ker≤(z.lo r w p).ker:=by
 rw [Hom.image_le]
 intro _ x hx
 rw [Hom.mem_preimage,Hom.mem_ker,←Hom.comp_apply,
  ←(z.focus_comm h lr lw hr).1,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s t p k} (h:z.Pairing s t p k)
include u h
set_option synthInstance.maxSize 2048 in
theorem res_lo {w} (lw:w≤ s) (hw:z.Pairing w t p k):
   (z.resY s w p .canon).image (z.knot U s p .canon⊓(z.lo s t p).ker)=
     z.knot U w p .canon⊓(z.lo w t p).ker:=by
 apply le_antisymm
 · exact le_inf
     ((Hom.image_mono _ inf_le_left).trans (u.res_canon h.low h.has lw).le)
     ((Hom.image_mono _ inf_le_right).trans (z.res_lo_ker h lw le_rfl hw))
 intro _ y hy
 obtain ⟨my,ky⟩:=Sub.mem_inf.mp hy
 let x:=(w.t+t.t)*p.log
 have hx:z.Slim x:=slim64 hw
 have width:=z.slim_width hx
 have i:((((z.ey w p x).pair (z.ey t p x)).image (z.bind U p x)).contains (y.pair 0)):=by
   apply Hom.image_mono _ (u.arc h.has hx w.a_pos w.b)
   rw [u.joint hw rfl]
   simp [my,Hom.mem_ker.mp ky]
 obtain ⟨a,ma,e⟩:=Hom.mem_image.mp i
 have et:z.ey t p x a=0:=by simpa using congrArg El.snd e
 refine Hom.mem_image.mpr ⟨_,Sub.mem_inf.mpr
   ⟨u.ey h.low h.has width (Hom.mem_image_of_mem _ ma),?_⟩,?_⟩
 · rw [Hom.mem_ker,←Hom.comp_apply,z.lo_ey h width,Hom.comp_apply,et,Hom.apply_zero]
 rw [←Hom.comp_apply,z.resY_ey h.low lw h.has width]
 simpa using congrArg El.fst e
set_option synthInstance.maxSize 2048 in
theorem layer {w} (lw:w≤ s) (hw:z.Pairing w t p k):
  (z.knot U s p .canon).leak (z.lo s t p).ker-
   (z.knot U w p .canon).leak (z.lo w t p).ker=
  (z.knot U s p .canon⊓(z.resY s w p .canon).ker).leak (z.lo s t p).ker:=by
 unfold Sub.leak
 rw [←u.res_lo h lw hw,←u.res_canon h.low h.has lw,
  inf_assoc,inf_comm (z.resY s w p .canon).ker _,←inf_assoc]
 linarith [(z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon),
  (z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon⊓(z.lo s t p).ker)]
set_option synthInstance.maxSize 2048 in
theorem free_layer {w} (lw:w≤ s) (wi:w.I= s.I):
  (z.knot U s p .canon⊓(z.resY s w p .canon).ker).Free z.B
   (z.mass U*z.G.res ((s.t-w.t)*t.ell)):=by
 have l:=h.low
 have lw':=l.mono lw
 rw [←h.bands,show (s.t-w.t)*s.ell= s.mu-w.mu by
  unfold Slot.mu Slot.ell;rw [wi,sub_mul],
  Scale.res_sub (mm64 l) (mm64 lw'),mul_sub]
 apply (u.free_knot l h.has _).kernel
 rw [u.res_canon l h.has lw]
 exact u.free_knot lw' h.has _
end Sync
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
def angle (s t p):=b.spread (z.lo s t p).ker
set_option synthInstance.maxSize 2048 in
omit [Rooted z] in
theorem legal_angle:Legal b.angle:=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun I u _ q=>?_
 have a:=(x.reindex r).reindex u
 have c:=y.reindex u
 have d:=legal_auto Mode.canon I
 have m:=((z.legal_Y.map a).app q).app d
 have l:=((z.legal_Lens.map a).app c).app q
 have h:=((z.legal_lo.map a).app c).app q
 exact (((b.legal_spread.map a).app q).app d).app (((Hom.legal_ker.map m).app l).app h)
variable {s t p k} (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
theorem layer_gap {w} (lw:w≤ s) (wi:w.I= s.I)
  (hw:z.Pairing w t p k):
  b.amount*z.G.res ((t.t-(s.t-w.t))*p.log/t.b)*
   z.G.res ((s.t-w.t)*t.ell)≤b.angle s t p-b.angle w t p:=by
 have l:=h.low
 have r:=h.high
 have hp:=h.has
 have lw':=hw.low
 have t0:=((w.le_def s).mp lw).2
 rw [mul_comm b.amount,mul_assoc,amount,sub_mul (z.mass _)]
 unfold angle spread
 rw [sub_sub_sub_comm,b.syncU.layer h lw hw,b.syncL.layer h lw hw]
 exact spread_roll (inf_le_inf (z.knot_mono b.le ..) le_rfl) (z.free_Y_mass l hp z.valid_canon)
  (b.syncL.free_layer h lw wi) (b.syncU.free_layer h lw wi)
  (mul_le_mul_of_nonneg_right (z.mass_mono b.le) (by
   have m:=((l.mod.2.2.sub lw'.mod.2.2).mul (z.d.mod_one.of_between t.ell_pos.le t.ell_lt.le)).mono (d64 z)
   rw [←Scale.res_zero (G:=z.G)]
   exact (Scale.res_le_iff z.G.mod_zero m).mpr
    (AlmostLE.of_le (mul_nonneg (sub_nonneg.mpr t0) t.ell_pos.le))))
  ((bar64 (z:=z) (by
   rw [div_eq_mul_inv]
   exact ((r.mod.2.2.sub (l.mod.2.2.sub lw'.mod.2.2)).mul
    ((z.log_mod p hp).mono z.gaps_d.1.le)).mul
     (r.mod.2.1.of_between (inv_pos.mpr t.b_pos).le (inv_anti₀ t.a_pos t.lt.le)))).trans
    (half_le_self z.B_pos.le))
  ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (z.lo_ker_layer h lw wi))
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real NumberField Filter
variable {F:Type} [Field F] {I L:Type} [Fintype I] [Fintype L]
variable {A U:Type}
theorem cert (s:I→Scan) (σ:Arch F) (d:ℝ)
   (z:I×L→A→𝓞 F) (u:A→U) (c:I→L→U→ℂ)
   (hr: ∀i x,RMS (fun l↦σ (z (i,l) x)-c i l (u x))
    (exp (s i).w+exp ((s i).w-(s i).g)))
   (hz: ∀i l x,‖σ (z (i,l) x)-c i l (u x)‖ ≤2*exp ((s i).w+(s i).g))
   (hc: ∀i l x,‖c i l (u x)‖ ≤exp ((s i).w+d*(s i).b.a-3*(s i).g)):
   ∃C:Config.Cert (fun P↦(s P.1).b) z u σ d,
    C.bound≤ Fintype.card L* ∑i,(s i).fee:=by
 obtain ⟨reach,hre⟩:=Finite.exists_le (fun i↦3*(s i).g)
 refine ⟨{
   reach:=reach
   theta:= ∑i,Fintype.card L*(s i).theta
   g:=fun P↦(s P.1).lhs
   h:=fun P↦(s P.1).rhs
   gauge_g:=fun P↦(s P.1).gauge_lhs
   gauge_h:=fun P↦(s P.1).gauge_rhs
   factor:= ?_ },?_⟩
 · intro M ε _ hε
   filter_upwards [eventually_gt_atTop 0] with t ht
   have ht':(0:ℝ)< t:=by exact_mod_cast ht
   let y (P:I×L) (x:A):=σ (z P x)-c P.1 P.2 (u x)
   refine ⟨fun P x↦(s P.1).Core t (y P x),
    fun P b↦(s P.1).Left t (c P.1 P.2 b),
    fun P x↦(s P.1).Right t (y P x),
    fun P x j k↦(s P.1).factor_scan _ _ _ _,
    ?_,fun P x _ _ hp _↦(s P.1).factor_left ht' hε (hc _ _ x) hp,
    fun P x _ _ hq _↦(s P.1).factor_right ht' hε (hre _) (hz _ _ x) hq⟩
   intro x p q _ _
   rw [norm_prod,Fintype.prod_prod_type]
   refine (Finset.prod_le_prod₀ (fun _ _↦Finset.prod_nonneg (fun _ _↦norm_nonneg _))
    (fun i _↦(s i).factor_core ht' (hr i x) (fun l↦hz i l x)
     (fun l↦p (i,l)) (fun l↦q (i,l)))).trans ?_
   rw [←exp_sum,←Finset.mul_sum,exp_le_exp]
   exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) ht'.le
 · simp only [Config.Cert.bound,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,←Finset.sum_add_distrib]
   rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun i _↦ ?_
   rw [←mul_add]
   exact mul_le_mul_of_nonneg_left (s i).bound (Nat.cast_nonneg _)
open DeskTheory DeskTheory.Coupon
variable [NumberField F] {K:Type} [Field K] [NumberField K]
lemma wt_base (ι:K →+* F) (f:Arch K→ℝ):
  wt F* ∑σ:Arch F,f (σ.comp ι)=wt K* ∑σ,f σ:=by
 classical
 let:=ι.toAlgebra
 rw [←Fintype.sum_fiberwise (fun σ:Arch F↦σ.comp ι),Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun σ _↦ ?_
 let:=σ.toAlgebra
 let e:{ τ:Arch F // τ.comp ι= σ }≃(F→ₐ[K] ℂ):=
  { toFun:=fun τ↦⟨τ.val,RingHom.ext_iff.mp τ.property⟩
    invFun:=fun τ↦⟨τ.toRingHom,RingHom.ext (fun x↦τ.commutes x)⟩
    left_inv:=fun _↦rfl
    right_inv:=fun _↦rfl }
 rw [Finset.sum_congr rfl (g:=fun _↦f σ) (fun τ _↦congrArg f τ.property),
  Finset.sum_const,Finset.card_univ,Fintype.card_congr e,AlgHom.card,nsmul_eq_mul,
  wt,wt,←Module.finrank_mul_finrank ℚ K F,Nat.cast_mul]
 have:0<(Module.finrank K F:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 field_simp
variable (ι:K →+* F)
variable {s:I→Finset (L→𝓞 K)} {M:Type}
def port (z:I→L→M→𝓞 K) (p:I×L) (x:Symbols s M):=
 RingOfIntegers.mapRingHom ι (reading z p.1 p.2 x)
variable {ι} {b:I→Band} {w:I→ℝ} {g:I→Arch K→ℝ} {z:I→L→M→𝓞 K}
omit [NumberField F] in
lemma cert_port (hs: ∀i,HR.Alphabet (w i) (g i) (s i))
  (hg: ∀i σ,10≤ g i σ) (hsym: ∀i σ,g i (star σ)= g i σ)
  (τ:Arch F) (d:ℝ) (q:M→U)
  (hf: ∀i l,Forecast (b i) (w i) (g i (τ.comp ι)) (fun m↦τ.comp ι (z i l m)) d q):
  ∃C:Config.Cert (fun p↦b p.1) (port (s:=s) ι z) (fun a↦q a.1) τ d,
   C.bound≤ Fintype.card L*
    ∑i,((b i).feeG (w i)+100/(b i).a*exp (-g i (τ.comp ι))):=by
 let σ:=τ.comp ι
 unfold Forecast at hf
 choose c hc using hf
 have h (i l) (x:Symbols s M):
   ‖τ (port ι z (i,l) x)-c i l (q x.1)- σ ((x.2 i).val l)‖ ≤exp (w i-g i σ):=by
  change ‖σ (↑(z i l x.1)+ ↑((x.2 i).val l))-_-_‖ ≤_
  rw [map_add,sub_right_comm,add_sub_cancel_right]
  exact (hc i l x.1).1
 refine cert (fun i↦⟨b i,w i,g i σ,hg i σ⟩) τ d _ _ c
  (fun i x↦((hs i).rms_norm (x.2 i).property σ).close (exp_pos _).le (fun l↦h i l x))
  ?_ (fun i l x↦(hc i l x.1).2)
 intro i l x
 change _≤2*exp (w i+g i σ)
 rw [two_mul]
 exact (norm_le_norm_sub_add _ _).trans
  (add_le_add ((h i l x).trans (exp_le_exp.mpr (by linarith [hg i σ])))
   ((hs i).bound_norm (x.2 i).property σ (hsym i σ) l))
omit [NumberField K] [Fintype L] in
lemma e_symbols [Nonempty M] [Finite M] (hs: ∀i,(s i).Nonempty):
  log (Nat.card (Symbols s M))=log (Nat.card M)+ ∑i,log (s i).card:=by
 unfold Symbols
 rw [Nat.card_prod,Nat.card_pi]
 simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.cast_mul,Nat.cast_prod]
 have hp (i):0<((s i).card:ℝ):=Nat.cast_pos.mpr (Finset.card_pos.mpr (hs i))
 rw [log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
  (Finset.prod_pos (fun i _↦hp i)).ne',log_prod (fun i _↦(hp i).ne')]
lemma range_fst {A B:Type} [Nonempty B] (f:A→U):
  Config.rangeLog (fun x:A×B↦f x.1)=Config.rangeLog f:=by
 rw [Config.rangeLog,Config.rangeLog]
 have:Set.range (fun x:A×B↦f x.1)= Set.range f:=by ext;simp
 rw [this]
variable [Nonempty M] [Finite M] {S:Scene} {P:Setup F S}
lemma ok {x:Desk P (Symbols s M)} (hx:Marker x (fun p↦b p.1) (port ι z))
   (hs: ∀i,HR.Alphabet (w i) (g i) (s i))
   (hg: ∀i σ,10≤ g i σ) (hsym: ∀i σ,g i (star σ)= g i σ):
   DeskOK ι b w g z x:=by
 refine ⟨fun i l↦hx.tag (i,l),?_,?_⟩
 · rw [hx.e,e_symbols (fun i↦(hs i).nonempty),Fintype.sum_prod_type]
   simp [Finset.sum_sub_distrib,add_sub_assoc]
 intro d hd U q hf
 choose C hC using (fun τ↦cert_port hs hg hsym τ d (q (τ.comp ι))
   (fun i l↦hf i l (τ.comp ι)))
 refine (hx.liquid (fun τ a↦q (τ.comp ι) a.1) (fun _↦d) (fun _↦hd) C).trans ?_
 have ne (i):Nonempty ↥(s i):=(hs i).nonempty.to_subtype
 simp_rw [range_fst]
 let cost (σ:Arch K):= ∑i,((b i).feeG (w i)+100/(b i).a*exp (-g i σ))
 refine le_trans (b:=wt K* ∑σ,(d*Config.rangeLog (q σ)+Fintype.card L*cost σ))
   ?_ (le_of_eq ?_)
 · rw [←wt_base ι]
   refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _↦ ?_)
    (by unfold wt;positivity)
   exact add_le_add le_rfl (hC τ)
 · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,mul_add,
    ←mul_assoc,mul_left_comm (wt K)]
   unfold cost
   congr 2
   rw [Finset.sum_comm,Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _↦ ?_
   rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Embeddings.card,nsmul_eq_mul,←Finset.mul_sum]
   have h:0<(Module.finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
   unfold wt
   field_simp<;>ring
end OAI.NumberTheory.RankCircuits.GScan
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
open HX.Obj Estimate64
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {V:H.Obj}
set_option synthInstance.maxSize 2048 in
def bill (X L:V.Flag) (d:G.R):=X.nd L^2+2*d*(X.ntr-L.ntr)+d^2
set_option synthInstance.maxSize 2048 in
theorem tail_change (unit:V.volumeUnit=V.dim) (X L:V.Flag) (d:G.R):
  X.ntail L d^2-X.ntail L (-d)^2=
   bill X L d-(X.ntail L (-d)^2+L.ntail X (-d)^2):=by
 have e:=X.unitPt.tail_sum L.unitPt d
 rw [Arena.Pt.d_shift_sq,Obj.mass_unitView,←unit,div_self V.volumeUnit_pos.ne',mul_one] at e
 change X.ntail L d^2+L.ntail X (-d)^2=bill X L d at e
 rw [←e];ring
namespace Cellar
variable {t:Cellar V} (g:t.Sound)
include g
set_option synthInstance.maxSize 2048 in
theorem Sound.movement:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (t.A.nd t.B) (t.h):=by
 exact laxBound g.close (t.A.nd_nonneg t.B) (twice g.scales.2.2.2.2.2.2.2.2.2.2)
set_option synthInstance.maxSize 2048 in
theorem Sound.delta:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (t.Δ) (t.h):=by
 have i:=((absDown ((t.A.abs_ntr_sub_le_nd₁ t.B).trans (t.A.nd₁_le_nd t.B))).trans g.movement)
 simpa only [sub_sub_cancel] using dif i (Much.grow g.trace)
namespace Run
variable {κD:HX.Sig G} {D:HX G κD} {U:D.Obj} {Y Z L:U.Flag} {C:V.Flag} {d:G.R}
 (r:t.Run Y Z L C d)
include r
set_option synthInstance.maxSize 2048 in
theorem pair_tails:
  OAI.NumberTheory.RankCircuits.Growth.Grow (2) (t.A.ntail C (-d)) (t.h)∧OAI.NumberTheory.RankCircuits.Growth.Grow (2) (C.ntail t.A (-d)) (t.h):=by
 have i:=t.A.abs_ntail_sub C t.B C (-d)
 have j:=C.abs_ntail_sub t.A C t.B (-d)
 rw [C.nd_self] at i j
 rw [add_zero] at i
 rw [zero_add] at j
 exact ⟨subOf ((absDown i).trans g.movement) (Much.grow r.left),
  subOf ((absDown j).trans g.movement) (Much.grow r.right)⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem bite:
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ν*t.ε*t.h) (t.c*bill t.A C d) (t.ν*bill Z L d+4*d*t.r):=by
 have dp:=r.radius.1
 obtain ⟨hp,ep,he,np,cp,cn,_⟩:=g.scales
 obtain ⟨s,lo,hi,p⟩:=Arena.Pt.exists_tail_change_le_weights
  t.A.unitPt C.unitPt Z.unitPt L.unitPt (neg_le_self dp.le) cp.le np.le
 change t.c*(t.A.ntail C d^2-t.A.ntail C (-d)^2)≤
  t.ν*(Z.ntail L d^2-Z.ntail L (-d)^2)+
   2*(d- -d)*(t.c*t.A.nowe C s-t.ν*Z.nowe L s) at p
 rw [tail_change g.unit,tail_change r.unit] at p
 have i:=r.pair_tails g
 have nn:=mul_ne_zero np.ne' hp.ne'
 have tails:=smallSum (tinySquare he i.1 hp.ne') (tinySquare he i.2 hp.ne')
 have lt:=prod tails (down cp.le cn) np.ne'
 rw [mul_comm (t.ε*t.h),mul_comm _ t.c,←mul_assoc] at lt
 have k:=four r.radius.2.1
 have l:=(r.fee lo hi).mul (mul_nonneg (by norm_num:(0:G.R)≤4) dp.le)
  (show Grow 2 (4*d*(t.ν*t.h)) (t.ν*t.ε*t.h) by
   rw [show t.ν*t.ε*t.h=t.ε*(t.ν*t.h) by ring]
   exact k.mul (Grow.refl _))
 refine plus l (.inr (show ¬Grow 2 (t.ν*t.ε*t.h)
  (t.c*(t.A.ntail C (-d)^2+C.ntail t.A (-d)^2)-0) by rw [sub_zero];exact lt)) ?_
 linarith only [p,mul_nonneg np.le (add_nonneg (sq_nonneg (Z.ntail L (-d))) (sq_nonneg (L.ntail Z (-d))))]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem target:
   let a:=bill Z L d-gain t.Δ d Y Z L
   OAI.NumberTheory.RankCircuits.Growth.Grow (2) (a) (t.ε^2)∧OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ε*t.h) (a) (bill t.A C d-t.stain C):=by
 have eq:bill Z L d-gain t.Δ d Y Z L=
    Y.nd L^2+d^2+2*d*(t.Δ+(Y.ntr-L.ntr)):=by
   unfold bill gain;ring
 rw [eq]
 constructor
 · have v:=(g.delta.add (Much.grow r.trace)).trans (Much.grow g.scales.2.2.1)
   have m:=(twice r.radius.2.1).mul v
   rw [←sq] at m
   exact ((r.bounded.pow 2).add (r.radius.2.1.pow 2)).add m
 · unfold bill stain
   have ms:=smallSum (smallSum (flip g.trace) r.trace) (flip r.trace_C)
   have p:=prod ms (twice r.radius.2.1) g.scales.2.1.ne'
   rw [mul_comm t.h] at p
   refine plus r.power (near p (show _-(0:G.R)≤_ from (sub_zero _).le)) ?_
   exact le_of_eq (by ring)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem win:t.Win C d (gain t.Δ d Y Z L) where
 radius:=r.radius
 paid:=by
  obtain ⟨a,i⟩:=r.target g
  have diff:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((t.ν-t.c)*(bill Z L d-gain t.Δ d Y Z L)) (t.ν*t.ε*t.h):=by
   obtain ⟨hp,ep,he,np,cp,cn,m,_⟩:=g.scales
   intro q
   have p:=q.trans ((Grow.refl _).mul a)
   rw [sq,show t.ν*t.ε*t.h=t.ν*t.h*t.ε by ring,←mul_assoc] at p
   apply m
   obtain ⟨n,l⟩:=p
   refine ⟨n,?_⟩
   rw [abs_mul _ t.ε,abs_mul ((t.ν-t.c)*t.ε) t.ε,←mul_assoc] at l
   exact le_of_mul_le_mul_right l (abs_pos.mpr ep.ne')
  have cp:=g.scales.2.2.2.2.1
  have j:=i.mul cp.le (((down cp.le g.scales.2.2.2.2.2.1).mul (Grow.refl t.ε)).mul (Grow.refl t.h) |>
   (fun h=>by rwa [mul_assoc t.c] at h))
  refine plus ((r.bite g).add j) (near diff (show _-(0:G.R)≤_ from (sub_zero _).le)) ?_
  exact le_of_eq (by ring)
end Run
end Cellar
end OAI.NumberTheory.RankCircuits.Square.Prism
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise
variable {S:Scene} {a:Chart S ι} {T:Tint}
open Filter Topology
lemma Problem.Range.into {l r:ℝ} (h:A.Range l r)
  {x y z} (e:A.edge x y z)
  {p q:Mom ι} (hx:p∈(A.sx x).cone) (hy:q∈(A.sy y).cone)
  (hz:p+q∈(A.sz z).cone) (pos:0<(p+q) none):
  q none∈ Icc ((p+q) none*l) ((p+q) none*r):=by
 have t:=(inv_pos.mpr pos).le
 have n:=h _ _ _ e _ (Sector.smul t hx) _ (Sector.smul t hy)
 rw [←smul_add] at n
 obtain ⟨a,b⟩:=n (Sector.smul t hz) (inv_mul_cancel₀ pos.ne')
 exact ⟨(le_inv_mul_iff₀ pos).mp a,(inv_mul_le_iff₀ pos).mp b⟩
lemma Tint.Good.route (g:T.Good) {d x y:ℝ}
  (hd:d∈ Ioo 0 (T.q*T.δ))
  (r:x+y∈ Ioo (1+10*T.q) (2-10*T.q))
  (w:d+y∈ Icc ((d+x+(d+y))*((1-T.q)*T.δ))
   ((d+x+(d+y))*((1+T.q)*T.δ))):
  x∈ Ioo 1 2∧y∈ Ioo T.δ (2*T.δ):=by
 rw [mem_Ioo,mem_Ioo]
 have t:=g.tiny
 have l:1+T.q≤(d+x+(d+y))*(1-T.q):=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
   (show 1+10*T.q≤d+x+(d+y) by linarith only [r.1,hd.1]) (by linarith only [g.q_le]))
  nlinarith only [g.q_pos,mul_le_mul_of_nonneg_left g.q_le g.q_pos.le]
 have u:(d+x+(d+y))*(1+T.q)≤2:=by
  refine le_trans (mul_le_mul_of_nonneg_right
   (show d+x+(d+y)≤2-8*T.q by
    have a:T.q*T.δ≤T.q:=mul_le_of_le_one_right g.q_pos.le (by linarith only [g.δ_le,g.q_le])
    linarith only [r.2,hd.2,a]) (by linarith only [g.q_pos])) ?_
  nlinarith only [g.q_pos,sq_nonneg T.q]
 rw [←mul_assoc,←mul_assoc _ (1+T.q)] at w
 have m:=(mul_le_mul_of_nonneg_right l g.δ_pos.le).trans w.1
 have n:=w.2.trans (mul_le_mul_of_nonneg_right u g.δ_pos.le)
 have ylo:T.δ<y:=by linarith only [m,hd.2]
 have yhi:y<2*T.δ:=by linarith only [n,hd.1]
 exact ⟨⟨by linarith only [yhi,r.1,g.δ_le,g.δ_pos],
  by linarith only [ylo,r.2,g.δ_le,g.δ_pos]⟩,ylo,yhi⟩
namespace Beacon
open Mist
variable (B:Beacon A a)
structure Coast where
 sea:B.F.Entry→Finset (Sector ι)
 outside: ∀j,∀k∈ sea j,Disjoint (interior k.cone) {p | B.G.CoverZ (B.point j) p}
def joins (j:B.F.Entry) (i k:A.Wire):=
 B.J.edge j (B.G.mark i) (B.G.mark k)
variable {B}
structure Good.Ready (g:B.Good) (C:B.Coast) (d:ℝ):Prop where
 pos:0<d
 capture: ∀j i k,B.joins j i k→
  ∀p∈halo (A.color i) d,∀q∈halo (A.color k) d,
   p+q∈B.J.Z j→ p∈ g.area d i∧q∈ g.area d k
 miss: ∀j,∀k∈C.sea j,Disjoint (halo k d) (B.J.Z j)
namespace Good
variable (g:B.Good)
include g
lemma tube (j:B.F.Entry) (f:ℝ→Mom ι) (cf:Continuous f) (z:f 0=0):
  ∀ᶠ d in 𝓝[>] 0,∀p∈closure (B.J.Z j),B.G.CoverZ (B.point j) (f d+mom ι p):=by
 apply eventually_nhdsWithin_of_eventually_nhds
 apply (g.bank.compact_out j).eventually_forall_of_forall_eventually
 intro p hp
 have lim:=((cf.comp continuous_fst).add
  ((mom ι).continuous.comp continuous_snd)).tendsto (0,p)
 refine lim (mem_interior_iff_mem_nhds.mp (show _∈ interior {x | B.G.CoverZ (B.point j) x} from ?_))
 change f 0+mom ι p∈_
 rw [z,zero_add]
 exact (g.margin j p hp).1
lemma capture_x (j) (x:A.X) (y:A.Y) (e:B.joins j (.inl x) (.inr y)):
  ∀ᶠ d in 𝓝[>] 0,∀p∈halo (A.sx x) d,∀q∈halo (A.sy y) d,
   p+q∈B.J.Z j→ p∈ g.area d (.inl x)∧q∈ g.area d (.inr y):=by
 rw [joins,g.edge] at e
 filter_upwards [g.tube j (fun d=>tip (A.sx x) d+tip (A.sy y) d)
   ((tip_continuous _).add (tip_continuous _)) (by simp),
  Ioo_mem_nhdsGT (mul_pos g.tint.q_pos g.tint.δ_pos)] with d cover hd p hp q hq hz
 obtain ⟨z,f,w⟩:=cover (p+q) (subset_closure hz)
 have edge:A.edge x y z:=(g.groups x y z).mpr (by rw [f];exact e)
 have r:=(g.margin j _ (subset_closure hz)).2
 rw [map_add,add_add_add_comm] at w
 have inc:=g.range.into edge (interior_subset hp) (interior_subset hq) w
 simp only [Pi.add_apply,tip_none,mom_none] at inc
 change p.fst+q.fst∈ Ioo _ _ at r
 obtain ⟨l,u⟩:=g.tint.route hd r (inc (by linarith only [r.1,hd.1,g.tint.q_pos]))
 exact ⟨⟨⟨l.1,l.2.trans_le (le_of_eq (mul_one _).symm)⟩,hp⟩,u,hq⟩
lemma ready (C:B.Coast): ∀ᶠ d in 𝓝[>] 0,g.Ready C d:=by
 filter_upwards [self_mem_nhdsWithin,
  eventually_all.mpr fun j=>eventually_all.mpr fun x=>
   eventually_all.mpr fun y=>eventually_all.mpr (g.capture_x j x y),
  eventually_all.mpr fun j=>(eventually_all_finset (C.sea j)).mpr
   fun k _=>g.tube j (tip k) (tip_continuous k) (tip_zero k)]
  with d hd capture miss
 refine ⟨hd,?_,fun j k hk=>Set.disjoint_left.mpr fun p hp hz=>
  Set.disjoint_left.mp (C.outside j k hk) hp (miss j k hk p (subset_closure hz))⟩
 rintro j (x|y) (x'|y') e
 any_goals exact capture j x y' e
 all_goals rw [joins,g.edge] at e;exact False.elim e
end Good
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise
variable {S:Scene} {a:Chart S ι} {T:Tint}
lemma Chunk.Wet.divide {c:Chunk} {R:c.Slot→ℝ} {q d:ℝ}
   (w:c.Wet R q) (hd:0<d):
   c.Wet (fun s=>R s/d) q:=by
 refine ⟨w.q_pos,w.q_le,fun s=>div_pos (w.rate s) hd,fun h=> ?_⟩
 rcases w.service h with ⟨l,m,e⟩ | ⟨x,y,xp,yp,xr,yr,n,le⟩
 · refine Or.inl ⟨l,m,fun i k=> ?_⟩
   rw [←Finset.sum_div,←mul_div_assoc]
   exact div_le_div_of_nonneg_right (e i k) hd.le
 · refine Or.inr ⟨_,_,div_pos xp hd,div_pos yp hd,by simp [xr],by simp [yr],n,?_⟩
   rw [←add_div,←mul_div_assoc,←mul_div_assoc]
   exact div_le_div_of_nonneg_right le hd.le
lemma Grouping.coverZ_interior_scale (G:Grouping A) (z:G.Z)
  {p} (hp:p∈ interior {r | G.CoverZ z r}) {c:ℝ} (hc:0<c):
  c•p∈ interior {r | G.CoverZ z r}:=by
 rw [mem_interior_iff_mem_nhds] at*
 refine Filter.mem_of_superset
  ((((continuous_const (y:=c⁻¹)).smul continuous_id').tendsto (c•p))
    (by rwa [inv_smul_smul₀ hc.ne']:
     {r | G.CoverZ z r}∈nhds (c⁻¹•c•p))) ?_
 rintro q ⟨i,e,h⟩
 change c⁻¹•q∈_ at h
 exact ⟨i,e,by simpa [smul_inv_smul₀ hc.ne'] using Sector.smul hc.le h⟩
namespace Prism.Valid
open Laser
variable {P:Prism A} {r:ℝ} (g:P.Valid r)
include g
variable (a)
lemma good:(g.stencil a).Good where
 compact_slot s:=compact_zone s.1.1 (g.bulb_good s)
 compact_out j:=compact_zone j.1.1 (g.gz j).toGood
 kept_has:=g.edge
 kept_sum:=g.sum
 scores:=g.scores
 high k:=mul_pos (mul_pos (P.T.c_pos k.1) (show 0<1-2*P.T.q by linarith only [g.tint.q_le])) beat_pos
 wet k:=(g.facet k.2).wet.divide (P.T.c_pos k.1)
 rate s:=rate_zone (a:=a) (X:=P.bulb s) s.1.1 ((g.stencil a).slot s) (g.bulb_money s)
def beacon:Beacon A a:=
 ⟨P.T,P.G,P.fleet,g.stencil a,fun j=>(P.screen j).tag⟩
lemma beacon_good:(g.beacon a).Good where
 tint:=g.tint
 range:=g.range
 groups:=g.grouping
 bank:=g.good a
 edge _:=rfl
 cover:=g.cover
 low k:=by
  change P.T.c k.1*_*_≤_
  exact mul_le_mul_of_nonneg_right
   (by linarith only [g.tint.right k.1,g.tint.q_pos,mul_nonneg (P.T.c_pos k.1).le g.tint.q_pos.le]) beat_pos.le
 level j p hp:=by
  change P.T.c j.1.1*(1-2*P.T.q)*beat≤beat*(p:Space ι).fst
  erw [mul_comm _ beat,←fst_u j.1.1 p]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
   (by linarith only [(abs_le.mp ((g.gz j).shell (u j.1.1 p) (interior_subset hp))).1])
   (P.T.c_pos _).le) beat_pos.le
 margin j p hp:=by
  refine ⟨?_,g.z_ext j p hp⟩
  rw [←c_u j.1.1 p]
  exact P.G.coverZ_interior_scale _ ((g.gz j).cover
   (home _ (g.gz j).toGood hp)) (P.T.c_pos _)
lemma credit:
  (g.stencil a).credit=
   (beat*(1-2*P.T.q)*(1-20*P.T.q))*(P.T.n* ∑ᶠ k,(P.F k).fuel):=by
 change (∑k:P.fleet.I,P.h k*
  (P.F k.2).c.payoff (fun s=>(P.F k.2).r s/P.T.c k.1) P.T.q)=_
 have e (k:P.fleet.I):
   P.h k*(P.F k.2).c.payoff (fun s=>(P.F k.2).r s/P.T.c k.1) P.T.q=
    (beat*(1-2*P.T.q)*(1-20*P.T.q))*(P.F k.2).fuel:=by
  simp only [h,Chunk.payoff,Facet.fuel,←Finset.sum_div]
  have:=P.T.c_pos k.1
  field_simp
 simp_rw [e]
 rw [←Finset.mul_sum,←finsum_eq_sum_of_fintype]
 change _*(∑ᶠ k:P.T.Bin×P.K,(P.F k.2).fuel)=_
 let:=Fintype.ofFinite P.K
 simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Tint.Bin]
lemma high:beat*r≤(g.stencil a).credit:=by
 rw [g.credit]
 have t:=g.tint.tiny
 have s:(1-1000*P.T.q)≤
   (1-2*P.T.q)*(1-20*P.T.q)*(1-600*P.T.q):=by
  have h:1-22*P.T.q≤(1-2*P.T.q)*(1-20*P.T.q):=by nlinarith
  exact le_trans (by nlinarith [g.tint.q_pos])
   (mul_le_mul_of_nonneg_right h (by linarith only [g.tint.q_le]))
 have nf:0≤ ∑ᶠ k,(P.F k).fuel:=
  finsum_nonneg fun k=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
   ((g.facet k).wet.rate _).le
 rw [mul_assoc beat,mul_assoc beat]
 refine mul_le_mul_of_nonneg_left ?_ beat_pos.le
 apply le_of_mul_le_mul_right _ g.tint.h_pos
 refine g.payoff.trans ?_
 calc
  _≤((1-2*P.T.q)*(1-20*P.T.q))*((P.T.n*P.T.h)* ∑ᶠ k,(P.F k).fuel):=by
   rw [←mul_assoc _ (P.T.n*P.T.h)]
   gcongr ?_*_
   refine (mul_le_mul_of_nonneg_right s (by positivity:0≤Real.log 2)).trans ?_
   rw [mul_assoc _ (1-600*P.T.q)]
   exact mul_le_mul_of_nonneg_left g.tint.count (mul_nonneg (by linarith only [g.tint.q_le]) (by linarith only [g.tint.q_le]))
  _=_:=by ring
end Prism.Valid
theorem Light.shine {r} (h:Light A r) (a:Chart S ι):
  ∃B:Beacon A a,B.Good∧beat*r≤B.J.credit:=by
 obtain ⟨P,g⟩:=h
 exact ⟨g.beacon a,g.beacon_good a,g.high a⟩
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W' :Type*} {α:W→Type} {β:W'→Type} {ι:Type}
variable {P:Ports}
variable (α P) in
def Block.modSame:Setoid (Block α P):=
 ⟨Same,⟨Same.refl,Same.symm,Same.trans⟩⟩
variable (α P) in
def Pile:=Quotient (Block.modSame α P)
def Block.pile (A:Block α P):Pile α P:=Quotient.mk _ A
theorem Block.pile_eq {A B:Block α P}:A.pile=B.pile↔A.Same B:=
 ⟨Quotient.exact,@Quotient.sound _ (Block.modSame α P) A B⟩
namespace Pile
theorem induction {motive:Pile α P→Prop}
  (x:Pile α P) (h: ∀A,motive (Block.pile A)):motive x:=
 Quotient.inductionOn x h
def out (x:Pile α P):Block α P:=Quotient.out x
@[simp] theorem pile_out (x:Pile α P):x.out.pile=x:=Quotient.out_eq x
instance:Zero (Pile α P):=⟨Block.nil.pile⟩
instance:Add (Pile α P):=
 ⟨Quotient.lift₂ (fun A B=>(A.prod B).pile)
   fun _ _ _ _ h k=>Block.pile_eq.mpr (Block.Same.prod h k)⟩
instance:AddCommMonoid (Pile α P):={
 zero_add x:=induction (motive:=fun z=>0+z=z) x fun A=>Block.pile_eq.mpr (Block.nil_prod A)
,add_zero x:=induction (motive:=fun z=>z+0=z) x fun A=>Block.pile_eq.mpr (Block.prod_nil A)
,add_comm x y:=induction (motive:=fun a=>a+y=y+a) x fun A=>
 induction (motive:=fun b=>A.pile+b=b+A.pile) y fun B=>
 Block.pile_eq.mpr (Block.prod_comm A B)
,add_assoc x y z:=induction (motive:=fun a=>a+y+z=a+(y+z)) x fun A=>
  induction (motive:=fun b=>A.pile+b+z=A.pile+(b+z)) y fun B=>
  induction (motive:=fun c=>A.pile+B.pile+c=A.pile+(B.pile+c)) z fun D=>
  Block.pile_eq.mpr (Block.prod_assoc A B D)
 nsmul:=nsmulRec }
end Pile
namespace Block
@[simp] theorem nil_pile:(nil:Block α P).pile=0:=rfl
@[simp] theorem prod_pile (A B:Block α P):(A.prod B).pile=A.pile+B.pile:=rfl
def splitEquiv [DecidableEq ι] (I:ι→Type) (j:ι):
  (Σ i,I i)≃ I j⊕(Σ i:{i // i≠j},I i) where
 toFun p:=if h:p.1=j then Sum.inl (h ▸ p.2) else Sum.inr ⟨⟨p.1,h⟩,p.2⟩
 invFun:=Sum.elim (Sigma.mk j) fun p=>⟨p.1,p.2⟩
 left_inv:=by
  rintro ⟨i,x⟩
  by_cases h:i=j
  · subst i;simp
  · simp [h]
 right_inv:=by
  rintro (x|⟨⟨i,h⟩,x⟩)
  · simp
  · simp [h]
variable [Fintype ι]
theorem split [DecidableEq ι] (A:ι→Block α P) (j:ι):
   Same (pi A) ((A j).prod (pi (fun i:{i // i≠j}=>A i))):=by
 let e:=splitEquiv (fun i=>(A i).c.I) j
 let f:=Equiv.piSplitAt j (fun i=>(A i).c.Ω)
 let C:=(pi A).c
 let B:=((A j).prod (pi (fun i:{i // i≠j}=>A i)))
 have slots (i:B.c.I):C.slot (e.symm i)=B.c.slot i:=by cases i<;>rfl
 have cells (i:B.c.I) (x:C.Ω):
    Ctx.Reindex.cell C (e.symm i) x=Ctx.Reindex.cell B.c i (f x):=by cases i<;>rfl
 have starts (i:B.c.I):(pi A).s (e.symm i)=B.s i:=by cases i<;>rfl
 let e' :C.I≃B.c.I:=e
 change Same (pi A) B
 let r:C.Reindex B.c:= .ofCell e' f
   (fun i=>(show C.slot i=C.slot (e'.symm (e' i)) by rw [e'.symm_apply_apply]).trans (slots _))
   (fun i x=>by
    have h:Ctx.Reindex.cell C (e'.symm (e' i)) x=
      Ctx.Reindex.cell B.c (e' i) (f x):=cells _ _
    rwa [e'.symm_apply_apply] at h)
 refine Same.of_eq r (fun i=> ?_) ?_
 · have h:(pi A).s (e'.symm (e' i))=B.s (e' i):=starts _
   rwa [e'.symm_apply_apply] at h
 · change (∑i,(A i).t.pull (fun x:(∀i,(A i).c.Ω)=>x i))=
     ((A j).t.pull Prod.fst+(∑i:{i // i≠j},(A i).t.pull
      (fun x:(∀i:{i // i≠j},(A i).c.Ω)=>x i)).pull Prod.snd).pull f
   rw [Fintype.sum_eq_add_sum_subtype_ne _ j,Test.add_pull,Test.pull_pull,Test.pull_pull,Test.sum_pull]
   simp only [Test.pull_pull]
   rfl
theorem pi_empty [IsEmpty ι] (A:ι→Block α P):Same (pi A) nil:=by
 let C:=(pi A).c
 let D:=(nil:Block α P).c
 have:IsEmpty C.I:=⟨fun i=>isEmptyElim i.1⟩
 have:IsEmpty D.I:=inferInstanceAs (IsEmpty Empty)
 let e:C.Ω≃D.Ω:={
  toFun _ i:=Empty.elim i
  invFun _ i:=isEmptyElim i
  left_inv _:=funext (fun i=>isEmptyElim i)
  right_inv _:=funext (fun i=>Empty.elim i) }
 let r:C.Reindex D:=⟨Equiv.equivOfIsEmpty ..,e,isEmptyElim,isEmptyElim⟩
 refine Same.of_eq r (fun i=>isEmptyElim (α:=C.I) i) ?_
 exact Fintype.sum_empty _
private theorem pi_pile_aux (n:ℕ) (h:Fintype.card ι≤n) (A:ι→Block α P):
  (pi A).pile= ∑i,(A i).pile:=by
 classical
 induction n generalizing ι with
 | zero=>
  have:=Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  rw [Fintype.sum_empty, ←nil_pile]
  exact pile_eq.mpr (pi_empty A)
 | succ n ih=>
  cases isEmpty_or_nonempty ι with
  | inl _=>
   rw [Fintype.sum_empty, ←nil_pile]
   exact pile_eq.mpr (pi_empty A)
  | inr hne=>
   let j:=hne.some
   have lt:=Fintype.card_subtype_lt (p:=fun i=>i≠j) (x:=j) (by simp)
   rw [pile_eq.mpr (split A j),prod_pile,Fintype.sum_eq_add_sum_subtype_ne _ j,
    ih (Nat.le_of_lt_succ (lt.trans_le h))]
@[simp] theorem pi_pile (A:ι→Block α P):(pi A).pile= ∑i,(A i).pile:=
 pi_pile_aux _ le_rfl A
theorem Same.pi {A B:ι→Block α P} (h: ∀i,Same (A i) (B i)):
  Same (Block.pi A) (Block.pi B):=by
 rw [←pile_eq,pi_pile,pi_pile]
 exact Finset.sum_congr rfl (fun i _=>pile_eq.mpr (h i))
end Block
end OAI.NumberTheory.EllipticRank.Gems
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 750000 in
theorem slope_interval {G:Scale} {a b:(NSA.fixed ℝ)}
   (ha:G.Mod a) (hb:G.Mod b) (hab:a≤b)
   (f:(NSA.fixed ℝ)→G.R) (d C:G.R)
   (step: ∀x y,a≤x→x<y→y≤b→
    d*G.res (y-x)-C*G.res ((y-x)^2)≤ f y-f x)
   (hf:Legal f:=by first | assumption | exact legal_auto _):
   d*G.res (b-a)≤ f b-f a:=by
 rcases hab.eq_or_lt with rfl|l
 · simp
 let t x:=max a (min x b)
 have fix {x} (i:a≤x) (j:x≤b):t x=x:=by rw [show t x=max a (min x b) by rfl,min_eq_left j,max_eq_right i]
 have mid {x:Hy ℝ} (i:a≤x) (j:x≤b):G.Mod x:=by
   simpa only [sub_add_cancel] using
    ((hb.sub ha).of_between (sub_nonneg.mpr i) (show x-a≤b-a from by gcongr)).add ha
 have tm (x):G.Mod (t x):=mid (le_max_left ..) (max_le hab (min_le_right ..))
 have tl:Legal (fun y=>t y-t a):=by
   refine legal_fun fun I x v=>?_
   exact Lift.plot_map₂ (·-·) (Lift.plot_map₂ max (legal_auto a I)
    (Lift.plot_map₂ min v (legal_auto b I))) (legal_auto (t a) I)
 have lr:=Scale.legal_res_of_mod tl (fun y=>(tm y).sub (tm a))
 have h:=tight_interval ha hb l
   (fun x y=>f y-f x-d*G.res' (t y-t x) ((tm y).sub (tm x)))
   C (fun x y i j k=>by
    unfold Scale.res'
    rw [fix (i.trans j).le k,fix i.le (j.le.trans k),fix le_rfl hab,
     ←sub_add_sub_cancel y x a,Scale.res_add
      ((mid (i.trans j).le k).sub (mid i.le (j.le.trans k)))
      ((mid i.le (j.le.trans k)).sub ha),mul_add]
    exact le_of_eq (by ring))
   (fun x y i j k=>by
    unfold Scale.res'
    rw [fix (i.trans j.le) k,fix i (j.le.trans k)]
    linarith [step x y i j k])
   (legal_fun fun I _ v=>(Scale.legal_sub.map ((Scale.legal_sub.map (hf.map v)).app
    (legal_auto (f a) I))).app ((Scale.legal_mul.map (legal_auto d I)).app (lr.map v)))
 unfold Scale.res' at h
 rwa [fix hab le_rfl,fix le_rfl hab,sub_nonneg] at h
open NSA.Pin21
private def cut64 (s:Stamp) (v:ℝ×ℝ):Stamp:=
 if h:s.a≤v.1∧v.1<v.2∧v.2≤ s.b then
  ⟨⟨v.1,v.2,s.pos.trans_le h.1,h.2.1⟩,s.t,s.t_pos,
    h.2.2.trans (s.b_le.trans (mul_le_mul_of_nonneg_left h.1 zero_le_two))⟩
 else s
private lemma trim64 (s:Slot) (l r:Hy ℝ):
   s.trim l r=Lift.map₂ cut64 s (Lift.map₂ Prod.mk l r):=by
 apply Slot.ext
 · apply HB.ext<;>unfold Slot.trim<;> split<;>rename_i h<;>
    (try simp only [Slot.I_mk,HB.a_mk,HB.b_mk])<;>revert h<;>
    refine (ask (ad (ad (ad start s) l) r) _).use ?_<;>
    rintro ⟨⟨⟨_,s⟩,l⟩,r⟩ h<;>dsimp only [ask,im] at h ⊢ <;> simp [cut64,h]
 rw [Slot.trim_t]
 refine (ask (ad (ad (ad start s) l) r) _).use ?_
 rintro ⟨⟨⟨_,s⟩,l⟩,r⟩
 change s.t=(cut64 s (l,r)).t
 unfold cut64;split<;>rfl
private def span64 (s:Stamp) (x:ℝ):Stamp:=
 if h:0<x then ⟨s.toBand,x,h,s.b_le⟩ else s
private lemma spanEq64 (s:Slot) (x:Hy ℝ) (h:0<x):
   Slot.mk s.I x h s.b_le=Lift.map₂ span64 s x:=by
 apply Slot.ext
 · rw [Slot.I_mk]
   revert h
   refine (ask (ad (ad start s) x) _).use ?_
   rintro ⟨⟨_,s⟩,x⟩ h
   change 0<x at h
   change s.toBand=(span64 s x).toBand
   simp [span64,h]
 rw [Slot.t_mk]
 revert h
 refine (ask (ad (ad start s) x) _).use ?_
 rintro ⟨⟨_,s⟩,x⟩ h
 change 0<x at h
 change x=(span64 s x).t
 simp [span64,h]
private lemma tiny64 (z:Plates true):z.sharp.Tiny (z.n:Hy ℝ)⁻¹:=by
 rw [←one_div]
 have t:=z.bounds.1.abs_lt
 rw [abs_one] at t
 have a:=(Growth.Grow.of_abs_le (g:=z.sharp.v) (x:=1) (y:=(z.T:Hy ℝ)^4)
  (by rw [abs_one,abs_pow];exact one_le_pow₀ t.le)).trans_much z.bounds.2
 rintro ⟨i,m⟩
 apply a
 refine ⟨i,?_⟩
 rw [abs_one,abs_div,abs_one,←mul_div_assoc,mul_one,le_div_iff₀ (abs_pos.mpr z.on_n.1.ne'),one_mul] at m
 simpa using m
private lemma bv64 {z:Plates true} {s:Slot} (h:z.Live s):z.G.Mod s.b⁻¹:=
 (h.mod.2.1.of_between (inv_pos.mpr s.b_pos).le (inv_anti₀ s.a_pos s.lt.le)).mono (d64 z)
private lemma price64 {z:Plates true} {s:Slot} (h:z.Live s):z.G.Mod (s.mu/s.b):=by
 rw [div_eq_mul_inv];exact (mm64 h).mul (bv64 h)
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s t p k} (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem low_slope:
  b.amount*z.G.res ((s.t*p.log)*(t.mu/t.b))≤b.angle s t p:=by
 have sl:=h.low
 have tl:=h.high
 have hp:=h.has
 let a:=min s.t (z.n:(NSA.fixed ℝ))⁻¹
 have ms:=sl.mod.2.2.mono (d64 z)
 have ap:0<a:=lt_min s.t_pos (inv_pos.mpr z.on_n.1)
 have ma:z.G.Mod a:=ms.of_between ap.le (min_le_left ..)
 have ax:0<a∧a≤ s.t∧z.G.res (s.t-a)=z.G.res s.t:=by
  refine ⟨ap,min_le_left ..,?_⟩
  have small:z.G.Tiny a:=Grow.trans_much
    (Grow.of_abs_le ((abs_of_pos ap).le.trans ((min_le_right ..).trans (le_abs_self _))))
    ((tiny64 z).mono z.sharp_ge)
  have r:z.G.res a=0:=by
    apply Scale.res_eq
    rw [Scale.R.val_zero]
    change ¬Grow z.G.v 1 (a-0)
    rwa [sub_zero]
  rw [Scale.res_sub ms ma,r,sub_zero]
 let g (x:(NSA.fixed ℝ)):=Slot.mk s.I (max a x) (lt_max_of_lt_left ax.1) s.b_le
 have gi x:(g x).I= s.I:=by simp [g]
 have gt {x} (i:a≤x):(g x).t=x:=by simp [g,i]
 have ge:g s.t= s:=Slot.ext (gi _) (gt ax.2.1)
 have gl:Monotone g:=by
  intro x y le
  rw [Slot.le_def,HB.subset,gi,gi]
  unfold g;rw [Slot.t_mk,Slot.t_mk]
  exact ⟨⟨le_rfl,le_rfl⟩,max_le_max le_rfl le⟩
 have pair {x} (i:x≤ s.t):z.Pairing (g x) t p k:=
  ⟨sl.mono ((gl i).trans ge.le),tl,hp,h.pos,
   by unfold Slot.a;rw [gi];exact h.left,
   by unfold Slot.b;rw [gi];exact h.right⟩
 let d:=p.log*(t.mu/t.b)
 let c:=t.ell*p.log/t.b
 have mp:=(z.log_mod p hp).mono (z.gaps_d.1.le.trans (d64 z))
 have me:=z.G.mod_one.of_between t.ell_pos.le t.ell_lt.le
 have md:z.G.Mod d:=mp.mul (price64 tl)
 have mc:z.G.Mod c:=by unfold c;rw [div_eq_mul_inv];exact (me.mul mp).mul (bv64 tl)
 have lg:Legal g:=by
  unfold g
  simp_rw [spanEq64]
  exact legal_fun fun I _ v=>Lift.plot_map₂ span64 (legal_auto s I)
    (Lift.plot_map₂ max (legal_auto a I) v)
 have w:=slope_interval ma ms ax.2.1
  (fun x=>b.angle (g x) t p) (b.amount*z.G.res d) (b.amount*z.G.res c)
  (fun x y i j l=>by
    apply le_trans _ (b.layer_gap (pair l) (gl j.le)
     ((gi x).trans (gi y).symm) (pair (j.le.trans l)))
    apply le_of_eq
    rw [gt i,gt (i.trans j.le),mul_assoc,mul_assoc b.amount,mul_assoc b.amount,←mul_sub]
    congr 1
    have n:=ms.of_between (sub_nonneg.mpr j.le)
     ((sub_le_self _ (ap.le.trans i)).trans l)
    have r:=tl.mod.2.2.mono (d64 z)
    have m:z.G.Mod ((t.t-(y-x))*p.log/t.b):=by
     rw [div_eq_mul_inv];exact ((r.sub n).mul mp).mul (bv64 tl)
    rw [←Scale.res_mul md n,←Scale.res_mul mc (n.pow 2),
     ←Scale.res_sub (md.mul n) (mc.mul (n.pow 2)),←Scale.res_mul m (n.mul me)]
    congr 1
    unfold d c Slot.mu;ring)
  (legal_fun fun I _ v=>((b.legal_angle.map (lg.map v)).app (legal_auto t I)).app (legal_auto p I))
 rw [ax.2.2,ge,mul_assoc,←Scale.res_mul md ms] at w
 rw [show s.t*p.log*(t.mu/t.b)=d*s.t by unfold d;ring]
 exact le_trans w (sub_le_self _ (sub_nonneg.mpr
  (Obj.Sub.leak_mono_left (z.knot_mono b.le ..) _)))
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
-- B070Clear supplies cleared, its arithmetic and Rebase.Approx.
namespace Plates
variable (z:Plates true) [Rooted z]
set_option synthInstance.maxSize 2048 in
theorem legal_cleared:Legal z.cleared:=z.legalClear64
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.GScan
open Real NumberField DeskTheory DeskTheory.Coupon
variable {K F:Type} [Field K] [Field F]
lemma spread {I L M:Type} (ι:K →+* F) (v:FinPlace F)
  (ρ:𝓞 K →+* ZMod v.1.val)
  (hr: ∀x:𝓞 K,‖v.2 (ι x)-(ρ x).val‖ <1)
  (s:I→Finset (L→𝓞 K))
  (hs: ∀i,HR.Balanced (fun x:s i↦HR.reads ρ x.val))
  (z:I→L→M→𝓞 K):
  Spread v (port (s:=s) ι z):=by
 refine ⟨fun x p↦ρ (reading z p.1 p.2 x),fun p x↦hr (reading z p.1 p.2 x),
  HR.Balanced.card ?_⟩
 intro b
 choose e he using fun i↦hs i (fun l↦b (i,l))
 refine ⟨Equiv.prodCongr (Equiv.refl M) (Equiv.piCongrRight e),?_⟩
 intro x
 funext ⟨i,l⟩
 change ρ (z i l x.1+(e i (x.2 i)).val l)= ρ (z i l x.1+(x.2 i).val l)+b (i,l)
 rw [map_add,map_add,add_assoc]
 exact congrArg (ρ (z i l x.1)+ ·) (congrFun (he i (x.2 i)) l)
variable [NumberField F] {S:Scene}
theorem gaussian_of_place (P:Setup F S) [Sensors P]
  (v:FinPlace F) (r:𝓞 F →+* ZMod v.1.val)
  (hr: ∀x:𝓞 F,‖v.2 x-(r x).val‖ <1):
  Gaussian P:=by
 constructor
 intro K _ _ ι
 let ρ:=r.comp (RingOfIntegers.mapRingHom ι)
 refine ⟨2*(HR.rad K+v.1.val),by have h:=HR.rad_pos K;positivity, ?_⟩
 intro I L _ _ b w g hb hg hsym hd hw
 choose s ha hs using fun i↦HR.exists_alphabet ρ (w i) (g i) (hg i) (hd i) (fun σ↦by
  linarith only [hw i σ,add_one_le_exp (w i-g i σ)])
 refine ⟨s,ha, ?_⟩
 intro M _ _ z
 have ne (i):Nonempty ↥(s i):=(ha i).nonempty.to_subtype
 have hp:=v.1.property.two_le
 have spread' :=spread ι v ρ (fun x↦hr (RingOfIntegers.mapRingHom ι x)) s hs z
 obtain ⟨x,hx⟩:=Sensors.marker (P:=P) v (fun p↦b p.1) _
  (fun p↦by
   refine (hb p.1).trans ?_
   rw [mul_comm]
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (b p.1).pos.le) spread'
 exact ⟨x,ok hx ha hg hsym⟩
end OAI.NumberTheory.RankCircuits.GScan
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
open HX.Obj Estimate64
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {V:H.Obj}
set_option synthInstance.maxSize 2048 in
theorem gap_nonneg (A C E:V.Flag) {u:(NSA.fixed ℝ)} (p:0≤u) (q:u≤1):
  0≤ gap A C E u:=by
 rw [gap,A.nd_comm C,A.nd_comm E,A.nd_comm (C.seg E u),sub_nonneg]
 unfold Flag.nd
 have m:=G.mod_one.of_between p q
 have l:G.res u≤1:=by
  simpa only [Scale.res_one] using (Scale.res_le_iff m G.mod_one).mpr (AlmostLE.of_le q)
 rw [Flag.unitPt_seg _ _ m]
 exact Arena.Pt.d_seg_sq _ _ _ (B35.nonneg m p) l
namespace Cellar
variable {t:Cellar V}
set_option synthInstance.maxSize 2048 in
theorem neutral_bound (t:Cellar V) (P:V.Flag):
  2*(t.B.npair P-t.A.npair P)≤ t.stain (t.B+P):=by
 have base:t.B.nd (t.B+P)≤P.nnorm:=by
  rw [Flag.nd_comm,Flag.nd,Flag.nnorm,Flag.unitPt_add]
  simpa [Arena.Pt.d_zero] using Arena.Pt.d_add t.B.unitPt t.B.unitPt P.unitPt 0
 have i:t.B.npair P+P.nnorm^2≤(t.B+P).npair P:=by
  rw [←P.npair_self]
  unfold Flag.npair;rw [Flag.unitPt_add]
  exact Arena.Pt.pair_superadd ..
 have j:=(abs_le.mp ((t.B+P).abs_npair_sub t.A P)).2
 rw [Flag.nd_comm] at j
 unfold stain
 nlinarith only [base,i,j,t.B.nd_nonneg (t.B+P),sq_nonneg (t.A.nd (t.B+P)-P.nnorm)]
set_option synthInstance.maxSize 2048 in
theorem quadrilateral (t:Cellar V) (X Y:V.Flag):
  t.stain X≤ t.stain Y+2*t.A.nd t.B*Y.nd X:=by
 unfold stain
 rw [t.A.nd_sq_npair,t.B.nd_sq_npair,t.A.nd_sq_npair,t.B.nd_sq_npair]
 linarith only [(abs_le.mp (t.A.abs_npair_diff t.B Y X)).2]
namespace Coupe
variable {C E P:V.Flag} {d e:G.R} {u:(NSA.fixed ℝ)}
variable (s:t.Sound) (g:t.Coupe C E P d e u)
include g
set_option synthInstance.maxSize 2048 in
theorem seg:
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ε*t.h) (t.stain (C.seg E u)) ((1-G.res u)*t.stain C+G.res u*t.stain E):=by
 have j:=g.gap
 have i:=gap_nonneg t.A C E g.nn g.le
 unfold Prism.gap at i j;unfold stain
 exact near j (by linarith only [i])
include s
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem bary_stain (l:t.Radius d) (r:t.Radius e):
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ε*t.h) (-(4*t.ρ*t.η*min d e)) (t.stain (C.seg E u)):=by
 obtain ⟨_,_,_,_,_,_,_,n,v,rp,_⟩:=s.scales
 have nn:=le_min l.1.le r.1.le
 have m:Grow 2 (t.η*min d e) t.ε:=by
  simpa only [one_mul] using v.mul ((down nn (min_le_left ..)).trans l.2.1)
 have i:=g.bary.mul (t.A.nd_nonneg t.B)
  (show Grow 2 (t.A.nd t.B*t.ε) (t.ε*t.h) by rw [mul_comm];exact (Grow.refl _).mul s.movement)
 have j:=s.close.mul (mul_nonneg n nn) (m.mul (Grow.refl t.h))
 have ku:=near g.neutral (show t.A.npair P-t.B.npair P-(0:G.R)≤_ from (sub_zero _).le)
 refine plus ((i.add j).add ku) ((i.add j).add ku) ?_
 linarith only [t.neutral_bound P,t.quadrilateral (t.B+P) (C.seg E u)]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem prices (l:t.Radius d) (r:t.Radius e):
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.h) (-(8*t.η*t.ρ)) (d⁻¹*t.stain C+e⁻¹*t.stain E):=by
 have i:=(g.bary_stain s l r).trans g.seg
 have ni:0≤d⁻¹+e⁻¹:=add_nonneg (inv_pos.mpr l.1).le (inv_pos.mpr r.1).le
 have m:Grow 2 ((d⁻¹+e⁻¹)*t.ε) 1:=by
  rw [add_mul]
  exact (inverse l.2.2 l.1.ne').add (inverse r.2.2 r.1.ne')
 have j:=i.mul ni (show Grow 2 ((d⁻¹+e⁻¹)*(t.ε*t.h)) t.h by
  simpa only [mul_assoc,one_mul] using m.mul (Grow.refl t.h))
 have a:(d⁻¹+e⁻¹)*G.res u=e⁻¹:=by
  rw [g.ratio]
  have dp:=l.1
  have ep:=r.1
  field_simp;exact add_comm ..
 have b:(d⁻¹+e⁻¹)*(1-G.res u)=d⁻¹:=by rw [mul_one_sub,a];ring
 rw [mul_add (d⁻¹+e⁻¹) ((1-_)*t.stain C),←mul_assoc _ _ (t.stain C),b,
  ←mul_assoc _ _ (t.stain E),a] at j
 refine Lax.trans (Lax.of_le ?_) j
 have bound:(d⁻¹+e⁻¹)*min d e≤2:=by
  rw [add_mul,show (2:G.R)=1+1 by norm_num]
  exact add_le_add ((inv_mul_le_iff₀ l.1).mpr (by simpa using min_le_left d e))
   ((inv_mul_le_iff₀ r.1).mpr (by simpa using min_le_right d e))
 obtain ⟨_,_,_,_,_,_,_,n,_,rp,_⟩:=s.scales
 linarith only [mul_le_mul_of_nonneg_right bound (mul_nonneg n rp)]
end Coupe
set_option synthInstance.maxSize 2048 in
theorem Win.scale {C:V.Flag} {d x:G.R} (l:t.Win C d x):
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ν*t.h) (t.c*(d⁻¹*t.stain C)) (t.ν*(d⁻¹*x)+4*t.r):=by
 have dp:=l.radius.1
 have m:=inverse l.radius.2.2 dp.ne'
 have i:=l.paid.mul (inv_pos.mpr dp).le
  (show Grow 2 (d⁻¹*(t.ν*t.ε*t.h)) (t.ν*t.h) by
   rw [show d⁻¹*(t.ν*t.ε*t.h)=d⁻¹*t.ε*(t.ν*t.h) by ring]
   simpa only [one_mul] using m.mul (Grow.refl (t.ν*t.h)))
 rw [mul_left_comm,mul_add,mul_left_comm d⁻¹ t.ν,
  show d⁻¹*(4*d*t.r)=4*t.r by field_simp] at i
 exact i
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem Coupe.combine {C E P:V.Flag} {d e x y:G.R} {u}
  (s:t.Sound) (l:t.Win C d x) (r:t.Win E e y)
  (g:t.Coupe C E P d e u):
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ν*t.h) (0) (t.ν*(d⁻¹*x+e⁻¹*y+16*t.η*t.ρ)+8*t.r):=by
 obtain ⟨_,_,_,np,cp,cn,_,n,_,rp,_⟩:=s.scales
 have i:=(g.prices s l.radius r.radius).mul cp.le ((down cp.le cn).mul (Grow.refl t.h))
 have bonus:t.c*(8*t.η*t.ρ)≤ t.ν*(16*t.η*t.ρ):=by
  linarith only [mul_le_mul_of_nonneg_right (show t.c≤2*t.ν by linarith only [cn,np]) (mul_nonneg n rp)]
 refine plus i (l.scale.add r.scale) ?_
 linarith only [bonus]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem Coupe.toast {C E P:V.Flag} {d e x y p:G.R} {u}
  (s:t.Sound) (rebate:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ν*t.h) (0) (t.r))
  (pn:0≤ p) (pl:p≤1/4)
  (l:t.Win C d x) (r:t.Win E e y)
  (g:t.Coupe C E P d e u):
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (t.ν*t.h) (0) (
    t.ν*(p/(4*d)*x+2*p*t.η*t.ρ)+
   t.ν*(p/(4*e)*y+2*p*t.η*t.ρ)+t.r):=by
 have i:=(g.combine s l r).mul_bounded pn (down pn (by linarith only [pl]))
 have ni:0≤1-2*p:=by linarith only [pl]
 have j:=rebate.mul_bounded ni (down ni (by linarith only [pn]))
 have q:=(i.add ((j.add j).add (j.add j))).mul_bounded
  (show (0:G.R)≤1/4 by norm_num) (down (by norm_num) (by norm_num))
 refine shift q (le_of_eq ?_)
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
end Cellar
end OAI.NumberTheory.RankCircuits.Square.Prism
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
abbrev two:Nat.Primes:=⟨2,Nat.prime_two⟩
structure Cabin (C:B.Coast) (α:Type) where
 wire:A.Wire→α→ZMod 2
 echo:(j:B.F.Entry)→(k:C.sea j)→α→ZMod 2
namespace Cabin
variable (P:Cabin C α)
def air [Fintype A.Wire] (j:B.F.Entry):=
 chord (B.joins j) P.wire- ∑k,P.echo j k
variable {β:Type}
def comp (f:β→α):Cabin C β where
 wire i:=P.wire i∘f
 echo j k:=P.echo j k∘f
lemma air_comp [Fintype A.Wire] (f:β→α) (j):
  (P.comp f).air j=P.air j∘f:=by
 ext
 simp [air,chord,comp]
variable (K) [Fintype A.Wire]
def In:Config S K α:= ∑i,Config.record (S.core (B.depth i)) (P.wire i)
def Out:Config S K α:= ∑j,Config.record (S.core beat) (P.air j)
@[simp] lemma good_In:(P.In K).Good:=by simp [In]
@[simp] lemma good_Out:(P.Out K).Good:=by simp [Out]
variable (f:β→α)
@[simp] lemma pull_In:Config.pull f (P.In K)=(P.comp f).In K:=by
 simp [In,comp]
@[simp] lemma pull_Out:Config.pull f (P.Out K)=(P.comp f).Out K:=by
 simp [Out,air_comp]
end Cabin
namespace Coast
variable (C)
abbrev Port:=A.Wire⊕((j:B.F.Entry)×(C.sea j:Type))
def color:C.Port→Sector ι
 | .inl i=>A.color i
 | .inr q=>q.2
end Coast
namespace Cabin
variable (P:Cabin C α)
def send:C.Port→α→ZMod 2
 | .inl i=>P.wire i
 | .inr q=>P.echo q.1 q.2
lemma send_comp {β:Type} (f:β→α) (q):(P.comp f).send q=P.send q∘f:=by
 cases q<;>rfl
structure Shield (d:ℝ) (c:Config S K α):Prop where
 held q:c.Holds (S.core 0) (P.send q)
 dry (q): ∀f∈(C.color q).faces,
  c.Holds (here a (dab (C.color q) d f)) (P.send q)
def Back (t:A.Wire→ℝ) (c:Config S K α):=
 ∀i,c.Holds (S.core (-(t i))) (P.wire i)
variable {P} {d:ℝ} {t:A.Wire→ℝ} {c x:Config S K α}
lemma Shield.add (h:P.Shield d c):P.Shield d (c+x):=
 ⟨fun q=>(h.held q).add,fun q f m=>(h.dry q f m).add⟩
lemma Back.add (h:P.Back t c):P.Back t (c+x):=
 fun i=>(h i).add
lemma Shield.air [Fintype A.Wire] (h:P.Shield d c) (j):
  c.Holds (S.core 0) (P.air j):=by
 intro a b e
 have ew (i):P.wire i a=P.wire i b:=h.held (.inl i) e
 have ee (k):P.echo j k a=P.echo j k b:=h.held (.inr ⟨j,k⟩) e
 simp [Cabin.air,chord,ew,ee]
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W' :Type*} {α:W→Type} {β:W'→Type} {ι:Type}
variable {P:Ports}
namespace Pile
def bag:Pile α P →+Multiset W where
 toFun:=Quotient.lift (fun A=>A.slots.bag) (fun _ _ h=>Block.Same.bag h)
 map_zero' :=SlotList.bag_nil
 map_add' x y:=by
  induction x using Pile.induction with | _ A=>
  induction y using Pile.induction with | _ B=>
  exact SlotList.bag_prod A.slots B.slots
@[simp] theorem bag_pile (A:Block α P):bag A.pile=A.slots.bag:=rfl
@[simp] theorem bag_out (x:Pile α P):x.out.slots.bag=bag x:=by
 rw [←bag_pile,pile_out]
end Pile
namespace Block
variable (ρ:Rename α β)
theorem map_prod (A B:Block α P):
  Same ((A.prod B).map ρ) ((A.map ρ).prod (B.map ρ)):=
 Same.of_eq
  ⟨Equiv.refl (A.c.I⊕B.c.I),Equiv.refl (A.c.Ω×B.c.Ω),
   by rintro (_|_)<;>rfl,by rintro (_|_) x<;>rfl⟩
  (fun _=>rfl) (Test.pull_id _).symm
theorem map_nil:Same ((nil:Block α P).map ρ) nil:=
 Same.of_eq
  ⟨Equiv.refl Empty,
    ⟨fun _ i=>Empty.elim i,fun _ i=>Empty.elim i,
     fun _=>funext fun i=>Empty.elim i,fun _=>funext fun i=>Empty.elim i⟩,
    fun i=>Empty.elim i,fun i=>Empty.elim i⟩
  (fun i=>Empty.elim i) rfl
end Block
namespace Pile
def map (ρ:Rename α β):Pile α P →+Pile β P where
 toFun:=Quotient.lift (fun A=>(A.map ρ).pile)
  (fun _ _ h=>Block.pile_eq.mpr (Block.Same.map h ρ))
 map_zero' :=Block.pile_eq.mpr (Block.map_nil ρ)
 map_add' x y:=by
  induction x using Pile.induction with | _ A=>
  induction y using Pile.induction with | _ B=>
  exact Block.pile_eq.mpr (Block.map_prod ρ A B)
@[simp] theorem bag_map (ρ:Rename α β) (x:Pile α P):
  bag (map ρ x)=(bag x).map ρ.slot:=
 by induction x using Pile.induction with | _ A=>exact A.slots.bag_map _
end Pile
namespace Block
@[simp] theorem map_pile (ρ:Rename α β) (A:Block α P):
 (A.map ρ).pile=Pile.map ρ A.pile:=rfl
theorem map_pi (ρ:Rename α β) [Fintype ι] (A:ι→Block α P):
  Same ((pi A).map ρ) (pi (fun i=>(A i).map ρ)):=by
 rw [←pile_eq]
 simp
end Block
end OAI.NumberTheory.EllipticRank.Gems
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s t p k} (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem angle_bound:b.amount*z.G.res (s.t*t.nu*p.log)≤b.angle s t p:=by
 have sl:=h.low
 have tl:=h.high
 have hp:=h.has
 let d:=p.num^k
 have pos:0<d:=by
   by_contra! e
   exact (not_le.mpr t.a_pos) (h.left.le.trans (mul_nonpos_of_nonpos_of_nonneg e s.a_pos.le))
 let f (m:Slot):=s.trim (m.a/d) (m.b/d)
 have a:t.a/d= s.a:=(div_eq_iff pos.ne').mpr (h.left.trans (mul_comm ..))
 have c:t.b/d= s.b:=(div_eq_iff pos.ne').mpr (h.right.trans (mul_comm ..))
 have ft:f t= s:=by unfold f;rw [a,c,(Slot.Carve.refl s).trim_eq_self]
 have wt (m):(f m).t= s.t:=s.trim_t ..
 have ends {m:Slot} (i:m.Carve t):(f m).a= m.a/d∧(f m).b= m.b/d:=by
   have l:=div_lt_div_of_pos_right m.lt pos
   exact Slot.Cell.trim
     ⟨a ▸ div_le_div_of_nonneg_right i.1 pos.le,l.le,c ▸ div_le_div_of_nonneg_right i.2.1 pos.le⟩ l
 have pair {m} (i:Slot.Carve m t):z.Pairing (f m) m p k:=by
   refine ⟨sl.mono (s.trim_le ..),tl.mono i.le,hp,h.pos,?_,?_⟩
   · rw [(ends i).1];exact (mul_div_cancel₀ _ pos.ne').symm
   · rw [(ends i).2];exact (mul_div_cancel₀ _ pos.ne').symm
 have ms:=(sl.mod.2.2.mul ((z.log_mod p hp).mono z.gaps_d.1.le)).mono (d64 z)
 have mt:=Slot.later35 tl.mod (d64 z)
 rw [show s.t*t.nu*p.log=s.t*p.log*t.nu by ring,Scale.res_mul ms (Slot.nu35 mt),←mul_assoc]
 have lf:Legal f:=by
   unfold f
   simp_rw [trim64]
   refine legal_fun fun I _ v=>?_
   have q:=Lift.plot_map Stamp.toBand v
   exact Lift.plot_map₂ cut64 (legal_auto s I) (Lift.plot_map₂ Prod.mk
     (Lift.plot_map₂ (·/·) (Lift.plot_map Band.a q) (legal_auto d I))
     (Lift.plot_map₂ (·/·) (Lift.plot_map Band.b q) (legal_auto d I)))
 conv_rhs=>rw [←ft]
 refine Slot.tighten mt (fun m=>b.angle (f m) m p)
   (mul_nonneg b.amount_nonneg (B35.nonneg ms (mul_pos s.t_pos p.log_pos).le)) ?_ ?_
   (legal_fun fun I _ v=>((b.legal_angle.map (lf.map v)).app v).app (legal_auto p I))
 · intro m l r i j
   have il:=j.left.then_sub i
   have ir:=j.right.then_sub i
   have g:(f m).SplitCell (f l) (f r):=by
     unfold Slot.SplitCell
     rw [wt,wt,wt,(ends i).1,(ends i).2,(ends il).1,(ends il).2,(ends ir).1,(ends ir).2,
       j.1,j.2.1,j.2.2.1]
     simp
   exact b.split_spread (pair i).low hp z.valid_canon g
     (z.res_lo_ker (pair i) g.left.le j.left.le (pair il))
     (z.res_lo_ker (pair i) g.right.le j.right.le (pair ir))
 intro m i
 have v:=b.low_slope (pair i)
 rwa [wt,Scale.res_mul ms (price64 (pair i).high),←mul_assoc] at v
end Span
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s t p k} (h:z.Pairing s t p k)
include u h
set_option synthInstance.maxSize 2048 in
theorem dim_glaze:
  (z.glaze U s t p).dim=z.mass U*z.G.res (s.t*t.nu*p.log):=by
 rw [←Obj.Sub.leak_bot,Plates.glaze,Hom.leak_image,Hom.preimage_bot]
 refine u.exact_if_spread _ ?_ (fun b=>b.angle_bound h)
 rw [Hom.ker,←Hom.leak_image,Obj.Sub.leak_bot,Hom.image_top,(z.lo_surj h).range,
  Obj.Sub.dim_top,z.dim_Lens_mass h]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA.Transfer NSA.Transfer.Prog
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
namespace Assembly.Cab
variable (d:Recipe) (q:Strip) (j:ℕ) (ε:(fixed ℝ))
set_option synthInstance.maxSize 2048 in
def word:Steps z:=markMany d q j ε (hpGet F.air.mix)
set_option synthInstance.maxSize 2048 in
def mark (s:Slot):=F.torch.mast s (F.word d q j ε)
set_option synthInstance.maxSize 2048 in
theorem legal_word:Legal (F.word d q j):=by
 apply legal_fun
 intro I a ha
 have m:Plot (fun i=>marker d q j (a i)):=
  plot_read _ _ _ (plot_push _ _ (legal_auto _ I) ha)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ I) m)
  (legal_auto (hpGet F.air.mix) I))
set_option synthInstance.maxSize 2048 in
theorem legal_mark:Legal (F.mark d q j):=by
 apply legal_fun
 intro I a ha
 apply plot_fun
 intro J t s hs
 exact (F.torch.legal_mast.map hs).app (((F.legal_word d q j).map ha).reindex t)
set_option synthInstance.maxSize 2048 in
lemma word_eq:F.word d q j ε= icomp (marker d q j ε) (hpGet F.air.mix):=rfl
set_option synthInstance.maxSize 2048 in
lemma mark_eq (s):F.mark d q j ε s= F.torch.mast s (F.word d q j ε):=rfl
set_option synthInstance.maxSize 2048 in
lemma word_independent (h:0<j∨d.rank= true) (q'):
  F.word d q j ε= F.word d q' j ε:=by
 rw [word_eq,word_eq]
 have p: ∀i,marker d q j ε i= marker d q' j ε i:=
  fun i=>marker_independent _ _ _ h _ _ _ _ rfl
 congr 1
 exact arr_ext p
set_option synthInstance.maxSize 2048 in
lemma mark_independent (h:0<j∨d.rank= true) (q'):
  F.mark d q j ε= F.mark d q' j ε:=by
 funext s;rw [mark_eq,mark_eq,F.word_independent d q j ε h q']
set_option synthInstance.maxSize 2048 in
lemma word_load (h:Eps ε):LoadsRaw (F.word d q j ε):=
 markMany_loads _ _ _ h.1.le h.2.1 _
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
end
