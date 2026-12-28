import Conjectures.Goldbach.Bsd386Dispersion.Volume101
import Conjectures.Goldbach.Bsd386Dispersion.Volume115
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.Circle
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Packet.Grain
open NumberField P2 Real Polynomial
private lemma denominator {f:ℚ[X]} (hf:f.Monic) {P:Pole} (hP:0≤P)
  (h : ∀ i,P.Fits (f.coeff i)):
  ∃ n:ℤ,n≠0 ∧ |(n:ℝ)| ≤ exp P.width ∧ ∀ i, ∃ z:ℤ,(z:ℚ)=f.coeff i*n:=by
 let S:=Submodule.span ℤ (Set.range f.coeff)
 have mem i:f.coeff i∈S:=Submodule.subset_span (Set.mem_range_self i)
 have:Module.Finite ℤ S:=Module.Finite.iff_fg.mpr (Submodule.fg_span f.finite_range_coeff)
 have:S.IsPrincipal:=by
  apply S.rank_le_one_iff_isPrincipal.mp (S.rank_le.trans ?_)
  rw [← IsLocalization.rank_eq ℚ (nonZeroDivisors ℤ) le_rfl]
  simp
 obtain ⟨g,hg⟩:=Submodule.IsPrincipal.principal S
 have one:(1:ℚ)∈S:=hf.coeff_natDegree ▸ mem _
 obtain ⟨n,hn⟩:=Submodule.mem_span_singleton.mp (hg.le one)
 rw [zsmul_eq_mul] at hn
 have ne:n≠0:=by rintro rfl; simp at hn
 have gi:g=(n:ℚ)⁻¹:=eq_inv_of_mul_eq_one_right hn
 have pg:P.Fits g:=by
  intro x
  by_cases hx:x.IsArch
  · rw [hx.abs_ratCast,gi]
    push_cast
    rw [abs_inv]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs ne)).trans
     (one_le_exp (hP _))
  · suffices ∀ q∈S,x.abs q≤exp (P (.inl x)) from
     this g (hg.ge (Submodule.mem_span_singleton_self _))
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq => obtain ⟨i,rfl⟩:=hq; exact h i x
    | zero => simp [exp_nonneg]
    | add q r _ _ a b =>
      rw [Rat.cast_add]
      exact (AbsPlace.nonarch hx ..).trans (max_le a b)
    | smul z q _ a =>
      rw [zsmul_eq_mul,Rat.cast_mul,Rat.cast_intCast,map_mul]
      exact (mul_le_of_le_one_left (x.abs.nonneg _) (AbsPlace.abs_intCast_le_one hx _)).trans a
 refine ⟨n,ne,?_,fun i => ?_⟩
 · apply (log_le_iff_le_exp (by positivity)).mp
   simpa [gi] using pg.hgt_le hP
 · obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp (hg.le (mem i))
   exact ⟨z,by rw [← hz,zsmul_eq_mul,mul_assoc,mul_comm g,hn,mul_one]⟩
open Pole in
private lemma arch {P:Pole} (hP:0≤P) {q:ℚ} (h:P.Fits q):
  |(q:ℝ)| ≤ exp P.width:=by
 obtain rfl|ne:=eq_or_ne q 0
 · simp [exp_nonneg]
 have hz:0 < |(q:ℝ)| := by positivity
 apply (log_le_iff_le_exp hz).mp
 have:log |(q:ℝ)| • H≤P:=by
  rintro (x|z)
  · rw [smul_apply,H_inl]
    split
    · rename_i hx
      simpa only [mul_one,log_le_iff_le_exp hz,hx.abs_ratCast] using h x
    · rw [mul_zero]
      exact hP _
  · simpa [H] using hP (.inr z)
 simpa using width_le_width this
variable {K:IntermediateField ℚ Qbar}
private lemma clear_den {x:K} {f:ℚ[X]} (hf:f.Monic) (hx:(aeval x) f=0)
  {n:ℤ} (hn : ∀ i, ∃ z:ℤ,(z:ℚ)=f.coeff i*n):
  IsIntegral ℤ ((n:K)*x):=by
 have lift:f.scaleRoots n∈lifts (algebraMap ℤ ℚ):=by
  rw [lifts_iff_coeff_lifts]
  intro i
  rw [coeff_scaleRoots]
  rcases lt_trichotomy i f.natDegree with lt|rfl|gt
  · obtain ⟨z,hz⟩:=hn i
    obtain ⟨k,hk⟩ : ∃ k,f.natDegree-i=k+1:=⟨f.natDegree-i-1,by omega⟩
    rw [hk,pow_succ',← mul_assoc,← hz]
    exact ⟨z*n^k,by simp⟩
  · exact ⟨1,by rw [hf.coeff_natDegree,Nat.sub_self,pow_zero,one_mul,map_one]⟩
  · exact ⟨0,by rw [coeff_eq_zero_of_natDegree_lt gt,zero_mul,map_zero]⟩
 obtain ⟨p,hp⟩:=lift
 change p.map _=_ at hp
 refine ⟨p,?_,?_⟩
 · apply (Function.Injective.monic_map_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr
   rwa [hp,monic_scaleRoots_iff]
 · change (aeval _) _=_
   rw [← aeval_map_algebraMap ℚ,hp]
   simpa using scaleRoots_aeval_eq_zero (r:=(n:ℚ)) hx
open scoped NNReal in
private lemma root_size {x:K} {f:ℚ[X]} (hf:f.Monic) (hx:(aeval x) f=0)
  {P:Pole} (hP:0≤P) (h : ∀ i,P.Fits (f.coeff i)) (σ:K →ₐ[ℚ] ℂ):
  ‖σ x‖ ≤ exp P.width+1:=by
 have hr:(f.map (algebraMap ℚ ℂ)).IsRoot (σ x):=by
  rw [IsRoot.def,eval_map,← aeval_def,aeval_algHom_apply,hx,map_zero]
 let B:ℝ≥0:=⟨_,exp_nonneg P.width⟩
 suffices ‖σ x‖₊ ≤ B+1 by exact_mod_cast this
 have hm:=hf.map (algebraMap ℚ ℂ)
 refine (hr.norm_lt_cauchyBound hm.ne_zero).le.trans ?_
 rw [cauchyBound,hm.leadingCoeff,nnnorm_one,div_one]
 gcongr
 refine Finset.sup_le (fun i _ => NNReal.coe_le_coe.mp ?_)
 rw [coeff_map]
 change ‖((f.coeff i:ℚ):ℂ)‖ ≤ exp P.width
 rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
 exact arch hP (h i)
variable {L:ℝ}
open Pole in
private lemma coeff_pole (s:Multiset Qbar) (hs : ∀ x∈s,hgt x≤L):
  ∃ P : Pole, 0 ≤ P ∧ P.width ≤ s.card * (L + log 2) ∧
   ∀ i,P.Fits ((s.map (fun x => X-C x)).prod.coeff i):=by
 induction s using Multiset.induction_on with
 | empty =>
   refine ⟨0,le_rfl,by simp,fun i => ?_⟩
   rw [Multiset.map_zero,Multiset.prod_zero,coeff_one]
   split
   · exact Fits.one
   · exact Fits.zero _
 | @cons x s ih =>
   obtain ⟨P,hP,pw,pf⟩:=ih (fun y hy => hs _ (by simp [hy]))
   let f:=(s.map (fun y => X-C y)).prod
   let P':=(growth x)⁺ + P
   have pa:0≤log 2•H:=smul_nonneg (log_nonneg (by norm_num)) H_nonneg
   refine ⟨P'+log 2•H,add_nonneg (add_nonneg (posPart_nonneg _) hP) pa,?_,?_⟩
   · simp only [P',width_add,width_smul,width_H,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
     change hgt x+_+_≤_
     linarith [hs x (by simp)]
   rw [Multiset.map_cons,Multiset.prod_cons]
   have pxf i:P'.Fits (x*f.coeff i):=(fits_posPart_growth x).mul (pf i)
   rintro (_|i)
   · simpa [f] using (pxf 0).neg.mono (le_add_of_nonneg_right pa)
   · rw [coeff_X_sub_C_mul]
     exact ((pf i).mono (le_add_of_nonneg_left (posPart_nonneg _))).sub (pxf _)
variable [NumberField K]
lemma integral_multiple {x:K} (hL:1≤L) (hx:hgt x≤L):
  ∃ n:ℤ,n≠0 ∧ ∃ y:𝓞 K,(y:K)=n*x∧House y (exp (5*(Module.finrank ℚ K:ℝ)*L)):=by
 have d1:=one_le_deg K
 have dl:=one_le_mul_of_one_le_of_one_le d1 hL
 let f:=minpoly ℚ x
 let F:=f.map (algebraMap ℚ Qbar)
 have int:IsIntegral ℚ x:=IsIntegral.of_finite ℚ x
 have hf:f.Monic:=minpoly.monic int
 have hr:(aeval x) f=0:=minpoly.aeval ℚ x
 have hF:F.Monic:=hf.map _
 have sp:F.Splits:=IsAlgClosed.splits F
 obtain ⟨P,hP,pw,pf⟩:=coeff_pole (L:=L) F.roots (by
  intro z hz
  have he:f=minpoly ℚ z:=minpoly.eq_of_irreducible_of_monic
   (minpoly.irreducible int) (by
    rw [aeval_def,← eval_map]
    exact (mem_roots hF.ne_zero).mp hz) hf
  obtain ⟨g,rfl⟩:=(Normal.minpoly_eq_iff_mem_orbit Qbar).mp
   (he.symm.trans (minpoly.algHom_eq K.val K.val.injective x).symm)
  exact (hgt_conjugate g x).trans_le hx)
 rw [← sp.eq_prod_roots_of_monic hF] at pf
 have pcoeff i:P.Fits (f.coeff i):=by simpa [F] using pf i
 have hd:(F.roots.card:ℝ)≤(Module.finrank ℚ K:ℝ):=by
  rw [← sp.natDegree_eq_card_roots]
  simp only [F,natDegree_map]
  exact_mod_cast (minpoly.natDegree_le (A:=ℚ) x)
 have pw':P.width≤2*(Module.finrank ℚ K:ℝ)*L:=by
  rw [show 2*(Module.finrank ℚ K:ℝ)*L=(Module.finrank ℚ K:ℝ)*(L+L) by ring]
  apply pw.trans
  have:0≤log 2:=log_nonneg (by norm_num)
  have:0≤L:=by linarith
  gcongr
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 from by norm_num)]
 obtain ⟨n,hn,hb,hd⟩:=denominator hf hP pcoeff
 refine ⟨n,hn,⟨_,clear_den hf hr hd⟩,rfl,fun σ => ?_⟩
 change ‖σ ((n:K)*x)‖ ≤ _
 rw [show 5*(Module.finrank ℚ K:ℝ)*L=2*(Module.finrank ℚ K:ℝ)*L+3*(Module.finrank ℚ K:ℝ)*L by ring,exp_add,map_mul,map_intCast,norm_mul]
 refine mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le
 · simpa using hb.trans (exp_le_exp.mpr pw')
 · rw [show 3*(Module.finrank ℚ K:ℝ)*L=2*(Module.finrank ℚ K:ℝ)*L+(Module.finrank ℚ K:ℝ)*L by ring,exp_add]
   apply (root_size hf hr hP pcoeff σ).trans
   have a:=exp_le_exp.mpr pw'
   have a1:=one_le_exp (show 0≤2*(Module.finrank ℚ K:ℝ)*L from by linarith)
   have a2:2≤exp ((Module.finrank ℚ K:ℝ)*L):=by linarith [add_one_le_exp ((Module.finrank ℚ K:ℝ)*L)]
   nlinarith
lemma of_generators (h:Model.Generators K L):
  ∃ b:Basis K,Grain b (70*(Module.finrank ℚ K:ℝ)^5*L):=by
 have dl:=one_le_mul_of_one_le_of_one_le (one_le_deg K) h.1
 rw [show 70*(Module.finrank ℚ K:ℝ)^5*L=14*(Module.finrank ℚ K:ℝ)^4*(5*(Module.finrank ℚ K:ℝ)*L) by ring]
 apply of_adjoin (by linarith)
 let A:=Algebra.adjoin ℚ ((↑) '' {x:𝓞 K | House x (exp (5*(Module.finrank ℚ K:ℝ)*L))}:Set K)
 have le:K.toSubalgebra≤A.map K.val:=by
  have e:K.toSubalgebra=Algebra.adjoin ℚ {x | x∈K∧hgt x≤L}:=
   (congrArg IntermediateField.toSubalgebra h.2.symm).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
  rw [e,Algebra.adjoin_le_iff]
  rintro z ⟨hz,hz'⟩
  let x:K:=⟨z,hz⟩
  obtain ⟨n,hn,y,e,hy⟩:=integral_multiple (x:=x) h.1 hz'
  refine ⟨x,?_,rfl⟩
  have ny:(n:K)*x∈A:=e ▸ Algebra.subset_adjoin ⟨y,hy,rfl⟩
  simpa [Rat.smul_def,hn] using! A.smul_mem ny ((n:ℚ)⁻¹)
 refine top_unique (fun x _ => ?_)
 obtain ⟨y,hy,e⟩:=le x.prop
 exact (Subtype.ext e:y=x) ▸ hy
end CurveBSD.BSD.H.Packet.Grain
section
open Filter
namespace CurveBSD.BSD.H.Packet
open Real MeasureTheory Filter
namespace Surface
variable {S T:Surface}
private structure Pass (S T:Surface) (c:ℕ):Prop where
 dim:T.d=S.d
 pos:0<c
 step {r q}:S.feasible r q → 0<r.side →
  ∃ q',T.feasible (r.resize (c*r.side)) q'∧q'.E=q.E∧q'.h≤q.h
private lemma Pass.price {c} (pass : Pass S T c) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
  {r:Request} (hr:r.Regular) {n} (hn:0<n) (narrow:n≤r.side):
  T.bill (r.resize n) a s≤S.bill r a s +
   s*r.sector.share*S.d*(log c+2):=by
 have reg:(r.resize (c*r.side)).Regular:=by
  obtain ⟨h,p,hp,d,b⟩:=hr
  exact ⟨mul_pos pass.pos h,p,hp,dvd_mul_of_dvd_right d _,b⟩
 rw [← sub_le_iff_le_add]
 refine S.le_bill hr.1 fun q h => ?_
 obtain ⟨q',h',e,g⟩:=pass.step h hr.1
 rw [sub_le_iff_le_add]
 apply (T.bill_narrow ha.le hs reg.1 hn).trans
 apply (add_le_add (T.bill_le ha.le hs h') le_rfl).trans
 have cp:=pass.pos
 have rp:=hr.1
 have nr:(n:ℝ)≤c*r.side:=by
  exact_mod_cast narrow.trans (Nat.le_mul_of_pos_left _ cp)
 have gap:2*(n:ℝ)/(c*r.side)≤2:=
  (div_le_iff₀ (by positivity)).mpr (by gcongr)
 have w:=r.sector.share_nonneg
 have d:=S.pos
 rw [T.cost_regular h' reg,S.cost_regular h hr]
 simp only [Φ,Request.U,floor,pass.dim,e,Request.width,Request.resize,Nat.cast_mul,
  log_mul (by positivity:(c:ℝ)≠0) (by positivity:(r.side:ℝ)≠0)]
 linear_combination a*g+(s*r.sector.share*S.d)*gap
private def Payment (T:Surface) (req:Frame → Request) (P budget:ℝ):Prop:=
 ∃ price:Frame → ℝ,Integrable price haar ∧
  (∫ u,price u ∂haar)≤budget ∧
  ∀ u, ∃ q,T.feasible (req u) q∧(req u).price T.d P q≤price u
end Surface
private lemma Aspect.rent (Y:Aspect):Y.target.len≤2*Y.target.mass:=by
 have y:=one_pos.trans Y.lt
 simp only [Band.len,Band.mass,Aspect.target,div_one]
 apply (log_le_sub_one_of_pos y).trans
 have e:=one_div_mul_cancel y.ne'
 have pos:0≤1-1/Y.y:=by simpa [Aspect.target,Band.mass] using Y.target.mass_pos.le
 have high:Y.y≤2:=by linarith [Y.le]
 linear_combination (1-1/Y.y)*high+e
namespace Port
variable {τ:Dial} {p:Port τ} {S T:Surface}
  {C c:ℕ} {R M:ℝ}
private lemma payment (Y:Aspect) (s:Slit τ) (pass:S.Pass T c)
  (success:p.Success S C R s.e) (hr:1≤R)
  (large:τ.T/10*(log c+2)≤p.m) (hM:1≤M) (cap:100*M≤τ.T)
  (σ:Stamp) (mult:p.m=σ.m) (aspect:σ.band.b/σ.band.a=Y.y)
  (n:ℕ) (hn:0<n) (w:log n≤M*σ.m) (P:ℝ) (hp:P≤M*σ.mass):
  T.Payment (fun u => ⟨s.atFrame u,σ,n⟩) P (s.share*σ.mass *
   (log n+σ.m*(2*(angleCost C+2)*S.d*R/σ.band.len))):=by
 have mp:=p.pos
 have d:=S.pos
 have ω:=s.share_pos
 have R0:0<R:=zero_lt_one.trans_le hr
 have s0:0≤τ.T/10:=by linarith
 have M0:=zero_lt_one.trans_le hM
 let a:=σ.band.a/p.m
 have ha:=div_pos σ.band.pos mp
 change 0<a at ha
 let r u:=p.req a Y.target (s.atFrame u)
 have eq:p.m*a=σ.band.a:=mul_div_cancel₀ _ mp.ne'
 have b:p.band a Y.target=σ.band:=by
  rw [band,eq]
  apply Band.ext
  · rw [stretch_a σ.band.pos]; exact mul_one _
  · rw [stretch_b σ.band.pos,mul_comm]
    exact ((div_eq_iff σ.band.pos.ne').mp aspect).symm
 have stamp u:(r u).stamp=σ:=Stamp.ext b mult
 have rent:a*σ.mass=Y.target.mass:=by
  have key:=p.mass ha Y.target (s.atFrame 1)
  change a*(r 1).stamp.mass=_ at key
  rwa [stamp] at key
 have len:σ.band.len=Y.target.len:=by
  rw [← b]
  exact stretch_len (mul_pos mp ha) _
 have charge:a*P≤τ.T/10:=by
  apply (mul_le_mul_of_nonneg_left hp ha.le).trans
  rw [mul_left_comm,rent]
  nlinarith only [M0,cap,Y.mild.mass_le]
 have narrow:n≤p.n:=by
  rw [← mult] at w
  have base:=(le_div_iff₀ mp).mp ((show M≤τ.T/2 by linarith).trans p.lower)
  have np:=p.safe
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp (w.trans base)
 let g:=p.target S ha Y s
 let ε:=s.share*S.d*p.m
 have ε0:0<ε:=by unfold ε; positivity
 let baseline:=a*(s.share*σ.mass*log n)
 refine ⟨fun u => (g.env u+(2*ε+baseline))/a,
  (g.integrable.add (integrable_const _)).div_const _, ?_, ?_⟩
 · rw [integral_div,integral_add g.integrable (integrable_const _),
    integral_const,probReal_univ,one_smul,div_le_iff₀' ha,len, ← mult]
   have mean:(∫ u,g.env u ∂haar)≤angleCost C*S.d*R*p.m*s.share:=
    success ha Y s rfl
   have two:1≤a*σ.mass*2/Y.target.len:=by
    rw [rent,le_div_iff₀ Y.target.len_pos,one_mul,mul_comm]
    exact Y.rent
   have cost:=angleCost_pos C
   unfold ε baseline
   linear_combination mean+(2*s.share*S.d*p.m)*hr +
    (s.share*p.m*(angleCost C+2)*S.d*R)*two
 · intro u
   have request:(r u).resize n=⟨s.atFrame u,σ,n⟩:=
    Request.ext rfl (stamp u) rfl
   dsimp only
   rw [← request]
   have safe:0<((r u).resize n).side:=hn
   obtain ⟨q,hq,cheap⟩:=T.near_bill a (τ.T/10) safe ε0
   refine ⟨q,hq,(le_div_iff₀' ha).mpr ?_⟩
   apply (T.price_le ha.le hq safe charge).trans
   rw [← add_assoc]
   refine add_le_add (cheap.trans ?_) ?_
   · have ωu:(r u).sector.share=s.share:=s.share_at _
     have cross:=pass.price ha s0 (show (r u).Regular from p.regular ha Y.mild _) hn narrow
     rw [ωu] at cross
     have good:S.bill (r u) a (τ.T/10)≤g.env u:=g.le_env u
     unfold ε
     linear_combination cross+good+(s.share*S.d)*large
   · rw [request]
     simp only [s.share_at]
     exact le_rfl
end Port
private def tariff (C:ℕ):Model.Tariff where
 C:=140*(angleCost C+2)
 pos:=by have:=angleCost_pos C; positivity
 A:=6
private lemma tariff_fee (C) (d H:ℝ):
  (tariff C).C*d^(tariff C).A*H =
   2*(angleCost C+2)*d*(70*d^5*H):=by
 simp only [tariff]
 ring
private lemma awarded (C) (hc:rigCost≤C):Award (tariff C):=by
 intro F _ _ _ _ K _ b g H generators e z orth y lo hi M hM
 let T:=market b g
 obtain ⟨b₀,grain⟩:=Grain.of_generators generators
 let S:=market b₀ g
 let R:=70*S.d^5*H
 have h:Rig S C R:=market_rig g grain hc
 obtain ⟨c,cp,step⟩:=cross_market b₀ b g
 have pass:S.Pass T c:=⟨rfl,cp,step⟩
 let τ:Dial:=⟨10000 + ⌈100*M⌉₊, by omega⟩
 have cap:100*M≤τ.T:=by
  simp only [τ,Dial.T,Nat.cast_add]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
 obtain ⟨k,hk⟩:=eventually_atTop.mp ((h.angle τ e).and
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ.T/10*(log c+2)))))
 refine ⟨τ.η/1000,div_pos τ.η_pos (by norm_num),k, ?_⟩
 intro σ big aspect n hn width P _ hp l r low high lt narrow
 obtain ⟨⟨p,eq,success⟩,large⟩:=hk _ big
 rw [tariff_fee]
 let s:Slit τ:=⟨e,z,orth,l,r,low,high,lt,narrow⟩
 exact Port.payment ⟨y,lo,hi⟩ s pass success h.grain (eq.symm ▸ large)
  hM cap σ eq aspect n hn width P hp
lemma released : ∃ t,Award t:=⟨_,awarded rigCost le_rfl⟩
end CurveBSD.BSD.H.Packet
end
namespace CurveBSD.BSD.H.Packet
lemma angular : ∃ t,Award t:=by
 exact released
end CurveBSD.BSD.H.Packet
section
open Filter
namespace CurveBSD.BSD.P1
open Common Interpolation
open scoped Matrix.Norms.Frobenius
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
def ArtinMatch (P f:Gal(K/ℚ) → ℝ → ℝ):Prop:=
 ∀ (r : Irr Gal(K/ℚ)) (y : ℝ) (k : ℕ), k < mult r y →
  iteratedDeriv k (fourier r P) (center y) =
  iteratedDeriv k (fourier r f) (center y)
def maxMult (y:ℝ):ℕ:=
 Finset.univ.sup fun r:Irr Gal(K/ℚ) => mult r y
lemma mult_le_max {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (r : Irr Gal(K/ℚ)) (y : ℝ) : mult r y ≤ maxMult K y :=
 Finset.le_sup (f:=fun r => mult r y) (Finset.mem_univ r)
lemma maxMult_neg (y:ℝ):maxMult K (-y)=maxMult K y:=by
 have h (u : ℝ) : maxMult K (-u) ≤ maxMult K u := by
  refine Finset.sup_le fun r _ => ?_
  rw [← mult_star]
  exact mult_le_max ..
 exact (h y).antisymm (by simpa using h (-y))
lemma maxMult_le_sum (y:ℝ):
  maxMult K y ≤ ∑ r:Irr Gal(K/ℚ),mult r y:=by
 exact Finset.sup_le fun _ hr => Finset.single_le_sum (f:=fun r => mult r y)
  (fun _ _ => Nat.zero_le _) hr
lemma maxMult_sparse : ∃ D:ℝ,0<D∧LogSparse (maxMult K) D:=by
 obtain ⟨D,hD,h⟩:=mult_density K
 refine ⟨D,hD,⟨hD,?_⟩⟩
 intro u s hs
 refine le_trans (Finset.sum_le_sum fun y _ => Nat.cast_le.mpr (maxMult_le_sum K y))
  (h u s fun y hy => ?_)
 obtain ⟨_,_⟩:=hs y hy
 exact abs_le.mpr ⟨by linarith,by linarith⟩
variable {K} {a B:ℝ} {P f:Gal(K/ℚ) → ℝ → ℝ}
lemma ArtinMatch.packetEq (h:ArtinMatch K P f):PacketEq K P f:=by
 intro r y hy
 simpa using h r y 0 (Nat.pos_of_ne_zero hy)
lemma center_sub_half (y:ℝ):center y-1/2=iy y:=by rw [center,iy]; ring
section
variable {G:Type} [Group G] [Finite G] {g:G → ℝ → ℝ}
lemma HasDecay.fourier_jet (hg:HasDecay a g) (ha:0<a)
  (r:Irr G) (y:ℝ) (k:ℕ):
  iteratedDeriv k (fourier r g) (center y) =
   r.fourier (jet g y k):=by
 rw [fourier,iteratedDeriv_fourierC,center_sub_half]
 · rfl
 rw [center_sub_half]
 exact fun j => (hg.ofReal.laplaceAt (iy_ok ha _) j).analyticAt
lemma HasDecay.fourier_rapid (hg:HasDecay a g) (ha:0<a)
  (r:Irr G) (k:ℕ) (y:ℝ):
  ‖fourier r g (center y)‖ ≤
   √r.d*(2/a*3^k)*decayNorm a k g/(1 + |y|)^k:=by
 rw [mul_assoc (√r.d),mul_div_assoc,fourier,fourierC,center_sub_half]
 refine norm_finiteFourier_le r fun j => (le_div_iff₀' (by positivity)).mpr ?_
 have h:=hg.ofReal.laplace_rapid ha (z:=iy y) (by simp) k j
 rw [sub_zero] at h
 refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (hg.norm_ofReal _) (by positivity)))
 gcongr
 norm_num
 simp [iy]
end
lemma Interpolation.JetMatch.artinMatch (h:JetMatch (maxMult K) P f)
  (hB:0<B) (hP:HasDecay B P) (ha:0<a) (hf:HasDecay a f):
  ArtinMatch K P f:=by
 intro r y k hk
 rw [hP.fourier_jet hB,hf.fourier_jet ha]
 have hj:=h y k (hk.trans_le (mult_le_max r y))
 by_cases hy:y=0
 · subst y
   have hr:r≠1:=by rintro rfl; rw [mult_one_zero] at hk; omega
   have he:jet P 0 k-jet f 0 k=fun _ => jet P 0 k 1-jet f 0 k 1:=
    funext fun i => sub_eq_sub_iff_sub_eq_sub.mpr (hj.diff i 1)
   rw [← sub_eq_zero, ← map_sub,he,finiteFourier_constant_zero hr]
 · exact congrArg r.fourier (funext (hj.eq hy))
variable (K)
open MeasureTheory Set Filter Real
variable {K} {c w:ℝ}
section
variable {J:Type*} {g h:J → ℝ → ℝ}
variable [Finite J]
variable [Nonempty J]
end
namespace Interpolation
variable {C T:ℝ} {E:Set ℝ}
variable (left:Bool)
abbrev weight (left:Bool):ℝ:=
 if left then 1/2 else -(1/2)
end Interpolation
end CurveBSD.BSD.P1
end
end
section
open CurveBSD
namespace CurveBSD.BSD.P1
open CurveBSD
open NumberField Real MeasureTheory Set Common
open scoped Matrix.Norms.Frobenius
private lemma kernel_bound {d A L y n:ℝ} (hd:0≤d) (hL:0<L) (hn:0≤n)
  (h₁:n ≤ √d*(A*L)) (h₂ : |y| * n ≤ √d*A):
  n^2≤(5/2*A^2*L)*(d*(2/L/((2/L)^2+(y-0)^2))):=by
 rw [← mul_div_assoc, ← mul_div_assoc,le_div_iff₀ (by positivity),sub_zero]
 have g₁:n^2*(2/L)^2≤4*d*A^2:=calc
  _≤(√d*(A*L))^2*(2/L)^2:=by gcongr
  _=_:=by rw [mul_pow,sq_sqrt hd]; field_simp; ring
 have g₂:n^2*y^2≤d*A^2:=by
  simpa only [mul_pow,sq_abs,sq_sqrt hd,mul_comm (y^2)] using
   pow_le_pow_left₀ (by positivity) h₂ 2
 rw [mul_add]
 refine (add_le_add g₁ g₂).trans ?_
 field_simp
 exact le_of_eq (by ring)
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {f:Gal(K/ℚ) → ℝ → ℝ} {A L:ℝ}
private lemma termwise (hL:L∈Ioc (0:ℝ) 1) (r:Irr Gal(K/ℚ))
  (h₁ : ∀ y, ‖fourier r f (center y)‖ ≤ √r.d*(A*L))
  (h₂ : ∀ y, |y| * ‖fourier r f (center y)‖ ≤ √r.d*A):
  Summable (fun y ↦ (mult r y:ℝ) * ‖fourier r f (center y)‖ ^ 2) ∧
  (∑' y,(mult r y:ℝ) * ‖fourier r f (center y)‖ ^ 2) ≤
   (5/2*A^2*L)*((r.d:ℝ) *
    ∑' y,(mult r y:ℝ)*(2/L/((2/L)^2+(y-0)^2))):=by
 have ha:3/2≤2/L:=(le_div_iff₀ hL.1).mpr (by linarith [hL.2])
 have hp:=((mult_summable_poisson r ha 0).mul_left (r.d:ℝ)).mul_left (5/2*A^2*L)
 have hb (y:ℝ):=mul_le_mul_of_nonneg_left
  (kernel_bound (Nat.cast_nonneg _) hL.1 (norm_nonneg _) (h₁ y) (h₂ y))
  (Nat.cast_nonneg (mult r y))
 simp_rw [mul_left_comm ((mult r _:ℝ)) (5/2*A^2*L),
  mul_left_comm ((mult r _:ℝ)) r.d] at hb
 have hs:=Summable.of_nonneg_of_le (fun _ ↦ by positivity) hb hp
 rw [← tsum_mul_left, ← tsum_mul_left]
 exact ⟨hs,hs.tsum_le_tsum hb hp⟩
private lemma log_factor {D d L:ℝ} (hD:0≤D) (hd:0≤d) (hL:0<L):
  D+d*log (2+2/L + |(0:ℝ)|)≤2*(D+d*log (2+1/L)):=by
 rw [mul_add,mul_left_comm 2 d,two_mul (log _), ← log_mul (by positivity) (by positivity)]
 refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left
  (log_le_log (by positivity) ?_) hd)
 rw [abs_zero,add_zero,show 2/L=2*(1/L) by ring]
 nlinarith [show 0<1/L by positivity]
lemma spectralEnergy_le:
  ∃ C>0, ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (f:Gal(K/ℚ) → ℝ → ℝ) (L:ℝ),L∈Ioc (0:ℝ) 1 → ∀ A,
   (∀ (r:Irr Gal(K/ℚ)) y, ‖fourier r f (center y)‖ ≤ √r.d*(A*L)) →
   (∀ (r:Irr Gal(K/ℚ)) y, |y| * ‖fourier r f (center y)‖ ≤ √r.d*A) →
   spectralEnergy K f≤C*A^2*L *
    (log |(discr K:ℝ)| + Module.finrank ℚ K * log (2+1/L)):=by
 obtain ⟨C,hC,h⟩:=mult_poisson
 refine ⟨5/2*C,by positivity,fun K _ _ _ f L hL A h₁ h₂ ↦ ?_⟩
 rw [spectralEnergy,div_le_iff₀ (by positivity)]
 refine (Finset.sum_le_sum fun r _ ↦ (termwise hL r (h₁ r) (h₂ r)).2).trans ?_
 rw [← Finset.mul_sum]
 have ha:3/2≤2/L:=(le_div_iff₀ hL.1).mpr (by linarith [hL.2])
 have hD:0≤log |(discr K:ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
 have hL':=hL.1
 refine (mul_le_mul_of_nonneg_left ((h K _ ha 0).trans
  (mul_le_mul_of_nonneg_left (log_factor hD (Nat.cast_nonneg _) hL') hC.le))
  (by positivity)).trans (le_of_eq ?_)
 ring
private lemma one_color {G:Type} [Group G] [Finite G] {f:G → ℝ → ℝ} {g₀:G}
  (hs : ∀ g x,f g x≠0 → g=g₀) (r:Irr G) (s:ℂ):
  ‖fourier r f s‖ ≤ √r.d*((Nat.card G:ℝ)⁻¹ *
   ‖laplace (fun x ↦ f g₀ x) (s-1/2)‖):=by
 let:=Fintype.ofFinite G
 unfold fourier fourierC
 refine (norm_finiteFourier_le_avg r _).trans (le_of_eq ?_)
 rw [Finset.sum_eq_single_of_mem g₀ (Finset.mem_univ _) (fun g _ hne ↦ ?_)]
 have hg (x):f g x=0:=not_ne_iff.mp (mt (hs g x) hne)
 simp [hg,laplace]
lemma laplace_short {f:ℝ → ℂ} {a L:ℝ} (hL:0≤L)
  (hv:VariationBound f univ A) (hs:Function.support f⊆Icc a (a+L))
  {z:ℂ} (hz:z.re=0):
  ‖laplace f z‖ ≤ A*L ∧ ‖z‖ * ‖laplace f z‖ ≤ A:=by
 have hc:=HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
 have hi:Integrable f:=
  (show BVTest (fun _:Unit ↦ f) from ⟨fun _ ↦ hc,fun _ ↦ hv.bv⟩).integrable ()
 refine ⟨?_,hv.laplace_le hi hz⟩
 unfold laplace
 rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc a (a+L))]
 · conv_rhs => rw [← show volume.real (Icc a (a+L))=L by simp [hL]]
   exact norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
    (fun x _ ↦ by simpa [Complex.norm_exp,hz] using hv.norm_le_of_compact hc x)
 · intro x hx
   rw [show f x=0 from not_ne_iff.mp (mt (@hs x) hx),mul_zero]
lemma spectralEnergy_cell:
  ∃ C>0, ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (f:Gal(K/ℚ) → ℝ → ℝ) (L:ℝ),L∈Ioc (0:ℝ) 1 →
   ∀ (a:ℝ) (g₀:Gal(K/ℚ)) (A:ℝ),
   (∀ g x,f g x≠0 → g=g₀∧x∈Icc a (a+L)) →
   VariationBound (f g₀) univ A →
   spectralEnergy K f≤C*A^2*L/(Module.finrank ℚ K:ℝ) *
    (log |(discr K:ℝ)| / (Module.finrank ℚ K:ℝ)+log (2+1/L)):=by
 obtain ⟨C,hC,h⟩:=spectralEnergy_le
 refine ⟨C,hC,fun K _ _ _ f L hL a g₀ A hs hv ↦ ?_⟩
 have hs':Function.support (fun x ↦ (f g₀ x:ℂ))⊆Icc a (a+L):=
  fun x hx ↦ (hs g₀ x (fun e ↦ hx (by simp [e]))).2
 have hl (y:ℝ):=laplace_short hL.1.le hv.ofReal hs'
  (z:=center y-1/2) (by simp)
 have h0:=one_color (fun g x hx ↦ (hs g x hx).1)
 simp_rw [IsGalois.card_aut_eq_finrank] at h0
 have hd:0<Module.finrank ℚ K:=Module.finrank_pos
 apply le_trans (h K f L hL ((Module.finrank ℚ K:ℝ)⁻¹*A) ?_ ?_)
 · refine le_of_eq ?_
   field_simp
 · intro r y
   rw [mul_assoc _ A L]
   refine (h0 r _).trans ?_
   gcongr
   exact (hl y).1
 · intro r y
   refine (mul_le_mul_of_nonneg_left (h0 r _) (abs_nonneg y)).trans ?_
   rw [mul_left_comm,mul_left_comm |y|]
   gcongr
   rw [show |y| = ‖center y-1/2‖ by simp [center]]
   exact (hl y).2
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD.BSD.P2.Profile
open Common Real MeasureTheory Set Filter
open scoped Matrix.Norms.Frobenius Topology
variable {p q:Profile} {F:Level} {A:ℝ}
lemma AtLevel.norm_fourier_le (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ):
  ‖p.fourier F r y‖ ≤ √r.d * ∫ z, |p.bal z| := by
 let:=Fintype.ofFinite F.G
 have h:=(p.integrable_balDown F).abs
 have he : ∫ z, |p.bal z| = ∫ z, |p.balDown F z| := by
  rw [← integral_res F h.aestronglyMeasurable]
  simp only [hp.balDown_resTime]
 rw [he,TimeType.integral_eq_sum h]
 rw [← Nat.card_eq_fintype_card]
 exact P1.norm_fourier_center_le r _ y
lemma HasVariation.mul_norm_fourier_le (hp:p.HasVariation A) (F:Level)
  (r:Irr F.G) (y:ℝ) : |y| * ‖p.fourier F r y‖ ≤ √r.d*A:=
 P1.mul_norm_fourier_center_le r (p.integrable_balDown_slice F) (hp.balDown F) y
lemma energy_le (F:Level):
  ∃ C>0, ∀ p:Profile,p.AtLevel F → ∀ d∈Ioc (0:ℝ) 1, ∀ A,
   p.HasVariation A → (∫ z, |p.bal z|)≤A*d →
   p.energy≤C*A^2*d*(1+log (1/d)):=by
 obtain ⟨C,hC,h⟩:=P1.spectralEnergy_le
 let D:=log |(NumberField.discr F:ℝ)|
 have hD:0≤D:=log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
 have hf:=F.degree_pos
 refine ⟨C*(D+F.degree*2),by positivity,fun p hp d hd A hv hm ↦ ?_⟩
 rw [hp.energy_eq_spectral]
 refine (h F _ d hd A (fun r y ↦ (hp.norm_fourier_le r y).trans
  (mul_le_mul_of_nonneg_left hm (sqrt_nonneg _))) (hv.mul_norm_fourier_le F)).trans ?_
 have hd':=hd.1
 have hx:1≤1/d:=(le_div_iff₀ hd').mpr (by simpa using hd.2)
 have hh:D+F.degree*log (2+1/d)≤(D+F.degree*2)*(1+log (1/d)):=by
  rw [add_mul,mul_assoc (F.degree:ℝ)]
  refine add_le_add (le_mul_of_one_le_right hD (by linarith [log_nonneg hx]))
   (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (log_le_log (by positivity) (show 2+1/d≤3*(1/d) by linarith)).trans ?_
  rw [log_mul (by positivity) (by positivity)]
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),log_nonneg hx]
 exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring))
lemma energy_cell:
  ∃ C>0, ∀ (F:Level) (p:Profile),p.AtLevel F → ∀ L∈Ioc (0:ℝ) 1,
   ∀ (a:ℝ) (g₀:F.G) (A:ℝ),
   (∀ z,p z≠0 → F.res z.g=g₀∧z.t∈Icc a (a+L)) →
   p.HasVariation A →
   p.energy≤C*A^2*L/F.degree *
    (log |(NumberField.discr F:ℝ)| / F.degree+log (2+1/L)):=by
 obtain ⟨C,hC,h⟩:=P1.spectralEnergy_cell
 refine ⟨C,hC,fun F p hp L hL a g₀ A hs hv ↦ ?_⟩
 rw [hp.energy_eq_spectral]
 refine h F _ L hL a g₀ A (fun g x hx ↦ ?_) (hv.balDown F g₀)
 obtain ⟨g,rfl⟩:=F.surjective_res g
 exact hs ⟨x,g⟩ (fun e ↦ hx (by simp [hp.signalDown_res,bal,e]))
variable {ι:Type*} {l:Filter ι} {f:ι → Profile}
lemma tendsto_energy_of_sub (hp:p.BV) (hf : ∀ᶠ i in l,(f i).BV)
  (he:Tendsto (fun i ↦ (f i-p).energy) l (𝓝 0)):
  Tendsto (fun i ↦ (f i).energy) l (𝓝 p.energy):=by
 have h:=he.sqrt
 rw [sqrt_zero] at h
 have h':Tendsto (fun i ↦ √((f i).energy)) l (𝓝 (√(p.energy))):=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
   (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.mono fun i hi ↦
    hi.abs_sqrt_energy_sub_le hp) h)
 simpa only [sq_sqrt (energy_nonneg _)] using h'.pow 2
end CurveBSD.BSD.P2.Profile
end
noncomputable section
namespace CurveBSD.BSD.P2.Rx
variable (P Q:Rx) (D:Pole×Pole)
@[simp] lemma predLen_zero (a b):predLen 0 a b=a*b:=by simp [predLen]
@[simp] lemma B_zero:B 0 D=D.1.width*D.2.width:=predLen_zero ..
@[simp] lemma predLen_transpose (a b):
  P.transpose.predLen a b=P.predLen b a:=by
 simp only [predLen,mu_transpose,nu_transpose,seam_transpose,Profile.energy_transpose]
 rw [mul_comm]
@[simp] lemma B_transpose:P.transpose.B D=P.B D.swap:=
 P.predLen_transpose ..
lemma predLen_add (a b):
  (P+Q).predLen a b =
   P.predLen a b+Q.predLen a b-a*b+P.contact Q:=by
 rw [predLen,predLen,predLen,mu_add,nu_add,seam_add,
  Profile.energy_add,contact]
 ring
@[simp] lemma contact_zero:P.contact 0=0:=by simp [contact]
@[simp] lemma zero_contact:contact 0 P=0:=by simp [contact]
@[simp] lemma contact_ofX (x):P.contact (ofX x)=P.nu*x.width:=by simp [contact]
@[simp] lemma contact_ofY (y):P.contact (ofY y)=P.mu*y.width:=by simp [contact]
lemma contact_self:P.contact P=2*(P.mu*P.nu-P.seam.energy):=by
 rw [contact,Profile.cross_self]
 ring
@[simp] lemma contact_transpose:P.transpose.contact Q.transpose=P.contact Q:=by
 simp [contact,Profile.cross, ← Profile.transpose_add,add_comm]
section Bilinear
variable {P Q} {R:Rx}
lemma contact_add_left (hp:P.seam.BV) (hq:Q.seam.BV) (hr:R.seam.BV):
  (P+Q).contact R=P.contact R+Q.contact R:=by
 rw [contact,contact,contact,mu_add,nu_add,seam_add,hp.cross_add_left hq hr]
 ring
end Bilinear
@[simp] lemma wide_transpose:P.transpose.Wide D ↔ P.Wide D.swap:=by
 simp [Wide,and_comm]
@[simp] lemma wide_zero:Wide 0 D ↔ 0<D.1.width∧0<D.2.width:=by simp [Wide]
lemma wide_add_pins (A):(P+ofPins A).Wide D ↔ P.Wide (D-A):=by
 simp [Wide,lt_sub_iff_add_lt]
variable {P Q D} {D':Pole×Pole}
end CurveBSD.BSD.P2.Rx
section
open Filter
namespace CurveBSD.BSD.P2
open Set Filter Topology
variable {F:Level} {G H:Fence} {p q:Profile} {d:ℝ}
def Fence.Cuts (G:Fence) (p:Profile):Prop:=
 ∀ ⦃x y⦄,G.Co x y → ∀ g,p ⟨x,g⟩=p ⟨y,g⟩
lemma Fence.Cuts.mono (h:G.Cuts p) (sub:G.posts⊆H.posts):H.Cuts p:=
 fun _ _ co => h fun _ ha => co _ (sub ha)
lemma Fence.Cuts.down (h:G.Cuts p) {x y} (co:G.Co x y) (g:F.G):
  p.down F ⟨x,g⟩=p.down F ⟨y,g⟩:=h co _
namespace Profile
def Stepped (p:Profile):Prop := ∃ G:Fence,G.Cuts p
lemma Stepped.zero:Stepped 0:=
 ⟨Fence.dyadic zero_lt_one 0,fun _ _ _ _ => rfl⟩
lemma Stepped.two (h:p.Stepped) (k:q.Stepped) : ∃ G:Fence,G.Cuts p∧G.Cuts q:=by
 obtain ⟨G,h⟩:=h
 obtain ⟨H,k⟩:=k
 exact ⟨G.union H,h.mono (Fence.union_left ..),k.mono (Fence.union_right ..)⟩
lemma Stepped.add (h:p.Stepped) (k:q.Stepped):(p+q).Stepped:=by
 obtain ⟨G,h,k⟩:=h.two k
 exact ⟨G,fun _ _ co g => congrArg₂ (· + ·) (h co g) (k co g)⟩
lemma Stepped.smul (h:p.Stepped) (r:ℝ):(r•p).Stepped:=by
 obtain ⟨G,h⟩:=h
 exact ⟨G,fun _ _ co g => congrArg (r * ·) (h co g)⟩
lemma Lsc.sliced (h:p.Lsc) (g:GQ):LowerSemicontinuous fun t => p ⟨t,g⟩:=
 h.lsc.comp (TimeType.continuous_mk continuous_id' continuous_const)
end Profile
namespace Fence
open Profile
def stream (G:Fence) (p:Profile) (z:TimeAxis):ℝ:=
 G.val (fun t => p ⟨t,z.g⟩) z.t
lemma stream_bounds (G:Fence) (hp:p.Lsc) (z:TimeAxis):
  0 ≤ stream G p z ∧ stream G p z ≤ p z := by
 obtain ⟨t,_,e⟩:=(G.least (hp.sliced z.g) z.t).1
 exact ⟨(hp.nonneg ⟨t,z.g⟩).trans e.le,val_le (hp.sliced _) (mem_star _ _)⟩
lemma stream_res (G:Fence) (hp:p.AtLevel F) {g g':GQ} (he:F.res g=F.res g') (x):
  stream G p ⟨x,g⟩=stream G p ⟨x,g'⟩:=
 congrArg (G.val · x) (funext fun _ => hp (TimeType.ext rfl he))
lemma stream_level (G:Fence) (hp:p.AtLevel F):
  Function.FactorsThrough (stream G p) F.resTime:=by
 rintro ⟨x,g⟩ ⟨y,k⟩ h
 have:x=y:=congrArg TimeType.t h
 subst y
 exact stream_res G hp (congrArg TimeType.g h) _
open Classical in
def lower (G:Fence) (p:Profile):Profile:=
 if hp:p.Lsc then {
  toFun:=stream G p
  level':=p.level.imp fun _ h => stream_level G h
  meas:=fun g => (G.lsc (hp.sliced g)).measurable
  tail:=p.tail.mono fun z => by
   obtain ⟨hn,hl⟩:=stream_bounds G hp z
   exact (abs_of_nonneg hn).le.trans (hl.trans (le_abs_self _))
 }
 else 0
lemma lower_apply (G:Fence) (hp:p.Lsc) (z):
  G.lower p z=G.val (fun t => p ⟨t,z.g⟩) z.t:=by
 rw [lower,dite_eq_left hp]
 rfl
lemma lower_le (G:Fence) (hp:p.Lsc):G.lower p≤p:=
 fun z => (G.lower_apply hp z).le.trans (stream_bounds G hp z).2
lemma lower_nonneg (G:Fence) (hp:p.Lsc):0≤G.lower p:=
 fun z => (stream_bounds G hp z).1.trans (G.lower_apply hp z).ge
lemma lower_zero (G:Fence) (hp:p.Lsc) {z:TimeAxis} (hz:p z=0):
  G.lower p z=0:=le_antisymm ((G.lower_le hp z).trans hz.le) (G.lower_nonneg hp z)
lemma cuts_lower (G:Fence) (hp:p.Lsc):G.Cuts (G.lower p):=by
 intro x y co g
 rw [G.lower_apply hp,G.lower_apply hp]
 exact co.val _
lemma lower_lsc (G:Fence) (hp:p.Lsc):(G.lower p).Lsc:=by
 refine ⟨⟨G.lower_nonneg hp,hp.compact.mono (fun _ => G.lower_zero hp)⟩, ?_⟩
 obtain ⟨F,hF⟩:=p.level
 intro z a haz
 rw [G.lower_apply hp] at haz
 have hg : ∀ᶠ y in 𝓝 z,F.res y.g=F.res z.g:=
  (F.continuous_res.comp TimeType.continuous_g).continuousAt.eventually
   (show ∀ᶠ g in 𝓝 (F.res z.g),g=F.res z.g from by simp [nhds_discrete])
 filter_upwards [hg,TimeType.continuous_t.continuousAt.eventually
  (G.lsc (hp.sliced _) _ _ haz)] with y he hy
 rw [G.lower_apply hp]
 exact lt_of_lt_of_eq hy (stream_res G hF he.symm _)
lemma variation (hp:p.Lsc) (bv:p.BV):
  ∃ C, ∀ G:Fence,(G.lower p).HasVariation C:=by
 obtain ⟨b,hb⟩:=hp.compact
 obtain ⟨c,hc⟩:=bv.exists_hasVariation
 have raw:=hc.raw fun z hz => (abs_le.mp (hb z hz)).1
 refine ⟨2*Real.exp (b/2)*(2*Real.exp (- -b/2)*c),fun G =>
  Profile.hasVariation_of_raw (fun z hz =>
   (abs_le.mp (hb z (mt (G.lower_zero hp) hz))).2) fun g => ?_⟩
 obtain ⟨s,hs,e⟩:=G.selector (hp.sliced g)
 simpa only [G.lower_apply hp,e,Function.comp_apply] using (raw g).comp_mono hs
lemma lower_reg (G:Fence) (hp:p.Regular F):(G.lower p).Regular F:=by
 refine ⟨G.lower_lsc hp.lsc,((variation hp.lsc hp.bv).choose_spec G).bv, ?_⟩
 rw [lower,dite_eq_left hp.lsc]
 exact stream_level G hp.atLevel
lemma tendsto_lower (hd:0<d) (hp:p.Lsc) (z):
  Tendsto (fun n => (dyadic hd n).lower p z) atTop (𝓝 (p z)):=by
 simp_rw [lower_apply _ hp]
 exact tendsto_dyadic hd (hp.sliced _) _
end Fence
namespace Rx
open MeasureTheory
variable {P Q A B:Rx} {f g:ℕ → Rx}
structure Steps (F:Level) (P:Rx):Prop extends P.Reg F where
 stepped:P.seam.Stepped
lemma Steps.zero:Steps F 0:=⟨.zero,.zero⟩
lemma Steps.add (h:P.Steps F) (k:Q.Steps F):(P+Q).Steps F:=
 ⟨h.toReg.add k.toReg,h.stepped.add k.stepped⟩
lemma Steps.sum {ι:Type*} {s:Finset ι} {f:ι → Rx}
  (h : ∀ i∈s,(f i).Steps F):(∑ i∈s,f i).Steps F:=
 Finset.sum_induction _ _ (fun _ _ => add) zero h
structure Trim (P A:Rx):Prop where
 le:A≤P
 pins:A.pins=P.pins
 ae:A.seam =ᵐ[volume] P.seam
structure Riser (F:Level) (P:Rx) (f:ℕ → Rx):Prop where
 limit:P.Reg F
 reg : ∀ n,(f n).Reg F
 le : ∀ n,f n≤P
 pins : ∀ n,(f n).pins=P.pins
 variation : ∃ C, ∀ n,(f n).seam.HasVariation C
 tendsto : ∀ᵐ z,Tendsto (fun n => (f n).seam z) atTop (𝓝 (P.seam z))
namespace Riser
end Riser
def lower (P:Rx) (G:Fence):Rx:={P with seam:=G.lower P.seam}
end Rx
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2.Amplification
open Profile Filter MeasureTheory Common
open scoped Topology Matrix.Norms.Frobenius
namespace Dilation
open P1
private def φ:ℝ → ℝ:=trPlateau (-2) (-1) 1 2
variable {F:Level} {L:ℝ}
private def make (hL:0<L):Seam:=
 Seam.ofCompact (fun z ↦ Real.exp (-(z.t/2))*φ (z.t/L))
  (by
   let K:Level:=Classical.ofNonempty
   refine ⟨K,fun {x y} h ↦ ?_⟩
   have:x.t=y.t:=congrArg (fun z:K.Time ↦ z.t) h
   simp only [this])
  (fun _ ↦ ContDiff.mul (by fun_prop)
   ((trPlateau.contDiff ..).comp (by fun_prop)))
  ⟨2*L,fun z hz ↦ by
   have h:=trPlateau.support_subset (right_ne_zero_of_mul hz)
   exact abs_le.mpr ⟨by simpa using (lt_div_iff₀ hL).mp h.1 |>.le,
    ((div_lt_iff₀ hL).mp h.2).le⟩⟩
variable (hL:0<L)
private def mat:=(make hL).toProfile
private lemma mat_apply (z):mat hL z=Real.exp (-(z.t/2))*φ (z.t/L):=rfl
private lemma bal_mat (z):(mat hL).bal z=φ (z.t/L):=by
 rw [bal,mat_apply, ← mul_assoc, ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
private lemma sig (F:Level):
  (mat hL).signalDown F=fun _ t ↦ φ (t/L):=by
 funext g t
 exact bal_mat hL (F.liftTime ⟨t,g⟩)
private lemma compact:(mat hL).Compact:=Seam.compact_ofCompact ..
private lemma good:Phase F (mat hL):=by
 refine ⟨fun z ↦ ?_,compact _,fun {x y} h ↦ ?_,(make hL).bv⟩
 · rw [zero_apply,mat_apply]
   exact mul_nonneg (Real.exp_pos _).le (trPlateau.nonneg ..)
 · have:x.t=y.t:=congrArg (fun z:F.Time ↦ z.t) h
   rw [mat_apply,mat_apply,this]
private lemma decay (F:Level):P1.HasDecay 1 ((mat hL).signalDown F):=by
 have h:=(make hL).smooth.hasDecay_of_compact (compact hL) 1
 exact P1.HasDecay.reindex h (fun g:F.G ↦ (F.surjective_res g).choose)
private lemma only_trivial {r:Irr F.G} (hr:r≠1) (y:ℝ):
  (mat hL).fourier F r y=0:=by
 rw [Profile.fourier,sig]
 exact finiteFourier_constant_zero hr _
private lemma scale (r:Irr F.G) (y:ℝ):
  (mat hL).fourier F r y=L•(mat zero_lt_one).fourier F r (L*y):=by
 rw [Profile.fourier,Profile.fourier,sig,sig,P1.fourier,P1.fourier,fourierC,fourierC,
  ← LinearMap.map_smul_of_tower]
 congr 1
 funext g
 simp only [laplace,div_one,Pi.smul_apply]
 trans ∫ x:ℝ,
   Complex.exp ((center (L*y)-1/2)*(↑(x/L):ℂ))*φ (x/L)
 · apply integral_congr_ae
   refine Eventually.of_forall fun x ↦ ?_
   dsimp only
   rw [show (center (L*y)-1/2)*(↑(x/L):ℂ)=(center y-1/2)*x by
    rw [center,center]
    push_cast
    rw [add_sub_cancel_left,add_sub_cancel_left]
    have:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
    field_simp]
 · exact (Measure.integral_comp_div
    (fun u ↦ Complex.exp ((center (L*y)-1/2)*u)*φ u) L).trans (by rw [abs_of_pos hL])
private lemma bounds (F:Level):
  ∃ B≥(0:ℝ), ∀ {L} (hL:0<L) (y:ℝ),mult (1:Irr F.G) y≠0 →
   ‖(mat hL).fourier F 1 y‖ ≤ B/L/(1+|y|)^2:=by
 obtain ⟨_,_,hm⟩:=maxMult_sparse F
 obtain ⟨δ,hδ⟩:=hm.exists_zeroGap
 obtain ⟨C,hC⟩ : ∃ C, ∀ y:ℝ,
   ‖(mat zero_lt_one).fourier F 1 y‖ ≤ C/(1+|y|)^2:=
  ⟨_,(decay zero_lt_one F).fourier_rapid zero_lt_one 1 2⟩
 have hd:=hδ.pos
 let M:=1+δ⁻¹
 have hM:0<M:=by unfold M; positivity
 refine ⟨|C| * M^2,by positivity,fun {L} hL y hy ↦ ?_⟩
 have hy':δ ≤ |y| :=
  hδ.le y ((Nat.pos_of_ne_zero hy).trans_le (mult_le_max _ _)).ne'
   (by rintro rfl; exact hy mult_one_zero)
 have hd':1 + |y| ≤ M * |y| := by
  have:=mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hd.le)
  rw [inv_mul_cancel₀ hd.ne'] at this
  unfold M
  linarith
 rw [scale,norm_smul,Real.norm_of_nonneg hL.le]
 refine (mul_le_mul_of_nonneg_left (hC (L*y)) hL.le).trans ?_
 have:L/M*(1+|y|)≤1 + |L*y| := by
  rw [abs_mul,abs_of_pos hL]
  refine (mul_le_mul_of_nonneg_left hd' (show 0≤L/M by positivity)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hM.ne']
  exact le_add_of_nonneg_left zero_le_one
 calc
  L*(C/_)≤L*(|C| / (L/M*(1+|y|))^2):=by
   apply mul_le_mul_of_nonneg_left _ hL.le
   gcongr
   exact le_abs_self _
  _=_:=by field_simp
private lemma energy_bound (F:Level):
  ∃ C, ∀ {L} (hL:0<L),(mat hL).energy≤C/L^2:=by
 obtain ⟨B,hB,h⟩:=bounds F
 let w (y:ℝ):ℝ:=mult (1:Irr F.G) y/(1+|y|)^2
 refine ⟨(∑' y,w y)*B^2/2,fun {L} hL ↦ ?_⟩
 have hg:Phase F (mat hL):=good _
 rw [hg.level.energy_eq,Finset.sum_eq_single (1:Irr F.G),
  div_right_comm _ 2 (L^2),mul_div_assoc, ← div_pow, ← tsum_mul_right]
 · apply div_le_div_of_nonneg_right _ (by norm_num)
   refine (hg.bv.fourier_summable F 1).tsum_le_tsum (fun y ↦ ?_)
    ((mult_summable _).mul_right _)
   dsimp only [w]
   by_cases hy:mult (1:Irr F.G) y=0
   · simp [hy]
   rw [div_mul_eq_mul_div,mul_div_assoc, ← div_pow]
   gcongr
   refine (h hL y hy).trans ?_
   gcongr
   nlinarith [abs_nonneg y]
 · intro r _ hr
   simp [only_trivial hL hr]
 · simp
end Dilation
open CurveBSD.BSD.P2.Amplification.Dilation
lemma cheap_complement {F:Level} {p:Profile} (hp:Phase F p)
  {ε:ℝ} (hε:0<ε) : ∃ q,Phase F q∧(p+q).energy≤ε:=by
 obtain ⟨R,hR⟩:=hp.compact
 obtain ⟨b,hb⟩:=p.bounded_bal
 have hb':0≤b:=(abs_nonneg _).trans (hb 1)
 obtain ⟨C,hC⟩:=energy_bound F
 have ht:Tendsto (fun L:ℝ ↦ b^2*(C/L^2)) atTop (𝓝 0):=by
  simpa using ((tendsto_pow_atTop (by norm_num:2≠0)).const_div_atTop C).const_mul (b^2)
 obtain ⟨L,hL,hRL,he⟩:=((eventually_gt_atTop (0:ℝ)).and
  ((eventually_ge_atTop R).and (ht.eventually_le_const hε))).exists
 let r:=b•mat hL
 have hr:Phase F r:=(good hL).smul hb'
 refine ⟨r-p,⟨sub_nonneg.mpr ?_,hr.compact.sub hp.compact,
  hr.level.sub hp.level,hr.bv.sub hp.bv⟩,?_⟩
 · intro z
   by_cases hz:p z=0
   · rw [hz]
     exact hr.nonneg z
   have:φ (z.t/L)=1:=by
    refine trPlateau.one (by norm_num) (by norm_num) (abs_le.mp ?_)
    rw [abs_div,abs_of_pos hL,div_le_one hL]
    exact (hR z hz).trans hRL
   apply le_of_mul_le_mul_left _ (Real.exp_pos (z.t/2))
   rw [show r z=b*mat hL z from rfl,mul_left_comm _ b,
    ← bal, ← bal,bal_mat,this,mul_one]
   exact (le_abs_self _).trans (hb z)
 · rw [add_sub_cancel,energy_smul]
   exact (mul_le_mul_of_nonneg_left (hC hL) (sq_nonneg b)).trans he
end CurveBSD.BSD.P2.Amplification
end
end
section
open Filter
namespace CurveBSD.BSD.P2.Profile
open Filter Topology
lemma cross_U (p q:Profile) (z:TimeAxis):
  (p.U z).cross (q.U z)=p.cross q:=by
 exact Displacement.cross_U p q z
variable {F:Level} {p q:Profile}
 {primes:Set Nat.Primes} {J:Set ℕ+}
lemma isBigO_primePair_sub_cross (hpF:p.AtLevel F) (hp:p.Compact) (hpB:p.BV)
  (hqF:q.AtLevel F) (hq:q.Compact) (hqB:q.BV)
  (h:primesᶜ.Finite) {d:ℝ} (hd:0≤d) (hJ : ∀ j∉J,1≤d*(j:ℕ)):
  (fun t ↦ primePair F primes J p (q.U ⟨t,1⟩)-p.cross (q.U ⟨t,1⟩))
   =O[cocompact ℝ] (fun t ↦ Real.exp ((d-1/2)*|t|)):=by
 exact Displacement.decay h hd hJ hpF hp hpB hqF hq hqB
lemma Phase.tendsto_primePair_sub_cross (hp:p.Phase F) (hq:q.Phase F)
  (h:primesᶜ.Finite) (hJ:{1,2}⊆J):
  Tendsto (fun t ↦ primePair F primes J p (q.U ⟨t,1⟩)-p.cross (q.U ⟨t,1⟩))
   (cocompact ℝ) (𝓝 0):=by
 have hJ' (j) (hj:j∉J):1≤(1/3:ℝ)*(j:ℕ):=by
  have hj1:j.val≠1:=fun h ↦ hj (hJ (Or.inl (Subtype.ext h)))
  have hj2:j.val≠2:=fun h ↦ hj (hJ (Or.inr (Subtype.ext h)))
  have h3:3≤j.val:=by have:=j.pos; omega
  linarith [show (3:ℝ)≤(j:ℕ) by exact_mod_cast h3]
 apply (isBigO_primePair_sub_cross hp.level hp.compact hp.bv hq.level hq.compact hq.bv
  h (by norm_num) hJ').trans_tendsto
 have ht:Tendsto (fun t:ℝ ↦ |t|) (cocompact ℝ) atTop:=tendsto_norm_cocompact_atTop
 exact Real.tendsto_exp_atBot.comp
  (ht.const_mul_atTop_of_neg (by norm_num:(1/3:ℝ)-1/2<0))
end CurveBSD.BSD.P2.Profile
end
noncomputable section
section
open Filter
open CurveBSD
namespace CurveBSD
open CurveBSD
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
def shift (a:ℝ) (p:Profile):Profile:=p.U ⟨a,1⟩
end Amplification
section
open CurveBSD.BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
lemma Profile.Phase.shift (hp:Good F p) (a:ℝ):
  Good F (shift a p):=hp.U _
end
namespace Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
lemma zero_shift (p:Profile):shift 0 p=p:=U_one _
lemma shift_shift (a b:ℝ) (p:Profile):shift a (shift b p)=shift (a+b) p:=by
 rw [shift,shift,shift,U_U]
 exact congrArg _ (TimeType.ext (add_comm ..) (one_mul _))
lemma convolve_shift (a:ℝ) (p q:Profile):
  p.convolve (shift a q)=shift a (p.convolve q):=convolve_U ..
lemma shift_convolve (a:ℝ) (p q:Profile):
  (shift a p).convolve q=shift a (p.convolve q):=U_time_convolve ..
def band (c R:ℝ):Set ℝ:={x | |x-c| ≤ R}
lemma band_zero {x R:ℝ}:x∈band 0 R ↔ |x| ≤ R:=by simp [band]
lemma on_shift {R:ℝ} (hp:p.RadialSupp R) (c:ℝ):
  On (shift c p) (band c R):=by
 intro z hz
 rw [shift,U_apply] at hz
 exact hp _ (right_ne_zero_of_mul hz)
lemma on_band {R:ℝ} (hp:p.RadialSupp R):On p (band 0 R):=
 fun _ hz ↦ band_zero.mpr (hp _ hz)
lemma bands_apart (R S:ℝ) {a b:ℝ} (h:a≠b):
  ∀ᶠ t in atTop,Disjoint (band (a*t) R) (band (b*t) S):=by
 have hab:0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr h)
 filter_upwards [eventually_gt_atTop ((R+S)/|a-b|),eventually_ge_atTop 0] with t ht ht'
 refine Set.disjoint_left.mpr fun x hx hy ↦ not_lt_of_ge ?_ ((div_lt_iff₀' hab).mp ht)
 have hxy:=abs_add_le (a*t-x) (x-b*t)
 rw [sub_add_sub_cancel,abs_sub_comm (a*t) x, ← sub_mul,abs_mul,abs_of_nonneg ht'] at hxy
 exact hxy.trans (add_le_add hx hy)
variable {ι κ:Type*}
def train [Fintype ι] (f:ι → Profile) (a:ι → ℝ) (t:ℝ):Profile:=
 ∑ i,shift (a i*t) (f i)
variable {f:ι → Profile} {g:κ → Profile} {a:ι → ℝ} {b:κ → ℝ}
lemma good_train [Fintype ι] (hf : ∀ i,Good F (f i)) (a:ι → ℝ) (t):
  Good F (train f a t):=Phase.sum fun i _ ↦ (hf i).shift _
lemma common_radius [Finite ι] (hf : ∀ i,Good F (f i)):
  ∃ R, ∀ i,(f i).RadialSupp R:=by
 choose r hr using fun i ↦ (hf i).compact
 obtain ⟨R,hR⟩:=(Set.finite_range r).bddAbove
 exact ⟨R,fun i ↦ RadialSupp.mono (hr i) (hR ⟨i,rfl⟩)⟩
lemma on_train [Fintype ι] {R:ℝ} (hf : ∀ i,(f i).RadialSupp R) (a:ι → ℝ) (t):
  On (train f a t) (⋃ i,band (a i*t) R):=by
 intro z hz
 rw [train,Profile.sum_apply] at hz
 obtain ⟨i,-,hi⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
 exact Set.mem_iUnion.mpr ⟨i,on_shift (hf i) _ z hi⟩
def err (F:Level) (P:Set Nat.Primes) (J:Set ℕ+) (p q:Profile):ℝ:=
 primePair F P J p q-p.cross q
variable {J:Set ℕ+}
section
variable (P J)
lemma err_comm (p q):err F P J p q=err F P J q p:=by
 rw [err,primePair_comm,cross_comm,err]
lemma err_shift (p q) (a:ℝ):
  err F P J (shift a p) (shift a q)=err F P J p q:=by
 rw [err,shift,shift,primePair_U,cross_U,err]
lemma err_smul (hp:Good F p) (hq:Good F q) (c:ℝ):
  err F P J (c•p) q=c*err F P J p q:=by
 rw [err,primePair_smul_left,
  hp.bv.cross_smul_left hq.bv,err,mul_sub]
lemma err_zero (hp:Good F p):err F P J 0 p=0:=by
 simpa only [zero_smul,zero_mul] using err_smul P J hp hp 0
lemma err_add (hp:Good F p) (hq:Good F q) (hr:Good F r):
  err F P J (p+q) r=err F P J p r+err F P J q r:=by
 rw [err,primePair_add_left F P J hp.compact hq.compact hr.compact,
  hp.bv.cross_add_left hq.bv hr.bv,err,err]
 ring
lemma err_sum (hf : ∀ i,Good F (f i)) (hp:Good F p) (s:Finset ι):
  err F P J (∑ i∈s,f i) p = ∑ i∈s,err F P J (f i) p:=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty,Finset.sum_empty,err_zero P J hp]
 | insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi,
    err_add P J (hf i) (Phase.sum fun j _ ↦ hf j) hp,ih]
end
variable (hP:Pᶜ.Finite) (hJ:{1,2}⊆J)
include hP hJ
lemma tendsto_err_shift (hp:Good F p) (hq:Good F q) (x y:ℝ):
  Tendsto (fun t ↦ err F P J (shift (x*t) p) (shift (y*t) q))
   atTop (𝓝 (if x=y then err F P J p q else 0)):=by
 split
 next h =>
  subst y
  simp only [err_shift]
  exact tendsto_const_nhds
 next h =>
  have ht:Tendsto (fun t ↦ (y-x)*t) atTop (cocompact ℝ):=by
   rcases lt_or_gt_of_ne h with h|h
   · exact (tendsto_id.const_mul_atTop (sub_pos.mpr h)).mono_right atTop_le_cocompact
   · exact (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr h)).mono_right atBot_le_cocompact
  apply ((hp.tendsto_primePair_sub_cross hq hP hJ).comp ht).congr'
  refine Eventually.of_forall fun t ↦ ?_
  change err F P J p (shift ((y-x)*t) q)=_
  rw [← err_shift P J p _ (x*t),shift_shift,sub_mul,add_sub_cancel]
variable [Fintype ι] [Fintype κ]
lemma tendsto_err_train_shift (hf : ∀ i,Good F (f i)) (hp:Good F p) (a:ι → ℝ) (x:ℝ):
  Tendsto (fun t ↦ err F P J (shift (x*t) p) (train f a t))
   atTop (𝓝 (∑ i,if x=a i then err F P J p (f i) else 0)):=by
 apply (tendsto_finsetSum _ fun i _ ↦ tendsto_err_shift hP hJ hp (hf i) x (a i)).congr'
 refine Eventually.of_forall fun t ↦ ?_
 dsimp only
 rw [err_comm,train,err_sum P J (fun i ↦ (hf i).shift _) (hp.shift _)]
 exact Finset.sum_congr rfl fun i _ ↦ err_comm ..
lemma tendsto_err_train (hf : ∀ i,Good F (f i)) (hg : ∀ j,Good F (g j))
  (a:ι → ℝ) (b:κ → ℝ):
  Tendsto (fun t ↦ err F P J (train f a t) (train g b t))
   atTop (𝓝 (∑ i, ∑ j,if a i=b j then err F P J (f i) (g j) else 0)):=by
 apply (tendsto_finsetSum _ fun i _ ↦ tendsto_err_train_shift hP hJ hg (hf i) b (a i)).congr'
 refine Eventually.of_forall fun t ↦ ?_
 exact (err_sum P J (fun i ↦ (hf i).shift _) (good_train hg b t) _).symm
lemma tendsto_err_train_cross (hf : ∀ i,Good F (f i)) (hg : ∀ j,Good F (g j))
  (hab : ∀ i j,a i≠b j):
  Tendsto (fun t ↦ err F P J (train f a t) (train g b t)) atTop (𝓝 0):=by
 simpa [hab] using tendsto_err_train hP hJ hf hg a b
lemma tendsto_err_train_self (hf : ∀ i,Good F (f i)) (ha:Function.Injective a):
  Tendsto (fun t ↦ err F P J (train f a t) (train f a t))
   atTop (𝓝 (∑ i,err F P J (f i) (f i))):=by
 classical
 simpa [ha.eq_iff] using tendsto_err_train hP hJ hf hf a a
end BSD.P2.Amplification
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
open Set
def bin (k:ℤ):Set ℝ:=Ico ((k:ℝ)/2) (((k:ℝ)+1)/2)
lemma mem_bin {x:ℝ} {k:ℤ}:x∈bin k ↔ ⌊2*x⌋ = k:=by
 rw [bin,mem_Ico,Int.floor_eq_iff]
 constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
def piece (p:Profile) (k:ℤ):Profile where
 toFun z:=if ⌊2*z.t⌋ = k then p z else 0
 level':=by
  obtain ⟨K,hK⟩:=p.level
  refine ⟨K,fun {x y} h ↦ ?_⟩
  dsimp only
  rw [hK h,show x.t=y.t from congrArg (fun z:K.Time => z.t) h]
 meas g:=Measurable.ite (by simp only [← mem_bin]; exact measurableSet_Ico)
  (p.meas g) measurable_const
 tail:=p.tail.mono (fun z ↦ by split <;> simp)
lemma piece_apply (p k z):
  piece p k z=if ⌊2*z.t⌋ = k then p z else 0:=rfl
lemma piece_ne {k:ℤ} {z:TimeAxis} (hz:piece p k z≠0):
  z.t∈bin k∧p z≠0:=by
 rw [mem_bin]
 rw [piece_apply] at hz
 split at hz
 · exact ⟨by assumption,hz⟩
 · exact False.elim (hz rfl)
lemma piece_smul (p k) (c:ℝ):piece (c•p) k=c•piece p k:=by
 apply Profile.ext; intro z
 simp [piece_apply]
lemma good_piece (hp:Good F p) (k):Good F (piece p k):=by
 refine ⟨?_,?_,?_,?_⟩
 · intro z
   rw [zero_apply,piece_apply]
   exact ite_nonneg (hp.nonneg z) le_rfl
 · obtain ⟨R,hR⟩:=hp.compact
   exact ⟨R,fun z hz ↦ hR z (piece_ne hz).2⟩
 · intro x y h
   have ht:x.t=y.t:=congrArg (fun z:F.Time ↦ z.t) h
   rw [piece_apply,piece_apply,ht,hp.level h]
 · intro g
   apply (((hp.bv g).mono (subset_univ (bin k))).indicator ordConnected_Ico).congr
   intro t _
   simp [indicator,mem_bin,bal,piece_apply]
def grid (R:ℝ):Finset ℤ:=Finset.Icc ⌊2*(-R)⌋ ⌊2*R⌋
variable {R:ℝ}
lemma mem_grid {x:ℝ} (h : |x| ≤ R) : ⌊2*x⌋ ∈ grid R:=
 Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr; exact (abs_le.mp h).1),
  Int.floor_mono (by gcongr; exact (abs_le.mp h).2)⟩
lemma piece_out (hp:p.RadialSupp R) {k} (hk:k∉grid R):
  piece p k=0:=by
 apply Profile.ext; intro z
 by_contra hz
 exact hk ((mem_bin.mp (piece_ne hz).1) ▸ mem_grid (hp z (piece_ne hz).2))
lemma sum_piece (hp:p.RadialSupp R):
  ∑ k:grid R,piece p k=p:=by
 rw [Finset.sum_coe_sort]
 apply Profile.ext; intro z
 simp only [Profile.sum_apply,piece_apply,Finset.sum_ite_eq]
 by_cases hz:p z=0
 · simp [hz]
 · exact ite_eq_left (mem_grid (hp z hz))
def charges (E:Profile → ℝ) (p:Profile):ℝ:=
 ∑' k,ξ E (piece p k)
def fare (F:Level) (A:Set Nat.Primes) (E:Profile → ℝ) (p:Profile):ℝ:=
 charges E p+err F A univ p p/2
namespace Bounds
variable (h:Bounds F P E) {A:Set Nat.Primes}
include h
private lemma val_zero:E 0=0:=by
 simpa using h.scale Phase.zero (le_refl 0)
lemma ξ_shift (hp:Good F p) (t:ℝ):ξ E (shift t p)=ξ E p:=by
 rw [ξ,shift,h.timeShift hp,mu_U,nu_U,mul_mul_mul_comm, ← Real.exp_add,
  neg_div,neg_add_cancel,Real.exp_zero,one_mul,ξ]
lemma charges_eq (hp:p.RadialSupp R):
  charges E p = ∑ k:grid R,ξ E (piece p k):=by
 rw [charges,Finset.sum_coe_sort (grid R) (fun k ↦ ξ E (piece p k))]
 refine tsum_eq_sum fun k hk ↦ ?_
 simp [piece_out hp hk,ξ,h.val_zero]
lemma charges_scale (hp:Good F p) {c:ℝ} (hc:0≤c):
  charges E (c•p)=c^2*charges E p:=by
 rw [charges,charges, ← tsum_mul_left]
 refine tsum_congr fun k ↦ ?_
 rw [piece_smul,ξ,h.scale (good_piece hp k) hc,mu_smul,nu_smul,ξ]
 ring
lemma fare_scale (A) (hp:Good F p) {c:ℝ} (hc:0≤c):
  fare F A E (c•p)=c^2*fare F A E p:=by
 rw [fare,h.charges_scale hp hc,err_smul A _ hp (hp.smul hc),
  err_comm,err_smul A _ hp hp,fare]
 ring
variable {ι:Type} [Fintype ι] {f:ι → Profile} {a:ι → ℝ}
lemma extra_shifts {s:Set ℝ} {t:ι → Set ℝ}
  (hp:Good F p) (hf : ∀ i,Good F (f i))
  (hs:On p s) (ht : ∀ i,On (shift (a i) (f i)) (t i))
  (hst : ∀ i,Disjoint s (t i))
  (htt:Pairwise (fun i j ↦ Disjoint (t i) (t j)))
  (hA:A⊆P) (hd : ∀ l∈A,DeckFree (Real.log l) s):
  let Y := ∑ i,shift (a i) (f i)
  E (p+Y)≤E p+primePair F A univ p Y+primePair F A univ Y Y/2 +
   ∑ i,charges E (f i):=by
 obtain ⟨R,hR⟩:=common_radius hf
 let M (u:ι×(grid R)):=shift (a u.1) (piece (f u.1) u.2)
 let r (u:ι×(grid R)):=t u.1∩{x | x-a u.1∈bin u.2}
 have hY : ∑ u,M u = ∑ i,shift (a i) (f i):=by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [M,shift, ← U_sum,sum_piece (hR i)]
 have hc : ∑ u,ξ E (M u) = ∑ i,charges E (f i):=by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h.charges_eq (hR i)]
  exact Finset.sum_congr rfl fun k _ ↦ h.ξ_shift (good_piece (hf i) k) _
 dsimp only
 rw [← hY, ← hc]
 refine h.extra (M:=M) (t:=r) hp
  (fun u ↦ (good_piece (hf _) _).shift _) hs ?_
  (fun u ↦ (hst u.1).mono_right inter_subset_left) ?_ ?_ hA hd
 · intro u z hz
   simp only [M,shift,U_apply] at hz
   obtain ⟨ht',hne⟩:=piece_ne (right_ne_zero_of_mul hz)
   refine ⟨ht _ z ?_,ht'⟩
   rw [shift,U_apply]
   exact mul_ne_zero (Real.exp_ne_zero _) hne
 · rintro ⟨i,k⟩ ⟨j,l⟩ hne
   refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
   by_cases hij:i=j
   · subst j
     have:k=l:=Subtype.ext ((mem_bin.mp hx.2).symm.trans (mem_bin.mp hy.2))
     subst l
     exact hne rfl
   · exact Set.disjoint_left.mp (htt hij) hx.1 hy.1
 · intro u
   refine ⟨((u.2:ℤ):ℝ)/2+a u.1,fun x hx ↦ ?_⟩
   have h':=hx.2
   simp only [Set.mem_ofPred_eq,bin,mem_Ico] at h'
   constructor <;> linarith
end Bounds
def times (p:Profile):Set ℝ:={x | ∃ z,p z≠0∧z.t=x}
lemma on_times (p:Profile):On p (times p):=fun z hz ↦ ⟨z,hz,rfl⟩
lemma times_zero:times 0 = ∅ := by ext; simp [times]
def long (P:Set Nat.Primes) (p:Profile):Set Nat.Primes:=
 P∩{l | Metric.diam (times p)<Real.log l}
lemma long_zero (P):long P 0=P:=by
 rw [long,times_zero,Metric.diam_empty,inter_eq_self_of_subset_left]
 intro l _
 exact Real.log_pos (by exact_mod_cast l.2.one_lt)
lemma cofinite_long (hP:Pᶜ.Finite) (p):(long P p)ᶜ.Finite:=by
 rw [long,compl_inter]
 refine hP.union ?_
 obtain ⟨n,hn⟩:=exists_nat_gt (Real.exp (Metric.diam (times p)))
 refine ((finite_Iic n).preimage (f:=fun l:Nat.Primes ↦ (l:ℕ))
  Subtype.val_injective.injOn).subset fun l hl ↦ ?_
 have:=((Real.log_le_iff_le_exp (by exact_mod_cast l.2.pos)).mp
  (not_lt.mp hl)).trans hn.le
 change (l:ℕ)≤n
 exact_mod_cast this
lemma deckFree_of_diam (hp:p.Compact) (l:Nat.Primes) (hl:l∈long P p):
  DeckFree (Real.log l) (times p):=by
 have hd:0<Real.log l:=Real.log_pos (by exact_mod_cast l.2.one_lt)
 have hb:Bornology.IsBounded (times p):=by
  obtain ⟨R,hR⟩:=hp
  apply (isCompact_Icc (a := -R) (b:=R)).isBounded.subset
  rintro x ⟨z,hz,rfl⟩
  exact abs_le.mp (hR z hz)
 intro x hx y hy n hn
 have hxy:=(Metric.dist_le_diam_of_mem hb hx hy).trans_lt hl.2
 rw [Real.dist_eq,hn,abs_mul,abs_of_pos hd] at hxy
 have : |(n:ℝ)| < 1:=(mul_lt_mul_iff_left₀ hd).mp (by rw [one_mul]; exact hxy)
 have : |n| < 1:=by exact_mod_cast this
 rw [abs_lt] at this
 have:n=0:=by omega
 subst n
 simpa [sub_eq_zero] using hn
def D (E:Profile → ℝ) (p:Profile):ℝ:=
 E p-p.energy
namespace Bounds
variable (h:Bounds F P E)
include h
lemma D_zero:D E 0=0:=by rw [D,h.val_zero,energy_zero,sub_self]
lemma D_scale (hp:Good F p) {c:ℝ} (hc:0≤c):D E (c•p)=c^2*D E p:=by
 rw [D,h.scale hp hc,energy_smul,D,mul_sub]
variable {ι:Type} [Fintype ι] {f:ι → Profile} {a:ι → ℝ}
lemma D_add_train (hp:Good F p) (hf : ∀ i,Good F (f i)) (ha:Function.Injective a)
  (hne:p=0 ∨ ∀ i,0≠a i)
  {C:ℝ} (hC:D E p + ∑ i,fare F (long P p) E (f i)<C):
  ∀ᶠ t in atTop,D E (p+train f a t)<C:=by
 let A:=long P p
 let d:=err F A univ
 have hA:Aᶜ.Finite:=cofinite_long h.cofinite p
 have hx:Tendsto (fun t ↦ d p (train f a t)) atTop (𝓝 0):=by
  have he (i):(if 0=a i then d p (f i) else 0)=0:=by
   split
   next hi =>
    have hp0:p=0:=hne.resolve_right (fun hn ↦ hn i hi)
    subst p
    exact err_zero _ _ (hf i)
   next => rfl
  have:=tendsto_err_train_shift hA (subset_univ _) hf hp a 0
  rw [Finset.sum_eq_zero (fun i _ ↦ he i)] at this
  simpa only [zero_mul,zero_shift] using this
 have hy:=tendsto_err_train_self hA (subset_univ _) hf ha
 have hlt : ∀ᶠ t in atTop,
   D E p+d p (train f a t)+((∑ i,charges E (f i))+d (train f a t) (train f a t)/2)<C:=by
  apply ((hx.const_add _).add ((hy.div_const 2).const_add _)).eventually_lt_const
  simpa only [fare,Finset.sum_add_distrib, ← Finset.sum_div,add_zero] using hC
 obtain ⟨R,hR⟩:=common_radius hf
 have hp' : ∀ᶠ t in atTop, ∀ i,Disjoint (times p) (band (a i*t) R):=by
  refine eventually_all.mpr fun i ↦ ?_
  rcases hne with h0|h0
  · simp [h0,times_zero]
  obtain ⟨S,hS⟩:=hp.compact
  filter_upwards [bands_apart S R (h0 i)] with t ht
  rw [zero_mul] at ht
  apply ht.mono_left
  rintro _ ⟨z,hz,rfl⟩
  exact on_band hS z hz
 have hf' : ∀ᶠ t in atTop, ∀ i j,i≠j → Disjoint (band (a i*t) R) (band (a j*t) R):=
  eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
   eventually_all.mpr fun hij ↦ bands_apart _ _ (ha.ne hij)
 filter_upwards [hlt,hp',hf'] with t ht hpt hft
 apply lt_of_le_of_lt _ ht
 rw [D,D,energy_add]
 simp only [d,err,cross_self]
 have hbound:=h.extra_shifts hp hf (on_times p) (fun i ↦ on_shift (hR i) (a i*t)) hpt
  (fun {_ _} ↦ hft _ _) (show A⊆P from inter_subset_left) (deckFree_of_diam hp.compact)
 change E (p+train f a t)≤E p+primePair F A univ p (train f a t) +
  primePair F A univ (train f a t) (train f a t)/2+_ at hbound
 linarith only [hbound]
lemma D_train (hf : ∀ i,Good F (f i)) (ha:Function.Injective a)
  {C:ℝ} (hC : ∑ i,fare F P E (f i)<C):
  ∀ᶠ t in atTop,D E (train f a t)<C:=by
 simpa only [zero_add] using h.D_add_train Phase.zero hf ha (.inl rfl)
  (by rwa [long_zero,h.D_zero,zero_add])
end Bounds
end BSD.P2.Amplification
end CurveBSD
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
open Common P1
open scoped Matrix.Norms.Frobenius
variable {ι:Type*} [Fintype ι]
def wave (F:Level) (f:ι → Profile) (r:Irr F.G) (y:ℝ) (z:ι → Circle):ℝ:=
 mult r y * ‖∑ i,(z i:ℂ)•(f i).fourier F r y‖ ^ 2
lemma continuous_wave (F:Level) (f:ι → Profile) (r:Irr F.G) (y:ℝ):
  Continuous (wave F f r y):=by unfold wave; fun_prop
variable {f:ι → Profile}
lemma wave_bound (hf : ∀ i,Good F (f i)) (r:Irr F.G):
  ∃ u,Summable u ∧ ∀ y z, ‖wave F f r y z‖ ≤ u y:=by
 refine ⟨_,(summable_sum (s:=Finset.univ)
  (fun i _ ↦ (hf i).bv.fourier_summable F r)).mul_left (Fintype.card ι:ℝ), ?_⟩
 intro y z
 rw [wave,Real.norm_of_nonneg (by positivity), ← Finset.mul_sum,
  mul_left_comm (Fintype.card ι:ℝ)]
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 refine (pow_le_pow_left₀ (by positivity) (norm_sum_le _ _) 2).trans ?_
 simp only [norm_smul,Circle.norm_coe,one_mul]
 simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ 1)
  (fun i ↦ ‖(f i).fourier F r y‖)
lemma energy_train (hf : ∀ i,Good F (f i)) (a:ι → ℝ) (t):
  (train f a t).energy =
   (∑ r:Irr F.G, ∑' y,wave F f r y (fun i ↦ Circle.exp ((y*a i)*t)))/2:=by
 rw [(good_train hf a t).level.energy_eq]
 simp [wave,train,fourier_sum,shift,fun i ↦ (hf i).level.fourier_U,
  Circle.coe_exp,mul_comm _ Complex.I,mul_assoc]
def phases (t y:ℝ):Circle:=Circle.exp (y*t)
def returns:Filter ℝ:=atTop⊓comap phases (𝓝 1)
lemma returns_le:returns≤atTop:=inf_le_left
instance:returns.NeBot:=by
 obtain ⟨z,-,hz⟩:=isCompact_univ (f:=map phases atTop) (by simp)
 change MapClusterPt z atTop phases at hz
 apply inf_neBot_iff.mpr
 rintro s hs u ⟨v,hv,hvu⟩
 have hv':{p | p.1/p.2∈v}∈𝓝 (z,z):=by
  have hd:ContinuousAt (fun p ↦ p.1/p.2) (z,z):=(continuous_fst.div' continuous_snd).continuousAt
  exact hd.preimage_mem_nhds (by simpa)
 obtain ⟨A,hA,B,hB,h⟩:=mem_nhds_prod_iff.mp hv'
 obtain ⟨r,hr⟩:=(hz.frequently (eventually_mem_set.mpr hB)).exists
 obtain ⟨c,hc⟩:=mem_atTop_sets.mp hs
 obtain ⟨t,ht,htc⟩:=((hz.frequently (eventually_mem_set.mpr hA)).and_eventually
  (eventually_ge_atTop (c+r))).exists
 refine ⟨t-r,hc _ (le_sub_iff_add_le.mpr htc),hvu ?_⟩
 change phases (t-r)∈v
 rw [show phases (t-r)=phases t/phases r by
  funext; simp [phases,mul_sub,Circle.exp_sub]]
 exact @h (phases t,phases r) ⟨ht,hr⟩
lemma energy_returns (hf : ∀ i,Good F (f i)) (a:ι → ℝ):
  Tendsto (fun t ↦ (train f a t).energy) returns (𝓝 (∑ i,f i).energy):=by
 have ht:Tendsto phases returns (𝓝 1):=
  map_le_iff_le_comap.mpr inf_le_right
 rw [show ∑ i,f i=train f a 0 by simp [train,zero_shift]]
 simp only [energy_train hf]
 refine (tendsto_finsetSum _ (fun r _ ↦ ?_)).div_const 2
 obtain ⟨u,hu,hw⟩:=wave_bound hf r
 have hc:Continuous (fun z:ℝ → Circle ↦ ∑' y,wave F f r y (fun i ↦ z (y*a i))):=
  continuous_tsum (fun y ↦ (continuous_wave ..).comp
   (continuous_pi fun _ ↦ continuous_apply _)) hu (fun y _ ↦ hw y _)
 simpa [Function.comp_def,phases] using (hc.tendsto _).comp ht
lemma energy_returns_add (hp:Good F p) (hf : ∀ i,Good F (f i)) (a:ι → ℝ):
  Tendsto (fun t ↦ (p+train f a t).energy) returns (𝓝 (p + ∑ i,f i).energy):=by
 have hg : ∀ i:Option ι,Good F (i.elim p f)
  | none => hp
  | some i => hf i
 simpa [train,Fintype.sum_option,zero_shift] using energy_returns hg (fun i ↦ i.elim 0 a)
namespace Bounds
variable (h:Bounds F P E)
include h
lemma copied (hp:Good F p) {κ:Type} [Fintype κ] {g:κ → Profile} {a:κ → ℝ}
  (hg : ∀ i,Good F (g i)) (ha:Function.Injective a) (hne : ∀ i,0≠a i):
  -(p + ∑ i,g i).energy≤D E p + ∑ i,fare F (long P p) E (g i):=by
 by_contra! hh
 obtain ⟨c,hc,hc'⟩:=exists_between hh
 obtain ⟨t,ht,ht'⟩:=(((energy_returns_add hp hg a).neg).eventually_const_lt hc' |>.and
  ((h.D_add_train hp hg ha (.inr hne) hc).filter_mono returns_le)).exists
 dsimp only [D] at ht'
 linarith [h.nonneg (hp.add (good_train hg a t))]
lemma dual (hp:Good F p) (hq:Good F q):
  -(p+q).energy≤D E p:=by
 rw [← add_zero (D E p)]
 refine ge_of_tendsto ((tendsto_const_div_atTop_nhds_zero_nat
  (fare F (long P p) E q)).const_add (D E p)) ?_
 filter_upwards [eventually_gt_atTop 0] with n hn
 let a:Fin n → ℝ:=fun i ↦ i.val+1
 have ha:StrictMono a:=by intro i j hij; unfold a; gcongr; exact hij
 have hne : ∀ i,0≠a i:=by intro i; unfold a; exact ne_of_lt (by positivity)
 have hn':0<(n:ℝ):=by positivity
 have hc:0≤(n:ℝ)⁻¹:=by positivity
 have:=h.copied hp (fun _ ↦ hq.smul hc) ha.injective hne
 rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hn'.ne',one_smul,
  nsmul_eq_mul,h.fare_scale _ hq hc] at this
 exact this.trans_eq (by congr 1; field_simp)
lemma D_nonneg (hp:Good F p):0≤D E p:=by
 by_contra! hn
 obtain ⟨q,hq,hpq⟩:=cheap_complement hp (half_pos (neg_pos.mpr hn))
 linarith [h.dual hp hq]
lemma D_center {s t u:Set ℝ} (hp:Good F p) (hq:Good F q) (hr:Good F r)
  (hs:On p s) (ht:On q t) (hu:On r u)
  (hst:Disjoint s t) (hsu:Disjoint s u) (htu:Disjoint t u)
  (hf : ∀ d,Relevant d t u → DeckFree d (s∪t)∧DeckFree d (s∪u)):
  D E p≤D E (p+q)+D E (p+r)+err F P {1,2} q r:=by
 have hn:=h.D_nonneg ((hp.add hq).add hr)
 unfold D at hn
 unfold D err
 rw [energy_add,hp.bv.cross_add_left hq.bv hr.bv] at hn
 rw [energy_add p r]
 linarith [h.mixed hp hq hr hs ht hu hst hsu htu (fun _ _ ↦ hf _)]
end Bounds
end BSD.P2.Amplification
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
open Set
variable {S T:Submodule ℚ ℝ}
lemma band_sub {x y a b t R R':ℝ} (hx:x∈band (a*t) R)
  (hy:y∈band (b*t) R'):x-y∈band ((a-b)*t) (R+R'):=by
 rw [band,Set.mem_ofPred_eq,sub_mul,sub_sub_sub_comm]
 exact (abs_sub ..).trans (add_le_add hx hy)
lemma band_small (a R:ℝ) {u:Set ℝ} (hu:u∈𝓝 a):
  ∀ᶠ t in atTop, ∀ x∈band (a*t) R,x/t∈u:=by
 obtain ⟨ε,hε,h⟩:=Metric.mem_nhds_iff.mp hu
 filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (R/ε)] with t ht ht' x hx
 apply h
 rw [Metric.mem_ball,Real.dist_eq,div_sub' ht.ne',mul_comm t,abs_div,abs_of_pos ht]
 exact (div_lt_iff₀ ht).mpr (hx.trans_lt ((div_lt_iff₀' hε).mp ht'))
lemma no_resonance {a b:ℝ} (ha:a∉S) (hb:b∈S) (R R':ℝ)
  (k:ℚ) (hk:0<k):
  ∀ᶠ t in atTop, ∀ x∈band (a*t) R, ∀ y∈band (b*t) R',
   ∀ d, |x| = k*d → ∀ n:ℤ,y=n*d → y=0:=by
 have hane:a≠0:=by rintro rfl; exact ha (S.zero_mem)
 let Z:Set ℝ:=Int.cast '' {n | n≠0}
 have hZ:IsClosed Z:=Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)
 have ht:k*b/|a| ∉ Z:=by
  rintro ⟨n,hn,he⟩
  have hn':(n:ℚ)≠0:=by exact_mod_cast (show n≠0 from hn)
  have : |a| ∈ S:=by
   rw [← S.smul_mem_iff hn',Rat.smul_def,Rat.cast_intCast,
    (eq_div_iff (abs_ne_zero.mpr hane)).mp he, ← Rat.smul_def]
   exact S.smul_mem k hb
  rcases abs_choice a with h|h
  · exact ha (h ▸ this)
  · exact ha (S.neg_mem_iff.mp (h ▸ this))
 have hc:ContinuousAt (fun z ↦ (k:ℝ)*z.2/|z.1|) (a,b):=by
  fun_prop (disch:=exact abs_ne_zero.mpr hane)
 obtain ⟨u,hu,v,hv,h⟩:=mem_nhds_prod_iff.mp (hc.preimage_mem_nhds
  (hZ.isOpen_compl.mem_nhds ht))
 filter_upwards [band_small _ R hu,band_small _ R' hv,eventually_gt_atTop 0]
  with t hx' hy' ht' x hx y hy d hd n hn
 by_contra hy0
 have hd':d≠0:=by rintro rfl; exact hy0 (by rw [hn,mul_zero])
 have hn':n≠0:=by rintro rfl; exact hy0 (by rw [hn,Int.cast_zero,zero_mul])
 have hk':(k:ℝ)≠0:=by positivity
 refine @h (x/t,y/t) ⟨hx' x hx,hy' y hy⟩ ⟨n,hn',?_⟩
 dsimp only
 rw [hn,abs_div,abs_of_pos ht',hd]
 field_simp
variable {ι κ:Type*}
def lanes (a:ι → ℝ) (R t:ℝ) := ⋃ i,band (a i*t) R
lemma insert_band (a:ι → ℝ) (R t:ℝ):
  band 0 R∪lanes a R t=lanes (fun i:Option ι ↦ i.elim 0 a) R t:=by
 ext
 simp [lanes,Option.exists]
variable {a:ι → ℝ} {b:κ → ℝ}
lemma deck [Finite ι] [Finite κ] (ha : ∀ i,a i∈S) (hb : ∀ j,b j∉S) (R:ℝ):
  ∀ᶠ t in atTop, ∀ d,Relevant d (lanes a R t) (lanes b R t) →
   DeckFree d (band 0 R∪lanes a R t):=by
 let v:Option ι → ℝ:=fun i ↦ i.elim 0 a
 have hv : ∀ i,v i∈S
  | none => S.zero_mem
  | some i => ha i
 have hab i j:a i-b j∉S:=fun h ↦ hb j (by simpa using S.sub_mem (ha i) h)
 have h (k:ℚ) (hk:0<k):=
  eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
   eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦
    no_resonance (hab i j) (S.sub_mem (hv p) (hv q)) (R+R) (R+R) k hk
 filter_upwards [h 1 zero_lt_one,h 2 (by norm_num)] with t h₁ h₂ d hd
 rw [insert_band]
 obtain ⟨x,hx,y,hy,he⟩:=hd
 intro z hz w hw n hn
 obtain ⟨i,hi⟩:=mem_iUnion.mp hx
 obtain ⟨j,hj⟩:=mem_iUnion.mp hy
 obtain ⟨p,hp⟩:=mem_iUnion.mp hz
 obtain ⟨q,hq⟩:=mem_iUnion.mp hw
 rw [← sub_eq_zero]
 rcases he with h|h
 · exact h₁ i j p q _ (band_sub hi hj) _ (band_sub hp hq) d (by simpa) n hn
 · exact h₂ i j p q _ (band_sub hi hj) _ (band_sub hp hq) d (by simpa) n hn
lemma relevant_swap {s t d} (h:Relevant d s t):Relevant d t s:=by
 obtain ⟨x,hx,y,hy,h⟩:=h
 exact ⟨y,hy,x,hx,by rwa [abs_sub_comm]⟩
lemma lanes_apart [Finite ι] [Finite κ] (hab : ∀ i j,a i≠b j) (R:ℝ):
  ∀ᶠ t in atTop,Disjoint (lanes a R t) (lanes b R t):=by
 simp only [lanes,disjoint_iUnion_left,disjoint_iUnion_right,eventually_all]
 exact fun j i ↦ bands_apart _ _ (hab i j)
lemma lanes_away [Finite ι] (ha : ∀ i,a i≠0) (R:ℝ):
  ∀ᶠ t in atTop,Disjoint (band 0 R) (lanes a R t):=by
 simp only [lanes,disjoint_iUnion_right,eventually_all]
 intro i
 simpa using bands_apart R R (Ne.symm (ha i))
variable [Fintype ι] [Fintype κ] {f:ι → Profile} {g:κ → Profile}
lemma Bounds.isolate (h:Bounds F P E)
  (hp:Good F p) (hf : ∀ i,Good F (f i)) (hg : ∀ j,Good F (g j))
  (hst:Disjoint S T)
  (ha : ∀ i,a i∈S∧a i≠0) (hb : ∀ j,b j∈T∧b j≠0)
  {C:ℝ} (hC : ∃ᶠ t in atTop,E (p+train f a t)+E (p+train g b t)≤C):
  D E p≤C:=by
 obtain ⟨X,hX⟩:=hp.compact
 obtain ⟨Y,hY⟩:=common_radius hf
 obtain ⟨Z,hZ⟩:=common_radius hg
 let R:=max X (max Y Z)
 have hs:On p (band 0 R):=on_band (RadialSupp.mono hX (le_max_left ..))
 have hu (t):On (train f a t) (lanes a R t):=on_train
  (fun i ↦ RadialSupp.mono (hY i) ((le_max_left ..).trans (le_max_right ..))) _ _
 have hv (t):On (train g b t) (lanes b R t):=on_train
  (fun j ↦ RadialSupp.mono (hZ j) ((le_max_right ..).trans (le_max_right ..))) _ _
 have ha' i:a i∉T:=fun hi ↦ (ha i).2
  (Submodule.disjoint_def.mp hst _ (ha i).1 hi)
 have hb' j:b j∉S:=fun hj ↦ (hb j).2
  (Submodule.disjoint_def.mp hst _ hj (hb j).1)
 have hab i j:a i≠b j:=fun he ↦ hb' j (he ▸ (ha i).1)
 have hm : ∀ᶠ t in atTop,
   D E p≤E (p+train f a t)+E (p+train g b t) +
    err F P {1,2} (train f a t) (train g b t):=by
  filter_upwards [deck (fun i ↦ (ha i).1) hb' R,deck (fun j ↦ (hb j).1) ha' R,
   lanes_apart hab R,lanes_away (fun i ↦ (ha i).2) R,lanes_away (fun j ↦ (hb j).2) R]
   with t hA hB huv hsu hsv
  have hc:=h.D_center hp (good_train hf _ t) (good_train hg _ t) hs (hu t) (hv t)
   hsu hsv huv (fun d hd ↦ ⟨hA d hd,hB d (relevant_swap hd)⟩)
  have hD (q):D E q≤E q:=sub_le_self _ q.energy_nonneg
  exact hc.trans (by gcongr <;> exact hD _)
 rw [← add_zero C]
 apply ge_of_tendsto_of_frequently ((tendsto_err_train_cross h.cofinite
  Subset.rfl hf hg hab).const_add C)
 exact (hC.and_eventually hm).mono fun _ ht ↦ ht.2.trans (by gcongr; exact ht.1)
end BSD.P2.Amplification
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
open P1 Common
open scoped Matrix.Norms.Frobenius
def av (f:ℝ → ℝ) (b:ℝ):ℝ:=(∫ t in b..2*b,f t)/b
structure HasAv (f:ℝ → ℝ) (c:ℝ):Prop where
 cont:Continuous f
 tendsto:Tendsto (av f) atTop (𝓝 c)
namespace HasAv
variable {ι:Type*}
variable {f g:ℝ → ℝ} {c:ℝ}
lemma sum {f:ι → ℝ → ℝ} {m:ι → ℝ} (s:Finset ι) (h : ∀ i,HasAv (f i) (m i)):
  HasAv (fun t ↦ ∑ i∈s,f i t) (∑ i∈s,m i):=by
 refine ⟨continuous_finsetSum _ (fun i _ ↦ (h i).cont), ?_⟩
 apply (tendsto_finsetSum s (fun i _ ↦ (h i).tendsto)).congr'
 refine Eventually.of_forall fun b ↦ ?_
 unfold av
 rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (h i).cont.intervalIntegrable ..),
  Finset.sum_div]
lemma cmul (h:HasAv f c) (d:ℝ):HasAv (fun t ↦ d*f t) (d*c):=by
 refine ⟨continuous_const.mul h.cont,(h.tendsto.const_mul d).congr' ?_⟩
 refine Eventually.of_forall fun b ↦ ?_
 simp [av,intervalIntegral.integral_const_mul,mul_div_assoc]
lemma zero:HasAv (fun _ ↦ 0) 0:=by
 refine ⟨continuous_const, ?_⟩
 unfold av
 simp
lemma frequently_lt (h:HasAv f c) {d} (hd:c<d):
  ∃ᶠ t in atTop,f t<d:=by
 intro hh
 obtain ⟨B,hB⟩:=eventually_atTop.mp hh
 obtain ⟨b,hb,ha,hab⟩:=((eventually_gt_atTop 0).and
  ((h.tendsto.eventually_lt_const hd).and (eventually_ge_atTop B))).exists
 have hi:=intervalIntegral.integral_mono_on (show b≤2*b by linarith)
  intervalIntegrable_const (h.cont.intervalIntegrable _ _ (μ:=MeasureTheory.volume))
  (fun t ht ↦ le_of_not_gt (hB t (hab.trans ht.1)))
 rw [intervalIntegral.integral_const,smul_eq_mul] at hi
 linarith [(div_lt_iff₀ hb).mp ha]
lemma dist_av {ε b:ℝ} (hf:Continuous f) (hg:Continuous g)
  (he : ∀ t,dist (f t) (g t)≤ε) (hb:0<b):
  dist (av f b) (av g b)≤ε:=by
 simp only [dist_eq_norm_sub] at he ⊢
 rw [av,av, ← sub_div, ← intervalIntegral.integral_sub
  (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
  norm_div,Real.norm_of_nonneg hb.le,div_le_iff₀ hb]
 simpa [two_mul,abs_of_pos hb] using intervalIntegral.norm_integral_le_of_norm_le_const
  (a:=b) (b:=2*b) (fun t _ ↦ he t)
lemma tsum {f:ι → ℝ → ℝ} {m u:ι → ℝ} (h : ∀ i,HasAv (f i) (m i))
  (hm:Summable m) (hu:Summable u) (hfu : ∀ i t, ‖f i t‖ ≤ u i):
  HasAv (fun t ↦ ∑' i,f i t) (∑' i,m i):=by
 have hc:=continuous_tsum (fun i ↦ (h i).cont) hu hfu
 refine ⟨hc,Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
 have h3:0<ε/3:=by positivity
 obtain ⟨s,hs,hs'⟩:=((Metric.tendstoUniformly_iff.mp
  (tendstoUniformly_tsum hu hfu) _ h3).and
   (Metric.tendsto_nhds.mp hm.hasSum _ h3)).exists
 filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp (sum s h).tendsto _ h3]
  with b hb ht
 have ha:=dist_av hc (sum s h).cont (fun t ↦ (hs t).le) hb
 refine (dist_triangle4 _ _ _ _).trans_lt
  ((add_lt_add (add_lt_add_of_le_of_lt ha ht) hs').trans_eq ?_)
 ring
open scoped ComplexConjugate
open Complex (I)
lemma exp_tendsto (w:ℝ):
  Tendsto (fun b:ℝ ↦ b⁻¹ • ∫ t:ℝ in b..2*b,Complex.exp (I*w*t))
   atTop (𝓝 (if w=0 then 1 else 0)):=by
 let g (t:ℝ):=Complex.exp (I*w*t)
 have hc:Continuous g:=by unfold g; fun_prop
 have h:=tendsto_avg_exp w
 have ht:Tendsto (fun b:ℝ ↦ 2*b) atTop atTop:=
  tendsto_id.const_mul_atTop (by norm_num)
 have hd:=((h.comp ht).const_smul (2:ℝ)).sub h
 rw [two_smul ℝ,add_sub_cancel_right] at hd
 apply hd.congr'
 refine Eventually.of_forall fun b ↦ ?_
 dsimp only [Function.comp_apply]
 rw [smul_smul,mul_inv,mul_inv_cancel_left₀ (by norm_num), ← smul_sub,
  ← intervalIntegral.integral_add_adjacent_intervals
   (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b (2*b)), add_sub_cancel_left]

lemma exp (w:ℝ) (c:ℂ):
  HasAv (fun t ↦ (Complex.exp (I*w*t)*c).re) (if w=0 then c.re else 0):=by
 refine ⟨by fun_prop, ?_⟩
 let L:=Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip c)
 rw [show (if w=0 then c.re else 0)=L (if w=0 then 1 else 0) by
  split <;> simp [L]]
 apply ((L.continuous.tendsto _).comp (exp_tendsto w)).congr'
 refine Eventually.of_forall fun b ↦ ?_
 have hc:Continuous (fun t:ℝ ↦ Complex.exp (I*w*t)):=by fun_prop
 rw [Function.comp_apply,map_smul, ← L.intervalIntegral_comp_comm
  (hc.intervalIntegrable b (2*b)),smul_eq_mul, ← div_eq_inv_mul]
 rfl
variable [Fintype ι] {w:ι → ℝ}
lemma sq (hw:Function.Injective w) (z:ι → ℂ):
  HasAv (fun t ↦ ‖∑ i,(Circle.exp (w i*t):ℂ)*z i‖^2) (∑ i, ‖z i‖^2):=by
 classical
 have hs (x:ℂ) : ‖x‖^2=(x*conj x).re:=by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
 convert sum Finset.univ (fun i ↦ sum Finset.univ (fun j ↦
  exp (w i-w j) (z i*conj (z j)))) using 1
 · ext t
   rw [hs,map_sum,Finset.sum_mul,Complex.re_sum]
   refine Finset.sum_congr rfl fun i _ ↦ ?_
   rw [Finset.mul_sum,Complex.re_sum]
   refine Finset.sum_congr rfl fun j _ ↦ ?_
   rw [Circle.coe_exp,Circle.coe_exp,map_mul, ← Complex.exp_conj,mul_mul_mul_comm,
    ← Complex.exp_add]
   push_cast
   simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
   ring_nf
 · simp [sub_eq_zero,hw.eq_iff,hs]
lemma frobenius {m n:Type*} [Fintype m] [Fintype n] (hw:Function.Injective w)
  (z:ι → Matrix m n ℂ):
  HasAv (fun t ↦ ‖∑ i,(Circle.exp (w i*t):ℂ)•z i‖^2) (∑ i, ‖z i‖^2):=by
 have hs (x:Matrix m n ℂ) : ‖x‖^2 = ∑ i, ∑ j, ‖x i j‖^2:=by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  norm_cast
 simp only [hs,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
 rw [Finset.sum_comm]
 refine sum _ (fun i ↦ ?_)
 rw [Finset.sum_comm]
 exact sum _ (fun j ↦ sq hw _)
end HasAv
variable {ι:Type*} [Fintype ι]
def Centered (F:Level) (f:ι → Profile):Prop:=
 ∀ r:Irr F.G,mult r 0≠0 → ∑ i,(f i).fourier F r 0=0
variable {f:ι → Profile} {a:ι → ℝ}
lemma av_wave (hz:Centered F f) (ha:Function.Injective a)
  (r:Irr F.G) (y:ℝ):
  HasAv (fun t ↦ wave F f r y (fun i ↦ Circle.exp (y*a i*t)))
   (if y=0 then 0 else ∑ i,(mult r y:ℝ) * ‖(f i).fourier F r y‖^2):=by
 unfold wave
 split
 next h =>
  subst y
  by_cases hm:mult r 0=0
  · simpa [hm] using HasAv.zero
  · simpa [hz r hm] using HasAv.zero
 next h =>
  rw [← Finset.mul_sum]
  have hy:Function.Injective (fun i ↦ y*a i):=
   fun _ _ he ↦ ha (mul_left_cancel₀ h he)
  exact (HasAv.frobenius hy _).cmul _
lemma av_energy (hf : ∀ i,Good F (f i)) (hz:Centered F f) (ha:Function.Injective a):
  ∃ c ≤ ∑ i,(f i).energy,HasAv (fun t ↦ (train f a t).energy) c:=by
 let d (r:Irr F.G) (y:ℝ) (i:ι):=(mult r y:ℝ) * ‖(f i).fourier F r y‖^2
 let m (r:Irr F.G) (y:ℝ):=if y=0 then 0 else ∑ i,d r y i
 have hd r i:Summable (fun y ↦ d r y i):=(hf i).bv.fourier_summable _ _
 have hds r:Summable (fun y ↦ ∑ i,d r y i):=summable_sum fun i _ ↦ hd r i
 have hm r y : 0 ≤ m r y ∧ m r y ≤ ∑ i, d r y i := by
  have:0 ≤ ∑ i,d r y i:=by unfold d; positivity
  unfold m; split <;> simp [this]
 have hms r:Summable (m r):=
  (hds r).of_nonneg_of_le (fun y ↦ (hm r y).1) (fun y ↦ (hm r y).2)
 refine ⟨(∑ r, ∑' y,m r y)/2, ?_, ?_⟩
 · simp only [fun i ↦ (hf i).level.energy_eq, ← Finset.sum_div]
   rw [Finset.sum_comm]
   refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) (by norm_num)
   exact ((hms r).tsum_le_tsum (fun y ↦ (hm r y).2) (hds r)).trans_eq
    (Summable.tsum_finsetSum fun i _ ↦ hd r i)
 · simp only [energy_train hf,div_eq_inv_mul]
   refine HasAv.cmul (HasAv.sum _ fun r ↦ ?_) _
   obtain ⟨u,hu,h⟩:=wave_bound hf r
   exact HasAv.tsum (av_wave hz ha r) (hms r) hu (fun y _ ↦ h y _)
open scoped Classical in
def key (F:Level) (g:F.G):TimeAxis:=
 ⟨0,if g=1 then 1 else (F.surjective_res g).choose⟩
lemma key_g (g:F.G):F.res (key F g).g=g:=by
 unfold key
 dsimp only
 split
 next h => rw [map_one,h]
 exact (F.surjective_res g).choose_spec
def color (F:Level) (p:Profile) (g:F.G):Profile:=
 p.U (key F g)
lemma color_one (F:Level) (p:Profile):color F p 1=p:=by
 rw [color,key,ite_eq_left rfl]
 exact U_one _
lemma good_color (hp:Good F p) (g:F.G):Good F (color F p g):=
 hp.U _
lemma centered_color (hp:Good F p):Centered F (color F p):=by
 intro r hr
 have hne:r≠1:=by rintro rfl; exact hr mult_one_zero
 have he:(∑ g,r.matrix g⁻¹)=0:=by
  simpa [Irr.fourier_apply,Nat.card_eq_fintype_card] using finiteFourier_constant_zero hne 1
 simp [color,hp.level.fourier_U,key_g, ← Finset.sum_mul,he]
lemma centered_repeat (hp:Good F p):
  Centered F (fun i:ι×F.G ↦ color F p i.2):=by
 intro r hr
 simp [Fintype.sum_prod_type,centered_color hp r hr]
lemma Bounds.budget (h:Bounds F P E) (u:ι → Profile) (hu : ∀ i,Good F (u i)):
  ∃ C>(0:ℝ), ∀ (κ:Type) [Fintype κ] [Nonempty κ] (b:ι → κ×F.G → ℝ),
   (∀ i,Function.Injective (b i)) → ∃ᶠ t in atTop, ∀ i,
    E (train (fun j ↦ color F (u i) j.2) (b i) t)≤Fintype.card κ*C:=by
 let B := ∑ i, ∑ g,(color F (u i) g).energy
 have hB:0≤B:=Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ energy_nonneg _
 obtain ⟨d,hd⟩:=(Set.finite_range (fun i ↦ ∑ g,fare F P E (color F (u i) g))).bddAbove
 refine ⟨(B+1)+(|d|+1),by positivity,fun κ _ _ b hb ↦ ?_⟩
 let n:ℝ:=Fintype.card κ
 let v (i) (j:κ×F.G):=color F (u i) j.2
 let Y (i):=train (v i) (b i)
 have hn:0<n:=by unfold n; positivity
 have hv (i j):Good F (v i j):=good_color (hu _) _
 choose c hc ha using fun i ↦ av_energy (hv i) (centered_repeat (hu i)) (hb i)
 have hq : ∃ᶠ t in atTop, ∑ i,(Y i t).energy<n*(B+1):=by
  apply (HasAv.sum Finset.univ ha).frequently_lt
  refine (Finset.sum_le_sum fun i _ ↦ hc i).trans_lt ?_
  simp only [Fintype.sum_prod_type,v,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul, ← Finset.mul_sum]
  exact mul_lt_mul_of_pos_left (lt_add_one B) hn
 have he : ∀ᶠ t in atTop, ∀ i,D E (Y i t)<n*(|d|+1):=by
  refine eventually_all.mpr fun i ↦ h.D_train (hv i) (hb i) ?_
  simp only [Fintype.sum_prod_type,v,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_lt_mul_of_pos_left
   ((hd ⟨i,rfl⟩).trans_lt ((le_abs_self d).trans_lt (lt_add_one _))) hn
 refine (hq.and_eventually he).mono fun t ht i ↦ ?_
 have hi:(Y i t).energy<n*(B+1):=
  (Finset.single_le_sum (fun i _ ↦ (Y i t).energy_nonneg) (Finset.mem_univ i)).trans_lt ht.1
 rw [mul_add]
 exact (sub_lt_iff_lt_add'.mp (ht.2 i)).le.trans (by gcongr)
end CurveBSD.BSD.P2.Amplification
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
open Set
lemma positive_independent (ι:Type) [Countable ι]:
  ∃ x:ι → ℝ,LinearIndependent ℚ x ∧ ∀ i,0<x i:=by
 let I:=Module.Free.ChooseBasisIndex ℚ ℝ
 let b:=Module.Free.chooseBasis ℚ ℝ
 have:Infinite I:=by
  by_cases h:Finite I
  · have:Countable ℝ:=b.equivFun.injective.countable
    exact (not_countable this).elim
  exact not_finite_iff_infinite.mp h
 obtain ⟨f,hf⟩:=Countable.exists_injective_nat ι
 let e:=Infinite.natEmbedding I
 let v:=b∘(e∘f)
 have hv:LinearIndependent ℚ v:=b.linearIndependent.comp _ (e.injective.comp hf)
 let w (i):ℚˣ:=if v i<0 then -1 else 1
 refine ⟨_,hv.units_smul w,fun i ↦ ?_⟩
 change 0<(w i:ℚ)•v i
 rcases lt_or_gt_of_ne (hv.ne_zero i) with h|h
 · simp [w,h]
 · simpa [w,not_lt.mpr h.le]
def row (n:ℕ):Finset ℤ:=Finset.Icc (-(n:ℤ)) n
lemma row_card (n):Fintype.card (row n)=2*n+1:=by
 rw [Fintype.card_coe,row,Int.card_Icc]
 omega
instance (n):Nonempty (row n):=
 Fintype.card_pos_iff.mp (by rw [row_card]; omega)
abbrev Car (F:Level) (n:ℕ):=(row n)×F.G
abbrev Word (F:Level) (n:ℕ):=Car F n×Car F n×Car F n
variable {n:ℕ}
def Center (w:Word F n):Prop:=
 w.1.2=1∧w.2.1.2=1∧w.2.2.2=1 ∧
  (w.1.1:ℤ)+w.2.1.1+w.2.2.1=0
abbrev Labels (F:Level):=Bool×Option (Fin 3×F.G)
structure Pace (F:Level) where
 x:Labels F → ℝ
 ind:LinearIndependent ℚ x
 pos : ∀ i,0<x i
instance (F:Level):Nonempty (Pace F):=by
 obtain ⟨x,h,h'⟩:=positive_independent (Labels F)
 exact ⟨⟨x,h,h'⟩⟩
namespace Pace
variable (v:Pace F) (b:Bool) (i:Fin 3)
open scoped Classical in
def offset (g:F.G):=
 if g=1 then 0 else v.x (b,some (i,g))
def speed (j:Car F n):ℝ:=
 (j.1:ℤ)•v.x (b,none)+v.offset b i j.2
def stride (w:Word F n):ℝ:=
 v.speed b 0 w.1+v.speed b 1 w.2.1+v.speed b 2 w.2.2
def span (s:Set (Labels F)):=Submodule.span ℚ (v.x '' s)
def side:=v.span {l | l.1=b}
def rest:=v.span {(b,none)}ᶜ
lemma disjoint:Disjoint (v.side false) (v.side true):=
 v.ind.disjoint_span_image (by simp [Set.disjoint_left])
lemma span_mem {s l} (hl:l∈s):v.x l∈v.span s:=
 Submodule.subset_span (mem_image_of_mem v.x hl)
lemma offset_mem (g:F.G) {s} (hs:(b,some (i,g))∈s):
  v.offset b i g∈v.span s:=by
 unfold offset
 split
 · exact (v.span s).zero_mem
 · exact v.span_mem hs
lemma speed_mem (j:Car F n):v.speed b i j∈v.side b:=by
 apply (v.side b).add_mem
 · exact zsmul_mem (show v.x (b,none)∈v.side b from v.span_mem rfl) _
 · exact v.offset_mem b i j.2 rfl
lemma stride_mem (w:Word F n):v.stride b w∈v.side b:=
 (v.side b).add_mem ((v.side b).add_mem (v.speed_mem b _ _) (v.speed_mem b _ _)) (v.speed_mem b _ _)
open scoped Classical in
lemma offset_nonneg (g):0≤v.offset b i g:=
 ite_nonneg le_rfl (v.pos _).le
lemma offset_zero (g):v.offset b i g=0 ↔ g=1:=by
 simp [offset,(v.pos _).ne']
lemma offset_rest (g):v.offset b i g∈v.rest b:=
 v.offset_mem b i g (by simp)
lemma offset_inj:Function.Injective (v.offset b i):=by
 intro g h he
 unfold offset at he
 split_ifs at he with hg hh hh
 · exact hg.trans hh.symm
 · exact False.elim ((v.pos _).ne' he.symm)
 · exact False.elim ((v.pos _).ne' he)
 · simpa using v.ind.injective he
lemma split_zero {y:ℝ} (hy:y∈v.rest b) (m:ℤ):
  m•v.x (b,none)+y=0 ↔ m=0∧y=0:=by
 by_cases h:m=0
 · simp [h]
 simp only [h,false_and,iff_false]
 intro he
 have hx:v.x (b,none)∉v.rest b:=v.ind.notMem_span _
 apply hx
 rw [← (v.rest b).smul_mem_iff (show (m:ℚ)≠0 by exact_mod_cast h),
  Int.cast_smul_eq_zsmul,eq_neg_of_add_eq_zero_left he]
 exact (v.rest b).neg_mem hy
lemma speed_inj:Function.Injective (v.speed (n:=n) b i):=by
 intro j k he
 rw [← sub_eq_zero,speed,speed,add_sub_add_comm, ← sub_smul] at he
 obtain ⟨h₁,h₂⟩:=(v.split_zero b
  ((v.rest b).sub_mem (v.offset_rest b i j.2) (v.offset_rest b i k.2)) _).mp he
 exact Prod.ext (Subtype.ext (sub_eq_zero.mp h₁)) (v.offset_inj b i (sub_eq_zero.mp h₂))
lemma stride_zero (w:Word F n):v.stride b w=0 ↔ Center w:=by
 unfold stride speed
 rw [add_add_add_comm (_•_) (v.offset b 0 _),add_add_add_comm,
  ← add_smul, ← add_smul,v.split_zero,add_eq_zero_iff_of_nonneg
   (add_nonneg (v.offset_nonneg ..) (v.offset_nonneg ..)) (v.offset_nonneg ..), add_eq_zero_iff_of_nonneg (v.offset_nonneg ..) (v.offset_nonneg ..),

  v.offset_zero,v.offset_zero,v.offset_zero,Center]
 · tauto
 exact (v.rest b).add_mem ((v.rest b).add_mem (v.offset_rest b 0 _)
  (v.offset_rest b 1 _)) (v.offset_rest b 2 _)
end Pace
def slice (n:ℕ) (x:ℤ):=
 Finset.Icc (max (-(n:ℤ)) (-(n:ℤ)-x)) (min (n:ℤ) ((n:ℤ)-x))
lemma mem_slice (x y:ℤ):y∈slice n x ↔ y∈row n ∧ -x-y∈row n:=by
 simp only [slice,row,Finset.mem_Icc]
 omega
lemma slice_card {x} (hx:x∈row n):
  (Fintype.card (slice n x):ℤ)=2*n+1-|x| := by
 rw [Fintype.card_coe,slice,Int.card_Icc]
 rw [row,Finset.mem_Icc] at hx
 rw [abs_eq_max_neg]
 omega
def hexagon (F:Level) (n:ℕ):
  ((x:row n)×(slice n x)) ≃ {w:Word F n // Center w} where
 toFun
 | ⟨x,y⟩ =>
   let h:=(mem_slice ..).mp y.2
   ⟨((x,1),(⟨y,h.1⟩,1),(⟨_,h.2⟩,1)),rfl,rfl,rfl,by dsimp; omega⟩
 invFun
 | ⟨((x,_),(y,_),(z,_)),_,_,_,h⟩ =>
   ⟨x,⟨y,(mem_slice ..).mpr ⟨y.2,by
    rw [show -(x:ℤ)-y=z by dsimp at h; omega]
    exact z.2⟩⟩⟩
 left_inv _:=rfl
 right_inv:=by
  rintro ⟨⟨⟨x,g⟩,⟨y,h⟩,⟨z,k⟩⟩,hg,hh,hk,e⟩
  refine Subtype.ext (Prod.ext (Prod.ext rfl hg.symm) (Prod.ext (Prod.ext rfl hh.symm)
   (Prod.ext (Subtype.ext ?_) hk.symm)))
  dsimp at e ⊢
  omega
lemma sum_abs (n:ℕ):
  ∑ x∈row n, |x| = (n:ℤ)*(n+1):=by
 induction n with
 | zero => simp [row]
 | succ n ih =>
   let k:ℤ:=n+1
   have hk:0≤k:=by omega
   have h:row (n+1)=insert k (insert (-k) (row n)):=by
    ext; simp only [row,Finset.mem_Icc,Finset.mem_insert]; omega
   rw [h,Finset.sum_insert,Finset.sum_insert,ih,abs_neg,abs_of_nonneg hk]
   · dsimp only [k]; push_cast; ring
   · simp only [row,Finset.mem_Icc]; omega
   · simp only [row,Finset.mem_insert,Finset.mem_Icc]; omega
open scoped Classical in
lemma count_center (F:Level) (n:ℕ):
  Fintype.card {w:Word F n // Center w}=3*n*(n+1)+1:=by
 rw [← Fintype.card_congr (hexagon F n),Fintype.card_sigma]
 apply_fun (Nat.cast:ℕ → ℤ)
 push_cast
 simp only [fun x:row n ↦ slice_card x.2]
 rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,row_card,nsmul_eq_mul,
  Finset.sum_coe_sort (row n) (fun x ↦ |x|),sum_abs]
 push_cast
 ring
 exact Nat.cast_injective
end BSD.P2.Amplification
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
variable {ι κ:Type*}
lemma sum_convolve (s:Finset ι) (f:ι → Profile) (q:Profile):
  (∑ i∈s,f i).convolve q = ∑ i∈s,(f i).convolve q:=by
 classical
 induction s using Finset.induction_on with
 | empty => apply Profile.ext; intro z; simp [convolve_apply]
 | insert i s hi ih => rw [Finset.sum_insert hi,add_convolve,ih,Finset.sum_insert hi]
lemma convolve_sum (p:Profile) (s:Finset ι) (f:ι → Profile):
  p.convolve (∑ i∈s,f i) = ∑ i∈s,p.convolve (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => apply Profile.ext; intro z; simp [convolve_apply]
 | insert i s hi ih => rw [Finset.sum_insert hi,convolve_add,ih,Finset.sum_insert hi]
lemma convolve_train [Fintype ι] [Fintype κ] (f:ι → Profile) (g:κ → Profile)
  (a:ι → ℝ) (b:κ → ℝ) (t):
  (train f a t).convolve (train g b t) =
   train (fun i:ι×κ ↦ (f i.1).convolve (g i.2)) (fun i ↦ a i.1+b i.2) t:=by
 rw [train,train,train,sum_convolve,Fintype.sum_prod_type]
 simp only [convolve_sum,shift_convolve]
 simp only [convolve_shift,shift_shift,add_mul]
variable (f:Fin 3 → Profile)
def base:=((f 0).convolve (f 1)).convolve (f 2)
def coeff (n:ℕ):ℝ:=3*n*(n+1)+1
lemma coeff_nonneg (n):0≤coeff n:=by unfold coeff; positivity
variable (v:Pace F) (n:ℕ) (b:Bool)
def Y (t:ℝ) (i:Fin 3):Profile:=
 train (fun j:Car F n ↦ color F (f i) j.2) (v.speed b i) t
def W (t:ℝ):=base (Y f v n b t)
def J:=coeff n•base f
def part (w:Word F n):=
 ((color F (f 0) w.1.2).convolve (color F (f 1) w.2.1.2)).convolve (color F (f 2) w.2.2.2)
lemma W_eq (t):
  W f v n b t=train (part (F:=F) f n) (v.stride b) t:=by
 unfold W base Y
 rw [convolve_train,convolve_train,train,train]
 exact Fintype.sum_equiv (Equiv.prodAssoc (Car F n) (Car F n) (Car F n)) _ _ (fun _ ↦ rfl)
open scoped Classical
abbrev Wing (F:Level) (n:ℕ):={w:Word F n // ¬ Center w}
lemma W_split (t):
  W f v n b t=J f n +
   train (fun w:Wing F n ↦ part f n w.1) (fun w ↦ v.stride b w.1) t:=by
 have hc (w:{w:Word F n // Center w}):
   shift (v.stride b w.1*t) (part f n w.1)=base f:=by
  rw [(v.stride_zero b _).mpr w.2,zero_mul,zero_shift,part,
   w.2.1,w.2.2.1,w.2.2.2.1,color_one,color_one,color_one,base]
 rw [W_eq,train, ← Fintype.sum_subtype_add_sum_subtype Center]
 refine congrArg₂ (· + ·) ?_ rfl
 rw [Finset.sum_congr rfl (fun w _ ↦ hc w),Finset.sum_const,Finset.card_univ,
  count_center, ← Nat.cast_smul_eq_nsmul ℝ,J,coeff]
 push_cast
 rfl
lemma wing_slopes (w:Wing F n):v.stride b w.1∈v.side b∧v.stride b w.1≠0:=
 ⟨v.stride_mem b _,(v.stride_zero b _).not.mpr w.2⟩
lemma base_good (hf : ∀ i,Good F (f i)):Good F (base f):=
 ((hf 0).convolve (hf 1)).convolve (hf 2)
namespace Bounds
lemma cube (h:Bounds F P E) (hf : ∀ i,Good F (f i)) {B}
  (hb : ∀ i,E (f i)≤B):E (base f)≤B^3:=by
 have hB:=(h.nonneg (hf 0)).trans (hb 0)
 have h₂:=h.convolve_le (hf 0) (hf 1)
 rw [pow_succ,sq]
 exact (h.convolve_le ((hf 0).convolve (hf 1)) (hf 2)).trans
  (mul_le_mul (h₂.trans (mul_le_mul (hb 0) (hb 1) (h.nonneg (hf 1)) hB)) (hb 2)
   (h.nonneg (hf 2)) (mul_nonneg hB hB))
lemma cubic_bound (h:Bounds F P E) (hf : ∀ i,Good F (f i)):
  ∃ C>(0:ℝ), ∀ n,coeff n^2*D E (base f)≤2*(((2*n+1:ℝ)*C)^3):=by
 obtain ⟨v⟩:Nonempty (Pace F):=inferInstance
 obtain ⟨C,hC,hY⟩:=h.budget (fun j:Bool×Fin 3 ↦ f j.2) (fun j ↦ hf j.2)
 refine ⟨C,hC,fun n ↦ ?_⟩
 let B:=(2*n+1:ℝ)*C
 have hw : ∃ᶠ t in atTop, ∀ b,E (W f v n b t)≤B^3:=by
  specialize hY (row n) (fun j ↦ v.speed j.1 j.2) (fun j ↦ v.speed_inj j.1 j.2)
  rw [row_card] at hY
  push_cast at hY
  refine hY.mono fun t ht b ↦ h.cube (Y f v n b t) ?_ (fun i ↦ ht (b,i))
  intro i
  unfold Y
  apply good_train; intro j; exact good_color (hf i) j.2
 have hpart (w:Wing F n):Good F (part f n w.1):=by
  unfold part
  apply Phase.convolve
  · exact (good_color (hf 0) w.1.1.2).convolve (good_color (hf 1) w.1.2.1.2)
  · exact good_color (hf 2) _
 have hJ:Good F (J f n):=(base_good f hf).smul (coeff_nonneg n)
 rw [← h.D_scale (base_good f hf) (coeff_nonneg n)]
 refine h.isolate hJ hpart hpart v.disjoint (wing_slopes v n false) (wing_slopes v n true) ?_
 refine hw.mono fun t ht ↦ ?_
 rw [← W_split, ← W_split,two_mul]
 exact add_le_add (ht false) (ht true)
lemma base_exact (h:Bounds F P E) (hf : ∀ i,Good F (f i)):D E (base f)=0:=by
 have hd:=h.D_nonneg (base_good f hf)
 obtain ⟨C,hC,hb⟩:=h.cubic_bound f hf
 refine le_antisymm (ge_of_tendsto
  (tendsto_const_div_atTop_nhds_zero_nat (2*(3*C)^3)) ?_) hd
 filter_upwards [eventually_ge_atTop 1] with n hn
 have:(1:ℝ)≤n:=by exact_mod_cast hn
 have hn':(0:ℝ)<n:=by linarith
 rw [le_div_iff₀' hn', ← mul_le_mul_iff_right₀ (pow_pos hn' 3)]
 calc
  _=((n:ℝ)^2)^2*D E (base f):=by ring
  _≤coeff n^2*D E (base f):=by
   gcongr
   unfold coeff
   nlinarith
  _≤2*(((2*n+1:ℝ)*C)^3):=hb n
  _≤2*(((3*n:ℝ)*C)^3):=by gcongr; linarith
  _=_:=by ring
lemma triple (h:Bounds F P E) (hp:Good F p) (hq:Good F q) (hr:Good F r):
  E ((p.convolve q).convolve r)=((p.convolve q).convolve r).energy:=by
 rw [← sub_eq_zero]
 refine h.base_exact ![p,q,r] ?_
 intro i
 fin_cases i
 · exact hp
 · exact hq
 · exact hr
end Bounds
lemma final (h:Bounds F P E) (hp:Good F p):E p=p.energy:=
 le_antisymm
  (upper_via_smooth h (fun ha _ hb _ hc _ ↦ h.triple ha hb hc) hp)
  (sub_nonneg.mp (h.D_nonneg hp))
end BSD.P2.Amplification
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.Amplification
lemma Bounds.eq_energy {F:Level} {primes:Set Nat.Primes} {E:Profile → ℝ}
  (h:Bounds F primes E) {p} (hp:Good F p):E p=p.energy:=by
 exact final h hp
end CurveBSD.BSD.P2.Amplification
noncomputable section
namespace CurveBSD.BSD.P2.Seam
def nullModule:Submodule ℝ Seam:=Profile.nulls.comap inclusion
instance:Nulls Seam where
 subgroup:=nullModule.toAddSubgroup
variable {p q:Seam}
lemma mem_nulls:p∈nulls Seam ↔ p.IsNull:=Iff.rfl
lemma smul_mem_nulls (c:ℝ) (hp:p∈nulls Seam):c•p∈nulls Seam:=
 nullModule.smul_mem c hp
lemma energy_eq_zero:p.energy=0 ↔ p∈nulls Seam:=p.bv.energy_eq_zero
variable (p q)
end CurveBSD.BSD.P2.Seam
end
section
open Filter
namespace CurveBSD
open Filter Topology MeasureTheory
namespace BSD.P2.Edges
open Amplification
variable {p:Profile}
private lemma nu_limit (hp:p.Compact)
  {p':ℕ → Profile} (hs : ∃ R, ∀ n z,p' n z≠0 → |z.t| ≤ R)
  (hm:Tendsto (fun n => |p' n-p|.mu) atTop (𝓝 0)):
  Tendsto (fun n => (p' n).nu) atTop (𝓝 p.nu):=by
 obtain ⟨L,hL⟩:=hp
 obtain ⟨R,hR⟩:=hs
 have h:=hm.const_mul (Real.exp (max R L))
 rw [mul_zero] at h
 rw [tendsto_iff_dist_tendsto_zero]
 refine squeeze_zero (fun _ => dist_nonneg) ?_ h
 intro n
 rw [Real.dist_eq, ← Profile.nu_sub]
 refine (Profile.abs_nu_le _).trans (Profile.nu_le_of_support (abs_nonneg _) ?_)
 intro z hz
 by_cases e:p z=0
 · exact ((le_abs_self _).trans (hR n z (by simpa [e] using hz))).trans (le_max_left ..)
 · exact ((le_abs_self _).trans (hL z e)).trans (le_max_right ..)
open SharedCat
variable {A:H.Arith}
structure Formula (T:Tape A) (p:Profile) (e:ℝ):Prop where
 rational {w:ℝ}:H.Rational (T.kernel w p)
 cost {w:ℝ} (hw:p.mu<w):
  -H.cutDeg (T.kernel w p)=(w-p.mu)*p.nu+e
 lower {a w:ℝ} (ha:p.nu≤a) (hw:p.mu≤w):
  (a - p.nu) * (w - p.mu) - e ≤ size (T.diag a w p)
 upper {a w:ℝ}:
  size (T.diag a w p)≤(a-p.nu)⁺ * (w-p.mu)⁺
 left {w:ℝ} (hw:p.mu<w):
  Tendsto (fun a => (a-p.nu)*(w-p.mu)-size (T.diag a w p)) atTop (𝓝 e)
 right {a:ℝ} (ha:p.nu<a):
  Tendsto (fun w => (a-p.nu)*(w-p.mu)-size (T.diag a w p)) atTop (𝓝 e)
open Opp
variable [H.Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma exists_bounds (F:Level):
  ∃ E,Bounds F {l | F.Unram l} E ∧ ∀ p:Profile,p.Phase F → Formula T p (E p):=by
 have:=H.Good.frameCompat A
 have:=H.FrameCompat.tensorSlope A
 let r:Nat.Primes:=⟨2,Nat.prime_two⟩
 let S:=stage T F r
 have:S.Local:=local_of_compare T F r (Opp.compare T F r)
 obtain ⟨_⟩:Nonempty (Gigs A):=
  Boost.gigs ⟨fun a _ => S.T a,fun a ha => by
   rw [← dim_mass,Stage.dim_T,posPart_of_nonneg ha.le]⟩
 have:=S.affine
 change ∃ E,Bounds S.F {l | S.F.Unram l} E ∧
  ∀ p:Profile,p.Phase S.F → Formula T p (E p)
 have law (p:Profile) (hp:p.Phase S.F):Formula T p (S.E p):=by
  have diag (a b):size (T.diag a b p)=cod (S.tri a b p):=(cod_pr (S.tri a b p)).symm
  exact {
   rational:=S.rat_slot _ hp
   cost hw:=S.cost_slot hp hw
   lower ha hw:=by rw [diag]; exact S.cod_tri_lower hp ha hw
   upper {_ _}:=by rw [diag]; exact S.cod_tri_le hp ..
   left hw:=by simpa only [diag] using S.tendsto_phi_left hp hw
   right ha:=by simpa only [diag] using S.tendsto_phi_right hp ha
  }
 refine ⟨S.E, ?_,law⟩
 exact {
  cofinite:=S.F.eventually_unram
  nonneg:=S.E_nonneg
  scale hp hc:=S.E_scale hp hc
  timeShift hp _:=S.E_U hp _
  transpose:=S.E_transpose
  lsc hp hq hs ht _ hr:=(S.E_lsc hp (Eventually.of_forall hq)
   ht (nu_limit hp.compact hs ht) hr).mono fun _ h => h.le
  restrict hf hg hk:=Stage.restriction hf hg hk
  toSavings:=T.savings (fun hp => {
   nonneg:=hp.nonneg
   rational _:=(law _ hp).rational
   affine:=(law _ hp).cost
  })
 }
lemma formula (hp:0≤p) (hc:p.Compact) (hb:p.BV):Formula T p p.energy:=by
 obtain ⟨F,hF⟩:=p.level
 have h:p.Phase F:=⟨hp,hc,hF,hb⟩
 obtain ⟨E,b,law⟩:=exists_bounds T F
 rw [← b.eq_energy h]
 exact law p h
end BSD.P2.Edges
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] {a w:ℝ} {p:Profile}
lemma rational_kernel (hp:0≤p) (hc:p.Compact) (hb:p.BV):
  Rational (T.kernel w p):=by
 exact (Edges.formula T hp hc hb).rational
lemma cutDeg_kernel (hp:0≤p) (hc:p.Compact) (hb:p.BV) (hw:p.mu<w):
  -cutDeg (T.kernel w p)=(w-p.mu)*p.nu+p.energy:=by
 exact (Edges.formula T hp hc hb).cost hw
lemma size_diag_upper (hp:0≤p) (hc:p.Compact) (hb:p.BV):
  size (T.diag a w p)≤(a-p.nu)⁺ * (w-p.mu)⁺ := by
 exact (Edges.formula T hp hc hb).upper
lemma limit_size_diag (hp:0≤p) (hc:p.Compact) (hb:p.BV) (hw:p.mu<w):
  Tendsto (fun a => (a-p.nu)*(w-p.mu)-size (T.diag a w p))
   atTop (𝓝 p.energy):=by
 exact (Edges.formula T hp hc hb).left hw
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2
open SharedCat CurveBSD.BSD.P2.H
variable {A:Arith}
namespace Tape
variable {F:Level} {p q r:Profile} {w:ℝ}
  (T:Tape A) {X:A.C} {s:Cut X}
lemma Inc.slice (g:Inc F w p q)
  (P:Profile → Profile → Prop)
  (trans : ∀ {p r q},Inc F w p r → Inc F w r q → P p r → P r q → P p q)
  (thin : ∃ δ>0, ∀ z {p q},Inc F w p q →
   (q-p).Within F z δ → P p q):P p q:=by
 obtain ⟨δ,hδ,t⟩:=thin
 refine Profile.bisect hδ (fun p q => Safe F w q → P p q) ?_ ?_ g.reg g.hi.reg g.le g.hi
 · intro p r q hp hr _ pr rq a b h
   have i:Inc F w r q:=⟨hr,h,rq⟩
   exact trans ⟨hp,i.lo,pr⟩ i (a i.lo) (b h)
 · exact fun hp _ le y v h => t y ⟨hp,h,le⟩ v
def stripe (q:Profile) (e:Cut (T.obj w)) (u:Cut X):=
 T.wall w q X⊔(BSD.P2.H.tensorCut e u)
lemma size_stripe {e} (he:T.kernel w q≤e) (u:Cut X):
  size (T.stripe q e u) =
  size (T.wall w q X)+(size e-size (T.kernel w q))*size u:=by
 rw [stripe,slotMod,wall,cylL, ← tensorCut_inf_inf,inf_of_le_left he,top_inf_eq]
 simp only [size_tensorCut]
 ring
lemma stripe_top {e} (he:T.kernel w q≤e):
  T.stripe q e (⊤:Cut X)=(BSD.P2.H.tensorCut e ⊤):=
 sup_of_le_right (tensorCut_mono he le_rfl)
section
variable [T.Base]
lemma shield_inf (h:Safe F w q) (u v:Cut X):
  T.shield w q (u⊓v)=T.shield w q u⊓T.shield w q v:=by
 apply eq_of_le_of_size_eq
 · exact le_inf (sup_le_sup le_rfl (tensorCut_mono le_rfl inf_le_left))
    (sup_le_sup le_rfl (tensorCut_mono le_rfl inf_le_right))
 · have j:=size_inf_add_size_sup (T.shield w q u) (T.shield w q v)
   have sup:T.shield w q (u⊔v)=T.shield w q u⊔T.shield w q v:=by
    simp only [shield,tensorCut_sup]
    ac_rfl
   rw [← sup,T.size_shield h,T.size_shield h,T.size_shield h,slotMod] at j
   rw [T.size_shield h]
   linarith only [j]
omit [T.Base] in
lemma shield_clip {e} (he:T.kernel w q≤e) (u:Cut X):
  T.shield w q u⊓((BSD.P2.H.tensorCut e ⊤))=T.stripe q e u:=by
 rw [shield,stripe,wall,cylL,sup_inf_assoc_of_le _ (tensorCut_mono he le_rfl),
  ← tensorCut_inf_inf,top_inf_eq,inf_top_eq]
lemma shield_inf_stripe (h:Safe F w q) {e} (he:T.kernel w q≤e) (v u:Cut X):
  T.shield w q v⊓T.stripe q e u=T.stripe q e (v⊓u):=by
 rw [← T.shield_clip he, ← inf_assoc, ← T.shield_inf h,T.shield_clip he]
lemma stripe_inf_wall (k:Inc F w r q) (e) (u:Cut X):
  T.stripe q e u⊓T.wall w r X=T.stripe q (e⊓T.kernel w r) u:=by
 rw [stripe,stripe,sup_inf_assoc_of_le _ (T.wall_anti k X)]
 unfold wall cylL
 rw [← tensorCut_inf_inf,inf_top_eq]
lemma stripe_sup_wall (k:Inc F w r q) (e) (u:Cut X):
  T.stripe q e u⊔T.wall w r X=T.stripe r (e⊔T.kernel w r) u:=by
 rw [sup_comm,stripe, ← sup_assoc,sup_of_le_left (T.wall_anti k X),stripe,sup_tensorCut,
  sup_comm ((BSD.P2.H.tensorCut e u)), ← sup_assoc]
 rw [sup_of_le_left (show (BSD.P2.H.tensorCut (T.kernel w r) u)≤T.wall w r X from tensorCut_mono le_rfl le_top)]
end
private def traceGood (w:ℝ) (s u:Cut X) (ε:ℝ) (p q:Profile):Prop:=
 ∀ e,T.kernel w q≤e → e≤T.kernel w p →
  size (T.induced w p q s⊓T.stripe q e u) ≤
   size (T.wall w q X)+(size e-size (T.kernel w q))*size (s⊓u) +
    (q.mu-p.mu)*ε
private lemma trace_trans [T.Base] (s u:Cut X) (ε:ℝ)
  (g:Inc F w p r) (k:Inc F w r q)
  (a:T.traceGood w s u ε p r) (b:T.traceGood w s u ε r q):
  T.traceGood w s u ε p q:=by
 intro e l h
 have t:=size_inf_add_size_sup (T.induced w p q s⊓T.stripe q e u) (T.wall w r X)
 have inj:(T.induced w p q s⊓T.stripe q e u)⊓T.wall w r X ≤
   T.induced w r q s⊓T.stripe q (e⊓T.kernel w r) u:=by
  rw [← T.induced_inf_wall g, ← T.stripe_inf_wall k]
  exact le_inf (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_right le_rfl)
 have prj:T.induced w p q s⊓T.stripe q e u⊔T.wall w r X ≤
   T.induced w p r s⊓T.stripe r (e⊔T.kernel w r) u:=by
  rw [← T.induced_sup_wall g k, ← T.stripe_sup_wall k]
  exact le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)
 have low:=(size_mono inj).trans (b _ (le_inf l (T.kernel_antitone w k.reg.nonneg k.le))
  inf_le_right)
 have high:=(size_mono prj).trans (a _ le_sup_right (sup_le h
  (T.kernel_antitone w g.reg.nonneg g.le)))
 rw [slotMod e] at high
 linarith only [low,high,t]
variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X] {u:Cut X}
private lemma trace_all (hs:T.Core F s) (hu:Clear u)
  (g:Inc F w p q) {ε:ℝ} (he:0<ε):T.traceGood w s u ε p q:=by
 refine g.slice _ (fun g k ↦ trace_trans T s u ε g k) ?_
 obtain ⟨δ,hδ,t⟩:=hs.induced_thin he
 refine ⟨δ,hδ,fun y {p q} k hw e l _ ↦ ?_⟩
 have close:=(dirDist_inf_right_le _ _ (T.stripe q e u)).trans (t k y hw)
 have m:=(size_sub_le_dirDist ..).trans close
 rw [T.shield_inf_stripe k.hi l,T.size_stripe l,((hs.orbit).inf (T.orbit_clear F hu)).size] at m
 exact sub_le_iff_le_add'.mp m
private lemma le_of_scaled {a b c:ℝ} (h : ∀ ε>(0:ℝ),a≤b+c*ε):a≤b:=by
 have t:Tendsto (fun ε => b+c*ε) (𝓝[>] 0) (𝓝 b):=by
  simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
   ((tendsto_id (x:=𝓝 (0:ℝ))).const_mul c)).const_add b)
 exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono h)
lemma Core.induced_trace (hs:T.Core F s) (g:Inc F w p q) (hu:Clear u)
  (e) (l:T.kernel w q≤e) (h:e≤T.kernel w p):
  size (T.induced w p q s⊓T.stripe q e u) ≤
   size (T.wall w q X)+(size e-size (T.kernel w q))*size (s⊓u):=
 le_of_scaled fun _ he => trace_all hs hu g he e l h
lemma Core.induced_prefix (hs:T.Core F s) (g:Inc F w p q)
  (e) (l:T.kernel w q≤e) (h:e≤T.kernel w p):
  size (T.induced w p q s⊓(BSD.P2.H.tensorCut e ⊤))-size (T.wall w q X) ≤
   size s*(size e-size (T.kernel w q)):=by
 rw [sub_le_iff_le_add',mul_comm, ← T.stripe_top l]
 simpa only [inf_top_eq] using hs.induced_trace g (clear_top X) e l h
variable (T)
lemma rational_safe (h:Safe F w p):Rational (T.kernel w p):=
 T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv
lemma rational_wall (h:Safe F w p) (Y:A.C):Rational (T.wall w p Y):=
 (T.rational_safe h).tensor (rational_top _)
def degreeExcess (w:ℝ) (p q:Profile) (s:Cut X):ℝ:=
 cutDeg (T.induced w p q s)-cutDeg (T.wall w q X) -
  ((cutDeg (T.kernel w p)-cutDeg (T.kernel w q))*size s +
   (q.nu-p.nu)*cutDeg s)
section
omit [Neutral X]
lemma rat_induced_left (g:Inc F w p r) (k:Inc F w r q)
  (ri:Rational (T.induced w p q s)):Rational (T.induced w p r s):=by
 rw [← T.induced_sup_wall g k]
 exact ri.sup (T.rational_wall g.hi X)
lemma rat_induced_right (g:Inc F w p r)
  (ri:Rational (T.induced w p q s)):Rational (T.induced w r q s):=by
 rw [← T.induced_inf_wall g]
 exact ri.inf (T.rational_wall g.hi X)
lemma degreeExcess_le (g:Inc F w p r) (k:Inc F w r q)
  (ri:Rational (T.induced w p q s)):
  T.degreeExcess w p q s≤T.degreeExcess w p r s+T.degreeExcess w r q s:=by
 have l:=ri.supermodular (T.rational_wall g.hi X)
 rw [T.induced_sup_wall g k,T.induced_inf_wall g] at l
 unfold degreeExcess
 linarith only [l]
lemma sat_induced_join (g:Inc F w p r) (k:Inc F w r q)
  (ri:Rational (T.induced w p q s))
  (h:T.degreeExcess w p r s+T.degreeExcess w r q s≤T.degreeExcess w p q s):
  sat (T.induced w p r s)=sat (T.induced w p q s)⊔sat (T.wall w r X):=by
 have rw':=T.rational_wall g.hi X
 have l:Saturated (sat (T.induced w p q s)⊔sat (T.wall w r X)):=by
  rw [← ri.supermodular_le_iff rw',T.induced_sup_wall g k,T.induced_inf_wall g]
  unfold degreeExcess at h
  linarith only [h]
 rw [← l.sat_liftCut,liftCut_sup,ri.liftCut_sat,rw'.liftCut_sat,T.induced_sup_wall g k]
end
variable {T}
open MeasureTheory NNReal BSD.H.Bundles
private lemma pen_integrable (hs:T.Core F s) (n:ℝ≥0) (p:Profile):
  Integrable (fun z => p z*(cutD X).penalty (T.tr z s) n):=by
 have k:=(cutD X).penalty_lipschitz n
 apply p.integrable.mul_bdd (k.continuous.comp hs.continuous_tr).aestronglyMeasurable
  (c:=n*size s + ‖(cutD X).penalty ⊥ n‖)
 refine .of_forall fun z => ?_
 have h:=k.dist_le_mul (T.tr z s) ⊥
 rw [dist_eq_norm] at h
 replace h:=(norm_sub_norm_le _ _).trans h
 rw [dist_eq_size_sub bot_le,size_bot,sub_zero,hs.size_tr] at h
 exact sub_le_iff_le_add.mp h
private lemma pen_integral_leaf (hs:T.Core F s) (n:ℝ≥0) {ε:ℝ} (he:0<ε):
    ∃ δ>0, ∀ y:TimeAxis, ∀ p:Profile,0≤p → p.Within F y δ →
      p.mu*((cutD X).penalty (T.tr y s) n-n*ε) ≤
        ∫ z,p z*(cutD X).penalty (T.tr z s) n:=by
  have c:Continuous fun t => T.tr ⟨t,1⟩ s:=
    hs.continuous_tr.comp (TimeType.continuous_mk continuous_id continuous_const)
  obtain ⟨d,hd,h⟩:=Metric.continuous_iff.mp c 0 ε he
  rw [show (⟨0,1⟩:TimeAxis)=1 from rfl,hs.tr_one] at h
  refine ⟨d/2,half_pos hd,fun y p hp hw => ?_⟩
  rw [Profile.mu, ← integral_mul_const]
  refine integral_mono (p.integrable.mul_const _) (pen_integrable hs n p) fun z => ?_
  by_cases hz:p z=0
  · simp [hz]
  refine mul_le_mul_of_nonneg_left (sub_le_comm.mp ?_) (hp z)
  apply le_trans (le_abs_self _)
  rw [← Real.dist_eq]
  apply ((cutD X).penalty_lipschitz n |>.dist_le_mul _ _).trans
  refine mul_le_mul_of_nonneg_left ?_ n.coe_nonneg
  have k:F.resTime z=F.resTime ((⟨z.t-y.t,1⟩:TimeAxis)*y):=by
    apply TimeType.ext <;> simp [hw.colour z hz]
  rw [hs.tr_congr k, ← hs.tr_tr,hs.dist_tr (hs.tr_mem _),dist_comm]
  exact (h _ (by rw [Real.dist_eq,sub_zero]
                 exact (hw.radius z hz).trans_lt (half_lt_self hd))).le
private lemma upper_penalty (hs:T.Core F s) (rs:Rational s)
  (g:Inc F w p q) (ri:Rational (T.induced w p q s)) (n:ℝ≥0):
  T.degreeExcess w p q s ≤
   (∫ z,(q-p) z*(cutD X).penalty (T.tr z s) n)-(q-p).nu*cutDeg s:=by
 have:=H.Good.frameCompat A
 refine le_of_scaled (c:=(q.mu-p.mu)*(3*n)) (fun ε he => ?_)
 refine g.slice (fun p q => Rational (T.induced w p q s) → T.degreeExcess w p q s ≤
  (∫ z,(q-p) z*(cutD X).penalty (T.tr z s) n)-(q-p).nu*cutDeg s +
   (q.mu-p.mu)*(3*n)*ε) ?_ ?_ ri
 · intro p r q g k a b r0
   refine (T.degreeExcess_le g k r0).trans ((add_le_add
    (a (T.rat_induced_left g k r0))
    (b (T.rat_induced_right g r0))).trans_eq ?_)
   rw [show q-p=(r-p)+(q-r) by abel,Profile.nu_add]
   simp_rw [Profile.add_apply,add_mul]
   rw [integral_add (pen_integrable hs _ _) (pen_integrable hs _ _)]
   ring
 obtain ⟨d,hd,h⟩:=pen_integral_leaf hs n he
 obtain ⟨b,hb,l⟩:=hs.induced_thin he
 refine ⟨min d b,lt_min hd hb,fun y {p q} g hw ri => ?_⟩
 specialize h y _ (sub_nonneg.mpr g.le) (hw.mono (min_le_left ..))
 rw [Profile.mu_sub] at h
 have leak:=mul_le_mul_of_nonneg_left (l g y (hw.mono (min_le_right ..)))
  (by positivity:0≤2*(n:ℝ))
 have m:size (T.kernel w p)-size (T.kernel w q)=q.mu-p.mu:=by
  rw [T.size_kernel_safe g.lo,T.size_kernel_safe g.hi]; ring
 have hi:=T.rational_safe g.hi
 have lo:=T.rational_safe g.lo
 have k:=(FrameCompat.frame (T.obj w) X).prefix_interval
  ((cutD_rat _).mpr hi) ((cutD_rat _).mpr lo) (T.kernel_antitone w g.reg.nonneg g.le)
  ((cutD_rat _).mpr ri) (T.wall_le_induced g _) inf_le_right (T.tr y s)
 rw [hs.size_tr,m,show cylL _ X=T.wall w q X from rfl,
  cutD_val ri,cutD_val (T.rational_wall g.hi X),cutD_val lo,cutD_val hi,
  show _⊔cylR _ _=T.shield w q (T.tr y s) from rfl] at k
 specialize k (by rw [hs.size_induced rs g]; ring) (hs.induced_prefix g) n
 rw [degreeExcess,Profile.nu_sub]
 linarith only [k,h,leak]
lemma Core.degreeExcess_nonpos (hs:T.Core F s) (rs:Rational s)
  (g:Inc F w p q) (ri:Rational (T.induced w p q s)):
  T.degreeExcess w p q s≤0:=by
 suffices Tendsto (fun n:ℕ => ∫ z,(q-p) z*(cutD X).penalty (T.tr z s) n) atTop
   (𝓝 ((q-p).nu*cutDeg s)) by
  rw [← sub_self ((q-p).nu*cutDeg s)]
  exact ge_of_tendsto' (this.sub_const _) (fun n => upper_penalty hs rs g ri n)
 rw [Profile.nu, ← integral_mul_const]
 refine integral_tendsto_of_tendsto_of_antitone (fun _ => pen_integrable hs _ _)
  ((q-p).integrable_R.mul_const _) (.of_forall fun _ _ _ h =>
   mul_le_mul_of_nonneg_left ((cutD X).penalty_anti _ (Nat.cast_le.mpr h))
    ((sub_nonneg.mpr g.le) _)) (.of_forall fun z => ?_)
 have rt:=(hs.rational_tr z).mpr rs
 have lim:=Degree.penalty_limit ((cutD_rat _).mpr rt)
 rw [cutD_val rt,hs.degree_tr rs] at lim
 rw [mul_comm z.R,mul_assoc]
 exact lim.const_mul _
end Tape
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
open MeasureTheory
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {X:A.C} {T:Tape A} {s:Cut X}
  {F:Level} {p q:Profile} {w:ℝ}
def service (T:Tape A) (w:ℝ) (p:Profile) (s:Cut X):=
 T.Γ w s⊓T.wall w p X
def supply (T:Tape A) (w:ℝ) (p q:Profile) (s:Cut X):=
 sat (T.service w p s)⊔sat (T.wall w q X)
variable [Shifts A] [H.Good A] [T.Good] [Neutral X]
lemma Core.rational_service (hs:T.Core F s) (h:Safe F w p):
  Rational (T.service w p s):=
 (hs.clear_Γ w).rational.inf (T.rational_wall h X)
lemma Core.service_inf (hs:T.Core F s) (g:Inc F w p q):
  sat (T.service w p s)⊓sat (T.wall w q X)=sat (T.service w q s):=by
 rw [← (hs.rational_service g.lo).sat_inf (T.rational_wall g.hi X),service,
  inf_assoc,inf_eq_right.mpr (T.wall_anti g _)]
 rfl
lemma Core.supply_lift_le (hs:T.Core F s) (g:Inc F w p q):
  liftCut (T.supply w p q s)≤T.induced w p q s:=by
 rw [supply,liftCut_sup,(hs.rational_service g.lo).liftCut_sat,
  (T.rational_wall g.hi X).liftCut_sat]
 exact sup_le (inf_le_inf (T.Γ_le_sweep ..) le_rfl) (T.wall_le_induced g s)
lemma Core.size_service (hs:T.Core F s) (rs:Rational s) (h:Safe F w p):
  size (T.service w p s) =
   ∫ x,max (x+(w-p.mu)) 0 ∂(sigma (sat s:A.C)):=by
 rw [service,wall,hs.size_Γ_inf_kernel _ h.reg.basic, ← rs.H0_sat,H0_eq_integral]
lemma Core.full_rank (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q):
  liftCut (T.supply w p q s)=T.induced w p q s ↔
   (p.mu<q.mu → ∀ᵐ x ∂(sigma (sat s:A.C)),q.mu-w≤x):=by
 have ee:
   liftCut (T.supply w p q s)=T.induced w p q s ↔
    size (liftCut (T.supply w p q s))=size (T.induced w p q s):=
  ⟨congrArg size,eq_of_le_of_size_eq (hs.supply_lift_le g)⟩
 rw [ee,hs.size_induced rs g,supply,liftCut_sup,slotMod, ← liftCut_inf,
  hs.service_inf g,(hs.rational_service g.lo).liftCut_sat,
  (hs.rational_service g.hi).liftCut_sat,(T.rational_wall g.hi X).liftCut_sat,
  hs.size_service rs g.lo,hs.size_service rs g.hi]
 suffices ((∫ x,(q.mu-p.mu)-(max (x+(w-p.mu)) 0-max (x+(w-q.mu)) 0) ∂(sigma (sat s:A.C)))=0 ↔
   p.mu<q.mu → ∀ᵐ x ∂(sigma (sat s:A.C)),q.mu-w≤x) by
  rw [← this,integral_sub (integrable_const _) ((integrable_sigma_call ..).sub'
   (integrable_sigma_call ..)),integral_sub (integrable_sigma_call ..)
   (integrable_sigma_call ..),integral_const,smul_eq_mul,sigma_univ,rs.mass_sat]
  constructor <;> intro h <;> linarith only [h]
 rcases (Profile.mu_mono g.le).eq_or_lt with e|l
 · simp [e]
 rw [imp_iff_right l,integral_eq_zero_iff_of_nonneg]
 · apply eventually_congr (.of_forall fun x => ?_)
   rw [Pi.zero_apply]
   simp only [max_def]
   split_ifs <;> constructor <;> intro <;> linarith
 · intro x
   simp only [max_def,Pi.zero_apply]
   split_ifs <;> linarith
 · exact (integrable_const _).sub ((integrable_sigma_call ..).sub (integrable_sigma_call ..))
section Limit
omit [Shifts A] [H.Good A]
variable {Y:A.C}
private lemma tail_charge [Bundle Y] {u:Cut Y} (r:Rational u) (v:ℝ):
  Hcut u v-v*size u =
   ∫ z, -min v (-z) ∂(sigma (sat u:A.C)):=by
 rw [← r.H0_sat,H0_eq_integral,mul_comm v, ← r.mass_sat, ← sigma_univ, ← smul_eq_mul,
  ← integral_const, ← integral_sub (integrable_sigma_call ..) (integrable_const _)]
 apply integral_congr_ae (.of_forall fun z => ?_)
 simp only [max_def,min_def]
 split_ifs <;> linarith
private lemma charge_anti [Bundle Y] {u:Cut Y} (r:Rational u):
  Antitone fun v => Hcut u v-v*size u:=by
 intro a b h
 dsimp only
 rw [tail_charge r,tail_charge r]
 exact integral_mono ((integrable_const _).inf (integrable_sigma _).neg).neg
  ((integrable_const _).inf (integrable_sigma _).neg).neg
  (fun z => neg_le_neg (min_le_min h le_rfl))
end Limit
private lemma section_count (hs:T.Core F s) (rs:Rational s) (h:Safe F w p)
  (v:ℝ):
  Hcut (T.service w p s) v =
   ∫ x,Hcut (T.kernel (x+w) p) v ∂(sigma (sat s:A.C)) ∧
  Integrable (fun x => Hcut (T.kernel (x+w) p) v) (sigma (sat s:A.C)):=by
 have:=tensorSlope_good A
 have r:Rational (T.kernel v p.transpose):=
  T.rational_kernel h.reg.transpose.nonneg h.reg.transpose.compact h.reg.transpose.bv
 have eq:
   (fun x => Hcut (T.kernel (x+w) p) v) =
    (fun x => H0 (sat (T.kernel v p.transpose):A.C) (x+w)):=by
  ext
  rw [r.H0_sat, ← T.size_diag _ _ h.reg.transpose.nonneg,
   ← T.size_diag _ _ h.reg.nonneg, ← T.transpose_diag _ _ h.reg.lsc,size_pushCut_mono]
 rw [service,wall,inf_comm,size_reflect hs h.reg, ← (r.tensor rs).H0_sat,
  r.sat_tensor rs, ← H0_iso (asIso (Subobject.tensorπ _ _)),
  H0_iso (β_ _ _),H0_tensor,eq]
 exact ⟨rfl,integrable_H0_tensor ..⟩
private lemma integrable_kernel_degree (T:Tape A) [T.Good] (Y:A.C)
  (h:Safe F w p):
  Integrable (fun x => cutDeg (T.kernel (x+w) p)) (sigma Y):=by
 let a x := -((x+w-p.mu)*p.nu+p.energy)
 have f:Integrable a (sigma Y):=
  ((((integrable_sigma _).add (integrable_const _)).sub (integrable_const _)).mul_const _
   |>.add (integrable_const _)).neg
 apply (f.indicator (measurableSet_Ioi (a:=p.mu-w))).congr
 refine .of_forall fun x => ?_
 dsimp only
 rcases lt_or_ge p.mu (x+w) with l | k
 · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (sub_lt_iff_lt_add.mpr l))]
   exact (neg_eq_iff_eq_neg.mp (T.cutDeg_kernel h.reg.nonneg h.reg.compact h.reg.bv l)).symm
 · rw [(T.kernel_eq_bot_iff _ h.reg.nonneg).mpr k,cutDeg_bot,
    Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_sub_iff_add_le.mpr k))]
lemma Core.service_degree_integral (hs:T.Core F s) (rs:Rational s) (h:Safe F w p):
  cutDeg (T.service w p s) = ∫ x,cutDeg (T.kernel (x+w) p) ∂(sigma (sat s:A.C)):=by
 have r x:Rational (T.kernel (x+w) p):=
  T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv
 have ss:
   (fun x => max (x+(w-p.mu)) 0)=(fun x => size (T.kernel (x+w) p)):=by
  ext
  rw [T.size_kernel _ h.reg.nonneg,add_sub_assoc]
  rfl
 have si:=integrable_sigma_call (sat s:A.C) (w-p.mu)
 rw [ss] at si
 have lim:Tendsto (fun v:ℕ => ∫ x,Hcut (T.kernel (x+w) p) v -
   v*size (T.kernel (x+w) p) ∂(sigma (sat s:A.C))) atTop
   (𝓝 (∫ x,cutDeg (T.kernel (x+w) p) ∂(sigma (sat s:A.C)))):=
  integral_tendsto_of_tendsto_of_antitone
   (fun v => (section_count hs rs h _).2.sub (si.const_mul _))
   (integrable_kernel_degree T _ h)
   (.of_forall fun x => (charge_anti (r x)).comp_monotone Nat.mono_cast)
   (.of_forall fun x => (r x).lim_Hcut.comp tendsto_natCast_atTop_atTop)
 refine tendsto_nhds_unique ((hs.rational_service h).lim_Hcut.comp tendsto_natCast_atTop_atTop)
  (lim.congr (fun v => ?_))
 rw [integral_sub (section_count hs rs h _).2 (si.const_mul _),integral_const_mul,
  ← (section_count hs rs h _).1,Function.comp_apply,hs.size_service rs h,ss]
lemma Core.supply_degree_integral (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q):
  subdeg (T.supply w p q s)-cutDeg (T.wall w q X) =
   ∫ x,cutDeg (T.kernel (x+w) p)-cutDeg (T.kernel (x+w) q) ∂(sigma (sat s:A.C)):=by
 have d:=subdeg_modular (sat (T.service w p s)) (sat (T.wall w q X))
 rw [hs.service_inf g,subdeg_sat,subdeg_sat,subdeg_sat] at d
 rw [supply,integral_sub (integrable_kernel_degree T _ g.lo)
   (integrable_kernel_degree T _ g.hi), ← hs.service_degree_integral rs g.lo,
  ← hs.service_degree_integral rs g.hi]
 linarith only [d]
lemma Core.supply_degree (hs:T.Core F s) (rs:Rational s)
  (g:Inc F w p q) (hp : ∀ᵐ x ∂(sigma (sat s:A.C)),p.mu-w<x)
  (hq : ∀ᵐ x ∂(sigma (sat s:A.C)),q.mu-w≤x):
  subdeg (T.supply w p q s)-cutDeg (T.wall w q X) =
   (cutDeg (T.kernel w p)-cutDeg (T.kernel w q))*size s +
   (q.nu-p.nu)*cutDeg s -
   (sigma (sat s:A.C)).real {q.mu-w}*q.energy:=by
 let d:=cutDeg (T.kernel w p)-cutDeg (T.kernel w q)
 let e:=({q.mu-w}:Set ℝ).indicator (fun _ => q.energy)
 have ep:=T.cutDeg_kernel g.reg.nonneg g.reg.compact g.reg.bv g.lo.lt
 have eq:=T.cutDeg_kernel g.hi.reg.nonneg g.hi.reg.compact g.hi.reg.bv g.hi.lt
 rw [hs.supply_degree_integral rs g]
 trans ∫ x,d+(q.nu-p.nu)*x-e x ∂(sigma (sat s:A.C))
 · apply integral_congr_ae
   filter_upwards [hp,hq] with x xp xq
   have h:=T.cutDeg_kernel g.reg.nonneg g.reg.compact g.reg.bv
    (sub_lt_iff_lt_add.mp xp)
   dsimp only [d,e]
   rcases xq.eq_or_lt with k | k
   · rw [(T.kernel_eq_bot_iff _ g.hi.reg.nonneg).mpr (by linarith only [k]),cutDeg_bot,
      Set.indicator_of_mem (Set.mem_singleton_iff.mpr k.symm)]
     rw [← k] at h ⊢
     linarith only [ep,eq,h]
   · rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp k.ne')]
     linarith only [ep,eq,h,T.cutDeg_kernel g.hi.reg.nonneg g.hi.reg.compact g.hi.reg.bv
      (sub_lt_iff_lt_add.mp k)]
 · have hi:=(integrable_sigma (sat s:A.C)).const_mul (q.nu-p.nu)
   have hi':Integrable (fun x => d+(q.nu-p.nu)*x) (sigma (sat s:A.C)):=(integrable_const _).add hi
   unfold e
   rw [integral_sub hi' ((integrable_const _).indicator
    (measurableSet_singleton _)),integral_add (integrable_const _) hi,
    integral_const_mul, ← deg_eq_integral,integral_const,sigma_univ,rs.mass_sat,
    integral_indicator (measurableSet_singleton _),setIntegral_const]
   rw [smul_eq_mul,mul_comm _ d]
   rfl
lemma Core.wideStart (hs:T.Core F s) (rs:Rational s)
  (g:Inc F w p q) (hi : ∀ᵐ x ∂(sigma (sat s:A.C)),q.mu-w<x):
  Rational (T.induced w p q s)∧T.degreeExcess w p q s=0 ∧
   T.supply w p q s=sat (T.induced w p q s):=by
 have hq:=hi.mono fun _ h => h.le
 have lift:=(hs.full_rank rs g).mpr fun _ => hq
 have r:Rational (T.induced w p q s):=lift ▸ rational_liftCut _
 have d:=hs.supply_degree rs g
  (hi.mono fun _ h => (sub_le_sub_right (Profile.mu_mono g.le) _).trans_lt h) hq
 have z:(sigma (sat s:A.C)).real {q.mu-w}=0:=by
  rw [measureReal_eq_zero_iff]
  exact measure_mono_null (Set.singleton_subset_iff.mpr (lt_irrefl _)) (ae_iff.mp hi)
 rw [z] at d
 have ub:=hs.degreeExcess_nonpos rs g r
 have lb:=subdeg_le_cutDeg (T.supply w p q s)
 rw [lift] at lb
 unfold degreeExcess at ub ⊢
 refine ⟨r,by linarith only [d,lb,ub], ?_⟩
 have e:=saturated_of_cutDeg_le (S:=T.supply w p q s) (by
  rw [lift]; linarith only [d,ub])
 rw [← lift,e.sat_liftCut]
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
structure Concert (F:Level) where
 boxes:ℕ → FreqBox
 thin:ThinBox 0 boxes
 start : ∀ n,(boxes n).x=0
 shrinking:Antitone (fun n ↦ (boxes n).len)
namespace Concert
instance:Nonempty (Concert F):=⟨{
 boxes:=FreqBox.testBox 0
 thin:=FreqBox.testBox_thin 0
 start:=FreqBox.testBox_x 0
 shrinking:=by
  intro m n h
  simp only [FreqBox.testBox_len]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by gcongr)
}⟩
variable (J:Concert F)
def beat (n:ℕ):=(J.boxes n).pulse F 1
def m (n:ℕ):=(J.beat n).mu
lemma regular (n):(J.beat n).Regular F:=
 ⟨FreqBox.lsc_pulse .., FreqBox.bv_pulse _ _ _,FreqBox.atLevel_pulse _ _ _⟩
lemma pos (n):0<J.m n:=FreqBox.mu_pulse_pos ..
lemma tendsto:Tendsto J.m atTop (𝓝 0):=
 J.thin.tendsto_mu_pulse F 1
lemma within {δ:ℝ} (hδ:0<δ) : ∀ᶠ n in atTop,(J.beat n).Within F 1 δ:=by
 simpa [beat] using J.thin.within_pulse (z:=1) F hδ
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma spoken (n):T.Spoken (J.beat n):=T.spoken_pulse ..
lemma echo (n):T.Echo (J.beat n):=(J.spoken T n).toEcho
lemma mass_slot (a n):P2.H.mass (T.slot a (J.beat n))=J.m n:=(J.echo T n).mass_slot a
lemma iso {n:ℕ} {a:ℝ} (h:J.m n<a):IsIso (T.toSlot a (J.beat n)):=by
 let r:=J.regular n
 have g:T.AffineSlot (J.beat n) (J.beat n).energy:=
  { (J.echo T n) with affine:=T.cutDeg_kernel r.nonneg r.compact r.bv }
 exact g.iso_toSlot h
lemma dev {a:ℝ} (ha:0<a):
  Tendsto (fun n =>
   let S:=T.slot a (J.beat n)
   (H0 S (-a)+H1 S (-a))/J.m n) atTop (𝓝 0):=by
 apply (T.tendsto_deviation_face_single F 1 J.thin ha).congr'
 filter_upwards [J.tendsto.eventually (gt_mem_nhds ha)] with n hn
 dsimp only
 have:=J.iso T hn
 let e:=asIso (T.toSlot a (J.beat n))
 rw [← H0_iso e, ← H1_iso e]
 simp [m,beat,kernel_pulse,FreqBox.width_pole_single,FreqBox.mu_pulse]
lemma little {a ε:ℝ} (ha:0<a) (hε:0<ε):
  ∀ᶠ n in atTop,H0 (T.slot a (J.beat n)) (-a)≤ε*J.m n:=by
 filter_upwards [(J.dev T ha).eventually (ge_mem_nhds hε)] with n hn
 exact (le_add_of_nonneg_right (H1_nonneg _ _)).trans ((div_le_iff₀ (J.pos n)).mp hn)
end Concert
variable (T:Tape A) {a b e:ℝ}
def Bleed (W:Cut (T.obj a ⊗ X)) (L:Subobject X) (p:Profile) (e:ℝ):Prop:=
 GapLE ((sat W).push (T.eval a p ▷ X)) (Subobject.tensor ⊤ L) e
structure Reads (F:Level) (W:Cut (T.obj a ⊗ X)) (L:Subobject X):Prop where
 clear:Clear W
 leak (J:Concert F) : ∀ ε>0, ∀ᶠ n in atTop,T.Bleed W L (J.beat n) (ε*J.m n)
variable {T} {W W':Cut (T.obj a ⊗ X)} {p:Profile} {L L':Subobject X}
lemma Bleed.mono (h:T.Bleed W L p e) (c:Clear W) (c':Clear W') (hw:W'≤W) (hL:L≤L'):
  T.Bleed W' L' p e:=
 GapLE.mono h (Subobject.push_mono _ (c'.rational.sat_mono c.rational hw))
  (Subobject.tensor_mono le_rfl hL)
lemma Bleed.weaken (h:T.Bleed W L p e) {e'} (he:e≤e'):
  T.Bleed W L p e':=GapLE.weaken h he
lemma Reads.top (c:Clear W):T.Reads F W ⊤:=by
 refine ⟨c,fun J ε hε ↦ Eventually.of_forall fun n ↦ ?_⟩
 apply GapLE.weaken _ (mul_pos hε (J.pos n)).le
 apply GapLE.of_le
 simp
lemma Reads.mono (h:T.Reads F W L) (c:Clear W') (hw:W'≤W) (hl:L≤L'):
  T.Reads F W' L':=
 ⟨c,fun J ε hε ↦ (h.leak J ε hε).mono fun _ hi ↦ hi.mono h.clear c hw hl⟩
lemma top_tensor_fmap (X:A.C) [Bundle X] (M:Subobject Y):
  Subobject.tensor (⊤:Subobject X) M=M.fmap (tensorLeft X):=by
 rw [top_tensor_image]; rfl
lemma top_tensor_inf (Y:A.C) [Bundle Y] (L L':Subobject X):
  Subobject.tensor (⊤:Subobject Y) (L⊓L') =
   Subobject.tensor ⊤ L⊓Subobject.tensor ⊤ L':=by
 simp only [top_tensor_fmap,Subobject.fmap_inf]
lemma top_tensor_pull (Z:A.C) [Bundle Z] (L:Subobject X) (f:Y ⟶ X):
  Subobject.tensor (⊤:Subobject Z) (L.pull f) =
   (Subobject.tensor ⊤ L).pull (Z ◁ f):=by
 simp only [top_tensor_fmap,Subobject.fmap_pull]
 rfl
lemma Bleed.inf {e'} (h:T.Bleed W L p e) (k:T.Bleed W' L' p e') (c:Clear W) (c':Clear W'):
  T.Bleed (W⊓W') (L⊓L') p (e+e'):=by
 rw [Bleed,c.rational.sat_inf c'.rational,top_tensor_inf]
 exact (GapLE.inf h k).mono (le_inf (Subobject.push_mono _ inf_le_left)
  (Subobject.push_mono _ inf_le_right)) le_rfl
lemma Bleed.sup [Neutral X] [T.Base] {e'} (h:T.Bleed W L p e) (k:T.Bleed W' L' p e')
  (c:Clear W) (c':Clear W'):
  T.Bleed (W⊔W') (L⊔L') p (e+e'):=by
 rw [Bleed,c.sat_sup c',Subobject.tensor_sup,Subobject.push_sup]
 exact GapLE.sup h k
lemma Bleed.pull (h:T.Bleed W L p e) (c:Clear W) (f:Y ⟶ X):
  T.Bleed (pullCut (_ ◁ f) W) (L.pull f) p e:=by
 rw [Bleed,c.rational.sat_pull,top_tensor_pull, ← gapLE_push_iff, ← Subobject.push_comp,
  ← whisker_exchange,Subobject.push_comp]
 apply GapLE.mono h _ le_rfl
 exact Subobject.push_mono _ (Subobject.push_pull_le ..)
section
variable [Neutral X] [T.Base]
lemma Reads.inf (h:T.Reads F W L) (k:T.Reads F W' L'):
  T.Reads F (W⊓W') (L⊓L'):=by
 refine ⟨h.clear.inf k.clear,fun J ε hε ↦ ?_⟩
 filter_upwards [h.leak J _ (half_pos hε),k.leak J _ (half_pos hε)] with n hn kn
 exact (hn.inf kn h.clear k.clear).weaken (by linarith)
lemma Reads.sup (h:T.Reads F W L) (k:T.Reads F W' L'):
  T.Reads F (W⊔W') (L⊔L'):=by
 refine ⟨h.clear.sup k.clear,fun J ε hε ↦ ?_⟩
 filter_upwards [h.leak J _ (half_pos hε),k.leak J _ (half_pos hε)] with n hn kn
 exact (hn.sup kn h.clear k.clear).weaken (by linarith)
lemma Reads.pull [Neutral Y] (h:T.Reads F W L) (f:Y ⟶ X):
  T.Reads F (pullCut (_ ◁ f) W) (L.pull f):=
 ⟨h.clear.pull _,fun J ε hε ↦ (h.leak J ε hε).mono fun _ hn ↦ hn.pull h.clear f⟩
end
private lemma tensor_reflect (f:Y ⟶ Z) {d:Depth A} (hf:IsIso (d.redMap f))
  (h:d.down X≤L):
  (Subobject.tensor ⊤ L).pull (f ▷ X)=Subobject.tensor ⊤ L:=by
 have hk:=(d.kills_quot_iff L).mpr h
 have:=hk.isIso_π_whiskerRight Y
 have:=hk.isIso_π_whiskerRight Z
 have:IsIso (f ▷ L.quot):=by
  refine IsIso.of_isIso_fac_right (f:=d.π Z ▷ L.quot)
   (h:=(d.π Y ▷ L.quot) ≫ (d.redMap f ▷ L.quot)) ?_
  rw [← comp_whiskerRight, ← comp_whiskerRight,d.π_redMap]
 rw [top_tensor_kernel, ← Subobject.kernel_comp, ← whisker_exchange,Subobject.kernel_comp,
  Subobject.kernel_eq_bot_iff.mpr inferInstance,Subobject.pull_bot,top_tensor_kernel]
variable [Shifts A] [H.Good A] [T.Good] {V:Cut (T.obj b ⊗ X)}
lemma Bleed.pull_radix (h:T.Bleed V L p e) (c:Clear V) (hp:T.Spoken p)
  (r:Nat.Primes) (hab:a≤b) {d:Depth A}
  (off : ∀ D,d.Coprm (A.shiftP r D)) (hd:d.down X≤L):
  T.Bleed (pullCut (T.radix r a b ▷ X) V) L p e:=by
 rw [Bleed,c.rational.sat_pull, ← tensor_reflect _ (hp.iso_red_slotRadix r hab off) hd,
  ← gapLE_push_iff, ← Subobject.push_comp, ← comp_whiskerRight,hp.eval_slotRadix r hab,
  comp_whiskerRight,Subobject.push_comp]
 apply GapLE.mono h _ le_rfl
 exact Subobject.push_mono _ (Subobject.push_pull_le ..)
variable [Neutral X]
lemma Reads.pull_radix (h:T.Reads F V L) (r:Nat.Primes) (hab:a≤b) {d:Depth A}
  (off : ∀ D,d.Coprm (A.shiftP r D)) (hd:d.down X≤L):
  T.Reads F (pullCut (T.radix r a b ▷ X) V) L:=
 ⟨h.clear.pull _,fun J ε hε ↦ (h.leak J ε hε).mono fun n hn ↦
  hn.pull_radix h.clear (J.spoken T n) r hab off hd⟩
lemma Reads.push_radix (h:T.Reads F W L) (r:Nat.Primes) (hab:a≤b):
  T.Reads F (pushCut (T.radix r a b ▷ X) W) L:=by
 refine ⟨h.clear.push _,fun J ε hε ↦ ?_⟩
 filter_upwards [h.leak J ε hε] with n hn
 rw [Bleed,h.clear.sat_push, ← Subobject.push_comp, ← comp_whiskerRight,
  ← (J.echo T n).eval_slotRadix r hab,comp_whiskerRight,Subobject.push_comp]
 apply (GapLE.push hn _).mono le_rfl
 rw [Subobject.push_tensor_whiskerRight]
 exact Subobject.tensor_mono le_top le_rfl
end BSD.P2.Tape
end CurveBSD
end
end
