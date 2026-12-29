import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B012
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- OAI.NumberTheory.RankCircuits.Place.Weak
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
omit [NumberField K] in
section
lemma cp_p_lt (p:Nat.Primes): ‖(p.val:Cp p)‖ < 1:=cp_norm_nat_lt.mpr dvd_rfl
abbrev FinPlace.av (v:FinPlace K):AbsoluteValue K ℝ:=(Place.fin v).abs
lemma FinPlace.nontriv (v:FinPlace K):v.av.IsNontrivial:=by
 have h:v.av v.1.val < 1:=by simpa [av] using cp_p_lt v.1
 exact ⟨_,fun hz=>by
   have hz':=congrArg v.2 hz
   simp [v.1.prop.ne_zero] at hz',h.ne⟩
lemma FinPlace.prime_eq {v w:FinPlace K} (h:v.av.IsEquiv w.av):v.1=w.1:=by
 have h:w.av v.1.val < 1:=h.lt_one_iff.mp (by simp [av,cp_p_lt])
 rw [av,Place.fin_abs,map_natCast,cp_norm_nat_lt] at h
 exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h).symm)
lemma FinPlace.av_eq {v w:FinPlace K} (h:v.av.IsEquiv w.av):v.av=w.av:=by
 have h':=prime_eq h
 obtain ⟨c,_,hc⟩:=AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
 have e:=congrFun hc (v.1.val:K)
 simp only [av,Place.fin_abs,map_natCast] at e
 rw [h'] at e
 have hp:0 < ‖(w.1.val:Cp w.1)‖:=norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
 have:c=1:=by
   apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
   rw [← Real.log_rpow hp,e,one_mul]
 subst c
 ext x;simpa using congrFun hc x
lemma weak_basic (s:Finset (FinPlace K)) (b:s → K)
   (hb:∀ v w:s,v.val.av=w.val.av → b v=b w)
   (r:s → ℝ) (hr:∀ v,0 < r v):
   ∃ x,∀ v,v.val.av (x - b v) < r v:=by
 let f (v:s):=v.val.av
 let g:=fun v=>Set.rangeFactorization f v
 let S:=Set.range f
 let X:=(u:S) → WithAbs u.val
 let U:Set X:= ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v)) < r v}
 have ho:IsOpen U:=isOpen_iInter_of_finite fun _=>
   isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
 have hg:Function.Surjective g:=Set.rangeFactorization_surjective
 have hx:U.Nonempty:=by
   choose j hj using hg
   refine ⟨fun u=>WithAbs.toAbs _ (b (j u)),Set.mem_iInter.mpr fun v=>?_⟩
   rw [Set.mem_ofPred_eq]
   beta_reduce
   rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))),dist_self]
   exact hr _
 have hd:DenseRange (algebraMap K X):=AbsoluteValue.denseRange_algebraMap_pi
   (by rintro ⟨_,v,rfl⟩;exact FinPlace.nontriv _)
   (by rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ hn he;exact hn (Subtype.ext (FinPlace.av_eq he)))
 obtain ⟨x,hx⟩:=hd.exists_mem_open ho hx
 refine ⟨x,fun v=>?_⟩
 have h:=Set.mem_iInter.mp hx v
 rw [Set.mem_ofPred_eq,dist_eq_norm_sub] at h
 exact h
end
lemma cp_norm_int_le_one (p:Nat.Primes) (z:ℤ): ‖(z:Cp p)‖ ≤ 1:=
 cp_norm_int .. ▸ Padic.norm_int_le_one _
lemma cp_norm_int_lt (p:Nat.Primes) (z:ℤ): ‖(z:Cp p)‖ < 1 ↔ (p.val:ℤ) ∣ z:=by
 rw [lt_iff_le_and_ne,eq_true (cp_norm_int_le_one _ _),true_and,ne_eq,cp_norm_int_unit,not_not]
def finRad (s:Finset Nat.Primes):ℤ:= ∏ q ∈ s,q.val
lemma finRad_ne (s:Finset Nat.Primes):finRad s ≠ 0:=
 Finset.prod_ne_zero_iff.mpr fun q _=>by exact_mod_cast q.prop.ne_zero
lemma p_dvd_rad (s:Finset Nat.Primes):(p.val:ℤ) ∣ finRad s ↔ p ∈ s:=by
 rw [finRad,(Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
 constructor
 · rintro ⟨q,hq,h⟩
   have:p=q:=Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
   rwa [this]
 · exact fun h=>⟨p,h,dvd_rfl⟩
omit [NumberField K] in
lemma FinPlace.int_le (v:FinPlace K) (z:ℤ):v.av z ≤ 1:=by simp [av,cp_norm_int_le_one]
omit [NumberField K] in
lemma FinPlace.ultra (v:FinPlace K) (x y:K):v.av (x + y) ≤ max (v.av x) (v.av y):=by
 simp only [av,Place.fin_abs,map_add]
 exact IsUltrametricDist.norm_add_le_max ..
open Topology
lemma exists_rad_pow (s:Finset Nat.Primes) (r:FinPlace K → ℝ) (hr:∀ v,0 < r v) (x:K):
   ∃ n:ℕ,∀ v:FinPlace K,v.1 ∈ s → v.av (↑(finRad s ^ n:ℤ) * x) < r v:=by
 suffices h:∀ᶠ n:ℕ in atTop,∀ v ∈ finPlaces K s,v.av (↑(finRad s ^ n:ℤ) * x) < r v by
   simpa only [mem_finPlaces] using h.exists
 rw [eventually_all_finset]
 intro v hv
 have h:v.av (finRad s) < 1:=by
   rw [FinPlace.av,Place.fin_abs,map_intCast,cp_norm_int_lt,p_dvd_rad]
   exact (mem_finPlaces ..).mp hv
 have t:=(tendsto_pow_atTop_nhds_zero_of_lt_one (v.av.nonneg _) h).mul_const (v.av x)
 rw [zero_mul] at t
 simpa only [map_mul,Int.cast_pow,map_pow] using t.eventually_lt_const (hr v)
lemma out_finset {α:Type*} {P:α → Prop} (h:∀ᶠ a in cofinite,P a):
   ∃ s:Finset α,∀ a,a ∉ s → P a:=by
 rw [eventually_cofinite] at h
 exact ⟨h.toFinset,by simp⟩
lemma cofinite_av_le (x:K):∀ᶠ v:FinPlace K in cofinite,v.av x ≤ 1:=
 (cofinite_place _).mp (cofinite_abs_le_one x)
lemma clear_outside (s:Finset Nat.Primes) (x:K) (r:FinPlace K → ℝ) (hr:∀ v,0 < r v):
   ∃ z:ℤ,(∀ p ∈ s, ‖(z:Cp p)‖ =1) ∧
     (∀ v:FinPlace K,v.1 ∈ s → v.av (z * x - x) < r v) ∧
     (∀ v:FinPlace K,v.1 ∉ s → v.av (z * x) ≤ 1):=by
 classical
 obtain ⟨S,hS⟩:=out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
 let t:=S \ s
 obtain ⟨n,hn⟩:=exists_rad_pow s r hr x
 obtain ⟨m,hm⟩:=exists_rad_pow t (fun _=>1) (by simp) x
 have h:IsCoprime (finRad s) (finRad t):=
   IsCoprime.prod_left fun p hp=>
     (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad,t,hp])
 obtain ⟨a,b,e⟩:IsCoprime (finRad s^(n+1)) (finRad t^m):=h.pow
 refine ⟨b * finRad t^m, ?_, ?_, ?_⟩
 · intro p hp
   rw [cp_norm_int_unit]
   intro hd
   apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
   rw [← e,pow_succ]
   exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
 · intro v hv
   have hz:b * finRad t ^ m=1 + (-a * finRad s) * finRad s^n:=by linear_combination e
   rw [hz,Int.cast_add,Int.cast_one,add_mul,one_mul,add_sub_cancel_left,
     Int.cast_mul,mul_assoc,map_mul]
   exact lt_of_le_of_lt (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)) (hn v hv)
 · intro v hv
   by_cases h:v.1 ∈ S
   · rw [Int.cast_mul,mul_assoc,map_mul]
     exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hm v (Finset.mem_sdiff.mpr ⟨h,hv⟩)).le
   · rw [map_mul]
     exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hS _ h _)
lemma clear_p (x:K) (hx:∀ v:FinEmb K p, ‖v x‖ ≤ 1):
   ∃ z:ℤ, ‖(z:Cp p)‖ =1 ∧ IsIntegral ℤ (z * x):=by
 obtain ⟨z,hz,_,hh⟩:=clear_outside {p} x (fun _=>1) (by simp)
 have hu:=hz p (by simp)
 refine ⟨z,hu,integral_of_fin fun q w=>?_⟩
 by_cases h:q=p
 · subst q;simpa [norm_mul,hu] using hx w
 · exact hh ⟨q,w⟩ (by simpa)
lemma weak_finite (s:Finset Nat.Primes) (b:FinPlace K → K)
   (hb:∀ v w:FinPlace K,v.1 ∈ s → w.1 ∈ s → v.av=w.av → b v=b w)
   (r:FinPlace K → ℝ) (hr:∀ v,0 < r v):
   ∃ x,(∀ v:FinPlace K,v.1 ∈ s → v.av (x - b v) < r v) ∧
     ∀ v:FinPlace K,v.1 ∉ s → v.av x ≤ 1:=by
 obtain ⟨x,hx⟩:=weak_basic (finPlaces K s) (fun v=>b v) (fun v w=>
   hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v=>r v)
   (fun _=>hr _)
 obtain ⟨z,_,h,hh⟩:=clear_outside s x r hr
 refine ⟨z * x,fun v hv=>?_,hh⟩
 rw [← sub_add_sub_cancel (z * x) x]
 exact lt_of_le_of_lt (v.ultra ..) (max_lt (h v hv) (hx ⟨v,(mem_finPlaces ..).mpr hv⟩))
lemma weak_fin (b:FinPlace K → K)
   (hb:∀ v w:FinPlace K,v.av=w.av → b v=b w)
   (r:FinPlace K → ℝ) (hr:∀ v,0 < r v)
   (hc:∀ᶠ v in cofinite,b v=0 ∧ r v=1):
   ∃ x,∀ v,v.av (x - b v) ≤ r v:=by
 obtain ⟨s,hs⟩:=out_finset ((cofinite_finPlace _).mp hc)
 obtain ⟨x,h,h'⟩:=weak_finite s b (fun v w _ _=>hb v w) r hr
 refine ⟨x,fun v=>?_⟩
 by_cases hv:v.1 ∈ s
 · exact (h v hv).le
 · have hv' :b v=0 ∧ r v=1:=hs _ hv _
   simpa [hv'.1,hv'.2] using h' v hv
abbrev padAV (v:FinEmb K p):AbsoluteValue K ℝ:=FinPlace.av ⟨p,v⟩
lemma weak_int (b:FinEmb K p → K) (hb:∀ v w,padAV v=padAV w → b v=b w)
   (h:∀ v:FinEmb K p, ‖v (b v)‖ ≤ 1) (r:FinEmb K p → ℝ) (hr:∀ v:FinEmb K p,0 < r v):
   ∃ x:𝓞 K,∀ v:FinEmb K p, ‖v x - v (b v)‖ < r v:=by
 classical
 let t (v:FinPlace K):=if hv:v.1=p then b (hv ▸ v.2) else 0
 let s (v:FinPlace K):=if hv:v.1=p then min (r (hv ▸ v.2)) 1 else 1
 obtain ⟨x,hx,hx'⟩:=weak_finite {p} t (by
   rintro ⟨q,v⟩ ⟨u,w⟩ hq hu he
   simp at hq hu
   subst q u
   simpa [t] using hb v w he) s (by intro v;unfold s;split <;> simp [hr])
 have hv (v:FinEmb K p): ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1:=by
   simpa [FinPlace.av,t,s] using hx ⟨p,v⟩ (by simp)
 refine ⟨⟨x,integral_of_fin fun q w=>?_⟩,fun v=>(hv v).1⟩
 by_cases hq:q=p
 · subst q
   rw [← sub_add_cancel (w x) (w (b w))]
   exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
 · exact hx' ⟨_,w⟩ (by simpa)
lemma weak_single (v:FinEmb K p) (x:K) (hx: ‖v x‖ ≤ 1)
   (r:FinEmb K p → ℝ) (hr:∀ w,0 < r w):
   ∃ y:𝓞 K,(∀ w:FinEmb K p,padAV w=padAV v → ‖w y - w x‖ < r w) ∧
     ∀ w:FinEmb K p,padAV w ≠ padAV v → ‖w y‖ < r w:=by
 classical
 obtain ⟨y,hy⟩:=weak_int (fun w=>if padAV w=padAV v then x else 0)
   (by intros _ _ h;rw [h]) (by
     intro w;split
     · rename_i h
       change padAV w x ≤ 1;rw [h];exact hx
     · simp) r hr
 exact ⟨y,(by intros w h;simpa [h] using hy w),by intros w h;simpa [h] using hy w⟩
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.WFlags.Rich
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {W:Curve C H t} [C.Compact]
variable {I:NSA.Obj.{3}} {A:I → C.Obj} {B:I → HPrime → H.Obj}
 {x:∀ i,W.Bundle (A i) (B i)} {F:∀ i,(A i).Flag} {k:I → t.Speed}
set_option synthInstance.maxSize 2048 in
lemma reward_dg (h:Petit A) (b:Petit B) (l:Petit x)
   (f:Richly F) (s:Petit k):
   Reward (fun i=>(x i).dg (F i) (k i)):=by
 refine Flag.reward_lift (g:=fun i U=>(x i).d U (k i)) f
   (fun _ r hr _ u=>reward_d (h.pull r hr) (b.pull r hr) (l.pull r hr) u (s.pull r hr)) ?_ ?_
 · have e:Petit (fun i=>(x i).vol (k i)):=by
     refine ⟨legal_fun (fun _ _ u=>(((legal_vol.map (h.legal.map u)).app
       (b.legal.map u)).app (l.legal.map u)).app (s.legal.map u)),
       (h.small.and (b.small.and (l.small.and s.small))).mp ?_⟩
     have aux {X Y:C.Obj} {X' Y':HPrime→H.Obj} {a:W.Bundle X X'} {b:W.Bundle Y Y'}
         {u v:t.Speed} (h:HEq X Y) (e:HEq X' Y') (k:HEq a b) (w:HEq u v):
         HEq (a.vol u) (b.vol v):=by
       cases eq_of_heq h;cases eq_of_heq e;cases eq_of_heq k;cases eq_of_heq w;rfl
     exact fun _ _ ⟨d,g,m,n⟩=>aux d g m n
   exact e.global.twoWay
 · simp only [d_bot];exact TwoWay.const _
end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
end
end
-- OAI.NumberTheory.RankCircuits.Place.Residue
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
open IsLocalRing
abbrev cpRes (p:Nat.Primes):=ResidueField (cpInt p)
abbrev cpRed (p:Nat.Primes):=residue (cpInt p)
lemma cpRed_zero (x:cpInt p):cpRed p x=0 ↔ ‖(x:Cp p)‖ < 1:=by
 rw [residue_eq_zero_iff, ← not_iff_not,notMem_maximalIdeal,not_lt]
 constructor
 · rintro ⟨u,rfl⟩
   let y:cpInt p:= ↑(u⁻¹)
   calc
     (1:ℝ)= ‖(↑((↑u:cpInt p) * y):Cp p)‖:=by simp [y]
     _ ≤ _:=by
       change ‖(↑(↑u:cpInt p):Cp p) * y‖ ≤ _
       rw [norm_mul]
       exact mul_le_of_le_one_right (norm_nonneg _) y.prop
 · intro hx
   refine isUnit_iff_exists_inv.mpr ⟨⟨(x:Cp p)⁻¹, ?_⟩,Subtype.ext ?_⟩
   · show ‖_‖ ≤ 1;rw [norm_inv]
     exact inv_le_one_of_one_le₀ hx
   · exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))
lemma cpRed_eq (x y:cpInt p):cpRed p x=cpRed p y ↔ ‖(x:Cp p) - y‖ < 1:=by
 rw [← sub_eq_zero, ← map_sub,cpRed_zero];rfl
scoped instance cpResChar (p:Nat.Primes):CharP (cpRes p) p.val:=by
 rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p),cpRed_zero]
 simpa using cp_p_lt p
def cpIntEmb (v:FinEmb K p):𝓞 K →+* cpInt p:=
 (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)
def cpResEmb (v:FinEmb K p):𝓞 K →+* cpRes p:=(cpRed p).comp (cpIntEmb v)
def padCenter (v:FinEmb K p):Ideal (𝓞 K):=RingHom.ker (cpResEmb v)
omit [NumberField K] in
section
lemma mem_padCenter (v:FinEmb K p) (x:𝓞 K):x ∈ padCenter v ↔ ‖v x‖ < 1:=
 cpRed_zero (cpIntEmb v x)
lemma cpResEmb_eq (v:FinEmb K p) (x y:𝓞 K):
   cpResEmb v x=cpResEmb v y ↔ ‖v x - v y‖ < 1:=
 cpRed_eq _ _
end
def padBase (p:Nat.Primes):Ideal ℤ:=Ideal.span {(p.val:ℤ)}
lemma padBase_ne (p:Nat.Primes):padBase p ≠ ⊥:=by simp [padBase,p.prop.ne_zero]
scoped instance (p:Nat.Primes):(padBase p).IsMaximal:=by
 apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
 have h:=Nat.prime_iff_prime_int.mp p.prop
 exact (Ideal.span_singleton_prime h.ne_zero).mpr h
omit [NumberField K] in
scoped instance (v:FinEmb K p):(padCenter v).LiesOver (padBase p):=by
   constructor
   ext x
   simp [padBase,Ideal.mem_span_singleton,mem_padCenter,cp_norm_int_lt]
lemma padCenter_ne (v:FinEmb K p):padCenter v ≠ ⊥:=
 Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _
scoped instance (v:FinEmb K p):(padCenter v).IsMaximal:=
 Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)
lemma padCenter_eq {v w:FinEmb K p}:padCenter v=padCenter w ↔ padAV v=padAV w:=by
 constructor
 · intro h
   by_contra hn
   obtain ⟨y,hy,hy'⟩:=weak_single w 1 (by simp) (fun _=>1) (by simp)
   have hm:y ∈ padCenter w:=h ▸ (mem_padCenter v y).mpr (hy' v hn)
   have a:cpResEmb w y=cpResEmb w 1:=(cpResEmb_eq ..).mpr (hy w rfl)
   have b:cpResEmb w y=0:=hm
   simp [a] at b
 · intro h;ext x;rw [mem_padCenter,mem_padCenter]
   exact iff_of_eq (congrArg (fun (u:AbsoluteValue K ℝ)=>u x < 1) h)
lemma padCongr_norm {v w:FinEmb K p} {n:ℕ} (hn:n ≠ 0)
   (h:∀ x:𝓞 K, ‖w x - v x ^ n‖ < 1):padAV w=padAV v:=by
 rw [← padCenter_eq];ext x
 have e:cpResEmb w x=cpResEmb v x ^ n:=by
   rw [← map_pow,cpResEmb,cpResEmb,RingHom.comp_apply,RingHom.comp_apply,cpRed_eq]
   change ‖w x - v (↑(x ^ n):K)‖ < 1
   simpa using h x
 change cpResEmb w x=0 ↔ cpResEmb v x=0
 simp [e,hn]
lemma padCongr_ext {v w:FinEmb K p} {n:ℕ} (hn:n ≠ 0)
   (h:∀ x:𝓞 K, ‖w x - v x ^ n‖ < 1)
   (x:K) (hx: ‖v x‖ ≤ 1):
   ‖w x - v x ^ n‖ < 1:=by
 have e:=padCongr_norm hn h
 obtain ⟨y,hy,_⟩:=weak_single v x hx (fun _=>1) (by simp)
 let a:cpInt p:=⟨v x,hx⟩
 let b:cpInt p:=⟨w x,show padAV w x ≤ 1 by rw [e];exact hx⟩
 have h₁:=(cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
 have h₂:=(cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
 apply (cpRed_eq b (a^n)).mp
 rw [map_pow, ← h₁, ← h₂, ← map_pow,cpRed_eq]
 exact h y
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Place.Trace
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace PadTrace
abbrev Index (K:Type*) [Field K] [NumberField K]:=Free.ChooseBasisIndex ℤ (𝓞 K)
lemma cross (y:Index K → K):
   (Matrix.of fun i j=>Algebra.traceForm ℚ K (integralBasis K i) (y j)).det=
     discr K * ((integralBasis K).toMatrix y).det:=by
 rw [coe_discr,Algebra.discr, ← Matrix.det_mul]
 congr 1
 ext i j
 simp only [Matrix.of_apply,Matrix.mul_apply,Algebra.traceMatrix_apply,Basis.toMatrix_apply]
 conv=>lhs;rw [← (integralBasis K).sum_repr (y j)]
 simp only [map_sum,map_smul,smul_eq_mul]
 exact Finset.sum_congr rfl fun _ _=>mul_comm ..
lemma coord_int_le (p:Nat.Primes) (x:𝓞 K) (i:Index K):
   ‖((integralBasis K).repr x i:Cp p)‖ ≤ 1:=by
 change ‖((integralBasis K).repr (algebraMap _ _ x) i:Cp p)‖ ≤ 1
 rw [integralBasis_repr_apply,eq_intCast,Rat.cast_intCast]
 exact cp_norm_int_le_one ..
lemma coord_le {x:K} (hx:∀ v:FinEmb K p, ‖v x‖ ≤ 1) (i:Index K):
   ‖((integralBasis K).repr x i:Cp p)‖ ≤ 1:=by
 obtain ⟨z,hz,h⟩:=clear_p _ hx
 have h' : ‖((integralBasis K).repr (z * x) i:Cp p)‖ ≤ 1:=coord_int_le p ⟨_,h⟩ i
 rw [← zsmul_eq_mul,map_zsmul,Finsupp.smul_apply,zsmul_eq_mul,Rat.cast_mul,
   Rat.cast_intCast,norm_mul,hz,one_mul] at h'
 exact h'
lemma det_le {ι:Type*} [Fintype ι] [DecidableEq ι] (M:Matrix ι ι ℚ)
   (h:∀ i j, ‖(M i j:Cp p)‖ ≤ 1): ‖(M.det:Cp p)‖ ≤ 1:=by
 let N:=Matrix.of fun i j=>(⟨_,h i j⟩:cpInt p)
 change ‖Rat.castHom (Cp p) M.det‖ ≤ 1
 rw [RingHom.map_det]
 change ‖((algebraMap (cpInt p) (Cp p)).mapMatrix N).det‖ ≤ 1
 rw [← RingHom.map_det]
 exact N.det.prop
def IsDual (p:Nat.Primes) (y:K):Prop:=
 ∀ x:𝓞 K, ‖(Algebra.trace ℚ K (x * y):Cp p)‖ ≤ 1
lemma dual_norm {y:K} (h:IsDual p y):
   ‖(discr K:Cp p)‖ * ‖(Algebra.norm ℚ y:Cp p)‖ ≤ 1:=by
 let b:=integralBasis K
 let z i:=y * b i
 have hm:b.toMatrix z=Algebra.leftMulMatrix b y:=by
   ext;rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply];rfl
 rw [← norm_mul, ← Rat.cast_intCast, ← Rat.cast_mul,Algebra.norm_eq_matrix_det b,
   ← hm, ← cross]
 apply det_le
 intro i j
 rw [Matrix.of_apply,Algebra.traceForm_apply,show integralBasis K i * z j=b i * b j * y by
     dsimp [z,b];ring]
 simp only [b,integralBasis_apply]
 exact h (RingOfIntegers.basis K i * RingOfIntegers.basis K j)
lemma basis_dual (p:Nat.Primes) (i:Index K):
   IsDual p ((integralBasis K).traceDual i):=by
 intro x
 rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply,Basis.traceDual_traceDual]
 exact coord_int_le ..
lemma discr_lb (p:Nat.Primes) (a:ℚ)
   (h:∀ y:K,IsDual p y → ∀ v:FinEmb K p, ‖v (a • y)‖ ≤ 1):
   ‖(a:Cp p)‖ ^ finrank ℚ K ≤ ‖(discr K:Cp p)‖:=by
 let b:=integralBasis K
 let y i:=a • b.traceDual i
 have e:=cross y
 have mat:(Matrix.of fun i j=>Algebra.traceForm ℚ K (integralBasis K i) (y j))=a • 1:=by
   ext
   rw [Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply]
   unfold y b
   rw [map_smul,Algebra.traceForm_apply,Basis.trace_mul_traceDual]
 rw [mat,Matrix.det_smul,Matrix.det_one,mul_one, ← finrank_eq_card_basis b] at e
 rw [← norm_pow, ← Rat.cast_pow,e,Rat.cast_mul,Rat.cast_intCast,norm_mul]
 apply mul_le_of_le_one_right (norm_nonneg _)
 exact det_le _ fun i j=>coord_le (h _ (basis_dual p j)) i
end PadTrace
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Angular
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
namespace Param
def diagTest:Param:=⟨-1,1,0,0⟩
structure Profile (r:ℝ) (F:Param → Param → ℝ → ℝ):Prop where
 shear:∀ p q k u,F (p.shear k) (q.shear k) u=F p q u
 stretch:∀ p q t,1 ≤ t → ∀ u,F p (p.chord q t) (t*u)=t * F p q u
 lip:∀ p q p' q' u, |F p q u - F p' q' u| ≤ ρ r p p' + ρ r q q'
def run (t:ℝ):Param:=⟨-t,t,0,0⟩
lemma run_eq (t):run t=chord (y 0) diagTest t:=by
 simp [run,chord,y,diagTest,row,SPD.chord_hv,ofRow]
variable {r:ℝ} {F:Param → Param → ℝ → ℝ}
private lemma speeds (u v:Vec) (hn:u.1 ≠ v.1)
   (hs: ∑ k,u.1 k= ∑ k,v.1 k):
   ∃ i j,i ≠ j ∧ ∃ w > (0:ℝ),v.1 i-u.1 i= -w ∧ v.1 j-u.1 j=w:=by
 obtain ⟨i,hi⟩:∃ i,u.1 i ≠ v.1 i:=Function.ne_iff.mp hn
 obtain ⟨j,hj⟩:=exists_ne i
 rw [sum_two hj,sum_two hj] at hs
 rcases hi.lt_or_gt with h|h
 · exact ⟨j,i,hj,v.1 i-u.1 i,by linarith,by linarith,rfl⟩
 · exact ⟨i,j,hj.symm,v.1 j-u.1 j,by linarith,by linarith,rfl⟩
private lemma hv_bound (a b θ:ℝ):
   ∃ C,∀ t ≥ (0:ℝ),
     (SPD.hv (a+t) (b-t) θ).dsq (SPD.hv t (-t) 0) ≤ C:=by
 refine ⟨a^2 + b^2 + 2 * (exp ((b-a)/2) * θ^2),fun t ht=>?_⟩
 apply le_trans (SPD.dsq_hv_le ..)
 have e:exp ((b-t-(a+t)+-t-t)/2) ≤ exp ((b-a)/2):=exp_le_exp.mpr (by linarith)
 linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg θ)]
lemma parallel (r:ℝ) {p q:Param}
   (h:p.θ ≠ q.θ) (hc:p.c=q.c) (hd:OAI.NumberTheory.RankCircuits.SPD.logdet p.row=OAI.NumberTheory.RankCircuits.SPD.logdet q.row):
   ∃ w > (0:ℝ),dsq r p q=2 * w^2 ∧
     ∃ k C,∀ t ≥ (0:ℝ),ρ r ((chord p q t).shear k) (run (t*w)) ≤ C:=by
 obtain ⟨g,hg,u,v,rfl,rfl⟩:=exists_flat_generic h
 change u.2=v.2 at hc
 simp only [flat,row_ofRow,SPD.logdet_flat,add_right_inj] at hd
 obtain ⟨i,j,hij,w,hw,hi,hj⟩:=speeds u v (fun he=>h (by rw [Prod.ext he hc])) hd
 refine ⟨w,hw,?_,?_⟩
 · rw [dsq_flat,sum_two hij]
   rw [hi,hj,hc];ring
 obtain ⟨k,a,b,θ,hk⟩:=chart hg hij
 obtain ⟨C,hC⟩:=hv_bound (a+u.1 j) (b+u.1 i) θ
 refine ⟨k, √(C + r/2 * (0-u.2)^2),fun t ht=>?_⟩
 apply sqrt_le_sqrt
 rw [chord_flat,dsq,← SPD.dsq_pull _ _ SPD.swapXY,hk]
 have e:(run (t*w)).row.pull SPD.swapXY=SPD.hv (t*w) (-(t*w)) 0:=SPD.swap_hv_zero ..
 rw [e]
 apply add_le_add
 · refine le_of_eq_of_le ?_ (hC (t*w) (by (first | linarith | nlinarith | ring | positivity | grind)))
   congr 2 <;> simp <;> (first | linarith | nlinarith | ring | positivity | grind)
 · change r/2 * (0-((1-t)*u.2+t*v.2))^2 ≤ _
   rw [show (1-t)*u.2+t*v.2=u.2 by (first | linarith | nlinarith | ring | positivity | grind)]
lemma Profile.angular (P:Profile r F) {p q:Param}
   (h:p.θ ≠ q.θ) (hc:p.c=q.c) (hd:OAI.NumberTheory.RankCircuits.SPD.logdet p.row=OAI.NumberTheory.RankCircuits.SPD.logdet q.row):
   ∃ w > (0:ℝ),dsq r p q=2*w^2 ∧
     ∀ u,F p q (w*u)=w * F (y 0) diagTest u:=by
 obtain ⟨w,hw,hpq,k,C,hC⟩:=parallel r h hc hd
 refine ⟨w,hw,hpq,fun u=>?_⟩
 by_contra hu
 have hp:0 < |F p q (w*u) - w * F (y 0) diagTest u|:=abs_pos.mpr (sub_ne_zero.mpr hu)
 obtain ⟨t,ht,htw,htc⟩:=
   ((eventually_ge_atTop 1).and
     (((tendsto_id.atTop_mul_const hw).eventually (eventually_ge_atTop 1)).and
      ((tendsto_id.atTop_mul_const hp).eventually
       (eventually_gt_atTop (ρ r (p.shear k) (y 0) + C))))).exists
 dsimp at htw htc
 have hl:=(P.lip (p.shear k) ((chord p q t).shear k) (y 0) (run (t*w)) (t*(w*u))).trans
   (add_le_add_right (hC t (by (first | linarith | nlinarith | ring | positivity | grind))) _)
 rw [P.shear,P.stretch _ _ _ ht,run_eq, ←mul_assoc t w u,P.stretch _ _ _ htw] at hl
 rw [mul_assoc t w,←mul_sub,abs_mul,abs_of_pos (by linarith:0<t)] at hl
 exact (not_lt.mpr hl) htc
lemma shear_lower (r:ℝ) (p:Param) (k):
   (1-ρ r p (p.shear k)) * (2 * exp (p.v-p.h) * k^2) ≤ dsq r p (p.shear k):=by
 have e:p.row.defect (p.shear k).row=2 * exp (p.v-p.h) * k^2:=by
   simp [SPD.defect_trace,row,shear,SPD.trace_ratio_hv]
   ring
 have h:=p.row.defect_le (p.shear k).row
 have d:dsq r p (p.shear k)=p.row.dsq (p.shear k).row:=by simp [dsq,shear]
 rw [d,ρ,d,← SPD.dist_eq]
 rw [e] at h
 have l:=add_one_le_exp (-dist p.row (p.shear k).row)
 rw [exp_neg] at l
 have b:1-dist p.row (p.shear k).row≤(exp (dist p.row (p.shear k).row))⁻¹:=by linarith only [l]
 exact (mul_le_mul_of_nonneg_right b (by positivity:0≤2*exp (p.v-p.h)*k^2)).trans
   ((inv_mul_le_iff₀ (exp_pos _)).mpr h)
lemma shear_origin (r k:ℝ):
   dsq r (y 0) ((y 0).shear k) ∈ Set.Icc (2*k^2 - 4*|k|^3) (2*k^2):=by
 have h:=shear_lower r (y 0) k
 have u:=dsq_shear_le r (y 0) k
 rw [show (y 0).v-(y 0).h=0 by simp [y],exp_zero,mul_one] at h u
 refine ⟨?_,u⟩
 have l:ρ r (y 0) ((y 0).shear k) ≤ 2*|k|:=by
   apply Real.sqrt_le_iff.mpr
   refine ⟨by positivity,u.trans ?_⟩
   rw [mul_pow,sq_abs]
   nlinarith [sq_nonneg k]
 have e:=mul_le_mul_of_nonneg_right l (sq_nonneg k)
 rw [show |k|^3= |k| * k^2 by rw [← sq_abs k];ring]
 linarith only [h,e]
end Param
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.BarRefund
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime → H.Obj}
 [C.Compact] [w.Graded] (a:w.Bundle V V')
variable [H.Rolls] [w.IsFree] {p:HPrime} {h:G.R}
private lemma acb13 {g x y u v:G.R} (h:AlmostLE g x y) (w:u-v=x-y):AlmostLE g u v:=by
 unfold AlmostLE at *
 rwa [w]
variable (hp:p ∈ t.pays) (hl:0 ≤ h) (hu:h ≤ G.res t.bar)
include hp hl hu
set_option maxHeartbeats 700000 in
set_option synthInstance.maxSize 2048 in
private lemma cut (X Y:V.Sub) (c:G.R) (hc:0 < c) (big:OAI.NumberTheory.RankCircuits.Growth.Grow (G.res t.r.v) (1) (c)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.r.v) (a.d X + a.d Y + (h * X.leak Y - (a.barRed p h X).leak (a.barRed p h Y))) (
         a.d (X ⊓ Y) + a.d (X ⊔ Y) + c * ((a.cap - a.d X)+(a.cap - a.d Y))):=by
 have fee:=((a.arrow_id.spec (t.only hp)).barRed_loss hl hu X Y).trans
   (a.refund_le _ _ _ _ hp)
 have aX:(Hom.id V).image X=X:=by apply Sub.ext;intro x;simp [Hom.mem_image]
 have bX:(Hom.id _).image (a.barRed p h X)=(a.barRed p h X):=by apply Sub.ext;intro x;simp [Hom.mem_image]
 rw [Hom.bar_id,bX,aX] at fee
 have g:=t.gaps.2.1.le.trans t.gaps.2.2.le
 have pos:=add_nonneg (sub_nonneg.mpr (a.d_le_cap X)) (sub_nonneg.mpr (a.d_le_cap Y))
 by_cases m:t.r.Mod (a.d X) ∧ t.r.Mod (a.d Y)
 · have i:=a.arrow_id.grade_rebate X Y m.1 m.2
   rw [Hom.id_stop,Hom.id_pass] at i
   have j:=mul_nonneg hc.le pos
   apply AlmostLE.trans (AlmostLE.of_le (add_le_add le_rfl fee))
   refine AlmostLE.trans ?_ (AlmostLE.of_le (le_add_of_nonneg_right j))
   apply (C38.pass g).mpr
   simp only [Scale.R.val_add]
   exact i
 · have x:=a.d_le_cap X
   have y:=a.d_le_cap Y
   let d:=(a.cap-a.d X)+(a.cap-a.d Y)
   have j:Much (G.res t.r.v) 1 d:=by
     intro k
     have u:=(C38.changeG g).mp k
     rw [Scale.R.val_one] at u
     have l:=D37.md u (sub_nonneg.mpr x) (le_add_of_nonneg_right (sub_nonneg.mpr y))
     have r:=D37.md u (sub_nonneg.mpr y) (le_add_of_nonneg_left (sub_nonneg.mpr x))
     rw [Scale.R.val_sub] at l r
     exact m ⟨by simpa using a.mod_cap.sub l,by simpa using a.mod_cap.sub r⟩
   have q:Grow (G.res t.r.v) d (c*d):=by simpa using big.mul (Grow.refl d)
   have k:=Much.abs_lt (((D37.grow g (a.mod_rebate a (Hom.id V) X Y)).trans_much j).trans_grow q)
   rw [abs_of_nonneg (mul_nonneg hc.le pos)] at k
   have u:=B35.weaken t.gaps.2.1.le (a.super X Y)
   refine AlmostLE.add ((C38.pass g).mpr ?_) (AlmostLE.of_le (fee.trans ((le_abs_self _).trans k.le)))
   simp only [Scale.R.val_add]
   exact u
variable {X Y:V.Flag}
set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 2048 in
lemma dg_sort_bar (x:X.Fits t.r) (y:Y.Fits t.r)
   (mx:t.r.Mod (a.dg X)) (my:t.r.Mod (a.dg Y)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.r.v) (a.dg X + a.dg Y + (h * X.over Y - (a.barDy p h X).over (a.barDy p h Y))) (
         a.dg (X ⊓ Y) + a.dg (X ⊔ Y)):=by
 obtain ⟨b,bp,bm,x',y'⟩:∃ b,0 ≤ b ∧ t.r.Mod b ∧ X.box b ∧ Y.box b:=by
   obtain ⟨b,p,m,i⟩:=x.bound;obtain ⟨c,q,n,j⟩:=y.bound
   exact ⟨max b c,p.trans (le_max_left ..),m.max n,i.mono (le_max_left ..),j.mono (le_max_right ..)⟩
 have:Legal V':=a.legal_hot
 have l: -b≤b:=neg_le_self bp
 have g:=t.gaps.2.1.le.trans t.gaps.2.2.le
 have n:=bm.mono g
 have m:t.r.Mod (a.reserve X (-b) b n.neg n+a.reserve Y (-b) b n.neg n:G.R):=by
   rw [Scale.R.val_add]
   exact (a.mod_reserve x' l mx bm.neg bm).add (a.mod_reserve y' l my bm.neg bm)
 apply spend le_rfl g (a.reserve X (-b) b n.neg n+a.reserve Y (-b) b n.neg n) m
 intro c hc big
 have lk (U:V.Flag):Legal (fun x=>a.cap-a.d (U.cut x)):=
   legal_fun fun _ _ y=>(Scale.legal_sub.map (legal_all a.cap).plot).app ((a.lc38 U t.fast).map y)
 unfold reserve dg
 rw [Flag.lift_layer X _ (a.ld38 t.fast),Flag.lift_layer Y _ (a.ld38 t.fast),
   Flag.lift_layer (X ⊓ Y) _ (a.ld38 t.fast),Flag.lift_layer (X ⊔ Y) _ (a.ld38 t.fast),
   Flag.over_layer,Flag.over_layer,
   lineInt_layer _ _ _ _ _ (lk X),lineInt_layer _ _ _ _ _ (lk Y),
   ←Piece.integral_add,←Piece.integral_smul,←Piece.integral_sub,←Piece.integral_add,
   ←Piece.integral_add,←Piece.integral_add,←Piece.integral_smul,←Piece.integral_add]
 refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.r.v)) ?_
 intro r
 simp only [Piece.Layer.Rule.Goal,Flag.density_val,Flag.overDensity_val,
   Piece.add_val,Piece.sub_val,Piece.smul_val,Piece.window_val]
 rw [a.cut_barDy _ _ (t.only hp),a.cut_barDy _ _ (t.only hp),
   Flag.cut_inf,Flag.cut_sup]
 split
 · right;refine ⟨?_,C38.interval g bm.neg bm ‹_∧_›⟩
   apply acb13 (a.cut hp hl hu (X.cut r) (Y.cut r) c hc big)
   abel
 · have e:X.cut r=Y.cut r:=by
     rcases le_or_gt r (-b) with k|k
     · rw [x'.low k,y'.low k]
     · have:b < r:=by by_contra! q;exact ‹¬ (_ ∧ _)› ⟨k,q⟩
       rw [x'.high this,y'.high this]
   left;simp [e,Sub.leak_self]
omit hp hl hu [H.Rolls] [w.IsFree] in
set_option maxHeartbeats 320000 in
set_option synthInstance.maxSize 2048 in
lemma dg_eq_unitPt (i:X.unitPt=Y.unitPt):a.dg X=a.dg Y:=by
 have d:X.nd₁ Y=0:=by simp [Flag.nd₁,i]
 rw [Flag.nd₁_eq,div_eq_zero_iff] at d
 have e:=a.dg_lip X Y t.fast
 rw [d.resolve_right V.volumeUnit_pos.ne',mul_zero] at e
 exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm e (abs_nonneg _)))
omit hp hl hu [H.Rolls] [w.IsFree] in
private lemma coord13 (X Y:V.Flag) (k:G.R):
   ((X.unitPt.shift k ⊓ Y.unitPt).seg (X.unitPt.shift k ⊔ Y.unitPt) (1/2))=
   (X.unitPt.seg Y.unitPt (1/2)).shift (k/2):=by
   let j:=X.unitPt.joint Y.unitPt
   have o:=j.rep_shift k j.rep_X
   apply (j.rep_eq (j.rep_seg (1/2) (j.rep_inf o j.rep_Y) (j.rep_sup o j.rep_Y))
     (j.rep_shift (k/2) (j.rep_seg (1/2) j.rep_X j.rep_Y))).mpr
   apply j.of_all
   intro u v
   try dsimp
   rw [max_eq_left (by norm_num:(0:G.R)≤1/2),min_eq_left (by norm_num:(1:G.R)/2≤1)]
   linarith [min_add_max (u+k) v]
omit hp hl hu [H.Rolls] [w.IsFree] in
private lemma mid13 (X Y:V.Flag) (k:G.R):
   a.dg (((X.shift k k.mod) ⊓ Y).seg ((X.shift k k.mod) ⊔ Y) (1/2))=
   a.dg (X.seg Y (1/2))+k/2*a.vol:=by
 have n:¬G.Tiny 2:=fun e=>e (Grow.of_abs_le (by norm_num))
 have kk:G.Mod (k.val/2):=by rw [div_eq_mul_inv];exact k.mod.mul (Scale.mod_inv_of_nontiny n)
 have hm:G.Mod (1/2):=by rw [one_div];exact Scale.mod_inv_of_nontiny n
 have half:G.res (1/2)=1/2:=by rw [Scale.res_div G.mod_one (B35.twoMod G) n,Scale.res_one,Scale.res_ofNat]
 have halfk:G.res (k.val/2)=k/2:=by rw [Scale.res_div k.mod (B35.twoMod G) n,Scale.res_val,Scale.res_ofNat]
 rw [←halfk,←a.dg_shift _ _ kk t.fast]
 apply a.dg_eq_unitPt
 rw [Flag.unitPt_seg _ _ hm,Flag.unitPt_inf,Flag.unitPt_sup,Flag.unitPt_shift,
   Flag.unitPt_shift,Flag.unitPt_seg _ _ hm,half,halfk,Scale.res_val]
 exact coord13 X Y k
omit hp hl hu [H.Rolls] [w.IsFree] in
private lemma low13 {x y:G.R} (h:AlmostLE (G.res t.h.v) x y):AlmostLE (G.res t.r.v) x y:=
 (C38.pass (t.gaps.2.1.le.trans t.gaps.2.2.le)).mpr
   (B35.weaken t.gaps.2.1.le ((C38.pass t.gaps.2.2.le).mp h))
omit hp hl hu [H.Rolls] [w.IsFree] in
private lemma half13 (g:Scale):g.res (1/2)=1/2:=by
 have n:¬g.Tiny 2:=fun e=>e (Grow.of_abs_le (by norm_num))
 rw [Scale.res_div g.mod_one (B35.twoMod g) n,Scale.res_one,Scale.res_ofNat]
set_option maxHeartbeats 380000 in
set_option synthInstance.maxSize 2048 in
lemma dg_mid_bar (x:X.Fits t.r) (y:Y.Fits t.r)
   (mx:t.r.Mod (a.dg X)) (my:t.r.Mod (a.dg Y))
   (k:G.R) (mk:t.r.Mod k):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.r.v) (a.dg X + a.dg Y + (h * X.owe Y k - (a.barDy p h X).owe (a.barDy p h Y) k)) (
         2 * a.dg (X.seg Y (1/2))):=by
 let T:=X.shift k k.mod
 have e:a.barDy p h T=(a.barDy p h X).shift k k.mod:=by
   rw [a.barDy_eq _ _ (t.only hp),a.barDy_eq _ _ (t.only hp)]
   exact (a.barDye (t.only hp) h).map_shift X k k.mod
 rw [Flag.owe_eq_val,Flag.owe_eq_val,← e]
 have f:T.Fits t.r:=x.shift mk
 have d:a.dg T=a.dg X+k*a.vol:=by unfold T;rw [a.dg_shift X _ k.mod t.fast,Scale.res_val]
 have g:=t.gaps
 have fmod:t.r.Mod (a.dg T):=by
   rw [d,Scale.R.val_add,Scale.R.val_mul]
   exact mx.add (mk.mul (a.mod_vol _))
 have s:=a.dg_sort_bar hp hl hu f y fmod my
 have l:=a.dg_seg (F:=T ⊓ Y) (B:=T ⊔ Y) ((f.inf y).up g.2.1.le) ((f.sup y).up g.2.1.le)
   (u:=1/2) (by norm_num) (by norm_num) t.fast
 have u:=low13 (t:=t) l
 rw [half13,show a.dg ((T ⊓ Y).seg (T ⊔ Y) (1/2))=a.dg (X.seg Y (1/2))+k/2*a.vol from a.mid13 X Y k] at u
 rw [d] at s
 exact almost_shift s (u.add u) (by ring)
end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.BarSlot
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Square.Station
variable (z:Station)
set_option synthInstance.maxSize 2048 in
abbrev barRed (s:Slot) (p:HPrime) (m:Mode):=
 (z.home s m).barRed p
set_option synthInstance.maxSize 2048 in
abbrev barDy (s:Slot) (p:HPrime) (m:Mode):=
 (z.home s m).barDy p
set_option synthInstance.maxSize 2048 in
abbrev barDye (s:Slot) {p:HPrime} (hp:z.Has p) (m:Mode):=
 (z.home s m).barDye hp
set_option synthInstance.maxSize 2048 in
lemma legal_barRed:Legal z.barRed:=by
 refine legal_fun fun _ F s=>plot_fun fun _ r _ p=>plot_fun fun _ t M m=>?_
 have u:=(s.reindex r).reindex t
 have v:Plot (fun j i=>z.Y (F (r (t j))) i (M j)):=plot_fun fun _ e _ i=>((z.legal_Y.map (u.reindex e)).app i).app (m.reindex e)
 have x:=((Curve.Bundle.legal_barRed (w:=z.curve)).map (z.legal_X.map u)).app v
 exact ((x.app ((z.legal_home.map u).app m))).app (p.reindex t)
set_option synthInstance.maxSize 2048 in
lemma legal_barDy:Legal z.barDy:=by
 refine legal_fun fun _ F s=>plot_fun fun _ r _ p=>plot_fun fun _ t M m=>?_
 have u:=(s.reindex r).reindex t
 have v:Plot (fun j i=>z.Y (F (r (t j))) i (M j)):=plot_fun fun _ e _ i=>((z.legal_Y.map (u.reindex e)).app i).app (m.reindex e)
 have x:=((Curve.Bundle.legal_barDy (w:=z.curve)).map (z.legal_X.map u)).app v
 exact ((x.app ((z.legal_home.map u).app m)).app (plot_proof (fun _=>(inferInstance:z.curve.Sound)))).app (p.reindex t)
set_option synthInstance.maxSize 2048 in
lemma legal_barDye:Legal z.barDye:=by
 refine legal_fun fun _ F s=>plot_fun fun _ r _ p=>plot_fun fun _ t _ hp=>plot_fun fun _ w M m=>?_
 have u:=((s.reindex r).reindex t).reindex w
 have v:Plot (fun j i=>z.Y (F (r (t (w j)))) i (M j)):=plot_fun fun _ e _ i=>((z.legal_Y.map (u.reindex e)).app i).app (m.reindex e)
 have x:=((Curve.Bundle.legal_barDye (w:=z.curve)).map (z.legal_X.map u)).app v
 exact (((x.app ((p.reindex t).reindex w)).app
   ((z.legal_home.map u).app m)).app (plot_proof (fun _=>(inferInstance:z.curve.Sound)))).app (hp.reindex w)
variable {s:Slot} {p:HPrime} {h:z.G.R}
set_option synthInstance.maxSize 2048 in
lemma barRed_eq (m:Mode) (U:(z.X s).Sub):
   z.barRed s p m h U=((z.Y s p m).toBar h).image (z.paint s p m U):=rfl
set_option synthInstance.maxSize 2048 in
lemma cut_barDy (hp:z.Has p) (m:Mode) (F:(z.X s).Flag) (r):
   (z.barDy s p m h F).cut r=z.barRed s p m h (F.cut r):=
 (z.home s m).cut_barDy _ _ hp _
set_option synthInstance.maxSize 2048 in
lemma barDye_homothetic (hp:z.Has p) (l:0 ≤ h) (u:h ≤ z.G.res z.bar) (m:Mode):
   (z.barDye s hp m h).Homothetic h:=
 (z.home s m).barDye_homothetic hp l u
set_option synthInstance.maxSize 2048 in
lemma slot_barRed {M:Swatch} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid (M p)) (x):
   (z.slot s x M).barRed p h=z.barRed s p (M p) h:=by
 funext U
 rw [Curve.Bundle.barRed,z.slot_red hs hp x hm];rfl
set_option synthInstance.maxSize 2048 in
lemma slot_barDy {M:Swatch} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid (M p)) (x):
   (z.slot s x M).barDy p h=z.barDy s p (M p) h:=by
 funext F
 rw [Curve.Bundle.barDy,z.slot_dy hs hp hm x];rfl
set_option synthInstance.maxSize 2048 in
lemma slot_barDye {M:Swatch} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid (M p)) (x):
   (z.slot s x M).barDye hp h=z.barDye s hp (M p) h:=by
 apply CutMap.ext;intro U
 exact congrFun (z.slot_barRed hs hp hm x) U
end Square.Station
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Cab
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
def Archive.rankR (z:Archive):ℝ:=z.E.r
lemma Archive.rankR_pos (z:Archive):0 < z.rankR:=
 Nat.cast_pos.mpr z.E.r_pos
namespace Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
section
omit [PlaceAPI]
namespace HParam
variable (E:EC.Env)
set_option synthInstance.maxSize 2048 in
abbrev dome (p:HParam):Dome E:=p.panel (Dot E)
set_option synthInstance.maxSize 2048 in
def ρ (r:(fixed ℝ)) (p q:HParam):=hsqrt (p.dsq r q)
set_option synthInstance.maxSize 2048 in
lemma ns_dome {p:HParam} (h:NS p):NS (p.dome E):=
 ⟨_,panel_near _ h.choose_spec⟩
set_option synthInstance.maxSize 2048 in
lemma diagonal (p:HParam):(p.dome E).Diagonal:=by
 obtain ⟨j,x,h⟩:=exists_rep_hy p
 exact (Pin27.predRep Panel.Diagonal (Pin27.mapRep (Param.panel (Dot E)) h)).mpr
   (.of_forall fun _=>⟨fun _=>_,rfl⟩)
set_option synthInstance.maxSize 2048 in
lemma dome_shear (p:HParam) (k):(p.shear k).dome E=p.dome E:=by
 obtain ⟨j,x,y,h,l⟩:=pair_rep_hy p k
 have u:=Pin27.mapRep (Param.panel (Dot E)) (Pin27.mapRep₂ Param.shear h l)
 simp only [Param.panel_shear] at u
 exact Rep.unique u (Pin27.mapRep (Param.panel (Dot E)) h)
lemma root13 (x:Hy ℝ):hsqrt x=Lift.map Real.sqrt x:=by
 obtain ⟨j,s,h⟩:=exists_rep_hy x
 have u:=models_push _ (fun _:Unit=>Real) (fixed Real) empty x _ _ models_empty h
 have t:Rep j (hsqrt x) (fun i=>Real.sqrt (s i)):=
   rep_read _ (fun _=>Real) (fun y:Sigma (fun _:Unit=>Real)=>Real.sqrt y.2) _ _ _ _ u
 exact Rep.unique t (Lift.rep_map Real.sqrt h)
set_option synthInstance.maxSize 2048 in
lemma ρ_near {r:(fixed ℝ)} {p q:HParam} {r' :ℝ} {p' q' :Param}
   (hr:HasSt r r') (hp:Near p p') (hq:Near q q'):
   HasSt (ρ r p q) (Param.ρ r' p' q'):=
 by
   unfold ρ
   rw [root13]
   exact ((near_real.mpr (dsq_near hr hp hq)).map Real.continuous_sqrt.continuousAt).almost
end HParam
set_option synthInstance.maxSize 2048 in
abbrev y₀:HParam:=std (Param.y 0)
set_option synthInstance.maxSize 2048 in
lemma dome_y₀ (E):y₀.dome E=0:=by
 unfold HParam.dome HParam.panel y₀
 refine (Pin27.mapStd (Param.panel (Dot E)) (Param.y 0)).trans ?_
 exact congrArg std (congrArg (Panel.mk 0 0) OAI.NumberTheory.RankCircuits.SPD.diagE_zero)
end
set_option synthInstance.maxSize 2048 in
structure Cab (z:Archive) extends Flare z where
 air:z.Air
namespace Cab
variable (F:Cab z)
set_option synthInstance.maxSize 2048 in
abbrev ret (p:HParam):=F.Y (p.dome z.E)
set_option synthInstance.maxSize 2048 in
def lamp (s:Slot) (p:HParam):=(F.ret p).Y s
set_option synthInstance.maxSize 2048 in
def glide (s:Slot) (w:(fixed ℝ)):=F.torch.swing s F.air.home (iconst _ w)
set_option synthInstance.maxSize 2048 in
def move (s:Slot) (w:(fixed ℝ)) (p:HParam):=F.glide s w • F.lamp s p
set_option synthInstance.maxSize 2048 in
def orbit (s:Slot) (p:HParam):=F.move s (p.θ * hsqrt s.a) p
set_option synthInstance.maxSize 2048 in
lemma legal_ret:Legal F.ret:= 
 legal_fun fun _ _ x=>F.legal_Y.map (Lift.plot_map (Param.panel (Dot z.E)) x)
set_option synthInstance.maxSize 2048 in
lemma legal_lamp:Legal F.lamp:= 
 legal_fun fun _ _ s=>plot_fun fun _ r _ p=>(Output.legal_Y.map (F.legal_ret.map p)).app (s.reindex r)
set_option synthInstance.maxSize 2048 in
lemma legal_glide:Legal F.glide:=by
 refine legal_fun fun _ _ s=>plot_fun fun I r _ w=>?_
 apply (((F.torch.legal_swing.map (s.reindex r)).app (legal_auto _ I)).app (legal_auto F.air.home I)).app
 unfold iconst
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ _) w)
set_option synthInstance.maxSize 2048 in
lemma legal_move:Legal F.move:=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ t _ p=>?_
 have s:=(x.reindex r).reindex t
 exact ((Flag.legal_smul.map (z.main.legal_X.map s)).app ((F.legal_glide.map s).app
   (y.reindex t))).app ((F.legal_lamp.map s).app p)
set_option maxHeartbeats 550000 in
set_option synthInstance.maxSize 2048 in
lemma legal_orbit:Legal F.orbit:=by
 refine legal_fun fun _ S x=>plot_fun fun _ r _ p=>?_
 have s:=x.reindex r
 have a:=Lift.plot_map Band.a (Lift.plot_map Stamp.toBand s)
 have q:Plot (fun i=>hsqrt (S (r i)).a):=by
   simp only [HParam.root13]
   exact Lift.plot_map Real.sqrt a
 exact ((F.legal_move.map s).app (PV.mul (Lift.plot_map Param.θ p) q)).app p
variable {s:Slot} {p:HParam}
set_option synthInstance.maxSize 2048 in
lemma dawn_ret (hp:NS p):Dawn (F.ret p):=F.dawn (p.ns_dome _ hp)
set_option synthInstance.maxSize 2048 in
lemma lamp_shear (s) (p:HParam) (k):F.lamp s (p.shear k)=F.lamp s p:=by
 unfold lamp ret
 rw [p.dome_shear]
set_option synthInstance.maxSize 2048 in
lemma lamp_box (s) (hp:NS p):(F.lamp s p).box amplitude:=
 (F.dawn_ret hp).boxY _
set_option synthInstance.maxSize 2048 in
lemma move_box (s w) (hp:NS p):(F.move s w p).box amplitude:=
 (F.lamp_box s hp).move _
set_option synthInstance.maxSize 2048 in
lemma orbit_box (s) (hp:NS p):(F.orbit s p).box amplitude:=
 F.move_box _ _ hp
set_option synthInstance.maxSize 2048 in
lemma glide_zero (hs:z.main.Live s):F.glide s 0=1:=by
 have h:Pas.tickMany (iconst z.Spect 0)=0:=by
   apply arr_ext
   intro i
   rw [Pas.tickMany_apply,iconst_apply,Pas.ticks_zero,Arr.zero_apply]
 unfold glide
 rw [Torch.swing_eq,h]
 exact (F.torch.trio hs).move_zero _
set_option synthInstance.maxSize 2048 in
lemma move_zero (hs:z.main.Live s) (p):F.move s 0 p=F.lamp s p:=by
 rw [move,F.glide_zero hs,one_smul]
set_option synthInstance.maxSize 2048 in
lemma orbit_zero (hs:z.main.Live s) (hp:p.θ=0):F.orbit s p=F.lamp s p:=by
 rw [orbit,hp,zero_mul,F.move_zero hs]
end Cab
end Assembly
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.ExchangeCost
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
open HX HX.Obj
namespace Square.Curve.Bundle
open Assembly.Exchange
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {c:Curve C H t}
variable {V W:C.Obj} {V' W' :HPrime → H.Obj}
variable [C.Compact]
variable (a:c.Bundle V V') (b:c.Bundle W W')
set_option synthInstance.maxSize 2048 in
lemma dg_indicator (v:V.Sub) (s:t.Speed:=t.fast):
   a.dg v.flag s=a.d v s:=by
 have:Legal V':=a.legal_hot
 rw [dg,v.indicator_lift _ (a.ld38 s),d_bot _ s,sub_zero]
variable [c.Graded]
private lemma ac13 {g x y u v:G.R} (h:AlmostLE g x y) (w:u-v=x-y):AlmostLE g u v:=by
 unfold AlmostLE at *
 rwa [w]
private lemma ec13 {x y:G.R} (e:AlmostEq t.h.v x.val y.val):AlmostEq (G.res t.h.v) x y:=by
 intro h
 have m:=(RTrop.grow _ 1 (x-y)).mp h
 rw [Scale.R.val_one,Scale.R.val_sub] at m
 exact e (m.change (B35.resMod t.gaps.2.2.le (B35.selfMod t.h)))
variable {X:V.Flag} {Y:W.Flag} {Z:(Obj.prod V W).Flag} {k:(fixed ℝ)}
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma dg_exchange (x:X.Fits t.h) (y:Y.Fits t.h) (z:Z.Fits t.h)
   (p:0 ≤ k) (m:t.h.Mod k) (s:t.Speed:=t.fast):
   AlmostLE (G.res t.h.v) (a.dg X s + b.dg Y s) (a.dg (fst X Y Z k (m.mono t.gaps.2.2.le)) s + b.dg (snd X Y Z k (m.mono t.gaps.2.2.le)) s + G.res k * (a.vol s + b.vol s - 2*(a.prod b).dg Z s)):=by
 have q:=m.mono t.gaps.2.2.le
 have n:=(B35.twoMod t.h).mul m
 have x1:(X.shift (-(2*k)) ((B35.twoMod G).mul q).neg).Fits t.h:=x.shift n.neg
 have y1:(Y.shift (-k) q.neg).Fits t.h:=y.shift m.neg
 have z1:(Z.scale (2*k) ((B35.twoMod G).mul q)).Fits t.h:=z.scale n
 have h:=a.dg_prod b x1 y1 s
 have i:=(a.prod b).dg_add (x1.prod y1) z1 s
 have e:=a.dg_left_right b ((x1.prod y1).add z1) s
 have kp:max (G.res (2*k)) 0=2*G.res k:=by
   rw [max_eq_left (B35.nonneg ((B35.twoMod G).mul q) (by positivity)),Scale.res_mul (B35.twoMod G) q,Scale.res_ofNat]
 rw [dg_scale _ _ _ _ s,kp] at i
 rw [dg_shift _ _ _ _ s,dg_shift _ _ _ _ s,
   Scale.res_neg,Scale.res_neg,Scale.res_mul (B35.twoMod G) q,Scale.res_ofNat] at h
 unfold fst snd Assembly.Exchange.pair Assembly.Exchange.base
 rw [dg_shift _ _ _ _ s]
 apply ac13 (((h.symm.le.add (.refl _)).trans i).trans e)
 ring
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma dg_exchange_iso (x:X.Fits t.h) (y:Y.Fits t.h) (u:Iso V W)
   (p:0 < k) (m:t.h.Mod k) (s:t.Speed:=t.fast):
   AlmostLE (G.res t.h.v) (a.dg X s + b.dg Y s) (a.dg (X.shift (-k) (m.mono t.gaps.2.2.le).neg ⊔ u.symm.move Y ⊓ X.shift k (m.mono t.gaps.2.2.le)) s + b.dg (Y.shift (-k) (m.mono t.gaps.2.2.le).neg ⊔ u.move X ⊓ Y.shift k (m.mono t.gaps.2.2.le)) s + G.res k * (a.pole b u.hom s + b.pole a u.symm.hom s)):=by
 have z:=u.graph.flag_within.fits t.h.mod_zero t.h.mod_one
 have e:=a.dg_exchange b x y z p.le m s
 rw [fst_eq (mk:=(m.mono t.gaps.2.2.le)) X Y u p,snd_eq (mk:=(m.mono t.gaps.2.2.le)) X Y u p,dg_indicator _ _ s] at e
 have l:AlmostEq (G.res t.h.v) (a.vol s + b.vol s - 2*(a.prod b).d u.graph s) (a.pole b u.hom s + b.pole a u.symm.hom s):=by
   have i:=a.pole_inverse b u.hom u.symm.hom (by apply Hom.ext;intro v;simp) (by apply Hom.ext;intro v;simp) s
   apply ec13 (t:=t)
   change AlmostEq t.h.v ((a.pole b u.hom s).val-(a.vol s).val) ((b.pole a u.symm.hom s).val-(b.vol s).val) at i
   unfold pole AlmostEq at i ⊢
   simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_ofNat] at i ⊢
   convert i using 1 <;> ring
 exact e.trans (.add (.refl _) (l.mul_left (D37.grow t.gaps.2.2.le (B35.resMod t.gaps.2.2.le m))).le)
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma dg_relative {X' :V.Flag} (x:X.Fits t.h) (h:X'.Nudged X k) (u:Iso V W)
   (p:0 < k) (m:t.h.Mod k) (s:t.Speed:=t.fast):
   AlmostLE (G.res t.h.v) (|(b.dg (u.move X') s - b.dg (u.move X) s) - (a.dg X' s - a.dg X s)|) (G.res k * (a.pole b u.hom s + b.pole a u.symm.hom s)):=by
 have x' :X'.Fits t.h:=
   h.fits x m
 have step {Q R:V.Flag} (q:Q.Fits t.h) (r:R.Fits t.h) (n:R.Nudged Q k):
     AlmostLE (G.res t.h.v) (a.dg Q s + b.dg (u.move R) s) (a.dg R s + b.dg (u.move Q) s + G.res k * (a.pole b u.hom s + b.pole a u.symm.hom s)):=by
   have rr:(u.move R).Fits t.h:=r.map u.cutMap
   have n':=n.move u
   have e:=a.dg_exchange_iso b q rr u p m s
   rwa [u.symm_move_move,inf_of_le_left (n.le_shift (m.mono t.gaps.2.2.le)),sup_of_le_right (n.symm.shift_le (m.mono t.gaps.2.2.le)),
     inf_of_le_left (n'.symm.le_shift (m.mono t.gaps.2.2.le)),sup_of_le_right (n'.shift_le (m.mono t.gaps.2.2.le))] at e
 rw [abs_eq_max_neg]
 apply AlmostLE.max_lub
 · apply ac13 (step x x' h);ring
 · apply ac13 (step x' x h.symm);ring
end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Exhaust
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
namespace Param
structure Shadow (r:ℝ) (D:Param → Param → ℝ):Prop where
 hr:0 < r
 nonneg:∀ p q,0 ≤ D p q
 symm:∀ p q,D p q=D q p
 tri:∀ p q s,D p s ≤ D p q + D q s
 le:∀ p q,D p q ^ 2 ≤ dsq r p q
 shift:∀ p q k,D (p.shear k) (q.shear k)=D p q
 quad:∀ p q s t,D p q^2 + D s t^2 ≤ D p s^2 + D p t^2 + D q s^2 + D q t^2
namespace Shadow
open scoped Matrix
variable {r:ℝ} {D:Param → Param → ℝ}
private def Exact (_s:Shadow r D) (g:(GL (Fin 2) ℝ)) (v:Vec):Prop:=
 ∀ u,D (flat g u) (flat g (u+v)) ^ 2=dsq r (flat g u) (flat g (u+v))
variable (s:Shadow r D)
private lemma span {g:(GL (Fin 2) ℝ)} {v w:Vec}
   (hv:Exact s g (v+v)) (hw:Exact s g (w+w)):
   Exact s g (v+w):=by
 intro u
 let p:=flat g u
 let q:=flat g (u+(v+v))
 let a:=flat g (u+v-w)
 let b:=flat g (u+(v+w))
 have e:dsq r p q + dsq r a b=
     dsq r p a + dsq r p b + dsq r q a + dsq r q b:=by
   simp [p,q,a,b,dsq_flat,Fin.sum_univ_two]
   ring
 have h₁:D p q ^ 2=dsq r p q:=hv u
 have h₂:D a b ^ 2=dsq r a b:=by
   unfold b
   rw [show u + (v + w)=(u+v-w)+(w+w) by abel]
   exact hw _
 change D p b ^ 2=_
 (first | nlinarith [s.le p a,s.le p b,s.le q a,s.le q b,s.quad p q a b] | (field_simp;nlinarith [s.le p a,s.le p b,s.le q a,s.le q b,s.quad p q a b]) | grind)
private lemma finish
   (he:∀ g,Generic g → ∀ v,Exact s g v)
   (p q:Param):D p q ^ 2=dsq r p q:=by
 have h (p q:Param) (h:p.θ ≠ q.θ):D p q ^ 2=dsq r p q:=by
   obtain ⟨g,hg,u,v,rfl,rfl⟩:=exists_flat_generic h
   simpa using he g hg (v-u) u
 by_cases hp:p.θ=q.θ
 swap; · exact h p q hp
 refine le_antisymm (s.le p q) ?_
 rw [← sq_ρ s.hr]
 suffices ρ r p q ≤ D p q by (first | nlinarith [ρ_nonneg r p q] | (field_simp;nlinarith [ρ_nonneg r p q]) | grind)
 apply le_of_forall_pos_le_add
 intro e he
 obtain ⟨k,hk,hke⟩:∃ k ≠ 0,2 * exp (q.v-q.h) * k^2 < e^2:=by
   have hc:Continuous (fun k=>2 * exp (q.v-q.h) * k^2):=by fun_prop
   have hu:∀ᶠ k in 𝓝[≠] (0:ℝ),2 * exp (q.v-q.h) * k^2 < e^2:=
     hc.continuousWithinAt.eventually (gt_mem_nhds (by dsimp;(first | linarith | nlinarith | ring | positivity | grind)))
   exact (eventually_mem_nhdsWithin.and hu).exists
 have hl:(ρ r p q)^2 ≤ D p (q.shear k)^2:=by
   rw [h _ _ (by simpa [shear,hp] using hk),sq_ρ s.hr,dsq_theta _ _ _ hp,dsq]
   exact add_le_add_left (SPD.coord_le_dsq_hv ..) _
 have d:D q (q.shear k) ^ 2 ≤ e ^ 2:=
   (s.le _ _).trans ((dsq_shear_le r q k).trans hke.le)
 exact (le_of_sq_le_sq hl (s.nonneg _ _)).trans
   ((s.tri p q _).trans (add_le_add le_rfl (le_of_sq_le_sq d he.le)))
include s
lemma exhaust_null
   (h:∀ p q:Param,(∀ t,J r (p.chord q t)=J r p) → D p q ^ 2=dsq r p q)
   (p q:Param):D p q ^ 2=dsq r p q:=by
 refine s.finish ?_ p q
 intro g hg v
 have step (i:Fin 2) (u:Vec) (hu:u.1 i + u.2=0):Exact s g u:=by
   intro w
   obtain ⟨k,c,hk⟩:=chart_J s.hr hg i
   rw [← s.shift _ _ k,← dsq_shear _ _ _ k]
   apply h
   intro t
   rw [← shear_chord,chord_flat,
       ← exp_log (J_pos s.hr ((flat g w).shear k)),
       ← exp_log (J_pos s.hr ((flat g ((1-t) • w + t • (w+u))).shear k)),
       hk,hk]
   congr 1
   simp;linear_combination t*hu
 let u:Vec:=(![0,v.1 1 + v.2],0)
 rw [show v=u + (v-u) by abel]
 apply s.span
 · exact step 0 _ (by simp [u])
 · exact step 1 _ (by
     change (v.1 1 - (v.1 1+v.2)) + (v.1 1 - (v.1 1+v.2)) + ((v.2-0)+(v.2-0))=0
     (first | linarith | nlinarith | ring | positivity | grind))
lemma exhaust_cone
   (cone:∀ p q,J r p * exp (-√(b r) * D p q) ≤ J r q)
   (same:∀ p q:Param,p.θ=q.θ → D p q ^ 2=dsq r p q)
   (p q:Param):D p q ^ 2=dsq r p q:=by
 refine s.finish ?_ p q
 intro g hg v
 have hr:=s.hr
 have hb:=b_pos hr
 have mono (p q):log (J r p) - log (J r q) ≤ √(b r) * D p q:=by
   have h:=log_le_log (mul_pos (J_pos hr _) (exp_pos _)) (cone p q)
   rw [log_mul (J_pos hr p).ne' (exp_pos _).ne',log_exp] at h
   (first | linarith | nlinarith | ring | positivity | grind)
 have dir (i j:Fin 2) (h:i ≠ j) (v:Vec)
     (hy:v.1 j=0) (hz:v.2=2/r * v.1 i):Exact s g v:=by
   intro u
   refine le_antisymm (s.le _ _) ?_
   have e:dsq r (flat g u) (flat g (u+v))=b r * v.1 i ^ 2:=by
     rw [dsq_flat,sum_two h]
     simp [hy,hz]
     unfold b;field_simp
   rw [e]
   obtain ⟨k,c,hk⟩:=chart_J hr hg i
   have h₁:=mono ((flat g u).shear k) ((flat g (u+v)).shear k)
   have h₂:=mono ((flat g (u+v)).shear k) ((flat g u).shear k)
   rw [s.symm] at h₂
   simp only [hk,s.shift,Prod.fst_add,Prod.snd_add,Pi.add_apply,hz] at h₁ h₂
   have e:(b r * v.1 i)^2 ≤ (√(b r)*D (flat g u) (flat g (u+v)))^2:=by (simp -failIfUnchanged only [b] at *;first | linarith | nlinarith | ring | positivity | grind)
   rw [mul_pow,mul_pow,Real.sq_sqrt hb.le,sq (b r),mul_assoc] at e
   exact le_of_mul_le_mul_left e hb
 have axis (i j:Fin 2) (h:i ≠ j) (v:Vec) (hy:v.1 j=0):Exact s g v:=by
   let z:Vec:=(v.1,2/r * v.1 i)
   rw [show v=z + (v-z) by abel]
   apply s.span
   · exact dir i j h _ (by simp [z,hy]) (by simp [z,mul_add])
   · intro u
     apply same
     simp [flat,ofRow,z]
 let z:Vec:=(![v.1 0,0],0)
 rw [show v=z + (v-z) by abel]
 exact s.span (axis 0 1 (by decide) _ (by simp [z]))
   (axis 1 0 (by decide) _ (by change (v.1 0-v.1 0)+(v.1 0-v.1 0)=0;(first | linarith | nlinarith | ring | positivity | grind)))
end Shadow
end Param
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Twins
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
set_option synthInstance.maxSize 2048 in
structure Twins (g:Scale) (k:Iso X (Obj.prod Y Z)) (A:X.Flag) (B:Y.Flag) (D:Z.Flag):
   Prop where
 selfFits:A.Fits g
 leftFits:B.Fits g
 rightFits:D.Fits g
 error:Much (G.res g.v) ((k.move A).d₁ (B.prod D)) (1)
namespace Twins
variable {k:Iso X (Obj.prod Y Z)} {A A' :X.Flag} {B B' :Y.Flag} {D D' :Z.Flag}
variable (p:Twins g k A B D) (q:Twins g k A' B' D')
include p q
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma sup:Twins g k (A ⊔ A') (B ⊔ B') (D ⊔ D') where
 selfFits:=p.selfFits.sup q.selfFits
 leftFits:=p.leftFits.sup q.leftFits
 rightFits:=p.rightFits.sup q.rightFits
 error:=by
   rw [k.move_sup,← sup_prod]
   have n:0 ≤ (k.move A ⊔ k.move A').d₁ (B.prod D ⊔ B'.prod D'):=d₁_nonneg ..
   apply Grow.trans_much _ (p.error.add q.error)
   apply Grow.of_abs_le
   rw [abs_of_nonneg n]
   exact ((k.move A).d₁_sup_sup (B.prod D) (k.move A') (B'.prod D')).trans (le_abs_self _)
set_option synthInstance.maxSize 2048 in
omit q in
lemma shift {x:(fixed ℝ)} (m:g.Mod x) {h:G.Mod x}:
   Twins g k (A.shift x h) (B.shift x h) (D.shift x h) where
 selfFits:=p.selfFits.shift m
 leftFits:=p.leftFits.shift m
 rightFits:=p.rightFits.shift m
 error:=by rw [k.move_shift,← shift_prod,d₁_shift];exact p.error
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma pair (hg:g ≤ G):AlmostEq (G.res g.v) (A.pair A') (B.pair B' + D.pair D'):=by
 have t (x y z:(Obj.prod Y Z).Flag) (h:Much (G.res g.v) (x.d₁ y) (1)) (f:z.Fits g):
     AlmostEq (G.res g.v) (x.pair z) (y.pair z):=by
   obtain ⟨b,m,c⟩:=f
   have m':Grow (G.res g.v) (G.res b) 1:=D37.grow hg (B35.resMod hg m)
   apply Grow.trans_much _ (h.mul_bounded m')
   apply Grow.of_abs_le
   rw [mul_comm]
   exact (c.pair_lip x y (m.mono hg)).trans (le_abs_self _)
 rw [← k.pair_move, ← pair_prod]
 apply (t _ _ _ p.error (q.selfFits.map k.cutMap)).trans
 rw [pair_comm,pair_comm (B.prod D)]
 exact t _ _ _ q.error (p.leftFits.prod p.rightFits)
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma squared (hg:g ≤ G):
   AlmostEq (G.res g.v) (A.d A'^2) (B.d B'^2 + D.d D'^2):=by
 rw [d_sq_pair,d_sq_pair,d_sq_pair]
 have w:=((p.pair p hg).add (q.pair q hg)).sub ((p.pair q hg).add (p.pair q hg))
 convert w using 1 <;> ring
set_option synthInstance.maxSize 2048 in
lemma tails (hg:g ≤ G) (a:G.R) (ma:g.Mod a.val):
   AlmostEq (G.res g.v) (A.tail A' a^2) (B.tail B' a^2 + D.tail D' a^2):=by
 rw [tail_eq_val,tail_eq_val,tail_eq_val]
 exact ((p.shift ma).sup q).squared q hg
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma taxicab:AlmostEq (G.res g.v) (A.d₁ A') (B.d₁ B' + D.d₁ D'):=by
 have t (x y z:(Obj.prod Y Z).Flag) (h:Much (G.res g.v) (x.d₁ y) (1)):
     AlmostEq (G.res g.v) (x.d₁ z) (y.d₁ z):=by
   apply Grow.trans_much _ h
   apply Grow.of_abs_le
   rw [abs_of_nonneg (x.d₁_nonneg y)]
   apply abs_sub_le_iff.mpr
   have e:=y.d₁_triangle x z
   rw [y.d₁_comm x] at e
   constructor <;> linarith [x.d₁_triangle y z]
 rw [← k.d₁_move,← d₁_prod]
 apply (t _ _ _ p.error).trans
 rw [d₁_comm,d₁_comm (B.prod D)]
 exact t _ _ _ q.error
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
omit q in
lemma move {f:X.Aut} {l:Y.Aut} {r:Z.Aut}
   (h:k.comp f.hom=(l.prod r.hom).comp k.hom):
   Twins g k (f.move A) (l.move B) (r.move D):=by
 refine ⟨p.selfFits.map f.cutMap,p.leftFits.map l.cutMap,p.rightFits.map r.cutMap,?_⟩
 let i:=k.symm.trans (f.trans k)
 have w:i.hom=l.prod r.hom:=by
   simp only [i,Iso.hom_trans,h,Hom.comp_assoc]
   apply Hom.ext;intro x;simp
 have m:i.move (B.prod D)=(l.move B).prod (r.move D):=by
   apply Flag.ext;intro t
   simp only [Iso.cut_move,cut_prod,w]
   apply Sub.ext;intro x
   simp only [Sub.mem_prod,Hom.mem_image]
   constructor
   · rintro ⟨y,⟨a,b⟩,rfl⟩
     exact ⟨⟨_,a,by simp⟩,⟨_,b,by simp⟩⟩
   · rintro ⟨⟨y,a,e⟩,⟨z,b,d⟩⟩
     exact ⟨y.pair z,by simp [a,b],by simp [e,d]⟩
 rw [← m,show k.move (f.move A)=i.move (k.move A) by simp [i],i.d₁_move]
 exact p.error
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
omit p q in
private lemma trace {U V:X.Flag} (hg:g ≤ G) (u:U.Fits g) (v:V.Fits g)
   (h:∀ t,AlmostEq (G.res g.v) ((U.cut t).dim) ((V.cut t).dim)):
   AlmostEq (G.res g.v) (U.tr) (V.tr):=by
 rw [tr_layer,tr_layer]
 refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v)) ?_
 intro t
 dsimp only [Piece.Layer.Rule.Goal]
 rw [density_val,density_val]
 by_cases m:g.Mod t
 · have l:AlmostEq (G.res g.v).val g.v (G.res g.v).val:=
     fun q=>Scale.res_approx (Scale.le_def.mp hg) (q.change (G.res g.v).mod)
   exact Or.inr ⟨(h t).sub (.refl _),Grow.change m (AlmostEq.bounded l (Grow.base_of_le le_rfl))⟩
 · left
   rw [u.far m,v.far m]
    
set_option synthInstance.maxSize 2048 in
omit p q in
lemma forge (hg:g ≤ G) (f₀:A.Fits g) (f₁:B.Fits g) (f₂:D.Fits g)
   (j:k.move A ≤ B.prod D)
   (h:∀ t,AlmostEq (G.res g.v) ((A.cut t).dim) ((B.cut t).dim + (D.cut t).dim)):
   Twins g k A B D:=by
 refine ⟨f₀,f₁,f₂,?_⟩
 rw [d₁_of_le j]
 apply AlmostEq.symm
 refine trace hg (f₀.map k.cutMap) (f₁.prod f₂) ?_
 intro t
 rw [k.cut_move,k.dim_image,cut_prod,Sub.dim_prod]
 exact h t
end Twins
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Diamond
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
variable {z:Station} {s t:Slot} {p:HPrime} {k:(fixed ℕ)}
set_option synthInstance.maxSize 2048 in
lemma lens_match_iff (g:z.Pairing s t p k) {x} (hx:z.Width x)
   (hw:(s.t + t.t)*p.log=x)
   {i:Obs z.G} (a:(z.Y s p .canon).El i) (b:(z.Y t p .canon).El i):
   z.lo s t p a=z.hi s t p b ↔
   ∃ c:(z.Vy x p).El i,(z.arc p x s.a s.b).range.contains c ∧
       z.ey s p x c=a ∧ z.ey t p x c=b:=by
 have base:z.lo s t p a=z.hi s t p b ↔
     ((z.lo s t p).copair (-(z.hi s t p))).ker.contains (a.pair b):=by
   simp [Hom.mem_ker, ←sub_eq_add_neg,sub_eq_zero]
 rw [base, ←z.ey_joint g hx hw,Hom.mem_image]
 simp
variable {r:Aperture}
set_option synthInstance.maxSize 2048 in
def paired (z:Params) (s t:Slot) (p:HPrime):=∃ k,z.Pairing s t p k
open NSA.Pin35 in
set_option maxHeartbeats 1700000 in
private lemma k13:Legal (fun a b c d r:Hy ℝ=>∃ k:fixed ℕ,0<k ∧ c=r^k*a ∧ d=r^k*b):=by
 rw [show (fun a b c d r:Hy ℝ=>∃ k:fixed ℕ,0<k ∧ c=r^k*a ∧ d=r^k*b)=
   fun a b c d r=>Truth (Lift.map₂ (fun η r=>∃ k:ℕ,0<k ∧ η.1.2=r^k*η.1.1.1 ∧ η.2=r^k*η.1.1.2)
     (Lift.map₂ Prod.mk (Lift.map₂ Prod.mk (Lift.map₂ Prod.mk a b) c) d) r) by
   funext a b c d r;apply propext
   refine (ask (ad (ad (ad (ad (ad start a) b) c) d) r) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩,r⟩;rfl]
 refine legal_fun fun _ _ u=>plot_fun fun _ i _ v=>plot_fun fun _ j _ w=>
   plot_fun fun _ k _ x=>plot_fun fun _ l _ y=>?_
 apply legal_truth.map
 apply Lift.plot_map₂ _ _ y
 exact Lift.plot_map₂ Prod.mk (Lift.plot_map₂ Prod.mk
   (Lift.plot_map₂ Prod.mk ((((u.reindex i).reindex j).reindex k).reindex l)
     (((v.reindex j).reindex k).reindex l)) ((w.reindex k).reindex l)) (x.reindex l)
private lemma le13 {I:Probe} {x y:I→Hy ℝ} (h:Plot x) (k:Plot y):Plot (fun i=>x i≤ y i):=
 legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) h k)
private lemma la13 {I:Probe} {s:I→Slot} (h:Plot s):Plot (fun i=>(s i).a):=
 Lift.plot_map Band.a (Lift.plot_map Stamp.toBand h)
private lemma lb13 {I:Probe} {s:I→Slot} (h:Plot s):Plot (fun i=>(s i).b):=
 Lift.plot_map Band.b (Lift.plot_map Stamp.toBand h)
private lemma live13 (z:Params) {I:Probe} {s:I→Slot} (h:Plot s):Plot (fun i=>z.Live (s i)):=by
 have a:=legal_auto z.slotCap I
 exact (legal_and.map (le13 (lb13 h) a)).app
   ((legal_and.map (le13 (PV.inv (la13 h)) a)).app (le13 (Lift.plot_map Stamp.t h) a))
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
lemma legal_paired (z:Params):Legal (paired z):=by
 have e:paired z=fun s t p=>z.Live s ∧ z.Live t ∧ z.Has p ∧
     ∃ k:fixed ℕ,0<k ∧ t.a=p.num^k*s.a ∧ t.b=p.num^k*s.b:=by
   funext s t p;simp only [paired,Params.Pairing,exists_and_left]
 rw [e]
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun I u P p=>?_
 have x:=(a.reindex r).reindex u
 have y:=b.reindex u
 have v:Plot (fun i=>z.Has (P i)):=by
   apply Transfer.Prog.plot_readProp
   with_reducible repeat' first | assumption | exact (legal_all _).plot | apply Transfer.Prog.plot_push
 have n:=PV.castN (Lift.plot_map (fun p:Nat.Primes=>p.val) p)
 exact (legal_and.map (live13 z x)).app ((legal_and.map (live13 z y)).app
   ((legal_and.map v).app (((((k13.map (la13 x)).app (lb13 x)).app (la13 y)).app (lb13 y)).app n)))
set_option synthInstance.maxSize 2048 in
def Sees (r:Aperture) (z:Station) (s t:Slot):=
 r.Fits z s ∧ r.Fits z t ∧ paired z.toParams s t r.p
set_option synthInstance.maxSize 2048 in
lemma legal_Sees:Legal (fun r=>Sees r z):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=>?_
 have x:=(a.reindex r).reindex u
 have y:=b.reindex u
 have f:=(legal_Fits z).map x
 exact (legal_and.map (f.app y)).app ((legal_and.map (f.app c)).app
   ((((legal_paired z.toParams).map y).app c).app (legal_p.map x)))
set_option synthInstance.maxSize 2048 in
lemma Sees.matched (h:r.Sees z s t) {i:Obs z.G}
   {a:(z.Y s r.p .canon).El i} {b:(z.Y t r.p .canon).El i}
   (e:z.lo s t r.p a=z.hi s t r.p b):r.shutter z s a=r.shutter z t b:=by
 obtain ⟨hs,ht,k,g⟩:=h
 let x:=(s.t + t.t)*r.p.log
 have hx:z.Width x:=by
   unfold x;rw [add_mul]
   exact ⟨add_nonneg hs.wide.1 ht.wide.1,hs.wide.2.add ht.wide.2⟩
 have hw:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (r.w) (x):=by
   unfold x;rw [add_mul]
   exact hs.ww.trans (AlmostLE.of_le (le_add_of_nonneg_right ht.wide.1))
 obtain ⟨c,-,rfl,rfl⟩:=(lens_match_iff g hx rfl _ _).mp e
 rw [←Hom.comp_apply, ←Hom.comp_apply,hs.shutter_ey hx hw,ht.shutter_ey hx hw]
set_option synthInstance.maxSize 2048 in
lemma Sees.descends (h:r.Sees z s t):
   (z.lo s t r.p).ker ≤ (r.shutter z s).ker:=by
 intro i x hx
 rw [Hom.mem_ker]
 rw [h.matched (b:=0) (by rw [Hom.mem_ker.mp hx,Hom.apply_zero]),Hom.apply_zero]
set_option synthInstance.maxSize 2048 in
lemma Sees.lo_surj (h:r.Sees z s t):(z.lo s t r.p).Surjective:=by
 obtain ⟨k,g⟩:=h.2.2
 exact z.lo_surj g
open Classical in
set_option synthInstance.maxSize 2048 in
def iris (r:Aperture) (z:Station) (s t:Slot):Hom (z.Lens s t r.p) (r.chamber z):=
 if h:r.Sees z s t then (z.lo s t r.p).epiDesc (r.shutter z s) h.lo_surj h.descends else 0
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
lemma legal_iris:Legal (fun r=>iris r z):=by
 classical
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=>?_
 have x:=(a.reindex r).reindex u
 have y:=b.reindex u
 have p:=legal_p.map x
 have l:=((z.legal_Lens.map y).app c).app p
 have w:=(legal_chamber z).map x
 have n:=((z.legal_Y.map y).app p).app (legal_all Mode.canon).plot
 have d:=((z.legal_lo.map y).app c).app p
 have m:=((legal_shutter (z:=z)).map x).app y
 unfold iris
 refine plot_dite ((((legal_Sees (z:=z)).map x).app y).app c) (plot_fun fun _ t H _=>?_)
   (plot_fun fun _ t _ _=>(Hom.legal_zero.map (l.reindex t)).app (w.reindex t))
 exact ((((((Hom.legal_epiDesc.map (n.reindex t)).app (l.reindex t)).app (w.reindex t)).app
   (d.reindex t)).app (m.reindex t)).app (plot_proof fun i=>(H i).lo_surj)).app (plot_proof fun i=>(H i).descends)
set_option synthInstance.maxSize 2048 in
lemma Sees.iris_lo (h:r.Sees z s t):
   (r.iris z s t).comp (z.lo s t r.p)=r.shutter z s:=by
 rw [iris,dite_eq_left h]
 apply Hom.ext;intro x;simp
set_option synthInstance.maxSize 2048 in
lemma Sees.iris_hi (h:r.Sees z s t):
   (r.iris z s t).comp (z.hi s t r.p)=r.shutter z t:=by
 apply Hom.ext;intro x
 obtain ⟨y,e⟩:=h.lo_surj (z.hi s t r.p x)
 rw [Hom.comp_apply, ←e, ←Hom.comp_apply,h.iris_lo]
 exact h.matched e
set_option synthInstance.maxSize 2048 in
lemma Sees.iris_surj (h:r.Sees z s t):(r.iris z s t).Surjective:=by
 apply epi_outer (f:=z.lo s t r.p)
 rw [h.iris_lo]
 exact h.1.shutter_surj
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Echo.Trim
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
variable {r:Aperture} {z:Station} {w h:(fixed ℝ)} {s:Slot}
set_option synthInstance.maxSize 2048 in
abbrev crop (r:Aperture) (w h:(fixed ℝ)):= {r with w,h}
set_option synthInstance.maxSize 2048 in
def CanTrim (r:Aperture) (z:Station) (w h:(fixed ℝ)):=
 r.OK z ∧ 0 ≤ w ∧ w ≤ r.w ∧ 0 ≤ h ∧ h ≤ r.h
set_option synthInstance.maxSize 2048 in
lemma legal_CanTrim:Legal (fun r=>CanTrim r z):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun I u _ h=>?_
 have x:=(a.reindex r).reindex u
 have y:=b.reindex u
 have n:=legal_auto (0:Hy ℝ) I
 exact (legal_and.map ((legal_OK z).map x)).app ((legal_and.map (le13 n y)).app
   ((legal_and.map (le13 y (legal_w.map x))).app ((legal_and.map (le13 n h)).app (le13 h (legal_h.map x)))))
set_option synthInstance.maxSize 2048 in
lemma CanTrim.crop_ok (t:r.CanTrim z w h):(r.crop w h).OK z:=by
 unfold OK crop
 dsimp only
 obtain ⟨⟨a,b,c,d,e,f,g,i⟩,p,q,u,v⟩:=t
 exact ⟨a,b,c,d,p,q.trans f,u,v.trans i⟩
set_option synthInstance.maxSize 2048 in
lemma CanTrim.width (t:r.CanTrim z w h):z.Width w:=t.crop_ok.width
set_option synthInstance.maxSize 2048 in
lemma CanTrim.depth (t:r.CanTrim z w h):(r.crop w h).depth z ≤ r.depth z:=by
 rw [t.crop_ok.depth,t.1.depth]
 change z.G.res h ≤ _
 have m:=z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
 exact B35.res (m.of_between t.2.2.2.1 (t.2.2.2.2.trans t.1.2.2.2.2.2.2.2))
   (m.of_between t.1.2.2.2.2.2.2.1 t.1.2.2.2.2.2.2.2) t.2.2.2.2
set_option synthInstance.maxSize 2048 in
lemma CanTrim.crop_fits (t:r.CanTrim z w h) (f:r.Fits z s):(r.crop w h).Fits z s:=
 ⟨t.crop_ok,f.live,f.aligned,
   (add_le_add t.2.2.1 (mul_le_mul_of_nonneg_right t.2.2.2.2 s.b_pos.le)).trans f.2.2.2⟩
set_option synthInstance.maxSize 2048 in
lemma CanTrim.descends (t:r.CanTrim z w h):
   (r.panel z).ker ≤ (((r.crop w h).panel z).comp (z.cut r.p r.w w)).ker:=by
 rw [panel_ker, ←Hom.preimage_bot,Hom.preimage_comp,Hom.preimage_bot,panel_ker,
   blind,blind, ←Hom.preimage_comp]
 change _ ≤ ((z.arc r.p w r.a r.b).comp _).preimage _
 rw [←z.cut_arc t.1.has t.width t.1.width (AlmostLE.of_le t.2.2.1) t.1.pos,Hom.preimage_comp]
 apply Hom.preimage_mono
 rw [←Hom.image_le,Hom.image_rollIm]
 exact (Obj.Sub.roll_le_rollIm ..).trans (Obj.rollIm_anti _ t.depth)
open Classical in
set_option synthInstance.maxSize 2048 in
def trim (r:Aperture) (z:Station) (w h:(fixed ℝ)):
   Hom (r.chamber z) ((r.crop w h).chamber z):=
 if t:r.CanTrim z w h then
   (r.panel z).epiDesc (((r.crop w h).panel z).comp (z.cut r.p r.w w)) (r.panel_surj z) t.descends
 else 0
private lemma cr13 {I:Probe} {R:I→Aperture} {W D:I→Hy ℝ}
   (x:Plot R) (y:Plot W) (h:Plot D):Plot (fun i=>(R i).crop (W i) (D i)):=
 ⟨legal_p.map x,legal_a.map x,legal_b.map x,y,h⟩
set_option maxHeartbeats 340000 in
private lemma cp13 {I:Probe} {R:I→Aperture} {W D:I→Hy ℝ}
   (x:Plot R) (y:Plot W) (h:Plot D):Plot (fun i=>((R i).crop (W i) (D i)).panel z |>.comp
     (z.cut (R i).p (R i).w (W i))):=by
 have c:=cr13 x y h
 have p:=legal_p.map x
 have w:=legal_w.map x
 have f:=((z.legal_cut.map p).app w).app y
 have u:=(z.legal_Vy.map w).app p
 have v:=(z.legal_Vy.map y).app p
 have g:=(legal_panel z).map c
 exact ((((Hom.legal_comp.map u).app v).app ((legal_chamber z).map c)).app g).app f
set_option maxHeartbeats 340000 in
private lemma ep13 {I:Probe} {R:I→Aperture} {W D:I→Hy ℝ}
   (x:Plot R) (y:Plot W) (h:Plot D) (e:∀ i,(R i).CanTrim z (W i) (D i)):
   Plot (fun i=>((R i).panel z).epiDesc ((((R i).crop (W i) (D i)).panel z).comp
     (z.cut (R i).p (R i).w (W i))) ((R i).panel_surj z) (e i).descends):=by
 have l:=(legal_chamber z).map x
 have d:=(legal_chamber z).map (cr13 x y h)
 have v:=(z.legal_Vy.map (legal_w.map x)).app (legal_p.map x)
 have q:=(((Hom.legal_epiDesc.map v).app l).app d).app ((legal_panel z).map x)
 have w:=q.app (cp13 (z:=z) x y h)
 exact (w.app (plot_proof fun i=>(R i).panel_surj z)).app (plot_proof fun i=>(e i).descends)
set_option maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma legal_trim:Legal (fun r=>trim r z):=by
 classical
 refine legal_fun fun _ R a=>plot_fun fun _ r W b=>plot_fun fun I u D h=>?_
 have x:=(a.reindex r).reindex u
 have y:=b.reindex u
 have l:=(legal_chamber z).map x
 have d:=(legal_chamber z).map (cr13 x y h)
 unfold trim
 refine plot_dite ((((legal_CanTrim (z:=z)).map x).app y).app h) (plot_fun fun _ t H _=>?_)
   (plot_fun fun _ t _ _=>(Hom.legal_zero.map (l.reindex t)).app (d.reindex t))
 exact ep13 (x.reindex t) (y.reindex t) (h.reindex t) H
set_option synthInstance.maxSize 2048 in
lemma CanTrim.trim_panel (t:r.CanTrim z w h):
   (r.trim z w h).comp (r.panel z)=((r.crop w h).panel z).comp (z.cut r.p r.w w):=by
 rw [trim,dite_eq_left t]
 apply Hom.ext;intro x;simp
set_option synthInstance.maxSize 2048 in
lemma CanTrim.trim_surj (t:r.CanTrim z w h):(r.trim z w h).Surjective:=by
 apply epi_outer (f:=r.panel z)
 rw [t.trim_panel]
 exact ((r.crop w h).panel_surj z).comp (cut_surj t.1.has t.width t.1.width (AlmostLE.of_le t.2.2.1))
set_option synthInstance.maxSize 2048 in
lemma CanTrim.trim_comp (t:r.CanTrim z w h) {w' h'}
   (t' :(r.crop w h).CanTrim z w' h'):
   ((r.crop w h).trim z w' h').comp (r.trim z w h)=r.trim z w' h':=by
 have le:w' ≤ w:=t'.2.2.1
 have t0:r.CanTrim z w' h':=
   ⟨t.1,t'.2.1,le.trans t.2.2.1,t'.2.2.2.1,t'.2.2.2.2.trans t.2.2.2.2⟩
 apply cancel_epi (r.panel_surj z)
 rw [t0.trim_panel,Hom.comp_assoc,t.trim_panel, ←Hom.comp_assoc,t'.trim_panel,Hom.comp_assoc,
   ←z.cut_comp t.1.has t'.width t.width t.1.width (AlmostLE.of_le t'.2.2.1) (AlmostLE.of_le t.2.2.1)]
set_option synthInstance.maxSize 2048 in
lemma CanTrim.trim_shutter (t:r.CanTrim z w h) (f:r.Fits z s):
   (r.trim z w h).comp (r.shutter z s)=(r.crop w h).shutter z s:=by
 have g:=t.crop_fits f
 apply cancel_epi (z.ey_surj f.live f.ok.has f.wide (AlmostLE.refl _))
 rw [Hom.comp_assoc,f.shutter_ey f.wide f.ww, ←Hom.comp_assoc,t.trim_panel,Hom.comp_assoc,
     z.cut_comp t.1.has t.width t.1.width f.wide (AlmostLE.of_le t.2.2.1) f.ww]
 exact (g.shutter_ey g.wide g.ww).symm
set_option synthInstance.maxSize 2048 in
lemma CanTrim.trim_depth_panel (t:r.CanTrim z r.w h):
   (r.trim z r.w h).comp (r.panel z)=(r.crop r.w h).panel z:=by
 rw [t.trim_panel,cut_self t.1.has t.width,Hom.comp_id]
set_option synthInstance.maxSize 2048 in
lemma CanTrim.trim_depth_ker (t:r.CanTrim z r.w h):
   (r.trim z r.w h).ker=(r.chamber z).rollIm ((r.crop r.w h).depth z):=by
 suffices e:(r.panel z).preimage (r.trim z r.w h).ker=
             (r.panel z).preimage ((r.chamber z).rollIm ((r.crop r.w h).depth z)) by
   have q:=congrArg (r.panel z).image e
   simpa only [(r.panel_surj z).image_preimage] using q
 rw [←Hom.preimage_bot, ←Hom.preimage_comp,t.trim_depth_panel,Hom.preimage_bot,panel_ker,
     t.1.panel_preimage t.depth]
 rfl
set_option synthInstance.maxSize 2048 in
lemma OK.trim_self (u:r.OK z):r.trim z r.w r.h=Hom.id _:=by
 have t:r.CanTrim z r.w r.h:=⟨u,u.2.2.2.2.1,le_rfl,u.2.2.2.2.2.2.1,le_rfl⟩
 apply cancel_epi (r.panel_surj z)
 rw [t.trim_depth_panel,Hom.id_comp]
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Block.Sieve
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix
namespace Port
variable {S I:Type*} [Fintype S] [Fintype I]
variable {m:ℕ}
variable {R:Type*} [Ring R]
def sieve (x:Port S (Fin m)) (L M:ℤ → Matrix I I R) (t:S → ℤ):
   Matrix (S × I) (S × I) R:=
 let E:=strandZ I R (x.vary fun s=>shiftM m (t s))
 bundle (fun s=>M ((x.get s:ℤ) + t s)) * E * bundle (fun s=>L (x.get s)) - E
lemma sieve_defect [DecidableEq S] [DecidableEq I]
   (x:Port S (Fin m)) (L M:ℤ → Matrix I I R) (t:S → ℤ):
   x.sieve L M t=Matrix.comp _ _ _ _ _ (x.portDefect L M t):=by
 simp only [sieve,strandZ,strand_icast,bundle_comp, ← comp_mul]
 rfl
def denMatrix (S:Type*) (m:ℕ):Matrix S S ℤ:=by
 classical
 exact denom m • 1
omit [Fintype S] in
lemma denMatrix_cast [DecidableEq S]:
   icast R (denMatrix S m)=denom m • 1:=by
 ext;simp [denMatrix,icast_apply,Matrix.one_apply]
variable {K:Type*} [Field K] {p:Nat.Primes} {w:FinEmb K p}
variable {L M:ℤ → Matrix I I K}
lemma tin_sieve (hL:∀ k,TinMat w (L k)) (hM:∀ k,TinMat w (M k))
   (x:Port S (Fin m)) (t:S → ℤ):TinMat w (x.sieve L M t):=
 .sub (.mul (.mul (tinMat_bundle (fun _=>hM _)) (tinMat_strandZ _ _ _))
   (tinMat_bundle (fun _=>hL _))) (tinMat_strandZ _ _ _)
lemma clip_sieve (hL:∀ k,TinMat w (L k)) (hM:∀ k,TinMat w (M k)) (e:ℕ)
   (x:Port S (Fin m)) (t:S → ℤ):
   clipMat w e (x.sieve L M t)=x.sieve (clipMat w e ∘ L) (clipMat w e ∘ M) t:=by
 let l:=tinMat_bundle (fun s=>hL (x.get s))
 let n:=tinMat_bundle (fun s=>hM ((x.get s:ℤ) + t s))
 let d:=tinMat_strandZ w I (x.vary fun s=>shiftM m (t s))
 unfold sieve;dsimp
 rw [clipMat_sub _ ((n.mul d).mul l) d,clipMat_mul _ (n.mul d) l,
   clipMat_mul _ n d,clipMat_bundle,clipMat_bundle,clipMat_strandZ]
omit [Fintype I] in
lemma mahler_clip_periodic (w:FinEmb K p) (e:ℕ)
   (h:Function.Periodic L p.val):
   IsMahler (p.val*e) (clipMat w e ∘ L):=by
 refine isMahler_periodic p.prop (h.comp _) ?_
 ext
 simp [nsmul_eq_mul,tint_pow]
omit [Fintype S] in
def coinCut (x:Port S (Fin (2*m))) (s:S):ℤ:=
 coinShift m ((x.sub (coin m)).get s)
lemma clip_sieve_eq [DecidableEq I] (p:Nat.Primes)
   (x:Port S (Fin (2*m))) (t:ℤ) (e:ℕ) (h:p.val * e ≤ m+1):
   ∃ A B:Matrix S S ℤ,∀ (w:FinEmb K p) (L M:ℤ → Matrix I I K),
   (∀ k,TinMat w (L k)) → (∀ k,TinMat w (M k)) →
   Function.Periodic L p.val → Function.Periodic M p.val →
   (∀ k,M k * L k=1) →
   clipMat w e (strandZ I K (denMatrix S (2*m)) * x.sieve L M (fun _=>t))=
     clipMat w e (strandZ I K A * (x.sub (half m)).sieve L M x.coinCut * strandZ I K B):=by
 classical
 obtain ⟨A,B,g⟩:=x.portDefect_compression t
 refine ⟨A,B,fun w L M hl hm pl pm inv=>?_⟩
 have c:=g ((mahler_clip_periodic w e pl).mono h) ((mahler_clip_periodic w e pm).mono h)
   (by
     intro k
     rw [Function.comp_apply,Function.comp_apply,
       ← clipMat_mul _ (hm k) (hl k),inv,clipMat_one])
 let small:=tin_sieve hl hm (x.sub (half m)) x.coinCut
 rw [clipMat_mul _ (tinMat_strandZ _ _ _) (tin_sieve hl hm x _),
   clipMat_mul _ ((tinMat_strandZ _ _ _).mul small) (tinMat_strandZ _ _ _),
   clipMat_mul _ (tinMat_strandZ _ _ _) small]
 simp only [clipMat_strandZ,clip_sieve hl hm]
 simp only [sieve_defect,strandZ,strand_icast,← comp_mul]
 rw [denMatrix_cast,smul_mul_assoc,one_mul,c]
 rfl
end Port
end OAI.NumberTheory.RankCircuits.Pas
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Cockpit.Deck
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square
open Igneous Igneous.Freeze
open HX Classical
set_option synthInstance.maxSize 2048 in
lemma right_epi {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
   {f:Hom X Y} {g h:Hom Y Z}
   (s:f.Surjective) (e:g.comp f=h.comp f):g=h:=by
 apply Hom.ext;intro y
 obtain ⟨x,rfl⟩:=s y
 rw [← Hom.comp_apply,e,Hom.comp_apply]
set_option synthInstance.maxSize 2048 in
structure Deck (z:Archive) (p:HPrime) (X:z.main.H.Obj) where
 spin:z.main.localMat p → X.End
 legal:Legal spin
 test:TestPrime z.E p
 spin_one:spin 1=1
 spin_add {A B}:z.main.OkLocal A → z.main.OkLocal B →
   spin (A+B)=spin A + spin B
 spin_mul {A B}:z.main.OkLocal A → z.main.OkLocal B →
   spin (A*B)=spin A * spin B
namespace Deck
variable {z:Archive} {p:HPrime} {X:z.main.H.Obj}
set_option synthInstance.maxSize 2048 in
instance:Law (Deck z p X) ((internalSpace Dyn.{0}).hom z.main.H.zoneSpace):=
 Law.pull spin
set_option synthInstance.maxSize 2048 in
instance:AllLegal (Deck z p X):=⟨fun d=>d.legal⟩
set_option synthInstance.maxSize 2048 in
lemma legal_spin:Legal (@Deck.spin z):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ x=>x
set_option synthInstance.maxSize 2048 in
lemma legal_mk:Legal (@Deck.mk z):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ x=>plot_fun fun _ r _ _=>
   plot_fun fun _ s _ _=>plot_fun fun _ t _ _=>plot_fun fun _ u _ _=>plot_fun fun _ v _ _=>
     ((((x.reindex r).reindex s).reindex t).reindex u).reindex v
variable (K:Deck z p X)
variable {A B:z.main.localMat p}
set_option synthInstance.maxSize 2048 in
lemma spin_zero:K.spin 0=0:=by
 have h:=K.spin_add .zero .zero
 rw [show (0:z.main.localMat p)+0=0 by
   rw [←z.main.atPrime_zero p,←FlightRep.addAt,FlightRep.zeroB]] at h
 simpa using h.symm
set_option synthInstance.maxSize 2048 in
lemma spin_neg (ha:z.main.OkLocal A):K.spin (-A)= -K.spin A:=by
 rw [eq_neg_iff_add_eq_zero,← K.spin_add ha.neg ha,
   FlightRep.negBzero z.params p A,K.spin_zero]
open NF FlightRep NSA.ShelfModel NSA.Pin27 NSA.Transfer
section
variable {j:Stage} {k:NF} {L:NSA.Obj.{0}} {a:Sample→StationField} {b:Sample→Type}
 {p:HPrime} {q:Sample→Nat.Primes}
variable {A B:Arr (k.fin p) (Arr k.Gal (k.mat L L))} {x y:∀ i,Box (a i) (b i) (q i)}
 (h:Rep j k a) (l:Rep j L b) (m:Rep j p q)
include h l m
private lemma sub13 (u:Rep j A x) (v:Rep j B y):Rep j (locSub k (k.fin p) k.Gal L A B) (fun i=>x i-y i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ h (rep_fin h m)) (rep_Gal h)) l) u) v)
end
private lemma sub13eq (A B:z.main.localMat p):A-B=A+ -B:=by
 obtain ⟨_,_,_,_,_,_,_,h,l,m,u,v,_,_⟩:=getL z.params p A B B
 exact ((sub13 h l m u v).eq_iff (addL h l m u (negL h l m v))).mpr (.of_forall fun _=>sub_eq_add_neg ..)
set_option synthInstance.maxSize 2048 in
lemma spin_sub (ha:z.main.OkLocal A) (hb:z.main.OkLocal B):
   K.spin (A-B)=K.spin A - K.spin B:=by
 rw [sub13eq A B,
   K.spin_add ha hb.neg,K.spin_neg hb,sub_eq_add_neg]
set_option synthInstance.maxSize 2048 in
lemma spin_bijective (h:z.main.UnitLocal A):(K.spin A).Bijective:=by
 obtain ⟨ha,B,hb,e⟩:=h
 refine Hom.Surjective.bijective ?_ le_rfl
 intro u y
 exact ⟨K.spin B y,by rw [← Hom.mul_apply, ← K.spin_mul ha hb,e,K.spin_one,Hom.one_apply]⟩
set_option synthInstance.maxSize 2048 in
def unit (A:z.main.localMat p):X.Aut:=
 if h:z.main.UnitLocal A then ⟨K.spin A,K.spin_bijective h⟩ else 1
set_option synthInstance.maxSize 2048 in
lemma legal_unit:Legal (@unit z):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ s _ k=>plot_fun fun _ t _ b=>?_
 have u:=((p.reindex r).reindex s).reindex t
 have v:=(x.reindex s).reindex t
 have f:=((legal_spin.map u).app v).app (k.reindex t)
 have h:=(z.main.legal_UnitLocal.map u).app b
 unfold unit
 refine plot_dite h (plot_fun fun _ q _ _=>?_) (plot_fun fun _ q _ _=>?_)
 · exact (f.app b).reindex q
 · exact HX.Obj.Iso.legal_one.map (v.reindex q)
open HX.Obj.Iso
set_option synthInstance.maxSize 2048 in
lemma unit_hom (h:z.main.UnitLocal A):(K.unit A).hom=K.spin A:=by
 rw [unit,dite_eq_left h]
set_option synthInstance.maxSize 2048 in
lemma unit_one:K.unit 1=1:=hom_injective (by rw [K.unit_hom .one,K.spin_one,hom_one])
set_option synthInstance.maxSize 2048 in
lemma unit_mul (ha:z.main.UnitLocal A) (hb:z.main.UnitLocal B):
   K.unit (A*B)=K.unit A * K.unit B:=
 hom_injective (by rw [K.unit_hom (ha.mul hb),hom_mul,K.unit_hom ha,K.unit_hom hb,
   K.spin_mul ha.1 hb.1])
set_option synthInstance.maxSize 2048 in
def depth (e:(fixed ℕ)):X.End:=K.spin (z.main.vertical p (z.main.powMat p e))
set_option synthInstance.maxSize 2048 in
lemma legal_depth:Legal (@depth z):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ s _ k=>plot_fun fun J t _ v=>?_
 have u:=((p.reindex r).reindex s).reindex t
 have f:=((legal_spin.map u).app ((x.reindex s).reindex t)).app (k.reindex t)
 have n:=Lift.plot_map (fun i:ℕ=>(i:ℤ)) v
 apply f.app
 dsimp only [Params.vertical,Params.atPrime,Params.vert,Params.powMat,Params.scalar,iconst]
 apply plot_read;apply plot_push
 · apply plot_push
   · apply plot_push
     · exact legal_auto _ _
     · exact plot_readType _ _ (plot_push _ _ (legal_auto _ _) u)
   · exact legal_auto _ _
 apply plot_read;apply plot_push
 · exact legal_auto _ _
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _)
   (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) u) n))) (legal_auto _ _))
set_option synthInstance.maxSize 2048 in
lemma depth_zero:K.depth 0=1:=by
 unfold depth
 rw [hnatCast_zero,z.main.powMat_zero,z.main.vertical_one,K.spin_one]
set_option synthInstance.maxSize 2048 in
lemma depth_add (e e' :(fixed ℕ)):K.depth (e+e')=K.depth e * K.depth e':=by
 unfold depth
 rw [hnatCast_add,z.main.powMat_add,z.main.vertical_mul,K.spin_mul (.depth _) (.depth _)]
set_option synthInstance.maxSize 2048 in
lemma depth_comm (e:(fixed ℕ)) (ha:z.main.OkLocal A):
   Commute (K.depth e) (K.spin A):=by
 show _ * _=_ * _
 rw [depth,← K.spin_mul (.depth _) ha,← K.spin_mul ha (.depth _),z.main.powComm]
set_option maxHeartbeats 1600000 in
private lemma repTag13 {s:Stage} {K:Sample→StationField} {N:Sample→Type} {q:Sample→Nat.Primes}
   {a:Sample→ℤ} {X:∀i,Box (K i) (N i) (q i)} {z:Params} {p:HPrime} {j:Hy ℤ} {A:z.localMat p}
   (h:Rep s z.k K) (l:Rep s z.L N) (m:Rep s p q) (u:Rep s A X) (e:Rep s j a):
   Rep s (z.retag j A) (fun i v σ=>X i v (tag v (a i) σ)):=by
 have b:=rep_mat h l l
 have g:=rep_Gal h
 have f:=rep_fin h m
 unfold Params.retag
 refine opack_rep _ _ _ _ _ (fun i v σ=>X i v (tag v (a i) σ)) f (rep_arr g b) ?_
 intro v r x t
 have d:=rep_ieval (f.reidx r) ((rep_arr g b).reidx r) (u.reidx r) t
 refine opack_rep _ _ _ _ _ (fun i σ=>X (r i) (x i) (tag (x i) (a (r i)) σ)) (g.reidx r) (b.reidx r) ?_
 intro σ w y o
 refine rep_ieval ((g.reidx r).reidx w) ((b.reidx r).reidx w) (d.reidx w) ?_
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (model₂ ((h.reidx r).reidx w) ((m.reidx r).reidx w)) (t.reidx w)) ((e.reidx r).reidx w)) o)
private abbrev Env13:=Σ _:(Σ _:Root StationField,Nat.Primes),Type
private abbrev Mat13 (s:Env13):=Box s.1.1.2 s.2 s.1.2
private def args13 (z:Params) {p} (A:z.localMat p):=
 push _ Mat13 (z.localMat p) (push _ (fun _=>Type) (fixed (Type 0)) (env₂ z.k p) z.L) A
private abbrev env13 (z:Params) (j:Hy ℤ) {p} (A:z.localMat p):=
 push _ (fun _=>ℤ) (fixed ℤ) (args13 z A) j
private abbrev box13 (t:Σ _:Sigma Mat13,ℤ):=Mat13 t.1.1
private def f13 (t:Σ _:Sigma Mat13,ℤ):box13 t:=fun v σ=>t.1.2 v (tag v t.2 σ)
private lemma rt13eq (z:Params) (j:Hy ℤ) {p} (A:z.localMat p):
   ∃ h,z.retag j A=Prog.read _ box13 f13 (env13 z j A) (z.localMat p) h:=by
 obtain ⟨i,K,N,q,X,_,_,h,l,m,u,_,_,_⟩:=getL z p A A A
 obtain ⟨r,_,v⟩:=(rep_std i ℤ).exists_rep j
 have b:=rep_arr (rep_fin h m) (rep_arr (rep_Gal h) (rep_mat h l l))
 have w:=models_push _ Mat13 _ _ A _ X (models_push _ (fun _=>Type) (fixed (Type 0)) _ _ _ N (model₂ h m) l) u
 have f:=models_push _ (fun _=>ℤ) (fixed ℤ) _ _ _ _ (w.reidx r) v
 exact ⟨Prog.fits _ _ _ _ _ _ f (b.reidx r),
   (repTag13 (h.reidx r) (l.reidx r) (m.reidx r) (u.reidx r) v).unique (rep_read _ box13 f13 _ _ _ _ f)⟩
private lemma rt13 (z:Params):Legal (@Params.retag z):=by
 refine legal_fun fun _ _ j=>plot_fun fun _ r _ p=>plot_fun fun _ t _ u=>?_
 have q:=p.reindex t
 have a:=(j.reindex r).reindex t
 choose d e using fun j p (A:z.localMat p)=>rt13eq z j A
 simp_rw [e]
 unfold env13 args13 env₂ Pin27.env
 apply plot_read
 repeat' first | assumption | exact (legal_all _).plot | apply plot_push
section
variable [PlaceAPI]
variable {p:HPrime} {X:z.main.H.Obj}
variable (K:Deck z p X)
set_option synthInstance.maxSize 2048 in
def retag (j:(fixed ℤ)):Deck z p X where
 spin A:=K.spin (z.main.retag j A)
 legal:=legal_fun fun _ _ x=>K.legal.map ((((rt13 z.params).app (legal_all j)).app (legal_all p)).map x)
 test:=K.test
 spin_one:=by rw [z.main.retag_one,K.spin_one]
 spin_add ha hb:=by rw [z.main.retag_add,K.spin_add (ha.retag _) (hb.retag _)]
 spin_mul ha hb:=by rw [z.main.retag_mul,K.spin_mul (ha.retag _) (hb.retag _)]
set_option synthInstance.maxSize 2048 in
lemma legal_retag:Legal (@retag z _):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ s _ k=>plot_fun fun _ t _ j=>?_
 have u:=((p.reindex r).reindex s).reindex t
 have v:=(x.reindex s).reindex t
 have f:=((legal_spin.map u).app v).app (k.reindex t)
 have a:=((rt13 z.params).map j).app u
 exact plot_fun fun _ l _ y=>(f.reindex l).app ((a.reindex l).app y)
set_option synthInstance.maxSize 2048 in
lemma retag_spin (j) (A:z.main.localMat p):
   (K.retag j).spin A=K.spin (z.main.retag j A):=rfl
set_option synthInstance.maxSize 2048 in
lemma retag_zero:K.retag 0=K:=by
 cases K
 simp [retag,z.main.retag_zero_tag]
set_option synthInstance.maxSize 2048 in
lemma retag_add (i j):K.retag (i+j)=(K.retag i).retag j:=by
 simp [retag,z.main.retag_add_tag]
set_option synthInstance.maxSize 2048 in
lemma retag_unit (j) {A:z.main.localMat p} (ha:z.main.UnitLocal A):
   (K.retag j).unit A=K.unit (z.main.retag j A):=
 hom_injective (by rw [(K.retag j).unit_hom ha,K.unit_hom (ha.retag _),retag_spin])
set_option synthInstance.maxSize 2048 in
lemma retag_vert (j M):
   (K.retag j).spin (z.main.vertical p M)=K.spin (z.main.vertical p M):=by
 rw [retag_spin,z.main.retag_vertical]
set_option synthInstance.maxSize 2048 in
lemma retag_depth (j e):(K.retag j).depth e=K.depth e:=K.retag_vert ..
end
variable {Y Z:z.main.H.Obj}
set_option synthInstance.maxSize 2048 in
def Link (L:Deck z p Y) (f:Hom X Y):Prop:=
 ∀ ⦃A⦄,z.main.OkLocal A → f.comp (K.spin A)=(L.spin A).comp f
set_option synthInstance.maxSize 2048 in
lemma link_id:K.Link K (Hom.id X):=by
 intro A _
 simp
set_option synthInstance.maxSize 2048 in
lemma link_depth (e:(fixed ℕ)):K.Link K (K.depth e):=
 fun _ h=>K.depth_comm _ h
namespace Link
variable {K:Deck z p X} {L:Deck z p Y} {M:Deck z p Z}
variable {f:Hom X Y} {g:Hom Y Z}
set_option synthInstance.maxSize 2048 in
lemma unit (h:K.Link L f) (ha:z.main.UnitLocal A):
   f.comp (K.unit A).hom=(L.unit A).hom.comp f:=by
 rw [K.unit_hom ha,L.unit_hom ha];exact h ha.1
set_option synthInstance.maxSize 2048 in
lemma depth (h:K.Link L f) (e:(fixed ℕ)):
   f.comp (K.depth e)=(L.depth e).comp f:=h (.depth e)
set_option synthInstance.maxSize 2048 in
lemma retag [PlaceAPI] (h:K.Link L f) (j):
   (K.retag j).Link (L.retag j) f:=fun _ ha=>h (ha.retag j)
set_option synthInstance.maxSize 2048 in
lemma comp (hg:L.Link M g) (hf:K.Link L f):K.Link M (g.comp f):=by
 intro A ha
 rw [Hom.comp_assoc,hf ha,← Hom.comp_assoc,hg ha,Hom.comp_assoc]
set_option synthInstance.maxSize 2048 in
lemma cancel (hf:K.Link L f) (hs:f.Surjective) (h:K.Link M (g.comp f)):
   L.Link M g:=by
 intro A ha
 refine right_epi hs ?_
 rw [Hom.comp_assoc,← hf ha,← Hom.comp_assoc,h ha,Hom.comp_assoc]
end Link
set_option synthInstance.maxSize 2048 in
def Closed (U:X.Sub):Prop:=
 ∀ ⦃A⦄,z.main.OkLocal A → (K.spin A).image U ≤ U
section
variable {f:Hom X Y} (h:f.Surjective) (c:K.Closed f.ker)
set_option synthInstance.maxSize 2048 in
def downSpin (K:Deck z p X) {f:Hom X Y} (h:f.Surjective) (c:K.Closed f.ker)
   (A:z.main.localMat p):Y.End:=
 if ha:z.main.OkLocal A then f.epiDesc (f.comp (K.spin A)) h (by
   intro s x hx
   rw [Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker]
   exact c ha (Hom.mem_image.mpr ⟨x,hx,rfl⟩))
 else 0
set_option synthInstance.maxSize 2048 in
lemma legal_downSpin:Legal (@downSpin z):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ s _ y=>plot_fun fun _ t _ k=>
   plot_fun fun _ u _ f=>plot_fun fun _ v _ h=>plot_fun fun _ w _ _=>plot_fun fun _ q _ b=>?_
 have d:=((((((p.reindex r).reindex s).reindex t).reindex u).reindex v).reindex w).reindex q
 have i:=(((((x.reindex s).reindex t).reindex u).reindex v).reindex w).reindex q
 have j:=((((y.reindex t).reindex u).reindex v).reindex w).reindex q
 have l:=(((k.reindex u).reindex v).reindex w).reindex q
 have m:=((f.reindex v).reindex w).reindex q
 have n:=(h.reindex w).reindex q
 have e:=(((legal_spin.map d).app i).app l).app b
 have a:=((((Hom.legal_comp.map i).app i).app j).app m).app e
 unfold downSpin
 refine plot_dite ?_ (plot_fun fun _ o _ _=>?_) (plot_fun fun _ o _ _=>?_)
 · unfold Params.OkLocal localCore
   apply plot_readProp
   repeat' first | assumption | exact (legal_all _).plot | apply plot_push
 · exact (((((((Hom.legal_epiDesc.map i).app j).app j).app m).app a).app n).reindex o).app (plot_proof _)
 · exact ((Hom.legal_zero.map j).app j).reindex o
set_option synthInstance.maxSize 2048 in
lemma downSpin_apply (ha:z.main.OkLocal A) {s} (x:X.El s):
   K.downSpin h c A (f x)=f (K.spin A x):=by
 rw [downSpin,dite_eq_left ha,Hom.epiDesc_spec,Hom.comp_apply]
set_option synthInstance.maxSize 2048 in
def down (K:Deck z p X) {f:Hom X Y} (h:f.Surjective) (c:K.Closed f.ker):
   Deck z p Y where
 spin:=K.downSpin h c
 legal:=((((((legal_downSpin.app (legal_all p)).app (legal_all X)).app (legal_all Y)).app
   (legal_all K)).app (legal_all f)).app (legal_all h)).app (legal_all c)
 test:=K.test
 spin_one:=by
   apply Hom.ext;intro y
   obtain ⟨x,rfl⟩:=h y
   rw [K.downSpin_apply h c .one,K.spin_one,Hom.one_apply,Hom.one_apply]
 spin_add ha hb:=by
   apply Hom.ext;intro y
   obtain ⟨x,rfl⟩:=h y
   rw [K.downSpin_apply h c (ha.add hb),Hom.add_apply,K.downSpin_apply h c ha,
     K.downSpin_apply h c hb,K.spin_add ha hb,Hom.add_apply,Hom.apply_add]
 spin_mul ha hb:=by
   apply Hom.ext;intro y
   obtain ⟨x,rfl⟩:=h y
   rw [K.downSpin_apply h c (ha.mul hb),Hom.mul_apply,K.downSpin_apply h c hb,
     K.downSpin_apply h c ha,K.spin_mul ha hb,Hom.mul_apply]
set_option synthInstance.maxSize 2048 in
lemma legal_down:Legal (@down z):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ s _ y=>plot_fun fun _ t _ k=>
   plot_fun fun _ u _ f=>plot_fun fun _ v _ h=>plot_fun fun _ w _ c=>?_
 have a:=(legal_downSpin.map (p.reindex r)).app x
 have b:=(a.reindex s).app y
 have d:=(b.reindex t).app k
 exact (((((d.reindex u).app f).reindex v).app h).reindex w).app c
set_option synthInstance.maxSize 2048 in
lemma link_down:K.Link (K.down h c) f:=by
 intro A ha
 apply Hom.ext;intro x
 rw [Hom.comp_apply,Hom.comp_apply];exact (K.downSpin_apply h c ha x).symm
end
set_option synthInstance.maxSize 2048 in
def quo (U:X.Sub) (c:K.Closed U):Deck z p U.quo:=
 K.down U.proj_surjective (U.proj_ker.symm ▸ c)
set_option synthInstance.maxSize 2048 in
lemma legal_quo:Legal (@quo z):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ s _ k=>plot_fun fun _ t _ m=>
   plot_fun fun _ u _ c=>?_
 have i:=(x.reindex s).reindex t
 have a:=(legal_down.map (((p.reindex r).reindex s).reindex t)).app i
 have b:=((a.app ((HX.Obj.Sub.legal_quo.map i).app m)).app (k.reindex t)).app
   ((HX.Obj.Sub.legal_proj.map i).app m)
 exact ((b.reindex u).app (plot_proof _)).app (plot_proof _)
set_option synthInstance.maxSize 2048 in
lemma link_quo (U:X.Sub) (c:K.Closed U):K.Link (K.quo U c) U.proj:=
 K.link_down ..
variable {K} {L:Deck z p Y} {f:Hom X Y}
set_option synthInstance.maxSize 2048 in
private lemma ker_range_of_square {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj}
   {u:X.End} {v:Y.End} {f:Hom X Y}
   (e:f.comp u=v.comp f):
   u.image f.ker ≤ f.ker ∧ v.image f.range ≤ f.range:=by
 constructor
 · intro s x hx
   obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
   rw [Hom.mem_ker,← Hom.comp_apply,e,Hom.comp_apply,Hom.mem_ker.mp hy,Hom.apply_zero]
 · intro s x hx
   obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
   obtain ⟨z,rfl⟩:=Hom.mem_range.mp hy
   rw [← Hom.comp_apply,← e,Hom.comp_apply]
   exact Hom.mem_range.mpr ⟨_,rfl⟩
set_option synthInstance.maxSize 2048 in
lemma Link.closed_ker (h:K.Link L f):K.Closed f.ker:=
 fun _ ha=>(ker_range_of_square (h ha)).1
set_option synthInstance.maxSize 2048 in
lemma Link.closed_range (h:K.Link L f):L.Closed f.range:=
 fun _ ha=>(ker_range_of_square (h ha)).2
set_option synthInstance.maxSize 2048 in
lemma Closed.sup {U V:X.Sub} (hu:K.Closed U) (hv:K.Closed V):
   K.Closed (U ⊔ V):=by
 intro A ha
 rw [Hom.image_sup]
 exact sup_le_sup (hu ha) (hv ha)
set_option synthInstance.maxSize 2048 in
lemma Closed.inf {U V:X.Sub} (hu:K.Closed U) (hv:K.Closed V):
   K.Closed (U ⊓ V):=
 fun _ ha=>le_inf ((Hom.image_mono _ inf_le_left).trans (hu ha))
   ((Hom.image_mono _ inf_le_right).trans (hv ha))
end Deck
end OAI.NumberTheory.RankCircuits.Pas
end
end
-- OAI.NumberTheory.RankCircuits.Place.Inertia
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
abbrev padTwist (v:FinEmb K p) (σ:Gal(K/ℚ)):FinEmb K p:=v.comp σ
abbrev padInertia (v:FinEmb K p):Subgroup Gal(K/ℚ):=
 Ideal.inertia _ (padCenter v)
abbrev padE (K:Type*) [Field K] [NumberField K] (p:Nat.Primes):=
 (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K:Type*) [Field K] [NumberField K] (p:Nat.Primes):=
 (padBase p).inertiaDegIn (𝓞 K)
lemma padBase_card (p:Nat.Primes):Nat.card (ℤ ⧸ padBase p)=p.val:=
 (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (by simp [Nat.card_eq_fintype_card])
lemma padAV_smul_pow (v:FinEmb K p) (σ:Gal(K/ℚ)) (n:ℕ) (hn:n ≠ 0):
   (∀ x:𝓞 K,σ • x - x^n ∈ padCenter v) ↔ (∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ n‖ < 1):=by
 simp only [mem_padCenter]
 change (∀ x:𝓞 K, ‖v (σ x - (x:K)^n)‖ < 1) ↔ _
 simp only [map_sub,map_pow]
 constructor
 · intro h;exact padCongr_ext (w:=padTwist v σ) hn h
 · intro h x;exact h x (finEmb_norm_le_one ..)
lemma mem_padInertia (v:FinEmb K p) (σ:Gal(K/ℚ)):
   σ ∈ padInertia v ↔ IsInertia v σ:=by
 change (∀ x:𝓞 K,σ • x - x ∈ padCenter v) ↔ _
 unfold IsInertia
 simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero
lemma pad_isFrob (v:FinEmb K p) (σ:Gal(K/ℚ)):
   IsFrobenius v σ ↔ IsArithFrobAt ℤ σ (padCenter v):=by
 unfold IsArithFrobAt AlgHom.IsArithFrobAt
 rw [← Ideal.over_def _ (padBase p),padBase_card]
 exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm
scoped instance (v:FinEmb K p):Finite (𝓞 K ⧸ padCenter v):=
 Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)
lemma IsFrobenius.av {v:FinEmb K p} {σ} (h:IsFrobenius v σ):
   padAV (padTwist v σ)=padAV v:=
 padCongr_norm p.prop.ne_zero fun x=>h _ (finEmb_norm_le_one v x)
variable [IsGalois ℚ K]
lemma card_padInertia (v:FinEmb K p):Nat.card (padInertia v)=padE K p:=
 Ideal.card_inertia_eq_ramificationIdxIn _ _
lemma unram_iff_padE:Unram K p ↔ padE K p=1:=by
 rw [Unram,not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
   Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
 change (∀ P:Ideal (𝓞 K),∀ [P.IsPrime],P.LiesOver (padBase p) → _) ↔ _
 constructor
 · intro h
   obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
   exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
     (h _ inferInstance)
 · intro h P _ _
   rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)];exact h
lemma unram_iff_inertia (v:FinEmb K p):
   Unram K p ↔ ∀ σ,IsInertia v σ → σ=1:=by
 rw [unram_iff_padE, ← card_padInertia v,Subgroup.card_eq_one,Subgroup.eq_bot_iff_forall]
 simp only [mem_padInertia]
lemma pad_frob_spec (v:FinEmb K p):IsFrobenius v (frobeniusAt v):=by
 obtain ⟨σ,hσ⟩:=IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
 exact Classical.epsilon_spec ⟨σ,(pad_isFrob ..).mpr hσ⟩
lemma pad_frob_unique (h:Unram K p) {v:FinEmb K p} {σ} (hσ:IsFrobenius v σ):
   σ=frobeniusAt v:=by
 rw [← mul_inv_eq_one]
 apply (unram_iff_inertia v).mp h
 apply (mem_padInertia ..).mp
 exact IsArithFrobAt.mul_inv_mem_inertia ((pad_isFrob ..).mp hσ)
   ((pad_isFrob ..).mp (pad_frob_spec v))
lemma pad_frob_iter (v:FinEmb K p) (n:ℕ) (x:𝓞 K):
   Ideal.Quotient.mk (padCenter v) (frobeniusAt v ^ n • x)=
     Ideal.Quotient.mk (padCenter v) x ^ p.val ^ n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [pow_succ' (frobeniusAt v),mul_smul,pow_succ,pow_mul, ← ih, ← map_pow,
     Ideal.Quotient.eq]
   exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _
lemma padF_pos:0 < padF K p:=Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))
lemma padE_pos:0 < padE K p:=by
 obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
 rw [← card_padInertia v]
 exact Nat.card_pos
lemma padCenter_card (v:FinEmb K p):
   Nat.card (𝓞 K ⧸ padCenter v)=p.val ^ padF K p:=by
 unfold padF
 rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
 exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm
open Polynomial
lemma powFixed_bound {R:Type*} [Field R] (q:ℕ) (hq:1 < q)
   (h:∀ x:R,x^q=x):Finite R ∧ Nat.card R ≤ q:=by
 classical
 let f:R[X]:=X^q-X
 have hcover (x:R):x ∈ f.roots.toFinset:=by
   rw [Multiset.mem_toFinset,mem_roots (Polynomial.X_pow_sub_X_ne_zero (R:=R) hq)]
   simp [IsRoot.def,h]
 let:Fintype R:=⟨_,hcover⟩
 refine ⟨inferInstance, ?_⟩
 rw [Nat.card_eq_fintype_card]
 exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
   (Polynomial.natDegree_X_pow_sub_X (R:=R) hq).le)
lemma Unram.orderOf_frobeniusAt (h:Unram K p) (v:FinEmb K p):
   orderOf (frobeniusAt v)=padF K p:=by
 let:=Ideal.Quotient.field (padCenter v)
 apply le_antisymm
 · apply orderOf_le_of_pow_eq_one padF_pos
   apply (unram_iff_inertia v).mp h
   apply (mem_padInertia ..).mp
   intro x
   change _ ∈ padCenter v
   rw [← Ideal.Quotient.eq,pad_frob_iter, ← padCenter_card v]
   let:=Fintype.ofFinite (𝓞 K ⧸ padCenter v)
   rw [Nat.card_eq_fintype_card]
   exact FiniteField.pow_card _
 · rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, ← padCenter_card v]
   refine (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt (orderOf_pos _).ne') ?_).2
   intro x
   obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective x
   rw [← pad_frob_iter,pow_orderOf_eq_one,one_smul]
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Place.Lattice
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter Real
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace AdFrame
def lat (a:Divisor K):Submodule ℤ K:= {
 carrier:= {x | ∀ v:FinPlace K,v.av x ≤ exp (a (.fin v))}
 zero_mem':=fun v=>by rw [map_zero];positivity,add_mem' hx hy v:=(v.ultra ..).trans (max_le (hx v) (hy v))
 smul_mem' z x hx v:=by
   rw [zsmul_eq_mul,map_mul]
   exact (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)).trans (hx v) }
lemma mem_zero {x:K}:x ∈ lat 0 ↔ IsIntegral ℤ x:=by
 constructor
 · intro hx
   exact integral_of_fin fun p v=>by simpa [FinPlace.av] using hx ⟨p,v⟩
 · intro hx v
   have h: ‖v.2 x‖ ≤ 1:=finEmb_norm_le_one v.2 ⟨x,hx⟩
   simpa [FinPlace.av] using h
omit [NumberField K] in
lemma mul_mem_lat {a b:Divisor K} {x y:K} (hx:x ∈ lat a) (hy:y ∈ lat b):
   x * y ∈ lat (a + b):=by
 intro v
 rw [map_mul,Divisor.add_apply,exp_add]
 exact mul_le_mul (hx v) (hy v) (v.av.nonneg _) (exp_pos _).le
def zeroEquiv:lat (0:Divisor K) ≃ₗ[ℤ] 𝓞 K where
 toFun x:=⟨_,mem_zero.mp x.prop⟩
 invFun x:=⟨_,mem_zero.mpr x.prop⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 left_inv _:=rfl
 right_inv _:=rfl
omit [NumberField K] in
lemma av_eq_of_lt {v:FinPlace K} {x y:K} (h:v.av (x - y) < v.av y):
   v.av x=v.av y:=by
 apply le_antisymm
 · exact (sub_add_cancel x y) ▸ (v.ultra ..).trans (max_le h.le le_rfl)
 · have t:=v.ultra (y - x) x
   rw [sub_add_cancel, ← neg_sub x y,AbsoluteValue.map_neg] at t
   exact (le_max_iff.mp t).resolve_left h.not_ge
lemma realizes (a:Divisor K) (p:Nat.Primes):
   ∃ x ∈ lat a,x ≠ 0 ∧ ∀ v:FinEmb K p, ‖v x‖ =exp (a (.fin ⟨p,v⟩)):=by
 classical
 obtain ⟨s,hs⟩:=out_finset ((cofinite_finPlace _).mp ((cofinite_place _).mp a.cofinite))
 let r (v:FinPlace K):=exp (a (.fin v))
 let b (v:FinPlace K):=Classical.epsilon fun x=>v.av x=r v
 obtain ⟨x,hx,hx'⟩:=weak_finite (insert p s) b (by
   intro v w _ _ h;unfold b r;rw [h,a.consistent h]) r (fun _=>exp_pos _)
 have he (v:FinPlace K) (hv:v.1 ∈ insert p s):v.av x=r v:=by
   have hb:v.av (b v)=r v:=Classical.epsilon_spec (a.realized v)
   exact (av_eq_of_lt ((hx v hv).trans_eq hb.symm)).trans hb
 refine ⟨x,fun v=>?_,?_,fun v=>he ⟨p,v⟩ (by simp)⟩
 · by_cases hv:v.1 ∈ insert p s
   · exact (he v hv).le
   · have:a (.fin v)=0:=hs _ (fun h=>hv (Finset.mem_insert_of_mem h)) _
     rw [this,exp_zero]
     exact hx' v hv
 · rintro rfl
   obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
   exact (exp_pos _).ne ((map_zero _).symm.trans (he ⟨p,v⟩ (by simp)))
lemma inject (a b:Divisor K):
   ∃ f:lat a →ₗ[ℤ] lat b,Function.Injective f:=by
 obtain ⟨x,hx,hne,_⟩:=realizes (b - a) ⟨2,Nat.prime_two⟩
 let f:lat a →ₗ[ℤ] K:=(LinearMap.mulLeft ℤ x).comp (lat a).subtype
 refine ⟨f.codRestrict _ (fun y=>?_),fun _ _ h=>
   Subtype.ext (mul_left_cancel₀ hne (congrArg Subtype.val h))⟩
 change x * ↑y ∈ lat b
 simpa using mul_mem_lat hx y.prop
abbrev Chart (a:Divisor K):=Basis (Arch K) ℤ (lat a)
lemma card_arch:Fintype.card (Arch K)=finrank ℚ K:=Embeddings.card ..
lemma chart_exists (a:Divisor K):Nonempty (Chart a):=by
 obtain ⟨f,hf⟩:=inject a 0
 obtain ⟨g,hg⟩:=inject 0 a
 have:Module.Finite ℤ (lat (0:Divisor K)):=
   Module.Finite.of_injective zeroEquiv.toLinearMap zeroEquiv.injective
 have:=Module.Finite.of_injective _ hf
 have e:=le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
   (LinearMap.finrank_le_finrank_of_injective hg)
 rw [zeroEquiv.finrank_eq,RingOfIntegers.rank] at e
 let b:=Free.chooseBasis ℤ (lat a)
 exact ⟨b.reindex (Fintype.equivOfCardEq (by rw [card_arch, ← finrank_eq_card_basis b,e]))⟩
def Polar (a:Divisor K) (y:K):Prop:=
 ∀ x:lat a,∃ z:ℤ,Algebra.traceForm ℚ K x y=z
lemma polar_vector {a:Divisor K} (b:Chart a) (v:Arch K → ℤ):
   ∃ y,Polar a y ∧ ∀ i,Algebra.traceForm ℚ K (b i) y=v i:=by
 classical
 have h:LinearIndependent ℚ (fun i=>(b i:K)):=
   (LinearIndependent.iff_fractionRing ℤ ℚ).mp
     (b.linearIndependent.map' (lat a).subtype (by simp))
 let c:=basisOfLinearIndependentOfCardEqFinrank h card_arch
 have hc (i):c i=b i:=by simp [c,basisOfLinearIndependentOfCardEqFinrank]
 let y:= ∑ j,(v j:ℚ) • c.traceDual j
 have e (i):Algebra.traceForm ℚ K (b i) y=v i:=by
   rw [← hc]
   simp only [y,map_sum,map_smul,Algebra.traceForm_apply,Basis.trace_mul_traceDual]
   simp
 refine ⟨y,fun x=>⟨∑ i,b.repr x i * v i, ?_⟩,e⟩
 let f:=(((Algebra.traceForm ℚ K).flip y).restrictScalars ℤ).comp (lat a).subtype
 change f x=_
 conv=>lhs;rw [← b.sum_repr x,map_sum]
 have ef (i):f (b i)=v i:=e i
 simp only [map_smul,ef,zsmul_eq_mul,Int.cast_sum,Int.cast_mul]
def Healthy (a:Divisor K) (x:K):Prop:=
 ∀ p:Nat.Primes, - (finrank ℚ K:ℝ) * diffLog K p ≤
   ∑ v:FinEmb K p,(a - Divisor.prin x) (.fin ⟨p,v⟩)
lemma healthy_of_mem {a:Divisor K} {x:K} (hx:x ≠ 0) (h:x ∈ lat a):Healthy a x:=by
 intro p
 calc
   _ ≤ 0:=mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (deg_cast_pos K).le) (diffLog_nonneg ..)
   _ ≤ _:=Finset.sum_nonneg fun v _=>sub_nonneg.mpr
     ((log_le_iff_le_exp ((Place.fin _).abs.pos hx)).mpr (h ⟨p,v⟩))
lemma healthy_of_polar {a:Divisor K} {y:K} (hy:y ≠ 0) (h:Polar a y):
   Healthy (-a) y:=by
 intro p
 obtain ⟨x,hx,hne,he⟩:=realizes a p
 have hd:PadTrace.IsDual p (x * y):=by
   intro t
   have hm:t * x ∈ lat a:=by simpa using mul_mem_lat (x:=(t:K)) (mem_zero.mpr t.prop) hx
   obtain ⟨z,hz⟩:=h ⟨_,hm⟩
   change Algebra.trace ℚ K (t * x * y)=z at hz
   rw [← mul_assoc,hz,Rat.cast_intCast]
   exact cp_norm_int_le_one ..
 have hdet:=PadTrace.dual_norm hd
 have h₁:0 < ‖(discr K:Cp p)‖:=norm_pos_iff.mpr (by exact_mod_cast discr_ne_zero K)
 have h₂:0 < ‖(Algebra.norm ℚ (x*y):Cp p)‖:=norm_pos_iff.mpr (Rat.cast_ne_zero.mpr
   (Algebra.norm_ne_zero_iff.mpr (mul_ne_zero hne hy)))
 have hlog:=log_nonpos (mul_pos h₁ h₂).le hdet
 rw [log_mul h₁.ne' h₂.ne'] at hlog
 rw [neg_mul,diffLog,mul_div_cancel₀ _ (deg_cast_pos K).ne',neg_neg]
 apply le_trans (le_neg_iff_add_nonpos_right.mpr hlog)
 rw [← sum_log_norm_embeddings, ← Finset.sum_neg_distrib]
 refine (Finset.sum_congr rfl (fun v _=>?_)).le
 rw [map_mul,norm_mul,he,log_mul (exp_pos _).ne'
     (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy)),log_exp]
 rw [Divisor.sub_apply,Divisor.neg_apply,Divisor.prin_apply,Place.fin_abs]
 ring
lemma arch_min {a:Divisor K} {x:K} (hx:x ≠ 0) (h:Healthy a x):
   ∃ σ:Arch K,exp (-a.deg - rdLog K) ≤ exp (-a (.arch σ)) * ‖σ x‖:=by
 let d:=a - Divisor.prin x
 obtain ⟨s,hs⟩:=out_finset ((cofinite_unram K).and
   ((cofinite_finPlace _).mp ((cofinite_place _).mp d.cofinite)))
 have hsum:=Finset.sum_le_sum (s:=s) fun p _=>h p
 rw [← Finset.mul_sum, ← rdLog_sum s (fun p hp=>(hs p hp).1)] at hsum
 have hdeg:=psum_finite (f:=d.val) s (fun p hp=>(hs p hp).2)
 unfold d at hdeg
 rw [← Divisor.deg_def,Divisor.deg_sub,Divisor.deg_prin,sub_zero,
   eq_div_iff (deg_cast_pos K).ne'] at hdeg
 have hav: ∑ σ,d (.arch σ) ≤ ∑ _σ:Arch K,(a.deg + rdLog K):=by
   rw [Finset.sum_const,Finset.card_univ,card_arch,nsmul_eq_mul]
   unfold d;linarith
 obtain ⟨σ,_,hσ⟩:=Finset.exists_le_of_sum_le Finset.univ_nonempty hav
 rw [show d=a - Divisor.prin x from rfl,Divisor.sub_apply,Divisor.prin_apply,Place.arch_abs] at hσ
 use σ
 rw [← exp_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)), ← exp_add,exp_le_exp]
 linarith
end AdFrame
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Place.Wild
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace PadTrace
def stable (v:FinEmb K p):Subgroup Gal(K/ℚ) where
 carrier:= {σ | ∀ x, ‖v (σ x)‖ = ‖v x‖}
 one_mem':=fun _=>rfl
 mul_mem' {σ τ} h g:=fun x=>(h (τ x)).trans (g x)
 inv_mem' {σ} h x:=by simpa using (h (σ⁻¹ x)).symm
lemma mem_stable (v:FinEmb K p) (σ:Gal(K/ℚ)):
   σ ∈ stable v ↔ padAV (v.comp σ)=padAV v:=
 by rw [DFunLike.ext_iff];rfl
variable [IsGalois ℚ K]
lemma stable_target {y:K} (hy:IsDual p y) (hne:y ≠ 0) (v:FinEmb K p) (z:ℚ)
   (hz: ‖(z:Cp p)‖ ≤ ‖v y‖):
   ‖(finrank ℚ K:Cp p) * z‖ ≤ 1:=by
 classical
 have hp (w:FinEmb K p):0 < ‖w y‖:=norm_pos_iff.mpr ((map_ne_zero w).mpr hne)
 let x:=(z:K) / y
 have hx: ‖v x‖ ≤ 1:=by
   rwa [show v x=z / v y by simp [x],norm_div,div_le_one (hp v)]
 obtain ⟨t,h,h'⟩:=weak_single v x hx (fun w=>1 / ‖w y‖) (fun w=>one_div_pos.mpr (hp w))
 let f (σ:Gal(K/ℚ)):Cp p:=if σ ∈ stable v then z else 0
 have hb (σ:Gal(K/ℚ)):f σ - v (σ (t * y)) ∈ cpInt p:=by
   let w:FinEmb K p:=v.comp σ
   change ‖f σ - w (t * y)‖ ≤ 1
   rw [norm_sub_rev,map_mul]
   unfold f
   split
   · rename_i hσ
     have e:w x * w y=z:=by rw [← map_mul,div_mul_cancel₀ _ hne,map_ratCast]
     rw [← e, ← sub_mul,norm_mul, ← le_div_iff₀ (hp w)]
     exact (h w ((mem_stable ..).mp hσ)).le
   · rename_i hσ
     rw [sub_zero,norm_mul, ← le_div_iff₀ (hp w)]
     exact (h' w (mt (mem_stable ..).mpr hσ)).le
 have hsum:(∑ σ,f σ) ∈ cpInt p:=by
   have ha:(∑ σ:Gal(K/ℚ),v (σ (t * y))) ∈ cpInt p:=by
     rw [← map_sum, ← trace_eq_sum_automorphisms,eq_ratCast,map_ratCast]
     exact hy t
   rw [← sub_add_cancel (∑ σ,f σ) (∑ σ:Gal(K/ℚ),v (σ (t * y))), ← Finset.sum_sub_distrib]
   exact add_mem (sum_mem fun _ _=>hb _) ha
 have e:(∑ σ,f σ)=Nat.card (stable v) * z:=by
   simp only [f, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
   rw [Nat.card_eq_fintype_card]
   congr 2
   exact (Fintype.card_subtype _).symm
 obtain ⟨n,hn⟩:=(stable v).card_subgroup_dvd_card
 rw [← IsGalois.card_aut_eq_finrank,hn,mul_comm _ n,Nat.cast_mul,mul_assoc, ← e]
 exact mul_mem (natCast_mem (cpInt p) _) hsum
lemma dual_bound {y:K} (hy:IsDual p y) (v:FinEmb K p):
   ‖v (((p.val:ℚ) * finrank ℚ K) • y)‖ ≤ 1:=by
 have hd:(finrank ℚ K:Cp p) ≠ 0:=by exact_mod_cast (finrank_pos (R:=ℚ) (M:=K)).ne'
 have hp:(p.val:Cp p) ≠ 0:=by exact_mod_cast p.prop.ne_zero
 by_cases hn:y=0
 · simp [hn]
 rw [Rat.smul_def,map_mul,map_ratCast,norm_mul]
 by_contra! h
 have e:=stable_target hy hn v (((p.val:ℚ) * finrank ℚ K)⁻¹) (by
   rw [Rat.cast_inv,norm_inv,inv_eq_one_div,div_le_iff₀' (by push_cast;exact norm_pos_iff.mpr (mul_ne_zero hp hd))]
   exact h.le)
 push_cast at e
 rw [mul_inv_rev, ← mul_assoc,mul_inv_cancel₀ hd,one_mul,norm_inv,
   inv_le_one₀ (norm_pos_iff.mpr hp)] at e
 exact (cp_p_lt p).not_ge e
open Real
lemma diff_bound:
   diffLog K p ≤ log p.val - log ‖(finrank ℚ K:Cp p)‖:=by
 have hd:0 < (finrank ℚ K:ℝ):=by exact_mod_cast finrank_pos
 have h:=discr_lb (K:=K) p ((p.val:ℚ) * finrank ℚ K) (fun _=>dual_bound)
 push_cast at h
 rw [norm_mul,cp_norm_p] at h
 have hp:0 < (p.val:ℝ)⁻¹:=inv_pos.mpr (by exact_mod_cast p.prop.pos)
 have hd' :0 < ‖(finrank ℚ K:Cp p)‖:=norm_pos_iff.mpr (by exact_mod_cast hd.ne')
 have h:=log_le_log (pow_pos (mul_pos hp hd') _) h
 rw [log_pow,log_mul hp.ne' hd'.ne',log_inv] at h
 rw [diffLog,div_le_iff₀ hd]
 linarith
lemma nat_log_sum {n:ℕ} (hn:n ≠ 0) (s:Finset Nat.Primes):
   - (∑ p ∈ s,log ‖(n:Cp p)‖) ≤ log n:=by
 classical
 obtain ⟨t,ht⟩:=out_finset (cofinite_nat_unit hn)
 have h:=rat_product_formula n
 push_cast at h
 rw [abs_of_nonneg (by positivity),finsum_eq_sum_of_support_subset _ (s:=s ∪ t)] at h
 · rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
   apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
   intro p _ _
   apply neg_nonneg.mpr;exact log_nonpos (norm_nonneg _) (natCast_mem (cpInt p) n)
 · intro p hp
   exact Finset.mem_union_right _ (by_contra fun hn=>hp (by beta_reduce;rw [ht p hn,log_one]))
lemma rd_bound (s:Finset Nat.Primes) (hs:∀ p,p ∉ s → Unram K p):
   rdLog K ≤ log (finrank ℚ K) + ∑ p ∈ s,log p.val:=by
 rw [rdLog_sum s hs]
 apply le_trans (Finset.sum_le_sum fun p _=>diff_bound (p:=p) (K:=K))
 rw [Finset.sum_sub_distrib,sub_eq_add_neg,add_comm]
 exact add_le_add (nat_log_sum finrank_pos.ne' s) le_rfl
end PadTrace
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Place.Frame
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter Real
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
namespace AdFrame
open Frames Matrix Classical
variable {a:Divisor K}
def coord (a:Divisor K) (σ:Arch K):K →+ ℝ where
 toFun x:=exp (-a (.arch σ)) * hart σ x
 map_zero':=by simp
 map_add' _ _:=by simp [mul_add]
omit [NumberField K] in
lemma coord_def (a:Divisor K) (σ:Arch K) (x:K):
   coord a σ x=exp (-a (.arch σ)) * hart σ x:=rfl
def mat (b:Chart a):Matrix (Arch K) (Arch K) ℝ:= .of fun σ i=>coord a σ (b i)
lemma mat_vec (b:Chart a) (v:Arch K → ℤ):
   mat b *ᵥ zv v=fun σ=>coord a σ (b.equivFun.symm v):=by
 ext σ
 simp [mulVec,dotProduct,mat,zv,Basis.equivFun_symm_apply,mul_comm]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [← zsmul_eq_mul, ← zsmul_eq_mul,map_zsmul]
omit [NumberField K] in
lemma arch_abs_star (σ:Arch K):
   (Place.arch (star σ)).abs=(Place.arch σ).abs:=by ext;simp
omit [NumberField K] in
lemma star_apply (a:Divisor K) (σ:Arch K):a (.arch (star σ))=a (.arch σ):=
 a.consistent (arch_abs_star _)
lemma coord_pair (a:Divisor K) (x y:K):
   ∑ σ,coord a σ x * coord (-a) (star σ) y=(Algebra.traceForm ℚ K x y:ℝ):=by
 rw [Algebra.traceForm_apply, ← hart_pairing]
 refine Finset.sum_congr rfl fun σ _=>?_
 rw [coord_def,coord_def,Divisor.neg_apply,neg_neg,star_apply,mul_mul_mul_comm,
   ← exp_add,neg_add_cancel,exp_zero,one_mul]
lemma mat_polar (b:Chart a) (v:Arch K → ℤ):
   ∃ y,Polar a y ∧ (mat b)ᵀ *ᵥ (fun σ=>coord (-a) (star σ) y)=zv v:=by
 obtain ⟨y,h,e⟩:=polar_vector b v
 refine ⟨y,h,funext fun i=>?_⟩
 simpa [e,mulVec,dotProduct,mat] using coord_pair a (b i) y
lemma mat_unit (b:Chart a):IsUnit (mat b):=by
 choose y _ h using fun j:Arch K=>mat_polar b (fun i=>if i=j then 1 else 0)
 rw [isUnit_iff_isUnit_det, ← det_transpose, ← isUnit_iff_isUnit_det,isUnit_iff_exists_inv]
 refine ⟨.of (fun σ j=>coord (-a) (star σ) (y j)), ?_⟩
 ext i j
 simpa [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.one_apply,Matrix.of_apply] using congrFun (h j) i
def gl (b:Chart a):GL (Arch K) ℝ:=(mat_unit b).unit
lemma change_chart (b:Chart a) (k:GL (Arch K) ℤ):
   ∃ c:Chart a,gl c=gl b * Frames.zg k:=by
 let e:=(GeneralLinearGroup.toLin k).toLinearEquiv
 let c:Chart a:=(Pi.basisFun ℤ _).map (e.trans b.equivFun.symm)
 refine ⟨c,Units.ext ?_⟩
 ext σ j
 have he:e (Pi.basisFun ℤ _ j)=fun i=>k.val i j:=by
   change k.val *ᵥ _=_
   ext;simp
 have hc:c j=b.equivFun.symm (fun i=>k.val i j):=by
   rw [← he];exact Basis.map_apply ..
 change coord a σ (c j)=_
 rw [hc]
 exact congrFun (mat_vec b _).symm σ
omit [NumberField K] in
lemma norm_scaled (a:Divisor K) (σ:Arch K) (x:K) (B:ℝ)
   (h: |coord a σ x| ≤ B) (h' : |coord a (star σ) x| ≤ B):
   exp (-a (.arch σ)) * ‖σ x‖ ≤ B:=by
 rw [coord_def,abs_mul,abs_of_pos (exp_pos _)] at h h'
 rw [star_apply] at h'
 rw [← le_div_iff₀' (exp_pos _)] at h h' ⊢
 exact norm_le_hart h h'
lemma dot_lower {x:K} (hx:x ≠ 0) (h:Healthy a x) (w:Arch K → ℝ)
   (hw:∀ σ,∃ i,coord a σ x=w i):
   exp (-a.deg - rdLog K) ^ 2 ≤ w ⬝ᵥ w:=by
 obtain ⟨σ,hσ⟩:=arch_min hx h
 have hb (τ:Arch K): |coord a τ x| ≤ ‖w‖:=by
   obtain ⟨i,hi⟩:=hw τ
   rw [hi]
   exact norm_le_pi_norm w i
 apply le_trans _ (sup_sq_le_dot w)
 exact pow_le_pow_left₀ (exp_pos _).le (hσ.trans (norm_scaled a σ x _ (hb _) (hb _))) _
lemma primal (b:Chart a):
   exp (-a.deg - rdLog K) ^ 2 ≤ minSq (gram (gl b)):=by
 apply le_minSq
 intro v hv
 rw [eval_gram,show (gl b).val=mat b from rfl,mat_vec]
 let x:=b.equivFun.symm v
 have hx:(x:K) ≠ 0:=fun h=>(map_ne_zero_iff _ b.equivFun.symm.injective |>.mpr hv)
   (Subtype.ext h)
 exact dot_lower hx (healthy_of_mem hx x.prop) _ fun σ=>⟨σ,rfl⟩
lemma dual (b:Chart a):
   exp (a.deg - rdLog K) ^ 2 ≤ minSq (gram (star (gl b)⁻¹)):=by
 apply le_minSq
 intro v hv
 obtain ⟨y,hy,e⟩:=mat_polar b v
 have hn:y ≠ 0:=by
   rintro rfl
   apply hv
   apply zv_injective
   rw [← e];ext;simp [mulVec,dotProduct]
 have hinv:(star (gl b)⁻¹).val * (mat b)ᵀ=1:=by
   change star ((gl b)⁻¹).val * ((gl b).val)ᵀ=_
   simp [star_eq_conjTranspose, ← transpose_mul]
 rw [eval_gram, ← e,mulVec_mulVec,hinv,one_mulVec,
   show a.deg= -(-a).deg by simp]
 exact dot_lower hn (healthy_of_polar hn hy) _ fun σ=>⟨star σ,by simp⟩
open scoped Matrix.Norms.Frobenius
lemma factor_bound (n:ℕ) (hn:0 < n):
   basisFactor n ≤ exp (20 * (1 + log n)^2):=by
 have hp:0 < (n:ℝ):=by exact_mod_cast hn
 have hl:=Divisor.log_nat_nonneg n
 have hc:(Nat.clog 2 n:ℝ) ≤ 2 * (1 + log n):=by
   cases e:Nat.clog 2 n with
   | zero=>simp only [Nat.cast_zero];linarith
   | succ k=>
     have hk:(2:ℝ)^k ≤ n:=by exact_mod_cast
       (Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)).le
     have h:=log_le_log (by positivity) hk
     rw [log_pow] at h
     rw [Nat.cast_succ]
     linarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2))
       (Nat.cast_nonneg (α:=ℝ) k)]
 unfold basisFactor
 rw [← log_le_iff_le_exp (by positivity),log_pow,log_mul (by positivity) (by positivity),
   log_pow]
 calc
   _ ≤ (2 * (1 + log n)) * (10 * (1 + log n)):=by
     apply mul_le_mul hc
     · norm_num;linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8)]
     · have:0 ≤ log 8:=log_nonneg (by norm_num)
       positivity
     · positivity
   _=_:=by ring
def flatCost (K:Type*) [Field K] [NumberField K]:=
 10 * (1 + log (finrank ℚ K))^2 + rdLog K
lemma entry_bound (g:Matrix (Arch K) (Arch K) ℝ) (r:ℝ)
   (h:exp (r - rdLog K)^2 * ‖g‖^2 ≤ basisFactor (Fintype.card (Arch K)))
   (i j:Arch K): |g i j| ≤ exp (flatCost K - r):=by
 have e:(g i j)^2 ≤ ‖g‖^2:=by
   rw [SPD.frob_sq]
   exact le_trans (Finset.single_le_sum (f:=fun j=>(g i j)^2) (fun _ _=>sq_nonneg _)
     (Finset.mem_univ j)) (Finset.single_le_sum (f:=fun i=>∑ j,g i j ^ 2)
        (fun _ _=>by positivity) (Finset.mem_univ i))
 apply le_of_sq_le_sq _ (exp_pos _).le
 rw [sq_abs]
 apply e.trans
 apply le_of_mul_le_mul_left _ (sq_pos_of_pos (exp_pos (r - rdLog K)))
 refine h.trans ?_
 rw [card_arch, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
 apply (factor_bound _ finrank_pos).trans
 apply le_of_eq;congr 1;unfold flatCost;push_cast;ring
lemma reduced (a:Divisor K):
   ∃ b:Chart a,(∀ i j, |mat b i j| ≤ exp (flatCost K - a.deg)) ∧
     ∀ i j, |(gl b)⁻¹.val i j| ≤ exp (flatCost K - -a.deg):=by
 obtain ⟨b⟩:=chart_exists a
 obtain ⟨k,h,h'⟩:=Frames.basis (gl b)
 obtain ⟨c,hc⟩:=change_chart b k
 rw [← hc] at h h'
 exact ⟨c,entry_bound (gl c).val _
     ((mul_le_mul_of_nonneg_right (dual b) (sq_nonneg _)).trans h),
   entry_bound _ _ ((mul_le_mul_of_nonneg_right (primal b) (sq_nonneg _)).trans h')⟩
end AdFrame
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Place.Split
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
open Real Topology IntermediateField
lemma exists_integral_primitive (K:Type*) [Field K] [NumberField K]:
   ∃ t:𝓞 K,(t:K) ≠ 0 ∧ ℚ⟮(t:K)⟯ = ⊤:=by
 obtain ⟨a,ha⟩:=Field.exists_primitive_element ℚ K
 by_cases h:a=0
 · exact ⟨1,by simp,top_unique (ha ▸ adjoin_simple_le_iff.mpr (h ▸ zero_mem _))⟩
 obtain ⟨n,hn,hi⟩:=integral_multiple a
 have hn' :(n:K) ≠ 0:=by exact_mod_cast hn
 refine ⟨⟨_,hi⟩,mul_ne_zero hn' h, ?_⟩
 change ℚ⟮(n:K) * a⟯ = ⊤
 apply top_unique
 rw [← ha,adjoin_simple_le_iff]
 simpa only [mul_div_cancel_left₀ a hn'] using div_mem (mem_adjoin_simple_self ℚ ((n:K)*a)) (intCast_mem _ n)
lemma center_of_large (x:𝓞 K) (h:∀ σ:Arch K,1 < ‖σ x‖):
   ∃ (p:Nat.Primes) (v:FinEmb K p), ‖v x‖ < 1:=by
 by_contra! hn
 have hz:=psum_log (x:K)
 rw [psum_finite ∅] at hz
 · rw [Finset.sum_empty,add_zero] at hz
   exact (div_pos (Finset.sum_pos (fun σ _=>log_pos (h σ)) Finset.univ_nonempty) (Nat.cast_pos.mpr (finrank_pos (R:=ℚ) (M:=K)))).ne' hz
 · intro p _ v
   simp only [Place.fin_abs,(finEmb_norm_le_one v x).antisymm (hn p v),log_one]
lemma center_outside (t:𝓞 K) (ht:(t:K) ≠ 0) (s:Finset Nat.Primes):
   ∃ (p:Nat.Primes),p ∉ s ∧ ∃ (v:FinEmb K p) (m:ℤ),cpResEmb v ((m:𝓞 K) * t)=1:=by
 have h:∀ᶠ n:ℕ in atTop,∀ σ:Arch K,2 < n * ‖σ (finRad s * t)‖:=by
   rw [eventually_all]
   intro σ
   have hp:0 < ‖σ (finRad s * t)‖:=
     norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast finRad_ne s) ht))
   exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop _)
 obtain ⟨n,hn⟩:=h.exists
 let m:=(n:ℤ) * finRad s
 obtain ⟨p,v,hv⟩:=center_of_large ((m:𝓞 K) * t - 1) (by
   intro σ
   change 1 < ‖σ ((m:K) * t - 1)‖
   rw [map_sub,map_one]
   apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
   simp only [m,Int.cast_mul,Int.cast_natCast,mul_assoc,norm_one]
   rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
   linarith [hn σ])
 have hz:cpResEmb v ((m:𝓞 K) * t - 1)=0:=(mem_padCenter ..).mpr hv
 rw [map_sub,map_one,sub_eq_zero] at hz
 refine ⟨p,fun hp=>?_,v,m,hz⟩
 have h:(p.val:ℤ) ∣ m:=dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _
 have:(m:cpRes p)=0:=CharP.intCast_eq_zero_iff _ p.val m |>.mpr h
 simp [this] at hz
lemma cofinite_prime_gt (n:ℕ):∀ᶠ p:Nat.Primes in cofinite,n < p.val:=by
 have h:∀ᶠ m in cofinite,n < m:=by simp [eventually_cofinite];exact Set.finite_Iic _
 exact Subtype.val_injective.tendsto_cofinite.eventually h
lemma exists_frob_trivial (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n:ℕ):
   ∃ p:Nat.Primes,n < p.val ∧ ∃ v:FinEmb K p,frobeniusAt v=1:=by
 obtain ⟨t,hne,ht⟩:=exists_integral_primitive K
 have h:∀ᶠ p in cofinite,∀ (σ:Gal(K/ℚ)) (v:FinEmb K p),
     cpResEmb v (σ • t)=cpResEmb v t → σ=1:=by
   rw [eventually_all]
   intro σ
   by_cases e:σ t=t
   · have h:=(Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
         (t:K) σ.toAlgHom).mp ht (1:K →ₐ[ℚ] K) e
     have:σ=1:=by ext x;exact DFunLike.congr_fun h x
     simp [this]
   · have h:=cofinite_abs_eq_one (sub_ne_zero.mpr e)
     rw [cofinite_place,cofinite_finPlace] at h
     filter_upwards [h] with p hp v he
     exfalso;apply (cpResEmb_eq _ _ _ |>.mp he).ne
     exact (map_sub v _ _) ▸ hp v
 obtain ⟨s,hs⟩:=out_finset ((cofinite_prime_gt n).and h)
 obtain ⟨p,hp,v,m,hm⟩:=center_outside t hne s
 refine ⟨p,(hs p hp).1,v,(hs p hp).2 _ v ?_⟩
 let x:=(m:𝓞 K) * t
 have he:cpResEmb v (frobeniusAt v • x - x ^ p.val)=0:=
   (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) x
 rw [map_sub,sub_eq_zero,map_pow,hm,one_pow] at he
 have em:frobeniusAt v • (m:𝓞 K)=(m:𝓞 K):=map_intCast (MulSemiringAction.toAlgHom ℤ _ (frobeniusAt v)) m
 simp only [x,smul_mul',em,map_mul,map_intCast] at he hm
 exact mul_left_cancel₀ (left_ne_zero_of_mul (hm ▸ one_ne_zero)) (he.trans hm.symm)
lemma exists_split_galois (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n:ℕ):
   ∃ p:Nat.Primes,n < p.val ∧ ∃ (v:FinEmb K p) (ρ:𝓞 K →+* ZMod p.val),
     ∀ x:𝓞 K, ‖v x - (ρ x).val‖ < 1:=by
 obtain ⟨p,hp,v,hv⟩:=exists_frob_trivial K n
 let k:=𝓞 K ⧸ padCenter v
 let:Field k:=Ideal.Quotient.field _
 let:Fintype k:=Fintype.ofFinite _
 let q:𝓞 K →+* k:=Ideal.Quotient.mk _
 have:CharP k p.val:=by
   rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast q]
   apply Ideal.Quotient.eq_zero_iff_mem.mpr
   simpa [mem_padCenter] using cp_p_lt p
 have hcard:Nat.card k=p.val:=by
   apply le_antisymm
   · refine (powFixed_bound _ p.prop.one_lt ?_).2
     intro y
     obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
     simpa [hv] using (pad_frob_iter v 1 x).symm
   · rw [padCenter_card v]
     exact Nat.le_self_pow padF_pos.ne' _
 let e:=ZMod.ringEquiv k (n:=p.val) (by simpa [Nat.card_eq_fintype_card] using hcard)
 let ρ:=e.symm.toRingHom.comp q
 refine ⟨p,hp,v,ρ,fun x=>?_⟩
 have he:q x=q (ρ x).val:=by
   apply e.symm.injective
   rw [map_natCast,map_natCast,ZMod.natCast_zmod_val]
   rfl
 generalize (ρ x).val=r at he ⊢
 have hr:((r:𝓞 K):K)=r:=map_natCast (algebraMap _ _) _
 have h:=(mem_padCenter ..).mp (Ideal.Quotient.eq.mp he)
 change ‖v (↑x - ((r:𝓞 K):K))‖ < 1 at h
 rwa [hr,map_sub,map_natCast] at h
lemma pad_exists_split (K:Type*) [Field K] [NumberField K] (n:ℕ):
   ∃ p:Nat.Primes,n < p.val ∧ ∃ (v:FinEmb K p) (ρ:𝓞 K →+* ZMod p.val),
     ∀ x:𝓞 K, ‖v x - (ρ x).val‖ < 1:=by
 let L:= ↥(normalClosure ℚ K ℂ)
 let a:K →ₐ[ℚ] L:=(normalClosure.algHomEquiv ..).symm (IsAlgClosed.lift ..)
 let b:𝓞 K →+* 𝓞 L:=(a.toRingHom.comp (algebraMap _ _)).codRestrict _ (fun x=>
   x.prop.map (a.restrictScalars ℤ))
 have:NumberField L:= { }
 have h:IsNormalClosure ℚ K L:=
   Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _=>IsAlgClosed.splits _)
 have:Normal ℚ L:=h.normal
 have:IsGalois ℚ L:=by constructor
 obtain ⟨p,hp,v,ρ,h⟩:=exists_split_galois L n
 exact ⟨p,hp,v.comp a.toRingHom,ρ.comp b,fun x=>h (b x)⟩
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Place.Uniformizer
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Filter
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
open Real
def padRadius (K:Type*) [Field K] [NumberField K] (p:Nat.Primes):ℝ:=
 exp (-log p.val / padE K p)
lemma padRadius_pos:0 < padRadius K p:=exp_pos _
variable [IsGalois ℚ K]
lemma padRadius_lt:padRadius K p < 1:=
 exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
   (neg_neg_of_pos (log_pos (by exact_mod_cast p.prop.one_lt)))
   (by exact_mod_cast (padE_pos (K:=K) (p:=p))))
lemma padRadius_pow:padRadius K p ^ padE K p= ‖(p.val:Cp p)‖:=by
 have he:(padE K p:ℝ) ≠ 0:=by exact_mod_cast (padE_pos (K:=K) (p:=p)).ne'
 rw [padRadius, ← exp_nat_mul,mul_div_cancel₀ _ he,exp_neg,exp_log,cp_norm_p]
 exact_mod_cast p.prop.pos
lemma padCenter_factor (v:FinEmb K p):
   ∃ I,Ideal.span {(p.val:𝓞 K)}=padCenter v ^ padE K p * I ∧ ¬ I ≤ padCenter v:=by
 have m:(padBase p).map (algebraMap ℤ (𝓞 K))=Ideal.span {(p.val:𝓞 K)}:=by
   simp [padBase,Ideal.map_span]
 have hn:(padBase p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥:=by rw [m];simp [p.prop.ne_zero]
 have hu: ¬ IsUnit (padCenter v):=by rw [Ideal.isUnit_iff];exact Ideal.IsPrime.ne_top inferInstance
 rw [padE,Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ),
   Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn, ← m]
 simp only [← Ideal.dvd_iff_le]
 exact (FiniteMultiplicity.of_not_isUnit hu hn).exists_eq_pow_mul_and_not_dvd
lemma le_padRadius_int (v:FinEmb K p) (x:𝓞 K) (hx:x ∈ padCenter v):
   ‖v x‖ ≤ padRadius K p:=by
 obtain ⟨I,hi,hn⟩:=padCenter_factor v
 obtain ⟨y,hy,hy'⟩:∃ y ∈ I,y ∉ padCenter v:=Set.not_subset.mp hn
 rw [mem_padCenter,not_lt] at hy'
 have hz:x ^ padE K p * y ∈ Ideal.span {(p.val:𝓞 K)}:=
   hi.symm ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
 obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp hz
 apply le_of_pow_le_pow_left₀ (padE_pos (K:=K) (p:=p)).ne' padRadius_pos.le
 rw [padRadius_pow]
 have h:=congrArg (fun t:𝓞 K=>‖v t‖) hz
 simp [norm_mul] at h
 calc
   _ ≤ _ * ‖v y‖:=le_mul_of_one_le_right (by positivity) hy'
   _ ≤ _:=h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (finEmb_norm_le_one ..))
lemma exists_uniform_int (v:FinEmb K p):
   ∃ x:𝓞 K, ‖v x‖ =padRadius K p:=by
 by_contra! hn
 have h:∀ n:ℕ,n ≠ 0 → ∀ x ∈ padCenter v ^ n, ‖v (x:𝓞 K)‖ < padRadius K p ^ n:=by
   intro n hp
   induction n,Nat.pos_of_ne_zero hp using Nat.le_induction with
   | base=>simpa only [pow_one] using fun x hx=>(le_padRadius_int v x hx).lt_of_ne (hn x)
   | succ n hp ih=>
     rw [pow_succ,pow_succ]
     intro x hx
     refine Submodule.mul_induction_on hx ?_ ?_
     · intro y hy z hz
       have:=mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega) y hy)
         (le_padRadius_int v z hz) (norm_nonneg _) padRadius_pos
       simpa [norm_mul] using this
     · intro y z h₁ h₂
       change ‖v (↑y + ↑z)‖ < _
       rw [map_add]
       exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt h₁ h₂)
 obtain ⟨I,hi,_⟩:=padCenter_factor v
 have m:(p.val:𝓞 K) ∈ padCenter v ^ padE K p:=
   (Ideal.mul_le_left (J:=I)) (by rw [← hi];exact Ideal.mem_span_singleton_self _)
 simpa [padRadius_pow] using h _ padE_pos.ne' _ m
lemma le_padRadius (v:FinEmb K p) {x:K} (hx: ‖v x‖ < 1):
   ‖v x‖ ≤ padRadius K p:=by
 obtain ⟨y,hy,_⟩:=weak_single v x hx.le (fun _=>padRadius K p) (fun _=>padRadius_pos)
 have hy' :y ∈ padCenter v:=by
   rw [mem_padCenter, ← sub_add_cancel (v y) (v x)]
   exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
     (max_lt ((hy v rfl).trans padRadius_lt) hx)
 rw [← sub_add_cancel (v x) (v y)]
 apply (IsUltrametricDist.norm_add_le_max ..).trans
 rw [norm_sub_rev]
 exact max_le (hy v rfl).le (le_padRadius_int v y hy')
lemma Unram.le_inv_p (h:Unram K p) (v:FinEmb K p) {x:K} (hx: ‖v x‖ < 1):
   ‖v x‖ ≤ (p.val:ℝ)⁻¹:=by
 rw [← cp_norm_p, ← padRadius_pow (K:=K),unram_iff_padE.mp h,pow_one]
 exact le_padRadius v hx
lemma cp_norm_eq_of_sub_lt {x y:Cp p} (h: ‖x - y‖ < ‖y‖): ‖x‖ = ‖y‖:=by
 apply le_antisymm
 · rw [← sub_add_cancel x y]
   exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
 · have h':=IsUltrametricDist.norm_add_le_max (y - x) x
   rw [sub_add_cancel,norm_sub_rev] at h'
   exact (le_max_iff.mp h').resolve_left h.not_ge
lemma exists_uniform_all (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p:Nat.Primes):
   ∃ x:𝓞 K,∀ v:FinEmb K p, ‖v x‖ =padRadius K p:=by
 let f (u:AbsoluteValue K ℝ):=Classical.epsilon fun x:𝓞 K=>u x=padRadius K p
 have hf (v:FinEmb K p): ‖v (f (padAV v))‖ =padRadius K p:=
   Classical.epsilon_spec (exists_uniform_int v)
 obtain ⟨x,hx⟩:=weak_int (fun v:FinEmb K p=>f (padAV v)) (by intros _ _ h;rw [h])
   (fun _=>finEmb_norm_le_one ..) _ (fun _=>padRadius_pos (K:=K) (p:=p))
 exact ⟨x,fun v=>(cp_norm_eq_of_sub_lt ((hx v).trans_eq (hf v).symm)).trans (hf v)⟩
end OAI.NumberTheory.RankCircuits
end
end
