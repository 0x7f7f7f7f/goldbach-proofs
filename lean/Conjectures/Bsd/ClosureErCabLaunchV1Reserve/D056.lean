import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D054
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Multiset
open scoped SumMist
def lamp (a:r.page.Pole) (y:Pt) (x:(Grid J.d)):=E.T.halo x a.val y
lemma lamp_up (a:r.page.Pole) (y:Z):
  ∃ F,E.T.Sec 1 (J.d• y+ a.u) F∧
   ∀ x:(Grid J.d), ∀ z,pr z= x.val→
    F z= r.lamp a (pr y) x* E.T.psi a.u z:=by
 refine ⟨_,(E.T.sec_psi _).div_const
  (E.T.sigma (J.d• y+ a.u)/ E.T.sigma a.u),fun x z hz=> ?_⟩
 have ne:E.T.psi a.u z≠ 0:=by
  rw [Ne,Theta.psi_eq_zero,hz,Pole.pr_u]
  exact a.avoids x
 rw [lamp,← a.pr_u,E.T.halo_eq hz,Theta.beam]
 rw [div_right_comm,div_mul_cancel₀ _ ne]
lemma lamp_shift (a:r.page.Pole) (y:Z) (g:(Grid J.d)):
  ∃ H,E.T.Sec 1 (J.d• y+ (a.shift g).u) H∧
   ∀ x:(Grid J.d),H x.val.up=
    r.lamp a (pr y) (x+g)* E.T.psi (a.shift g).u x.val.up:=by
 obtain ⟨F,s,e⟩:=r.lamp_up a y
 let w:=(a.shift g).u- a.u
 have u:a.u+ w= (a.shift g).u:=by simp [w]
 refine ⟨_,((s.translate w).div_const (phase a.u w)).adjust rfl
  (by rw [one_smul,add_assoc,u]),fun x=> ?_⟩
 rw [e (x+g) _ (by simp [w]),one_smul,mul_assoc,E.T.psi_add,u,
  ← mul_assoc,mul_div_cancel_right₀ _ (Bichar.ne_zero _ _ _)]
lemma lamp_bubbly (a:r.page.Pole) {y:Pt} (h:r.Deep y) (x:(Grid J.d)):
  r.Bubbly (r.lamp a y x):=by
 have d0:(E.rho r.w) a.val= 1:=by simpa using r.dry_add a 0
 have hx:=r.dry_add a x
 have e:=E.halo_difference _ r.slack x d0 hx h.small 1 0
 simp [fwdDiff,E.T.halo_zero x (r.dry_ne d0) (a.avoids x)] at e
 unfold Bubbly lamp
 unfold Deep at h
 exact e.trans h
lemma lamp_prod (a:r.page.Pole) {y:Pt} (h:r.Deep y) (g:(Grid J.d)):
  Mild {a,a.shift g} (fun x=> r.lamp a y (x+g)* r.lamp a (-y) x):=by
 refine ⟨?_,fun x=> ((r.lamp_bubbly a h (x+g)).mul
  (r.lamp_bubbly a h.neg x)).tight.down⟩
 obtain ⟨y,rfl⟩:=pr_surjective y
 obtain ⟨F,s,e⟩:=r.lamp_shift a y g
 obtain ⟨H,t,f⟩:=r.lamp_up a (-y)
 refine ⟨_,(s.mul t).adjust (by simp)
  (by rw [smul_neg]; simp; abel),fun x=> ?_⟩
 rw [e,f x _ (pr_up _),map_neg]
 simp
 ring
private lemma p83 {U a b:ℕ} (p:100≤U) (h:a≤b):U^a≤ U^b:=
 Nat.pow_le_pow_right (le_trans (by decide:1≤100) p) h
private lemma m83 {U:ℕ} (p:100≤U) (a:ℕ):100*U^a≤ U^(a+1):=by
 rw [pow_succ',Nat.mul_comm 100,Nat.mul_comm U]
 exact Nat.mul_le_mul_left _ p
lemma lamp_small {U n:ℕ} (s:r.Span U) (hn:n≤ U^2)
   (a:r.page.Pole) {y:Pt} (h:r.Deep y):
   (r.soft n).Fr (U^10) (r.lamp a y):=by
 have u:=s.1
 have big:=Nat.le_self_pow (by decide:2≠0) U
 have sm:100*U^2≤ U^3:=m83 u 2
 have small:(n+1)*2+6≤ U^3:=by omega
 refine (foam_collect (n:=n) (a:=a) (d:=2)
   (r.lamp_bubbly a h) (r.lamp_bubbly a h.neg)
   (by decide) (lt_of_le_of_lt (le_trans (by omega:4*((n+1)*2)≤ U^3)
    (p83 u (by decide:3≤10000))) s.2.2) ?_ ?_).inflate ((Nat.mul_le_mul hn small).trans (by rw [← pow_add]; exact p83 u (by decide)))
 · intro g
   refine At.soft (At.inflate (d:=1) ?_ (by decide))
   change Mild (1• _) _
   rw [one_smul]
   exact r.lamp_prod a h g
 · refine At.soft ?_
   change Mild (replicate 2 a) _
   have e:a.shift 0= a:=Pole.ext (by simp)
   simpa [e] using r.lamp_prod a h 0
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Deck
structure Winter where
 σ:ℂ ≃+* ℂ
 tr:ℤ
 hasse:tr^2+ 1≤ 4*(r.q.val:ℤ)
 frost:r.Frost σ
 char: ∀ P∈ J.full,
  r.Deep (tr• E.auto σ P- r.q.val• P- E.auto σ (E.auto σ P))
 kummer: ∀ i j:ℤ,
  let d:=(i^2+tr*i*j+r.q.val*j^2).toNat
  ∃ A B:Polynomial ℂ,A.natDegree≤ d∧ B.natDegree≤ d∧
   (∀ k,(r.w.v) (A.coeff k)≤ 1)∧ (∀ k,(r.w.v) (B.coeff k)≤ 1)∧
   ∀ P∈ grid J.fullN,P≠ 0→ ∀ Q,Q= i• P+ j• E.auto σ P→ Q≠ 0→
    r.p.Tight 0 (B.eval (E.T.x P))∧
     r.p.Same 16 (B.eval (E.T.x P)* E.T.x Q) (A.eval (E.T.x P))
namespace Winter
variable {r} (w:Winter r)
open scoped SumMist
abbrev b:Burst where
 q:=r.q.val
 tr:=w.tr
 hasse:=w.hasse
abbrev F:=E.auto w.σ
def vert (y:Pt):=
 w.tr• w.F y- r.q.val• y- w.F (w.F y)
def raw (α:w.b.Order):Pt →+ Pt:=
 α.re• AddMonoidHom.id Pt+ α.im• w.F.toAddMonoidHom
lemma raw_eq (α:w.b.Order) (P):
 w.raw α P= α.re• P+ α.im• w.F P:=rfl
lemma dry_eq {x} (tiny:r.Deep x) (hx:x∈ grid J.fullN):x= 0:=by
 by_contra ne
 unfold Deep at tiny
 rw [r.dry hx ne] at tiny
 exact (pow_lt_one₀ r.small.1.le r.small.2 (show 16≠ 0 by decide)).not_ge tiny
lemma char_eq {P} (hp:P∈ grid J.fullN):
  w.F (w.F P)= w.b.tr• w.F P- (w.b.q:ℤ)• P:=by
 rw [natCast_zsmul,eq_comm,←sub_eq_zero]
 apply dry_eq (w.char P (E.grid_level _ hp))
 have h:=(E.auto_grid w.σ).mpr hp
 exact (grid _).sub_mem ((grid _).sub_mem ((grid _).zsmul_mem h _)
  ((grid _).nsmul_mem hp _)) ((E.auto_grid _).mpr h)
lemma raw_mul (α β:w.b.Order) {P} (hp:P∈ grid J.fullN):
  w.raw (α*β) P= w.raw α (w.raw β P):=by
 simp only [raw_eq,map_add,map_zsmul,w.char_eq hp,QuadraticAlgebra.re_mul,
  QuadraticAlgebra.im_mul]
 module
lemma raw_grid (α:w.b.Order) {P n} (hp:P∈ grid n):
 w.raw α P∈ grid n:=by rw [mem_grid,←map_nsmul,mem_grid.mp hp,map_zero]
lemma raw_norm (α:w.b.Order) {P} (hp:P∈ grid J.fullN):
  w.raw (star α) (w.raw α P)= w.b.size α• P:=by
 rw [← w.raw_mul _ _ hp,mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
  ← w.b.size_int,raw_eq]
 simp
def level {n} (dvd:n∣ J.fullN):w.b.Order →+* Module.End ℤ (Grid n) where
 toFun α:={
  toFun t:=⟨w.raw α t,w.raw_grid α t.property⟩
  map_add' t u:=Subtype.ext (map_add (w.raw _) t.val u.val)
  map_smul' i t:=Subtype.ext (map_zsmul (w.raw _) i t.val)
 }
 map_one' :=LinearMap.ext fun t=> Subtype.ext (show w.raw 1 t= t by simp [raw_eq,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one])
 map_zero' :=LinearMap.ext fun t=> Subtype.ext (show w.raw 0 t= 0 by simp [raw_eq])
 map_mul' α β:=LinearMap.ext fun t=> Subtype.ext (w.raw_mul _ _ (grid_mono dvd t.property))
 map_add' α β:=LinearMap.ext fun t=> Subtype.ext
  (show w.raw (α+β) t= w.raw α t+ w.raw β t by simp [raw_eq,add_smul]; abel)
abbrev action:=w.level (J.d_dvd.trans J.main_dvd)
abbrev pi:=w.action w.b.gen
abbrev bar:=w.action (star w.b.gen)
lemma pi_val (t):(w.pi t).val= w.F t.val:=by
 change w.raw w.b.gen t= _
 simp [raw_eq,Burst.gen]
lemma pi_eq: ⇑w.pi= r.spin w.σ:=funext fun _=> Subtype.ext (w.pi_val _)
lemma action_apply (α:w.b.Order) (t):
  w.action α t= α.re• t+ α.im• w.pi t:=by
 apply Subtype.ext
 rw [AddSubgroup.coe_add,AddSubgroup.coe_zsmul,AddSubgroup.coe_zsmul,pi_val]
 rfl
lemma bar_apply (t):w.bar t= w.tr• t- w.pi t:=by
 unfold bar; rw [action_apply]
 simp [Burst.gen,sub_eq_add_neg]
lemma bubbly_div {a c} (h:r.p.Same 16 a c) (u:r.p.Tight 0 c):
  r.Bubbly (a/c):=by
 unfold Bubbly Fog.Same
 rw [div_sub_one u.ne]
 exact h.div u
lemma pi_bijective:Function.Bijective w.pi:=by
 apply Finite.injective_iff_bijective.mp
 intro x y h; exact Subtype.ext (w.F.injective (by rw [←pi_val,←pi_val,h]))
lemma chi_pi (x y):
  (Grid.chi J.d) (w.pi x) (w.pi y)= (Grid.chi J.d) x y^ r.q.val:=by
 have near:r.p.Same 16 (w.σ ((Grid.chi J.d) x y)) ((Grid.chi J.d) x y^ r.q.val):=
  w.frost _ (J.chi_mem (J.d_dvd.trans J.main_dvd) ..) (by simp)
 rw [E.chi_natural (w.pi_val x).symm (w.pi_val y).symm] at near
 have t:=r.p.teq.mpr (show (r.w.v) ((Grid.chi J.d) x y^ r.q.val)=1 by simp)
 have e:=r.mul_exact (bubbly_div near t).wet J.d
 rw [div_pow,Grid.chi_pow,pow_right_comm,Grid.chi_pow,one_pow,div_one,
  sub_self,map_zero,r.unitM,one_mul,eq_comm,map_eq_zero,sub_eq_zero] at e
 exact (div_eq_one_iff_eq t.ne).mp e
lemma chi_left (x y):
  (Grid.chi J.d) (w.pi x) y= (Grid.chi J.d) x (w.bar y):=by
 obtain ⟨y,rfl⟩:=w.pi_bijective.2 y
 have eq:w.bar (w.pi y)= r.q.val• y:=by
  apply Subtype.ext
  change w.raw (star w.b.gen) (w.raw w.b.gen y)= _
  rw [w.raw_norm w.b.gen (gridL y),Burst.size_gen]
  rfl
 rw [w.chi_pi,eq,Bichar.nsmul_right]
lemma dual (α:w.b.Order) (x y):
  (Grid.chi J.d) (w.action α x) y= (Grid.chi J.d) x (w.action (star α) y):=by
 have eq:w.action (star α) y= α.re• y+ α.im• w.bar y:=by
  rw [w.action_apply,w.bar_apply]
  simp
  module
 rw [eq,w.action_apply,Bichar.add_left,Bichar.zsmul_left,Bichar.zsmul_left,w.chi_left,
  Bichar.add_right,Bichar.zsmul_right,Bichar.zsmul_right]
end Winter
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ}
variable {na:Bool} {k:ℝ} (p:QPrice S v na k)
open scoped Classical
lemma finite_cross (X Y R R' :Type) [Fintype X] [Fintype Y] [Fintype R] [Fintype R']
   (f:Cut v X Y R) (g:Cut v X Y R')
   (he:f.eval+ g.eval∘ flipY= tmul (wire X K) (wire Y K))
   (x y z w a b c d:S) {N t u r s:ℝ} (hN:0< N)
   (ht:0< t) (hu:0< u) (hr:0< r) (hs:0< s)
   (hX:t= vol X/ N) (hY:u= vol Y/ N)
   (hR:r= vol R/ N) (hR' :s= vol R'/ N):
   p.dist x y* t+ p.dist z w* u≤
    max (charge p.dist x y z w a b t u r)
     (charge p.dist x y w z c d t u s)+ p.width {x,y,z,w}* log 2/ N:=by
 subst t u r s
 have aux {A:Type} (h:0< vol A/ N):Nonempty A:=by
   by_contra! he
   simp [vol] at h
 have:=aux ht
 have:=aux hu
 have:=aux hr
 have:=aux hs
 have h:=le_trans
   (p.val_add_le (s:={x,y,z,w}) (by simp) ?_ f.eval (g.eval∘ flipY))
   (add_le_add_left (max_le_max (estimate p f x y z w a b) (estimate_flip p g x y z w c d)) _)
 rw [he,p.val_tmul,p.val_wire,p.val_wire, ← WithBot.coe_max] at h
 · rw [← WithBot.coe_add, ← WithBot.coe_add,WithBot.coe_le_coe] at h
   simpa only [charge,div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
    max_div_div_right hN.le] using div_le_div_of_nonneg_right h hN.le
 · refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
   all_goals refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
   all_goals exact (Layout.supp_atom ..).trans (by simp)
theorem crossing (int: ∀ n:ℤ,v n≤ 1)
   (x y z w:S) (t u δ:ℝ) (ht:0< t) (hu:0< u)
   (hl: -(t^2+ u^2)< δ) (hr:δ< t^2+ u^2)
   (a b c d:S):
   t* p.dist x y+ u* p.dist z w≤
     max (charge p.dist x y z w a b t u √(t^2+u^2+δ))
       (charge p.dist x y w z c d t u √(t^2+u^2-δ)):=by
 obtain ⟨H,E,s,_,hx,hy,hp,hm⟩:=exists_scaled_dimensions t u δ ht hu hl hr
 have hN:=tendsto_natCast_atTop_atTop (R:=ℝ) |>.const_mul_atTop
   (log_pos (by norm_num:(1:ℝ)<2))
 rw [mul_comm t,mul_comm u, ← add_zero (max _ _)]
 unfold charge
 apply le_of_tendsto_of_tendsto ((hx.const_mul _).add (hy.const_mul _))
   (((((hx.mul_const _).add (hy.mul_const _)).add (hp.mul_const _)).max
     (((hx.mul_const _).add (hy.mul_const _)).add (hm.mul_const _))).add
      (tendsto_const_nhds.div_atTop (a:=p.width {x,y,z,w}* log 2) hN))
 filter_upwards [hx.eventually_const_lt ht,hy.eventually_const_lt hu,
   hp.eventually_const_lt (sqrt_pos.mpr (by linarith only [hl])),
   hm.eventually_const_lt (sqrt_pos.mpr (by linarith only [hr])),
   hN.eventually (eventually_gt_atTop 0)] with n hx hy hp hm hn
 obtain ⟨B,hB⟩:=pairing_left_inverse (H n)
 have h:=coefficientIdentity_of_truncated
   (truncatedIdentity_of_laurent laurentCrossingIdentity)
 obtain ⟨F,hF⟩:=exists_integral_factors h
   (fun i j hij=> by simp [pairing,stateMinor,Ne.symm hij]) (H n) (E n) (s n) B hB
 refine finite_cross p _ _ _ _
   ⟨fun i a k=> F.plusLeft i a k,fun j b k=> F.plusRight j b k,
     fun _ _ _=> int _,fun _ _ _=> int _⟩
   ⟨fun i a k=> F.minusLeft i a k,fun j b k=> F.minusRight j b k,
     fun _ _ _=> int _,fun _ _ _=> int _⟩ ?_
   x y z w a b c d hn hx hy hp hm ?_ ?_ ?_ ?_
 · funext ⟨⟨i,j⟩,r,s⟩
   by_cases he:r= s<;> by_cases he' :i= j<;>
     simpa [wire,Cut.eval,flipY,Factors.entry,he,he'] using
      congrArg (Int.cast:ℤ→ K) (hF i j r s)
 all_goals rw [logb,div_div,vol,Nat.card_eq_fintype_card]
 · rw [Fintype.card_coe]
 · rw [card_channel,Fintype.card_coe]
 · rw [card_channel,Fintype.card_coe]
end OAI.NumberTheory.RankCircuits.Geo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Analytic Filter
theorem debit (K:Type) [Field K] [NumberField K] {ε:ℝ} (p:0< ε):
  ∀ᶠ w in atTop,4* HR.rad K/ exp w≤ ε:=by
 filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (4*HR.rad K/ε))]
  with w h using (div_le_iff₀ (exp_pos w)).2 (by rw [mul_comm ε]; exact (div_le_iff₀ p).1 h)
theorem broad (K:Type) [Field K] [NumberField K]:
  ∀ᶠ w in atTop,4* HR.rad K≤ exp w:=
 tendsto_exp_atTop.eventually (eventually_ge_atTop _)
theorem eventually_small (T:ℝ) {ε:ℝ} (p:0< ε):
  ∀ᶠ w in atTop,T* exp (-w)≤ ε:=by
 filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (T/ε))]
  with w h using (by rw [exp_neg, ← div_eq_mul_inv]; exact (div_le_iff₀ (exp_pos w)).2 (by rw [mul_comm]; exact (div_le_iff₀ p).1 h))
namespace Wing
variable (P)
theorem floor [IsGalois ℚ K] [Destruction P]
  (ι:K →+* F) (m:ℕ) {ε:ℝ} (p:0< ε):
  ∀ᶠ w in atTop, ∀ t:Wing,t.m= m→ ∀ x:Batch P K,
   t.Fly ι w x→ -ε≤ t.deficit w x:=by
 obtain ⟨T,_,c⟩:=Destruction.caps (P:=P) ι m
 filter_upwards [eventually_small T p] with w h t rfl x f
 have e:=c.cube x _ t.high_ratio f.tagged w f.cube
 rw [high_ell] at e
 unfold deficit fuel Wing.e
 have d:0< ((Module.finrank ℚ K:ℕ):ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 have l:1≤ (t.L:ℝ):=by exact_mod_cast (show 1≤ t.L from t.scale.pos.trans_le t.scale.lower)
 have pl:0< (t.L:ℝ):=zero_lt_one.trans_le l
 field_simp
 linarith only [e,mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_right p.le l)) d.le]
variable [Laws P]
theorem bounds [IsGalois ℚ K] [Destruction P] [Harvest P] (ι:K →+* F) (m:ℕ):
  ∀ᶠ w in atTop, ∀ t:Wing,t.m= m→ ∀ l∈ t.lot P ι w,
   0≤ l.x∧ -1≤ l.d:=by
 filter_upwards [Wing.floor P ι m (by norm_num:(0:ℝ)< 1)] with w h t eq l hl
 obtain ⟨x,f,rfl⟩:=hl
 exact ⟨f.nonneg,h t eq x f⟩
theorem zero (ι:K →+* F) (t:Wing) (w:ℝ):
  ∃ h∈ t.lot P ι w,h.x≤ 0∧ h.d≤ w/ t.L:=by
 obtain ⟨d,e,h⟩:=Grading.fresh (P:=P) Unit
 let x:Batch.On P K Unit:=
  ⟨_,d,fun _ _=> 0,fun _ _ _=> Subsingleton.elim ..⟩
 have c:Cubic w x.signal:=by
  intro a i σ
  change |har σ 0| ≤ _
  simp; positivity
 refine ⟨_,⟨x.batch,⟨fun _=> PowerTag.const _ 0,c⟩,rfl⟩,?_⟩
 change t.cost _≤ 0∧ t.deficit w _≤ _
 change x.desk.e= _ at e
 change x.desk.ht= _ at h
 rw [cost,deficit,←t.energy,←t.height,e,h]
 simpa using (t.fuel_bounds (K:=K) w).2
end Wing
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable [Fintype N] [Nonempty N] [Laws P] [IsGalois ℚ K] [Spectrum.WAPI]
variable {ι:K →+* F} {b:Band} {m:ℕ}
theorem stain (p:Batch.On P K N) {x:Batch.On P K N}
   (h:Mark ι b m x.desk x.signal):
   ∃ y:Batch.On P K N,
    Mark ι b m y.desk y.signal∧
    p.desk.Carries p.signal y.desk y.signal∧
    (∀ c, ∃ a,y.signal c= p.signal a)∧
    y.desk.e= x.desk.e+ p.desk.e- combine x.desk x.signal p.desk p.signal∧
    y.desk.ht≤ x.desk.ht+ p.desk.ht:=by
 let z:=x.desk.pair p.desk
 let u:=join x.signal p.signal
 let r:=z.reveal u
 have left:=(Holds.fst x.desk p.desk).comp r.holds
 have right:=(Holds.snd x.desk p.desk).comp r.holds
 let v:x.α× p.α→ N→ 𝓞 K:=p.signal∘ Prod.snd
 have det:r.k.H v= r.k.e:=by
   apply H_determine _ _ r.kernel.vanish
   rintro ⟨a,b⟩ ⟨c,d⟩ h h'
   have e:b= d:=p.inj h
   subst d
   exact Prod.ext (x.inj (add_right_cancel h')) rfl
 have tag:Mark ι b m r.k v:=by
   have eq:v= u- x.signal∘ Prod.fst:=by
    funext ⟨a,b⟩
    simp [v,u,join]
   rw [eq]
   exact (Mark.blank r.kernel.vanish).sub (h.holds left)
 obtain ⟨y,o,c,q⟩:=r.k.image_batch v
 refine ⟨y,o.tagged tag,(right.signal p.signal).trans c,?_,?_,?_⟩
 · intro a; obtain ⟨b,h⟩:=q a
   exact ⟨_,h⟩
 · rw [←lanes_e,o.e,mul_div_cancel₀ _ (lane_pos N).ne',det,r.kernel.e,
    ←Desk.e_pair]
   rfl
 · apply le_trans _ (x.desk.ht_pair p.desk)
   have bound:y.desk.ht≤ r.k.ht:=by
    rw [←lanes_h]
    exact (le_div_iff₀' (lane_pos N)).mp o.h
   exact bound.trans ((le_add_of_nonneg_right r.kernel.nonneg).trans r.kernel.ht')
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Stage
lemma Hue.closed {K:Type} [Field K] {R:Stage K} (h:R.Hue)
   {x y:R.A} (hx:R.Pos x) (hy:R.Pos y)
   (x' :h.ink.On x) (y' :h.ink.On y):
   h.ink.On (x*y):=by
 intro p
 refine (((R.slices x).right y).slice p.i).port fun i=> ?_
 refine (((R.slices y).left (R.slice i x)).slice p.i).port fun j=> ?_
 by_cases e:R.slice p.i (R.slice i x* R.slice j y)= 0
 · rw [e]
   exact h.ink.zero
 have xi:R.slice i x≠ 0:=fun u=> e (by rw [u,zero_mul,map_zero])
 have yj:R.slice j y≠ 0:=fun u=> e (by rw [u,mul_zero,map_zero])
 obtain ⟨a,ha,_,hi⟩:=locate (i:=i) (a:=0) (b:=p.r)
   (fun c u=> (hx.slice i).gap (u x) xi)
   (fun c u=> by
     have g:=((ge_prod (u x) (hy.slice j)).slice p.i).gap (p.loc _).le e
     simpa only [add_zero] using g)
 obtain ⟨b,hb,_,hj⟩:=locate (i:=j) (a:=0) (b:=p.r)
   (fun c u=> (hy.slice j).gap (u y) yj)
   (fun c u=> by
     have g:=((ge_prod (hx.slice i) (u y)).slice p.i).gap (p.loc _).le e
     simpa only [zero_add] using g)
 have r:a+ b= p.r:=(((hi x).mul (hj y)).slice p.i).unique (p.loc _) e
 apply Port.ok.slice
 by_cases pos:0< a
 · exact h.ideal (x' ⟨i,a,pos,hi⟩) _
 · rw [mul_comm]
   exact h.ideal (y' ⟨j,b,by linarith only [p.pos,r,pos],hj⟩) _
end Stage
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
variable (h:u.R.Hue)
def still:Subalgebra K (α→ K):={
 carrier:={x | h.ink.On (u.tune x)}
,add_mem' :=by
  simp only [Set.mem_ofPred_eq,map_add]
  intro _ _; exact Stage.Port.On.add
 mul_mem' :=by
  simp only [Set.mem_ofPred_eq,map_mul]
  intro x y; exact h.closed (u.tune_pos x) (u.tune_pos y)
 algebraMap_mem' c:=by
  simp only [Set.mem_ofPred_eq,map_smul,map_one,Algebra.algebraMap_eq_smul_one]
  exact Stage.Port.On.one.smul h.ideal.scalar _ }
def Blind (a b:α):= ∀ x∈ u.still h,x a= x b
def Frozen {β:Type*} (x:α→ β):= ∀ ⦃a b⦄,u.Blind h a b→ x a= x b
lemma Frozen.comp {β γ:Type*} {u} {h} {x:α→ β}
  (hx:(u:Radio K S p α).Frozen h x) (f:β→ γ):
  u.Frozen h (f∘ x):=
 fun _ _ g=> congrArg f (hx g)
lemma frozen_tune (x:α→ K):u.Frozen h x↔ h.ink.On (u.tune x):=by
 refine ⟨fun hx=> DeskTheory.Proof.mem_of_sep (u.still h) x ?_,
  fun hx _ _ g=> g x hx⟩
 intro a b e
 by_contra! hn
 exact e (hx hn)
lemma frozen_oa (x:α→ 𝓞 K):u.Frozen h x↔ h.ink.On (u.hear x):=
 (show u.Frozen h x↔ u.Frozen h (fun a=> (x a:K)) from
  ⟨(·.comp _),fun p _ _ g=> Subtype.ext (p g)⟩).trans (u.frozen_tune h _)
lemma like (x y:α→ 𝓞 K):
  h.Like (u.hear x) (u.hear y)↔ u.Frozen h (x-y):=by
 rw [frozen_oa,map_sub]; rfl
lemma frozen_split (x y:α→ K) {l:Line} {a b:ℝ} (e: -b< a)
  (hx:u.R.Slope l a (u.tune x)) (hy:u.R.Slope (-l) b (u.tune y))
  (hz:u.Frozen h (x+y)):u.Frozen h x:=by
 obtain ⟨t,lt,gt⟩:=exists_between e
 rw [frozen_tune,map_add] at hz
 rw [frozen_tune]
 intro o
 have e:u.R.high l t (o.e (u.tune x+ u.tune y))= o.e (u.tune x):=by
  rw [map_add,map_add,(o.loc _).high_eq (hx o) (mul_lt_mul_of_pos_right gt o.pos),
   (o.loc _).high_zero (hy o) (by rw [← neg_mul]; exact mul_lt_mul_of_pos_right lt o.pos),add_zero]
 exact e ▸ h.all _ (hz o) t
abbrev zero:u.R.Hue:=Stage.Hue.zero _
lemma frozen_vanish_int (x:α→ 𝓞 K):
   u.Frozen u.zero x↔ u.w.Vanish x:=by
 rw [u.frozen_oa]
 change (⊥ :u.R.Port).On _↔ _
 rw [Stage.Port.stable_bot.on_iff]
 simp only [Stage.Port.bot_iff]
 constructor
 · refine fun g=> World.vanish_of_sep u.pos ?_
   intro F a b e
   obtain ⟨i,hi⟩:=not_forall.mp (mt coeff_ext e)
   exact ⟨fun a=> coeff i (x a),hi,
    fun U hu p=> (u.ehear_zero F U x).mp (g F U hu p) i⟩
 · exact fun g F U hu p=> (u.ehear_zero F U x).mpr
    (fun i=> g F U hu p (fun v=> coeff i v))
lemma codec (Z:Type*) [Inhabited Z] {β:Type} (x:α→ β):
   ∃ enc:β→ 𝓞 K,
    (u.Frozen h x↔ u.Frozen h (enc∘ x))∧
    ∀ l:β→ Z, ∃ g:𝓞 K→ Z,l∘ x= g∘ (enc∘ x):=by
 obtain ⟨f,hf⟩:=Countable.exists_injective_nat (Set.range x)
 let e:Set.range x ↪ 𝓞 K:=
   Function.Embedding.trans ⟨f,hf⟩ (Infinite.natEmbedding _)
 let enc:=Function.extend Subtype.val e (fun _=> 0)
 have eq a:enc (x a)= e (Set.rangeFactorization x a):=
   Subtype.val_injective.extend_apply _ _ (Set.rangeFactorization x a)
 refine ⟨enc,⟨(·.comp _),?_⟩,fun l=> ?_⟩
 · intro g a b hb
   have:=g hb
   rw [Function.comp_apply,Function.comp_apply,eq,eq] at this
   exact congrArg Subtype.val (e.injective this)
 · exact ⟨Function.extend e (l∘ Subtype.val) (fun _=> default),funext fun a=> by
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,eq,e.injective.extend_apply]
    rfl⟩
lemma frozen_vanish {β:Type} (x:α→ β):
  u.Frozen u.zero x↔ u.w.Vanish x:=by
 let:Inhabited (Ainf p):=⟨0⟩
 obtain ⟨enc,hx,e⟩:=u.codec u.zero (Ainf p) x
 rw [hx,u.frozen_vanish_int]
 refine ⟨fun g F U hu hp l=> ?_,(·.comp _)⟩
 obtain ⟨z,eq⟩:=e l
 rw [eq]
 exact g F U hu hp z
lemma Decoder.frozen_quiet {u:Radio K S Encoder.two α}
  {ϖ:𝓞 K} {r:ℕ} (d:u.Decoder ϖ r) {β:Type} (x:α→ β):
  u.Frozen d.hue x↔ u.w.Quiet x:=by
 let:Inhabited (Ainf Encoder.two):=⟨0⟩
 obtain ⟨enc,hx,e⟩:=u.codec d.hue (Ainf Encoder.two) x
 rw [hx,u.frozen_oa,d.ink_iff]
 refine ⟨fun g l k=> ?_,fun g l k=> g (l∘ enc) k⟩
 obtain ⟨z,eq⟩:=e l
 rw [eq]
 exact g z k
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open NumberField Encoder Real
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
variable {I J:Type}
structure Routed (soft:Bool) (m L:ℕ) (a:ℝ) (b c:Band) (ε:ℝ)
  (msg:J→ α→ 𝓞 K) (band:I→ Band) (x:I→ α→ 𝓞 K)
  (y:α→ 𝓞 K):Prop where
 scale:Scale m L a
 slack:0≤ ε
 track (T:u.R.Track) (o:u.R.Point):
  (∀ j,T.On 0 (u.hear (msg j)))→
  (∀ i (s:u.R.Point),
   (o.r∈ b.scale L→ s.r∈ band i)→
   (soft= true→ s.r* (a*(band i).mu)≤ (o.r/L)* (a*c.mu+ε))→
   T.port 1 s.r (s.e (u.hear (x i))))→
  T.port m o.r (o.e (u.hear y))
namespace Routed
variable {u} {soft:Bool} {m L:ℕ} {a ε:ℝ} {b c:Band}
 {msg:J→ α→ 𝓞 K} {band:I→ Band}
 {x:I→ α→ 𝓞 K} {y:α→ 𝓞 K}
lemma tag [PrismAPI] (r:u.Routed soft m L a b c ε msg band x y)
  {v:FinEmb K p} (hx: ∀ i,u.Tagged v (band i) 1 (x i)):
  u.Tagged v (b.scale L) m y:=by
 intro o lo hi
 refine r.track (u.tagTrack v) _ (fun _ _=> u.tag_free ..) ?_
 intro i s where_ _
 obtain ⟨l,h⟩:=where_ ⟨lo,hi⟩
 exact hx i s l h
lemma paid (r:u.Routed soft m L a b c ε msg band x y)
   (hs:soft= true) {σ:ℝ} (hσ:0≤ σ) (D anchor:ℝ)
   (hp: ∀ j,u.Paid (σ*D- anchor) (msg j))
   (hx: ∀ i,u.Paid (σ*(D- a*(band i).mu)- anchor) (x i)):
   u.Paid (σ*(D- (rate m L a c+ ε))- anchor) y:=by
 intro o
 let fee:=σ* ((o.r/L)* (a*c.mu+ε))
 have done:=r.track (u.depthTrack (σ*D-anchor) fee) o
 dsimp only [depthTrack] at done
 refine u.depth_mono ?_ (done ?_ ?_)
 · have hm:(m:ℝ)/L≤ 1:=by
    exact (div_le_one (Nat.cast_pos.mpr (r.scale.pos.trans_le r.scale.lower))).mpr (by exact_mod_cast r.scale.lower)
   dsimp [rate,fee]
   have hn:0≤ σ* o.r* ε:=mul_nonneg (mul_nonneg hσ o.pos.le) r.slack
   simp only [div_eq_mul_inv] at hm ⊢
   linarith only [mul_le_mul_of_nonneg_left hm hn]
 · intro j s
   simpa using hp j s
 · intro i s _ cost
   refine u.depth_mono ?_ (hx i s)
   dsimp [fee]
   linarith only [mul_le_mul_of_nonneg_left (cost hs) hσ]
lemma routing {slot δ s o:ℝ} {k:Band} (hl:0< L)
   (ho:0< o) (hs:0< s)
   (h: |log s- (log o- log L+ log slot)| ≤ δ)
   (supply: ∀ w,0< w→ |log w- log slot| ≤ δ→
    (b.scale w).Inside k∧ (soft= true→ w* (a*k.mu)≤ a*c.mu+ ε)):
   (o∈ b.scale L→ s∈ k)∧
   (soft= true→ s* (a*k.mu)≤ o/L* (a*c.mu+ ε)):=by
 let w:=s/ (o/L)
 have hw:0< w:=by unfold w; positivity
 have e:w* (o/L)= s:=div_mul_cancel₀ _ (by positivity)
 obtain ⟨inside,g⟩:=supply w hw (by
   dsimp [w]
   rw [log_div hs.ne' (by positivity),log_div ho.ne' (by positivity)]
   convert h using 2
   ring)
 rw [← e]
 constructor
 · intro hb
   exact inside.subset ((b.mul_mem_scale hw _).mpr
    ((b.mul_mem_scale (by positivity:(0:ℝ)< L) _).mp (by
     rwa [mul_div_cancel₀ o (by positivity)])))
 · intro soft
   rw [mul_comm w,mul_assoc]
   exact mul_le_mul_of_nonneg_left (g soft) (by positivity)
end Routed
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Deck
namespace Winter
variable {r} (w:Winter r)
open scoped SumMist
lemma eval_X (A:Polynomial ℂ) {d} (hd:A.natDegree≤ d)
  (coef: ∀ k,(r.w.v) (A.coeff k)≤ 1):
  (center r.pin).At (d+d) (fun t=> A.eval (r.page.X r.pin t)):=by
 have x:(center r.pin).At 2 _:=(r.peak_X r.pin).mild
 have term (i:ℕ) (hi:i∈ Finset.range (A.natDegree+1)):=
  ((x.pow i).smul (r.p.ble.mpr (coef i))).inflate (show i• 2≤ d+d by
   simp at hi ⊢;omega)
 refine (at_sum term).congr fun t=> ?_
 simp [Polynomial.eval_eq_sum_range]
lemma sharp {α:w.b.Order} (small:w.b.size α≤ J.d^3):
   ∃ a,(r.soft 1).Fr (w.b.size α+ w.b.size α) (r.page.X a∘ w.action α):=by
 set d:=w.b.size α
 by_cases z:d= 0
 · have c:α= 0:=by
    apply w.b.cast_injective
    unfold d at z
    rw [map_zero,←norm_eq_zero,← sq_eq_zero_iff,← w.b.size_real,z,Nat.cast_zero]
   rw [c,map_zero]
   exact ⟨r.pin,(at_c ((r.peak_X r.pin).mild.bd 0)).fr⟩
 have z:=Nat.pos_of_ne_zero z
 let a:r.page.Pole:={
   val:=w.raw α r.pin.val
   mem:=w.raw_grid _ r.pin.mem
   outer:=by
    intro h
    have h:=w.raw_grid (star α) h
    rw [w.raw_norm _ r.pin.mem] at h
    exact J.b_nsmul z small (grid_main h)
 }
 refine ⟨a, ?_⟩
 suffices ((center r.pin).soft 1).Fr (d+d) (r.page.X a∘ w.action α) by
   have pulled:=Series.Fr.pull (k:=id) (f:=r.page.X a∘ w.action α) this
    (Series.Pull.soft (n:=1) (center_pull_crystal (a:=r.pin) (d:=d+d)))
   rw [Function.comp_id] at pulled
   exact pulled
 obtain ⟨A,B,da,db,ca,cb,h⟩:=w.kummer α.re α.im
 have eq:α.re^2+ w.tr*α.re*α.im+ r.q.val*α.im^2= QuadraticAlgebra.norm α:=by
   rw [QuadraticAlgebra.norm_def]; simp only [b]; ring
 rw [eq] at da db
 change A.natDegree≤ d at da
 change B.natDegree≤ d at db
 have part (t):=h _ (r.full_add r.pin t) (r.pin.avoids t)
   ((w.action α t).val+ a.val)
   ((map_add (w.raw α) _ _).symm) (a.avoids _)
 refine ⟨fun t=> B.eval (r.page.X r.pin t), ?_,(eval_X B db cb).soft,
   fun t=> A.eval (r.page.X r.pin t),eval_X A da ca, ?_⟩
 · intro t
   exact (part t).1
 · intro t
   exact (part t).2.mono (by decide)
variable {U n:ℕ}
lemma re_im {α:w.b.Order} (s:r.Span U) (small:w.b.size α≤ U):
  6*α.re^2+3≤ ((U^20:ℕ):ℤ)∧ 6*α.im^2+3≤ ((U^20:ℕ):ℤ):=by
 have q:w.b.q≤ U:=s.2.1
 have add:1+ 2*Real.sqrt w.b.q≤ 2* max 1 (2*Real.sqrt w.b.q):=(add_le_add (le_max_left ..) (le_max_right ..)).trans_eq (two_mul _).symm
 have big:(100:ℝ)≤ U:=by exact_mod_cast s.1
 have one:(1:ℝ)≤ U:=by linarith
 have sq:(U:ℝ)≤ (U:ℝ)^2:=by nlinarith
 have root:Real.sqrt w.b.q≤ (U:ℝ):=by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,le_trans (by exact_mod_cast q:(w.b.q:ℝ)≤ U) sq⟩
 have bx: ‖w.b.cast α‖ ≤ (U:ℝ):=by
  have hn: ‖w.b.cast α‖^2≤ (U:ℝ):=by
   rw [← w.b.size_real]
   exact_mod_cast small
  nlinarith
 have bound (x:ℤ) (hx: |(x:ℝ)| ≤ 3* U* U):
   6*x^2+ 3≤ ((U^20:ℕ):ℤ):=by
  have atOne:(1:ℝ)≤ (U:ℝ)^4:=one_le_pow₀ one
  have h:6*(x:ℝ)^2+ 3≤ (U:ℝ)^20:=calc
   _= 6*|(x:ℝ)|^2+3:=by rw [sq_abs]
   _≤ 6*(3*(U:ℝ)*U)^2+3:=by gcongr
   _≤ 57*(U:ℝ)^4:=by linarith only [atOne]
   _≤ (U:ℝ)*(U:ℝ)^4:=by gcongr; linarith
   _= (U:ℝ)^5:=by ring
   _≤ (U:ℝ)^20:=pow_le_pow_right₀ one (by decide)
  exact_mod_cast h
 exact ⟨bound _ ((w.b.re_le α).trans (mul_le_mul (by linarith) bx (norm_nonneg _) (by positivity))),
  bound _ ((w.b.im_le α).trans (mul_le_mul (by linarith) bx (norm_nonneg _) (by positivity)))⟩
theorem effect {α:w.b.Order} (s:r.Span U) (hn:n≤ U^2) (small:w.b.size α≤ U):
  Effect r.pin (w.action α) n (w.b.size α) (U^100):=by
 have ge:100≤ U:=s.1
 have up:1≤ U:=by omega
 have du:U< J.d^2:=
  (Nat.le_self_pow (by decide:10000≠ 0) U).trans_lt s.2.2
 have d1:1≤ J.d:=Nat.one_le_iff_ne_zero.mpr (by
  intro hd
  rw [hd] at du
  simp at du)
 obtain ⟨a,h⟩:=w.sharp (α:=α)
  (small.trans (du.le.trans (Nat.pow_le_pow_right d1 (by decide:2≤ 3))))
 have eq: ⇑(w.action α)= r.page.combine α.re α.im∘ (fun t=> (id t,r.spin w.σ t)):=
  funext fun t=> by rw [action_apply,pi_eq]; rfl
 rw [eq] at h ⊢
 have lim:U^20< J.d^2:=(Nat.pow_le_pow_right (le_trans (by decide:1≤ 100) s.1) (by decide:20≤ 10000)).trans_lt s.2.2
 obtain ⟨re,im⟩:=w.re_im s small
 exact (effect_id r.pin).combine (w.frost.effect s hn) re im lim lim a h
  (by
   dsimp
   have q:r.q.val≤ U:=s.2.1
   have p:U^20≤ U^60:=Nat.pow_le_pow_right up (by decide)
   have t:U^20* r.q.val≤ U^60:=calc
    _≤ U^20* U:=Nat.mul_le_mul_left _ q
    _= U^21:=by ring
    _≤ U^60:=Nat.pow_le_pow_right up (by decide)
   have d:w.b.size α≤ U^60:=small.trans (Nat.le_self_pow (by decide) _)
   have p2:U^60≤ U^62:=Nat.pow_le_pow_right up (by decide)
   calc
    _≤ U^2* (U^60* 1+ (U^60+ U^60)+ (U^60+ U^60))+
      (U^60* 1+ (U^60+ U^60))+
      U^2* (U^60* 1+ (U^60+ U^60)):=by
     gcongr<;> assumption
    _≤ 11* U^62:=by linarith only [p2]
    _≤ U* U^62:=Nat.mul_le_mul_right _ (by omega)
    _= U^63:=by ring
    _≤ U^100:=Nat.pow_le_pow_right up (by decide))
end Winter
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet
structure Wrap (d:ℕ) (y:Pt) (f:(Grid J.d)→ ℂ):Prop where
 unit: ∀ t,r.p.Tight 0 (f t)
 witness: ∃ u z D N,pr u= y∧ E.T.Sec d z D∧ E.T.Sec d (J.d• u+ z) N∧
  ∀ t:(Grid J.d), ∀ x,pr x= t.val→ r.p.Tight 0 (D x)∧ N x= D x* f t
variable {r} {f g:Grid J.d→ ℂ} {d e i:ℕ} {y w:Pt}
namespace Wrap
lemma ne (h:r.Wrap d y f) (t):f t≠ 0:=(h.unit t).ne
lemma mul (h:r.Wrap d y f) (k:r.Wrap e w g):
  r.Wrap (d+e) (y+w) (fun t=> f t* g t):=by
 obtain ⟨u,z,D,N,u',D',N',h'⟩:=h.witness
 obtain ⟨s,a,T,M,s',T',M',k'⟩:=k.witness
 refine ⟨fun t=> (h.unit t).mul₀ (k.unit t),
  u+s,z+a,_,_,by rw [map_add,u',s'],
  (D'.mul T').adjust (by simp) rfl,
  (N'.mul M').adjust (by simp) (by rw [smul_add]; abel),
  fun t x e=> ⟨(h' t x e).1.mul₀ (k' t x e).1, ?_⟩⟩
 rw [(h' t x e).2,(k' t x e).2]
 ring
lemma inv (h:r.Wrap d y f):
  r.Wrap d (-y) (fun t=> (f t)⁻¹):=by
 obtain ⟨u,z,D,N,u',D',N',h'⟩:=h.witness
 refine ⟨fun t=> (h.unit t).inv, -u,_,_,_,by rw [map_neg,u'],N',
  D'.adjust rfl (by rw [smul_neg];abel),fun t x e=> ?_⟩
 rw [(h' t x e).2]
 exact ⟨(h' t x e).1.mul₀ (h.unit t),by simp [h.ne t]⟩
lemma div (h:r.Wrap d y f) (k:r.Wrap e w g):
  r.Wrap (d+e) (y-w) (fun t=> f t/ g t):=by
 simpa [div_eq_mul_inv,sub_eq_add_neg] using h.mul k.inv
lemma const {c} (h:r.p.Tight 0 c):
   r.Wrap 0 0 (fun _=> c):=
 ⟨fun _=> h,0,0,_,_,map_zero _,E.T.sec_const 1,
  (E.T.sec_const c).adjust rfl (by simp),fun _ _ _=> ⟨r.p.t1,(one_mul _).symm⟩⟩
lemma pow (h:r.Wrap d y f) (m:ℕ):
  r.Wrap (m*d) (m• y) (fun t=> f t^ m):=by
 induction m with
 | zero=> simpa using const r.p.t1
 | succ m ih=> simpa only [Nat.succ_mul,succ_nsmul,pow_succ] using ih.mul h
lemma pull (h:r.Wrap d y f) (k:ℤ):
  r.Wrap (k.natAbs^2*d) (k• y) (fun t=> f (k• t)):=by
 obtain ⟨u,z,D,N,u',D',N',h'⟩:=h.witness
 refine ⟨fun _=> h.unit _,k• u,k• z,_,_,by rw [map_zsmul,u'],
  (D'.pull k).adjust (by simp) rfl,
  (N'.pull k).adjust (by simp) (by rw [smul_add,smul_comm k J.d]),
  fun t x e=> h' (k• t) (k• x) (by simp [e])⟩
lemma align (h:r.Wrap d y f) {u:Z} (hu:pr u= y):
  ∃ z D N,E.T.Sec d z D∧ E.T.Sec d (J.d• u+ z) N∧
   ∀ t:(Grid J.d), ∀ x,pr x= t.val→ r.p.Tight 0 (D x)∧ N x= D x* f t:=by
 obtain ⟨s,z,D,N,s',D',N',h'⟩:=h.witness
 refine ⟨_,_,_,D',N'.relabel (by simp [hu,s']),
  fun t x e=> ⟨(h' t x e).1,?_⟩⟩
 rw [add_sub_add_right_eq_sub,← smul_sub,phase.nsmul_left,← phase.nsmul_right,
  phase_sq_period (by simp [hu,s']) (by rw [map_nsmul,e];exact t.property),
  mul_one]
 exact (h' t x e).2
lemma fr (h:r.Wrap d y f) (hy:y= 0) (n:ℕ):
  (r.soft n).Fr (d+2) f:=by
 have tiled:r.page.Tile d f:=by
  refine ⟨fun t=> (h.unit t).down, ?_⟩
  simpa using h.align (u:=0) (by simp [hy])
 exact ((tiled.fr (a:=r.pin) (i:=d+2) (by omega)).pull center_pull_crystal).soft
lemma wrap_chi (r:Rain J) (c:(Grid J.d)):
  r.Wrap 0 c.val (fun t=> Grid.chi J.d t c):=by
 have e:pr (J.d• c.val.up)= 0:=by rw [map_nsmul,pr_up]; exact c.property
 refine ⟨fun t=> r.p.teq.mpr ((OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_chi r.w) t c),c.val.up,_,_,_,pr_up _,
  E.T.sec_const 1,(E.T.sec_phase_sq e).adjust rfl (add_zero _).symm,
  fun t x hx=> ⟨r.p.t1,?_⟩⟩
 rw [Grid.chi_eq hx (pr_up c.val),phase.nsmul_left,pow_mul,one_mul]
theorem split {m n:ℤ} {i j k:ℕ} {u:(Grid J.d)→ ℂ} (a b:r.page.Pole)
  (hf:r.Wrap d y f)
  (hg:r.Wrap e (m• y) g) (hu:r.Wrap k (n• y) u)
  (hi:2*m^2*d+e+2≤ i) (hj:2*n^2*d+k+2≤ j):
  (stone a b).Fr (i,j)
   (fun t=> f (m• t.1+ n• t.2)/ (g t.1* u t.2)):=by
 obtain ⟨l,z,D,N,rfl,dD,dN,h⟩:=hf.witness
 obtain ⟨s,D₁,N₁,d₁,n₁,h₁⟩:=hg.align (map_zsmul pr m l)
 obtain ⟨w',D₂,N₂,d₂,n₂,h₂⟩:=hu.align (map_zsmul pr n l)
 have bot:=(quad_line (s:=r.page) dD m n).mul ((quad_left n₁).mul (quad_right n₂))
 have top:=(quad_line (s:=r.page) dN m n).mul ((quad_left d₁).mul (quad_right d₂))
 have bf (t):=h _ _ (pr_lin (s:=r.page) m n t)
 have bg (t):=h₁ t _ (pr_up _)
 have bu (t):=h₂ t _ (pr_up _)
 suffices ((center a).tensor (center b)).Fr (i,j)
   (fun t=> f (m• t.1+ n• t.2)/ (g t.1* u t.2)) from
  this.pull (stone_pull ..)
 have bd (t:r.page.GG):r.p.Tight 0
   (D (r.page.lin m n t)* (N₁ t.1.val.up* N₂ t.2.val.up)):=by
  rw [(bg _).2,(bu _).2]
  exact (bf t).1.mul₀ (((bg _).1.mul₀ (hg.unit _)).mul₀
   ((bu _).1.mul₀ (hu.unit _)))
 refine quad_ratio bot bd ?_ (fun t=> ((bd t).mul₀
   ((hf.unit (m• t.1+ n• t.2)).div ((hg.unit _).mul₀ (hu.unit _)))).down)
  (-m) n d (by ring) (by linarith only [hi]) (by linarith only [hj])
 refine (top.adjust rfl rfl rfl (by rw [smul_add,smul_comm m J.d]; abel)
  (by rw [smul_add,smul_comm n J.d]; abel)).congr (fun t=> ?_)
 simp only [Pi.mul_apply,Function.comp_apply]
 rw [(bg _).2,(bu _).2,(bf _).2,mul_mul_mul_comm (D₁ _) (g _),
  mul_assoc (D _),mul_assoc (D _),mul_assoc (_*_),
  mul_div_cancel₀ _ (mul_ne_zero (hg.ne _) (hu.ne _)),
  mul_comm (f _)]
 rfl
end Wrap
lemma wrap_lamp (a:r.page.Pole) (unit: ∀ t,r.p.Tight 0 (r.lamp a y t)):
  r.Wrap 1 y (r.lamp a y):=by
 obtain ⟨u,rfl⟩:=pr_surjective y
 obtain ⟨F,s,e⟩:=r.lamp_up a u
 exact ⟨unit,u,_,_,_,rfl,E.T.sec_psi _,s,fun t x hx=>
  ⟨psi_clean a (by rw [hx];exact t.property),(e t x hx).trans (mul_comm ..)⟩⟩
lemma Wrap.fr_deep {U n} (s:r.Span U) (hn:n≤ U^2)
  (h:r.Wrap d y f) (tiny:r.Deep y):
  (r.soft n).Fr ((d+1+2)+U^10) f:=by
 have halo:=wrap_lamp r.pin (fun _=> (r.lamp_bubbly _ tiny _).tight)
 exact (((h.div halo).fr (sub_self y) n).mul
  (r.lamp_small s hn r.pin tiny)).congr fun x=>
   (div_mul_cancel₀ _ (halo.ne x)).symm
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable {I V:Type} [Fintype N] [Nonempty N]
variable [Laws P] {ι:K →+* F}
namespace Wing
variable (t:Wing) (x:Batch.On P K N) (g:Rig P (N→ 𝓞 K) I V)
def gain:=
 t.eu K N* combine x.desk x.signal g.y g.Y- t.e x.batch
theorem gain_eq:
 t.eu K N* combine x.desk x.signal g.y g.Y=
 t.eu K N* x.desk.e+ t.gain x g:=by rw [gain,energy]; ring
theorem gain_nonneg:0≤ t.gain x g:=by
 rw [gain,←energy,←x.desk.H_inj x.inj]
 exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (combine.left ..) (t.eu_pos (K:=K) (N:=N)).le)
theorem gain_lower:
  t.eu K N* g.y.H g.Y≤ t.e x.batch+ t.gain x g:=by
 rw [←energy,←gain_eq]
 exact mul_le_mul_of_nonneg_left (combine.right ..) (t.eu_pos (K:=K) (N:=N)).le
variable [Spectrum.WAPI] [IsGalois ℚ K]
variable {t x g} {w:ℝ} (h:t.Fly ι w x.batch)
include h
theorem step [Fintype I] {q D L E C v w'}
  (s:Swap x.desk x.signal g)
  (b:Bid g (t.eu K N) (t.hu N) q D L E C)
  (tag:Mark ι t.high t.m g.y g.Y)
  (cube:Cubic v g.Y) (fits:exp w+ exp v≤ exp w')
  {ε:ℝ} (p:0< ε):
  ∃ z:Batch P K,
    t.Fly ι w' z∧
    t.e z= t.e x.batch+ t.gain x g∧
    t.cost z+ ∑ i,b.credit i (s.shot i)≤
    t.cost x.batch+ C+ (q- t.q)* t.gain x g+ D*E+ L*(t.gain x g+ E)+ ε:=by
 have mx:Mark ι t.high t.m x.desk x.signal:=h.marked
 have cx:Cubic w x.signal:=h.cubic
 obtain ⟨z,o,e,c⟩:=cash_out (mx.joined tag) (cx.joined cube fits) s.sum p
 rw [←combine,t.gain_eq,energy] at e
 have a:=b.payout s (t.gain_eq x g)
 rw [height] at a
 refine ⟨z,o,e,?_⟩
 rw [cost,e,cost]
 nlinarith [a,c]
end Wing
namespace Rig
def Slim (g:Rig P (N→ 𝓞 K) I V) (v H:ℝ):=
 ∃ z:Desk P g.β,z.Dom id g.y id∧
  ∃ S,z.Vanish (g.Y- S)∧ Cubic v S∧ H≤ z.H S
variable {g:Rig P (N→ 𝓞 K) I V} {v H:ℝ} (p:g.Slim v H)
include p
omit [NumberField K] [Fintype N] [Nonempty N] in
theorem income:H≤ g.y.H g.Y:=by
 obtain ⟨_,d,S,e,_,h⟩:=p
 exact h.trans ((combine.via_add e).trans ((d.comp g.Y).le_ent))
omit [Nonempty N] in
theorem gap (x:Batch.On P K N) {u:Batch.On P K N} {v' V' :ℝ}
  (w:Cubic v' u.signal) (fit:exp v+ exp v'≤ exp V') (big:4* HR.rad K≤ exp V'):
  H+ combine x.desk x.signal u.desk u.signal≤
  combine x.desk x.signal g.y g.Y+
  (Fintype.card N:ℝ)* (((Module.finrank ℚ K:ℕ):ℝ)* (V'- rdLog K/2+ 4* HR.rad K/ exp V')):=by
 obtain ⟨z,d,S,e,a,h⟩:=p
 apply le_trans (add_le_add h le_rfl)
 apply (combine.ruzsa ..).trans
 exact add_le_add ((combine.via_right e).trans (combine.dom_right (d.comp g.Y) _ _))
  ((a.neg.joined w fit).cap _ big)
end Rig
omit [Laws P] in
theorem Wing.eu_mass (t:Wing) (v:ℝ):
  t.eu K N* ((Fintype.card N:ℝ)* (((Module.finrank ℚ K:ℕ):ℝ)* v))= v/ t.L:=by
 rw [Wing.eu]
 have d:0< ((Module.finrank ℚ K:ℕ):ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 field_simp
theorem Wing.clip [Spectrum.WAPI] [IsGalois ℚ K]
   {x:Batch.On P K N} {g:Rig P (N→ 𝓞 K) I V}
   {t:Wing} {w v v' V' H:ℝ} (h:t.Fly ι w x.batch)
   (p:g.Slim v H) (fits:exp v+ exp v'≤ exp V')
   (big:4* HR.rad K≤ exp v'):
   ∃ y:Batch P K,t.Fly ι v' y∧ t.h y≤ t.h x.batch∧
     t.deficit v' y≤
      t.gain x g+ (t.fuel K V'- t.eu K N* H)+
       (4* HR.rad K/ exp V'+ 4* HR.rad K/ exp v')/ t.L:=by
 obtain ⟨u,f,e,c⟩:=full_cube P N big
 have mx:Mark ι t.high t.m x.desk x.signal:=h.marked
 obtain ⟨y,tg,_,wait,e',c'⟩:=stain u mx
 have cube:Cubic v' y.signal:=by
   intro a; obtain ⟨b,i⟩:=wait a; rw [i]; exact f _
 refine ⟨y.batch,⟨tg,cube⟩,?_,?_⟩
 · rw [←height,←height]
   rw [c,add_zero] at c'
   exact mul_le_mul_of_nonneg_left c' (t.hu_pos N).le
 · have nn:0≤ t.eu K N:=(t.eu_pos (K:=K) (N:=N)).le
   have gap:=mul_le_mul_of_nonneg_left (Rig.gap p x f fits (big.trans ((le_add_of_nonneg_left (exp_pos v).le).trans fits))) nn
   rw [mul_add,mul_add,gain_eq,eu_mass] at gap
   have lo:((Module.finrank ℚ K:ℕ):ℝ)* (v'- rdLog K/ 2- 4* HR.rad K/ exp v')≤
      log (chest K v').card:=by linarith only [(abs_le.mp (chest_exp big).2).1]
   have ub:=mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_left lo (lane_pos N).le) nn
   rw [eu_mass,←e] at ub
   rw [deficit,←energy,e',mul_sub,mul_add]
   have delta:=t.fuel_sub (K:=K) v' V'
   simp only [div_eq_mul_inv] at gap ub delta ⊢
   linarith only [gap,ub,delta]
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Filter
namespace Wing
variable (t:Wing)
structure Narrow:Prop where
 left:t.b.a= t.a
 short:t.b.b≤ (3/2)*t.a
theorem Narrow.high_a {t:Wing} (n:t.Narrow):
 t.high.a= t.L*t.a:=by rw [Wing.high_a,n.left]
theorem make {m L:ℕ} (b:Band) (short:b.b≤ (3/2)*b.a)
  (pos:0< m) (dyadic: ∃ k:ℕ,L= 2^k)
  (lo:m≤ L) (hi:L≤ 2*m):
  ∃ t:Wing,t.Narrow∧ t.m= m∧ t.L= L∧ t.high= b:=by
 let f:=b.scale (L:ℝ)⁻¹
 have q:0< (L:ℝ):=by exact_mod_cast pos.trans_le lo
 have p:=inv_pos.mpr q
 have s:f.b≤ (3/2)*f.a:=by
  rw [Band.a_scale _ p,Band.b_scale _ p]
  nlinarith [short,p]
 refine ⟨⟨f,m,L,f.a,⟨pos,dyadic,lo,hi,f.pos⟩,
  by constructor<;> linarith only [s,f.pos]⟩,⟨rfl,s⟩,rfl,rfl,?_⟩
 change f.scale L= b
 rw [←Band.scale_mul _ q p,mul_inv_cancel₀ q.ne',Band.scale_one]
theorem recover_e {w d:ℝ} {x:Batch P K} (h:t.deficit w x≤ d):
  ((Module.finrank ℚ K:ℕ):ℝ)* (w- rdLog K/ 2)- t.m* t.high.ell- ((Module.finrank ℚ K:ℕ):ℝ)* t.L* d≤ x.e:=by
 have e:((Module.finrank ℚ K:ℕ):ℝ)* t.L* t.deficit w x=
   ((Module.finrank ℚ K:ℕ):ℝ)* (w-rdLog K/2)- t.m*t.high.ell- x.e:=by
  have l:0< (t.L:ℝ):=Nat.cast_pos.mpr (t.scale.pos.trans_le t.scale.lower)
  have b:0< ((Module.finrank ℚ K:ℕ):ℝ):=Nat.cast_pos.mpr Module.finrank_pos
  rw [deficit,fuel,Wing.e,high_ell]
  field_simp
 linarith only [e,mul_le_mul_of_nonneg_left h (show 0≤ (finrank ℚ K:ℝ)* t.L by positivity)]
end Wing
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] {ι:K →+* F}
theorem Kite.sink {k:Kite} {C d w ε:ℝ} (reach:LP.Reach (k.region P ι) C d)
  (big:4* HR.rad K/ exp w≤ ε) (small:ε≤ 1):
  ∃ u∈ Set.Icc (0:ℝ) 1, ∃ x:Batch P K,(k.wing u).Fly ι w x∧
   (k.wing u).cost x≤ C∧ (k.wing u).deficit w x≤ d+ 2*ε:=by
 have p:0< ε:=(div_pos (mul_pos (by norm_num:(0:ℝ)< 4)
  (zero_lt_one.trans_le (HR.one_le_rad K))) (exp_pos w)).trans_le big
 have h: ∀ᶠ v in atTop,3* exp (w-v)≤ ε:=by
  filter_upwards [eventually_small (3* exp w) p] with v hv
  rwa [sub_eq_add_neg,exp_add, ← mul_assoc]
 unfold LP.Reach at reach
 obtain ⟨v,⟨u,hu,l,⟨x,f,rfl⟩,c,e⟩,b,g⟩:=
  (reach.and_eventually (h.and (eventually_ge_atTop w))).exists
 obtain ⟨y,r,j,de⟩:=f.descend g ((div_le_one (exp_pos _)).mp (big.trans small))
 have L:1≤ ((k.wing u).L:ℝ):=by
  exact_mod_cast (show 1≤ (k.wing u).L from (k.wing u).scale.pos.trans_le (k.wing u).scale.lower)
 refine ⟨u,hu,y,r,j.trans c,de.trans (add_le_add e ?_)⟩
 rw [div_le_iff₀ (zero_lt_one.trans_le L)]
 exact (show 4* HR.rad K/ exp w+ 3* exp (w-v)≤ 2*ε by linarith only [big,b]).trans
  (le_mul_of_one_le_right (by positivity) L)
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open NumberField Encoder Real
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
variable {ϖ:𝓞 K} {m L:ℕ} {a ε:ℝ} {b c:Band}
open Crown.Fuel (seedPrecision)
def Seeded (ϖ:𝓞 K) (m:ℕ) (ε:ℝ)
  (x msg:Fin L→ α→ 𝓞 K) (y:α→ 𝓞 K):=
 Crown.Prefix m (seedPrecision ε) (ϖ:K) (fun _=> 1)
  (fun i=> u.hear (x i)) (fun i=> u.hear (msg i)) (u.hear y)
lemma seed_slack (ha:0< a) (fb:Fit a b) (fc:Fit a c)
   (hε:0< ε) (h1:ε≤ 1) (lo:c.a+ ε*a≤ b.a) (hi:b.b+ ε*a≤ c.b)
   {w:ℝ} (hw:0< w) (h: |log w| ≤ exp (-4*seedPrecision ε)):
   (b.scale w).Inside c∧ w* (a*c.mu)≤ a*c.mu+ ε:=by
 have near:=h.trans (Crown.Fuel.seed_small hε h1)
 have e: |w-1| ≤ ε/4:=by
   have lt:=log_le_sub_one_of_pos hw
   have gt:=log_le_sub_one_of_pos (inv_pos.mpr hw)
   rw [log_inv] at gt
   have bot: -(ε/100)≤ log w:=(abs_le.mp near).1
   have top: -(ε/100)≤ w⁻¹- 1:=by linarith only [gt,(abs_le.mp near).2]
   have bound:=mul_le_mul_of_nonneg_right top hw.le
   rw [sub_mul,inv_mul_cancel₀ hw.ne',one_mul] at bound
   have small:w≤ 2:=by linarith only [bound,mul_le_mul_of_nonneg_right h1 hw.le,hw]
   exact abs_le.mpr ⟨by linarith only [bot,lt,hε],
     by linarith only [bound,mul_le_mul_of_nonneg_left small hε.le,hε]⟩
 constructor
 · rw [Band.Inside,b.a_scale hw,b.b_scale hw]
   constructor
   · linarith only [lo,mul_le_mul_of_nonneg_right (abs_le.mp e).1 b.pos.le,
      mul_le_mul_of_nonneg_left (b.lt.le.trans fb.upper) hε.le,mul_pos hε ha]
   · linarith only [hi,mul_le_mul_of_nonneg_right (abs_le.mp e).2 b.pos'.le,
      mul_le_mul_of_nonneg_left fb.upper hε.le,mul_pos hε ha]
 · have cost:a*c.mu≤ 2:=by
     rw [Band.mu,mul_sub,← div_eq_mul_inv]
     exact (sub_le_self _ (mul_nonneg ha.le (inv_pos.mpr c.pos').le)).trans
      ((div_le_iff₀ c.pos).mpr (by linarith only [fc.lower]))
   linarith only [mul_le_mul_of_nonneg_right (abs_le.mp e).2 (mul_pos ha c.mu_pos).le,
     mul_le_mul_of_nonneg_left cost hε.le,hε]
variable {u} {x msg:Fin L→ α→ 𝓞 K} {y:α→ 𝓞 K}
lemma Seeded.routed (h:u.Seeded ϖ m ε x msg y)
   (hs:Scale m L a) (fb:Fit a b) (fc:Fit a c)
   (hε:0< ε) (h1:ε≤ 1) (lo:c.a+ ε*a≤ b.a) (hi:b.b+ ε*a≤ c.b):
   u.Routed true m L a b c ε msg (fun _=> c) x y:=
 ⟨hs,hε.le,fun T o hm sensor=>
   Crown.Prefix.track h T o (by
    intro i s near
    refine (Routed.routing (slot:=1) (hs.pos.trans_le hs.lower) o.pos s.pos
     (by simpa using near) ?_).elim (sensor i s)
    intro w hw small
    exact (seed_slack hs.freq fb fc hε h1 lo hi hw (by simpa using small)).imp_right
     (fun g _=> g)) hm⟩
lemma Seeded.collapse {u:Radio K S two α} {r:ℕ} (d:u.Decoder ϖ r)
  (h:u.Seeded ϖ m ε x msg y)
  (tie: ∀ i,u.Frozen d.hue (x i- msg i)) (gone:u.Frozen d.hue y)
  (i:Fin L):
  u.Frozen d.hue (msg i)∧ u.Frozen d.hue (x i):=by
 have e:d.hue.Like (u.hear y) 0:=by
  rw [Stage.Hue.Like,sub_zero]
  exact (u.frozen_oa _ _).mp gone
 have key:u.Frozen d.hue (msg i):=by
  rw [d.frozen_quiet]
  refine d.quiet_of_level _ fun n=> Crown.Prefix.decode h d.decoding
   (fun j=> by simp only [one_smul]; exact (u.like ..).mpr (tie j))
   (fun _=> d.level_zero _) e (Stage.Port.On.zero) i
 refine ⟨key,fun a b blind=> ?_⟩
 simpa [key blind] using tie i blind
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
structure Station (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
  (T:Tripods S) (x:Desk P α) (v:FinPlace F) where
 Sym:Type
 [finite:Finite Sym]
 w:World S v.1 Sym
 pos:w.Forward
 sym:Sym→ α
 carry:(x.world v).Carries id w sym
instance cabLaunchInst0699x1:(fun {t:Sort _} (_:t)=> t) (@Station.finite):= @Station.finite
variable {x:Desk P α} {y:Desk P β} {prev:β→ α} {v:FinPlace F}
namespace Station
def u (s:Station K T x v):Radio K S v.1 s.Sym:=
 ⟨T,s.w,s.pos⟩
def post (s:Station K T y v) (h:x.Carries id y prev):
  Station K T x v where
 Sym:=s.Sym
 w:=s.w
 pos:=s.pos
 sym:=prev∘ s.sym
 carry:=(h v).trans (s.carry.comp prev)
variable [Probing P]
variable (K T) in
def home (x:Desk P α) (v:FinPlace F):Station K T x v where
 Sym:=α
 finite:=x.finite
 w:=x.world v
 pos:=x.forward v
 sym:=id
 carry:= .refl _ _
end Station
variable {ι:K →+* F}
lemma Station.tagged [PrismAPI] (s:Station K T x v)
  {f:α→ 𝓞 K} {b n} (h:PowerTag ι b n x f):
  s.u.Tagged (v.2.comp ι) b n (f∘ s.sym):=
 (s.u.tagged_iff ..).mpr (fun G j inside=>
  (s.carry.comp f).tag (G.slab_cell j) (Stage.slab_pos G j).hBd (h v G j inside))
lemma tag_home [PrismAPI] [Probing P] {f:α→ 𝓞 K} {b n}
  (h: ∀ v,(Station.home K T x v).u.Tagged (v.2.comp ι) b n f):
  PowerTag ι b n x f:=
 fun v=> ((Station.home K T x v).u.tagged_iff ..).mp (h v)
structure Step (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
  (T:Tripods S) (x:Desk P α) (y:Desk P β) (prev:β→ α) (cost:ℝ):
  Prop where
 dom:y.Dom prev x id
 carry:x.Carries id y prev
 liquid (t:Ticket F α):y.liquid (fun σ=> (t σ).pull prev)≤ x.liquid t
 loss:x.e- y.e≤ cost
 clear v (s:Station K T y v) (h:s.u.R.Hue):
  s.u.Frozen h (prev∘ s.sym)→ s.u.Frozen h s.sym
namespace Step
variable {γ:Type} {z:Desk P γ} {a b:ℝ}
lemma refl:Step K T x x id 0 where
 dom:=Flow.Ctx.Dom.refl _ _
 carry:= .refl _ _
 liquid t:=by simp only [Test.pull_id,le_refl]
 loss:=by simp
 clear _ _ _:=id
lemma mono (h:Step K T x y prev a) (le:a≤ b):
   Step K T x y prev b:=
 { h with loss:=h.loss.trans le }
lemma trans {f:γ→ β} (h:Step K T x y prev a) (g:Step K T y z f b):
  Step K T x z (prev∘ f) (a+b) where
 dom:=(g.dom.comp prev).trans h.dom
 carry:=h.carry.trans (g.carry.comp prev)
 liquid t:=by
  simp only [← Test.pull_pull]
  exact (g.liquid (fun σ=> (t σ).pull prev)).trans (h.liquid t)
 loss:=by linarith only [g.loss,h.loss]
 clear v s hue e:=
  g.clear v s hue (h.clear v (s.post g.carry) hue e)
lemma upgrade [Probing P] (h:Step K T x y prev a):
  Upgrade x y prev a where
 dom:=h.dom
 carry:=h.carry
 liquid:=h.liquid
 loss:=h.loss
 clear z f carry vanish v:=by
  let s:=Station.home K T z v
  exact (s.u.frozen_vanish f).mp <|
   h.clear v (s.post carry) s.u.zero <|
    (s.u.frozen_vanish (prev∘ f)).mpr (vanish.world v)
end Step
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Deck
lemma wrap_buoy {a:r.page.Pole} (dry:J.Buoy a.val) {y} (hy:y∈ J.main):
  r.Wrap 1 y (r.lamp a y):=by
 refine wrap_lamp a fun t=> r.p.teq.mpr ?_
 have base:=dry.add_left (J.main.nsmul_mem hy J.d)
 have ht:=grid_main t.property
 change (r.w.v) _= _
 rw [lamp,E.halo_v,(base.add_left ht).delta r.test,(dry.add_left ht).delta r.test,
  base.delta r.test,dry.delta r.test]
 simp
def lamp₀:=r.lamp r.pin
lemma local_main {y} (hy:y∈ E.level J.d):y∈ J.main:=E.level_mono J.d_dvd hy
lemma wrap₀ {y} (hy:y∈ E.level J.d):r.Wrap 1 y (r.lamp₀ y):=
 r.wrap_buoy J.b_buoy (local_main hy)
namespace Winter
variable {r} (w:Winter r)
open scoped SumMist
variable {y:Pt}
lemma mainF (hy:y∈ E.level J.d):w.F y∈ E.level J.d:=
 (E.auto_level w.σ).mpr hy
def lamp₁ (y):=r.lamp (r.frostPin w.σ r.pin) (w.F y)
lemma wrap₁ (hy:y∈ E.level J.d):r.Wrap 1 (w.F y) (w.lamp₁ y):=
 r.wrap_buoy (J.b_buoy.auto w.σ) (local_main (w.mainF hy))
def corr (y:Pt) (t:(Grid J.d)):=
 r.lamp₀ y t^ r.q.val/ w.lamp₁ y (w.pi t)
lemma corr_bubble (hy:y∈ E.level J.d) (t):r.Bubbly (w.corr y t):=by
 apply bubbly_div _ ((w.wrap₁ hy).unit _)
 apply Fog.Same.symm
 have e:w.σ (r.lamp₀ y t)= w.lamp₁ y (w.pi t):=E.auto_halo (w.pi_val t).symm _ _
 rw [←e]
 exact w.frost _ (J.halo_mem (J.main_full (grid_main t.property))
   J.b_full (J.full.nsmul_mem (J.main_full (local_main hy)) _))
  (r.p.ble.mp ((r.wrap₀ hy).unit t).down)
def N:=((r.q.val:ℤ)+1-w.tr).toNat
lemma N_spec:
  0< w.N∧ w.N< 2*r.q.val∧ (w.N:ℤ)= r.q.val+1-w.tr:=by
 have q:(11:ℤ)≤ r.q.val:=by exact_mod_cast r.eleven
 have lo: -(r.q.val:ℤ)+1< w.tr:=
  by linarith only [q,w.hasse,sq_nonneg (w.tr+3)]
 have hi:w.tr< (r.q.val:ℤ):=
  by linarith only [q,w.hasse,sq_nonneg (w.tr-3)]
 unfold N
 omega
lemma vN:(r.w.v r.s)^16≤ (r.w.v) w.N:=by
 obtain ⟨pos,hi,_⟩:=w.N_spec
 by_cases dvd:r.q.val∣ w.N
 · rw [Nat.eq_of_dvd_of_lt_two_mul pos.ne' dvd hi,r.vq,r.size]
 · rw [(World.v_nat_unit ..).mpr dvd]
   exact pow_le_one₀ r.small.1.le r.small.2.le
lemma vert_deep (hy:y∈ E.level J.d):r.Deep (w.vert y):=
 w.char y (J.main_full (local_main hy))
lemma vert_grid (hy:y∈ E.level J.d):
  ∃ c:(Grid J.d),w.vert y= c.val- w.N• y∧
   w.vert (w.F y)= (w.pi c).val- w.N• w.F y:=by
 have h:w.vert y+ w.N• y∈ grid J.d:=by
  rw [←natCast_zsmul,w.N_spec.2.2]
  have eq:w.vert y+ ((r.q.val:ℤ)+1-w.tr)• y=
    (w.tr-1)• (w.F y-y)- (w.F (w.F y)- w.F y):=by unfold vert;module
  rw [eq]
  exact (grid _).sub_mem ((grid _).zsmul_mem (E.drift_grid _ hy) _)
   (E.drift_grid _ (w.mainF hy))
 refine ⟨⟨_,h⟩,(add_sub_cancel_right ..).symm,?_⟩
 simp [pi_val,vert]
variable {U n:ℕ}
lemma pi_effect (s:r.Span U) (hn:n≤ U^2):
 Effect r.pin w.pi n r.q.val (U^60):=by rw [w.pi_eq]; exact w.frost.effect s hn
lemma corr_pow (hy:y∈ E.level J.d) (s:r.Span U) (hn:n≤ U^2):
   (r.soft n).Fr (U^80) (fun t=> w.corr y t^ w.N):=by
 obtain ⟨c,hc,fc⟩:=w.vert_grid hy
 have top:=((r.wrap₀ hy).pow w.N).div (Wrap.wrap_chi r c)
 have bot:=((w.wrap₁ hy).pow w.N).div (Wrap.wrap_chi r (w.pi c))
 have top' :=(top.fr_deep s hn (by rw [←neg_sub,←hc];exact (w.vert_deep hy).neg)).pow r.q.val
 have bot' :=bot.fr_deep s hn (by rw [←neg_sub,←fc];exact (w.vert_deep (w.mainF hy)).neg)
 have u:=s.1
 have q:=s.2.1
 have N:=w.N_spec.2.1
 have b2:U^2≤ U^10:=p83 u (by decide)
 have b1:=Nat.le_self_pow (by decide:10≠0) U
 have b:100*U^10≤ U^11:=m83 u 10
 have small:w.N*1+0+1+2+U^10+2+n*4≤ U^11:=by omega
 refine ((top'.div
   (bot'.pull ((w.pi_effect s hn).current ?_))
   (fun t=> bot.unit _)).inflate ?_).congr fun t=> ?_
 · simp only
   exact (small.trans (p83 u (by decide))).trans_lt s.2.2
 · simp only [smul_eq_mul]
   have a:=Nat.mul_le_mul q (show w.N*1+0+1+2+U^10≤ U^11 by omega)
   have c:=Nat.mul_le_mul small q
   have bb:U^12≤ U^60:=p83 u (by decide)
   rw [← pow_succ',show (11:ℕ)+1=12 by rfl] at a
   rw [← pow_succ,show (11:ℕ)+1=12 by rfl] at c
   have t:100*U^60≤ U^80:=(m83 u 60).trans (p83 u (by decide))
   omega
 · simp only [Function.comp_apply,Pi.pow_apply,corr,div_pow,w.chi_pi]
   rw [div_div_div_cancel_right₀ (pow_ne_zero _ ((Grid.chi _).ne_zero t c)),pow_right_comm]
lemma tr_bd:w.tr.natAbs^ 2≤ 4*r.q.val∧ w.tr^ 2≤ 4*(r.q.val:ℤ):=by
 have h:=(le_add_of_nonneg_right (by decide:(0:ℤ)≤ 1)).trans w.hasse
 refine ⟨?_,h⟩
 zify
 rwa [sq_abs]
lemma cross (hy:y∈ E.level J.d) (s:r.Span U) (hn:n≤ U^2)
  {h} (hh:r.Wrap 1 (w.F y) h):
  (r.soft n).Fr (U^80)
    (fun t=> h (w.bar t)/ (h (w.tr• t)* (w.lamp₁ y (w.pi t))⁻¹)):=by
 obtain ⟨a,b,p⟩:=(effect_id _).diag (w.pi_effect s hn)
 have inv:=(w.wrap₁ hy).inv
 rw [← neg_one_smul ℤ (w.F y)] at inv
 have low:2*w.tr^2*1+ ((w.tr.natAbs^2*1:ℕ):ℤ)+ 2≤ ((U^10:ℕ):ℤ):=by
  have u:=s.1
  have q:=s.2.1
  have a:=w.tr_bd.1
  have b:=w.tr_bd.2
  have m:100*U≤ U^10:=by simpa only [pow_one] using
    ((m83 u 1).trans (p83 u (by decide:1+1≤10)))
  omega
 have h:=hh.split a b (hh.pull w.tr) inv low (j:=5) (by decide)
 have hp:=p (U^10) 5
  ((Nat.pow_le_pow_right (le_trans (by decide:1≤ 100) s.1) (by decide:10≤ 10000)).trans_lt s.2.2)
  (lt_trans ((lt_of_lt_of_le (by decide:5< 100) s.1).trans_le (Nat.le_self_pow (by decide:10000≠ 0) U)) s.2.2)
 have q:=s.2.1
 have g:=Nat.le_self_pow (by decide:10≠0) U
 have l:U^10≤ U^60:=p83 s.1 (by decide)
 have k:100*U^60≤ U^80:=(m83 s.1 60).trans (p83 s.1 (by decide))
 refine ((h.pull hp).inflate (by omega)).congr fun t=> ?_
 rw [w.bar_apply]
 simp [sub_eq_add_neg]
theorem bridge (hy:y∈ E.level J.d) (s:r.Span U) (hn:n≤ U)
   {d h g} (hh:r.Wrap 1 y h) (hg:r.Wrap d (w.F y) g):
   (r.soft (24*n+n)).Fr (d+U^100)
     (fun t=> r.s^(24*n)* (h (w.bar t)/ g t)):=by
 obtain ⟨y,rfl⟩:=w.F.surjective y
 have hy:=(E.auto_level _).mp hy
 have en:24*n+n≤ U^2:=by
   rw [← Nat.succ_mul]
   change 25*n≤ _
   rw [sq]; exact Nat.mul_le_mul (le_trans (by decide:25≤ 100) s.1) hn
 have c:=w.cross hy s en hh
 have f:=(r.wrap₀ hy).pow r.q.val
 have u:=(((hh.pull w.tr).div f).div hg).fr_deep s en (w.vert_deep hy)
 have b:=recover_root (n:=n) (w.corr_bubble hy) w.vN (w.corr_pow hy s en)
 refine (((c.mul b).mul u).inflate ?_).congr fun t=> ?_
 · rw [add_comm _ d,add_assoc d,add_assoc d,add_assoc d,add_left_comm _ d]
   apply Nat.add_le_add_left
   have q:=s.2.1
   have a:=w.tr_bd.1
   have u:=s.1
   have t:=Nat.mul_le_mul_right (U^80) hn
   rw [← pow_succ',show (80:ℕ)+1=81 by rfl] at t
   have g:=Nat.le_self_pow (by decide:10≠0) U
   have l:U^10≤U^80:=p83 s.1 (by decide)
   have k:U^80≤U^81:=p83 s.1 (by decide)
   have b:100*U^81≤U^100:=(m83 s.1 81).trans (p83 s.1 (by decide))
   omega
 · simp only [Pi.mul_apply,corr]
   field_simp [hh.ne,hg.ne,(r.wrap₀ hy).ne,(w.wrap₁ hy).ne]
lemma bar_effect (s:r.Span U) (hn:n≤ U^2):
  Effect r.pin w.bar n r.q.val (U^100):=by
 have eq:w.b.size (star w.b.gen)= r.q.val:=by rw [Burst.size_star,Burst.size_gen]
 rw [←eq]
 exact w.effect s hn (eq.trans_le s.2.1)
theorem join {m k:ℤ} {i j d e l h f g}
   (hy:y∈ E.level J.d) (s:r.Span U) (hn:n≤ U)
   (hh:r.Wrap d y h) (hf:r.Wrap e (m• y) f) (hg:r.Wrap l (k• w.F y) g)
   (ilo:2*m^2*d+e+2≤ (i:ℕ)) (jlo:2*k^2*d+1+2≤ (j:ℕ))
   (hi:i< J.d^2) (hj:j< J.d^2):
   (r.quad (24*n+n)).Fr (i,j*r.q.val+l+U^110)
    (fun t=> r.s^(24*n)* (h (m• t.1+ k• w.bar t.2)/ (f t.1* g t.2))):=by
 have en:24*n+n≤ U^2:=by rw [← Nat.succ_mul]; change 25*n≤ _; rw [sq]; exact Nat.mul_le_mul (le_trans (by decide:25≤ 100) s.1) hn
 obtain ⟨a,b,p⟩:=(effect_id r.pin).pair (w.bar_effect s en)
 have hy:=(E.level _).zsmul_mem hy k
 have u:=r.wrap₀ hy
 have h₁:=(hh.split a b hf u ilo jlo).pull (p i j hi hj)
 rw [← map_zsmul] at hg
 have h₂:=w.bridge hy s hn u hg
 refine ((h₁.mul (h₂.pull (pull_snd (d:=0)).soft)).inflate ?_).congr fun t=> ?_
 · rw [Prod.mk_add_mk,mul_one,add_zero,add_zero,add_add_add_comm]
   have bd:100*U^100≤ U^110:=(m83 s.1 100).trans (p83 s.1 (by decide))
   exact ⟨le_rfl,Nat.add_le_add le_rfl (by omega)⟩
 · simp only [Pi.mul_apply,Function.comp_apply,id_eq]
   field_simp [hf.ne,hg.ne,u.ne]
end Winter
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable {ι:K →+* F} {w:ℝ} {x:Batch P K}
theorem entropy_bound [Laws P] {t:Wing} (f:t.Fly ι w x)
  (big:4* HR.rad K≤ exp w):
  t.e x≤ (w+1)/t.L:=by
 have c:=f.cubic.cap x.desk big
 rw [x.desk.H_inj x.inj,←lane_e] at c
 have e:x.e≤ ((Module.finrank ℚ K:ℕ):ℝ)* (w+1):=
  (le_of_mul_le_mul_left c (by (first | positivity | nlinarith))).trans
   (mul_le_mul_of_nonneg_left (by linarith only [rdLog_nonneg K,(div_le_one (exp_pos _)).mpr big]) (by positivity))
 unfold Wing.e
 rw [← div_div]
 exact div_le_div_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mpr
  (by rwa [mul_comm])) (Nat.cast_nonneg _)
namespace Kite
variable (k:Kite) {u:ℝ} (h:u∈ Set.Icc (0:ℝ) 1)
include h
theorem ell:
  (k.wing u).b.ell- k.base.b.ell≤ 4*k.r:=by
 have d:k.drift u≤ k.base.a* k.r:=by
  rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right k.small.1.le h.2) k.base.scale.freq.le
 have a:k.base.b.a/ (k.wing u).b.a≤ 1+ 2*k.r:=by
  apply (div_le_iff₀ (k.wing u).b.pos).mpr
  have s:=(k.wing u).fit.lower
  rw [k.a] at s
  linarith only [mul_le_mul_of_nonneg_right s k.small.1.le,d,(k.endpoints u).1]
 have b:(k.wing u).b.b/ k.base.b.b≤ 1+ 2*k.r:=by
  apply (div_le_iff₀ k.base.b.pos').mpr
  have u₀:k.base.a≤ k.base.b.b:=k.left.ge.trans k.base.b.lt.le
  linarith only [d,(k.endpoints u).2,mul_le_mul_of_nonneg_right u₀ k.small.1.le,
   mul_nonneg k.base.b.pos'.le k.small.1.le]
 unfold Band.ell
 have i:=log_le_sub_one_of_pos (div_pos k.base.b.pos (k.wing u).b.pos)
 have j:=log_le_sub_one_of_pos (div_pos (k.wing u).b.pos' k.base.b.pos')
 rw [log_div k.base.b.pos.ne' (k.wing u).b.pos.ne'] at i
 rw [log_div (k.wing u).b.pos'.ne' k.base.b.pos'.ne'] at j
 rw [log_div (k.wing u).b.pos'.ne' (k.wing u).b.pos.ne',log_div k.base.b.pos'.ne' k.base.b.pos.ne']
 linarith only [a,b,i,j]
theorem fold [Laws P] (f:(k.wing u).Fly ι w x)
   (big:4* HR.rad K≤ exp w):
   k.base.Fly ι w x∧
   k.base.cost x≤ (k.wing u).cost x+ 16*k.r*(w+1)∧
   k.base.deficit w x≤ (k.wing u).deficit w x+ 4*k.r:=by
 refine ⟨f.narrow (k.high u),?_,?_⟩
 · have q:0≤ (k.wing u).q- k.base.q∧
     (k.wing u).q- k.base.q≤ 16*k.r:=by
    rw [Wing.q_eq,Wing.q_eq,k.m,k.L,←mul_sub]
    have r:=k.bounds ⟨h.1,h.2.trans (by norm_num)⟩
    have c:(k.base.m:ℝ)/ k.base.L≤ 1:=
     (div_le_one (Nat.cast_pos.mpr (k.base.scale.pos.trans_le k.base.scale.lower))).mpr
      (by exact_mod_cast k.base.scale.lower)
    have d:=sub_nonneg.mpr r.1
    exact ⟨mul_nonneg (by positivity) d,(mul_le_of_le_one_left d c).trans (by linarith only [r.2])⟩
   have b:0≤ w+1:=by
    have:0≤ w:=by
     rw [← exp_le_exp,exp_zero]
     linarith only [big,HR.one_le_rad K]
    linarith
   have e:k.base.e x≤ w+1:=
    (entropy_bound f big).trans (div_le_self b (by
     exact_mod_cast (show 1≤ (k.wing u).L from (k.wing u).scale.pos.trans_le (k.wing u).scale.lower)))
   rw [Wing.cost,Wing.cost]
   change _≤ (k.base.h x- _* k.base.e x)+ _
   linarith only [mul_le_mul_of_nonneg_left e q.1,mul_le_mul_of_nonneg_right q.2 b]
 · suffices s:k.base.fuel K w- (k.wing u).fuel K w≤ 4*k.r by
    rw [Wing.deficit,Wing.deficit]
    change _≤ (_- k.base.e x)+ _
    nlinarith [s]
   rw [Wing.fuel,Wing.fuel,k.L,k.m]
   have b:k.base.m* ((k.wing u).b.ell- k.base.b.ell)/ ((Module.finrank ℚ K:ℕ):ℝ)/ k.base.L≤ 4*k.r:=by
    have L:0< (k.base.L:ℝ):=Nat.cast_pos.mpr (k.base.scale.pos.trans_le k.base.scale.lower)
    have m:(k.base.m:ℝ)≤ k.base.L:=by exact_mod_cast k.base.scale.lower
    have f:1≤ (finrank ℚ K:ℝ):=by exact_mod_cast (show 1≤ finrank ℚ K from Module.finrank_pos)
    rw [div_le_iff₀ L,div_le_iff₀ (zero_lt_one.trans_le f)]
    have z:=mul_nonneg (by norm_num:(0:ℝ)≤ 4) k.small.1.le
    exact (mul_le_mul_of_nonneg_left (k.ell h) (Nat.cast_nonneg _)).trans
     ((mul_comm ..).le.trans ((mul_le_mul_of_nonneg_left m z).trans
      (le_mul_of_one_le_right (mul_nonneg z L.le) f)))
   convert b using 1
   ring
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Encoder
structure Plan (K:Type) [Field K] [NumberField K] extends Design K where
 t:Wing
 C:ℝ
 D:ℝ
 B:ℝ
 g:ℝ
 soft:Bool
 abs:1≤ C
 field:1≤ D
 bound:1≤ B
 large:C≤ g
 good:toDesign.Good soft t.m t.L t.a t.b g C D B
 roomy: ∀ i,B≤ toDesign.w i
namespace Plan
variable (p:Plan K)
abbrev d:=p.toDesign
def u:=1/ (((Module.finrank ℚ K:ℕ):ℝ)* p.t.L)
def h:=p.t.a/ p.t.L
def θ:=2* p.fee
def price (i):=p.t.a* (p.band i).mu
def eps:=exp (-p.g)
def size:=log (Nat.card p.M)
def error (i):= ∑ σ,exp (-p.prec i σ)
def ideal (i):=HR.vol K (p.w i)- (p.band i).ell
def shelf (i):=p.ideal i+ 4* p.error i
def limit (i):=p.u* p.shelf i
def refCost (i):=p.h* (p.band i).target K
theorem eps_pos:0< p.eps∧ p.eps≤ 1:=⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (p.abs.trans p.large)))⟩
theorem θ_pos:0< p.θ:=mul_pos two_pos p.good.fee_pos
theorem u_pos:0< p.u:=one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)))
theorem h_pos:0< p.h:=div_pos p.t.scale.freq (Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower))
theorem price_bound (i):0< p.price i∧ p.price i≤ p.C:=by
 unfold price
 let b:=p.band i
 have c:=zero_lt_one.trans_le p.abs
 have l:=(div_le_iff₀ c).mp (p.good.lower i)
 refine ⟨mul_pos p.t.scale.freq b.mu_pos,?_⟩
 calc
  _≤ (b.a* p.C)* b.mu:=mul_le_mul_of_nonneg_right l b.mu_pos.le
  _= b.a* b.mu* p.C:=by ring
  _≤ p.C:=mul_le_of_le_one_left c.le ((band_ell b).1.trans (ell_one b (p.good.ratio i)))
theorem error_bound (i):0≤ p.error i∧ p.error i≤ ((Module.finrank ℚ K:ℕ):ℝ):=by
 constructor
 · exact Finset.sum_nonneg fun _ _=> (exp_pos _).le
 · have m:p.error i≤ ∑ _σ:Arch K,(1:ℝ):=
    Finset.sum_le_sum fun σ _=> exp_le_one_iff.mpr (by linarith only [p.good.lo i σ])
   simpa [NumberField.Embeddings.card] using m
end Plan
namespace Plan
variable (p:Plan K)
theorem errors: ∑ i,p.u* p.error i≤ p.eps:=by
 rw [←Finset.mul_sum,u]
 have b: ∑ i,p.error i≤ ((Module.finrank ℚ K:ℕ):ℝ)* p.t.L* p.eps:=p.good.errors
 rw [one_div,inv_mul_le_iff₀ (mul_pos (Nat.cast_pos.mpr Module.finrank_pos)
  (Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)))]
 exact b
theorem mass (c:ℝ):
  p.u* (((Module.finrank ℚ K:ℕ):ℝ)* p.t.L* c)= c:=by
 have d:0< ((Module.finrank ℚ K:ℕ):ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 have l:0< (p.t.L:ℝ):=Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)
 unfold u; field_simp
theorem price_eq (i):
 p.h* ((p.band i).mu/ ((Module.finrank ℚ K:ℕ):ℝ))= p.price i* p.u:=by unfold h price u; ring
theorem price_batch (i) (x:Batch P K):
  p.h* x.excess (p.band i) 1=
  p.h* x.h- p.price i* (p.u* x.e):=by
 rw [Batch.excess,Nat.cast_one,one_mul,mul_sub,←mul_assoc,p.price_eq,mul_assoc]
variable [Fintype N] [Nonempty N]
theorem emul (c:ℝ):p.t.eu K N* ((Fintype.card N:ℝ)* c)= p.u* c:=by
 rw [←mul_assoc,(p.t.per_lane N).1]; rfl
theorem hmul (c:ℝ):p.t.hu N* ((Fintype.card N:ℝ)* c)= p.h* c:=by
 rw [←mul_assoc,(p.t.per_lane (K:=K) N).2]; rfl
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
structure Gap (t s:Wing) (ε:ℝ):Prop where
 a:t.a= s.a
 m:t.m= s.m
 L:t.L= s.L
 pos:0< ε
 small:ε≤ 1
 left:s.b.a+ ε*t.a≤ t.b.a
 right:t.b.b+ ε*t.a≤ s.b.b
 price:s.p- t.p≤ 8*ε
def delay (t:Wing) (D ε:ℝ):=D* log (2*t.L/ε)
variable {t s:Wing} {D ε v:ℝ} {ι:K →+* F} [Fintype N]
namespace Gap
variable (g:Gap t s ε)
include g
theorem rate:s.q+ ε- t.q≤ 9*ε:=by
 rw [Wing.q_eq,Wing.q_eq,g.m,g.L]
 have l:0< (s.L:ℝ):=Nat.cast_pos.mpr (s.scale.pos.trans_le s.scale.lower)
 have r:s.m/(s.L:ℝ)≤ 1:=by
  rw [div_le_iff₀ l,one_mul]
  exact_mod_cast s.scale.lower
 have p:=mul_le_mul_of_nonneg_left g.price (div_nonneg (Nat.cast_nonneg s.m) l.le)
 have q:=mul_le_mul_of_nonneg_right r g.pos.le
 linarith only [p,q]
theorem delay_nonneg (d:1≤ D):0≤ delay t D ε:=by
 unfold delay
 have l:1≤ (t.L:ℝ):=by
  exact_mod_cast (show 1≤ t.L from t.scale.pos.trans_le t.scale.lower)
 apply mul_nonneg (zero_le_one.trans d)
 apply log_nonneg
 rw [le_div_iff₀ g.pos,one_mul]
 linarith only [l,g.small]
theorem eu:t.eu K N= s.low.eu K (N× Fin t.L):=by
 simp [Wing.eu,Wing.low]
 ring
theorem hu:t.hu N= s.low.hu (N× Fin t.L):=by
 simp [Wing.hu,Wing.low,g.a]
variable [Nonempty N]
theorem energy (x:Batch.On P K (N× Fin t.L)):
 t.eu K N* x.desk.e= s.low.e x.batch:=by rw [g.eu,Wing.energy]
theorem height (x:Batch.On P K (N× Fin t.L)):
 t.hu N* x.desk.ht= s.low.h x.batch:=by rw [g.hu,Wing.height]
theorem mass (y:ℝ):
  t.eu K N* ((Fintype.card (N× Fin t.L):ℝ)* (((Module.finrank ℚ K:ℕ):ℝ)* y))= y:=by
 rw [g.eu,Wing.eu_mass]
 simp [Wing.low]
theorem loss:
  t.eu K N* ((Fintype.card N:ℝ)* (t.L* ε))≤ ε:=by
 have l:0< (t.L:ℝ):=Nat.cast_pos.mpr (t.scale.pos.trans_le t.scale.lower)
 have d:1≤ (Module.finrank ℚ K:ℝ):=by
  exact_mod_cast (show 1≤ Module.finrank ℚ K from Module.finrank_pos)
 rw [Wing.eu,one_div,inv_mul_le_iff₀ (mul_pos (mul_pos (lane_pos N) (deg_cast_pos K)) l),
  ← mul_assoc]
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (lane_pos N).le d) l.le) g.pos.le
end Gap
variable [Laws P]
structure Seeder (ι:K →+* F) (t s:Wing) (D ε v:ℝ)
  (z f:Batch.On P K (N× Fin t.L)) where
 β:Type
 y:Desk P β
 p:β→ z.α× f.α
 Y:β→ N→ 𝓞 K
 up:Encoder.Upgrade (z.desk.pair f.desk) y p ((Fintype.card N:ℝ)* (t.L* ε))
 tag:Mark ι t.high t.m y Y
 cube:Cubic (t.L*v+ t.L* delay t D ε) Y
 free:Encoder.Free y (Test.exact 10 (f.signal∘ Prod.snd∘ p)+
  Test.exact (10-s.p) (z.signal∘ Prod.fst∘ p)) Y (10- (s.q+ ε))
 decode (k:Desk P β):y.Carries id k id→
  k.Vanish ((z.signal∘ Prod.fst- f.signal∘ Prod.snd)∘ p)→ k.Vanish Y→
  k.e= 0
theorem exact_via (X:α→ A) (e:A→ B) (d:ℝ):
  Test.exact d (e∘ X)≤ (Test.exact d X:Exact α):=
 Test.exact_le.mpr fun _ _ a=> congrArg e (a.eq le_rfl)
omit [Laws P] in
theorem free_weaken {x:Desk P α} {Y:α→ A} {t u:Exact α} {d:ℝ}
  (h:Encoder.Free x t Y d) (e:t≤ u):
  Encoder.Free x u Y d:=
 fun z f c k b=> h z f c k ((Test.pull_mono e _).trans b)
open Function (curry curry_injective)
theorem Gap.seed [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K]
   (g:Gap t s ε) (gate:Encoder.SeedGate P ι D) (p:0≤ v)
   {z f:Batch.On P K (N× Fin t.L)}
   (zf:s.low.Fly ι v z.batch) (ff:Cubic v f.signal):
   Nonempty (Seeder ι t s D ε v z f):=by
 let x:=z.desk.pair f.desk
 let X:=curry∘ z.signal∘ Prod.fst (β:=f.α)
 let R:=curry∘ f.signal∘ Prod.snd (α:=z.α)
 have inj:Function.Injective (fun a=> (X a,R a)):=by
   intro a b e
   exact Prod.ext (z.inj (curry_injective (Prod.mk.inj e).1))
     (f.inj (curry_injective (Prod.mk.inj e).2))
 have m:Mark ι s.b 1 z.desk z.signal:=by
   rw [←s.low_high]; exact zf.marked
 obtain ⟨β,y,r,Y,up,tag,cube,free,dec⟩:=gate _ _ _ t.scale _ _ t.fit
   (g.a.symm ▸ s.fit) ε g.pos g.small g.left g.right x X R inj
   (fun i j=> m.holds (Holds.fst ..) (i,j)) v p
   (fun _ i j=> zf.cubic _ (i,j)) (fun _ i j=> ff _ (i,j))
 refine ⟨β,y,r,Y,up,tag,cube,?_,?_⟩
 · rw [add_comm,Wing.q,Wing.p,←g.a,←g.m,←g.L]
   exact free_weaken free (add_le_add (exact_via _ curry _) (exact_via _ curry _))
 · exact fun k c h=> dec k c (h.comp curry)
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum DeskTheory
open scoped RealInnerProductSpace
namespace Stage
lemma wall_slice {K:Type} [Field K] {R:Stage K}
  (n:Normal R.S) (x:R.A)
  (h: ∀ U,IsCell U→ HBd U→
    (∃ b> 0, ∀ q∈ U,b≤ ⟪n.v,q⟫)→
    R.p.e n.f U x= 0)
  {r:ℝ} {i:R.I} (hi:R.At i r):
  Ceiling n R.p 0 (R.slice i x):=by
 let d:= |r| + 1
 have d0:d≠ 0:=by unfold d; (first | positivity | nlinarith)
 let V:=half n.f.H d∩ half (-n.f.H) d
 have plus:=isCell_half n.f.H d0
 have minus:=isCell_half (-n.f.H) d0
 have hv:IsCell V:=plus.inter minus
 have vb:V⊆ strip (-d) d:=by
  rintro q ⟨h₁,h₂⟩
  rw [mem_half,Normal.inner_horiz] at h₁
  rw [mem_half,inner_neg_left,Normal.inner_horiz] at h₂
  exact ⟨by simpa using neg_lt_neg h₂,h₁⟩
 have keep:R.p.e n.f V (R.slice i x)= R.slice i x:=by
  have dir:(hdir R.S).Same (.horiz n.f):=Normal.horiz_same ..
  have hi₁:=(hi.le x (show r< d by unfold d; linarith only [le_abs_self r]) d0).cross dir.1
  have hi₂:=(hi.ge x (show-r< d by unfold d; linarith only [neg_le_abs r]) d0).cross dir.2
  rw [← R.p.inter n.f plus minus]
  exact (congrArg _ hi₂.eq).trans hi₁.eq
 intro b hb b0
 have hc:=isCell_half (-n.v) (neg_ne_zero.mpr b0)
 have z:(-n).cut R.p (-b) (R.slice i x)= 0:=by
  rw [← keep]
  change R.p.e n.f (half (-n.v) (-b)) _= 0
  rw [R.p.inter n.f hc hv, ← R.slice_comm i _ _ (hc.inter hv) x,h,map_zero]
  · exact hc.inter hv
  · exact ⟨-d,d,Set.inter_subset_right.trans vb⟩
  · exact ⟨b,hb,fun q hq=> le_of_lt <| by simpa using hq.1⟩
 exact ⟨b0,by simpa only [z,add_zero] using n.split R.p b0 (R.slice i x)⟩
end Stage
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable (T) in
abbrev Barrier (x:Desk P α) (l:Line) (t:ℝ) (f:α→ β):=
 x.Wall (l.tilt T t).f (l.tilt T t).v f
namespace Barrier
variable [Finite β] {x:Desk P α} {v:FinPlace F}
 {l:Line} {t:ℝ} {f:α→ β}
lemma mark (h:Barrier T x l t f) (s:Station K T x v) (g:β→ K)
   {r:ℝ} {i} (hi:s.u.R.At i r):
   s.u.R.Mark l (t*r) (s.u.R.slice i (s.u.tune (g∘ f∘ s.sym))):=by
 apply (hi _).untilt
 refine Stage.wall_slice (l.tilt T t) _ ?_ hi
 intro U c b e
 let cut:=s.u.R.p.e (l.tilt T t).f U
 refine s.u.tune_rec (f∘ s.sym) (fun z=> cut z= 0) (map_zero cut) ?_ ?_ ?_ g
 · intro x y hx hy; rw [map_add,hx,hy,add_zero]
 · intro x hx k; rw [map_smul,hx,smul_zero]
 intro a _
 refine (s.u.ehear_zero ..).mpr (fun j=> ?_)
 exact (s.carry.comp f).zero _ _ c b
   (fun y=> Radio.coeff j (a y)) (h v U c b e _)
lemma slope (h:Barrier T x l t f) (s:Station K T x v) (g:β→ K):
  s.u.R.Slope l t (s.u.tune (g∘ f∘ s.sym)):=
 fun p=> h.mark s g p.loc
end Barrier
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
namespace Station
variable {x:Desk P α} {v:FinPlace F} {Ω:Type}
 (s:Station K T x v)
def Safe (g:s.Sym→ Ω):=
 ∀ f:Ω→ K,s.u.R.Rooted (s.u.tune (f∘ g))
def watch (g:s.Sym→ Ω) (hg:s.Safe g):Watch K Ω where
 R:=s.u.R
 e:=s.u.tune.comp (AlgHom.pi fun a=> Pi.evalAlgHom _ _ (g a))
 pos f:=s.u.tune_pos (f∘ g)
 root f:=hg f
end Station
variable (K T)
structure Console (x:Desk P α) where
 G:Game K
 [live:G.Live]
 base:G.Ω→ α
 section_: ∃ r,base∘ r= id
 play {a b:ℝ} {task:G.Scope→ Prop}:
  a< b→ G.Win a task→
   ∃ (β:Type) (y:Desk P β) (r:β→ G.Ω) (U:G.Scope),
   Step K T x y (base∘ r) b∧ task U∧
   ∀ v (s:Station K T y v), ∃ h,s.watch (r∘ s.sym) h∈ U
instance cabLaunchInst0701x1:(fun {t:Sort _} (_:t)=> t) (@Console.live):= @Console.live
variable (P) in
def Games:Prop:=
 ∀ {α:Type} (x:Desk P α),Nonempty (Console K T x)
variable {K T}
lemma Console.lanes {x:Desk P α} (c:Console K T x) {N:Type} [Fintype N]
   {budget:ℝ} {task:N→ c.G.Scope→ Prop}
   (h: ∀ i,c.G.Win (0.9* budget) (task i)) (hb:0< budget):
   ∃ (β:Type) (y:Desk P β) (r:β→ c.G.Ω) (U:c.G.Scope),
     Step K T x y (c.base∘ r) (Fintype.card N* budget)∧
     (∀ i,task i U)∧
     (∀ _:N, ∀ v (s:Station K T y v), ∃ h,s.watch (r∘ s.sym) h∈ U):=by
 rcases isEmpty_or_nonempty N with empty|ne
 · obtain ⟨r,e⟩:=c.section_
   exact ⟨α,x,r,∅,by rw [e,Fintype.card_eq_zero,Nat.cast_zero,zero_mul]; exact Step.refl,
     isEmptyElim,isEmptyElim⟩
 have run (s:Finset N):c.G.Win (s.card* (0.9* budget))
     (fun U=> ∀ i∈ s,task i U):=by
   classical
   induction s using Finset.induction with
   | empty=>
     simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
     exact fun p=> ⟨p,c.G.refl p,by simp⟩
   | @insert i s hi ih=>
     intro p
     obtain ⟨q,g,hq⟩:=h i p
     obtain ⟨r,e,hr⟩:=ih q
     rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
     refine ⟨r,c.G.add g e,fun U sub j hj=> ?_⟩
     rcases Finset.mem_insert.mp hj with rfl|hj
     · exact hq U (sub.trans (c.G.narrower e))
     · exact hr U sub j hj
 have win:c.G.Win (Fintype.card N* (0.9* budget)) (fun U=> ∀ i,task i U):=by
   simpa only [Finset.card_univ,Finset.mem_univ,forall_true_left] using run Finset.univ
 obtain ⟨β,y,r,U,k,t,p⟩:=c.play (b:=Fintype.card N* budget)
   (mul_lt_mul_of_pos_left (by linarith only [hb]) (Nat.cast_pos.mpr Fintype.card_pos)) win
 exact ⟨β,y,r,U,k,t,fun _=> p⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
namespace Purchase
variable {γ:Type} {d:ℝ}
section Hot
variable (z:Desk P γ) (v:FinPlace F)
def Gift (t q:Test (ports S (some v)) γ):=
 ∀ u,z.ctx.Q (some v) 0 (t+ u+ q)≤ z.ctx.Q (some v) 0 (t+u)
variable {z v} {t q r:Test (ports S (some v)) γ}
lemma Gift.add (hq:Gift z v t q) (hr:Gift z v t r):
  Gift z v t (q+r):=by
 intro u
 refine le_trans ?_ (hq u)
 rw [← add_assoc,add_assoc t u q]
 exact hr _
lemma Gift.sum {I:Type} {s:Finset I} {q:I→ Test (ports S (some v)) γ}
  (h: ∀ i,Gift z v t (q i)):Gift z v t (∑ i∈ s,q i):=by
 classical
 induction s using Finset.induction with
 | empty=> intro; simp
 | insert _ _ ne ih=> rw [Finset.sum_insert ne]; exact (h _).add ih
lemma Gift.of_le [Flow.Laws P.flow] (h:Gift z v t q) (e:r≤ q):
  Gift z v t r:=
 fun u=> (Flow.Ctx.Q_mono _ _ _ (add_le_add le_rfl e)).trans (h u)
lemma Gift.separate [Flow.Laws P.flow] {A:Type} {f:γ→ A}
  (h: ∀ a b,f a≠ f b→
   ∃ q,Gift z v t q∧ ¬ q.Agree d a b):
  Gift z v t (Test.exact d f):=by
 have:=z.finite
 let I:={p:γ× γ // f p.1≠ f p.2}
 choose q g bad using fun i:I=> h _ _ i.property
 let:=Fintype.ofFinite I
 refine (Gift.sum (s:=Finset.univ) g).of_le (Test.exact_le.mpr ?_)
 intro a b he
 by_contra ne
 exact bad ⟨(a,b),ne⟩ (he.of_le (Test.le_total q _))
lemma paid_gift [Flow.Laws P.flow] [Finite γ]
  {u:Radio K S v.1 γ} {anchor:ℝ}
  (hs:Sound z.ctx v 0 t anchor u.w)
  (hd:anchor≤ d)
  {N:Type} {y:γ→ N→ 𝓞 K}
  (hy: ∀ n,u.Paid (d-anchor) (fun a=> y a n)):
  Gift z v t (Test.exact d y):=by
 apply Gift.separate
 intro a b ne
 obtain ⟨n,hn⟩:=Function.ne_iff.mp ne
 obtain ⟨i,hi⟩:=not_forall.mp (mt Radio.coeff_ext hn)
 let f (a):=Radio.coeff i (y a n)
 have hprime:=v.1.property.one_lt
 obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (f a- f b).natAbs hprime
 let g a:=(f a:ZMod (v.1.val^ k))
 let c:Band:=⟨1,v.1.val,one_pos,by exact_mod_cast hprime⟩
 refine ⟨Test.exact d g,fun r=>
  hs.add_digit r d Classical.ofNonempty c k f (one_mul _) hd
    ((u.paid_hit ..).mp (hy n) i _),fun e=> hk.not_ge ?_⟩
 have h:((v.1.val^ k:ℕ):ℤ)∣ f a- f b:=
  (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (by rw [Int.cast_sub]; exact sub_eq_zero.mpr (e.eq le_rfl))
 exact Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi))
  (by simpa using Int.natAbs_dvd_natAbs.mpr h)
end Hot
end Purchase
namespace Station
variable {y:Desk P β} {v:FinPlace F}
def Funded (s:Station K T y v) (t:Exact β) (σ anchor:ℝ):=
 ∀ ⦃A:Type⦄ ⦃g:β→ A⦄ ⦃d:ℝ⦄,Read.exact d g∈ t→
  ∀ l:A→ 𝓞 K,s.u.Paid (σ*d-anchor) (l∘ g∘ s.sym)
end Station
namespace Purchase
open Filter
variable [Flow.Laws P.flow] [Probing P]
theorem free {y:Desk P β} {t:Exact β}
  {N:Type} {Y:β→ N→ 𝓞 K} {d:ℝ}
  (h: ∀ v (s:Station K T y v) (σ anchor:ℝ),
    0< σ→ s.Funded t σ anchor→
     ∀ n,s.u.Paid (σ*d-anchor) (fun a=> Y (s.sym a) n)):
  Free y t Y d:=by
 intro γ z f carry r hr
 have:=z.finite
 let t' :=t.pull f+ r
 refine (z.ctx.Q_mono _ _ (add_le_add (show r≤ t' from Test.snd_le) le_rfl)).trans ?_
 refine le_trans ?_ (z.ctx.Q_mono _ _ (show t'≤ r from Test.add_le.mpr ⟨hr,le_rfl⟩))
 let v:FinPlace F:=Classical.ofNonempty
 refine le_of_tendsto_of_tendsto (Probing.cold z.ctx v _ _) (Probing.cold z.ctx v _ _) ?_
 apply (eventually_gt_atTop 0).mono
 intro σ hσ
 apply div_le_div_of_nonneg_right _ hσ.le
 rw [smul_zero]
 erw [Test.add_retime (S:=t') (T:=Test.exact d (Y∘ f)) (g:=(σ* ·)),
  Test.exact_retime,map_add,widen_exact]
 let q:Test (ports S (some v)) γ:=widen (t'.retime (σ* ·))
 let anchor:=min 0 (σ*d)
 obtain ⟨w,hs⟩:=Probing.sound z.ctx v 0 q anchor (fun _=> min_le_left ..)
 let s:Station K T y v:=
  { Sym:=γ
    w:=w
    pos:=hs.forward
    sym:=f
    carry:=(carry v).trans ((hs.carry ()).comp f) }
 have bill:s.Funded t σ anchor:=by
  intro A g e read l
  have rq:Read.exact (σ*e) (g∘ f)∈ q:=by
    apply Multiset.mem_map.mpr
    refine ⟨Read.exact _ _,Test.mem_retime.mpr ?_,rfl⟩
    exact ⟨_,Test.mem_add.mpr (.inl (Test.mem_pull.mpr ⟨_,read,rfl⟩)),rfl⟩
  exact (s.u.paid_hit ..).mpr fun i label=>
    hs.exact (Test.mem_add.mpr (.inl rq)) (fun v=> Radio.coeff i (l v)) label
 have e:Gift z v q (Test.exact (σ*d) (Y∘ f)):=
  paid_gift (u:=s.u) hs (min_le_right ..) (h _ s _ _ hσ bill)
 simpa only [add_zero] using e 0
end Purchase
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable {x:Desk P α} {y:Desk P β} {v:FinPlace F}
lemma Station.vanish (s:Station K T x v) {A:Type} {f:α→ A}
  (h:x.Vanish f) (c:s.u.R.Hue):
  s.u.Frozen c (f∘ s.sym):=by
 have g:=(s.u.frozen_vanish _).mpr ((h.world v).carry (s.carry.comp f))
 intro a b blind
 refine g (fun signal quiet=> blind signal ?_)
 exact fun p=> (bot_le (a:=c.ink)) (quiet p)
lemma vanish_of [Probing P] {A:Type} {f:α→ A}
  (h: ∀ v (s:Station K T x v),s.u.Frozen s.u.zero (f∘ s.sym)):
  x.Vanish f:=
 fun v=> ((Station.home K T x v).u.frozen_vanish _).mp (h v _)
def Localized (S:Scene) (ϖ:𝓞 K):=
 ∀ {α:Type} [Finite α] (u:Radio K S two α), ∃ r,Nonempty (u.Decoder ϖ r)
lemma Step.e_zero [Probing P] {ϖ:𝓞 K}
  {cost:ℝ} {prev:β→ α} (k:Step K T x y prev cost)
  (loc:Localized S ϖ) {z:Desk P β} (hz:y.Carries id z id)
  (h: ∀ v:FinEmb F two, ∀ s:Station K T z ⟨two,v⟩,
    ∀ r (d:s.u.Decoder ϖ r),s.u.Frozen d.hue (prev∘ s.sym)):
  z.e= 0:=by
 let v:FinEmb F two:=Classical.ofNonempty
 let s:=Station.home K T z ⟨two,v⟩
 obtain ⟨r,⟨d⟩⟩:=loc s.u
 exact Probing.quiet z ⟨two,v⟩ ((d.frozen_quiet s.sym).mp
  (k.clear _ (s.post hz) d.hue (h v s r d)))
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Deck
open Brew Spectral
open scoped SumMist
lemma tight_iff (x:J.K):r.p.Tight 0 (J.incl x)↔ ‖r.emb x‖ = 1:=by
 rw [r.p.teq,← J.fin_incl r.emb]; rfl
lemma basic_tight (s t):r.p.Tight 0 (J.incl ((basic J s).read t)):=
 r.p.teq.mpr ((basic_blue J s t).unit r.clean (J.fin r.emb))
lemma fresh_psi {a} (h:Fresh J a) (ha:IsOfFinAddOrder (pr a))
  {x} (hx:pr x∈ grid J.d):r.p.Tight 0 (E.T.psi a x):=
 r.psi ((grid _).add_mem (gridL (J:=J) ⟨_,hx⟩) (E.grid_of_level h.1 ha))
  (fun e=> h.2 (by rw [← neg_eq_of_add_eq_zero_right e]; exact J.main.neg_mem (grid_main hx)))
lemma basic_den (s) {x} (hx:pr x∈ grid J.d):
  r.p.Tight 0 ((basic J s).den x):=by
 apply (r.fresh_psi (basicWeft J s).ha _ hx).mul₀ (r.fresh_psi (basicWeft J s).hb _ hx)
 all_goals
  cases s<;>
   simp only [basicWeft,primary,Weft.neg,map_zsmul,map_neg,pr_up]<;>
   first | exact J.b_tors.zsmul | exact J.b_tors.zsmul.neg
lemma tile_basic (s) (w:(Grid J.d)):
  r.page.Tile 2 (fun t=> J.incl ((basic J s).read (t+w))):=by
 refine ⟨fun t=> (r.basic_tight _ _).down,
  _,_,_,(basic J s).den_sec.translate w.val.up,(basic J s).num_sec.translate w.val.up,
  fun t x hx=> ?_⟩
 have e:pr (x+w.val.up)= (t+w).val:=by simp [hx]
 have u:=r.basic_den s (by rw [e]; exact (t+w).property)
 refine ⟨u.mul₀ (r.p.teq.mpr (OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_phase r.w _ _)), ?_⟩
 rw [←(basic J s).eval _ _ e,mul_right_comm ((basic J s).den _),mul_div_cancel₀ _ u.ne]
namespace Winter
variable {r} (w:Winter r) {U n:ℕ}
theorem probe (span:r.Span U) (hn:16*n≤ U^2)
  {α β:w.b.Order} (ha:w.b.size α≤ U) (hb:w.b.size β≤ U)
  (s) (a:(Grid J.d)) (c l m:ℕ) (bal:l*m=c*c)
  (h₁:(l^2+c^2)*2+2< J.d^2)
  (h₂:(m^2+c^2)*2+2< J.d^2):
  Prepared r 0 n
    (((l^2+c^2)*2+2)* w.b.size α+ U^100)
    (((m^2+c^2)*2+2)* w.b.size β+ U^100)
    (fun t=> (basic J s).read (c• (w.action α t.1+ w.action β t.2)+ a)):=by
 refine ⟨fun t=> (r.tight_iff _).mp (r.basic_tight ..),?_⟩
 have e: -(l:ℤ)*m+c*c=0:=by rw [neg_mul,←Int.natCast_mul,bal]; simp
 simp only [zero_add,pow_zero,one_mul,smul_add]
 simpa [Function.comp_def,Sheet.combine] using
  ((w.effect span hn ha).probe (r:=(c:ℤ)) (m:=(c:ℤ)) (l:=2)
    (w.effect span hn hb) (r.tile_basic s a) (-l) m e
    (by push_cast; rw [neg_sq]) (by push_cast; exact le_rfl) h₁ h₂)
lemma drop_repr [PlaceAPI] (a:(Grid J.d)):
   ∃ c:ℂ,r.p.B 0 c∧ ∀ t,r.page.bead (r.pin.shift a) t+ c=
    r.s* J.incl (J.drop (t+a)):=by
 refine ⟨r.s* J.incl J.float,?_,?_⟩
 · apply (r.p.ts.down.mono (by decide:(0:ℤ)≤ 1)).lmul
   rw [r.p.ble]
   exact (J.clear_float r.w).trans (by simp [Rain.w,Base.allow,E.relief_fin,r.clean])
 · intro t; rw [J.incl_drop,mul_add]
   simp [Sheet.bead,η,pin,add_assoc]
theorem tilt [PlaceAPI] (span:r.Span U)
   {α β:w.b.Order} (ha:w.b.size α≤ U) (hb:w.b.size β≤ U)
   (a:(Grid J.d)) (j:ℕ) (hj:j+16*n≤ U^2):
   Prepared r j n (U^110) (U^110)
     (fun t=> J.drop (w.action α t.1+ w.action β t.2+ a)^j):=by
 obtain ⟨c,b,e⟩:=drop_repr (r:=r) a
 refine ⟨fun t=> by rw [map_pow,norm_pow,J.drop_test _ r.test _,one_pow], ?_⟩
 have h:=(w.effect span hj ha).bead (w.effect span hj hb)
   (by exact lt_trans ((lt_of_lt_of_le (by decide:5< 100) span.1).trans_le (Nat.le_self_pow (by decide:10000≠ 0) U)) span.2.2) (r.pin.shift a)
 refine (((h.add (fr_c b)).pow j).inflate ?_).congr fun t=> ?_
 · rw [add_zero]; constructor<;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
   all_goals
     have big:100*U^100≤ U^101:=m83 span.1 100
     have inc:=Nat.le_self_pow (by decide:100≠0) U
     have lo:=Nat.le_of_add_right_le hj
     apply le_trans (Nat.mul_le_mul lo (show _≤ U^101 from ?_))
     · rw [← pow_add]; exact p83 span.1 (by decide)
     · omega
 · simp only [map_pow,Pi.pow_apply,Pi.add_apply,e,mul_pow]
end Winter
def Tinge (d:ℕ) (y:Pt) (f:(Grid J.d)→ J.K):=r.Wrap d y (J.incl∘ f)
lemma tinge_gate {c:ℕ} {y:Z} (hy:pr y∈ E.level J.d) (hc:c∣ J.d):
  r.Tinge (c^2) (pr y) (J.gate c y):=by
 have hy:=local_main hy
 let z:=(J.d/c)• y
 have hz:pr z∈ J.full:=by rw [map_nsmul]; exact J.full.nsmul_mem (J.main_full hy) _
 have cz:c• z= J.d• y:=by rw [←mul_smul,Nat.mul_div_cancel' hc]
 refine ⟨fun t=> (r.tight_iff _).mpr ((J.gate_stamp c hy t).unit r.test _),
  y,_,_,_,rfl,((E.T.sec_psi (-J.b.up)).pull c).adjust (by simp) rfl,
  ((E.T.sec_psi (z-J.b.up)).pull c).adjust (by simp)
    (by rw [smul_sub,natCast_zsmul,cz,smul_neg]; rfl),
  fun t x hx=> ?_⟩
 have e:pr (c• x)= c• t.val:=by simp [hx]
 have g:pr (c• x)∈ grid J.fullN:=e.symm ▸ (grid _).nsmul_mem (gridL t) _
 have u:r.p.Tight 0 (E.T.psi (-J.b.up) (c• x)):=by
  apply r.psi<;> rw [map_neg,pr_up]
  · exact (grid _).add_mem g ((grid _).neg_mem J.b_full_grid)
  · rw [e,Ne,add_neg_eq_zero]
    exact fun k=> J.b_not_main (k ▸ J.main.nsmul_mem (J.grid_main t) _)
 rw [natCast_zsmul]
 refine ⟨u,?_⟩
 rw [Function.comp_apply,Job.gate,←e,J.lamp_pr,J.incl_candle hz (E.grid_level _ g),
  mul_div_cancel₀ _ u.ne]
variable {r}
lemma Tinge.drift {y d f} (h:r.Tinge d y f) (c:(Grid J.d)):
  r.Tinge d (y+c.val) (fun t=> f t* J.bow t c):=by
 simpa [Tinge,Function.comp_def,Job.incl_bow] using Wrap.mul h (Wrap.wrap_chi r c)
lemma tinge_one (r:Rain J):r.Tinge 0 0 (fun _=> 1):=by
 unfold Tinge; simp only [Function.comp_def,map_one]
 exact Wrap.const r.p.t1
lemma Tinge.tight {d y f} (h:r.Tinge d y f) (t): ‖r.emb (f t)‖ = 1:=
 (r.tight_iff _).mp (Wrap.unit h t)
theorem Winter.pair (w:Winter r) {m k:ℤ} {i j d e l h f g y U n}
  (hy:y∈ E.level J.d) (s:r.Span U) (hn:16*n≤ U)
  (hh:r.Tinge d y h) (hf:r.Tinge e (m• y) f) (hg:r.Tinge l (k• w.F y) g)
  (ilo:2*m^2*d+e+2≤ (i:ℕ)) (jlo:2*k^2*d+1+2≤ (j:ℕ))
  (hi:i< J.d^2) (hj:j< J.d^2):
  Prepared r (384*n) n i (j*r.q.val+l+U^110)
   (fun t=> h (m• t.1+ k• w.bar t.2)/ (f t.1* g t.2)):=by
 refine ⟨fun t=> by simp [hh.tight,hf.tight,hg.tight],?_⟩
 rw [show 384*n= 24*(16*n) by omega]
 simp only [map_div₀,map_mul]
 unfold Tinge at hh hf hg
 have p:=w.join hy s hn hh hf hg ilo jlo hi hj
 exact p
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
def depth:=p.fee/ p.t.a
def rate:=wt K* (2* p.depth)
def parcel (j) (m:N→ p.M):=p.post j∘ m
def cue (σ:Arch K):=p.parcel (N:=N) (p.owner σ)
def ticket (ι:K →+* F) (msg:α→ N→ p.M):Ticket F α:=
 fun σ=> Test.exact p.depth (p.cue (σ.comp ι)∘ msg)
theorem depth_pos:0< p.depth:=
 div_pos p.good.fee_pos p.t.scale.freq
theorem postage_eq:p.h* p.rate= p.u* p.θ:=by
 unfold h rate wt depth u θ
 have a:0< p.t.a:=p.t.scale.freq
 field_simp
theorem parcels:Function.Bijective (fun m:N→ p.M=> fun j=> p.parcel j m):=by
 constructor
 · intro x y e
   exact funext fun l=> p.equiv.1 (funext fun j=> congrFun (congrFun e j) l)
 · intro f
   choose m h using fun l=> p.equiv.2 (fun j=> f j l)
   exact ⟨m,funext fun j=> funext fun l=> congrFun (h l) j⟩
theorem addresses (f:p.J→ ℝ): ∑ σ,f (p.owner σ)= 2* ∑ j,f j:=by
 classical
 rw [←Fintype.sum_fiberwise p.owner,Finset.mul_sum]
 refine Finset.sum_congr rfl fun j _=> ?_
 rw [Finset.sum_congr rfl (g:=fun _=> f j) (fun σ _=> congrArg f σ.property),
  Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,p.pair,nsmul_eq_mul]
 norm_num
theorem refund [Laws P] (ι:K →+* F) (msg:α→ N→ p.M):
   Refundable P msg (p.ticket ι msg) p.rate:=by
 classical
 let pay (j i:p.J):=if i= j then p.depth else 0
 intro β y q
 refine Refundable.assemble p.parcel p.parcels.1
   (fun j σ=> pay j (p.owner (σ.comp ι))) ?_ ?_ ?_ y q
 · intro j σ
   unfold pay; split
   · exact p.depth_pos.le
   · exact le_rfl
 · intro j
   refine (GScan.wt_base ι (fun σ=> pay j (p.owner σ))).trans ?_
   rw [addresses]
   simp [pay,rate]
 · intro j σ
   by_cases h:p.owner (σ.comp ι)= j
   · subst j; right; simp [pay,ticket,cue]
   · exact .inl (ite_eq_right h)
variable [Fintype N]
theorem log_card:log (Nat.card (N→ p.M))= (Fintype.card N:ℝ)* p.size:=by
 rw [Nat.card_fun,Nat.cast_pow,log_pow,Nat.card_eq_fintype_card,size]
theorem cue_cost:
   ∑ σ,Config.rangeLog (p.cue (N:=N) σ)= 2* ((Fintype.card N:ℝ)* p.size):=by
 let f (m:N→ p.M) (j):Set.range (p.parcel j):=⟨_,m,rfl⟩
 have bij:Function.Bijective f:=by
   constructor
   · intro x y e
     exact p.parcels.1 (funext fun j=> congrArg Subtype.val (congrFun e j))
   · intro z
     obtain ⟨m,h⟩:=p.parcels.2 (fun j=> (z j).val)
     exact ⟨m,funext fun j=> Subtype.ext (congrFun h j)⟩
 refine (p.addresses (fun j=> Config.rangeLog (p.parcel (N:=N) j))).trans ?_
 rw [←p.log_card,Nat.card_congr (Equiv.ofBijective f bij),Nat.card_pi,Nat.cast_prod,log_prod]
 · rfl
 · intro j _; exact_mod_cast Nat.card_pos.ne'
theorem postage_units [Nonempty N]:p.t.hu N* p.rate= p.t.eu K N* p.θ:=by
 apply mul_right_cancel₀ (lane_pos N).ne'
 rw [mul_assoc,mul_assoc,mul_comm p.rate,mul_comm p.θ,p.hmul,p.emul,p.postage_eq]
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Analytic Filter
namespace Plan
variable (p:Plan K)
def room (i:p.I) (σ):=p.w i+ 2* exp (-p.prec i σ)
def wall (i:p.I):=p.w i+ p.B+ 1
variable [Fintype N]
def Fits (i) (X:α→ N→ 𝓞 K):=
 ∀ a σ,RMS (fun l=> har σ (X a l)) (exp (p.room i σ))
def Noise (i:p.I) (X:α→ N→ 𝓞 K):=
 (∀ a σ,RMS (fun l=> har σ (X a l)) (exp (p.w i)))∧ Cubic (p.wall i) X
variable {p} {i:p.I} {X:α→ N→ 𝓞 K}
theorem Noise.comp (h:p.Noise i X) (q:β→ α):p.Noise i (X∘ q):=
 ⟨fun _=> h.1 _,h.2.comp q⟩
theorem Noise.fits (h:p.Noise i X):p.Fits i X:=
 fun a σ=> (h.1 a σ).mono (exp_le_exp.mpr (by unfold room; exact le_add_of_nonneg_right (by positivity)))
theorem Noise.close (h:p.Noise i X) {Y:α→ N→ 𝓞 K}
  (c: ∀ a l (σ:Arch K), ‖σ (↑(Y a l- X a l):K)‖ ≤ exp (p.w i- p.prec i σ)):
  p.Fits i Y:=by
 intro a σ
 have b:exp (p.w i)+ 2* exp (p.w i- p.prec i σ)≤ exp (p.room i σ):=by
  rw [room,exp_add,sub_eq_add_neg,exp_add]
  nlinarith [add_one_le_exp (2* exp (-p.prec i σ)),exp_pos (p.w i)]
 refine ((h.1 a σ).close (by positivity) ?_).mono b
 intro l
 rw [←map_sub,Real.norm_eq_abs]
 nlinarith [abs_har_le σ (Y a l- X a l),c a l σ]
variable (p) (P)
def Comfortable (ι:K →+* F):=
 ∀ m:ℕ,m= 0∨ m= 1→ ∃ T:ℝ,0≤ T∧ Caps P ι m T∧
  (∀ i,T* exp (-p.w i)≤ exp (-p.B))
theorem eventually_comfortable [IsGalois ℚ K] [Destruction P] (ι:K →+* F) (B:ℝ):
   ∃ W:ℝ, ∀ p:Plan K,p.B= B→ (∀ i,W≤ p.w i)→ p.Comfortable P ι:=by
 obtain ⟨T,h,c⟩:=Destruction.caps (P:=P) ι 0
 obtain ⟨T',h',c'⟩:=Destruction.caps (P:=P) ι 1
 obtain ⟨W,b⟩:=eventually_atTop.mp
   ((eventually_small T (exp_pos (-B))).and (eventually_small T' (exp_pos (-B))))
 refine ⟨W,?_⟩
 rintro p rfl hw m (rfl|rfl)
 · exact ⟨_,h,c,fun i=> (b _ (hw i)).1⟩
 · exact ⟨_,h',c',fun i=> (b _ (hw i)).2⟩
variable {p} {P} {ι:K →+* F}
private theorem room_sum (p:Plan K) (i:p.I) {T:ℝ} (ht:0≤ T)
  (b:T* exp (-p.w i)≤ exp (-p.B)):
  ∑ σ,(p.room i σ+ T* exp (-p.room i σ)+ HR.gaussianVol- rdLog K/ 2)≤
  p.shelf i+ (p.band i).ell:=by
 have e:p.shelf i+ (p.band i).ell=
   ∑ σ,((p.w i+ HR.gaussianVol- rdLog K/ 2)+ 4* exp (-p.prec i σ)):=by
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,NumberField.Embeddings.card,
   nsmul_eq_mul,←Finset.mul_sum,shelf,error,ideal,HR.vol]
  ring
 rw [e]
 refine Finset.sum_le_sum fun σ _=> ?_
 have step:T* exp (-p.room i σ)≤ exp (-p.prec i σ):=by
  refine ((mul_le_mul_of_nonneg_left ?_ ht).trans b).trans
   (exp_le_exp.mpr (neg_le_neg (p.good.hi i σ)))
  exact exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (by positivity)))
 unfold room at*
 linarith only [step,exp_pos (-p.prec i σ)]
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N]
variable (c:p.Comfortable P ι) {x:Desk P α}
include c
private theorem Comfortable.both {m:ℕ} (hm:m= 0∨ m= 1)
  (f:p.Fits i X) (tag:Mark ι (p.band i) m x X):
  x.H X≤ (Fintype.card N:ℝ)* (p.shelf i+ (p.band i).ell- m* (p.band i).ell):=by
 obtain ⟨T,h,a,b⟩:=c m hm
 obtain ⟨y,o,_,vals⟩:=x.image_batch X
 have fit:p.Fits i y.signal:=by
  intro s; obtain ⟨r,e⟩:=vals s; rw [e]; exact f r
 rw [←div_le_iff₀' (lane_pos N),←o.e]
 exact (a.rms _ _ (p.good.ratio i) (o.tagged tag) _ fit).trans
  (sub_le_sub (room_sum p i h (b i)) le_rfl)
theorem Comfortable.marked (f:p.Fits i X) (tag:Mark ι (p.band i) 1 x X):
 x.H X≤ (Fintype.card N:ℝ)* p.shelf i:=by simpa using c.both (.inr rfl) f tag
theorem Comfortable.plain (f:p.Fits i X):
  x.H X≤ (Fintype.card N:ℝ)* (p.shelf i+ (p.band i).ell):=by
 have tag:Mark ι (p.band i) 0 x X:=by
  intro j v G b _
  have h {R:Type 1} [CommSemiring R] (I:Ideal R) (y:R):y∈ I^ 0:=by simp
  unfold Spectrum.World.Tag; exact h _ _
 simpa using c.both (.inl rfl) f tag
theorem Comfortable.cap (f:p.Fits i X) (tag:Mark ι (p.band i) 1 x X):
  p.t.eu K N* x.H X≤ p.limit i:=by
 rw [limit,←p.emul (N:=N)]
 exact mul_le_mul_of_nonneg_left (c.marked f tag) (p.t.eu_pos (K:=K) N).le
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable [Laws P] {t s:Wing} {D ε v:ℝ} {ι:K →+* F} [Fintype N]
variable {z f:Batch.On P K (N× Fin t.L)} {x:Batch.On P K N}
namespace Seeder
variable (a:Seeder ι t s D ε v z f)
def rig:Rig P (N→ 𝓞 K) Unit (N× Fin t.L→ 𝓞 K):=
 equip a.up a.Y (Refundable.zero (f.signal∘ Prod.snd)) (fun _=> z.signal∘ Prod.fst) (by
  intro _ _ e
  exact Prod.ext (z.inj (congrFun (Prod.mk.inj e).2 ())) (f.inj (Prod.mk.inj e).1))
theorem low:Holds z.desk a.y (Prod.fst∘ a.p):=
 (Holds.fst ..).comp (upgrade_holds a.up)
theorem filler:Holds f.desk a.y (Prod.snd∘ a.p):=
 (Holds.snd ..).comp (upgrade_holds a.up)
theorem liquid:a.rig.y.liquid a.rig.ticket≤ z.desk.ht+ f.desk.ht:=
 (a.up.liquid 0).trans (z.desk.ht_pair f.desk)
variable [Nonempty N] (g:Gap t s ε)
include g
theorem entropy:
  s.low.e f.batch+ s.low.e z.batch≤ t.eu K N* a.y.e+ ε:=by
 have h:=mul_le_mul_of_nonneg_left a.up.loss (t.eu_pos (K:=K) N).le
 rw [Desk.e_pair,mul_sub,mul_add,g.energy,g.energy] at h
 nlinarith [h,g.loss (K:=K) (N:=N)]
theorem mail:
  t.eu K N* a.rig.y.H a.rig.mail≤ s.low.e f.batch:=by
 rw [←g.energy,←f.desk.H_inj f.inj]
 exact mul_le_mul_of_nonneg_left (a.filler.bound f.signal) (t.eu_pos (K:=K) N).le
theorem sensors (i):
  t.eu K N* a.rig.y.H (a.rig.sensor i)≤ s.low.e z.batch:=by
 rw [←g.energy,←z.desk.H_inj z.inj]
 exact mul_le_mul_of_nonneg_left (a.low.bound z.signal) (t.eu_pos (K:=K) N).le
def bid (hf:f.desk.ht= 0):
  Bid a.rig (t.eu K N) (t.hu N) (s.q+ ε) 10 0 ε (s.low.cost z.batch) where
 M:=s.low.e f.batch
 v _:=s.low.e z.batch
 θ:=0
 p _:=s.p
 r _:=0
 units:=⟨t.eu_pos (K:=K) N,t.hu_pos N,by norm_num,le_rfl⟩
 postage:=by change _* 0= _; simp
 spread:=le_rfl
 prices _:=(price s).2.1.trans (by norm_num)
 mail:=a.mail g
 sensors i _ _ _ hs:=
  (mul_le_mul_of_nonneg_left (hs.holds.bound (a.rig.sensor i)) (t.eu_pos (K:=K) N).le).trans (a.sensors g i)
 entropy:=by rw [Fintype.sum_unique]; exact a.entropy g
 liquid:=by
  rw [Fintype.sum_unique,Wing.cost,Wing.low_q]
  apply (mul_le_mul_of_nonneg_left a.liquid (t.hu_pos N).le).trans
  rw [hf,add_zero,g.height]
  exact le_of_eq (by ring)
 free:=Or.inr ⟨by linarith only [g.small,(Protocols.rate s).2,(price s).2.1],by rw [Rig.test,Fintype.sum_unique]; exact a.free,
  cold_cap (by norm_num) (by intro; linarith only [(price s).2.1]) (t.eu_pos (K:=K) N).le
   (a.mail g) (a.sensors g) le_rfl⟩
theorem income (cz:Cubic v z.signal) (cf:Cubic v f.signal)
  (big:4* HR.rad K≤ exp v)
  (full:f.desk.e= (Fintype.card (N× Fin t.L):ℝ)* log (chest K v).card):
  s.low.e z.batch≤ t.eu K N* a.y.H a.Y+ 4:=by
 let X:=(z.signal∘ Prod.fst- f.signal∘ Prod.snd)∘ a.p
 let r:=a.y.reveal X
 have decode:r.k.H a.Y= r.k.e:=
  full_signal fun k c=>
   a.decode k (r.kernel.carry.trans c)
    (r.kernel.vanish.carry (c.comp X))
 have lo:a.y.e- a.y.H X≤ a.y.H a.Y:=by
  rw [←r.kernel.e,←decode]
  exact r.holds.bound a.Y
 have nn:=(t.eu_pos (K:=K) N).le
 have cx:Cubic (v+1) X:=by
  unfold X; rw [sub_eq_add_neg]
  have twice:exp v+ exp v≤ exp (v+ 1):=by
   rw [exp_add, ← two_mul,mul_comm 2]
   exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (1:ℝ)]) (exp_pos _).le
  exact ((cz.comp _).add (cf.comp _).neg twice).comp _
 have b:4* HR.rad K≤ exp (v+1):=big.trans (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))
 have loss:t.eu K N* a.y.H X≤ v- rdLog K/2+ 2:=by
  apply (mul_le_mul_of_nonneg_left (cx.cap a.y b) nn).trans
  rw [g.mass]
  linarith only [(div_le_one (exp_pos _)).mpr b]
 have orig:v- rdLog K/2- 1≤ s.low.e f.batch:=by
  have i:((Module.finrank ℚ K:ℕ):ℝ)* (v- rdLog K/2- 1)≤ log (chest K v).card:=by
   have d:4* HR.rad K/ exp v≤ 1:=(div_le_one (exp_pos _)).mpr big
   linarith only [mul_le_mul_of_nonneg_left d (deg_cast_pos K).le,(abs_le.mp (chest_exp big).2).1]
  have h:=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left i (lane_pos (N× Fin t.L)).le) nn
  rwa [g.mass,←full,g.energy] at h
 linarith only [mul_le_mul_of_nonneg_left lo nn,loss,orig,a.entropy g,g.small]
theorem recover [Spectrum.WAPI] [IsGalois ℚ K] (fz:s.low.Fly ι v z.batch)
   (hf:f.desk.ht= 0) (j:Swap x.desk x.signal a.rig) (i:Unit):
   ∃ l∈ s.low.lot P ι v,
    l.x≤ (a.bid g hf).credit i (j.shot i)+ ε∧
    l.d≤ s.low.deficit v z.batch+ t.gain x a.rig+ ε:=by
 let Y:=a.rig.sensor i∘ Prod.snd (α:=x.α)
 have m:Mark ι s.low.high s.low.m (j.shot i).pre Y:=
   fz.marked.holds (a.low.comp (j.standby i).holds)
 have c:Cubic v Y:=fz.cubic.comp (Prod.fst∘ a.p∘ Prod.snd)
 obtain ⟨u,fu,e,h⟩:=Wing.cash_out m c (j.shot i).reveal g.pos
 rw [←g.eu] at e
 rw [←g.hu] at h
 change s.low.e u= t.eu K N* (j.shot i).e at e
 change s.low.h u≤ t.hu N* (j.shot i).r+ ε at h
 refine ⟨_,⟨u,fu,rfl⟩,?_,?_⟩
 · change s.low.cost u≤ _
   rw [Wing.cost,e,s.low_q,Bid.credit,zero_mul,add_zero]
   change _≤ _- s.p* _- 0+ ε
   nlinarith [h]
 · have loss:=(a.bid g hf).cap j (t.gain_eq x a.rig) i
   unfold Bid.loss at loss
   change s.low.e z.batch- _≤ _ at loss
   change s.low.deficit v u≤ _
   unfold Wing.deficit
   nlinarith [loss,e]
end Seeder
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
structure Debit (x:Desk P α) (y:Desk P β) (prev:β→ α) (cost:ℝ):
  Prop where
 dom:y.Dom prev x id
 carry:x.Carries id y prev
 liquid (t:Ticket F α):y.liquid (fun σ=> (t σ).pull prev)≤ x.liquid t
 loss:x.e- y.e≤ cost
namespace Debit
variable {x:Desk P α} {y:Desk P β} {prev:β→ α} {a b:ℝ}
lemma mono (h:Debit x y prev a) (le:a≤ b):Debit x y prev b:=
 { h with loss:=h.loss.trans le }
lemma post {z:Desk P β} (h:Debit x y prev a) (g:Debit y z id b):
  Debit x z prev (a+b) where
 dom:=(g.dom.comp prev).trans h.dom
 carry:=h.carry.trans (g.carry.comp prev)
 liquid t:=by
  refine le_trans ?_ (h.liquid t)
  simpa only [Test.pull_id] using g.liquid (fun σ=> (t σ).pull prev)
 loss:=by linarith only [g.loss,h.loss]
lemma step (h:Debit x y prev a)
   (clear: ∀ v (s:Station K T y v) (h:s.u.R.Hue),
    s.u.Frozen h (prev∘ s.sym)→ s.u.Frozen h s.sym):
   Step K T x y prev a:=
 { h with clear:=clear }
lemma vertical {z:Desk P α} (h:Debit x z id a):
  Step K T x z id a:=
 h.step (fun _ _ _=> id)
lemma flank [Angular P] (x:Desk P α) (G:Frame S) (n:G.M) (hn:n≠ 0)
  (f:α→ β):
  ∃ y,Debit x y id (flankFee G n* Config.rangeLog f)∧ y.Wall G n f:=by
 obtain ⟨y,h⟩:=Angular.flank x G n hn f
 refine ⟨y,{h with liquid:=fun t=> ?_},h.wall⟩
 simp only [Test.pull_id]
 exact h.liquid t
lemma fresh [Grading P] (x:Desk P α)
   (γ:Type) [Finite γ] [Nonempty γ]:
   ∃ y:Desk P (γ× α),Debit x y Prod.snd (-log (Nat.card γ)):=by
 obtain ⟨p,e,ht⟩:=Grading.fresh (P:=P) γ
 let c:=p.ctx.prod x.ctx
 obtain ⟨y,h⟩:=Grading.merge c
 refine ⟨y, ?_,h.carry (.inr ()), ?_, ?_⟩
 · refine (h.dom _).trans ⟨fun a _=> ⟨a,rfl⟩, ?_⟩
   intro z _ f
   exact ((p.ctx.ent_assoc x.ctx z (fun t=> f t.2.1 t.2.2)).trans <|
    p.ctx.ent_prod_snd (x.ctx.prod z) (fun a=> f a.1 a.2)).le
 · intro t
   let r: ∀ i:c.I,Ticket F (c.desk i).1:=Sum.rec (fun _=> 0) (fun _=> t)
   have:=h.liquid r
   have calcSum (f:c.I→ Exact c.Ω):
     ∑ i,f i= f (.inl ())+ f (.inr ()):=by
    rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique]
   rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique] at this
   simp only [calcSum] at this
   change y.liquid (fun w=> (0:Exact (γ× α))+ (t w).pull Prod.snd)≤ p.ht+ x.liquid t at this
   simpa only [ht,zero_add] using this
 · have:y.e= p.e+ x.e:=(h.H id).trans (p.ctx.ent_prod x.ctx id id)
   rw [this,e]; (first | positivity | nlinarith)
end Debit
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable {ϖ:𝓞 K} [PrismAPI] [Laws P]
lemma Games.seed (games:Games K T P) (ι:K →+* F)
   (fuel:Crown.Fuel ϖ) {D:ℝ} (hD:fuel.B≤ D) (loc:Localized S ϖ):
   SeedGate P ι D:=by
 intro m L a hs b c fb fc ε hε h1 lo hi α N _ x X R inj tags w _ cx cr
 obtain ⟨g⟩:=games x
 let input (S:α→ N→ Fin L→ 𝓞 K) (n:N) (i:Fin L):=
   fun t=> S (g.base t) n i
 have hl:=hs.pos.trans_le hs.lower
 obtain ⟨β,y,r,U,k,task,see⟩:=g.lanes (fun n:N=>
   fuel.seed g.G hs hε h1 hD (x:=input X n) (p:=input R n)
     (fun _ _=> cx _ _ _) (fun _ _=> cr _ _ _)) (mul_pos (by positivity) hε)
 choose tape cube result using task
 let prev:=g.base∘ r
 let Y t n:=tape n (r t)
 have played (v) (s:Station K T y v) (n:N):
     s.u.Seeded ϖ m ε (fun i t=> X (prev (s.sym t)) n i)
      (fun i t=> R (prev (s.sym t)) n i) (fun t=> Y (s.sym t) n):=by
   obtain ⟨root,mem⟩:=see n v s
   exact result n _ mem
 have routed v s n:=(played v s n).routed hs fb fc hε h1 lo hi
 refine ⟨β,y,prev,Y,k.upgrade, ?_,fun t n=> cube n (r t), ?_, ?_⟩
 · intro n
   refine tag_home (T:=T) (fun v=> ?_)
   let s:=Station.home K T y v
   exact (routed v s n).tag (fun i=> (s.post k.carry).tagged (tags n i))
 · refine Purchase.free (T:=T) ?_
   intro v s σ anchor hσ funded n
   refine (routed v s n).paid rfl hσ.le _ _ ?_ ?_
   · intro i
     exact funded (g:=R∘ prev) (by simp) (fun a=> a n i)
   · intro i
     exact funded (g:=X∘ prev) (by simp) (fun a=> a n i)
 · intro z hz tie gone
   apply k.e_zero loc hz
   intro v s _ dec
   have both n:=(played _ (s.post hz) n).collapse dec
     (fun i=> (s.vanish tie dec.hue).comp (fun a=> a n i))
     ((s.vanish gone dec.hue).comp (fun a=> a n))
   intro t t' blind
   exact inj (Prod.ext
     (funext fun n=> funext fun i=> (both n i).2 blind)
     (funext fun n=> funext fun i=> (both n i).1 blind))
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally Zeta
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
 {S:Scene} {P:Setup F S}
def baseW (K:Type) [Field K] [NumberField K] (w:ℝ):=
 d K* (w- rdLog K/2)
structure CoarseItem (ι:K →+* F) (C w i:ℝ) (n:ℕ)
  (A:Band) (x:Batch P K):Prop where
 close:Close A i
 cube:x.Cube (w+i)
 tag:x.Tagged ι (shift A i) n
 entropy:baseW K (w+i)- n* (shift A i).ell- exp (-i)≤ x.e
 excess:x.excess (shift A i) n≤ C* n^2* exp (-i)* i
variable {ι:K →+* F}
lemma items (h:Coarse P ι):
   ∃ C L:ℝ,0≤ C∧ 2≤ L∧ ∀ i≥ L, ∀ n,Dyad i n→
    ∀ᶠ w in atTop, ∃ A, ∃ x:Batch P K,CoarseItem ι C w i n A x:=by
 obtain ⟨C,h⟩:=h
 obtain ⟨L,h⟩:=eventually_atTop.1 ((eventually_ge_atTop 2).and h)
 refine ⟨|C|,L,abs_nonneg _,(h L le_rfl).1,?_⟩
 intro i hi n hn
 filter_upwards [(tendsto_atTop_add_const_right _ i tendsto_id).eventually
   ((h i hi).2 n hn.1 hn.2.1 hn.2.2)] with w hw
 obtain ⟨B,x,ha,hb,c,t,e,f⟩:=hw
 refine ⟨shift B (-i),x,close_shift ha hb,c, ?_, ?_, ?_⟩<;>
   rw [shift_comp,add_neg_cancel,shift_zero]
 · exact t
 · exact e
 · have:0≤ i:=by nlinarith [(h i hi).1]
   exact f.trans (by gcongr; exact le_abs_self _)
def dev (w:ℝ) (x:Batch P K):=1+ |x.e- d K* w|
lemma dev_ge (w:ℝ) (x:Batch P K):1≤ dev w x:=le_add_of_nonneg_right (abs_nonneg _)
def guardFee (K:Type) [Field K] [NumberField K] (C D M:ℝ):=
 d K* C+ D* (1+ d K+ d K* |rdLog K|)+ D*M*(1+2*d K)
def debited (A:Band) (n:ℕ) (U:ℝ):=
 n* A.ell* (U- south n A)
private lemma balance81 (x:Batch P K) (A:Band) (n:ℕ) (U:ℝ):
  d K* point (U/d K) x= d K* x.excess A n- (U- south n A)*x.e:=by
 have p:=(d_pos K).ne'
 change d K*(x.h- U/d K*x.e)= d K*(x.h- south n A/d K*x.e)- _
 field_simp
 <;> ring
lemma low_price (x:Batch P K) (A:Band) (n:ℕ) (U:ℝ) (h:south n A≤ U):
  d K* point (U/d K) x- debited A n U≤
   d K* x.excess A n- (U- south n A)* x.e:=by
 rw [balance81 x A n]
 exact sub_le_self _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A.ell_pos.le) (sub_nonneg.mpr h))
variable {C D M w:ℝ} {m:ℝ→ ℕ} {t:Finset ℝ} {a:ℝ→ ℝ}
lemma high_price (hc:0≤ C)
  {i:ℝ} {A:Band} {x:Batch P K} (z:Batch P K)
  (hi:1≤ i) (hm:0< m i)
  (item:CoarseItem ι C w i (m i) A x) (hs:Shelf D A)
  (U:ℝ) (lo:south (m i) (shift A i)≤ U) (hi' :U≤ D*M):
  d K* (point (U/d K) x+ U/d K* paid K w i)- debited (shift A i) (m i) U≤
    south (m i) (shift A i)* z.e+ guardFee K C D M* dev w z* (amp m i^ 2* i):=by
 let s:=south (m i) (shift A i)
 let T:=dev w z* (amp m i^ 2* i)
 have dpos:=d_pos K
 have sn:0≤ s:=south_nn ..
 have dge:=dev_ge w z
 have ip:0≤ i:=zero_le_one.trans hi
 have ap:=sq_nonneg (amp m i)
 have tp:amp m i^ 2* i≤ T:=
  le_mul_of_one_le_left (mul_nonneg ap ip) dge
 have hdist:baseW K (w+i)- z.e≤
    (1+ d K+ d K* |rdLog K|)* (dev w z* i):=by
  have a:dev w z≤ dev w z* i:=le_mul_of_one_le_right (zero_le_one.trans dge) hi
  have b:i≤ dev w z* i:=le_mul_of_one_le_left ip dge
  have c:d K*w-z.e≤ dev w z:=by unfold dev; linarith only [neg_le_abs (z.e-d K*w)]
  unfold baseW
  linarith only [a,c,mul_le_mul_of_nonneg_left b dpos.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (rdLog K)) dpos.le,
    le_mul_of_one_le_right (mul_nonneg dpos.le (abs_nonneg (rdLog K))) (hi.trans b),
    mul_nonneg dpos.le (abs_nonneg (rdLog K))]
 have h₁:s* baseW K (w+i)≤
    s* z.e+ D* (1+ d K+ d K* |rdLog K|)* T:=by
  rw [← sub_le_iff_le_add', ← mul_sub]
  refine (mul_le_mul_of_nonneg_left hdist sn).trans ?_
  have h:=mul_le_mul_of_nonneg_right (hs.south_sq m i)
    (show 0≤ (1+ d K+ d K* |rdLog K|)* (dev w z* i) from
     mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans dge) ip))
  unfold T
  convert h using 1<;> ring
 have h₂:(U-s)*exp (-i)+ U*(2*d K)*exp (-i)≤ D*M*(1+2*d K)*T:=by
  have e:exp (-i)≤ T:=by
    refine le_trans ?_ tp
    rw [amp_sq]
    have a:(1:ℝ)≤ m i:=by exact_mod_cast hm
    exact (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ a)).trans
     (le_mul_of_one_le_right (by positivity) hi)
  have u:=(sn.trans lo).trans hi'
  have v:0≤ 1+2*d K:=by positivity
  linarith only [mul_nonneg sn (exp_pos (-i)).le,
    mul_le_mul_of_nonneg_right hi' (mul_nonneg v (exp_pos (-i)).le),
    mul_le_mul_of_nonneg_left e (mul_nonneg u v)]
 have e:x.excess (shift A i) (m i)≤ C*T:=by
  refine item.excess.trans ?_
  rw [mul_assoc C, ← amp_sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left tp hc
 have bound:=mul_le_mul_of_nonneg_left item.entropy (sub_nonneg.mpr lo)
 have cost:paid K w i= baseW K (w+i)+ 2*d K*exp (-i):=by
  unfold paid baseW d
  ring
 rw [cost,mul_add,balance81 x (shift A i) (m i), ← mul_assoc,mul_div_cancel₀ _ dpos.ne']
 unfold guardFee debited
 change d K*_- (U-s)*x.e+ _- _*(U-s)≤ s*z.e+ _
 have b:=mul_le_mul_of_nonneg_left e dpos.le
 dsimp only [T,s] at*
 linarith only [b,bound,h₁,h₂]
lemma span_one (b:ℝ→ Band) (m:ℝ→ ℕ) {i:ℝ} (hi:i∈ insert 0 t):
  south (m i) (b i)≤ spanU b m t:=
 Finset.single_le_sum (fun _ _=> south_nn ..) hi
lemma tray_price {b:ℝ→ Band} {x:ℝ→ Batch P K}
  (hc:0≤ C) (g:Gaps 1 t) (stock:Stock M t m)
  (sh:Shapes D t b)
  (item: ∀ i∈ t,CoarseItem ι C w i (m i) (b i) (x i)):
  d K* tray (rate K (shifted b) m t) w x t-
    ∑ i∈ insert 0 t,debited (shifted b i) (m i) (spanU (shifted b) m t)≤
   d K* (x 0).excess (b 0) (m 0)+
    guardFee K C D M* dev w (x 0)* energyFee t (amp m):=by
 rw [tray,Finset.sum_insert g.no,mul_add,add_sub_add_comm]
 have lo:=low_price (x 0) _ _ _ (span_one (shifted b) m (Finset.mem_insert_self 0 t))
 refine (add_le_add_left lo _).trans ?_
 have eq:spanU (shifted b) m t- south (m 0) (shifted b 0)=
   ∑ i∈ t,south (m i) (shifted b i):=by
  rw [spanU,Finset.sum_insert g.no,add_sub_cancel_left]
 rw [eq,show shifted b 0= b 0 from shift_zero _,sub_add_eq_add_sub,
   (add_sub_assoc),add_le_add_iff_left,sub_le_iff_le_add',energyFee]
 simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i hi=> ?_
 have hi' :=Finset.mem_insert_of_mem (b:=(0:ℝ)) hi
 exact high_price hc (x 0) (g.le hi) (stock.high _ hi).pos (item i hi) (sh.shelf _ hi') _
  (span_one (shifted b) m hi') (sh.span_le g stock)
def payPairs (t:Finset ℝ) (f:ℝ→ ℝ) (r:ℝ→ ℝ→ ℝ):=
 ∑ p∈ pairs (insert 0 t),f p.1* f p.2* r p.1 p.2
def preScaled (K:Type) [Field K] [NumberField K]
  (b:ℝ→ Band) (a:ℝ→ ℝ) (i j:ℝ):=
 exp (i/2)* exp (j/2)*
  pre K (cut j) (a i* a j) (shifted b i) (shifted b j)
variable [IsGalois ℚ K] [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
theorem master (coarse:Coarse P ι) (D M:ℝ) (hd:10≤ D) (hm:0≤ M):
   ∃ C L:ℝ,0≤ C∧ 1≤ L∧
   ∀ {t m},Gaps L t→ Stock M t m→
   ∀ᶠ w in atTop,
     ∀ A,Shelf D A→
     ∀ z:Batch P K,z.Cube w→ z.Tagged ι A (m 0)→
     ∃ b,b 0= A∧ Shapes D t b∧
     ∀ a,(∀ i∈ insert 0 t,Hue K (a i))→
     0≤
       d K* z.excess A (m 0)+ C* dev w z* energyFee t (amp m)+
       payPairs t (amp m) (preScaled K b a):=by
 obtain ⟨C,T,hc,ht,item⟩:=items coarse
 obtain ⟨R,gear⟩:=gearing K D M hd
 refine ⟨guardFee K C D M,max T R,?_,(show (1:ℝ)≤ 2 by norm_num).trans (ht.trans (le_max_left ..)),?_⟩
 · have:=d_pos K
   have:0≤ D:=by linarith
   unfold guardFee
   positivity
 intro t m g stock
 have all: ∀ᶠ w in atTop, ∀ i∈ t, ∃ A, ∃ x:Batch P K,CoarseItem ι C w i (m i) A x:=
   (eventually_all_finset t).mpr fun i hi=>
     item i ((le_max_left ..).trans (g.le hi)) _ (stock.high i hi)
 filter_upwards [all,gear (g.mono (le_max_right ..)) stock] with w all gear A shelf z cube tag
 have sel (i): ∃ B, ∃ x:Batch P K,
     (i= 0→ B= A∧ x= z)∧ (i∈ t→ CoarseItem ι C w i (m i) B x):=by
   by_cases hi:i∈ t
   · obtain ⟨B,x,h⟩:=all i hi
     exact ⟨B,x,fun e=> ((g.pos i hi).ne' e).elim,fun _=> h⟩
   · exact ⟨A,z,fun _=> ⟨rfl,rfl⟩,fun h=> (hi h).elim⟩
 choose b x low high using sel
 obtain ⟨rfl,rfl⟩:=low 0 rfl
 have sh:Shapes D t b:=
   ⟨fun i hi=> (Finset.mem_insert.mp hi).elim (fun e=> e ▸ shelf)
     (fun hi=> (high i hi).close.shelf (ht.trans ((le_max_left ..).trans (g.le hi))) hd),
     fun i hi=> (high i hi).close⟩
 have ofr:Offered ι (shifted b) m x cut t (rate K (shifted b) m t) w:=by
   refine ⟨g.pos,(gear b sh).1,(gear b sh).2,?_,?_⟩
   · intro i hi
     rcases Finset.mem_insert.mp hi with rfl | hi
     · simpa using cube
     exact (high i hi).cube
   · intro i hi
     rcases Finset.mem_insert.mp hi with rfl | hi
     · rwa [shifted,shift_zero]
     exact (high i hi).tag
 refine ⟨b,rfl,sh,fun a ha=> (ofr.profile a ha).trans (add_le_add
   (tray_price hc (g.mono (by linarith [le_max_left T R])) stock sh high) ?_)⟩
 unfold payPairs
 apply Finset.sum_le_sum
 rintro ⟨i,j⟩ _
 unfold preScaled amp
 apply le_of_eq
 field_simp
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta
open Complex (ofReal)
variable (K:Type) [Field K] [NumberField K]
def reflect:Spectrum K≃ Spectrum K:=
 Equiv.sigmaCongr (Equiv.subLeft 1) fun z=> finCongr (by
  have h:=analyticOrderAt_comp_of_deriv_ne_zero (f:=normxi K) (g:=fun x=> 1-x)
   (z₀:=z) (by fun_prop) (by simp)
  rw [show normxi K∘ (fun x=> 1-x)= normxi K by ext1; simp [normxi,xi_symm]] at h
  exact congrArg ENat.toNat h)
lemma reflect_z (w):(reflect K w).z= 1-w.z:=rfl
def coin (z:ℂ):=(z* (1-z))⁻¹
lemma norm_coin {K:Type} [Field K] [NumberField K] (w:Spectrum K):
 ‖coin w.z‖ = w.mass:=by rw [coin,norm_inv,norm_mul,Spectrum.mass,one_div]
def ph (x:ℝ) (z:ℂ):=Complex.exp (log x* z)
lemma norm_ph (x:ℝ) (z:ℂ): ‖ph x z‖ = exp (log x* z.re):=by
 rw [ph,Complex.norm_exp,Complex.re_ofReal_mul]
lemma norm_ph_bound {x:ℝ} (hx:0< x) {z:ℂ} (hp:0< z.re) (hq:z.re< 1):
   ‖ph x z‖ ≤ max 1 x:=by
 rw [norm_ph]
 rcases le_total (log x) 0 with l | l
 · exact (exp_le_one_iff.mpr (by (first | positivity | nlinarith))).trans (le_max_left ..)
 · have h:=exp_le_exp.mpr (show log x* z.re≤ log x by (first | positivity | nlinarith))
   rw [exp_log hx] at h
   exact h.trans (le_max_right ..)
def ray (x y:ℝ) (z:ℂ):=
 coin z* (ph x z* ph y (1-z)- (x+y)/2)
def lens (x y:ℝ):= ∑' w:Spectrum K,ray x y w.z
lemma ray_symm (x y:ℝ) (z:ℂ):
  ray y x (1-z)= ray x y z:=by
 rw [ray,coin,sub_sub_cancel,mul_comm (1-z),add_comm (y:ℂ),mul_comm (ph y _)]
 rfl
lemma lens_symm (x y:ℝ):lens K x y= lens K y x:=by
 symm
 unfold lens
 rw [← (reflect K).tsum_eq]
 simp_rw [reflect_z,ray_symm]
lemma ph_pow {x:ℝ} (hx:0< x) (z:ℂ):(x:ℂ)^z= ph x z:=
 (congrArg (fun r:ℝ=> (r:ℂ)^z) (exp_log hx).symm).trans (phase_eq ..)
lemma ratio_prod {x y:ℝ} (hx:0< x) (hy:0< y) (z:ℂ):
  x* ph (y/x) (1-z)= ph x z* ph y (1-z):=by
 unfold ph
 rw [log_div hy.ne' hx.ne',Complex.ofReal_sub]
 nth_rw 1 [show (x:ℂ)= Complex.exp (log x) by rw [← Complex.ofReal_exp,exp_log hx]]
 rw [← Complex.exp_add, ← Complex.exp_add]
 congr 1
 ring
variable [IsGalois ℚ K] {x y:ℝ}
lemma lens_sum (hx:0< x) (hy:0< y):
   HasSum (fun w:Spectrum K=> ray x y w.z) (lens K x y):=by
 apply Summable.hasSum
 set c:= ‖((x:ℂ)+y)/2‖
 refine ((summable_mass K).mul_right (max 1 x* max 1 y+ c)).of_norm_bounded ?_
 intro w
 rw [ray,norm_mul,norm_coin]
 apply mul_le_mul_of_nonneg_left _ w.mass_pos.le
 apply (norm_sub_le ..).trans
 rw [norm_mul]
 have hy' :=(reflect K w).strip
 rw [reflect_z] at hy'
 gcongr
 · exact norm_ph_bound hx w.strip.1 w.strip.2
 · exact norm_ph_bound hy hy'.1 hy'.2
lemma lens_wave (hy:0< y) (le:y≤ x):
  lens K x y= x* waves K (y/x):=by
 have hx:=hy.trans_le le
 have p:=div_pos hy hx
 have h:=((lens_sum K hx hy).add (lens_sum K hy hx)).div_const (2:ℂ)
 rw [← lens_symm K x y,add_self_div_two] at h
 refine h.unique (((waves_sum K ⟨p.le,(div_le_one hx).mpr le⟩).mul_left (x:ℂ)).congr_fun ?_)
 intro w
 have h' :=ratio_prod hx hy (1-w.z)
 rw [sub_sub_cancel] at h'
 rw [ray,ray,coin,mul_comm (ph y w.z), ← h', ← ratio_prod hx hy,
  Spectrum.signal,ph_pow p,ph_pow p]
 rw [← mul_div_assoc (x:ℂ),mul_sub (x:ℂ),show (x:ℂ)* ofReal (y/x)= y by
  exact_mod_cast mul_div_cancel₀ _ hx.ne']
 rw [mul_assoc (2:ℂ), ← div_div]
 ring
def glass (x y:ℝ):=(lens K x y).re
omit [IsGalois ℚ K] in
lemma glass_symm (x y:ℝ):glass K x y= glass K y x:=congrArg Complex.re (lens_symm K x y)
lemma lens_explicit (hy:0< y) (le:y≤ x):
  lens K x y= ofReal (
   (x-y)*(log y-log x+offsetTerm K)+
    d K/ 2* x* arch (k K) (y/x)+ x*ramps K (y/x)):=by
 have hx:=hy.trans_le le
 rw [lens_wave K hy le,explicit K ⟨div_pos hy hx,(div_le_one hx).mpr le⟩,
  log_div hy.ne' hx.ne', ← Complex.ofReal_mul]
 congr 1
 field_simp
 <;> ring
lemma glass_explicit (hy:0< y) (le:y≤ x):
  glass K x y=
   (x-y)*(log y-log x+offsetTerm K)+
    d K/ 2* x* arch (k K) (y/x)+ x*ramps K (y/x):=by
 rw [glass,lens_explicit K hy le,Complex.ofReal_re]
lemma glass_sum (hx:0< x) (hy:0< y):
  HasSum (fun w:Spectrum K=> ray x y w.z) (ofReal (glass K x y)):=by
 have eg:ofReal (glass K x y)= lens K x y:=by
  rcases le_total y x with xy | xy
  · rw [glass_explicit K hy xy,lens_explicit K hy xy]
  · rw [glass_symm,lens_symm,glass_explicit K hx xy,lens_explicit K hx xy]
 rw [eg]
 exact lens_sum K hx hy
lemma glass_self (hx:0< x):glass K x x= 0:=by
 have h:waves K 1= 0:=by
  simp [waves,Spectrum.signal]
 rw [glass,lens_wave K hx le_rfl,div_self hx.ne',h,mul_zero,Complex.zero_re]
def u (A:Band):=A.a⁻¹
def v (A:Band):=A.b⁻¹
lemma vp (A:Band):0< v A:=inv_pos.mpr A.pos'
lemma vu (A:Band):v A< u A:=inv_lt_inv₀ A.pos' A.pos |>.mpr A.lt
lemma up (A:Band):0< u A:=(vp A).trans (vu A)
def flash (A:Band) (z:ℂ):=ph (u A) z- ph (v A) z
def corners (A B:Band) (g:ℝ→ ℝ→ ℝ):=
 g (u A) (u B)- g (v A) (u B)- g (u A) (v B)+ g (v A) (v B)
def toll (A B:Band) (z:ℂ):=coin z* flash A z* flash B (1-z)
lemma corners_sum (A B:Band):
  HasSum (fun w:Spectrum K=> toll A B w.z) (ofReal (corners A B (glass K))):=by
 rw [corners,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sub]
 refine ((((glass_sum K (up A) (up B)).sub (glass_sum K (vp A) (up B))).sub
  (glass_sum K (up A) (vp B))).add (glass_sum K (vp A) (vp B))).congr_fun (fun w=> ?_)
 unfold ray toll flash
 ring
lemma u_shift (A:Band) (i:ℝ):u (shift A i)= exp (-i)* u A:=by
 rw [u,u,exp_neg,shift,A.a_scale (exp_pos _),mul_inv]
lemma v_shift (A:Band) (i:ℝ):v (shift A i)= exp (-i)* v A:=by
 rw [v,v,exp_neg,shift,A.b_scale (exp_pos _),mul_inv]
lemma flash_shift (A:Band) (i:ℝ) (z:ℂ):
  flash (shift A i) z= Complex.exp (-i* z)* flash A z:=by
 rw [flash,flash,u_shift,v_shift]
 unfold ph
 rw [log_mul (exp_pos _).ne' (up A).ne',log_mul (exp_pos _).ne' (vp A).ne',log_exp]
 simp only [Complex.ofReal_add,Complex.ofReal_neg,add_mul,Complex.exp_add,mul_sub]
def kernel (A B:Band) (i j:ℝ):=
 exp (i/2)* exp (j/2)* corners (shift A i) (shift B j) (glass K)
def carrier (z:ℂ) (t:ℝ):=Complex.exp (t*(z-1/2))
lemma kernel_sum (A B:Band) (i j:ℝ):
  HasSum (fun w:Spectrum K=> toll A B w.z* carrier w.z (j-i)) (ofReal (kernel K A B i j)):=by
 rw [kernel,Complex.ofReal_mul]
 refine ((corners_sum K _ _).mul_left _).congr_fun (fun w=> ?_)
 rw [toll,toll,flash_shift,flash_shift,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_exp]
 rw [carrier,show ofReal (j-i)*(w.z-1/2)=
  ofReal (i/2)+ ofReal (j/2)+ (-i* w.z)+ (-j* (1-w.z)) by push_cast; ring]
 simp only [Complex.exp_add]
 ac_rfl
omit [IsGalois ℚ K] in
lemma kernel_symm (A B:Band) (i j:ℝ):
  kernel K A B i j= kernel K B A j i:=by
 rw [kernel,kernel,mul_comm (exp (i/2))]
 apply congrArg (fun r:ℝ=> exp (j/2)* exp (i/2)* r)
 generalize shift A i= X; generalize shift B j= Y
 rw [corners,corners,glass_symm K (u X) (u Y),glass_symm K (u X) (v Y),
  glass_symm K (v X) (u Y),glass_symm K (v X) (v Y)]
 ring
lemma norm_carrier (z:ℂ) (t:ℝ):
  ‖carrier z t‖ = exp (t*(z.re-1/2)):=by
 rw [carrier,Complex.norm_exp,Complex.re_ofReal_mul]
 simp
lemma flash_ne (A:Band) {z:ℂ} (hz:0< z.re):flash A z≠ 0:=by
 rw [flash,Ne,sub_eq_zero]
 intro e
 have e' :=congrArg (‖·‖) e
 rw [norm_ph,norm_ph,exp_eq_exp] at e'
 nlinarith [log_lt_log (vp A) (vu A)]
lemma toll_ne (A B:Band) (w:Spectrum K):toll A B w.z≠ 0:=
 mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero w.ne w.one_sub_ne)) (flash_ne A w.strip.1))
  (flash_ne B w.strip')
variable {D:ℝ} {A B:Band}
lemma Shelf.u_le (s:Shelf D A):u A≤ D:=by
 have hp:0< D:=by linarith only [s.large]
 simpa only [u,one_div,inv_inv] using (one_div_le_one_div_of_le (inv_pos.mpr hp) s.lo:
  1/A.a≤ 1/D⁻¹)
lemma Shelf.norm_flash (s:Shelf D A) {z:ℂ} (hp:0< z.re) (hq:z.re< 1):
  ‖flash A z‖ ≤ 2*D:=by
 refine (norm_sub_le ..).trans ((add_le_add
  (norm_ph_bound (up A) hp hq) (norm_ph_bound (vp A) hp hq)).trans ?_)
 have hd:1≤ D:=by linarith only [s.large]
 linarith only [max_le hd s.u_le,max_le hd ((vu A).le.trans s.u_le)]
lemma norm_toll (s:Shelf D A) (r:Shelf D B) (w:Spectrum K):
   ‖toll A B w.z‖ ≤ w.mass* (2*D)^2:=by
 have h:=(reflect K w).strip
 rw [reflect_z] at h
 rw [toll,norm_mul,norm_mul,norm_coin,sq,← mul_assoc]
 have:=w.mass_pos
 gcongr
 · nlinarith [s.large]
 · exact s.norm_flash w.strip.1 w.strip.2
 · exact r.norm_flash h.1 h.2
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open PNT Filter Real DirSeries
open scoped Topology
lemma primes_card (t:ℝ):((primesLE t).card:ℝ)≤ exp t:=by
 have h:(primesLE t).card≤ (Finset.Ioc 0 ⌊exp t⌋₊).card:=by
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro p hp
  apply Finset.mem_Ioc.mpr
  exact ⟨p.property.pos,Nat.le_floor ((log_le_iff_le_exp
   (by exact_mod_cast p.property.pos)).mp (mem_primesLE.mp hp))⟩
 rw [Nat.card_Ioc,Nat.sub_zero] at h
 exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos t).le)
variable (K:Type*) [Field K]
def single (t:ℝ):= ∑ p∈ primesLE t,von K (p,1)
lemma single_rat (t:ℝ):single ℚ t= PNT.W t:=by
 simp [single,von,coeff_rat,PP.p,W_eq_sum]
lemma single_sum (t:ℝ):
   single K t= ∑ q∈ through t with q.k= 1,von K q:=by
 refine Finset.sum_bij (fun p _↦ (p,1)) ?_ ?_ ?_ (fun _ _↦ rfl)
 · simp [PP.y,PP.k,PP.p]
 · simp
 · rintro ⟨p,n⟩ h
   simp [PP.y,PP.k,PP.p] at h
   obtain rfl:n= 1:=h.2
   exact ⟨p,by simpa using h.1,rfl⟩
variable [NumberField K] [IsGalois ℚ K]
lemma von_sum_one {t:ℝ} (ht:0≤ t) (p:Nat.Primes) (S:Finset PP)
   (h: ∀ q∈ S,q.p= p∧ q.y≤ t):
   ∑ q∈ S,von K q≤ d K* t:=by
 have hp:=logp_pos p
 have hc:S.card≤ (Finset.Ioc 0 ⌊t/logp p⌋₊).card:=by
   refine Finset.card_le_card_of_injOn PP.k ?_ ?_
   · intro q hq
     obtain ⟨rfl,hq'⟩:=h q hq
     exact Finset.mem_Ioc.mpr ⟨q.k_pos,Nat.le_floor ((le_div_iff₀ hp).mpr hq')⟩
   · exact fun q hq r hr e↦ Prod.ext ((h q hq).1.trans (h r hr).1.symm) (Subtype.ext e)
 rw [Nat.card_Ioc,Nat.sub_zero] at hc
 have hn:=(le_div_iff₀ hp).mp ((Nat.cast_le.mpr hc).trans
   (Nat.floor_le (div_nonneg ht hp.le)))
 refine (Finset.sum_le_card_nsmul _ _ (d K* logp p) (fun q hq↦ ?_)).trans ?_
 · rw [von,(h q hq).1]
   exact mul_le_mul_of_nonneg_right (coeff_le K q) hp.le
 · rw [nsmul_eq_mul]
   rw [mul_left_comm]
   exact mul_le_mul_of_nonneg_left hn (d_pos K).le
lemma higher {t:ℝ} (ht:0≤ t): |psi K t- single K t| ≤ exp (t/2)* (d K* t):=by
 rw [psi,single_sum, ← Finset.sum_filter_add_sum_filter_not (through t) (fun q↦ q.k= 1),
   (add_sub_cancel_left),abs_of_nonneg (Finset.sum_nonneg (fun _ _↦ von_nonneg ..))]
 have hp: ∀ q∈ (through t).filter (fun q↦ ¬q.k= 1),q.p∈ primesLE (t/2):=by
   simp only [Finset.mem_filter,mem_through,mem_primesLE]
   rintro q ⟨hq,hk⟩
   have p:=q.k_pos
   have a:(2:ℝ)≤ q.k:=by exact_mod_cast (show 2≤ q.k by omega)
   unfold PP.y at hq
   linarith only [hq,mul_le_mul_of_nonneg_right a (logp_pos q.p).le]
 rw [← Finset.sum_fiberwise_of_maps_to hp]
 refine (Finset.sum_le_card_nsmul _ _ _ (fun p _↦ von_sum_one K ht p _ ?_)).trans ?_
 · simp; aesop
 rw [nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (primes_card _) (mul_nonneg (d_pos K).le ht)
lemma prime_limit:Tendsto (fun t↦ exp (-t)*single K t) atTop (𝓝 1):=by
 refine (psi_limit K).congr_dist ?_
 have ht:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
  (tendsto_id.atTop_div_const (show (0:ℝ)< 2 by norm_num))).const_mul (2*d K)
 rw [mul_zero] at ht
 refine squeeze_zero' (Eventually.of_forall (fun _↦ dist_nonneg)) ?_ ht
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 rw [Real.dist_eq, ← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
 refine (mul_le_mul_of_nonneg_left (higher K ht) (exp_pos _).le).trans ?_
 simp only [Function.comp_apply,id_eq,pow_one]
 rw [← mul_assoc, ← exp_add,show-t+ t/2= -(t/2) by ring]
 exact le_of_eq (by ring)
local instance cabLaunchInst0355x1:(fun {t:Sort _} (_:t)=> t) (@ratGal):= @ratGal
theorem basic:PNT.Basic:=by
 rw [PNT.Basic,Asymptotics.isLittleO_iff_tendsto' (by
  filter_upwards with t ht
  exact (exp_pos _).ne' ht |>.elim)]
 have h:=(prime_limit ℚ).sub_const 1
 rw [sub_self] at h
 refine h.congr (fun t↦ ?_)
 rw [single_rat,exp_neg]
 field_simp<;> ring
theorem effective (rh:RH ℚ):PNT.Effective:=by
 obtain ⟨C,hC,h⟩:=psi_effective ℚ rh
 refine ⟨C+1,by positivity,fun t ht↦ ?_⟩
 have he:=higher ℚ ht
 rw [d_rat,single_rat] at he
 have b:t≤ (1+t)^2:=by nlinarith only [ht]
 have e:=mul_le_mul_of_nonneg_left b (exp_pos (t/2)).le
 have g:=h t ht
 rw [abs_le] at he g ⊢
 constructor<;> linarith only [he.1,he.2,g.1,g.2,e]
end OAI.NumberTheory.RankCircuits.Zeta
end
end
end
