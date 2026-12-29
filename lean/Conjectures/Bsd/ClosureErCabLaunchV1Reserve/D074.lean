import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D073
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE→PL94,AlmostEq→PE94,Much→PM94
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
namespace Archive
open Igneous Square Leaf Tunnel Arena
variable (z:Archive) [PlaceAPI] [Rails] {s:Slot}
theorem visible_kiln (l:Low s):Kiln (z.Visible l):=by
 have K:Kiln (fun y=>∃ u,(z.localTube l).Link u y):=by
  simp_rw [show (fun y=>∃ u,(z.localTube l).Link u y)=_ from
   (funext fun y=>propext ((z.localTube l).symm.open_end y).symm)]
  exact (z.localTube l).symm.open_kiln
 exact (z.express l).transport_kiln K
end Archive
end OAI.NumberTheory.RankCircuits
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta
open scoped Topology
def down (K:Type) [Field K] [NumberField K] (A:Band) (m:ℕ):=
 (m:ℝ)^2*kernel K A A 0 0/2
structure Shadow (K:Type) [Field K] [NumberField K] (D:ℝ) (A:Band) (m:ℕ) (H:ℝ)
  :Prop where
 shelf:Shelf D A
 low:0< m
 law: ∀M η:ℝ,0≤M→0< η→
  ∃C L:ℝ,0≤C∧1≤L∧
  ∀{t f},Gaps L t→ReadyRH K t→Amount M t m f→
  ∀a,(∀i∈ insert 0 t,Hue K (a i))→
   0≤down K A m+H+C*energyFee t f+payPairs t f (ideal K A a)+ η
variable {D:ℝ} {A B:Band}
def envelope (K:Type) [Field K] [NumberField K] (D:ℝ):=
 (∑' w:Spectrum K,w.mass)*(2*D)^2
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
lemma envelope_bound (s:Shelf D A) (r:Shelf D B) {i j:ℝ} (h:i=j∨RH K):
  |kernel K A B i j| ≤envelope K D:=by
 rw [←Real.norm_eq_abs,←Complex.norm_real]
 refine (kernel_sum K A B i j).norm_le_of_bounded ((summable_mass K).hasSum.mul_right _) ?_
 intro w
 have e:(j-i)*(w.z.re-1/2)=0:=h.elim (fun g=>by rw [g,sub_self,zero_mul]) (fun g=>by rw [g w,sub_self,mul_zero])
 rw [norm_mul,norm_carrier,e,exp_zero,mul_one]
 exact norm_toll K s r w
lemma down_bound (s:Shelf D A) (m:ℕ):
  |down K A m| ≤(m:ℝ)^2*envelope K D/2:=by
 unfold down
 rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (two_pos:(0:ℝ)<2)]
 exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (envelope_bound K s s (Or.inl (rfl:(0:ℝ)=0))) (sq_nonneg _)) two_pos.le
structure Settle (D:ℝ) (x:ℕ→Band) (A:Band):Prop where
 shelf: ∀n,Shelf D (x n)
 left:Tendsto (fun n=>(x n).a) atTop (𝓝 A.a)
 right:Tendsto (fun n=>(x n).b) atTop (𝓝 A.b)
variable {x y:ℕ→Band}
lemma Settle.light (p:Settle D x A) (z:ℂ):
  Tendsto (fun n=>flash (x n) z) atTop (𝓝 (flash A z)):=
 ((((p.left.inv₀ A.pos.ne').log (up A).ne').ofReal.mul_const z).cexp).sub
  ((((p.right.inv₀ A.pos'.ne').log (vp A).ne').ofReal.mul_const z).cexp)
lemma settle_kernel (p:Settle D x A) (q:Settle D y B) (i j:ℝ):
   Tendsto (fun n=>kernel K (x n) (y n) i j) atTop (𝓝 (kernel K A B i j)):=by
 suffices h:Tendsto (fun n=>(kernel K (x n) (y n) i j:ℂ)) atTop
     (𝓝 (kernel K A B i j:ℂ)) from (Complex.continuous_re.tendsto _).comp h
 rw [←(kernel_sum K A B i j).tsum_eq]
 refine Tendsto.congr (fun n=>(kernel_sum K (x n) (y n) i j).tsum_eq) ?_
 apply tendsto_tsum_of_dominated_convergence
   (((summable_mass K).mul_right ((2*D)^2)).mul_right (exp |j-i|))
 · intro w
   exact (((p.light _).const_mul _).mul (q.light _)).mul_const _
 · refine Eventually.of_forall (fun n w=> ?_)
   rw [norm_mul,norm_carrier]
   have:=w.mass_pos
   gcongr
   · exact norm_toll K (p.shelf n) (q.shelf n) w
   · refine (le_abs_self _).trans ?_
     rw [abs_mul]
     exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [w.strip.1],by linarith only [w.strip.2]⟩)
lemma Settle.above (p:Settle D x A) (i):
   Settle D (fun n=>exactBand (x n) i) (exactBand A i):=by
 unfold exactBand
 by_cases h:i=0
 · simpa [h] using p
 · simp only [ite_eq_right h]
   exact ⟨fun n=>shelf_ref (p.shelf n).large,tendsto_const_nhds,tendsto_const_nhds⟩
local instance cabLaunchInst0607x1:(fun {t:Sort _} (_:t)=>t) (@ratGal):= @ratGal
lemma settle_bill (p:Settle D x A) (t f a):
  Tendsto (fun n=>payPairs t f (ideal K (x n) a)) atTop (𝓝 (payPairs t f (ideal K A a))):=by
 apply tendsto_finsetSum
 intro pair _
 apply Tendsto.const_mul
 exact ((settle_kernel K (p.above _) (p.above _) _ _).const_mul _).add
  ((settle_kernel ℚ (p.above _) (p.above _) _ _).const_mul _)
lemma settle_subseq (s: ∀n,Shelf D (x n)):
  ∃(A:Band) (k:ℕ→ℕ),Shelf D A∧StrictMono k∧Settle D (x∘k) A:=by
 have compact:IsCompact (Set.Icc D⁻¹ D×ˢ Set.Icc D⁻¹ D):=isCompact_Icc.prod isCompact_Icc
 have sub (n):((x n).a,(x n).b)∈ Set.Icc D⁻¹ D×ˢ Set.Icc D⁻¹ D:=
  ⟨⟨(s n).lo,(x n).lt.le.trans (s n).hi⟩,⟨(s n).lo.trans (x n).lt.le,(s n).hi⟩⟩
 obtain ⟨⟨a,b⟩,⟨⟨al,_⟩,⟨_,br⟩⟩,k,hk,lim⟩:=compact.tendsto_subseq sub
 have l:Tendsto (fun n=>(x (k n)).a) atTop (𝓝 a):=(continuous_fst.tendsto _).comp lim
 have r:Tendsto (fun n=>(x (k n)).b) atTop (𝓝 b):=(continuous_snd.tendsto _).comp lim
 have gap:D⁻¹≤b-a:=ge_of_tendsto' (r.sub l) (fun n=>(s _).gap)
 have ratio:=le_of_tendsto_of_tendsto' r (l.const_mul 2) (fun n=>(s _).ratio)
 have hd:=(s 0).large
 change D⁻¹≤a at al
 have pos:0<D⁻¹:=inv_pos.mpr (by linarith only [hd])
 exact ⟨⟨a,b,pos.trans_le al,by linarith only [gap,pos]⟩,k,⟨hd,al,br,gap,ratio⟩,hk,⟨fun n=>s _,l,r⟩⟩
lemma energy_nn {t:Finset ℝ} {L:ℝ} (g:Gaps L t) (f:ℝ→ℝ):
  0≤energyFee t f:=
 Finset.sum_nonneg (fun i hi=>mul_nonneg (sq_nonneg _) (g.pos i hi).le)
variable {K}
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
 {ι:K →+* F} {m:ℕ} {H V:ℝ}
theorem Fade.project (h:Fade P ι) (low:0< m)
  (freq: ∃ᶠ w in atTop, ∃(A:Band) (z:Batch P K),Shelf D A∧z.Cube w∧
   z.Tagged ι A m∧d K*z.excess A m≤down K A m+H∧dev w z≤V):
  ∃A,Shadow K D A m H:=by
 obtain ⟨w,wide,hw⟩:=exists_seq_forall_of_frequently freq
 choose x z shelf cube tag upper bounded using hw
 obtain ⟨A,k,s,hk,settle⟩:=settle_subseq shelf
 have hv:=(dev_ge _ _).trans (bounded 0)
 refine ⟨A,s,low,?_⟩
 intro M η hm he
 obtain ⟨C,L,hc,hl,test⟩:=h D M η s.large hm he
 refine ⟨C*V,L,by (first | positivity | nlinarith),hl,?_⟩
 intro t f g r amt a hue
 have dlim:Tendsto (fun n=>down K (x (k n)) m) atTop (𝓝 (down K A m)):=
  ((settle_kernel K settle settle 0 0).const_mul _).div_const _
 apply ge_of_tendsto ((((dlim.add_const H).add_const _).add
  (settle_bill K settle t f a)).add_const η)
 filter_upwards [(wide.comp hk.tendsto_atTop).eventually (test g r amt)] with n ok
 refine (ok _ (shelf (k n)) _ (cube _) (tag _) a hue).trans
  (add_le_add (add_le_add (add_le_add (upper _) ?_) le_rfl) le_rfl)
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (bounded _) hc) (energy_nn g f)
omit [IsGalois ℚ K] in
lemma Fade.baseline (h:Fade P ι) (low:0< m) (hd:10≤D):
  ∀ᶠ w in atTop, ∀A (z:Batch P K),Shelf D A→z.Cube w→z.Tagged ι A m→
   -1≤d K*z.excess A m:=by
 obtain ⟨C,L,_,_,test⟩:=h D m 1 hd (Nat.cast_nonneg _) zero_lt_one
 have g:Gaps L ∅ :=⟨by simp,by simp⟩
 have amt:Amount m ∅ m (fun _=>m):=⟨low,rfl,by simp,by simp⟩
 filter_upwards [test g (Or.inl (by simp)) amt] with w ok A z s cube tag
 have u:=ok A s z cube tag (fun _=>1) (fun _ _=>hue_one K)
 simpa [energyFee,payPairs,pairs,Finset.filter_singleton, ←neg_le_iff_add_nonneg] using u
theorem Fade.close [IsTotallyComplex K] (h:Fade P ι)
   (resolve: ∀D A m H,Shadow K D A m H→0≤H):
   Calibrated P ι:=by
 intro m δ B ε low dp ep
 let D:=max 10 (max δ⁻¹ (2*B))
 have hd:10≤D:=le_max_left ..
 by_contra bad
 have fr:=(not_eventually.mp bad).and_eventually (h.baseline low hd)
 let H:= -(d K* ε)
 let V:=((m:ℝ)^2*envelope K D/2+1)/(d K* ε)
 have dg:=d_pos K
 suffices sh: ∃A,Shadow K D A m H by
   obtain ⟨A,k⟩:=sh
   nlinarith [resolve D A m H k]
 apply h.project low (V:=V)
 apply fr.mono
 rintro w ⟨bad',base⟩
 push Not at bad'
 obtain ⟨A,lo,hi,ratio,gap,z,cube,tag,lt⟩:=bad'
 have hD:D⁻¹≤ δ:=by
   simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr dp)
    (show δ⁻¹≤D from (le_max_left ..).trans (le_max_right ..))
 have top:2*B≤D:=(le_max_right ..).trans (le_max_right ..)
 have s:Shelf D A:=⟨hd,hD.trans lo,
   ratio.trans ((mul_le_mul_of_nonneg_left hi zero_le_two).trans top),hD.trans gap,ratio⟩
 change z.excess A m<_- ε*dev w z at lt
 have lim:d K*z.excess A m≤down K A m-d K* ε*dev w z:=by
   rw [down,diagonal K A ratio]
   (first | positivity | nlinarith)
 have u:=mul_le_mul_of_nonneg_left (dev_ge w z) (mul_pos dg ep).le
 refine ⟨A,z,s,cube,tag,?_,(le_div_iff₀ (mul_pos dg ep)).mpr ?_⟩
 · unfold H
   linarith only [lim,u]
 · linarith only [lim,(abs_le.mp (down_bound K s m)).2,base A z s cube tag]
lemma shelf_high {i:ℝ} (hi:2≤ i) (h:Close A i):
   Shelf (10*exp i) (shift A i):=by
 have ep:1≤exp i:=one_le_exp_iff.mpr (by (first | positivity | nlinarith))
 have s:=h.shelf hi (le_refl 10)
 refine ⟨by (first | positivity | nlinarith), ?_, ?_, ?_,s.shift_ratio i⟩
 · rw [shift_a]
   apply (inv_anti₀ (by norm_num:(0:ℝ)<10) (by nlinarith:10≤10*exp i)).trans
   exact s.lo.trans (le_mul_of_one_le_left A.pos.le ep)
 · rw [shift_b];nlinarith [s.hi]
 · rw [shift_a,shift_b,←mul_sub]
   apply (inv_anti₀ (by norm_num:(0:ℝ)<10) (by nlinarith:10≤10*exp i)).trans
   exact s.gap.trans (le_mul_of_one_le_left ((by norm_num:(0:ℝ)≤10⁻¹).trans s.gap) ep)
omit [IsGalois ℚ K] in
lemma supplied_dev (z:Batch P K) {w T:ℝ} (w0:0≤w)
   (r:A.b≤2*A.a) (cube:z.Cube w) (tag:z.Tagged ι A m)
   (lo:baseW K w-m*A.ell-1≤z.e)
   (ht:0≤T) (cap:Caps P ι m T):
   dev w z≤2+m+d K*(T+ |rdLog K|):=by
 have radius:=cap.cube z A r tag w cube
 change z.e≤d K*_-_ at radius
 have lg:A.ell≤1:=by
   apply (log_le_sub_one_of_pos (div_pos A.pos' A.pos)).trans
   exact sub_le_iff_le_add.mpr (by
    rw [one_add_one_eq_two]
    exact (div_le_iff₀ A.pos).mpr r)
 have e:exp (-w)≤1:=exp_le_one_iff.mpr (by (first | positivity | nlinarith))
 unfold dev
 unfold baseW at lo
 have dg:=(d_pos K).le
 have rd:=mul_le_mul_of_nonneg_left (le_abs_self (rdLog K)) dg
 have nd:=mul_le_mul_of_nonneg_left (neg_le_abs (rdLog K)) dg
 have du:=mul_le_mul_of_nonneg_left (abs_nonneg (rdLog K)) dg
 have mp:=Nat.cast_nonneg (α:=ℝ) m
 have de:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht e) dg
 rw [←le_sub_iff_add_le',abs_le]
 constructor
 · linarith only [lo,rd,du,mul_nonneg dg ht,mul_le_mul_of_nonneg_left lg mp]
 · linarith only [radius,nd,du,de,mul_nonneg mp A.ell_pos.le,mp]
lemma high_amt {i:ℝ} (hi:10≤ i):2*exp (-i/10)≤1:=by
 rw [neg_div,exp_neg]
 rw [←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
 linarith only [add_one_le_exp (i/10),hi]
theorem Fade.shadow [Laws P] [Rebates P] (h:Fade P ι) (coarse:Coarse P ι):
   ∃D A m H,Shadow K D A m H:=by
 obtain ⟨C,L,_,l,item⟩:=items coarse
 let i:=max 10 L
 have hi:L≤ i:=le_max_right ..
 obtain ⟨n,_,good,_⟩:=interpolate_one (by (first | positivity | nlinarith):0< i) ⟨high_amt (le_max_left ..),le_rfl⟩
 let m:=n false
 have dy:Dyad i m:=good false
 let D:=10*exp i
 let H:=d K*(C*m^2*exp (-i)*i)+(m:ℝ)^2*envelope K D/2
 obtain ⟨T,ht,cap⟩:=caps P ι m
 let V:=2+m+d K*(T+ |rdLog K|)
 suffices sh: ∃A,Shadow K D A m H from ⟨D,sh.imp (fun _ k=>⟨m,H,k⟩)⟩
 apply h.project dy.pos (V:=V)
 have width:Tendsto (fun w:ℝ=>w-i) atTop atTop:=
   tendsto_atTop_add_const_right _ _ tendsto_id
 apply Eventually.frequently
 filter_upwards [width.eventually (item i hi m dy),eventually_ge_atTop 0] with w supplied hw
 obtain ⟨A,z,close,cube,tag,lo,up⟩:=supplied
 rw [sub_add_cancel] at cube lo
 have s:Shelf D (shift A i):=shelf_high (l.trans hi) close
 refine ⟨_,z,s,cube,tag,?_,supplied_dev z hw s.ratio cube tag ?_ ht cap⟩
 · unfold H
   linarith only [mul_le_mul_of_nonneg_left up (d_pos K).le,(abs_le.mp (down_bound K s m)).1]
 · have el:exp (-i)≤1:=exp_le_one_iff.mpr (by linarith [l.trans hi])
   exact (sub_le_sub_left el _).trans lo
end OAI.NumberTheory.RankCircuits.DES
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
structure Margin (P:Setup F S) (ι:K →+* F) (extra:ℝ) where
 r:p.I→ℝ
 cost: ∑i,(p.refCost i-r i)≤ p.eps+extra
 earn (i) (x:Batch P K):
  Sealed ι (p.band i) 1 (p.wall i) x→ p.u*x.e≤ p.limit i→
   r i≤ p.h*x.excess (p.band i) 1+p.eps*(p.limit i-p.u*x.e)
def premium (K:Type) [Field K] [NumberField K] (C D:ℝ):=
 D*C*(rdLog K/2+10)
theorem ref_bound (i):
   p.refCost i≤ p.C*(rdLog K/2+10)/p.t.L:=by
 rw [refCost,h,div_mul_eq_mul_div]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rcases le_total ((p.band i).target K) 0 with n|n
 · exact (mul_nonpos_of_nonneg_of_nonpos p.t.scale.freq.le n).trans
    (mul_nonneg (zero_le_one.trans p.abs) (by linarith only [rdLog_nonneg K]))
 · have b:p.t.a≤ p.C*(p.band i).a:=by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans_le p.abs)).mp (p.good.lower i)
   apply (mul_le_mul_of_nonneg_right b n).trans
   rw [mul_assoc]
   exact mul_le_mul_of_nonneg_left (coarse_target _ (p.good.ratio i)) (zero_le_one.trans p.abs)
variable {p} {ι:K →+* F} {extra:ℝ} [IsGalois ℚ K]
theorem coarse [Laws P] [Harvest P] (hard:p.soft= false)
   (fee:premium K p.C p.D*(p.g+log p.t.L)≤extra):
   Nonempty (p.Margin P ι extra):=by
 refine ⟨fun _=>0, ?_, ?_⟩
 · apply le_trans _ (fee.trans (le_add_of_nonneg_left p.eps_pos.1.le))
   simp_rw [sub_zero]
   apply (Finset.sum_le_sum fun i _=>p.ref_bound i).trans
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,premium]
   apply (mul_le_mul_of_nonneg_right (p.good.hard hard)
    (div_nonneg (mul_nonneg (zero_le_one.trans p.abs)
     (by linarith only [rdLog_nonneg K])) (Nat.cast_nonneg _))).trans
   have L:0<(p.t.L:ℝ):=Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)
   apply le_of_eq
   field_simp
 · intro i x s e
   exact add_nonneg (mul_nonneg p.h_pos.le s.harvest)
    (mul_nonneg p.eps_pos.1.le (sub_nonneg.mpr e))
def spread (p:Plan K):=p.θ+p.eps
theorem Margin.withdraw [Spectrum.WAPI] [Fintype N] [Nonempty N]
  (m:p.Margin P ι extra) (i)
  {x:Desk P α} {X:α→N→𝓞 K}
  (tag:Mark ι (p.band i) 1 x X) (noise:p.Noise i X)
  (e:p.t.eu K N*x.H X≤ p.limit i)
  (s:Reveal x X):
  0≤ p.t.hu N*s.r-p.price i*(p.t.eu K N*x.H X)-m.r i+
    p.spread*(p.limit i-p.t.eu K N*x.H X):=by
 apply le_of_forall_pos_le_add
 intro δ pos
 obtain ⟨y,f,b,h⟩:=tag.batch noise.2 s (div_pos pos (p.t.hu_pos N))
 have earn:=m.earn i y f
 rw [p.price_batch,←p.emul (N:=N),b] at earn
 have z:=mul_le_mul_of_nonneg_left h (p.t.hu_pos N).le
 rw [p.hmul,mul_add,mul_div_cancel₀ _ (p.t.hu_pos N).ne'] at z
 rw [spread]
 linarith only [earn e,z,mul_nonneg p.θ_pos.le (sub_nonneg.mpr e)]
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
namespace Plan
variable (p:Plan K)
def targetCenter (i) (l) (m:N→ p.M):=p.center i (m l)
def aim (i) (m:N→ p.M) (l):=p.goal i (m l)
variable [Fintype N]
structure Raw (P:Setup F S) (ι:K →+* F) (N:Type) [Fintype N] where
 s:p.I→Finset (N→𝓞 K)
 letters (i):HR.Alphabet (p.w i) (p.prec i) (s i)
 x:Desk P (Coupon.Symbols s (N→ p.M))
 ok:Coupon.DeskOK ι p.band p.w p.prec p.targetCenter x
def period:= ∏i, ∏σ,HR.spanN (p.prec i σ)
instance:NeZero p.period:=⟨(Finset.prod_pos fun _ _=>
 Finset.prod_pos fun _ _=>HR.spanN_pos _).ne'⟩
def Available (P:Setup F S) (ι:K →+* F):=
 ∀(N:Type) [Fintype N],p.period∣ Fintype.card N→Nonempty (p.Raw P ι N)
theorem available (P:Setup F S) [Gaussian P] (ι:K →+* F):
  ∃T:ℝ, ∀p:Plan K,(∀i,T+p.B≤ p.w i)→ p.Available P ι:=by
 obtain ⟨T,_,g⟩:=Gaussian.coupon (P:=P) ι
 refine ⟨T,fun p b N _ div=> ?_⟩
 have d (i σ):HR.spanN (p.prec i σ)∣ Fintype.card N:=by
  apply dvd_trans _ div
  unfold period
  exact dvd_trans (Finset.dvd_prod_of_mem (fun σ=>HR.spanN (p.prec i σ)) (Finset.mem_univ σ))
   (Finset.dvd_prod_of_mem (fun i=> ∏σ,HR.spanN (p.prec i σ)) (Finset.mem_univ i))
 obtain ⟨s,l,x⟩:=g p.band p.w p.prec p.good.ratio p.good.lo p.good.symm d
  (fun i σ=>(add_le_add le_rfl (p.good.hi i σ)).trans (b i))
 obtain ⟨x,o⟩:=x p.targetCenter
 exact ⟨s,l,x,o⟩
namespace Raw
variable {p} {ι:K →+* F} (a:p.Raw P ι N)
abbrev alphabet:=Coupon.Symbols a.s (N→ p.M)
def msg (z:a.alphabet):=z.1
def reading (i) (z:a.alphabet) (l):=Coupon.reading p.targetCenter i l z
def hum (i) (z:a.alphabet):=(z.2 i).val
theorem read (i z l):
 a.reading i z l= p.center i (a.msg z l)+a.hum i z l:=rfl
theorem marked (i):Mark ι (p.band i) 1 a.x (a.reading i):=
 fun l=>PowerTag.one_iff.mpr (a.ok.tag i l)
theorem inj:Function.Injective (fun z=>(a.msg z,fun i=>a.hum i z)):=by
 intro z y e
 obtain ⟨h,k⟩:=Prod.mk.inj e
 exact Prod.ext h (funext fun i=>Subtype.ext (congrFun k i))
theorem inj_reading:Function.Injective (fun z=>(a.msg z,fun i=>a.reading i z)):=by
 intro z y e
 obtain ⟨h,k⟩:=Prod.mk.inj e
 refine a.inj (Prod.ext h (funext fun i=>funext fun l=> ?_))
 have f:a.reading i z l=a.reading i y l:=congrFun (congrFun k i) l
 rw [a.read,a.read,h] at f
 exact add_left_cancel f
theorem bound (i z l) (σ:Arch K):
  ‖σ (↑(a.reading i z l-p.center i (a.msg z l)):K)‖ ≤exp (p.w i+p.prec i σ):=by
 rw [a.read,add_sub_cancel_left]
 exact (a.letters i).bound_norm (z.2 i).property σ (p.good.symm i σ) l
theorem noise (i):p.Noise i (a.hum i):=by
 refine ⟨fun z=>(a.letters i).rms (z.2 i).property,?_⟩
 intro z l σ
 apply ((a.letters i).bound (z.2 i).property σ l).trans
 unfold wall
 rw [exp_add (p.w i+p.B),le_div_iff₀ (by norm_num:(0:ℝ)<2)]
 exact mul_le_mul (exp_le_exp.mpr (add_le_add le_rfl (p.good.hi i σ)))
  (by linarith only [Real.exp_one_gt_d9]) (by norm_num) (exp_pos _).le
end Raw
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
abbrev Chart (E:Env):=Finset E.Spot
def Uses (s:Set E.Spot) {A:Type} (f:E.Ω→A):Prop:=
 ∀ ⦃x y⦄,(∀p∈ s,p.sym x= p.sym y)→f x= f y
namespace Chart
def ctx (c:E.Chart):Ctx E.flow:=
 .ofFamily fun p:c=>p.val.bundle
def read (c:E.Chart) (ω:E.Ω):c.ctx.Ω:=
 fun p=>ω p
open Classical in
def emb (c:E.Chart) (x:c.ctx.Ω):E.Ω:=
 fun p=>if h:p∈c then x ⟨p,h⟩ else Classical.ofNonempty
end Chart
def rate (E:Env) {α} (d:Station E.C α):ℝ:=d.reel.e*(E.D/E.Z)
def ht (E:Env) {α} (d:Station E.C α):ℝ:=d.ready.ht/E.Z
def Root.e (r:E.Root):=E.rate r.st
def Root.ht (r:E.Root):=E.ht r.st
def Spot.e (p:E.Spot):=E.rate p.st
def Key.e (a:E.Key):=E.rate (E.pad a.kind)
structure Key.Legal (a:E.Key):Prop where
 nonconst: ∃x y,a.arg x≠a.arg y
 height:(E.pad a.kind).ready.ht=0
 capacity (c:E.Chart):Uses c a.arg→Spot.key a∈c→
  c.ctx.ent (a.res∘c.emb)≤(E.pad a.kind).reel.e
 recover (c:E.Chart):Uses c a.arg→Spot.key a∈c→
  ∀(v:E.Mode) (u d:ℝ) (T:Test (E.port v) c.ctx.Ω),
  c.ctx.Q v (fun _=>u)
   (T+ .exact d (a.arg∘c.emb)+ .exact d (a.res∘c.emb)+ .exact d (a.pad∘c.emb))
   ≤c.ctx.Q v (fun _=>u) (T+ .exact d (a.arg∘c.emb)+ .exact d (a.res∘c.emb))
def Chart.Sound (c:E.Chart):Prop:=
 ∀a,Spot.key a∈c→a.Legal∧Uses c a.arg
def charts (E:Env):Filter E.Chart:=
 Filter.map Subtype.val (atTop (α:={c:E.Chart // c.Sound}))
def Chart.Within (c:E.Chart) (s:Set E.Root):Prop:=
 ∀r,Spot.root r∈c→ r∈ s
def On (s:Set E.Root) {A:Type} (f:E.Ω→A):Prop:=
 ∃c:E.Chart,c.Sound∧c.Within s∧Uses c f
def Based (s:Set E.Root) {P:Flow.Ports} (T:Test P E.Ω):Prop:=
 ∀r∈T,On s r.fn
def Scoped (s:Set E.Spot) {P:Flow.Ports} (T:Test P E.Ω):Prop:=
 ∀r∈T,Uses s r.fn
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta PoleTest
private lemma find_disk (z:ℂ) (h:1/2<z.re):
  ∃x:ℝ,1<x∧ ‖x-z‖ <x-1/2:=by
 obtain ⟨x,hx,far⟩:=exists_gt (max (1:ℝ) (‖z‖^2/(2*z.re-1))) |>.imp
  (fun _ hx=>max_lt_iff.mp hx)
 rw [div_lt_iff₀ (by (first | positivity | nlinarith))] at far
 refine ⟨x,hx,(sq_lt_sq₀ (norm_nonneg _) (by (first | positivity | nlinarith))).mp ?_⟩
 rw [Complex.sq_norm,Complex.normSq_apply] at far ⊢
 simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
 (first | positivity | nlinarith)
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
private lemma finite_disk (x:ℝ):
  Set.Finite {w:Spectrum K | ‖x-w.z‖ <x-1/2}:=by
 obtain ⟨j,hj⟩:=pow_unbounded_of_one_lt (‖(x:ℂ)‖ +(x-1/2)) (by (first | positivity | nlinarith):(1:ℝ)<2)
 refine (spectrum_finite K j).subset ?_
 intro w hw
 have h:=norm_sub_le (x:ℂ) (x-w.z)
 rw [sub_sub_cancel] at h
 exact h.trans ((add_le_add le_rfl (le_of_lt hw)).trans hj.le)
private lemma violator (h: ¬RH K):
   ∃(x:ℝ) (i:Spectrum K),1<x∧ ‖x-i.z‖ <x-1/2∧ ∀w:Spectrum K, ‖x-i.z‖ ≤ ‖x-w.z‖ :=by
 obtain ⟨w,right⟩: ∃w:Spectrum K,1/2<w.z.re:=by
   obtain ⟨w,ne⟩:=not_forall.mp h
   rcases lt_or_gt_of_ne ne with l|r
   · exact ⟨reflect K w,by rw [reflect_z,Complex.sub_re,Complex.one_re];(first | positivity | nlinarith)⟩
   · exact ⟨w,r⟩
 obtain ⟨x,hx,gap⟩:=find_disk _ right
 obtain ⟨i,hi,min⟩:=Set.exists_min_image _ (fun w:Spectrum K=> ‖x-w.z‖) (finite_disk K x) ⟨w,gap⟩
 refine ⟨x,i,hx,hi,fun u=> ?_⟩
 rcases lt_or_ge ‖x-u.z‖ (x-1/2) with inside|outside
 · exact min u inside
 · exact (le_of_lt hi).trans outside
private lemma damp (A B:Band) (x r t:ℝ):
  echo (fun w:Spectrum K=>toll A B w.z) (fun w=>x-w.z) r 0 t=
   (↑(kernel K A B 0 t*exp (-(t*(x-1/2)))):ℂ):=by
 rw [Complex.ofReal_mul,Complex.ofReal_exp]
 refine HasSum.tsum_eq (((kernel_sum K A B 0 t).mul_right _).congr_fun (fun w=> ?_))
 rw [sample,pow_zero,mul_one,mul_assoc,carrier, ←Complex.exp_add,pulse]
 congr 2
 push_cast
 ring
lemma line_test (A B:Band) (σ C:ℝ)
   (obs: ∀ᶠ t in atTop, |kernel K A B 0 t| ≤ σ*kernel K A B 0 t+C*t)
   (mode:σ=0∨ ∀w:Spectrum K,w.z.im≠0):
   RH K:=by
 by_contra bad
 obtain ⟨x,i,hx,gap,min⟩:=violator K bad
 let c (w:Spectrum K):=toll A B w.z
 let z (w:Spectrum K):=x-w.z
 have stable (w:Spectrum K):0<(z w).re:=by
   rw [Complex.sub_re,Complex.ofReal_re]
   nlinarith [w.strip.2]
 let r:= ‖z i‖
 have hr:0<r:=(stable i).trans_le (Complex.re_le_norm _)
 have basis:PoleTest.Basis c z r:=⟨(corners_sum K A B).summable.norm,hr,stable,min⟩
 obtain ⟨b,hb,bl⟩:=exists_between gap
 let δ:=x-1/2-b
 obtain ⟨T,hT⟩:=eventually_atTop.mp ((eventually_gt_atTop 0).and obs)
 refine basis.impossible (σ:=σ) (M:= |C| / δ) (hT T le_rfl).1 hb ?_ ?_
   (i:=i) rfl (toll_ne K A B i) ?_ ?_
 · intro t ht
   obtain ⟨tp,le⟩:=hT _ ht
   have bound:C*t≤ |C| / δ*exp (t*δ):=by
    have hd:0< δ:=sub_pos.mpr bl
    have ht' :t*δ≤exp (t*δ):=by linarith only [add_one_le_exp (t*δ)]
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) tp.le).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
   unfold c z
   rw [damp,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),Complex.ofReal_re,
    show-(t*b)= t*δ+ -(t*(x-1/2)) by (first | ring1 | nlinarith),exp_add,
    ←mul_assoc (|C| / δ), ←mul_assoc σ,←add_mul]
   exact mul_le_mul_of_nonneg_right (le.trans (by gcongr)) (exp_pos _).le
 · refine mode.imp_right (fun h w e=>h w ?_)
   have:=congrArg Complex.im e
   simp [z] at this
   exact this
 · exact (finite_disk K x).subset (fun w (e:z w=z i)=>
    (congrArg (‖·‖) e).trans_lt gap)
 · intro w e
   exact congrArg (toll A B) (sub_right_inj.mp e)
lemma pairs_two {i:ℝ} (hi:0< i):pairs {0,i}={(0,i)}:=by
 ext ⟨x,y⟩
 simp [mem_pairs]
 constructor
 · rintro ⟨hx,hy,lt⟩;grind
 · rintro ⟨rfl,rfl⟩
   exact ⟨Or.inl rfl,Or.inr rfl,hi⟩
variable {K} {D H:ℝ} {A:Band} {m:ℕ}
omit [IsGalois ℚ K] in
lemma Shadow.listen (h:Shadow K D A m H):
  ∃B:ℝ,0≤B∧ ∀ᶠ t in atTop, ∀c,Hue K c→
    -(B*t)≤blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t):=by
 obtain ⟨C,L,hc,hl,test⟩:=h.law (m+1) 1 (by (first | positivity | nlinarith)) zero_lt_one
 refine ⟨C+|down K A m+H+1|,by (first | positivity | nlinarith),?_⟩
 filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 10] with t gt high c hue
 have pos:0< t:=by (first | positivity | nlinarith)
 have g:Gaps L {t}:=by
  constructor
  · simpa
  · intro i hi j hj lt
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    subst j
    rcases hi with rfl | rfl
    · simpa using gt
    · exact (lt_irrefl _ lt).elim
 let f (i:ℝ):=if i=0 then (m:ℝ) else 1
 have amount:Amount (m+1) {t} m f:=
  ⟨h.low,ite_eq_left rfl,by simp [f,pos.ne',high_amt high],by simp [f,pos.ne,pos.ne']⟩
 specialize test g (Or.inl (by simp)) amount (fun i=>if i=0 then 1 else c)
  (fun _ _=>by split;exact hue_one K;exact hue)
 simp [energyFee,payPairs,pairs_two pos,f,pos.ne',ideal,ping,exactBand] at test
 have low:(1:ℝ)≤ m:=by exact_mod_cast h.low
 let v:=down K A m+H+1
 have ht:1≤ t:=by linarith only [high]
 have posm:(0:ℝ)< m:=zero_lt_one.trans_le low
 apply (mul_le_mul_iff_right₀ posm).mp
 have lower:=mul_le_mul_of_nonneg_right low (mul_nonneg (add_nonneg hc (abs_nonneg v)) pos.le)
 have pad:=le_mul_of_one_le_right (abs_nonneg v) ht
 have cap:=le_abs_self v
 dsimp [v] at lower pad cap
 linarith only [test,lower,pad,cap]
local instance cabLaunchInst0610x1:(fun {t:Sort _} (_:t)=>t) (@ratGal):= @ratGal
lemma rat_frequency_ne (w:Spectrum ℚ):w.z.im≠0:=by
 intro e
 apply no_real_zero w.z.re
 have z:(w.z.re:ℂ)=w.z:=Complex.ext rfl e.symm
 rw [z]
 exact w.root
theorem Shadow.line (h:Shadow K D A m H):RH ℚ∧RH K:=by
 obtain ⟨B,hb,obs⟩:=h.listen
 have dg:=one_d K
 have rat:RH ℚ:=by
  apply line_test ℚ A refBand 1 (2*B) _ (.inr rat_frequency_ne)
  filter_upwards [obs,eventually_ge_atTop 0] with t g tp
  have bot:=g 0 ⟨neg_nonpos.mpr (inv_nonneg.mpr (d_pos K).le),zero_le_one⟩
  simp only [blend,zero_mul,sub_zero,one_mul,zero_add] at bot
  exact abs_le.mpr ⟨by linarith only [bot],by linarith only [mul_nonneg hb tp]⟩
 refine ⟨rat, ?_⟩
 let E:=envelope ℚ D
 apply line_test K A refBand 0 (d K*B+(d K+1)*E) _ (.inl rfl)
 filter_upwards [obs,eventually_ge_atTop 1] with t g tp
 set x:=kernel ℚ A refBand 0 t
 set y:=kernel K A refBand 0 t
 have q: |x| ≤E:=envelope_bound ℚ h.shelf (shelf_ref h.shelf.large) (.inr rat)
 have lo: -(B*t)≤y:=by simpa [blend] using g 1 (hue_one K)
 have hi:y≤d K*B*t+(d K+1)*x:=by
  have dp:=d_pos K
  have a: -(B*t)≤blend (-(d K)⁻¹) x y:=
   g _ ⟨le_rfl,(neg_nonpos.mpr (inv_nonneg.mpr dp.le)).trans zero_le_one⟩
  unfold blend at a
  have scaled:=mul_le_mul_of_nonneg_left a dp.le
  rw [mul_add,←mul_assoc (d K) _ y,mul_neg (d K) (d K)⁻¹,mul_inv_cancel₀ dp.ne',
   ←mul_assoc (d K) _ x,mul_sub,mul_neg (d K) (d K)⁻¹,mul_inv_cancel₀ dp.ne'] at scaled
  linarith only [scaled]
 have xl:=(abs_le.mp q).2
 have en:=(abs_nonneg x).trans q
 have dp:=d_pos K
 have dt:=le_mul_of_one_le_left (mul_nonneg hb (zero_le_one.trans tp)) dg
 have ex:=mul_le_mul_of_nonneg_left (xl.trans (le_mul_of_one_le_right en tp))
  (add_nonneg dp.le zero_le_one)
 have bump:=mul_nonneg (add_nonneg dp.le zero_le_one) (mul_nonneg en (zero_le_one.trans tp))
 exact abs_le.mpr ⟨by linarith only [dt,bump,lo],by linarith only [hi,ex]⟩
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally
open scoped Topology
def tone (u t:ℝ):=Complex.exp (u*t*Complex.I)
lemma norm_tone (u t:ℝ): ‖tone u t‖ =1:=by
 rw [tone,Complex.norm_exp,←Complex.ofReal_mul,Complex.re_ofReal_mul,
  Complex.I_re,mul_zero,exp_zero]
lemma tone_zero (t:ℝ):tone 0 t=1:=by simp [tone]
lemma tone_add (u v t:ℝ):tone (u+v) t= tone u t*tone v t:=by
 simp [tone,add_mul,Complex.exp_add]
structure Stroke where
 times:Finset ℝ
 wt:ℝ→ℝ
 nn: ∀i∈ times,0≤wt i
 total:(∑i∈ times,wt i)=1
def Stroke.probe (s:Stroke) (u:ℝ):=
 ∑i∈ s.times,s.wt i*tone u i
def Stroke.Ready (s:Stroke) (L B:ℝ):=
 Gaps L s.times∧
 ∀i∈ s.times,2*exp (-i/10)≤ s.wt i∧B*s.wt i≤1
structure Wash (L B:ℝ) where
 stroke:ℕ→Stroke
 ready: ∀ᶠ n in atTop,(stroke n).Ready L B
 fee:Tendsto (fun n=>energyFee (stroke n).times (stroke n).wt) atTop (𝓝 0)
 probe (u:ℝ):Tendsto (fun n=>(stroke n).probe u) atTop (𝓝 (if u=0 then 1 else 0))
namespace Harm
def note (n:ℕ):=1/(n+1:ℝ)
lemma interval (n:ℕ): ∃m≥n,
  (∑k∈ Finset.Ico n m,note k)∈ Set.Icc (n+1:ℝ) (n+2):=by
 have ex: ∃m,(n+1:ℝ)≤ ∑k∈ Finset.Ico n m,note k:=by
  obtain ⟨m,mn,big⟩:=((eventually_ge_atTop n).and (tendsto_sum_range_one_div_nat_succ_atTop.eventually
   (eventually_ge_atTop (n+1+ ∑k∈ Finset.range n,note k)))).exists
  refine ⟨m,?_⟩
  rw [Finset.sum_Ico_eq_sub _ mn,le_sub_iff_add_le]
  exact big
 have h:=Nat.find_spec ex
 have gt:n<Nat.find ex:=by
  by_contra! le
  rw [Finset.Ico_eq_empty_of_le le,Finset.sum_empty] at h
  (first | positivity | nlinarith)
 refine ⟨_,gt.le,h,?_⟩
 obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (show Nat.find ex≠0 by omega)
 have small:=Nat.find_min ex (show k<Nat.find ex by omega)
 rw [hk,Finset.sum_Ico_succ_top (by omega)]
 have:note k≤1:=by unfold note;exact (div_le_one (by positivity)).mpr (by simp)
 (first | positivity | nlinarith)
def last (n):=(interval n).choose
def span (n):=Finset.Ico n (last n)
def mass (n):= ∑k∈ span n,note k
lemma last_ge (n):n≤last n:=(interval n).choose_spec.1
lemma mass_ge (n:ℕ):(n+1:ℝ)≤ mass n:=(interval n).choose_spec.2.1
lemma mass_le (n):mass n≤n+2:=(interval n).choose_spec.2.2
def slot (a:ℝ) (k:ℕ):=a*(k+1)
variable {a:ℝ}
lemma slot_strict (ha:0<a):StrictMono (slot a):=
 by intro i j hij;unfold slot;gcongr
def weight (a:ℝ) (n:ℕ) (i:ℝ):=a/mass n/i
lemma weight_slot (ha:0<a) (n k:ℕ):
  weight a n (slot a k)=note k/mass n:=by
 rw [weight,slot,note]
 have hm:0< mass n:=lt_of_lt_of_le (by positivity) (mass_ge n)
 field_simp
def beat (ha:0<a) (n:ℕ):Stroke where
 times:=(span n).image (slot a)
 wt:=weight a n
 nn i hi:=by
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hi
  have hm:0< mass n:=lt_of_lt_of_le (by positivity) (mass_ge n)
  unfold weight slot
  positivity
 total:=by
  rw [Finset.sum_image (slot_strict ha).injective.injOn]
  simp_rw [weight_slot ha]
  rw [←Finset.sum_div]
  exact div_self (by change mass n≠0;nlinarith [mass_ge n])
lemma gaps (ha:0<a) (n:ℕ):Gaps a (beat ha n).times:=by
 constructor
 · intro i h
   obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp h
   (simp-failIfUnchanged only [slot] at*; first | positivity | nlinarith)
 · intro i hi j hj lt
   obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hj
   rcases Finset.mem_insert.mp hi with rfl | hi
   · (simp-failIfUnchanged only [slot] at*; first | positivity | nlinarith)
   obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp hi
   have diff:(m:ℝ)+1≤k:=by exact_mod_cast (slot_strict ha).lt_iff_lt.mp lt
   unfold slot
   linarith only [mul_le_mul_of_nonneg_left diff ha.le]
lemma fee (ha:0<a) (n:ℕ):
  energyFee (beat ha n).times (beat ha n).wt=a/mass n:=by
 refine Eq.trans ?_ ((congrArg (· *(a/mass n)) (beat ha n).total).trans (one_mul _))
 rw [energyFee,Finset.sum_mul]
 refine Finset.sum_congr rfl (fun i hi=> ?_)
 rw [sq,mul_assoc]
 congr 1
 exact div_mul_cancel₀ _ ((gaps ha n).pos _ hi).ne'
lemma ready (B:ℝ):
   ∀ᶠ n in atTop, ∀a (ha:0<a),1≤a→(beat ha n).Ready a B:=by
 have t:=(tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
   (tendsto_id.atTop_div_const (by (first | positivity | nlinarith):(0:ℝ)<10))
 obtain ⟨R,h⟩:=eventually_atTop.mp (t.eventually (ge_mem_nhds (by (first | positivity | nlinarith):(0:ℝ)<1/400)))
 filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max R B))]
   with n big a ha one
 refine ⟨gaps ha n,?_⟩
 intro i hi
 obtain ⟨k,hk,e⟩:=Finset.mem_image.mp hi
 have nk:=(Finset.mem_Ico.mp hk).1
 have ni:(n:ℝ)+1≤ i:=by
   rw [←e,slot]
   exact (add_le_add (Nat.cast_le.mpr nk) le_rfl).trans (le_mul_of_one_le_left (by positivity) one)
 change _≤weight a n i∧B*weight a n i≤1
 rw [weight,div_div,←mul_div_assoc]
 have mn:=mass_ge n
 have ip:0< i:=lt_of_lt_of_le (by positivity) ni
 have p:0< mass n*i:=mul_pos (lt_of_lt_of_le (by positivity) mn) ip
 rw [le_div_iff₀ p,div_le_iff₀ p]
 constructor
 · have sm:(i/10)^2*exp (-(i/10))≤1/400:=
    h i (by linarith only [ni,(le_max_left R B).trans big])
   rw [neg_div]
   have cm:mass n≤2*i:=by linarith only [ni,mass_le n,Nat.cast_nonneg (α:=ℝ) n]
   linarith only [one,sm,mul_le_mul_of_nonneg_right cm (mul_nonneg ip.le (exp_pos (-(i/10))).le)]
 · have bot:B≤ mass n:=by linarith only [mn,(le_max_right R B).trans big]
   have ai:a≤ i:=by
    rw [←e,slot]
    exact le_mul_of_one_le_right ha.le (by simp)
   rw [one_mul]
   exact (mul_le_mul_of_nonneg_right bot ha.le).trans
    (mul_le_mul_of_nonneg_left ai (lt_of_lt_of_le (by positivity) mn).le)
private lemma oscillation (f:ℕ→ℂ) (h: ∀k, ‖f k‖ =1) (n m:ℕ) (le:n≤ m):
  ‖∑k∈ Finset.Ico n m,note k*(f k-f (k+1))‖ ≤2*note n:=by
 have part (j:ℕ) (nj:n≤j):
   ‖(∑k∈ Finset.Ico n j,note k*(f k-f (k+1)))+note j*f j‖ ≤
    2*note n-note j:=by
  induction j,nj using Nat.le_induction with
  | base=>
   rw [Finset.Ico_self,Finset.sum_empty,zero_add,norm_mul,h,Complex.norm_real]
   rw [Real.norm_of_nonneg (show 0≤note n by unfold note;positivity)]
   linarith
  | succ j nj ih=>
   rw [Finset.sum_Ico_succ_top nj,mul_sub, ←add_sub_assoc,
    sub_add, ←sub_mul, ←Complex.ofReal_sub]
   apply (norm_sub_le ..).trans
   rw [norm_mul,h,Complex.norm_real]
   have d:note (j+1)≤note j:=by unfold note;gcongr;omega
   rw [Real.norm_of_nonneg (sub_nonneg.mpr d)]
   linarith only [ih]
 set s:= ∑k∈ Finset.Ico n m,note k*(f k-f (k+1))
 have up:=norm_sub_le (s+note m*f m) (note m*f m)
 rw [add_sub_cancel_right,norm_mul,h,Complex.norm_real] at up
 rw [Real.norm_of_nonneg (show 0≤note m by unfold note;positivity)] at up
 exact up.trans (by linarith only [part m le])
lemma probe_bound (ha:0<a) (n:ℕ) (u:ℝ):
   ‖(beat ha n).probe u‖ *mass n* ‖tone u a-1‖ ≤2*note n:=by
 have mp:0< mass n:=by nlinarith [mass_ge n]
 rw [norm_sub_rev,
   show ‖(beat ha n).probe u‖ *mass n= ‖(beat ha n).probe u*mass n‖ by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg mp.le],
   ←norm_mul]
 apply le_trans (b:= ‖∑k∈ span n,
   note k*(tone u (slot a k)-tone u (slot a (k+1)))‖)
 · apply le_of_eq;congr 1
   rw [Stroke.probe,beat]
   dsimp
   rw [Finset.sum_image (slot_strict ha).injective.injOn,Finset.sum_mul,Finset.sum_mul]
   refine Finset.sum_congr rfl (fun k _=> ?_)
   have shift:tone u (slot a (k+1))= tone u (slot a k)*tone u a:=by
    rw [show slot a (k+1)= slot a k+a by simp only [slot,Nat.cast_add,Nat.cast_one];ring]
    simp only [tone,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
   rw [weight_slot ha,shift,mul_right_comm _ _ (mass n:ℂ),Complex.ofReal_div,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr mp.ne'),mul_assoc,mul_one_sub]
 exact oscillation (fun k=>tone u (slot a k)) (fun _=>norm_tone ..) _ _ (last_ge n)
lemma note_limit:Tendsto note atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
lemma note_pos (n:ℕ):0<note n:=by unfold note;positivity
lemma avoids_alias (L u:ℝ):
   ∀ᶠ n in atTop, |u| /2*note n≤ ‖tone u (L+note n)-1‖ :=by
 by_cases h:tone u L=1
 · have t:=note_limit.const_mul |u|
   rw [mul_zero] at t
   filter_upwards [t.eventually (ge_mem_nhds (by (first | positivity | nlinarith):(0:ℝ)<1/2))] with n sm
   let x:ℂ:=u*note n*Complex.I
   have eq: ‖x‖ = |u| *note n:=by simp [x,abs_of_pos (note_pos n)]
   have add:tone u (L+note n)= tone u L*Complex.exp x:=by
    simp only [tone,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add,x]
   rw [add,h,one_mul]
   have small: ‖x‖ ≤1/2:=by rw [eq];exact sm
   have e:=Complex.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤1 by linarith only [small])
   rw [←mul_div_right_comm,←eq]
   have gap:=norm_sub_norm_le x (Complex.exp x-1)
   rw [norm_sub_rev x (Complex.exp x-1)] at gap
   nlinarith only [e,gap,small,norm_nonneg x]
 · have t:Tendsto (fun n=>tone u (L+note n)) atTop (𝓝 (tone u L)):=by
    unfold tone
    apply Tendsto.cexp
    have a:=note_limit.const_add L
    rw [add_zero] at a
    exact (a.ofReal.const_mul _).mul_const _
   exact ((note_limit.const_mul (|u| /2)).eventually_lt (t.sub_const 1).norm
    (by rw [mul_zero];exact norm_pos_iff.mpr (sub_ne_zero.mpr h))).mono (fun _=>le_of_lt)
lemma mass_limit:Tendsto mass atTop atTop:=
 tendsto_atTop_mono (fun n=>by nlinarith [mass_ge n]) tendsto_natCast_atTop_atTop
end Harm
open Harm
theorem wash {L:ℝ} (h:1≤L) (B:ℝ):Nonempty (Wash L B):=by
 have hp (n):0<L+note n:=by nlinarith [note_pos n]
 refine ⟨fun n=>beat (hp n) n, ?_, ?_, ?_⟩
 · filter_upwards [ready B] with n hn
   obtain ⟨g,r⟩:=hn _ (hp n) (by nlinarith [note_pos n])
   exact ⟨⟨g.pos,fun i hi j hj lt=>(le_add_of_nonneg_right (note_pos n).le).trans
     (g.gap i hi j hj lt)⟩,r⟩
 · simp_rw [fee]
   exact (note_limit.const_add L).div_atTop mass_limit
 · intro u
   split
   · subst u
     apply tendsto_const_nhds.congr
     intro n
     rw [Stroke.probe]
     simp_rw [tone_zero,mul_one, ←Complex.ofReal_sum,Stroke.total,Complex.ofReal_one]
   rename_i hu
   rw [tendsto_zero_iff_norm_tendsto_zero]
   refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_
     ((tendsto_const_nhds (x:=4/ |u|)).div_atTop mass_limit)
   filter_upwards [avoids_alias L u] with n hn
   have m:=mass_ge n
   have mp:0< mass n:=lt_of_lt_of_le (by positivity) m
   rw [le_div_iff₀ mp,le_div_iff₀ (abs_pos.mpr hu)]
   apply le_of_mul_le_mul_right _ (note_pos n)
   linarith only [probe_bound (hp n) n u,
     mul_le_mul_of_nonneg_left hn (mul_nonneg (norm_nonneg ((beat (hp n) n).probe u)) mp.le)]
end OAI.NumberTheory.RankCircuits.DES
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
theorem distance (i) {y:ℝ} (e:y≤ p.shelf i):
  1+ |y-((Module.finrank ℚ K:ℕ):ℝ)*p.wall i| ≤
  (p.shelf i-y)+((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+p.B+20):=by
 have b:1+ |p.shelf i-((Module.finrank ℚ K:ℕ):ℝ)*p.wall i| ≤
   ((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+p.B+20):=by
  unfold shelf ideal HR.vol wall
  have g:0≤HR.gaussianVol∧HR.gaussianVol≤4:=by
   unfold HR.gaussianVol
   have lo:1≤2*Real.pi:=by linarith only [Real.pi_gt_three]
   have hi:=log_le_sub_one_of_pos (zero_lt_one.trans_le lo)
   constructor<;>linarith only [log_nonneg lo,hi,Real.pi_lt_four]
  have d:1≤(finrank ℚ K:ℝ):=by exact_mod_cast (show 1≤ finrank ℚ K from Module.finrank_pos)
  have n:=zero_le_one.trans d
  have x:=mul_nonneg n (rdLog_nonneg K)
  have yb:=mul_nonneg n (zero_le_one.trans p.bound)
  have j:=mul_nonneg n g.1
  have l:=mul_le_mul_of_nonneg_left g.2 n
  rw [←le_sub_iff_add_le',abs_le]
  constructor<;>linarith only [x,yb,j,l,d,ell_one _ (p.good.ratio i),
   (p.band i).ell_pos,p.error_bound i]
 rw [←le_sub_iff_add_le',abs_le] at b ⊢
 constructor<;>linarith only [b.1,b.2,e]
theorem rent (i) {y δ:ℝ} (pos:0< δ)
   (small:δ*(p.t.a*((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+p.B+20))≤ p.eps/p.B)
   (e:p.u*y≤ p.limit i):
   p.h*(δ*(1+ |y-((Module.finrank ℚ K:ℕ):ℝ)*p.wall i|))≤
   p.eps*(p.limit i-p.u*y)+p.eps/p.B:=by
 have b:=le_of_mul_le_mul_left e p.u_pos
 apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
   (p.distance i b) pos.le) p.h_pos.le).trans
 rw [mul_add,mul_add,limit,←mul_sub]
 apply add_le_add
 · rw [←mul_assoc,←mul_assoc]
   apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr b)
   unfold h u
   have l:0<(p.t.L:ℝ):=Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)
   have d:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
   have t:1≤rdLog K+p.B+20:=by linarith only [rdLog_nonneg K,p.bound]
   have i:δ*(p.t.a*(finrank ℚ K:ℝ))≤ p.eps:=
    (mul_le_mul_of_nonneg_left
     (le_mul_of_one_le_right (mul_nonneg p.t.scale.freq.le d.le) t) pos.le).trans
      (small.trans (div_le_self p.eps_pos.1.le p.bound))
   field_simp
   linarith only [i]
 · unfold h
   have l:1≤(p.t.L:ℝ):=by exact_mod_cast (show 1≤ p.t.L from p.t.scale.pos.trans_le p.t.scale.lower)
   have t:0≤rdLog K+p.B+20:=by linarith only [rdLog_nonneg K,p.bound]
   apply (mul_le_mul_of_nonneg_right (div_le_self p.t.scale.freq.le l)
    (mul_nonneg pos.le (mul_nonneg (Nat.cast_nonneg _) t))).trans
   linarith only [small]
theorem sharp {ι:K →+* F} (c:Calibrated P ι)
   (C g B a:ℝ) (pc:1≤C) (pb:1≤B) (pa:0<a):
   ∃W:ℝ, ∀p:Plan K,p.C=C→ p.g= g→ p.B=B→ p.t.a=a→
     (∀i,W≤ p.w i)→Nonempty (p.Margin P ι 0):=by
 have bp:=zero_lt_one.trans_le pb
 have dp:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 have gp:=mul_pos (mul_pos pa dp) (show 0<rdLog K+B+20 by linarith only [rdLog_nonneg K,pb])
 obtain ⟨δ,pos,small⟩: ∃δ:ℝ,0< δ∧
     δ*(a*((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+B+20))≤exp (-g)/B:=
   ⟨_/_,div_pos (div_pos (exp_pos _) bp) gp,
     (div_mul_cancel₀ _ gp.ne').le⟩
 obtain ⟨W,cal⟩:=eventually_atTop.mp
   (c 1 (min (a/C) (1/B)) (C*a) δ (by decide)
     (lt_min (div_pos pa (zero_lt_one.trans_le pc)) (one_div_pos.mpr bp)) pos)
 refine ⟨W,?_⟩
 rintro p rfl rfl rfl rfl wide
 refine ⟨fun i=>p.refCost i-p.eps/p.B,?_,?_⟩
 · simp only [sub_sub_cancel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero]
   exact (mul_le_mul_of_nonneg_right p.good.count (div_nonneg p.eps_pos.1.le bp.le)).trans_eq
     (mul_div_cancel₀ _ bp.ne')
 intro i x f e
 have wide' :W≤ p.wall i:=by unfold wall;nlinarith [wide i]
 have d:=cal _ wide' _ ((min_le_left ..).trans (p.good.lower i))
   (p.good.upper i) (p.good.ratio i) ((min_le_right ..).trans (p.good.gap i)) x f.cube f.tagged
 norm_num only [Nat.cast_one,one_pow,one_mul] at d
 unfold refCost
 linarith only [p.rent i pos small e,mul_le_mul_of_nonneg_left d p.h_pos.le]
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
namespace Plan
variable (p:Plan K)
theorem sensor_fee (i):
   p.h*((p.band i).feeG (p.w i)+100/(p.band i).a*(wt K*p.error i))≤
   p.refCost i+p.price i*p.limit i+(100*p.C)*(p.u*p.error i):=by
 rw [mul_add,Band.feeG_eq _ K,mul_add]
 apply add_le_add
 · apply add_le_add (le_refl _)
   rw [show wt K*(p.band i).mu=(p.band i).mu/((Module.finrank ℚ K:ℕ):ℝ) by unfold wt;ring,
     ←mul_assoc,p.price_eq,mul_assoc]
   change p.price i*(p.u*p.ideal i)≤_
   rw [limit,shelf]
   gcongr
   · exact (p.price_bound i).1.le
   · exact p.u_pos.le
   · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (p.error_bound i).1)
 · unfold h u wt
   have lp:0<(p.t.L:ℝ):=Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)
   have dp:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
   have bp:=(p.band i).pos
   have l:=(div_le_iff₀ (zero_lt_one.trans_le p.abs)).mp (p.good.lower i)
   field_simp
   linarith only [mul_le_mul_of_nonneg_right l (p.error_bound i).1]
def cap:=p.u*p.size
variable {p} [Fintype N]
namespace Raw
variable {ι:K →+* F} (a:p.Raw P ι N)
theorem base (i):
  (Fintype.card N:ℝ)*(p.shelf i-9*p.error i)≤
  log (a.s i).card-(Fintype.card N:ℝ)*(p.band i).ell:=by
 unfold shelf ideal error
 nlinarith [(a.letters i).size]
variable [Nonempty N]
theorem entropy:
  p.cap+ ∑i,p.limit i≤ p.t.eu K N*a.x.e+9*p.eps:=by
 have b:(Fintype.card N:ℝ)*(p.size+ ∑i,(p.shelf i-9*p.error i))≤a.x.e:=by
  rw [a.ok.e,p.log_card,mul_add,Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _=>a.base i)
 apply le_trans _ (add_le_add
  (mul_le_mul_of_nonneg_left b (p.t.eu_pos (K:=K) N).le)
  (mul_le_mul_of_nonneg_left p.errors (by norm_num)))
 simp_rw [limit]
 rw [p.emul,cap,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
 exact le_of_eq (by ring)
theorem liquid:
   p.t.hu N*a.x.liquid (p.ticket ι a.msg)≤
   p.θ*p.cap+ ∑i,(p.refCost i+p.price i*p.limit i)+100*p.C*p.eps:=by
 have b:=a.ok.liquid p.depth p.depth_pos p.cue (by
   intro i l σ
   obtain ⟨c,e⟩:=p.good.forecast i σ
   exact ⟨fun z=>c (z l),fun m=>e (m l)⟩)
 apply (mul_le_mul_of_nonneg_left b (p.t.hu_pos N).le).trans
 rw [p.cue_cost,mul_add,p.hmul,Finset.mul_sum,add_assoc]
 apply add_le_add
 · rw [cap,mul_left_comm p.θ,←mul_assoc p.u,←p.postage_eq,
    mul_assoc p.h,←p.hmul (N:=N),rate]
   exact le_of_eq (by ring)
 · apply (Finset.sum_le_sum fun i _=>p.sensor_fee i).trans
   rw [Finset.sum_add_distrib,←Finset.mul_sum]
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p.errors (by linarith only [p.abs]))
end Raw
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
open Classical
variable {A B C:Type} {f:E.Ω→A} {g:E.Ω→B}
variable {c d:E.Chart} {p:E.Spot} {a:E.Key} {r:E.Root}
 {s t:Set E.Root} {u v:Set E.Spot} {ι:Type*}
namespace Uses
lemma mono (h:Uses u f) (l:u⊆v):Uses v f:=
 fun _ _ hh↦h fun _ hm↦hh _ (l hm)
lemma const (x:A):Uses u (fun _=>x):=fun _ _ _=>rfl
lemma spot (m:p∈u):Uses u p.sym:=fun _ _ h=>h _ m
lemma root (m:Spot.root r∈u):Uses u r.sym:=spot m
lemma pad (m:Spot.key a∈u):Uses u a.pad:=spot m
lemma of (h:Uses u f) (k: ∀x y,f x= f y→ g x= g y):Uses u g:=
 fun x y hh=>k x y (h hh)
lemma map (h:Uses u f) (k:A→B):Uses u (k∘f):=
 h.of fun _ _ e=>congrArg k e
lemma map₂ (h:Uses u f) (j:Uses u g) (k:A→B→C):
  Uses u (fun ω=>k (f ω) (g ω)):=
 fun _ _ hh=>congrArg₂ k (h hh) (j hh)
lemma pi {I:Type} {A:I→Type} {f:(i:I)→E.Ω→A i}
  (h: ∀i,Uses u (f i)):Uses u (fun ω i=>f i ω):=
 fun _ _ hh=>funext fun i=>h i hh
lemma inter (h:Uses u f) (j:Uses v f):Uses (u∩v) f:=by
 intro x y hh
 let z:E.Ω:=fun p=>if p∈u then x p else y p
 refine (h (y:=z) ?_).trans (j ?_)
 · intro p m
   simp [Spot.sym,z,m]
 intro p m
 by_cases hp:p∈u
 · simpa [Spot.sym,z,hp] using hh p ⟨hp,m⟩
 · simp [Spot.sym,z,hp]
lemma levels (n):Uses {p:E.Spot | p.level≤n} (Env.levels n):=
 fun _ _ h=>Prod.ext
  (funext fun r=>h (.root r) (Nat.zero_le _))
  (funext fun _=>funext fun _=>funext fun _=>h (.key ⟨_,_,_⟩) (Fin.isLt _))
lemma arg (a:E.Key):Uses {p:E.Spot | p.level≤a.n} a.arg:=
 (levels _).map _
lemma level (h:Uses u a.arg) (k: ∀p∈u,p.level≤a.n→ p∈v):
  Uses v a.arg:=
 (h.inter (arg a)).mono fun p m=>k p m.1 m.2
lemma res (h:Uses u a.arg) (m:Spot.key a∈u):Uses u a.res:=
 h.map₂ (pad m) _
end Uses
namespace Chart
lemma emb_at (m:p∈c) (x):p.sym (c.emb x)=x ⟨p,m⟩:=
 dite_eq_left m
@[simp] lemma read_emb (c:E.Chart) (x):c.read (c.emb x)=x:=
 funext fun p=>emb_at p.2 _
lemma uses_read (c:E.Chart):Uses c c.read:=
 fun _ _ h=>funext fun p=>h _ p.2
lemma sound_empty:Sound (∅ :E.Chart):=by simp [Sound]
lemma within_empty:Within ∅ s:=by simp [Within]
lemma Sound.union (h:c.Sound) (j:d.Sound):Sound (c∪d):=by
 intro a m
 rcases Finset.mem_union.mp m with l|r
 · exact ⟨(h _ l).1,(h _ l).2.mono (Finset.subset_union_left)⟩
 · exact ⟨(j _ r).1,(j _ r).2.mono (Finset.subset_union_right)⟩
lemma Within.union (h:c.Within s) (j:d.Within s):Within (c∪d) s:=
 fun _ m=>(Finset.mem_union.mp m).elim (h _) (j _)
lemma Within.mono (h:c.Within s) (l:s⊆ t):c.Within t:=
 fun _ m=>l (h _ m)
lemma Within.down (h:d.Within s) (l:c⊆d):c.Within s:=
 fun _ m=>h _ (l m)
lemma Sound.inter (h:c.Sound) (j:d.Sound):Sound (c∩d):=by
 intro a m
 obtain ⟨l,r⟩:=Finset.mem_inter.mp m
 exact ⟨(h _ l).1,by rw [Finset.coe_inter];exact (h _ l).2.inter (j _ r).2⟩
lemma Sound.root_of_nonempty (h:c.Sound) (m:c.Nonempty):
  ∃r,Spot.root r∈c:=by
 obtain ⟨p,mp,hp⟩:=Finset.exists_min_image c Spot.level m
 cases p with
 | root r=>exact ⟨r,mp⟩
 | key a=>
  obtain ⟨leg,u⟩:=h a mp
  obtain ⟨x,y,n⟩:=leg.nonconst
  have:Uses ∅ a.arg:=u.level fun p pq l=>(Nat.not_lt.mpr l (by
   show a.n< p.level
   exact hp _ pq)).elim
  exact (n (this (by simp))).elim
lemma Sound.disjoint (h:c.Sound) (j:d.Sound)
  (hc:c.Within s) (hd:d.Within t) (disj:Disjoint s t):
  Disjoint c d:=by
 refine Finset.disjoint_left.mpr ?_
 intro p m n
 obtain ⟨r,mr⟩:=(h.inter j).root_of_nonempty ⟨p,Finset.mem_inter.mpr ⟨m,n⟩⟩
 exact Set.disjoint_left.mp disj (hc _ (Finset.mem_inter.mp mr).1)
  (hd _ (Finset.mem_inter.mp mr).2)
lemma Sound.sub (h:d.Sound) (sub:c⊆d)
  (close: ∀a,Spot.key a∈c→ ∀p∈d,p.level≤a.n→ p∈c):
  c.Sound:=
 fun _ m=>⟨(h _ (sub m)).1,(h _ (sub m)).2.level (close _ m)⟩
lemma Sound.insert_key (h:c.Sound) (leg:a.Legal) (u:Uses c a.arg):
   Sound (insert (.key a) c):=by
 intro b m
 rcases Finset.mem_insert.mp m with e|l
 · cases e
   exact ⟨leg,u.mono (Finset.subset_insert ..)⟩
 · exact ⟨(h _ l).1,(h _ l).2.mono (Finset.subset_insert ..)⟩
lemma Within.insert_key (h:c.Within s):Within (insert (.key a) c) s:=by
 intro r m
 exact h r (by simpa using m)
def roots (s:Finset E.Root):E.Chart:=
 s.map ⟨Spot.root,fun _ _ e=>Spot.root.inj e⟩
@[simp] lemma mem_roots {s:Finset E.Root}:Spot.root r∈roots s↔r∈ s:=by
 refine ⟨?_,fun h=>Finset.mem_map.mpr ⟨r,h,rfl⟩⟩
 intro h
 obtain ⟨r',hr',e⟩:=Finset.mem_map.mp h
 exact Spot.root.inj e ▸ hr'
@[simp] lemma key_notMem_roots {s:Finset E.Root}:Spot.key a∉roots s:=by
 simp [roots]
lemma sound_roots (s:Finset E.Root):(roots s).Sound:=fun _ m=>
 (key_notMem_roots m).elim
lemma within_roots (s:Finset E.Root):(roots s).Within s:=
 fun _ m=>mem_roots.mp m
end Chart
lemma Uses.emb (h:Uses c f) (x):f (c.emb (c.read x))= f x:=
 h fun _ m=>c.emb_at m _
lemma Uses.range_emb (h:Uses c f):Set.range (f∘c.emb)= Set.range f:=
 Set.Subset.antisymm (Set.range_comp_subset_range ..)
  (by rintro _ ⟨x,rfl⟩;exact ⟨_,h.emb x⟩)
def canvas (s:Set E.Root):Filter E.Chart:=
 Filter.map Subtype.val (atTop (α:={c:E.Chart // c.Sound∧c.Within s}))
lemma eventually_canvas:
  ∀ᶠ c:E.Chart in canvas s,c.Sound∧c.Within s:=
 eventually_map.mpr (Eventually.of_forall Subtype.property)
lemma Chart.Sound.canvas (h:c.Sound) (w:c.Within s):
  ∀ᶠ d in Env.canvas s,c⊆d:=
 eventually_map.mpr
  (eventually_ge_atTop (⟨c,h,w⟩:{c:E.Chart // c.Sound∧c.Within s}))
instance:(canvas s).NeBot:=by
 let C:={c:E.Chart // c.Sound∧c.Within s}
 have:Nonempty C:=⟨⟨∅,Chart.sound_empty,Chart.within_empty⟩⟩
 have:IsDirectedOrder C:=
  ⟨fun a b=>⟨⟨a.1∪b.1,a.2.1.union b.2.1,a.2.2.union b.2.2⟩,
    Finset.subset_union_left,Finset.subset_union_right⟩⟩
 change (Filter.map _ (atTop (α:=C))).NeBot
 infer_instance
@[simp] lemma canvas_univ:canvas Set.univ=E.charts:=by
 have e:(fun c:E.Chart=>c.Sound∧c.Within Set.univ)=Chart.Sound:=by
  ext;simp [Chart.Within]
 unfold canvas charts
 rw [e]
instance:E.charts.NeBot:=canvas_univ ▸ (inferInstance:(canvas Set.univ).NeBot)
lemma eventually_sound: ∀ᶠ c:E.Chart in E.charts,c.Sound:=
 eventually_map.mpr (Eventually.of_forall Subtype.property)
lemma Chart.Sound.charts (h:c.Sound): ∀ᶠ d in E.charts,c⊆d:=
 eventually_map.mpr (eventually_ge_atTop (⟨c,h⟩:{c:E.Chart // c.Sound}))
namespace On
lemma mono (h:On s f) (l:s⊆ t):On t f:=by
 obtain ⟨c,a,b,h⟩:=h
 exact ⟨c,a,b.mono l,h⟩
lemma iff_canvas:On s f↔ ∀ᶠ c:E.Chart in canvas s,Uses c f:=by
 constructor
 · rintro ⟨c,a,b,h⟩
   exact (a.canvas b).mono fun _ m=>h.mono m
 intro h
 obtain ⟨c,⟨a,b⟩,h⟩:=(eventually_canvas.and h).exists
 exact ⟨c,a,b,h⟩
lemma canvas (h:On s f): ∀ᶠ c:E.Chart in Env.canvas s,Uses c f:=iff_canvas.mp h
lemma charts (h:On s f): ∀ᶠ c:E.Chart in E.charts,Uses c f:=by
 rw [←canvas_univ]
 exact (h.mono (Set.subset_univ _)).canvas
lemma const (x:A):On s (fun _=>x):=
 iff_canvas.mpr (.of_forall fun _=> .const x)
lemma root (m:r∈ s):On s r.sym:=
 ⟨_,Chart.sound_roots {r},(Chart.within_roots _).mono (by simpa),
   Uses.root (Chart.mem_roots.mpr (by simp))⟩
lemma of (h:On s f) (k: ∀x y,f x= f y→ g x= g y):On s g:=
 iff_canvas.mpr (h.canvas.mono fun _ t=>t.of k)
lemma map (h:On s f) (k:A→B):On s (k∘f):=
 h.of fun _ _ e=>congrArg k e
lemma map₂ (h:On s f) (j:On s g) (k:A→B→C):
  On s (fun ω=>k (f ω) (g ω)):=
 iff_canvas.mpr ((h.canvas.and j.canvas).mono fun _ x=>x.1.map₂ x.2 k)
lemma pi {I:Type} [Finite I] {A:I→Type} {f:(i:I)→E.Ω→A i}
  (h: ∀i,On s (f i)):On s (fun ω i=>f i ω):=
 iff_canvas.mpr ((eventually_all.mpr fun i=>(h i).canvas).mono fun _=>Uses.pi)
lemma finite_range (h:On s f):(Set.range f).Finite:=by
 obtain ⟨c,_,_,h⟩:=h
 rw [←h.range_emb]
 exact Set.finite_range _
end On
variable {P:Flow.Ports} {T U:Test P E.Ω} {r' :Read P E.Ω} {d:ℝ}
namespace Scoped
lemma mono (h:Scoped u T) (l:u⊆v):Scoped v T:=
 fun _ m=>(h _ m).mono l
@[simp] lemma zero:Scoped u (0:Test P E.Ω):=by simp [Scoped]
@[simp] lemma singleton_iff:Scoped u {r'}↔Uses u r'.fn:=by simp [Scoped]
@[simp] lemma exact_iff:
 Scoped u (.exact d f:Test P E.Ω)↔Uses u f:=singleton_iff
@[simp] lemma probe_iff {p:P.Label} {f:E.Ω→P.Val p}:
 Scoped u (.probe d p f)↔Uses u f:=singleton_iff
@[simp] lemma add_iff:Scoped u (T+U)↔Scoped u T∧Scoped u U:=by
 simp [Scoped,or_imp,forall_and]
lemma add (h:Scoped u T) (k:Scoped u U):Scoped u (T+U):=add_iff.mpr ⟨h,k⟩
@[simp] lemma sum_iff {i:Finset ι} {T:ι→Test P E.Ω}:
  Scoped u (∑j∈ i,T j)↔ ∀j∈ i,Scoped u (T j):=by
 induction i using Finset.induction_on with
 | empty=>simp
 | insert _ _ h ih=>simp [h,ih]
end Scoped
namespace Based
lemma mono (h:Based s T) (l:s⊆ t):Based t T:=
 fun _ m=>(h _ m).mono l
@[simp] lemma zero:Based s (0:Test P E.Ω):=by simp [Based]
@[simp] lemma singleton_iff:Based s {r'}↔On s r'.fn:=by simp [Based]
@[simp] lemma exact_iff:
 Based s (.exact d f:Test P E.Ω)↔On s f:=singleton_iff
@[simp] lemma probe_iff {p:P.Label} {f:E.Ω→P.Val p}:
 Based s (.probe d p f)↔On s f:=singleton_iff
@[simp] lemma add_iff:Based s (T+U)↔Based s T∧Based s U:=by
 simp [Based,or_imp,forall_and]
lemma add (h:Based s T) (k:Based s U):Based s (T+U):=add_iff.mpr ⟨h,k⟩
@[simp] lemma sum_iff {i:Finset ι} {T:ι→Test P E.Ω}:
  Based s (∑j∈ i,T j)↔ ∀j∈ i,Based s (T j):=by
 induction i using Finset.induction_on with
 | empty=>simp
 | insert _ _ h ih=>simp [h,ih]
end Based
namespace Scoped
@[simp] lemma retime_iff {k}:Scoped u (T.retime k)↔Scoped u T:=by
 simp [Scoped,Read.retime]
lemma pull (h:Uses u f) (T:Test P A):Scoped u (T.pull f):=by
 intro r m
 obtain ⟨_,_,rfl⟩:=Test.mem_pull.mp m
 exact h.map _
end Scoped
namespace Based
@[simp] lemma retime_iff {k}:Based s (T.retime k)↔Based s T:=by
 simp [Based,Read.retime]
lemma pull (h:On s f) (T:Test P A):Based s (T.pull f):=by
 intro r m
 obtain ⟨_,_,rfl⟩:=Test.mem_pull.mp m
 exact h.map _
end Based
lemma Scoped.emb (h:Scoped c T):(T.pull c.emb).pull c.read=T:=by
 induction T using Test.induction with
 | zero=>simp
 | step r T ih=>
  rw [Scoped.add_iff,Scoped.singleton_iff] at h
  rw [Test.add_pull,Test.add_pull,ih h.2,Test.singleton_pull,Test.singleton_pull]
  have:(r.pull c.emb).pull c.read=r:=by
   change (⟨r.depth,r.band,_⟩:Read P E.Ω)=_
   exact congrArg (fun f=>(⟨r.depth,r.band,f⟩:Read P E.Ω)) (funext h.1.emb)
  rw [this]
lemma Scoped.can (h:Scoped u T) (k:T.Can r'):Uses u r'.fn:=by
 induction k with
 | determined f=>
  exact fun _ _ hh=>f fun _ _ _ _ m=>h _ m hh
 | givenProbe _ m=>have a:=h _ m;exact a
 | @subProbe d p f g _ _ i j=>
   change Uses _ f at i
   change Uses _ g at j
   exact i.map₂ j (· - ·)
lemma Scoped.down (h:Scoped u T) (l:U≤T):Scoped u U:=
 fun _ m=>h.can (l m)
lemma Based.iff_canvas:Based s T↔ ∀ᶠ c:E.Chart in canvas s,Scoped c T:=by
 induction T using Test.induction with
 | zero=>simp
 | step r T ih=>simp [eventually_and,ih,On.iff_canvas]
lemma Based.canvas (h:Based s T): ∀ᶠ c:E.Chart in Env.canvas s,Scoped c T:=
 Based.iff_canvas.mp h
lemma Based.charts (h:Based s T): ∀ᶠ c:E.Chart in E.charts,Scoped c T:=by
 rw [←canvas_univ]
 exact (h.mono (Set.subset_univ _)).canvas
lemma Based.down (h:Based s T) (l:U≤T):Based s U:=
 Based.iff_canvas.mpr (h.canvas.mono fun _ j=>j.down l)
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P:Ports} {Ω:Type}
def stamp (T:Test P Ω) (d:ℝ):Test P Ω:=T.retime (fun _=>d)
def dil (T:Test P Ω) (a:ℝ):Test P Ω:=T.retime (a* ·)
def solid (T:Test P Ω):DeskTheory.Exact Ω:=
 T.reads.map (fun r=>Read.exact r.depth r.fn)
end OAI.NumberTheory.RankCircuits.Flow.Test
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
def fast:ℕ→Filter Clock
 | 0=> ⊤
 | n+1=>atTop.bind fun d=>(fast n).map (Clock.cons d)
variable {E:Env}
def Chart.q (c:E.Chart) (v:E.Mode) (u:ℝ) (T:Test (E.port v) E.Ω):ℝ:=
 c.ctx.Q v (fun _=>E.D*u) ((T.dil E.D).pull c.emb)/E.Z
def Spot.lead (w z:ℝ):E.Spot→Exact E.Ω
 | .root r=> .exact (-w) r.sym
 | .key a=> .exact z a.res
def Spot.tax (w z:ℝ):E.Spot→ℝ
 | .root r=>w*r.e
 | .key a=>(z+2*w)*a.e
def Chart.lead (c:E.Chart) (w z:ℝ):Exact E.Ω:=
 ∑p∈c,p.lead w z
def Chart.tax (c:E.Chart) (w z:ℝ):ℝ:=
 ∑p∈c,p.tax w z
def Chart.inc (c:E.Chart) (v:E.Mode) (w z:ℝ) (T:Test (E.port v) E.Ω):ℝ:=
 c.q v (-(2*w)) (widen (c.lead w z)+T)-c.tax w z
structure Row (E:Env) where
 taps:Exact E.Ω
 fee:ℝ
structure Trace (E:Env) where
 roots:Finset E.Root
 rows:List E.Row
 earned:E.Place→ℝ
def tapsAt:List E.Row→Clock→Exact E.Ω
 | [],_=>0
 | r::l,κ=>tapsAt l κ.rest+r.taps.dil κ.now
def feesAt:List E.Row→Clock→ℝ
 | [],_=>0
 | r::l,κ=>feesAt l κ.rest+ κ.now*r.fee
def rootsTest (s:Finset E.Root) (d:ℝ):Exact E.Ω:=
 ∑r∈ s,Test.exact d r.sym
namespace Trace
def start (s:Finset E.Root):E.Trace:=⟨s,[],0⟩
def nil (E:Env):E.Trace:=start ∅
variable (τ:E.Trace)
open Classical in
def enlarge (s:Finset E.Root):E.Trace:=
 { τ with roots:=τ.roots∪s }
def w (κ:Clock):ℝ:=κ τ.rows.length
def z (κ:Clock):ℝ:=κ (τ.rows.length+1)
def frozen (κ:Clock):Exact E.Ω:=tapsAt τ.rows κ
def fee (κ:Clock):ℝ:=τ.w κ*(∑r∈ τ.roots,r.e)+feesAt τ.rows κ
def credit:E.Mode→ℝ
 | none=>0
 | some v=>τ.earned v
def bill (c:E.Chart) (v:E.Mode) (T:Test (E.port v) E.Ω) (κ:Clock):ℝ:=
 c.inc v (τ.w κ) (τ.z κ) (widen (τ.frozen κ)+T)- τ.fee κ+ τ.credit v
def far:Filter Clock:=fast (τ.rows.length+2)
def Limit (v:E.Mode) (T:Test (E.port v) E.Ω) (p:ℝ):Prop:=
 ∀ᶠ c in E.charts,Tendsto (τ.bill c v T) τ.far (𝓝 p)
def q (v:E.Mode) (T:Test (E.port v) E.Ω):ℝ:=
 Classical.epsilon (τ.Limit v T)
abbrev p:=τ.q none
def Supported:Prop:= ∀r∈ τ.rows,Based τ.roots r.taps
structure Valid (v:E.Mode) (T:Test (E.port v) E.Ω):Prop where
 supported:τ.Supported
 based:Based τ.roots T
 base:τ.Limit v (T.stamp 0) 0
 solid:τ.Limit none (T.solid.stamp 0) 0
structure Good (X:Exact E.Ω):Prop where
 supported:τ.Supported
 based:Based τ.roots X
 base (v):τ.Limit v (widen (X.stamp 0)) 0
def H {A:Type} (X:Exact E.Ω) (f:E.Ω→A):=
 τ.p (X.stamp 0+ .exact 1 f:Exact E.Ω)
def gap (X:Exact E.Ω) (v:E.Place):=
 τ.p X- τ.q (some v) (widen X)
def gain (X:Exact E.Ω) (v:E.Place):=
 limUnder atTop (fun s=>τ.gap (X.dil s) v)
def step (A B:Exact E.Ω):E.Trace:=
 let X:=A+B.stamp 0
 ⟨τ.roots,⟨A,τ.p X⟩::τ.rows,τ.earned+ τ.gain X⟩
def Discount (v:E.Mode) (X Y:Test (E.port v) E.Ω) (fee:ℝ):Prop:=
 ∀δ,fee< δ→ ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀T,
  τ.bill c v (X+T) κ≤ τ.bill c v (Y+T) κ+ δ
structure Knows (X Y:Exact E.Ω):Prop where
 based {s:Set E.Root}: ↑τ.roots⊆ s→Based s Y→Based s X
 free (d:ℝ) (v:E.Mode):
  τ.Discount v (widen (X.stamp d+Y.stamp d)) (widen (Y.stamp d)) 0
abbrev Live (X:Exact E.Ω) {A:Type} (f:E.Ω→A):=
 τ.Knows (.exact 0 f) X
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
open scoped ComplexConjugate
def center (u:ℝ):ℂ:=⟨1/2,u⟩
lemma center_neg (u):center (-u)=conj (center u):=rfl
lemma tone_neg (u t:ℝ):tone (-u) t=conj (tone u t):=by
 rw [tone,tone,←Complex.exp_conj]
 simp
lemma flash_conj (A:Band) (z:ℂ):flash A (conj z)=conj (flash A z):=by
 simp [flash,ph,←Complex.exp_conj]
lemma flash_center_ne (A:Band) (u):flash A (center u)≠0:=
 flash_ne _ (by change (0:ℝ)<1/2;norm_num)
def sound (A:Band) (u i:ℝ):=
 flash (exactBand A i) (center u)*tone (-u) i
lemma sound_zero (A:Band) (u):sound A u 0= flash A (center u):=by
 simp [sound,exactBand,tone]
def chord (A:Band) (t:Finset ℝ) (f:ℝ→ℝ) (u:ℝ):=
 ∑i∈ insert 0 t,f i*sound A u i
variable (K:Type) [Field K] [NumberField K]
def power (A:Band) (t:Finset ℝ) (f:ℝ→ℝ):=
 ∑i∈ insert 0 t, ∑j∈ insert 0 t,f i*f j*ping K A i j
def energy (g:ℝ→ℂ):=
 ∑' w:Spectrum K,w.mass* ‖g w.z.im‖^2
variable {K} [IsGalois ℚ K]
lemma sound_sum (rh:RH K) (A:Band) (i j:ℝ):
  HasSum (fun w:Spectrum K=>
    w.mass*sound A w.z.im i*conj (sound A w.z.im j)) (ping K A i j:ℂ):=by
 refine (kernel_sum K (exactBand A i) (exactBand A j) i j).congr_fun (fun w=> ?_)
 have eq:center w.z.im=w.z:=Complex.ext (rh w).symm rfl
 have dual:1-w.z=conj w.z:=by
  apply Complex.ext
  · rw [Complex.sub_re,Complex.one_re,Complex.conj_re];nlinarith [rh w]
  · simp
 have coinEq:coin w.z=w.mass:=by
  rw [coin,Spectrum.mass,dual,Complex.mul_conj,Complex.norm_conj,
    ←sq,←Complex.normSq_eq_norm_sq,one_div,Complex.ofReal_inv]
 have car:carrier w.z (j-i)= tone (-w.z.im) i*tone w.z.im j:=by
  have half:w.z-1/2=w.z.im*Complex.I:=by
    apply Complex.ext<;> simp [rh w]
  rw [carrier,half,tone,tone,←Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 1;ring
 rw [sound,sound,eq,toll,dual,flash_conj,coinEq,car,map_mul, ←tone_neg,neg_neg]
 ac_rfl
lemma ping_diag (rh:RH K) (A:Band) (i):0≤ ping K A i i:=by
 apply HasSum.nonneg (L:= .unconditional _) (g:=fun w:Spectrum K=>w.mass* ‖sound A w.z.im i‖^2)
  (fun w=>mul_nonneg w.mass_pos.le (sq_nonneg _))
 apply Complex.hasSum_ofReal.mp
 exact (sound_sum rh A i i).congr_fun (fun w=>by
  rw [mul_assoc,Complex.mul_conj,Complex.ofReal_mul,Complex.normSq_eq_norm_sq])
lemma power_eq (rh:RH K) (A:Band) (t:Finset ℝ) (f:ℝ→ℝ):
  power K A t f=energy K (chord A t f):=by
 symm
 apply HasSum.tsum_eq
 apply Complex.hasSum_ofReal.mp
 rw [power,Complex.ofReal_sum]
 simp only [Complex.ofReal_sum,Complex.ofReal_mul]
 refine (hasSum_sum (fun i _=>hasSum_sum
  (fun j _=>(sound_sum rh A i j).mul_left ((f i:ℂ)*f j)))).congr_fun (fun w=> ?_)
 rw [←Complex.normSq_eq_norm_sq, ←Complex.mul_conj,chord,
  map_sum,Finset.sum_mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl (fun i _=> ?_)
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl (fun j _=> ?_)
 rw [map_mul,Complex.conj_ofReal]
 ac_rfl
local instance cabLaunchInst0612x1:(fun {t:Sort _} (_:t)=>t) (@ratGal):= @ratGal
omit [IsGalois ℚ K] in
lemma ping_symm (A:Band) (i j:ℝ):ping K A i j= ping K A j i:=
 kernel_symm ..
omit [IsGalois ℚ K] in
lemma ideal_symm (A:Band) (a:ℝ→ℝ) (i j:ℝ):
  ideal K A a i j= ideal K A a j i:=by
 rw [ideal,mul_comm (a i),ping_symm (K:=K),ping_symm (K:=ℚ)]
 rfl
lemma power_bound (rat:RH ℚ) (rh:RH K) (A:Band) (t:Finset ℝ)
   (f a:ℝ→ℝ) (h: ∀i∈ insert 0 t,Hue K (a i)) (one:a 0=1)
   {m:ℕ} (low:f 0= m):
   2*(down K A m+payPairs t f (ideal K A a))≤
     power ℚ A t f+power K A t (a*f)-power ℚ A t (a*f):=by
 let r (i j):=f i*f j*ideal K A a i j
 have total:
     power ℚ A t f+power K A t (a*f)-power ℚ A t (a*f)=
     ∑i∈ insert 0 t, ∑j∈ insert 0 t,r i j:=by
   unfold power
   simp only [←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=> ?_
   simp only [r,ideal,blend,Pi.mul_apply]
   ring
 rw [total, ←pairs_expand,add_comm (down ..),mul_add]
 apply add_le_add
 · unfold payPairs r
   rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun p _=>le_of_eq ?_
   rw [ideal_symm A a p.2 p.1]
   ring
 · have nn (i) (hi:i∈ insert 0 t):0≤r i i:=by
     have lo:=mul_self_nonneg (a i)
     have hi' :a i*a i≤1:=by
      have t:=mul_self_le_mul_self (abs_nonneg _) (h i hi).abs
      simpa only [abs_mul_abs_self,one_mul] using t
     exact mul_nonneg (mul_self_nonneg _) (add_nonneg (mul_nonneg lo (ping_diag rh A i))
      (mul_nonneg (sub_nonneg.mpr hi') (ping_diag rat A i)))
   apply le_trans _ (Finset.single_le_sum nn (Finset.mem_insert_self 0 t))
   simp only [r,low,ideal,one,blend,ping,exactBand,ite_true,down]
   exact le_of_eq (by ring)
open scoped Topology
variable (K)
lemma energy_limit {I:Type} {l:Filter I} {g:I→ℝ→ℂ} {z:ℝ→ℂ} {M:ℝ}
   (bound: ∀ᶠ i in l, ∀u, ‖g i u‖ ≤M)
   (lim: ∀w:Spectrum K,Tendsto (fun i=>g i w.z.im) l (𝓝 (z w.z.im))):
   Tendsto (fun i=>energy K (g i)) l (𝓝 (energy K z)):=by
 apply tendsto_tsum_of_dominated_convergence ((summable_mass K).mul_right (M^2))
 · intro w
   exact ((lim w).norm.pow 2).const_mul _
 · filter_upwards [bound] with i h w
   rw [Real.norm_of_nonneg (mul_nonneg w.mass_pos.le (sq_nonneg _))]
   gcongr
   · exact w.mass_pos.le
   · exact h _
omit [IsGalois ℚ K] in
lemma energy_zero:energy K (fun _=>0)=0:=by simp [energy]
end OAI.NumberTheory.RankCircuits.DES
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
structure Trial (P:Setup F S) (ι:K →+* F) (N:Type) [Fintype N] where
 a:p.Raw P ι N
 β:Type
 y:Desk P β
 prev:β→a.alphabet
 Y:β→N→𝓞 K
 Z:β→N→𝓞 K
 run:Encoder.Design.Runs (d:=p.d) ι p.soft p.t.m p.t.L p.t.a p.t.b p.g p.C
  a.x a.msg a.reading y prev Y Z
def Works (P:Setup F S) (ι:K →+* F):=
 p.d.Works P ι p.soft p.t.m p.t.L p.t.a p.t.b p.g p.C
variable {p} {ι:K →+* F} [Fintype N]
theorem trial (av:p.Available P ι) (works:p.Works P ι)
  (div:p.period∣ Fintype.card N):Nonempty (p.Trial P ι N):=by
 obtain ⟨a⟩:=av N div
 obtain ⟨β,y,r,Y,Z,h⟩:=works a.x a.msg a.reading a.inj_reading a.marked a.bound
 exact ⟨a,β,y,r,Y,Z,h⟩
namespace Trial
variable (s:p.Trial P ι N)
def msg:=s.a.msg∘s.prev
def read (i):=s.a.reading i∘s.prev
def center (i) (z) (l):=p.center i (s.msg z l)
def goal (i):=p.aim i∘s.msg
variable [Laws P]
theorem holds:Holds s.a.x s.y s.prev:=upgrade_holds s.run.upgrade
abbrev rig:Rig P (N→𝓞 K) p.I (N→𝓞 K):=
 equip s.run.upgrade s.Y (p.refund ι s.a.msg) s.a.hum s.a.inj
theorem add (i):s.read i= s.center i+s.rig.sensor i:=rfl
theorem noise (i):p.Noise i (s.rig.sensor i):=(s.a.noise i).comp s.prev
theorem soft (h:p.soft= true) (i):p.Fits i (s.read i):=by
 refine (s.noise i).close ?_
 intro z l σ
 rw [s.add,Pi.add_apply,Pi.add_apply,add_sub_cancel_right]
 exact p.good.tiny h i σ _
theorem aim (i):p.Fits i (s.read i-s.goal i):=by
 refine (s.noise i).close ?_
 intro z l σ
 simp only [s.add,Pi.add_apply,Pi.sub_apply]
 rw [sub_right_comm,add_sub_cancel_right, ←neg_sub (s.goal i z l)]
 change ‖σ (-(↑(s.goal i z l-s.center i z l):K))‖ ≤_
 rw [map_neg,norm_neg]
 exact (p.good.close i σ (s.msg z l)).trans
  (one_le_exp_iff.mpr (sub_nonneg.mpr ((p.good.hi i σ).trans (p.roomy i))))
section
variable [Spectrum.WAPI] [IsGalois ℚ K]
theorem marked (i):Mark ι (p.band i) 1 s.y (s.read i):=(s.a.marked i).holds s.holds
theorem gone (i) {z:Desk P γ} {f} (h:s.rig.Standby z f):
  Mark ι (p.band i) 1 z (s.rig.sensor i∘f):=by
 have m:Mark ι (p.band i) 1 z (s.center i∘f):=
  .blank (h.gone.comp (fun (m:N→ p.M) l=>p.center i (m l)))
 have d:=((s.marked i).holds h.holds).sub m
 change Mark ι _ _ _ ((s.center i∘f+s.rig.sensor i∘f)-_) at d
 rwa [add_sub_cancel_left] at d
end
variable [Nonempty N]
theorem mail:p.t.eu K N*s.rig.y.H s.rig.mail≤ p.cap:=by
 rw [cap,←p.emul (N:=N),←p.log_card]
 exact mul_le_mul_of_nonneg_left (H_cap s.y s.msg) (p.t.eu_pos (K:=K) N).le
omit [Laws P] in
theorem entropy:
  p.cap+ ∑i,p.limit i≤ p.t.eu K N*s.y.e+10*p.eps:=by
 have loss:=mul_le_mul_of_nonneg_left s.run.upgrade.loss (p.t.eu_pos (K:=K) N).le
 rw [p.emul,p.mass,mul_sub] at loss
 change _≤ p.eps at loss
 nlinarith [s.a.entropy,loss]
theorem liquid:
  p.t.hu N*s.rig.y.liquid s.rig.ticket≤
  p.θ*p.cap+ ∑i,(p.refCost i+p.price i*p.limit i)+100*p.C*p.eps:=
 (mul_le_mul_of_nonneg_left (s.run.upgrade.liquid (p.ticket ι s.a.msg))
  (p.t.hu_pos N).le).trans s.a.liquid
end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace fast
open Clock
variable {n:ℕ}
lemma succ {P:Clock→Prop}:
  (∀ᶠ κ in fast (n+1),P κ)↔ ∀ᶠ d in atTop, ∀ᶠ κ in fast n,P (cons d κ):=by
 rw [Env.fast];rfl
lemma horizon_le (n):horizon≤ fast n:=by
 induction n with
 | zero=>exact le_top
 | succ n ih=>
  intro S h
  exact horizon_cons.mpr (((succ.mp h).filter_mono slow_le).mono fun _ k=>ih k)
instance (n):(fast n).NeBot:=neBot_of_le (horizon_le n)
lemma coord {i} (h:i<n):Tendsto (fun κ=>κ i) (fast n) atTop:=by
 induction n generalizing i with
 | zero=>omega
 | succ n ih=>
  rw [tendsto_atTop]
  intro b
  apply succ.mpr
  cases i with
  | zero=>exact (eventually_ge_atTop b).mono fun _ l=> .of_forall fun _=>l
  | succ i=>
   exact .of_forall fun _=>(ih (Nat.lt_of_succ_lt_succ h)).eventually
    (eventually_ge_atTop b)
lemma lift (n) (f:ℕ→ℝ→ℝ) (h: ∀i,Tendsto (f i) atTop atTop):
  Tendsto (fun κ i=>f i (κ i)) (fast n) (fast n):=by
 induction n generalizing f with
 | zero=>exact tendsto_top
 | succ n ih=>
  intro S hS
  change ∀ᶠ κ in fast (n+1),(fun i=>f i (κ i))∈ S
  apply succ.mpr
  refine ((h 0).eventually (succ.mp hS)).mono fun d hd=> ?_
  refine ((ih (fun i=>f (i+1)) (fun _=>h _)).eventually hd).mono fun κ hk=> ?_
  rw [show (fun i=>f i ((cons d κ) i))=cons (f 0 d) (fun i=>f (i+1) (κ i))
   by funext i;cases i<;>rfl]
  exact hk
lemma sub (n) (y):Tendsto (fun κ=>κ-y) (fast n) (fast n):=
 lift n (fun i x=>x-y i) (fun _=>tendsto_atTop_add_const_right _ _ tendsto_id)
lemma smul (n) {r:ℝ} (h:0<r):Tendsto (fun κ=>r• κ) (fast n) (fast n):=
 lift n (fun _ x=>r*x) (fun _=>Tendsto.const_mul_atTop h tendsto_id)
lemma limit_succ {A:Type*} [TopologicalSpace A] {a:A} {f:Clock→A} {g:ℝ→A}
  (h: ∀ᶠ d in atTop,Tendsto (fun κ=>f (cons d κ)) (fast n) (𝓝 (g d)))
  (ha:Tendsto g atTop (𝓝 a)):
  Tendsto f (fast (n+1)) (𝓝 a):=by
 apply tendsto_nhds.mpr
 intro U openU mem
 exact succ.mpr ((h.and (ha.eventually (openU.mem_nhds mem))).mono
  fun _ k=>k.1.eventually (openU.mem_nhds k.2))
end fast
namespace Trace
variable (τ:E.Trace)
instance:τ.far.NeBot:=by unfold far;infer_instance
lemma far_sub (y):Tendsto (fun κ=>κ-y) τ.far τ.far:=fast.sub _ _
lemma far_smul {r:ℝ} (h:0<r):Tendsto (fun κ=>r• κ) τ.far τ.far:=
 fast.smul _ h
lemma far_w:Tendsto τ.w τ.far atTop:=fast.coord (by omega)
lemma far_z:Tendsto τ.z τ.far atTop:=fast.coord (by omega)
lemma far_pos: ∀ᶠ κ in τ.far,0< τ.w κ∧ -τ.w κ≤ τ.z κ:=by
 filter_upwards [τ.far_w.eventually (eventually_gt_atTop 0),
  τ.far_z.eventually (eventually_ge_atTop 0)] with κ h k
 exact ⟨h,(neg_nonpos.mpr h.le).trans k⟩
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
variable {n:ℕ} {a:E.Key} {k:E.Kind} {f:E.Ω→E.Arg k} {s:Set E.Root}
namespace Levels
def embed (x:E.Levels n):E.Ω
 | .root r=>x.1 r
 | .key a=>
  if h:a.n<n then x.2 ⟨a.n,h⟩ a.kind a.name else Classical.ofNonempty
lemma left (x:E.Levels n):levels n (embed x)=x:=by
 refine Prod.ext rfl ?_
 funext i k name
 exact dite_eq_left i.isLt
lemma right (ω:E.Ω) (p:E.Spot) (h:p.level≤n):
  p.sym (embed (levels n ω))= p.sym ω:=by
 cases p with
 | root=>rfl
 | key a=>exact dite_eq_left (show a.n<n from h)
end Levels
lemma Name.arg_inj {x y:E.Name n k} (h:(Key.mk n k x).arg=(Key.mk n k y).arg):
  x=y:=by
 apply (Name.equiv _ _).injective
 funext a
 have g:=congrFun h (Levels.embed a)
 change Name.equiv _ _ x (levels _ _)=Name.equiv _ _ y (levels _ _) at g
 rwa [Levels.left] at g
lemma Uses.exists_key {c:E.Chart} (h:Uses c f):
  ∃n, ∃name,(Key.mk n k name).arg= f:=by
 let n:=c.sup Spot.level
 refine ⟨n,(Name.equiv n k).symm (f∘ Levels.embed), ?_⟩
 funext ω
 change Name.equiv n k ((Name.equiv n k).symm _) _= f _
 rw [Equiv.apply_symm_apply]
 exact h fun p m=>Levels.right _ _ (Finset.le_sup m)
lemma On.exists_first (h:On s f) (u: ∃x y,f x≠f y): ∃n, ∃name,First f n name:=by
 classical
 obtain ⟨_,_,_,h⟩:=h
 have e:=h.exists_key
 obtain ⟨name,e'⟩:=Nat.find_spec e
 exact ⟨_,name,u,e',fun _ _ t=>Nat.find_min' e ⟨_,t⟩⟩
lemma First.split_eq {name} (h:First f n name):
  E.split k f=(Key.mk n k name).pad:=by
 have u: ∃n, ∃name,First f n name:=⟨_,_,h⟩
 unfold split
 rw [dite_eq_left u]
 suffices ∀m name',First f m name'→
   (Key.mk m k name').pad=(Key.mk n k name).pad from
  this _ _ u.choose_spec.choose_spec
 intro m name' j
 obtain rfl:n= m:=le_antisymm (h.2.2 _ _ j.2.1) (j.2.2 _ _ h.2.1)
 obtain rfl:name'=name:=Name.arg_inj (j.2.1.trans h.2.1.symm)
 rfl
lemma split_of_const (c: ∀x y,f x= f y):
  E.split k f= fun _=>Classical.ofNonempty:=
 dite_eq_right (by rintro ⟨_,_,⟨x,y,n⟩,_⟩;exact n (c x y))
lemma On.key_canvas (h:On s a.arg) (leg:a.Legal):
  ∀ᶠ c in Env.canvas s,Spot.key a∈c:=by
 classical
 obtain ⟨c,g,w,t⟩:=h
 exact ((g.insert_key leg t).canvas w.insert_key).mono fun _ l=>
  l (Finset.mem_insert_self ..)
lemma On.pad (h:On s a.arg) (leg:a.Legal):On s a.pad:=
 On.iff_canvas.mpr ((h.key_canvas leg).mono fun _ m=>Uses.pad m)
structure Enabled (k:E.Kind) (f:E.Ω→E.Arg k):Prop where
 support:On Set.univ f
 legal (n name):First f n name→(Key.mk n k name).Legal
lemma On.split (h:On s f) (e:Enabled k f):On s (E.split k f):=by
 by_cases c: ∀x y,f x= f y
 · rw [split_of_const c];exact On.const _
 push Not at c
 obtain ⟨n,name,j⟩:=h.exists_first c
 rw [j.split_eq]
 exact On.pad (by rw [j.2.1];exact h) (e.legal _ _ j)
lemma Enabled.key_charts (h:Enabled k f) {name} (j:First f n name):
  ∀ᶠ c in E.charts,Spot.key ⟨n,k,name⟩∈c:=by
 rw [←canvas_univ]
 exact On.key_canvas (by rw [j.2.1];exact h.support) (h.legal _ _ j)
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
namespace Needle
variable [z.Ukulele][z.Paver][z.PaverOK]
variable (n:Needle z)
set_option synthInstance.maxSize 2048 in
def tips:Pad z (Chip z.E):=⟨n.dot,n.legal_dot⟩
end Needle
namespace Needle.Cast
variable [z.Ukulele][z.Paver][z.PaverOK]
variable {n:Needle z} (p:n.Cast)
set_option synthInstance.maxSize 2048 in
def inkpad:Pad z (Ramp.Ink z.E):=⟨p.fleck,p.legal_fleck⟩
set_option synthInstance.maxSize 2048 in
theorem inkpad_box (u):(p.inkpad.dust u).Box (steps 999):=
 (p.lump_band u).low
variable {E:EC.Env}
set_option synthInstance.maxSize 2048 in
abbrev CoatFilm (E):=Film E (Coat E)
set_option synthInstance.maxSize 2048 in
abbrev ChipFilm (E):=Film E (Chip E)
set_option synthInstance.maxSize 2048 in
abbrev InkFilm (E):=Film E (Ramp.Ink E)
set_option synthInstance.maxSize 2048 in
def noteFilm (x:CoatFilm E) (i:Beat) (j:Pipe):ChipFilm E:=
 (opack fun a=>x a i j)
set_option synthInstance.maxSize 2048 in
def partOne (v:InkFilm E):CoatFilm E:=
 opack fun a=>ifst (v a)
set_option synthInstance.maxSize 2048 in
def partTwo (v:InkFilm E):ChipFilm E:=
 opack fun a=>isnd (v a)
variable (x:CoatFilm z.E)
set_option synthInstance.maxSize 2048 in
def field (r:StageRow) (j:Pipe):Pile z:=
 ⟨fun a=>p.bud (x a) r j,legal_fun fun I _ v=>
   ((p.legal_bud.map ((legal_ieval_const x).map v)).app (legal_auto r I)).app (legal_auto j I)⟩
set_option synthInstance.maxSize 2048 in
theorem legal_field:Legal p.field:=by
 refine legal_fun fun _ _ h=>plot_fun fun _ r _ a=>plot_fun fun _ u _ b=>?_
 refine plot_subtype_mk (plot_fun fun I v _ c=>?_)
 have f:=((legal_ieval.map (legal_auto (Span z.E) I)).app (legal_auto (Coat z.E) I)).app
  (((h.reindex r).reindex u).reindex v)
 exact ((p.legal_bud.map (f.app c)).app ((a.reindex u).reindex v)).app (b.reindex v)
set_option synthInstance.maxSize 2048 in
theorem grain (r j a):((p.field x r j).grain a).val= p.blob (x a) r j:=rfl
set_option synthInstance.maxSize 2048 in
def cell (r j):=(p.field x r j).plant
set_option synthInstance.maxSize 2048 in
theorem legal_cell:Legal p.cell:=by
 refine legal_fun fun _ _ h=>plot_fun fun _ r _ a=>plot_fun fun _ u _ b=>?_
 exact Pile.legal_plant.map (((p.legal_field.map ((h.reindex r).reindex u)).app (a.reindex u)).app b)
set_option synthInstance.maxSize 2048 in
theorem start (r j) (b:count r=0):p.cell x r j=0:=
 (p.field x r j).blank fun a=>Subtype.ext ((p.band (x a) r j).blank b)
set_option synthInstance.maxSize 2048 in
theorem box_cell (r j):(p.cell x r j).box (topS.res (Q 999)):=
 (p.field x r j).plant_box 999 (by decide) (fun a=>(p.band (x a) r j).low)
set_option synthInstance.maxSize 2048 in
theorem feed_cell (i j):
  p.cell x (jobRow i full) j=
   p.cell x (row (hval i) 0) j+n.tips.showreel (noteFilm x i j):=by
 apply Pile.plus
 intro a
 apply Dust.of_add
 rw [grain,grain,Pad.grain,
  show noteFilm x i j a=x a i j from opack_apply (legal_fun fun I _ c=>by
   have q:=(legal_ieval_const x).map c
   have u:=((legal_ieval.map (legal_auto Beat I)).app (legal_auto (Arr Pipe (Chip z.E)) I)).app q
   exact (((legal_ieval.map (legal_auto Pipe I)).app (legal_auto (Chip z.E) I)).app
    (u.app (legal_auto i I))).app (legal_auto j I)) a]
 exact p.rise ..
set_option synthInstance.maxSize 2048 in
theorem branch_cell (i k j) (l:k< full):
  p.cell x (jobRow i k) j=
   (p.cell x (jobRow i (k+1)) (below j)).seg
    (p.cell x (jobRow i (k+1)) (above j)) (1/2):=by
 apply Pile.segment _ _ _ (by norm_num) (by norm_num)
 intro a
 apply Dust.of_halve (side j)
 rw [grain,grain,grain]
 exact p.step _ _ _ l _
private theorem fst95 (v:InkFilm z.E) (a:Span z.E):
  partOne v a= ifst (v a):=
 opack_apply (f:=fun x:Span z.E=>ifst (v x))
  (legal_fun fun _ _ h=>legal_ifst.map ((legal_ieval_const v).map h)) a
private theorem snd95 (v:InkFilm z.E) (a:Span z.E):
  partTwo v a= isnd (v a):=
 opack_apply (f:=fun x:Span z.E=>isnd (v x))
  (legal_fun fun _ _ h=>legal_isnd.map ((legal_ieval_const v).map h)) a
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3200 in
theorem result (v:InkFilm z.E):
  p.inkpad.showreel v= p.cell (partOne v) last lip+n.tips.showreel (partTwo v):=by
 apply Pile.plus
 intro a
 apply Dust.of_add
 rw [Pad.grain,grain,Pad.grain,fst95,snd95]
 change p.lump (v a)= p.blob (ifst (v a)) last lip+(n.dot (isnd (v a))).val.val
 rfl
end Needle.Cast
end OAI.NumberTheory.RankCircuits.Bisque
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param ScaleSeq Filter NSA.Pin35
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq→E95,AlmostLE→L95,Much→M95
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
theorem Macro.limp {s:Slot}{ω} (m:Macro ω s) (w:Grow (2) (s.t) (s.a*s.ell)):
  Limp s:=by
 refine ⟨m.1,m.2.2,?_⟩
 have e:M95 (2) (s.ell*hlog (2/s.ell)) (1):=by
  have n:Near s.ell 0:=near_real.mpr (by
   rw [std_zero];change M95 2 (s.ell-0) 1;rw [sub_zero];exact m.2.2)
  have a:s.ell*hlog (2/s.ell)=s.ell*hlog 2-s.ell*hlog s.ell:=by
   have v:=s.ell_pos
   revert v
   refine (ask (ad start s.ell) _).use ?_
   rintro ⟨_,x⟩ hx
   rw [Real.log_div (by norm_num) hx.ne',mul_sub]
  have t:=n.map Real.continuous_mul_log.continuousAt
  have e₂:HasSt (hlog 2) (Real.log 2):=by
   rw [show hlog 2=std (Real.log 2) by exact (ask start _).use fun _=>rfl];exact .of_std _
  have e₃:E95 (2) (s.ell*hlog s.ell) (0):=by
   rw [show s.ell*hlog s.ell=hmap (fun x=>x*Real.log x) s.ell by exact (ask (ad start s.ell) _).use fun _=>rfl]
   simpa using t.almost
  rw [a]
  have q:=HasSt.mul (show HasSt s.ell 0 from near_real.mp n) e₂
  rw [zero_mul] at q
  have l:=AlmostEq.sub (show E95 2 (s.ell*hlog 2) 0 from q) e₃
  rw [sub_zero,AlmostEq,sub_zero] at l
  exact l
 have v:Grow 2 s.nu (s.ell*s.ell):=by
  apply Grow.trans (K36.rise s.nu_pos.le s.nu_bounds.2)
  unfold Slot.mu
  have k:=w.mul (Grow.refl (s.ell/s.a))
  rw [←mul_div_assoc,←mul_div_assoc,mul_assoc s.a,mul_div_cancel_left₀ _ s.a_pos.ne'] at k
  exact k
 rw [Slot.self]
 intro h
 have z:=Grow.trans h ((Grow.mul (Grow.refl s.t) v).mul (Grow.refl _))
 rw [←mul_assoc s.t s.ell,show s.t*s.ell=s.mu from rfl,mul_assoc] at z
 have b:=Grow.mul z (Grow.refl s.mu⁻¹)
 rw [mul_inv_cancel₀ s.mu_pos.ne',mul_right_comm,mul_inv_cancel₀ s.mu_pos.ne',one_mul] at b
 exact e b
set_option synthInstance.maxSize 2048 in
def Pearl (ω:(fixed Real)) (s:Slot):=
 (ω⁻¹)≤ s.ell∧M95 (2) (s.ell) (1)∧(ω⁻¹)≤ s.a∧s.a≤ω∧s.t=s.a*s.ell
set_option synthInstance.maxSize 2048 in
theorem Pearl.largeScale' {ω}{s:Slot} (m:Pearl ω s) (hm:M95 (ω) (1) (yard.v)):
   Macro ω s:=by
 have v:yard.Mod ω:=Grow.trans (Grow.of_abs_le (Grow.trans_much (K36.same ω) hm).abs_lt.le) (K36.same _)
 have o:0<ω:=s.a_pos.trans_le m.2.2.2.1
 have w:=m.2.2.1
 have u:yard.Mod s.a:=(K36.rise s.a_pos.le m.2.2.2.1).trans v
 have d:yard.Mod s.a⁻¹:=(K36.rise (inv_pos.mpr s.a_pos).le
   ((inv_le_comm₀ s.a_pos o).mpr w)).trans v
 have b:yard.Mod s.ell⁻¹:=(K36.rise (inv_pos.mpr s.ell_pos).le
   ((inv_le_comm₀ s.ell_pos o).mpr m.1)).trans v
 have j:yard.Mod s.ell:=(K36.rise s.ell_pos.le s.ell_lt.le).trans yard.mod_one
 refine ⟨⟨⟨u,d,m.2.2.2.2.symm ▸ u.mul j⟩,?_,b⟩,⟨(K36.rise s.a_pos.le m.2.2.2.1).trans (K36.same _),?_⟩,m.2.1⟩
 · rw [m.2.2.2.2,mul_inv_rev]
   exact b.mul d
 · have h:1≤ω*s.a:=by simpa only [mul_inv_cancel₀ o.ne'] using mul_le_mul_of_nonneg_left w o.le
   have k:=(K36.same ω).mul (Grow.refl s.a)
   rw [one_mul] at k
   exact (K36.rise zero_le_one h).trans k
end
namespace Cab
variable {p:HPrime}{F:Cab z}{s:Slot}{h:Camp.main.G.R}
set_option synthInstance.maxSize 2048 in
abbrev localBar (z:Archive) (s:Slot) (p) (h):=z.main.barDy s p .canon h
set_option synthInstance.maxSize 2048 in
theorem PAS.near_afterglow (r:F.PAS) (m:LeanBand s)
  (hp:z.main.Has p) (d:Thick z h)
  (sh:Sheet z.rankR (F.afterglow s p h))
  {u v:HParam} (hu:NS u) (hv:NS v):
  E95 (2) (((localBar z s p h (F.orbit s u)).nd (localBar z s p h (F.orbit s v))^2).val) (
     HParam.dsq (std z.rankR) u v):=by
 let f (a:HParam):=(localBar z s p h (F.orbit s a)).unitPt
 have close {a:HParam}{a'} (n:Near a a'):M95 (2) ((f a).d (f (std a'))) (1):=by
  have t:=r.near_sky m n
  have k:(f a).d (f (std a'))≤(F.orbit s a).unitPt.d (F.sky s a'):=
    thick_nd hp m.1 d _ _ _
  exact Grow.trans_much (K36.rise ((f a).d_nonneg _ ) k) t
 obtain ⟨a,A⟩:=hu
 obtain ⟨b,B⟩:=hv
 have st:HasSt ((f u).d (f v)) (ρ z.rankR a b):=by
  have e:HasSt ((f (std a)).d (f (std b))) _:=sh a b
  have i:=(f u).abs_d_sub_pair (f (std a)) (f v) (f (std b))
  exact AlmostEq.trans (Grow.trans_much (Grow.of_abs_le (i.trans (le_abs_self _)))
    (Much.add (close A) (close B))) e
 have e:=st.pow 2
 rw [sq_ρ z.rankR_pos] at e
 exact AlmostEq.trans (HasSt.val.mpr e)
  (AlmostEq.symm (HParam.dsq_near (.of_std z.rankR) A B))
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 3200 in
theorem Lit.pearl [SQ.Passage][SQ.PassagePlus] (r:F.Lit):
  ∀ᶠ ω in Swell,∀(p:Nat.Primes),p∉z.E.bad→∀s,Pearl ω s→
  ∀h,Thick z h→∀x,(Grow (2) (x) (1))→
   L95 (2) (2*x^2-4*|x|^3) (
    ((localBar z s (std p) h (F.dart s x)).nd
    (localBar z s (std p) h (F.lamp s y₀))^2).val):=by
 filter_upwards [swell_lt yard (lt_of_le_of_lt bot_le (QS_strictMono (by decide:0<90000))),r.largeScale] with ω m k
 intro p hp s pearl h d x hx
 have a:=pearl.largeScale' m
 have b:=r.afterglow hp (a.limp (by rw [pearl.2.2.2.2];exact Grow.refl _)) d (k s a)
 have live:=z.main.live (Slot.later35 a.narrow.1.1 (show gS≤z.main.u from QS_strictMono.monotone (by decide:1000000≤200000000)))
 rw [←F.dart_zero live,dart_orbit,dart_orbit]
 refine AlmostLE.trans ?_ (AlmostEq.le (AlmostEq.symm (r.pas.near_afterglow a.narrow (std_has z p) d b
  (ns_turn hx) (ns_turn (Grow.zero 1)))))
 have e:=(turnD_bounds (std z.rankR) x 0).1
 rw [sub_zero] at e
 exact AlmostLE.of_le e
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station}{k:Setup z}
open Prism
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq→Eq95,Much→Sm95
namespace Scene
variable {f:Scene k}
namespace Play
set_option synthInstance.maxSize 2048 in
def power (l:Side z) (V:(z.X l.s).Flag):(fixed Real):=
 let W:=z.weave l.s
 ((W V).nd (W l.L)).val^2-((W l.y).nd (W l.L)).val^2
set_option synthInstance.maxSize 2048 in
def line (t:f.Play) (l:Side z) (V:(z.X l.s).Flag) (p:(fixed Real)):=
 p/(2*l.d)*l.s.nu*power l V/2+
  4*f.η*f.ε*(p*l.s.nu/(2*f.ε))*t.ρ.val
variable {t:f.Play}{l r:Side z}{V:(z.X l.s).Flag}
variable [Soundness]
set_option synthInstance.maxSize 2048 in
theorem movement_full (a:f.Face l) (x:t.Presents l V):
  Eq95 (f.m.v) ((t.movement l V l.s).val) (power l V):=by
 have u:f.m≤k.f:=f.range.le.trans k.gaps.2.1.le
 have v:k.f≤z.G:=(k.gaps_f.2.2.1.le.trans k.gaps_f.2.2.2.le).trans z.ug35
 have g:l.s.Good k.f:=Slot.good37 a.good u
 have i:k.Portrait l.s t.Y l.y:=by rw [x.base];exact t.set.portrait g
 simp only [movement,gain,power,Side.base,Side.vote,z.arcFlags_self a.live,Δ,Side.ρ]
 have q:=(C38.same v).mp (x.portrait.weave_dist g).ntr
 have j:=(C38.same v).mp (i.weave_dist g).ntr
 have e:=AlmostEq.sub q j
 have h:f.m.Tiny _:=Scale.Tiny.mono (G:=k.f) e u
 have md:f.m.Mod l.d:=Grow.weaken (a.radius.2.1.trans (Much.grow f.photo.2.2.2.2.1))
 have d:=(B35.twoMod f.m).mul (B35.resMod (u.trans v) md)
 simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_pow,Scale.R.val_ofNat,Scale.R.val_mul]
 change f.m.Tiny _
 rw [add_sub_cancel_left,mul_comm]
 exact h.mul_mod d
omit [Soundness] in
set_option synthInstance.maxSize 2048 in
private theorem val_dot {G m:Scale} (h:m≤G) {a b c:(fixed Real)}{x y:G.R}
  (ha:m.Mod a) (hb:m.Mod b) (e:Eq95 (m.v) (x.val) (c)):
  Eq95 (m.v) ((G.res a*x+G.res b*y).val) (a*c+b*y.val):=by
 have i:=Scale.Tiny.mono (Scale.Tiny.mul_mod (Scale.res_approx (ha.mono h)) x.mod) h
 have j:=Scale.Tiny.mono (Scale.Tiny.mul_mod (Scale.res_approx (hb.mono h)) y.mod) h
 have l:=(show m.Tiny (x.val-c) from e).mul_mod ha
 rw [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_mul]
 change m.Tiny _
 convert l.sub (i.add j) using 1
 ring
private lemma mg95 (f:Scene k):f.m≤z.G:=f.photo.1.trans z.ug35
private lemma eps95 (f:Scene k):0<f.ε:=f.photo.2.2.2.1
private lemma ei95 (f:Scene k):f.m.Mod f.ε⁻¹:=f.photo.2.2.2.2.2.1
private lemma back95 {m:Scale}{d e:Hy ℝ} (p:0<d) (q:0<e) (a:Grow 2 e d) (b:m.Mod e⁻¹):m.Mod d⁻¹:=by
 have k:=Grow.mul a (Grow.refl (e⁻¹*d⁻¹))
 rw [←mul_assoc,mul_inv_cancel₀ q.ne',one_mul,mul_left_comm,mul_inv_cancel₀ p.ne',mul_one] at k
 exact (Grow.weaken k).trans b
private lemma in95 {m:Scale}{v:Hy ℝ} (p:0<v) (a:m.Mod v⁻¹):¬m.Tiny v:=by
 intro t
 have l:=t.mul_mod a
 rw [mul_inv_cancel₀ p.ne'] at l
 exact l (Grow.refl 1)
private lemma four95 (m:Scale):m.Mod 4:=(HasSt.ofNat (K:=Hy ℝ) 4).bdd.weaken
private lemma frac95 (m:Scale):m.Mod (4:Hy ℝ)⁻¹:=
 B35.unit m (by positivity) (inv_le_one_of_one_le₀ (by norm_num))
set_option synthInstance.maxSize 2048 in
theorem line_eq (a:f.Face l) (x:t.Presents l V) {p:(fixed Real)} (m:Grow (2) (p) (1)):
  Eq95 (f.m.v) ((t.leg l V (z.G.res p) l.s).val) (t.line l V p):=by
 let A:=l.s.nu*(p/(4*l.d))
 let B:=l.s.nu*(2*p*f.η)
 have eq:t.line l V p=A*power l V+B*t.ρ.val:=by
  unfold line A B
  field_simp [(eps95 f).ne',a.radius.1.ne']
  <;>ring
 have g:=mg95 f
 have n:=Slot.nu35 a.good.1
 have ne:=n.mono g
 have pd:z.G.Mod p:=Grow.weaken m
 have md:f.m.Mod l.d:=Grow.weaken (a.radius.2.1.trans (Much.grow f.photo.2.2.2.2.1))
 have id:=back95 a.radius.1 (eps95 f) a.radius.2.2 (ei95 f)
 have i:f.m.Mod (4*l.d)⁻¹:=by rw [mul_inv];exact (frac95 _).mul id
 have d:=((four95 _).mul md).mono g
 have j:=in95 (mul_pos (by norm_num:(0:Hy ℝ)<4) a.radius.1) (i.mono g)
 have ma:f.m.Mod (p/(4*l.d)):=by rw [div_eq_mul_inv];exact (B35.unif m _).mul i
 have u:=Grow.mul (Grow.mul B35.twice m) f.blur.2
 rw [one_mul,one_mul] at u
 have mb:=B35.unif u f.m
 have ra:z.G.res A=z.G.res l.s.nu*(z.G.res p/(4*l.ρ)):=by
  unfold A
  rw [Scale.res_mul ne (ma.mono g),Scale.res_div pd d j,
   Scale.res_mul (four95 _) (md.mono g),Scale.res_ofNat]
 have rb:z.G.res B=z.G.res l.s.nu*(2*z.G.res p*z.G.res f.η):=by
  unfold B
  rw [Scale.res_mul ne (mb.mono g),Scale.res_mul ((B35.twoMod z.G).mul pd) (B35.unif f.blur.2 _),
   Scale.res_mul (B35.twoMod _) pd,Scale.res_ofNat]
 rw [eq,leg,mul_add,←mul_assoc,←ra,←mul_assoc (z.G.res l.s.nu),←rb]
 exact val_dot g (n.mul ma) (n.mul mb) (movement_full a x)
private lemma bound95 {G:Scale}{a:Hy ℝ} (p:0<a) (m:G.Mod a) (i:G.Mod a⁻¹):
  Grow 2 (G.res a).val a:=by
 have h:=Much.abs_lt (Scale.Tiny.mul_mod (Scale.res_approx m) i)
 rw [abs_one,abs_mul,abs_of_pos (inv_pos.mpr p),←div_eq_mul_inv,div_lt_iff₀ p,one_mul] at h
 refine Grow.trans (Grow.of_abs_le ?_) (Grow.add (Grow.refl a) (Grow.refl a))
 rw [abs_of_pos (add_pos p p)]
 exact abs_le.mpr (by constructor<;>linarith [(abs_lt.mp h).1,(abs_lt.mp h).2])
private lemma little95 {m:Scale}{x a:Hy ℝ} (p:0<a) (i:m.Mod a⁻¹) (k:m.Tiny x):Sm95 2 x a:=by
 intro y
 have v:=Grow.mul i (Grow.refl a)
 rw [inv_mul_cancel₀ p.ne',one_mul] at v
 exact k (v.trans (Grow.weaken y))
set_option synthInstance.maxSize 2048 in
theorem lyrics {L} (pair:f.Pair l r) (x:t.Presents l V) (y:t.Presents r L)
  {p:(fixed Real)} (nn:0≤p) (le:p≤1/4):
  Lax (f.ε*f.h) (0) (t.line l V p+t.line r L p+(t.fund.grant l.s.a l.s.b).val):=by
 have m:Grow 2 p 1:=K36.rise nn (le.trans (by norm_num))
 have np:=B35.nonneg (B35.unif m z.G) nn
 have b:z.G.res p≤1/4:=by
  have e:=B35.res (B35.unif m z.G) (show z.G.Mod (1/4) from by rw [one_div];exact frac95 _) le
  rwa [Scale.res_div z.G.mod_one (four95 _) (in95 (by norm_num) (frac95 _)),Scale.res_one,Scale.res_ofNat] at e
 have g:=mg95 f
 have hi:=back95 f.target.1 f.width.1 (Much.grow f.width.2.1) f.width.2.2
 have he:=Much.grow f.photo.2.2.2.2.1
 have hh:=(Much.grow f.target.2.1).trans he
 have q:=Grow.mul (bound95 (eps95 f) (B35.unif he z.G) ((ei95 f).mono g))
  (bound95 f.target.1 (B35.unif hh z.G) (hi.mono g))
 have d:=refrain pair x y np b
 let y₀:=(t.leg l V (z.G.res p) l.s).val+(t.leg r L (z.G.res p) r.s).val+(t.fund.grant l.s.a l.s.b).val
 have h:Lax (f.ε*f.h) 0 y₀:=by
  exact Lax.weaken (e:=(z.G.res f.ε).val*(z.G.res f.h).val) d q
 apply h.trans
 right
 apply little95 (m:=f.m) (mul_pos (eps95 f) f.target.1) (by rw [mul_inv];exact (ei95 f).mul hi)
 unfold y₀
 rw [add_sub_add_right_eq_sub]
 exact AlmostEq.add (line_eq pair.left x m) (line_eq pair.right y m)
end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
namespace Needle.Cast
open NSA.Pin35
open NSA.ShelfModel hiding full
open NSA.Transfer Filter
private lemma buildIdx95 {n x:fixed ℕ}(h:x<n):∃i:HFin n,hval i=x:=by
 obtain ⟨j,a,b,f,g⟩:=pair_rep_hy n x
 obtain ⟨r,_,l⟩:=reindex_of_eventually ((plt g f).mp h)
 obtain ⟨i,k⟩:=((rep_hfin f).reidx r).exists_represented (fun t=>⟨b (r t),l t⟩)
 exact ⟨i,(rep_hval (f.reidx r) k).unique (g.reidx r)⟩
private lemma idxExt95 {n:fixed ℕ}{i k:HFin n}(e:hval i=hval k):i=k:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 obtain ⟨r,b,u⟩:=(rep_hfin h).exists_rep i
 obtain ⟨s,c,v⟩:=((rep_hfin h).reidx r).exists_rep k
 have f:=(h.reidx r).reidx s
 exact ((u.reidx s).eq_iff v).mpr (((rep_hval f (u.reidx s)).eq_iff (rep_hval f v)).mp e |>.mono fun _ q=>Fin.ext q)
private lemma predIdx95 {n:fixed ℕ}(p:n≠0):∃x,n=x+1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 have e:=(tr_not _ _ (h.eq_iff (pz j))).mp p
 exact (tr_ex _ _ _ (fun i x=>a i=x+1) (rep_std j ℕ)
  (fun _ r _ f=>(h.reidx r).eq_iff (pa f (po _)))).mpr (e.mono fun i l=>⟨a i-1,by omega⟩)
private lemma zeroIdx95 (x:fixed ℕ):0≤x:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 exact (ple (pz j) h).mpr (Eventually.of_forall fun _=>Nat.zero_le _)
private lemma beat95 {n i:Hy ℕ} (l:i<n):∃ j:HFin n,i=hval j:=by
 obtain ⟨j,h⟩:=buildIdx95 l
 exact ⟨j,h.symm⟩
private lemma pred95 {n i:Hy ℕ} (l:i≤n) (u:i≠0):∃ j:HFin n,i=hval j+1:=by
 obtain ⟨x,rfl⟩:=predIdx95 u
 obtain ⟨j,rfl⟩:=beat95 (hnat_lt.mpr l)
 exact ⟨j,rfl⟩
private lemma rowArray95 (n:Hy ℕ):∃ f:Arr (fixed ℕ) (HFin (n+1)),∀t,hval (f t)=min t n:=by
 obtain ⟨j,N,h⟩:=exists_rep_hy n
 have q:=pa h (po j)
 obtain ⟨f,u⟩:=(rep_arr (rep_std j ℕ) (rep_hfin q)).exists_represented
  (fun i x=>⟨min x (N i),Nat.lt_succ_of_le (min_le_right ..)⟩)
 refine ⟨f,fun t=>?_⟩
 obtain ⟨r,T,v⟩:=(rep_std j ℕ).exists_rep t
 exact (rep_hval (q.reidx r) (rep_ieval (rep_std _ ℕ) ((rep_hfin q).reidx r)
  (u.reidx r) v)).unique (pmin v (h.reidx r))
private lemma row95:Legal row:=by
 have e (n x:Hy ℕ):∃ i:HFin (n+1),hval i=min x n:=
  ⟨(rowArray95 n).choose x,(rowArray95 n).choose_spec x⟩
 have l (n:Hy ℕ):Legal (fun t=>(e n t).choose):=by
  obtain ⟨f,hf⟩:=rowArray95 n
  have eq:(fun t=>(e n t).choose)=ieval f:=by
    funext x
    exact idxExt95 ((e n x).choose_spec.trans (hf x).symm)
  rw [eq]
  exact legal_ieval_const _
 change Legal (fun t k=>ipair (e breaths t).choose (e full k).choose)
 exact legal_fun fun I _ h=>plot_fun fun K r _ g=>
  (legal_ipair.map ((l breaths).map (h.reindex r))).app ((l full).map g)
private lemma dive95 (j:Pipe):Legal (dive j):=by
 have a (f:Arr (fixed ℕ) (Arr (fixed ℕ) Pipe)):Legal (fun k u=>f k u):=
  legal_fun fun I _ h=>plot_fun fun K r _ g=>
   (((legal_ieval.map (legal_auto (fixed ℕ) K)).app (legal_auto Pipe K)).app
    ((legal_ieval_const f).map (h.reindex r))).app g
 unfold dive
 apply a
open NSA.ShelfModel hiding full
open NSA.Transfer Filter
section
open NSA.Transfer.Prog
universe u v
variable {j:Stage}{G:Type u}{A:G→Type v}{I:NSA.Obj.{v}}{e:Prog.Env G}
variable {s:Sample→G}{y:∀i,A (s i)}{x:I}
private abbrev mp95:=@models_push j G A I e x s y
private abbrev me95:=@models_empty j
end
set_option maxHeartbeats 1400000 in
private lemma valid95 {E:EC.Env} (s:Sheet E) (i:Beat) (j:Pipe) (w:Ear E):
 s w i j=stripe s (hval i) (hval j) w:=by
 obtain ⟨t,X,Y,x0,y0⟩:=pair_rep_hy (Ear E) (Chip E)
 obtain ⟨r,N,n0⟩:=(rep_std t ℕ).exists_rep breaths
 obtain ⟨u,M,m0⟩:=(rep_std r.stage ℕ).exists_rep (2^full)
 have x1:=(x0.reidx r).reidx u
 have y1:=(y0.reidx r).reidx u
 have n1:=n0.reidx u
 have h:=rep_arr (rep_hfin n1) (rep_arr (rep_hfin m0) y1)
 obtain ⟨a,S,s0⟩:=(rep_arr x1 h).exists_rep s
 obtain ⟨b,G,g0⟩:=(y1.reidx a).exists_rep (blank E)
 obtain ⟨c,P,i0⟩:=(rep_hfin ((n1.reidx a).reidx b)).exists_rep i
 obtain ⟨d,Q,j0⟩:=(rep_hfin (((m0.reidx a).reidx b).reidx c)).exists_rep j
 obtain ⟨e,Z,z⟩:=((((x1.reidx a).reidx b).reidx c).reidx d).exists_rep w
 have x:=((((x1.reidx a).reidx b).reidx c).reidx d).reidx e
 have y:=((((y1.reidx a).reidx b).reidx c).reidx d).reidx e
 have n:=((((n1.reidx a).reidx b).reidx c).reidx d).reidx e
 have m:=((((m0.reidx a).reidx b).reidx c).reidx d).reidx e
 have ss:=(((s0.reidx b).reidx c).reidx d).reidx e
 have g:=((g0.reidx c).reidx d).reidx e
 have p:=(i0.reidx d).reidx e
 have q:=j0.reidx e
 have hn:=rep_hfin n
 have hm:=rep_hfin m
 have V:=rep_arr hm y
 have L:=rep_ieval x (rep_arr hn V) ss z
 have R:Rep e.stage (stripe s (hval i) (hval j)) _:=NSA.Transfer.Prog.rep_read _ _ _ _ _ _ _
  (mp95 (mp95 (mp95 (mp95 (mp95 (mp95 (mp95 (mp95 me95 x) y) n) m) ss) g) (rep_hval n p)) (rep_hval m q))
 refine ((rep_ieval hm y (rep_ieval hn V L p) q).eq_iff (rep_ieval x y R z)).mpr
  (Eventually.of_forall fun l=>?_)
 simp only [dif_pos (P (d (e l))).isLt,dif_pos (Q (e l)).isLt]
set_option maxHeartbeats 1400000 in
private lemma wash95 {E:EC.Env} (s:Sheet E) (i j:fixed ℕ) (w:Ear E) (hw:s w=wash E):
 stripe s i j w=blank E:=by
 obtain ⟨t,X,Y,x0,y0⟩:=pair_rep_hy (Ear E) (Chip E)
 obtain ⟨r,N,n0⟩:=(rep_std t ℕ).exists_rep breaths
 obtain ⟨u,M,m0⟩:=(rep_std r.stage ℕ).exists_rep (2^full)
 have x1:=(x0.reidx r).reidx u
 have y1:=(y0.reidx r).reidx u
 have n1:=n0.reidx u
 have h:=rep_arr (rep_hfin n1) (rep_arr (rep_hfin m0) y1)
 obtain ⟨a,S,s0⟩:=(rep_arr x1 h).exists_rep s
 obtain ⟨b,G,g0⟩:=(y1.reidx a).exists_rep (blank E)
 obtain ⟨c,P,i0⟩:=(rep_std b.stage ℕ).exists_rep i
 obtain ⟨d,Q,j0⟩:=(rep_std c.stage ℕ).exists_rep j
 obtain ⟨e,Z,z⟩:=((((x1.reidx a).reidx b).reidx c).reidx d).exists_rep w
 have x:=((((x1.reidx a).reidx b).reidx c).reidx d).reidx e
 have y:=((((y1.reidx a).reidx b).reidx c).reidx d).reidx e
 have n:=((((n1.reidx a).reidx b).reidx c).reidx d).reidx e
 have m:=((((m0.reidx a).reidx b).reidx c).reidx d).reidx e
 have ss:=(((s0.reidx b).reidx c).reidx d).reidx e
 have g:=((g0.reidx c).reidx d).reidx e
 have p:=(i0.reidx d).reidx e
 have q:=j0.reidx e
 have hn:=rep_hfin n
 have hm:=rep_hfin m
 have V:=rep_arr hm y
 have L:=rep_ieval x (rep_arr hn V) ss z
 have R:Rep e.stage (stripe s i j) _:=NSA.Transfer.Prog.rep_read _ _ _ _ _ _ _
  (mp95 (mp95 (mp95 (mp95 (mp95 (mp95 (mp95 (mp95 me95 x) y) n) m) ss) g) p) q)
 have T:=rep_iconst hn V (rep_iconst hm y g)
 have eq:=(L.eq_iff T).mp hw
 refine ((rep_ieval x y R z).eq_iff g).mpr ?_
 filter_upwards [eq] with l u
 split_ifs<;> first | rfl | rw [u]
set_option maxHeartbeats 950000 in
private lemma sock95 {u:Hy ℕ} (h:u<2^full):hval (socket u)=u:=by
 have j:∃t,∃d:Sample→ℕ,Rep t full d∧ ∀i,0<d i:=by
  obtain ⟨t,d,r⟩:=exists_rep_hy full
  obtain ⟨m,_,p⟩:=reindex_of_eventually ((plt (pz _) r).mp rot_pos)
  exact ⟨_,_,r.reidx m,p⟩
 let d:=j.choose_spec.choose
 have f:=ppow (rep_std _ (2:ℕ)) j.choose_spec.choose_spec.1
 have v:=rep_hfin f
 have q:=(rep_arr (rep_std _ ℕ) v).exists_represented
  (fun i x=>⟨x % 2^(d i),Nat.mod_lt _ (by positivity)⟩)
 obtain ⟨r,b,w⟩:=(rep_std j.choose ℕ).exists_rep u
 have a:=rep_ieval (rep_std _ ℕ) (v.reidx r) (q.choose_spec.reidx r) w
 apply ((rep_hval (f.reidx r) a).eq_iff w).mpr
 exact ((plt w (f.reidx r)).mp h).mono fun _ l=>Nat.mod_eq_of_lt l
private lemma ev95b {A B:NSA.Obj.{0}}{I:Probe}{u:I→Arr A B}{v:I→A}
  (p:Plot u) (q:Plot v):Plot (fun i=>u i (v i)):=
 (((legal_ieval.map (legal_auto A I)).app (legal_auto B I)).app p).app q
private lemma film95 {E:EC.Env}{J:NSA.Obj.{0}}:Legal (@stageFilm J E):=by
 have l:Legal (listen (E:=E)):=by
  have e:listen (E:=E)=ieval (stageFilm (E:=E) (iid (Ear E))):=by
   funext i
   exact ((stageFilm_eval (iid (Ear E)) i).trans (iid_apply _)).symm
  rw [e]
  exact legal_ieval_const _
 refine legal_fun fun I _ h=>plot_opack (legal_auto (Span E) I) (legal_auto J I) ?_
 refine plot_fun fun K r _ a=>?_
 exact (((legal_ieval.map (legal_auto (Ear E) K)).app (legal_auto J K)).app
  (h.reindex r)).app (l.map a)
variable [z.Ukulele][z.Paver][z.PaverOK]
variable {n:Needle z} (p:n.Cast)
variable (x:CoatFilm z.E)
private theorem fired_of (i:Beat) (j:Pipe) (f:(fixed Nat)→z.Z.Pt)
  (h:∀ u,u<2^full→p.cell x (jobRow i full) (socket u)=f u):
  Fired full f (p.cell x (jobRow i 0) j):=by
 refine ⟨fun k u=>p.cell x (jobRow i k) (dive j k u),
  ⟨legal_fun fun I _ h=>plot_fun fun K r _ g=>
    ((p.legal_cell.map (legal_auto x K)).app ((row95.map (legal_auto (hval i+1) K)).app
     (h.reindex r))).app (((dive95 j).map (h.reindex r)).app g),fun {k u} l g=>?_⟩,
  by simp only [dive_start],fun u hu=>by simp only [dive_end _ hu,h u hu]⟩
 rw [p.branch_cell x i k _ l,(dive_step _ l g).1,(dive_step _ l g).2]
theorem unison (t) (l:t≤breaths) (j:Pipe):
   p.cell x (row t 0) j=p.cell x (row t 0) lip:=by
 by_cases h:t=0
 · have b:count (row t 0)=0:=(count_row _ _ l).trans h
   rw [p.start _ _ _ b,p.start _ _ _ b]
 obtain ⟨i,rfl⟩:=pred95 l h
 have e (u):=(p.fired_of x i u (fun a=>p.cell x (jobRow i full) (socket a))
   (fun _ _=>rfl)).bake le_rfl
 exact (e j).symm.trans (e lip)
def coat (s:Sheet z.E):=p.cell (stageFilm s) last lip
theorem legal_coat:Legal p.coat:=
 legal_fun fun I _ h=>((p.legal_cell.map (film95.map h)).app (legal_auto last I)).app (legal_auto lip I)
set_option maxHeartbeats 1250000 in
theorem cook (s:Sheet z.E):
  ∃t:(fixed Nat)→z.Z.Pt,Legal t∧t 0=0∧t breaths=p.coat s∧
   ∀i,i<breaths→Fired full (fun j=>t i+n.chip (stripe s i j)) (t (i+1)):=by
 refine ⟨fun i=>p.cell (stageFilm s) (row i 0) lip,
  legal_fun fun I _ a=>((p.legal_cell.map (legal_auto (stageFilm s) I)).app
   ((row95.map a).app (legal_auto 0 I))).app (legal_auto lip I),
  p.start _ _ _ (count_row _ _ (zeroIdx95 breaths)),rfl,fun i l=>?_⟩
 obtain ⟨i,rfl⟩:=beat95 l
 refine p.fired_of _ i _ _ (fun u h=>?_)
 have e:noteFilm (stageFilm s) i (socket u)=stageFilm (stripe s (hval i) u):=by
  apply arr_ext;intro a
  unfold noteFilm
  rw [opack_apply (f:=fun a=>stageFilm s a i (socket u))
   (legal_fun fun K _ k=>ev95b (ev95b ((legal_ieval_const _).map k)
    (legal_auto i K)) (legal_auto (socket u) K)),stageFilm_eval,stageFilm_eval]
  have l:=sock95 h
  let v:=socket u
  change hval v=u at l
  exact (valid95 s i v _).trans (by rw [l])
 rw [feed_cell,p.unison _ _ l.le,e,Pad.reel]
 rfl
set_option maxHeartbeats 1100000 in
theorem silent:p.coat (opack fun _=>wash z.E)=0:=by
 obtain ⟨t,lt,a,b,h⟩:=p.cook (opack fun _=>wash z.E)
 have e (i j):stripe (opack fun _=>wash z.E) i j=
   opack (fun _=>blank z.E):=by
  apply arr_ext;intro x
  rw [opack_apply (f:=fun _=>blank z.E) (legal_fun fun I _ _=>legal_auto _ I)]
  exact wash95 _ i j x (opack_apply (f:=fun _=>wash z.E) (legal_fun fun I _ _=>legal_auto _ I) x)
 have d:(t breaths).d 0≤(t 0).d 0:=by
  apply Legal.descend (f:=fun i=>(t i).d 0)
   (legal_fun fun J _ a=>((Arena.Pt.legal_d.map (legal_auto z.Z J)).app (lt.map a)).app (legal_auto 0 J))
   (show topS.Mod breaths from VF.N36.mq (by decide:991≤1260000))
  intro i l
  rw [←(h i l).bake le_rfl]
  simp only [e,n.blank_chip,Arena.Pt.add_zero_pt,bake_const le_rfl,le_refl]
 rw [a,Arena.Pt.d_self,b] at d
 exact (Arena.Pt.d_eq_zero ..).mp (le_antisymm d (Arena.Pt.d_nonneg ..))
def horn:Horn z.E z.Z where
 action:=action z
 legal_action:=Bisque.legal_action
 air:=n.air
 legal_air:=n.legal_air
 mute:=n.mute
 d_air:=n.d_air
 tail_air:=n.tail_air
 spin p _ m:=n.spin p m
 keep_red:=n.keep_red
 keep_blue:=n.keep_blue
 click:=n.click
 chip:=n.chip
 legal_chip:=n.legal_chip
 box_chip:=n.box_chip
 hit_chip:=n.hit_chip
 blank_chip:=n.blank_chip
 act_chip:=n.act_chip
 coat:=p.coat
 legal_coat:=p.legal_coat
 cook:=p.cook
theorem dab (v):p.inkpad.dab v=p.horn.voice v:=by
 rw [←Pad.reel,result,
  show partOne (stageFilm v)=stageFilm (opack fun i=>ifst (v i)) by
   apply arr_ext;intro i
   rw [fst95,stageFilm_eval,stageFilm_eval]
   exact (opack_apply (f:=fun a=>ifst (v a))
    (legal_fun fun _ _ h=>legal_ifst.map ((legal_ieval_const v).map h)) _).symm,
  show partTwo (stageFilm v)=stageFilm (opack fun i=>isnd (v i)) by
   apply arr_ext;intro i
   rw [snd95,stageFilm_eval,stageFilm_eval]
   exact (opack_apply (f:=fun a=>isnd (v a))
    (legal_fun fun _ _ h=>legal_isnd.map ((legal_ieval_const v).map h)) _).symm,
  Pad.reel]
 rfl
end Needle.Cast
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele][z.Paver][z.PaverOK]
variable {E:EC.Env}
namespace Relay
variable [s:Smelt z]
open Hearth
open Glaze
set_option maxHeartbeats 900000 in
open NSA.Pin21 hiding ad im ask in
open NSA.Pin25 in
def mount (a:Facade E):Hue E:=by
 refine (im (ad (ad start (job E)) a) _).pick ?_
 rintro ⟨⟨_,u⟩,a⟩
 exact NumberField.InfinitePlace.mk a
open NSA.Transfer.Prog
set_option maxHeartbeats 800000 in
private theorem legalR95 (v:Hue E):Legal (fun r:Row=>ribbon v (rowLevel r)):=by
 refine legal_fun fun I _ h=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto empty I) (legal_auto rack I)) (legal_auto (job E) I))
  (legal_ifst.map h)) (legal_auto v I))
private theorem legalM95 (E:EC.Env):Legal (@mount E):=by
 refine legal_fun fun I _ h=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) (legal_auto (job E) I)) h)
def origin (v:Hue E):Schema E:=
 packSec (fun r=>ribbon v (rowLevel r)) (legalR95 v)
def stamp (E:EC.Env):Passport E:=
 opack fun a=>origin (mount a)
set_option maxHeartbeats 1200000 in
private theorem legalO95 (E:EC.Env):Legal (@origin E):=by
 refine legal_fun fun I v h=>?_
 have g:Legal (fun r:Row=>Arm E (rowLevel r)):=by
  refine legal_fun fun I _ h=>?_
  exact plot_readType _ _ (plot_push _ _ (legal_auto _ I) (legal_ifst.map h))
 refine ((((legal_packSec.map (legal_auto Row I)).app (g I)).app (legal_auto (inferInstance:Testable Row) I)).app ?_).app (plot_proof fun i=>legalR95 (v i))
 refine plot_fun fun J u _ a=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto empty J) (legal_auto rack J)) (legal_auto (job E) J))
  (legal_ifst.map a)) (h.reindex u))
private theorem stamp95 (a:Facade E):stamp E a=origin (mount a):=
 opack_apply (f:=fun a:Facade E=>origin (mount a))
  (legal_fun fun _ _ h=>(legalO95 E).map ((legalM95 E).map h)) a
theorem stamp_drift (a:Facade E) (r x):
  drift (stamp E a) r x=radius (stepLine E r (ribbon (mount a) (rowLevel r)) x):=by
 rw [stamp95,Ramp.drift,chartArm_eq,origin,eval_pack_sec]
 rfl
def peel (F:Rule E):(NSA.Arr (Span E) (Actor E)):=
 opack fun i=>F (mount (ifst i)) (isnd i)
def castKey (F:Rule E):(NSA.Arr (Span E) (Pixel E)):=
 opack fun i=>ipair (mount (ifst i)) (peel F i)
private theorem peel95 (F:Rule E) (i:Span E):peel F i=F (mount (ifst i)) (isnd i):=by
 unfold peel
 apply opack_apply
 refine legal_fun fun I _ h=>?_
 exact (((legal_ieval.map (legal_auto (Actor E) I)).app (legal_auto (Actor E) I)).app
  ((legal_ieval_const F).map ((legalM95 E).map (legal_ifst.map h)))).app (legal_isnd.map h)
private theorem key95 (F:Rule E) (i:Span E):castKey F i=ipair (mount (ifst i)) (peel F i):=by
 unfold castKey
 apply opack_apply
 exact legal_fun fun _ _ h=>(legal_ipair.map ((legalM95 E).map (legal_ifst.map h))).app
  ((legal_ieval_const (peel F)).map h)
theorem peel_gobo (f:Fuel) (F:Rule z.E):
  z.Gobo (castKey F)
   (s.pad.showreel (refresh s f (stamp z.E) (peel F))):=by
 apply s.show_gobo
 intro i j e
 rw [refresh_eval,refresh_eval]
 have h:peel F i=peel F j∧stamp z.E (ifst i)=stamp z.E (ifst j):=by
  rw [key95,key95] at e
  have a:=congrArg ifst e
  have b:=congrArg isnd e
  simp only [ifst_ipair,isnd_ipair] at a b
  rw [stamp95,stamp95,a]
  exact ⟨b,rfl⟩
 rw [h.1,h.2]
set_option maxHeartbeats 950000 in
open NSA.Pin21 hiding ad ask im in
open NSA.Pin25 in
private theorem sat95 (b:Tile) (ρ:Registry E) (d:Radio.Dirt) (i:Ear E):
 ifst (isnd (satActor b ρ d i))=ρ:=by
 refine (ask (ad (ad (ad (ad (crJ E) b) ρ) d) i) _).use ?_
 rintro ⟨⟨⟨⟨_,b⟩,ρ⟩,d⟩,i⟩
 rfl
theorem peel_drop {f:Fuel} (ok:f.OK) {r t} (has:f.Has r t)
   {F:Rule z.E} (flash:∀ v,Glaze.Flash r t v (F v)):
   z.Zdrop (remote s (stamp z.E) f)=
   z.Zdrop (s.pad.showreel (refresh s f (stamp z.E) (peel F))):=by
 refine refresh_drop _ (fun c=>?_)
 obtain ⟨k,x,e,small⟩:=
   (flash (mount (hue c))).quiet (ifst c) (ifst (isnd (isnd c)))
 rw [refresh_dab _ _ _ _ (inset r k x)]
 · refine s.glossy.costed.whisper _ _ ok has k x ?_
   rw [stamp_drift]
   exact small
 · intro i
   rw [e _ (seat_tile ..) (sat95 ..),peel95,watch,ifst_ipair,isnd_ipair]
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA
open Square Crystal Deck
variable {E:EC.Env}
open NSA.Pin21 hiding ad ask im
open NSA.Pin25
private abbrev ci95 (i:Iris E):=ad (ad start (job E)) i
set_option maxHeartbeats 255000 in
def frob (i:Iris E):NSA.Arr (GridM E) (GridM E):=by
 refine (im (ci95 i) _).pick ?_
 rintro ⟨⟨_,J⟩,i⟩
 exact fun x=>Forecast.strain J i x
set_option maxHeartbeats 255000 in
def bud (i:Iris E):NSA.Arr (GridM E) (GridM E):=by
 refine (im (ci95 i) _).pick ?_
 rintro ⟨⟨_,J⟩,i⟩
 exact fun x=>Forecast.bud J i x
def gust (E:EC.Env) (p:HPrime):FlareUp:=Lift.map (Forecast.gust E) p
set_option maxHeartbeats 255000 in
def grow (i:Iris E) (α:Ore (gust E i.p)):NSA.Arr (GridM E) (GridM E):=by
 refine (im (ad (ci95 i) α) _).pick ?_
 rintro ⟨⟨⟨_,J⟩,i⟩,α⟩
 exact fun x=>Forecast.grow J i α x
variable (i:Iris E)
lemma gust_q (E p):primePower (gust E p)= p.num:=by
 exact (ask (ad start p) _).use fun _=>rfl
set_option maxHeartbeats 255000 in
lemma grow_gen (x):grow i (gen _) x= frob i x:=by
 refine (ask (ad (ci95 i) x) _).use ?_
 rintro ⟨⟨⟨_,J⟩,i⟩,x⟩
 exact Forecast.grow_gen J i x
set_option maxHeartbeats 255000 in
lemma grow_star_gen (x):grow i (star (gen _)) x=bud i x:=by
 exact (ask (ad (ci95 i) x) _).use fun _=>rfl
set_option maxHeartbeats 255000 in
lemma frob_bijective:Function.Bijective (frob i):=by
 constructor
 · intro x y
   refine (ask (ad (ad (ci95 i) x) y) _).use ?_
   rintro ⟨⟨⟨⟨_,J⟩,i⟩,x⟩,y⟩
   exact fun h=>(Forecast.strain J i).injective h
 · intro y
   refine (ask (ad (ci95 i) y) _).use ?_
   rintro ⟨⟨⟨_,J⟩,i⟩,y⟩
   exact (Forecast.strain J i).surjective y
end OAI.NumberTheory.RankCircuits.Igneous
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station}{k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
open Eng
variable {I:Type}{Q:Board z (I×Bool)}{L P:Q.Flags}
set_option maxHeartbeats 550000 in
private lemma lax95 {x y:Hy ℝ} (u:AlmostLE f.m.v x y):Lax (f.ε*f.h) x y:=by
 rcases le_total x y with l|l
 · exact Or.inl l
 right
 intro g
 apply u
 rw [max_eq_left (sub_nonneg.mpr l)]
 have m {x:Hy ℝ} (p:0<x) (h:f.m.Mod x⁻¹):Grow f.m.v 1 x:=by
   have d:=Grow.mul h (Grow.refl (g:=f.m.v) x)
   rwa [inv_mul_cancel₀ p.ne',one_mul] at d
 have t:=f.photo.2.2.2
 have a:=Grow.mul (m t.1 t.2.2.1) ((m f.width.1 f.width.2.2).trans (Grow.weaken (Much.grow f.width.2.1)))
 rw [one_mul] at a
 exact a.trans (Grow.weaken g)
namespace Play
variable {t:f.Play} (h:f.Stage Q t.y L t.Y)
def share (t:f.Play) (Q:Board z (I×Bool)) (i:I):=
 t.fund.grant (Q.s (i,true)).a (Q.s (i,true)).b
def verse (t:f.Play) (L P:Q.Flags) (i):=
 t.line (side Q t.y L i) (P i) (Q.p i)
theorem verse_sum [Fintype I]:
  ∑i,t.verse L P i=
   Q.echoCost (fun i=>t.y (Q.s i)) L P+4*f.η*f.ε*Q.h f.ε*t.ρ.val:=by
 unfold Board.h verse line
 rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
 rfl
variable [Soundness]
include h
theorem verses (p:∀ i,t.Presents (side Q t.y L i) (P i)) (i:I):
  Lax (f.ε*f.h) (0) ((∑b,t.verse L P (i,b))+(t.share Q i).val):=by
 have a:=h.flash.fair.active (i,false)
 rw [Fintype.sum_bool,verse,verse,h.flash.matched i]
 exact lyrics (h.pair i) (p _) (p _) a.1.le a.2.1
variable [Fintype I]
theorem shares:
  Lax (f.ε*f.h) (∑i,(t.share Q i).val) (t.fund.balance.val):=by
 obtain ⟨a,ha,span⟩:=h.flash.span
 have budget:AlmostLE (z.G.res f.m.v) (∑i,t.share Q i) (t.fund.balance):=by
  rw [←t.fund.full ha]
  apply t.fund.pay _ (fun i=>Q.s (i,true)) _ (Shell.full _ ha) (fun i _=>span i)
  exact fun i j n=>h.flash.fair.apart (fun e=>n (congrArg Prod.fst e))
 have s:(∑i,t.share Q i).val=∑ i,(t.share Q i).val:=
  map_sum z.G.coefficient.subtype (t.share Q) _
 rw [←s]
 exact lax95 ((C38.pass (f.photo.1.trans z.ug35)).mp budget)
theorem concert (p:∀ i,t.Presents (side Q t.y L i) (P i)):
  Lax (f.ε*f.h) (0) (t.fund.balance.val+Q.echoCost (fun i=>t.y (Q.s i)) L P
   +4*f.η*f.ε*Q.h f.ε*t.ρ.val):=by
 have e:=Lax.sum Finset.univ (fun i _=>verses h p i)
 rw [Finset.sum_const_zero,Finset.sum_add_distrib,
  ←Fintype.sum_prod_type (t.verse L P),verse_sum] at e
 refine Lax.trans e ?_
 rw [add_comm _ (∑i,(t.share Q i).val),add_assoc t.fund.balance.val]
 exact Lax.add (shares h) (Lax.of_le le_rfl)
omit [Fintype I] in
theorem presents [Tight] {c} (clean:k.CleanFlag c t.Z)
   (ps:∀ i,k.Portrait (Q.s i) t.Z (P i)) (boxes:∀ i,(P i).box (20*f.m.v))
   (i):t.Presents (side Q t.y L i) (P i):=
 ⟨rfl,h.still (ps i) ((boxes i).fits
   ((B35.down ((B35.twoMod _).pow 5) (by norm_num:(0:Hy ℝ)≤20) (by norm_num)).mul (B35.selfMod _))),ps i,
   (ps i).receives (h.good i) clean⟩
end Play
namespace Stage
variable [Soundness][Tight][Fintype I] {y:∀ s,(z.X s).Flag}{X Y:k.space.Flag}
private lemma close95 {G:Scale}{x:G.R}{y:Hy ℝ} (a:Grow 2 x.val y) (m:G.Mod y):Grow 2 x (G.res y):=by
 obtain ⟨n,e⟩:=a
 have t:=B35.twoMod G
 have q:=t.max t.abs
 have d:=(Scale.res_le_iff x.mod.abs ((q.pow n).mul m.abs)).mpr (AlmostLE.of_le e)
 refine ⟨n,?_⟩
 rw [Scale.res_abs x.mod,Scale.res_val,Scale.res_mul (q.pow n) m.abs,Scale.res_pow q,
  Scale.res_max t t.abs,Scale.res_abs t,Scale.res_abs m] at d
 simpa only [Scale.res_ofNat] using d
private lemma div95 {e x:Hy ℝ} (p:0<e) (h:Lax e 0 x):AlmostLE 2 0 (x/e):=by
 have a:=h.mul (inv_pos.mpr p).le (f:=1) (by rw [inv_mul_cancel₀ p.ne'];exact Grow.refl _)
 rw [mul_zero,←div_eq_inv_mul] at a
 rcases a with w|w
 · exact AlmostLE.of_le w
 exact (show AlmostEq 2 0 (x/e) from w).le
set_option maxHeartbeats 700000 in
theorem echo (h:f.Stage Q y L Y) {lam b}
  (lit:k.LitFrom f.m f.ε lam X Y)
  (eq:f.h=f.ε/b) (slow:Much (2) (b*f.ε) (1)):
  Q.Echo k f.m f.ε lam b (4*f.η) X Y (fun i=>y (Q.s i)) L where
 gap:=⟨mul_nonneg (by norm_num) f.blur.1,B35.mul1
  (by simpa using (Grow.nsmul (g:=(2:Hy ℝ)) (1:Hy ℝ) 4)) f.blur.2⟩
 bound Z P _ clean ps box boxes near:=by
  obtain ⟨_,hp,pm,ep,et,_⟩:=f.photo
  have l:=Much.abs_lt (Much.trans f.width.2.1 f.target.2.1)
  rw [abs_of_pos f.width.1,abs_of_pos ep] at l
  obtain ⟨F,cost⟩:=lit.sponsor f.range (Much.grow et) hp (B35.unif pm _)
   f.width.1 l.le f.width.2.2 clean box
  rw [←eq] at near
  have mh:=B35.unif ((Much.grow f.target.2.1).trans (Much.grow et)) z.G
  let t:f.Play:=⟨Z,Y,y,F,h.center,close95 near mh⟩
  have ans:=Play.concert (t:=t) (P:=P) h (Play.presents h clean ps boxes)
  dsimp only [Play.ρ,t] at ans
  have bp:0<b:=(div_pos_iff_of_pos_left ep).mp (eq ▸ f.target.1)
  have c:=lax95 (f:=f) cost
  have j:Much 2 (f.ε^3) (f.ε*f.h):=by
   intro g
   apply slow
   rw [eq] at g
   convert Grow.mul g (Grow.refl (b/f.ε^2)) using 1<;> field_simp<;>ring
  rw [sq,mul_div_assoc,←eq]
  apply div95 (mul_pos ep f.target.1)
  refine ans.trans (Lax.add (Lax.add (c.trans ?_) (Lax.of_le le_rfl)) (Lax.of_le le_rfl))
  right
  rwa [add_sub_cancel_left]
end Stage
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
namespace Needle
variable [z.Ukulele][z.Paver][z.PaverOK]
variable (n:Needle z)
open Cast
private theorem small95 (i:ℕ) (h:i≤1000000) (f:Fire):f.g.Mod (topS.res (Q i)).val:=
 B35.resMod f.hi ((VF.N36.mq h).mono f.lo)
private theorem legalNote95 {E:EC.Env} (x:CoatFilm E):Legal (noteFilm x):=by
 refine legal_fun fun _ _ i=>plot_fun fun I r _ j=>?_
 refine plot_opack (legal_auto (Span E) I) (legal_auto (Chip E) I) ?_
 refine plot_fun fun J s _ k=>?_
 exact Cast.ev95b (Cast.ev95b ((legal_ieval_const x).map k)
  ((i.reindex r).reindex s)) (j.reindex s)
section
variable {f:Fire}{q:(f.chamber z).Pt→Prop}
variable (k:Arena.Kiln q) (b:z.RawBaking (fun v=>q (f.shed z v)))
theorem tip_fits (f:Fire) (v):(n.tips.showreel v).Fits f.g:=
 ((n.tips.pile v).plant_box 980 (by decide) (fun i=>n.box_dot (v i))).fits (small95 980 (by decide) f)
set_option synthInstance.maxSize 2048 in
include k b in
theorem tip_heat (v) (u:Uniform v):q (f.shed z (n.tips.showreel v)):=
 (n.tips.pile v).heat k b (fun i=>n.pure_dot (v i)) (fun i=>n.box_dot (v i))
  (fun i j e=>by rw [Pad.grain,Pad.grain,u i j e])
variable {n} (p:n.Cast)
theorem cell_fits (f:Fire) (x r j):(p.cell x r j).Fits f.g:=
 (p.box_cell ..).fits (small95 999 (by decide) f)
include k b
theorem cell_heat (x) (u:Uniform x) (r j):q (f.shed z (p.cell x r j)):=by
 let D:=f.shed z
 have c:=cell_fits p f x
 have t:=n.tip_fits f
 apply Anneal.heat f.lo k
   (fun r j=>D (p.cell x r j))
   (fun i j=>D (n.tips.showreel (noteFilm x i j)))
 · change Legal (fun r j=>D.map' _ (c r j))
   exact legal_fun fun _ i h=>plot_fun fun I r u j=>
    (D.legal.map (((p.legal_cell.map (legal_auto x I)).app (h.reindex r)).app j)).app
      (plot_proof fun y=>c (i (r y)) (u y))
 · change Legal (fun i j=>D.map' _ (t (noteFilm x i j)))
   exact legal_fun fun _ i h=>plot_fun fun I r j a=>
    (D.legal.map (n.tips.legal_showreel.map (((legalNote95 x).map (h.reindex r)).app a))).app
      (plot_proof fun y=>t (noteFilm x (i (r y)) (j y)))
 · intro r j a
   rw [p.start x r j a,D.zero]
 · intro i j
   rw [feed_cell,D.add (c ..) (t ..)]
 · intro i u j h
   rw [p.branch_cell x i u j h]
   exact D.seg (c ..) (c ..) (by
     unfold Arena.Tracks
     rw [Scale.R.val_div,Scale.R.val_div,Scale.R.val_one,Scale.R.val_one,
       Scale.R.val_ofNat,Scale.R.val_ofNat,sub_self]
     exact f.g.tiny_zero)
 · intro i j
   refine n.tip_heat k b _ ?_
   intro a b e
   have w (v:Span z.E):noteFilm x i j v=x v i j:=
     opack_apply (f:=fun a=>x a i j) (legal_fun fun K _ k=>
       Cast.ev95b (Cast.ev95b ((legal_ieval_const x).map k) (legal_auto i K)) (legal_auto j K)) v
   rw [w,w,u a b e]
theorem reel_heat (v) (u:Uniform v):q (f.shed z (p.inkpad.showreel v)):=by
 rw [result,(f.shed z).add (cell_fits p ..) (n.tip_fits ..)]
 refine k.add (cell_heat k b p _ ?_ _ _) (n.tip_heat k b _ ?_)
 · intro i j e;rw [Cast.fst95,Cast.fst95,u i j e]
 · intro i j e;rw [Cast.snd95,Cast.snd95,u i j e]
end
def plate {n:Needle z} (p:n.Cast):Plate z where
 horn:=p.horn
 act:=rfl
 wiped:=p.silent
 pad:=p.inkpad
 box:=p.inkpad_box
 dab:=p.dab
 heat _ _ k b:=reel_heat k b p
end Needle
variable [z.Ukulele][z.Paver][z.PaverOK]
theorem lower [z.main.C.FullStock] (r:z.CutRecord (ticket z.E)):
  Nonempty (Plate z):=by
 obtain ⟨n⟩:=needle r
 obtain ⟨p⟩:=n.cast
 exact ⟨Needle.plate p⟩
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele][z.Paver][z.PaverOK]
variable {E:EC.Env}
namespace Relay
variable [s:Smelt z]
open Hearth
open Glaze Archive.HaloLights Harp
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open NumberField
private lemma act95 (E:EC.Env):Val (crJ E) (Actor E) (fun t=>t.1.2.Actor t.2):=(im (crJ E) (Actor E)).val
private lemma fac95 (E:EC.Env):Val (crJ E) (Facade E) (fun t=>Arch t.2.K):=(im (crJ E) (Facade E)).val
private lemma hue95 (E:EC.Env):Val (crJ E) (Glaze.Hue E) (fun t=>InfinitePlace t.2.K):=(im (crJ E) (Glaze.Hue E)).val
private lemma rule95 (E:EC.Env):Val (crJ E) (Glaze.Rule E)
 (fun t=>InfinitePlace t.2.K→t.1.2.Actor t.2→t.1.2.Actor t.2):=(im (crJ E) (Glaze.Rule E)).val
set_option maxRecDepth 5800 in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
private theorem beam95 (z:Archive) (F:Glaze.Rule z.E):
 beam z F=z.scrKey (castKey F):=by
 let R:=ad (ad (ad (ad (crJ z.E) z.Spect ⟨_,constV⟩)
  (extraCopies z.E) ⟨_,constV⟩) scratchCopies ⟨_,constV⟩) radixCopies ⟨_,constV⟩
 let T:=ad R F ⟨_,prev (prev (prev (prev (rule95 z.E))))⟩
 obtain ⟨j,X,h⟩:=T.ok
 have hj:=h.1.1.1.1.1.2
 have a:=(act95 z.E).get h.1.1.1.1.1
 have v:=(hue95 z.E).get h.1.1.1.1.1
 have l:=(fac95 z.E).get h.1.1.1.1.1
 have sc:=rep_hfin h.1.1.2
 have ex:=rep_hfin h.1.1.1.2
 have d:=rep_hfin h.1.2
 have sp:=h.1.1.1.1.2
 have pp:=rep_prod (rep_prod l (rep_prod ex sc)) d
 have ac:=rep_prod a (rep_std j Unit)
 have ln:=rep_prod sp (rep_prod ac pp)
 have coord:=rep_prod ln l
 have out:=rep_prod (rep_prod v a) sc
 have key:Rep j (beam z F) _:=rep_read _ _ _ _ _ _ _ (T.sound h)
 apply arr_ext
 intro i
 have f:=castKey F
 have m:Legal (fun i:z.main.coords=>ipair (castKey F (ipair (isnd i) (ifst (ifst (isnd (ifst i))))))
    (isnd (isnd (ifst (isnd (isnd (ifst i))))))):=by
  refine legal_fun fun _ _ p=>?_
  have t:=legal_isnd.map (legal_ifst.map p)
  exact (legal_ipair.map ((legal_ieval_const (castKey F)).map
    ((legal_ipair.map (legal_isnd.map p)).app (legal_ifst.map (legal_ifst.map t))))).app
    (legal_isnd.map (legal_isnd.map (legal_ifst.map (legal_isnd.map t))))
 unfold Archive.scrKey
 rw [opack_apply m,key95,peel95,ifst_ipair,isnd_ipair]
 obtain ⟨u,M,q⟩:=coord.exists_rep i
 have L:=l.reidx u
 have A:=a.reidx u
 have V:=v.reidx u
 have y:=rep_isnd (ln.reidx u) L q
 have ix:=rep_ifst (ln.reidx u) L q
 have rest:=rep_isnd (sp.reidx u) ((rep_prod ac pp).reidx u) ix
 have act:=rep_ifst A (rep_std _ Unit) (rep_ifst (ac.reidx u) (pp.reidx u) rest)
 have right:=rep_isnd (ac.reidx u) (pp.reidx u) rest
 have b:=rep_prod (ex.reidx u) (sc.reidx u)
 have c:=rep_ifst (rep_prod L b) (d.reidx u) right
 have last:=rep_isnd (ex.reidx u) (sc.reidx u) (rep_isnd L b c)
 have f:Rep u.stage (mount (isnd i)) _:=rep_read _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hj.reidx u)) y)
 have val:=rep_ieval A A (rep_ieval V (rep_arr A A) (h.2.reidx u) f) act
 exact (rep_ieval (coord.reidx u) (out.reidx u) (key.reidx u) q).unique
   (rep_ipair (rep_prod V A) (sc.reidx u) (rep_ipair V A f val) last)
private theorem glowVisor95:gS.Mod visor.val:=
 B35.resMod (QS_strictMono.monotone (by decide:1000000≤1260000)) (VF.N36.mq (by decide:999≤1000000))
def returnTrip (z:Archive):z.Z.Drop z.High where
 map x:=z.walk (z.Zdrop x)
 legal:=by
  change Legal (fun x hx=>z.walk (z.Zdrop.map' x hx))
  exact legal_fun fun _ _ h=>plot_fun fun _ r _ k=>
   z.walk.legal_to.map ((z.Zdrop.legal.map (h.reindex r)).app k)
 le:=z.Zdrop.le
 pair a b:=by rw [z.walk.pair];exact z.Zdrop.pair a b
 const t:=by rw [z.Zdrop.const t,z.walk.embeds.const]
 add a b:=by rw [z.Zdrop.add a b,z.walk.embeds.add]
 sup a b:=by rw [z.Zdrop.sup a b,z.walk.embeds.sup]
 inf a b:=by rw [z.Zdrop.inf a b,z.walk.embeds.inf]
 smul a t:=by rw [z.Zdrop.smul a t,z.walk.embeds.smul]
def lacquer:z.Lacquer where
 satellite:=remote s (stamp z.E)
 gala:=returnTrip z
 stats_seed:=⟨z.box_seed.fits (by rw [Scale.R.val_add];exact glowVisor95.add glowVisor95),(gobo z.seedCast).walk⟩
 satFits _:=remote_fit ..
 sat_cost ok:=remote_cost _ _ ok
 sat_d sg:=remote_d _ sg
 sat_tail sg:=remote_tail _ sg
 sat_leak {f} ok:=by
  refine f.total_uses _ _ (proxy z.E) fun r t h=>?_
  refine (proxy_frost r t (ok.cap h)).mono ?_
  rintro a ⟨F,flash,spots⟩
  unfold returnTrip
  dsimp only
  rw [peel_drop ok h flash]
  refine dark z a F spots ?_
  rw [beam95]
  exact (peel_gobo f F).projected
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA
open Igneous Square
variable {E:EC.Env}
open NSA.Pin21 hiding ad ask im
open NSA.Pin25
def steer (σ:HPerm (Cell E)):HPerm (Actor E):=
 pprod 1 σ
lemma steer_one:steer (E:=E) 1=1:=by
 exact (ask (crJ E) _).use fun _=>by ext<;>rfl
set_option maxHeartbeats 255000 in
lemma steer_mul (σ τ:HPerm (Cell E)):
  steer (σ*τ)= steer σ*steer τ:=by
 apply HEquiv.ext
 intro p
 rw [←ipair_eta p]
 simp only [steer,HPerm.mul_apply,pprod_pair,HPerm.one_apply]
private theorem cell95 (E:EC.Env):Val (crJ E) (Cell E) (fun t=>t.1.2.Cell t.2):=(im (crJ E) (Cell E)).val
private theorem mov95:Val crR Move (fun t=>t.2.Move):=(im crR Move).val
private theorem til95:Val crR Tile (fun t=>t.2.Tile):=(im crR Tile).val
set_option maxHeartbeats 255000 in
private theorem move95 (m:Move) (b:Tile) (x:Cell E):
  moveActor E m (ipair b x)=ipair (moveTile m b) (moveCell E m b x):=by
 exact (ask (ad (ad (ad (crJ E) m ⟨_,prev mov95⟩) b ⟨_,prev (prev til95)⟩) x ⟨_,prev (prev (cell95 E))⟩) _).use fun _=>rfl
set_option maxHeartbeats 255000 in
lemma steer_move (σ:HPerm (Cell E)) (m:Move) (h:∀ b,Commute σ (moveCell E m b)):
  Commute (steer σ) (moveActor E m):=by
 show _*_=_*_
 apply HEquiv.ext
 intro p
 obtain ⟨b,x,rfl⟩: ∃b x,p=ipair b x:=⟨_,_,(ipair_eta p).symm⟩
 have he:σ (moveCell E m b x)=moveCell E m b (σ x):=by
  rw [←HPerm.mul_apply,←HPerm.mul_apply,(h b).eq]
 simp only [steer,HPerm.mul_apply,pprod_pair,HPerm.one_apply,move95,he]
def spiral (a:Duet) (f:CoupleAut E):=steer (spin a f)
lemma spiral_add (a:Duet) (f g:CoupleAut E):
  spiral a (f+g)= spiral a f*spiral a g:=by
 rw [spiral,spin_add,steer_mul];rfl
lemma spiral_move (a:Duet) (f:CoupleAut E) (m:Move):
  Commute (spiral a f) (moveActor E m):=
 steer_move _ m (spin_move _ _ m)
set_option maxHeartbeats 255000 in
def ice (i:Iris E):Tone E:=by
 refine (im (ad (ad start (job E)) i) _).pick ?_
 rintro ⟨⟨_,J⟩,i⟩
 exact Forecast.strain J i
set_option maxHeartbeats 255000 in
lemma ice_apply (i:Iris E) (x):ice i x= frob i x:=by
 exact (ask (ad (ad (ad start (job E)) i) x) _).use fun _=>rfl
def rivet (E:EC.Env) (a:Duet) (k:(fixed Int)):HPerm (Actor E):=
 spiral a (inclineBy (EC.zscale k))
def latch (a:Duet) (k:(fixed Int)) (i:Iris E):HPerm (Actor E):=
 spiral a (inclineBy (EC.gridComp (EC.zscale k) (EC.gridEnd (ice i))))
def chase (a:Duet) (i:Iris E):HPerm (Actor E):=
 spiral a (plain (-ice i))
lemma chase_slot {a b} (h:duetRow a 0=duetRow b 0) (i:Iris E):
  chase a i=chase b i:=by
 unfold chase spiral
 rw [spin_plain_eq _ _ _ h]
set_option maxHeartbeats 255000 in
lemma latch_chase (a k) (i:Iris E):
  latch a k i*chase a i=chase a i*rivet E a k:=by
 have e:EC.gridComp (EC.gridComp (EC.zscale k) (EC.gridEnd (ice i)))
   (EC.gridEnd (-ice i))=EC.zscale k:=by
  generalize ice i= f
  refine (ask (ad (ad (ad start (job E)) k) f) _).use ?_
  rintro ⟨⟨_,k⟩,f⟩
  apply AddMonoidHom.ext;intro x
  exact congrArg (fun y=>k•y) (f.apply_symm_apply x)
 unfold latch chase rivet
 rw [←spiral_add,inclineBy_plain,e,spiral_add]
lemma rivet_add (E a k j):rivet E a (k+j)=rivet E a k*rivet E a j:=by
 rw [rivet,EC.zscale_add,inclineBy_add,spiral_add];rfl
lemma rivet_zero (E a):rivet E a 0=1:=by
 rw [rivet,EC.zscale_zero,inclineBy_zero,spiral,spin_zero,steer_one]
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end
end
