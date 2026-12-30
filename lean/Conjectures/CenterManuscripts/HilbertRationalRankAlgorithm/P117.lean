import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P114
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory
namespace RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
open scoped Proof
variable [t.HasCharts] [t.Register] [t.Low]
lemma qY0 {B} (ih:S.Neutral (t.sol B)) {m:Move D.K t.Cut}
  (hm:t.Small m.X) :
  S.Neutral (t.sol (m :: B)):=by
 obtain ⟨f,hf⟩:=D.exists_clears m.v m.nonneg
 have hle:t.bridge B m f<=t.sol (m :: B) :=
  λw=>sup_le (t.sol_cons' hm B w)
   (t.sol_shift' m B hf.good hf.scalar hf.divAt (t.wc_bridge hf w))
 have k:=t.dist_bridge_of (t.module_sol' B) hf hle _ _ (t.sol_growth' B)
  (t.sec_growth' B hm) ((t.deg_cons_top' hm.adm B) ▸ t.sol_growth' (m :: B))
 intro w
 apply (S.neutral w).isClosed_neutral.mem_of_tendsto
  ((t.prefixClosed_sol' (m :: B)).tendsto_comap k w)
 filter_upwards [eventually_ge_atTop w] with u hu
 exact (S.neutral w).comap (S.neutral u) (S.send_integral Op.good_one (D.wc_one hu))
  ((S.neutral u).sup ((S.neutral u).inf (ih u) (t.neutral_sat m.X u))
   ((S.neutral _).map (S.neutral u) (S.send_integral hf.good (t.wc_bridge hf u)) (ih _)))
set_option maxHeartbeats 480000 in
lemma neutral_sol' (B):S.Neutral (t.sol B):=by
  induction B with
  | nil=>rw [sol_nil'];exact λw=>(S.neutral w).top
  | cons m B ih =>
    by_cases h:t.Adm m.X
    · obtain ⟨x,hx,lx,-⟩:=t.read_seq h
      intro w
      have l:Tendsto (λn=>t.sol ({m with X:=x n} :: B) w)
          atTop (𝓝 (t.sol (m :: B) w)):=by
        refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (λ _=>dist_nonneg)
          (λn=>((t.near_self B).cons m (hx n).adm h).sol w) ?_)
        simpa using ((lx.dist (tendsto_const_nhds (x:=m.X))).const_mul m.cost).add_const 0
      exact (S.neutral w).isClosed_neutral.mem_of_tendsto l
        (Eventually.of_forall λn=>t.qY0 (m:={m with X:=x n}) ih (hx n) w)
    · let b:=t.cheap_bot'.small
      have e (v):t.red v m.X=t.red v ⊥ := by
        rw [red,ite_eq_right h]
        exact Sub.eq_of_rank bot_le (by rw [rank_red v b.adm,Sub.rank_bot,Obj.Cut.len_bot])
      have k (v):t.lat (m :: B) v=t.lat ({m with X:=⊥} :: B) v:=by
        classical
        simp only [lat_cons,e]
      rw [le_antisymm (t.zAH λv=>(k v).le)
        (t.zAH λv=>(k v).ge)]
      exact t.qY0 (m:={m with X:=⊥}) ih b
namespace Proof
scoped instance solutions:t.Solutions where
 sol_nil:=t.sol_nil'
 deg_sol B w:=t.neutral_sol' B w
 module_sol:=t.module_sol'
 prefixClosed_sol:=t.prefixClosed_sol'
 sol_act:=t.sol_act'
 sol_gate:=t.sol_gate'
 comap_sol_block:=t.comap_sol_block'
 sol_anti:=t.sol_anti'
 sol_cons:=t.sol_cons'
 sol_shift:=t.sol_shift'
end Proof
end Tape
namespace Wear
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Pas Polynomial
variable {J:ℕ}
section Pascal
variable {R:Type} [CommRing R]
def shift (a:R):Matrix (Fin J) (Fin J) R :=
 Matrix.of λi j=>a^(i.val-j.val)*i.val.choose j.val
private lemma form (i:Fin J) (x y:R) :
  (x+y)^i.val = ∑ j:Fin J,x^j.val*shift y i j:=by
 simp only [add_pow,shift,Matrix.of_apply, <-mul_assoc]
 rw [Fin.sum_univ_eq_sum_range
  (λj=>x^j*y^(i.val-j)*(i.val.choose j:R))]
 refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
 intro j _ h
 rw [Finset.mem_range,not_lt] at h
 simp [Nat.choose_eq_zero_of_lt (show i.val<j from h)]
private lemma form' (i:Fin J) (x:R[X]) (y:R) :
  (x+C y)^i.val = ∑ j:Fin J,x^j.val*C (shift y i j):=by
 rw [form];simp [shift]
private lemma band (z:R) (i j:Fin J) :
   (shift (J:=J) (-1:R)*Matrix.diagonal (λi:Fin J=>z^i.val)*shift (J:=J) (1:R)) i j =
    z^j.val*shift (z-1) i j:=by
 have e:((X+C 1)*C z+C (-1))^i.val=(X*C z+C (z-1))^i.val:=by
   congr 1
   simp
   ring
 rw [form',form'] at e
 simp only [mul_pow, <- map_pow] at e
 have h:=congrArg (λp=>p.coeff j.val) e
 simp only [finsetSum_coeff,coeff_mul_C,coeff_X_add_C_pow,coeff_X_pow,
   Fin.val_inj] at h
 rw [Matrix.mul_apply]
 simp only [Matrix.mul_diagonal]
 convert h using 1
 · apply Finset.sum_congr rfl
   intro k _
   simp only [shift,Matrix.of_apply]
   ring
 · simp
private lemma shift_zero:shift (J:=J) (0:R)=1:=by
 ext i j
 rcases lt_trichotomy i j with h|h|h
 · simp [shift,Nat.choose_eq_zero_of_lt h,h.ne]
 · subst i;simp [shift]
 · simp [shift,zero_pow (Nat.sub_pos_of_lt h).ne',h.ne']
private lemma zxW :
  shift (J:=J) (-1:R)*shift 1=1:=by
 ext i j
 simpa [shift_zero] using band (1:R) i j
end Pascal
variable {L:Type} (p:Pas.Port L (Fin J))
def E:Matrix L L ℤ:=p.infM (shift 1)
def F:Matrix L L ℤ:=p.infM (shift (-1))
lemma undo [Fintype L] [DecidableEq L]:F p*E p=1:=by
 rw [F,E,←p.infM_mul,zxW]
 exact p.vary_one
lemma inverse [Fintype L] [DecidableEq L]:E p*F p=1 :=
 mul_eq_one_comm.mpr (undo p)
lemma lower (i j:L) (h:E p i j≠0):(p.get j).val<=(p.get i).val:=by
 contrapose! h
 simp [E,Port.infM,Port.vary,shift,Nat.choose_eq_zero_of_lt h]
variable {R:Type} [CommRing R]
private lemma qmz (a:ℤ) :
  (p.infM (shift a)).map (Int.castRingHom R)=p.infM (shift (a:R)):=by
 ext
 simp only [Port.infM,Port.vary,shift,Matrix.map_apply,Matrix.of_apply]
 split <;> simp
variable [Fintype L] [DecidableEq L]
omit [Fintype L] in
private lemma diag (z:R) :
  Matrix.diagonal (λi=>z^(p.get i).val) =
  p.infM (Matrix.diagonal (λi=>z^i.val)) :=
 (p.vary_diagonal (λ _ i=>z^i.val)).symm
lemma za2 (I:Ideal R) (z:R) (hz:z-1∈I) (i j:L) :
   ((F p).map (Int.castRingHom R)*Matrix.diagonal (λi=>z^(p.get i).val) *
    (E p).map (Int.castRingHom R)) i j∈I^((p.get i).val - (p.get j).val):=by
 rw [F,E,qmz,qmz,Int.cast_neg,Int.cast_one,diag p,
   <- p.infM_mul,← p.infM_mul]
 simp only [Port.infM,Port.vary,Matrix.of_apply]
 split
 · rw [band]
   exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hz _))
 · exact Ideal.zero_mem _
lemma za4 (l r:L->Bool) (d:ℕ)
   (h:∀ i j,l i -> r j->d<=(p.get i).val - (p.get j).val) :
   UniversalOrder (Matrix.diagonal (λi=>if l i then (1:ℤ) else 0)*F p)
     (E p*Matrix.diagonal (λi=>if r i then (1:ℤ) else 0))
     (λ _=>()) (λi=>(p.get i).val) d:=by
 unfold UniversalOrder
 rw [show Fintype.ofFinite L = ‹Fintype L› from Subsingleton.elim ..]
 rw [show (λa b:L=>Classical.propDecidable (a=b)) = ‹DecidableEq L› from Subsingleton.elim ..]
 intro S inst I ξ hξ i j
 simp only [Matrix.map_mul,zpow_natCast,Units.val_pow_eq_pow_val,
   Matrix.diagonal_map (map_zero (Int.castRingHom S))]
 rw [←mul_assoc,Matrix.mul_diagonal,mul_assoc,mul_assoc,Matrix.diagonal_mul]
 by_cases a:l i=true
 · by_cases b:r j=true
   · rw [ite_eq_left a,ite_eq_left b,map_one,one_mul,mul_one,←mul_assoc]
     exact Ideal.pow_le_pow_right (h i j a b) (za2 p I _ (hξ ()) i j)
   rw [ite_eq_right b,map_zero,mul_zero];exact Ideal.zero_mem _
 rw [ite_eq_right a,map_zero,zero_mul,zero_mul];exact Ideal.zero_mem _
lemma twist {K:Type} [Field K] (z:K) :
  Matrix.diagonal (λi=>z^((p.get i).val:ℤ)) *
   (E p).map (Int.castRingHom K)=p.infM (Gauge.rows z J 0):=by
 simp only [zpow_natCast]
 rw [E,qmz,Int.cast_one,diag p, <-p.infM_mul]
 congr 1
 ext
 simp [shift,Gauge.rows]
end RFS.Wear
namespace RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square NumberField Module
variable {L:Type}
abbrev Fork (K L:Type) [Field K] [NumberField K]:=Gal(K/ℚ)->Matrix L L K
def qaR (a:Fork K L) (d:ℕ) :=
 0<d /\ ∀ σ,Integral ((d:K)•a σ)
variable [Fintype L]
lemma qy6 (a:Fork K L):∃ d,qaR a d:=by
 obtain ⟨t,tn,h⟩:=exists_recast (λi:(Gal(K/ℚ))×L×L=>a i.1 i.2.1 i.2.2)
 let d:=Ideal.absNorm (Ideal.span {t})
 obtain ⟨v,hv⟩:t ∣ (d:𝓞 K):=Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
 refine ⟨d,Nat.pos_of_ne_zero ?_, ?_⟩
 · exact mt (Ideal.absNorm_eq_zero_iff.trans Ideal.span_singleton_eq_bot).mp tn
 intro σ i j
 convert (show IsIntegral ℤ ((v*recast t (a σ i j):𝓞 K):K) from
  (v*recast t (a σ i j)).property) using 1
 have hd:(d:K)=(t:K)*v:=by exact_mod_cast hv
 change (d:K)*a σ i j=(v:K)*(recast t (a σ i j):K)
 rw [show (recast t (a σ i j):K)=(t:K)*a σ i j from h (σ,i,j),hd]
 ring
def twist (a:Fork K L) (d:ℕ) (σ:(Gal(K/ℚ))) (p:Rod K L×Rod K L):Rod K L :=
 d•p.2 - Track.act ((d:K)•a σ) p.1
variable {a:Fork K L} {d:ℕ}
lemma zKK (hd:qaR a d) (σ:(Gal(K/ℚ))) (p) (i) :
  (twist a d σ p i:K)=d*maskMap a p σ i:=by
 change ((d•p.2 i - _:𝓞 K):K) =
  d*((p.2 i:K) - (a σ).mulVec (λj=>p.1 j) i)
 have act:=congrFun (Track.coe_act (hd.2 σ) p.1) i
 rw [Matrix.smul_mulVec] at act
 rw [mul_sub,nsmul_eq_mul]
 exact congrArg (λt:K=>(d:K)*(p.2 i:K) - t) act
variable {s:Stamp} {n:ℕ} {f:α->Rod K L×Rod K L}
lemma zKO [PrismAPI] [IsGalois ℚ K]
  (hd:qaR a d) (x:Desk P α) :
  (dyeMask P n s a).check x f ↔
   ∀ σ i,x.Tagged (entry n s σ) (λt=>twist a d σ (f t) i):=by
 refine forall_congr' λσ=>forall_congr' λi => ?_
 apply (hue P n s σ).pass_iff (d:=(d:𝓞 K))
 exact ⟨Nat.cast_ne_zero.mpr hd.1.ne',λ _=>zKK hd _ _ _⟩
def flare (k:Kit K) (a:Fork K L) (d:ℕ) (g u v:ℝ) :=
 max (u + ⨆ σ,rowHt ((d:K)•a σ)) (v+log d)+2*k.surcharge+g+10
variable {k:Kit K} {g u v:ℝ}
end OAI.NumberTheory.RankCircuits.Frost
end
namespace OAI.NumberTheory.RFS
open scoped Tape.Proof
lemma zGb:TapeTheory where
 exists_valid S:=by
  obtain ⟨P,hP⟩:=S.exists_charts
  obtain ⟨t,rfl,hreg,hlow,hcolor⟩:=P.pad
  have h:t.HasCharts:=⟨hP⟩
  exact ⟨t,{
   toRegister:=hreg
   toSaturation:=inferInstance
   toGeneration:=inferInstance
   toDigits:=inferInstance
   toVertical:=inferInstance
   toSolutions:=inferInstance
   toProfiles:=inferInstance
   toHN:=inferInstance
   toColors:=hcolor
  }⟩
end OAI.NumberTheory.RFS
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.fixed-> ND
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
open ScaleSeq
variable[Regime z]{m:Mill z}
namespace Job
lemma zIC (n:(ND ℕ)) (h:(n:(ND ℝ))<=Cloud 2):n<=tinyHorizon:=by
 have c:Cloud 1<=(horizonN:(ND ℝ)):=by
  change _<=horizonH;(exact Much.scale_le (Cloud_growth 2).right.right horizon_inf.left)
 have d:((idx:(ND ℝ))+1)*Slack 2<=Slack 1:=by
  have u:=X5 (Q_Slack_gap 2)
  have v:=(X5 (Q_gap (show 0<509999999 by decide))).change u
  have t:=(X5 (logQ_large 0).2.2).change v
  have i:=(X5 idx_growth.2.2).change t
  exact ((Slack_gap (show 1<2 by decide)).lt_of_mod
    (Grow.mulOne (i.add (Q6 _)) (J6 _)) (C8 1).le).le
 apply le_tinyHorizon
 unfold Cloud at c h
 (revert c d h;refine (Pin21.ask (ad (ad (ad (ad (ad start (Slack 1)) horizonN) idx) (Slack 2)) n) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap3⟩,cap4⟩,n⟩ h c d)
 apply (deB (α:=ℝ)).mp
 rw[Nat.cast_pow]
 change (n:ℝ)<=Real.exp cap4 at h
 apply (pow_le_pow_left₀ (by positivity) h _).trans
 rw[← Real.exp_nat_mul]
 push_cast
 exact(Real.exp_le_exp.mpr d).trans c
end EllipticRank.Flux.Job
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Jets
section
open RankCircuits.NSA.Pin21 RankCircuits
section
open EC NSA Pas Growth Op Real
namespace Clears
variable {S:Obj.{0}}{K:Type} [Field K] [HIdx S] {n:(ND ℕ)}
 {X Y:Op S K Gate} {a b:ℝ}
lemma mono(h:Clears n a X)(hle:a<=b):Clears n b X:=by
 obtain ⟨x,hx,c,d,e,f⟩:=h
 exact⟨x,hx,c,d.trans hle,e,f.trans hle⟩
lemma rat(h:Clears n a X):X.Rat n:=by
 obtain ⟨x,hx,c,-,e,-⟩:=h
 exact⟨x,hx,c,e⟩
variable[NumberField K]
lemma free(h:X.Good n)(hz:X.cost n=0):Clears n 0 X:=
 ⟨1,one_ne_zero,by simpa[hz]⟩
lemma mul [Fits S n] (h:Clears n a X) (h':Clears n b Y):
  Clears n (a+b) (X*Y):=by
 obtain ⟨x,hx,c,d,e,f⟩:=h
 obtain ⟨y,hy,i,j,k,l⟩:=h'
 refine ⟨x*y,mul_ne_zero hx hy,?_⟩
 dsimp only
 rw[scalar_mul,(scalar_commute y X).mul_mul_mul_comm]
 exact ⟨c.mul i,(c.cost_mul_le i).trans (CZ d j),
  e.mul k,(e.cost_mul_le k).trans (CZ f l)⟩
end Clears
variable{K:Amb}
lemma Tag.mono{ι:Type*}{B:Matrix ι ι K}{a b}(h:Tag B a)(hle:a<=b):
  Tag B b:=by
 obtain ⟨f,x,y,z,t⟩:=h
 exact⟨f,x,y,z.trans hle,t⟩
variable[NumberField K]
open RankCircuits.Divisor in
private lemma batch{f:World->ℝ}(hf:∀ w,0<=f w)
   (s:Finset K) (h:∀ w x,x∈s->w.v x<=exp (f w)):
   ∃ D:RankCircuits.Divisor K,0<=D/\(∀ w,D (place K w)<=f w) /\ ∀ x∈s,D.Cost x:=by
 classical
 induction s using Finset.induction with
 | empty=>exact ⟨0,AY,hf,by simp⟩
 | @insert x s _ ih=>
   obtain ⟨D,hD,hfD,hs⟩:=ih λ w y hy=>h w y (Finset.mem_insert_of_mem hy)
   refine ⟨prin x⊔D,le_sup_of_le_right hD,λ w=>deG ?_ (hfD w), ?_⟩
   · by_cases hx:x=0
     · rw[hx,prin_zero];exact hf w
     rw[prin_apply,log_le_iff_le_exp ((place K w).abs.pos hx),place_abs]
     exact h _ _ (Finset.mem_insert_self ..)
   intro y hy
   rcases Finset.mem_insert.mp hy with rfl|hy
   · exact (cost_prin y).mono le_sup_left
   ·exact(hs y hy).mono le_sup_right
open RankCircuits.Divisor in
private lemma qnL{ι:Type*} [Fintype ι] {B:Matrix ι ι K} {a:ℝ}
  (h:Tag B a):
  0<=a /\ ∃ x:K,x≠0/\(arch (a+adelicCost K)).Cost x ∧
   ∀ i j,(arch (a+adelicCost K)).Cost (x*B i j):=by
 classical
 let s:=Finset.univ.image (λ p:ι×ι=>B p.1 p.2)
 obtain ⟨f,hf,hf0,ha,hB⟩:=h
 have hs:∀ w x,x∈s->w.v x<=exp (f w):=by
  intro w x hx
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hx
  exact hB ..
 obtain ⟨D,hD,kD,cD⟩:=batch hf0 s hs
 have hd:D.deg<=a:=by
  rw[deg_def, <- asum_spec K D.val D.cofinite]
  exact (asum_mono (.place D.cofinite) hf kD).trans ha
 let:=RankCircuits.placeAPI
 obtain ⟨x,hx,hc⟩:=(arch (a+adelicCost K) - D).small
  (by rw[deg_sub,deg_arch];linarith only [hd])
 refine ⟨(asum_nonneg hf hf0).trans ha,x,hx,hc.mono (dcj _ hD),λ i j=> ?_⟩
 simpa using hc.mul (cD (B i j) (Finset.mem_image.mpr ⟨(i,j),dcK _,rfl⟩))
variable{S A:Obj.{0}}
omit [NumberField K] in
def D7(M:HMatrix A A K) (x:(ND ℝ)):Prop:=(by refine Pin21.pred (adB1 (adB1 (adB1 start A) M) x) ?_;exact(λ ρ=>Tag ρ.1.2 ρ.2))
variable{n:(ND ℕ)}[HIdx S]
omit [NumberField K] in
private lemma zQA{S A:Type}(p:Port S A)(M:Matrix A A K)(x:ℝ)(h:Tag M x):
  Tag (p.infM M) x:=by
 obtain ⟨f,hf,a,b,c⟩:=h
 refine ⟨f,hf,a,b,λ w i j=> ?_⟩
 rw[Port.infM,Port.vary,Matrix.of_apply]
 split
 · exact c ..
 ·simp[exp_nonneg]
omit [NumberField K] [HIdx S] in
set_option maxHeartbeats 420000 in
lemma D7.inflate{M:HMatrix A A K}{x}(h:D7 M x)(p:HP S A):
  D7 (hpInflate p M) x:=by
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start A) M) x) S) p) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,M⟩,x⟩,S⟩,p⟩ h)
 exact zQA p M x h
open RankCircuits.Divisor in
set_option maxHeartbeats 450000 in
lemma D7.Xw [Fits S n] {M:HMatrix S S K} {a c}
   (h:D7 M a) (hc:HasSt (a/n) c):
   Clears n c (ofMatrix M):=by
 let t:=a+std (adelicCost K)
 have ht:HasSt (t/n) c:=by
   unfold t
   rw[add_div]
   simpa using hc.add (st_std_div (Fits.large S (n:=n)) (adelicCost K))
 have H:0<=a /\ ∃ x:Hy K,(by refine Pin21.pred (adB1 start x) ?_;exact λ ρ=>ρ.2≠(0:K))/\hIntegral x/\archBdd x t ∧
     ∀ i j,hIntegral (x*M i j)/\archBdd (x*M i j) t:=by
   unfold t
   have hs:=(inferInstance:HFinite S).out
   (revert hs;revert h;refine (askSt (adB1 (adB1 (adB1 start S) M) a) _).use ?_;rintro ⟨⟨⟨_,S⟩,M⟩,a⟩ h hs)
   letI:=hs
   letI:=Fintype.ofFinite S
   obtain ⟨z,x,hx,y,k⟩:=qnL h
   rw[cost_arch] at y
   exact ⟨z,x,hx,y.1,y.2,λ i j=>cost_arch.mp (k i j)⟩
 obtain ⟨ha,x,hx,hi,hb,hm⟩:=H
 have hx:x≠(0:Hy K):=by
   intro e
   subst x
   rw[RFS.Arch.wP False]
   revert hx
   refine (askSt start _).use ?_
   intro t q
   exact q rfl
 have c0:0<=c:=(HasSt.zero.le hc).mpr (.of_le (HK ha (cast_nonneg _)))
 have hs:=(bdd_scalar hb).good (S:=S) (G:=Gate) (pure_scalar _).supp
   (integral_scalar hi) ht c0
 refine ⟨x,hx,hs.1,hs.2,Bdd.good ?_
   ((pure_scalar x).mul (pure_ofMatrix M)).supp ?_ ht c0⟩
 · apply bdd_iff.mpr
   intro i j g
   rw[coeff_scalar_mul,coeff_ofMatrix]
   split
   · exact (hm i j).2
   rw[mul_zero]
   (refine (askSt (adB1 start a) _).use ?_;rintro ⟨_,a⟩);simp [exp_nonneg]
 · apply integral_iff.mpr
   intro i j g
   rw[coeff_scalar_mul,coeff_ofMatrix]
   split
   · exact (hm i j).1
   rw[mul_zero];(refine(askSt start _).use ?_;rintro _);exact isIntegral_zero
variable[Fits S n]{M:HMatrix A A K}
lemma D7.clears{c:ℝ}(h:D7 M (n*std c))(p:HP S A):
  Clears n c (Op.inflate p (ofMatrix M)):=by
 rw[inflate_ofMatrix]
 refine (h.inflate p).Xw ?_
 rw[WU,mul_div_cancel_right₀ _ (cast_pos (Fits.large S)).ne']
 exact .of_std _
lemma D7.rat{a}(h:D7 M a)(ha:(Grow 2 a ((n:(ND ℝ)))))(p:HP S A):
  (Op.inflate p (ofMatrix M):Op S K Gate).Rat n:=by
 rw[inflate_ofMatrix]
 exact ((h.inflate p).Xw (has_sts (by
  rw[JJ]
  have x:=ha.mul (Q6 (n:ND ℝ)⁻¹)
  rw[mul_inv_cancel₀ (cast_pos (Fits.large S (n:=n))).ne'] at x
  exact x))).rat
end
section
open NSA Pas Growth
variable(D:Script){A:Obj.{0}}[HIdx A]
def mount(p:HP D.S A):HMatrix A A D.K →+* D.R:=
 (Op.inflateHom p).comp Op.ofMatrixHom
variable {D}{p:HP D.S A}{X:HMatrix A A D.K}
 {q:Nat.Primes} {v:FinEmb D.K q}
lemma I6:mount D p X=Op.inflate p (Op.ofMatrix X):=rfl
lemma IG{i j g}(h:(mount D p X).coeff i j g≠0):
  (mount D p X).coeff i j g=X (p i) (p j):=by
 rw[I6,Op.coeff_inflate,Op.coeff_ofMatrix] at h ⊢
 split_ifs <;> simp_all
lemma c9:(mount D p X).Pure:=by
 simp[I6,Op.pure_ofMatrix]
lemma Yh (h:(by refine Pin21.pred (adB1 (adB1 start A) X) ?_;exact (λ ρ=>LocalMat v ρ.2))):
   (mount D p X).Local v:=by
 refine ⟨c9.supp,Op.integralAt_iff.mpr (λ i j g=> ?_)⟩
 by_cases hz:(mount D p X).coeff i j g=0
 · rw[hz];(refine (askSt start _).use ?_;rintro _);simp
 rw[IG hz]
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start A) X) D.S) p) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,A⟩,X⟩,U⟩,p⟩,i⟩,j⟩ h)
 exact h ..
lemma qXI(g:Gate):Commute (mount D p X) (Op.gate g):=c9.commute g
lemma zAx{ι κ R:Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Ring R] (X:Matrix κ κ R):
  Port.snd.infM X=separate (λ _:ι=>X):=by
 ext ⟨i,x⟩ ⟨j,y⟩
 simp[Port.infM,Port.vary,Port.snd,Port.Fiber,separate_apply]
section
variable{S:Obj.{0}}[HIdx S]{K:Type}[Field K]{v:FinEmb K q}
lemma XT(g:Gate):IsUnit (Op.gate g:Op S K Gate) ∧
  Ring.inverse (Op.gate g:Op S K Gate)=Op.gate g⁻¹:=by
 rw[← Op.LF,Op.qKq, <- Op.LF]
 exact⟨Op.zK3 _,by (refine(askSt (adB1 (adB1 start S) (idxDec (I:=S))) _).use ?_;rintro⟨⟨_,S⟩,cap1⟩;letI:=cap1);rfl⟩
def o5(v:FinEmb K q)(X:Op S K Gate):Prop:=IsUnit X/\At v X
lemma o5.mul{X Y:Op S K Gate}(h:o5 v X)(k:o5 v Y):
  o5 v (X*Y):=
 ⟨h.1.mul k.1,h.2.1.mul k.2.1,by
  rw[Ring.inverse_mul (.inl h.1)]
  exact k.2.2.mul h.2.2⟩
lemma o5.inverse{X:Op S K Gate}(h:o5 v X):
  o5 v (Ring.inverse X):=
 ⟨h.1.ringInverse,h.2.2,by rw[Ring.inverse_inverse h.1];exact h.2.1⟩
end
private lemma zQz{S K:Type} [Field K] (v:FinEmb K q) (M:Matrix S S K)
  [f:Fintype S] [d:DecidableEq S] (h:IsUnit M/\LocalBoth v M):
  ∀ f':Fintype S, ∀ d':DecidableEq S,letI:=f';letI:=d';IsUnit M/\LocalBoth v M:=by
 intro f' d'
 cases HV f f'
 cases HV d d'
 exact h
lemma qXO (h:(by
  refine Pin21.pred (adB1 (adB1 start A) X) ?_
  exact λ ρ=>∀ f:Fintype ρ.1.2, ∀ d:DecidableEq ρ.1.2,letI:=f;letI:=d;IsUnit ρ.2/\LocalBoth v ρ.2)):
  o5 v (mount D p X):=by
 obtain ⟨Y,h₁,h₂,fx,fy⟩ :
   ∃ Y,X*Y=1/\Y*X=1/\(by refine Pin21.pred (adB1 (adB1 start A) X) ?_;exact (λ ρ=>LocalMat v ρ.2))/\(by refine Pin21.pred (adB1 (adB1 start A) Y) ?_;exact (λ ρ=>LocalMat v ρ.2)):=by
  (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start A) (idxFin (I:=A))) (idxDec (I:=A))) X) _).use ?_;rintro ⟨⟨⟨⟨_,A⟩,cap1⟩,cap2⟩,X⟩ h;letI:=cap1;letI:=cap2)
  have h:=h cap1 cap2
  exact ⟨Ring.inverse X,Ring.mul_inverse_cancel _ h.1,Ring.inverse_mul_cancel _ h.1,h.2⟩
 let r:(HMatrix A A D.K)ˣ:=⟨X,Y,h₁,h₂⟩
 refine ⟨r.isUnit.map _,Yh fx, ?_⟩
 rw[← map_inverse _ r.isUnit,Ring.inverse_unit]
 exact Yh fy
lemma Pm(D:Script)(v:FinEmb D.K q)(g:Gate):
  o5 v (Op.gate g:D.R):=by
 rw[o5,At,(XT g).2]
 exact ⟨(XT g).1,(Op.good_gate (n:=D.n) _).local v,
  (Op.good_gate (n:=D.n) _).local v⟩
namespace Workshop
open EC
variable {E:EC.Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
 (W:Workshop D s) (l:Layout u M) (S:Switch D.arena M) (i:u.Index)
lemma zjw(X):
  mount D.script W.probe X =
   mount D.script (W.both i) (hpInflate hpSnd X):=by
 rw[I6,I6, <- Op.inflate_ofMatrix, <- Op.inflate_subport,
  both,hpPair_snd]
lemma zju(X):
  Commute (mount D.script W.probe X) (W.bend l S i):=by
 rw[I6,bend]
 exact(Op.pure_ofMatrix _).qpu (W.vK i).symm _
lemma zjv(X):
  Commute (mount D.script W.probe X) (Ring.inverse (W.bend l S i)):=by
 rw[I6,bend_inv]
 exact(Op.pure_ofMatrix _).qpu (W.vK i).symm _
abbrev MD(D:ActData E u)(s:ℝ)(i:u.Index):=
 (ProdObj (Station u D.n s i) (Probe u D.n s))
def GK(P:Pt)(a:Option (Arc E D.K)):
  HMatrix (MD D s i) (MD D s i) D.K:=
 (by refine(imB1 (adB1 start D.toSpectator.2) _).pick ?_;exact(λ ρ=>Fixture.forward (Switch.Q1 S i) P a (upDy (Nat.cast ρ.2*Param.jScale u s i)) (upDy (Nat.cast ρ.2*(s*Param.L u^2)))))
lemma CA(P a):
 W.raw S i P a=mount D.script (W.both i) (GK S i P a):=rfl
lemma qI(v:FinEmb D.K q):o5 v (W.bend l S i):=
 ⟨W.bend_unit ..,(W.bend_good ..).local v,(W.WZ ..).local v⟩
variable{S i}{v:FinEmb D.K q}{P:Pt}{a:Option (Arc E D.K)}
lemma Hl(hp:(S.Q1 i).Site P)(h:(S.Q1 i).LocalPath v P a):
  o5 v (W.raw S i P a):=by
 rw[CA]
 apply qXO
 have hj:=(u.j_sized D.large W.pos i).dyadic
 (revert hj;refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,cap0⟩ hj)
 have hj':Dyad (upDy ((cap0:ℝ)*u.jScale s i)):=(upDySpec _).2.1
 exact zQz v _ ⟨hp.forward_unit a hj' _,h _ hj' _⟩
lemma zGB(hp:(S.Q1 i).Site P)(h:(S.Q1 i).LocalPath v P a):
  o5 v (W.term l S i P a):=
 ((W.qI l S i v).inverse.mul (W.Hl hp h)).mul (W.qI ..)
lemma zqG(σ)(P:u.Index->Pt)(a:u.Index->Option (Arc E D.K))
   (hp:∀ i,(S.Q1 i).Site (P i)) (h:∀ i,(S.Q1 i).LocalPath v (P i) (a i)):
   At v (W.ride l S σ P a):=by
 suffices o5 v (W.ride l S σ P a) from this.2
 unfold ride
 induction wheel u with
 | nil=>simpa using Pm D.script v ((perm D l σ)⁻¹)
 | cons i _ ih=>
   rw[List.map_cons,List.prod_cons,AK]
   exact(W.zGB l (hp i) (h i)).mul ih
lemma Iw(σ)(P:u.Index->Pt)(hp:∀ i,(S.Q1 i).Site (P i))
  (v:FinEmb D.K D.arena.p):
  At v (W.ride l S σ P (λ _=>none)):=
 W.zqG l σ P _ hp (λ i=>(hp i).local_none D.arena.need v)
end Workshop
end
open EC NSA Pas
section
open Growth Classical
lemma qXL{D:Script}{A:Obj.{0}} [HIdx A] {p:HP D.S A}
 {X:HMatrix A A D.K}:OnPort p (mount D p X):=⟨_,rfl⟩
variable{E:Geo}{u:Param}{M:Type}
def share(u:Param)(s:ℝ):u.Index->ℝ
 | none=>s*u.X^38
 | some _=>s/u.cap
def Normal(E:Geo)(u:Param):Prop:=
 asum (λ w=>Real.log (E.slack w))<=u.L
private lemma qHS(l h x p q:ℝ)(l₁:h<=x)(l₂:l<=x)
 (l₃:x<=p) (l₄:1e20*p<=q) (l₅:0<x):
 650*(3*l+2*(2e10*h)+p)<=q:=by linarith
set_option maxRecDepth 8192 in
set_option maxHeartbeats 540000 in
lemma qeW(h:Normal E u){s:ℝ}(hs:0<s)
   (i:u.Index) (P) (hp:height E P<=u.allowance i)
   {j n:ℝ} (hj:0<=j) (hle:j<=2*(n*u.jScale s i)) (hn:0<=n):
   j*(650*allowanceBase E (u.lvl i) P)<=n*share u s i:=by
 let b:ℝ:=i.elim (u.X^33) (λ _=>u.X^(151*Param.B))
 have hb:650*allowanceBase E (u.lvl i) P<=b:=by
   have hc:allowanceBase E (u.lvl i) P<=3*u.L+2*Real.log (u.lvl i) +
       (u.lvl i:ℝ)^2*u.allowance i:=CZ (CZ (MX h (by norm_num)) AY)
       (MX hp (KU _))
   apply (MX hc (by norm_num:(0:ℝ)<=650)).trans
   cases i <;> simp only [Param.lvl,Param.allowance,b,Option.elim]
   all_goals (have hx:=u.X_pos;have h0:=u.hL.trans u.LX
              first
              | have hf:(u.dF:ℝ)=u.X^5:=(by rw[Param.dF,Nat.cast_pow];rfl)
                rw[hf,Real.log_pow, <-pow_mul,←pow_add]
                change 650*(3*u.L+2*((5:ℕ)*u.h)+u.X^32)<=u.X^33
                push_cast
                have h1:=pow_le_pow_right₀ u.X0 (show 1<=32 by decide)
                rw[pow_one] at h1
                linarith only [h0,u.LX,h1,u.coefX (a:=32) (b:=33) (c:=1e5) (by decide) (by norm_num),pow_pos hx 32]
              | have hf:(u.D:ℝ)^2*(1/u.X^(50*Param.B))=u.X^(150*Param.B):=by
                  rw[u.D_real,mul_one_div,div_eq_iff (pow_pos hx _).ne',←pow_mul,←pow_add]
                  congr 1
                rw[hf,u.D_real,Real.log_pow]
                have h1:=pow_le_pow_right₀ u.X0 (show 1<=150*Param.B by norm_num [Param.B])
                rw[pow_one] at h1
                have h2:=u.coefX (a:=150*Param.B) (b:=151*Param.B) (c:=1e20) (by norm_num [Param.B]) (by norm_num)
                rw[show Real.log u.X=u.h from rfl,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B]]
                exact qHS u.L u.h u.X (u.X^(150*Param.B)) (u.X^(151*Param.B)) h0 u.LX h1 h2 hx)
 apply (MX hb hj).trans
 cases i <;> simp only [share,Param.jScale,b,Option.elim] at * <;> (have hx:=u.X_pos;refine (dau hle (by positivity)).trans ?_
                                                                    first
                                                                    | have a:2*u.L^5<=u.X^5:=by
                                                                        refine (dae (u.LpowX (by norm_num)) zero_le_two).trans ?_
                                                                        simpa only [pow_one] using u.coefX (a:=1) (b:=5) (c:=2) (by decide) (by norm_num)
                                                                      rw[show 38=5+33 by decide,pow_add]
                                                                      linarith only [dau a (daR (daR hn hs.le) (pow_pos hx 33).le)]
                                                                    | rw[u.D_real,u.cap_real,Param.P,←mul_div_assoc,←mul_div_assoc,div_mul_eq_mul_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
                                                                      have k:=u.coefX (a:=100*Param.C+151*Param.B+100*Param.A) (b:=100*Param.B*2) (c:=2) (by norm_num [Param.C,Param.B,Param.A]) (by norm_num)
                                                                      rw[pow_add,pow_add,pow_mul u.X 100 Param.C,pow_mul u.X (100*Param.B) 2] at k
                                                                      linarith only[MX k (TZ hn hs.le)])
variable{D:ActData E u}{s:ℝ}
section
variable {K:Amb} [NumberField K] [IsGalois ℚ K]
 {A:Arena E u K} {d:ℕ} [NeZero d] (F:Fixture A d)
 (P:Pt)
def vQ(j:(ND ℕ)):HMatrix (HCoord d j) (HCoord d j) K:=
 (by refine(imB1 (adB1 start j) _).pick ?_;exact(λ ρ=>Fixture.stem F P ρ.2))
end
namespace Workshop
variable (W:Workshop D s)(l:Layout u M)(S:Switch D.arena M)
 (i:u.Index)
include W in
lemma js:Sized D.n (u.j D.n s i) (u.jScale s i):=
 u.j_sized D.large W.pos i
include W in
lemma ks:Sized D.n (u.k D.n s) (s*u.L^2):=
 u.k_sized D.large W.pos
include W in
lemma coarse(c:ℝ):
  (Grow 2 (((↑(u.j D.n s i+u.k D.n s):(ND ℝ))*std c)) ((D.n:(ND ℝ)))):=by
 rw[show (↑(u.j D.n s i+u.k D.n s):(ND ℝ))=u.j D.n s i+(u.k D.n s:(ND ℝ)) by (refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,cap0⟩);simp]
 simpa only[XU] using((W.js i).bdd.add W.ks.bdd).mul (trop_std c).1
lemma qv:hpSub (W.both i) hpFst=W.station i:=hpPair_fst _
lemma bH(P a):(W.raw S i P a).Pure:=by rw[CA];exact c9
lemma zmi(P a):OnPort (W.both i) (W.raw S i P a):=⟨_,rfl⟩
variable{P:Pt}(hp:(S.Q1 i).Site P)
include hp
lemma IK(a):(W.raw S i P a).Rat D.n:=by
 obtain ⟨c,hc⟩:=hp.forward_tag a
 rw[CA,I6]
 apply D7.rat _ (W.coarse i c)
 have hj:=(W.js i).dyadic
 (revert hj;refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,cap0⟩ hj)
 have hj:Dyad (upDy ((cap0:ℝ)*u.jScale s i)):=(upDySpec _).2.1
 exact hc hj _
lemma zGA(a):(W.term l S i P a).Rat D.n:=
 ((W.WZ l S i).rat.mul (W.IK S i hp a)).mul (W.bend_good l S i).rat
lemma OP:
  W.raw S i P none=mount D.script (W.station i) (vQ (S.Q1 i) P (u.j D.n s i)):=by
 have e:GK (s:=s) S i P none=hpInflate hpFst (vQ (S.Q1 i) P _):=by
  have hj:=(W.js i).dyadic
  (revert hj;refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,cap0⟩ hj)
  have hj:Dyad (upDy ((cap0:ℝ)*u.jScale s i)):=(upDySpec _).2.1
  ext x y:2
  rw[hp.forward_none hj,Port.infM,Port.vary,Matrix.of_apply]
  rcases x with ⟨_,_⟩;rcases y with ⟨_,_⟩;simp [Port.Fiber,Port.fst]
 rw[CA,e,
  I6, <- Op.inflate_ofMatrix, <- Op.inflate_subport,qv,I6]
set_option maxHeartbeats 460000 in
lemma Il:OnPort (W.station i) (W.raw S i P none):=by
 exact⟨Op.ofMatrix (vQ (S.Q1 i) P (u.j D.n s i)),(W.OP S i hp).symm⟩
omit hp
private lemma qFC{S K:Type} [Field K] (M:Matrix S S K) [d:DecidableEq S]
  (h:M=1):∀ d':DecidableEq S,letI:=d';M=1:=by
 intro d'
 cases HV d d'
 exact h
lemma zGE:W.term l S i 0 none=1:=by
 have H:vQ (S.Q1 i) 0 (u.j D.n s i)=1:=by
  have hj:=(W.js i).dyadic
  (revert hj;refine (askSt (adB1 (adB1 start D.n) (idxDec (I:=Station u D.n s i))) _).use ?_;rintro ⟨⟨_,cap0⟩,d⟩ hj)
  clear hj
  have hj:Dyad (upDy ((cap0:ℝ)*u.jScale s i)):=(upDySpec _).2.1
  have he:=(S.Q1 i).stem_zero hj
  revert d
  exact qFC _ he
 rw[term,W.OP S i (S.Q1 i).zero,H,map_one,XU]
 exact Ring.inverse_mul_cancel _ (W.bend_unit ..)
lemma zmc(σ:D.script.Br)(h:Normal E u):
  Clears D.n (share u s i) (W.raw S i (S.z i σ) none):=by
 have hz:=S.uD i σ
 rw[W.OP S i hz,I6]
 apply D7.clears
 have hj:=(W.js i).dyadic
 have he:=(W.js i).upper
 (revert he;revert hj;refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,cap0⟩ hj he)
 have hj:Dyad (upDy ((cap0:ℝ)*u.jScale s i)):=(upDySpec _).2.1
 exact (hz.stem_tag hj).mono (qeW h W.pos i _ (S.z_height i σ)
  (db5 _) he (db5 _))
lemma zGz(σ:D.script.Br)(h:Normal E u):
  Clears D.n (share u s i) (W.term l S i (S.z i σ) none):=by
 rw[term,QD,Arch.Frame.nI]
 have H g:Clears D.n 0 ((W.oU i).bend g):=
  Clears.free (Arch.Frame.bend_good ..) (Arch.Frame.YR ..)
 exact(((H _).mul (W.zmc S i σ h)).mul (H _)).mono (by simp)
end Workshop
end
open Classical
section
variable{R I:Type*}[Monoid R]
def run(L:List I)(f:I->R):R:=(L.map f).prod
lemma run_congr{L:List I}{f g:I->R}(h:∀ i∈L,f i=g i):
  run L f=run L g:=
 HY List.prod (List.map_congr_left h)
@[simp] lemma zsJ(f:I->R):run [] f=1:=by simp[run]
@[simp] lemma pD (i:I) (L:List I) (f:I->R):
 run (i:: L) f=f i*run L f:=by simp[run]
@[simp] lemma zsB (L L':List I) (f:I->R):
 run (L ++ L') f=run L f*run L' f:=by simp[run]
lemma s9{p:R->Prop}{L:List I}{f:I->R}
   (h:p 1) (hm:∀ {x y},p x->p y->p (x*y))
   (hf:∀ i,p (f i)):p (run L f):=by
 induction L with
 | nil=>simpa
 | cons i L ih=>simpa using hm (hf i) ih
lemma zsF{L:List I}{f:I->R}{x:R}
  (h:∀ i∈L,Commute x (f i)):Commute x (run L f):=by
 apply Commute.list_prod_right
 simpa
lemma Zm{L:List I}(hne:L.Nodup)(f g:I->R)
   (h:∀ i j,i≠j -> Commute (g i) (f j)):
   run L (λ i=>f i*g i)=run L f*run L g:=by
 induction L with
 | nil=>simp
 | cons i L ih=>
   rw[List.nodup_cons] at hne
   rw[pD,pD,pD,ih hne.2]
   exact(zsF (λ j hj=>h i j (by rintro rfl;exact hne.1 hj))).mul_mul_mul_comm _ _
end
lemma LJ{R:Type*} [MonoidWithZero R] {x y:R} (h:Commute x y):
   Commute x (Ring.inverse y):=by
 by_cases hy:IsUnit y
 · obtain ⟨_,rfl⟩:=hy
   rw[Ring.inverse_unit]
   exact h.units_inv_right
 rw[Ring.inverse_non_unit _ hy];simp
lemma qKo{R:Type*} [MonoidWithZero R] {x y:R} (h:Commute x y):
 Commute (Ring.inverse x) y:=(LJ h.symm).symm
namespace TwoWay
variable{S:Obj.{0}}[HIdx S]{K:Type}[Field K][NumberField K]{n:(ND ℕ)}
lemma one:TwoWay n (1:Op S K Gate):=by simp[TwoWay]
lemma gate(g:Gate):TwoWay n (Op.gate g:Op S K Gate):=by
 rw[TwoWay,(XT g).2]
 exact⟨(XT g).1,Op.rat_gate _,Op.rat_gate _⟩
lemma mul [Fits S n] {X Y:Op S K Gate} (h:TwoWay n X) (h':TwoWay n Y):
  TwoWay n (X*Y):=
 ⟨h.1.mul h'.1,h.2.1.mul h'.2.1,by
  rw[Ring.inverse_mul (.inl h.1)]
  exact h'.2.2.mul h.2.2⟩
end TwoWay
lemma yR(u:Param):(wheel u).Nodup:=by
 rw[wheel,List.nodup_cons]
 exact⟨by simp,(List.nodup_finRange _).map (by simp[Function.Injective])⟩
lemma zNI(u:Param):(wheel u).length=u.cap+1:=by simp[wheel]
variable{E:Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
lemma zxS(l:Layout u M)(f g):Commute (l.shift f) (l.shift g):=by
 rw[Commute,SemiconjBy,← l.shift_add,← l.shift_add,GV]
namespace Workshop
variable(W:Workshop D s)(l:Layout u M)(S:Switch D.arena M)
lemma Ju(i j):Commute (W.bend l S i) (W.bend l S j):=by
 rw[Commute,SemiconjBy]
 simp only [bend,twist,Op.IJ,Op.TM]
 apply HY Op.control
 (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) D.n) (station W i)) (station W j)) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap3⟩)
 funext
 simp only [db9,Switch.gates,gates]
 exact(zxS l _ _).eq
lemma zxR(i)(f:M->u.Γ):Commute (Op.gate (l.shift f)) (W.bend l S i):=by
 rw[Commute,SemiconjBy, <- Op.LF]
 simp only [bend,twist,Op.IJ,Op.TM]
 apply HY Op.control
 (refine (askSt (adB1 (adB1 (adB1 start D.S) D.n) (station W i)) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩)
 funext
 simp only [db9,Switch.gates,gates]
 exact(zxS l _ _).eq
lemma Ou(i):OnPort (W.station i) (W.bend l S i):=⟨_,rfl⟩
lemma rW{i j}(hne:i≠j)(P a):
  Commute (W.raw S i P a) (W.bend l S j):=
 (W.zmi ..).commute (W.bH ..) (W.Ou ..) (W.Zi hne.symm).symm
lemma qin{i j}(hne:i≠j)(P a):
  Commute (W.bend l S i) (W.term l S j P a):=
 let h:=W.Ju l S i j
 ((LJ h).mul_right (W.rW l S hne.symm P a).symm).mul_right h
lemma qmN{i j}(hne:i≠j){P}(hp:(S.Q1 i).Site P)(Q a):
  Commute (W.term l S i P none) (W.term l S j Q a):=
 let h:=W.qin l S hne Q a
 let k:=W.rW l S hne P none
 let g:=(W.Il S i hp).commute (W.bH ..) (W.zmi S j Q a) (W.Zi hne)
 ((qKo h).mul_left (((LJ k).mul_right g).mul_right k)).mul_left h
lemma zGC(i P a):(W.term l S i P a).Supported l.safe:=by
 have h:(W.bend l S i).Supported l.safe:=by
  rw[QD]
  apply Arch.Frame.ZR
  intro
  simp only [Switch.gates,gates]
  exact l.mark_shift _
 exact(h.inverse.mul_subgroup ((W.bH ..).supported_subgroup l.safe)).mul_subgroup h
private lemma qw6{safe:Subgroup Gate}{X:D.script.R}(hs:X.Supported safe)
  {L R C:D.script.R} (hl:TwoWay D.n L) (hr:TwoWay D.n R)
  (hc:C.Rat D.n) (hp:C.Pure) (hu:IsUnit C) (e:X=L*C*R):
  Eligible D.n safe X:=
 ⟨e.symm ▸ (hl.1.mul hu).mul hr.1,e.symm ▸ (hl.2.1.mul hc).mul hr.2.1,
  hs,hs.inverse,_,_,_,hl,hr,hc,hp,hu,e⟩
variable{P:u.Index->Pt}(hP:∀ i,(S.Q1 i).Site (P i))
include hP
lemma eligible(σ)(a):Eligible D.n l.safe (W.ride l S σ P a):=by
 let π:=(perm D l σ)⁻¹
 let U:=wheel u
 have hπ:π∈l.safe:=l.mark_inv_perm _
 have hs:(W.ride l S σ P a).Supported l.safe:=
  (s9 (p:=λ x:D.script.R=>x.Supported l.safe)
   (Op.pure_one.supported_subgroup l.safe)
   Op.Supported.mul_subgroup
   (λ i=>W.zGC l S i (P i) (a i))).mul_subgroup
   ((Op.supported_gate π).mono (Set.singleton_subset_iff.mpr hπ))
 let left i:=Ring.inverse (W.bend l S i)
 let center i:=W.raw S i (P i) (a i)
 have hL:TwoWay D.n (run U left):=by
  refine s9 TwoWay.one TwoWay.mul (λ i=> ?_)
  unfold left;rw[QD,Arch.Frame.nI]
  exact Arch.Frame.aS ..
 have hR:TwoWay D.n (run U (W.bend l S)):=by
  refine s9 TwoWay.one TwoWay.mul (λ i=> ?_)
  rw[QD]
  exact Arch.Frame.aS ..
 refine qw6 hs hL (hR.mul (TwoWay.gate π)) (C:=run U center) ?_ ?_ ?_ ?_
 · exact s9 Op.rat_one Op.Rat.mul (λ i=>W.IK S i (hP i) (a i))
 · exact s9 Op.pure_one Op.Pure.mul (λ i=>W.bH ..)
 · exact s9 isUnit_one IsUnit.mul (λ i=>W.zmq S i _ (hP i))
 rw[← AK, <- Zm (yR u), <- Zm (yR u)]
 · rfl
 · exact λ _ _ h=>(LJ (W.Ju ..)).mul_right (W.rW l S h.symm _ _).symm
 ·exact λ _ _ h=>LJ (W.rW l S h _ _)
lemma onPool(σ):OnPort W.pool (W.ride l S σ P (λ _=>none)):=by
 refine OnPort.mul (s9 OnPort.one OnPort.mul (λ i=> ?_)) (OnPort.gate _)
 apply OnPort.larger (q':=Pool.port _ _ _ i)
 rw[term,bend_inv]
 refine(OnPort.mul ⟨_,rfl⟩ (W.Il S i (hP i))).mul (W.Ou ..)
omit hP
lemma idle(hz:S.z=0)(σ):
  W.hub l S σ=Op.gate ((perm D l σ)⁻¹):=by
 simp[hub,ride,hz,zGE]
set_option maxRecDepth 8192 in
lemma clears(h:Normal E u)(σ):
   Clears D.n (s*u.X^39) (W.hub l S σ):=by
 let f i:=W.term l S i (S.z i σ) none
 have k (L:List (Fin u.cap)):
     Clears D.n (L.length*(s/u.cap)) (run (L.map some) f):=by
   induction L with
   | nil=>simpa using (Clears.free Op.good_one (Op.cost_one _):
       Clears D.n _ (1:D.script.R))
   | cons i L ih=>
     rw[List.map_cons,pD,List.length_cons,Nat.cast_add,Nat.cast_one,GV,AV,FU]
     exact (W.zGz l S (some i) σ h).mul ih
 change Clears _ _ (run (_:: _) f*_)
 rw[pD]
 apply (((W.zGz l S none σ h).mul (k (List.finRange _))).mul
   (Clears.free (Op.good_gate _) (Op.cost_gate ..))).mono
 rw[share,List.length_finRange]
 (have hp:=W.pos;have h:(0:ℝ)<u.cap:=(by rw[u.cap_dyadic];exact Nat.cast_pos.mpr (pow_pos (by decide) _));rw[mul_div_cancel₀ _ h.ne'];linarith only[MX (u.coefX (a:=38) (b:=39) (c:=2) (by decide) (by norm_num)) hp.le,MX (one_le_pow₀ u.X0 (n:=38)) hp.le])
end Workshop
private lemma zxT{S:Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
   {X:Op S K G} (hp:X.Pure)
   {a b:(Arr S (ND G))} (h:∀ i j g,X.coeff i j g≠0->a j=b i):
   X*Op.control a=Op.control b*X:=by
 apply Op.ext
 intro i j g
 rw[Op.Cb,Op.GS]
 by_cases e:a j=b i
 · rw[e]
   by_cases f:g=b i
   · simp [f]
   rw[Op.pure_iff.mp hp _ _ _ (by simpa [mul_inv_eq_one] using f),
     Op.pure_iff.mp hp _ _ _ (by simpa [inv_mul_eq_one] using Ne.symm f)]
 · have hx g:X.coeff i j g=0:=by_contra (λ ne=>e (h i j g ne))
   simp[hx]
namespace Workshop
variable (W:Workshop D s)(J:ArchKit D.arena)(l:Layout u M)
 (S:Switch D.arena M) (i:u.Index) {X:D.script.R}
def turn:D.script.R ≃+* D.script.R:=
 let h:=W.bend_unit l S i
 MulSemiringAction.toRingEquiv _ _ (ConjAct.toConjAct
  (⟨Ring.inverse (W.bend l S i),_,Ring.inverse_mul_cancel _ h,
   Ring.mul_inverse_cancel _ h⟩:D.script.Rˣ))
lemma jY:W.turn l S i X=Ring.inverse (W.bend l S i)*X*W.bend l S i:=rfl
lemma JL(P a):W.turn l S i (W.raw S i P a)=W.term l S i P a:=rfl
lemma zKA(t:u.Γ):
  W.turn l S none (W.RT J t).raw=W.B9 J l (S.β none) t:=by
 rw[jY,bend_inv,B9,ArchKit.torTest,Op.inflate_mul,Op.inflate_mul];rfl
lemma zKB(i:Fin u.cap):
  W.turn l S (some i) (W.P7 J i).raw=W.B4 J l i (S.β (some i)):=by
 rw[jY,bend_inv,B4,ArchKit.formalTest,Op.inflate_mul,Op.inflate_mul,
  <- Op.inflate_subport,← Op.inflate_subport,qv]
 rfl
lemma zKw(h:O9 W X):O9 W (W.turn l S i X):=by
 intro x y g he
 rw[jY,bend_inv,bend,twist,twist,Op.IJ,Op.IJ,
  Op.Cb,Op.GS] at he
 exact h _ _ _ he
lemma zKz(hp:X.Pure)(f:Gate)
  (h:∀ x y g,X.coeff x y g≠0 →
   (by refine Pin21.pred (adB1 (adB1 start (ifst (W.station i x))) (ifst (W.station i y))) ?_;exact (λ ρ=>S.gates l i ρ.2=S.gates l i ρ.1.2*f))):
  W.turn l S i X=X*Op.gate f:=by
 have hs:X*W.bend l S i=W.bend l S i*Op.gate f*X:=by
  rw[bend,twist,Op.IJ, <- Op.LF,Op.TM]
  apply zxT hp
  intro x y g he
  have k:=h x y g he
  (revert k;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) (station W i)) y) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,y⟩,x⟩ k)
  exact k
 rw[jY,AK,hs,AK,← AK,
  Ring.inverse_mul_cancel _ (W.bend_unit ..),FU,(hp.commute _).eq]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 480000 in
lemma zKt(hp:X.Pure)
   (h:∀ x y g,X.coeff x y g≠0 →
    ifst (W.station i x)=ifst (W.station i y)):W.turn l S i X=X:=by
 suffices W.turn l S i X=X*Op.gate 1 by simpa only [Op.gate_one,XU] using this
 apply W.zKz l S i hp
 intro x y g he
 have k:=h _ _ _ he
 generalize ifst (W.station i x)=a at k ⊢
 generalize ifst (W.station i y)=b at k ⊢
 subst b
 · refine (askSt (adB1 start a) _).use ?_
   rintro ⟨_,z⟩
   exact(XU _).symm
end Workshop
end
open RankCircuits EC NSA Pas Classical
section
variable {S:Obj.{0}} [HIdx S] {K:Type} [Field K] [NumberField K] {n:(ND ℕ)}
 [Fits S n] {ε:ℝ} {X Y:Op S K Gate}
lemma Low.mul_right(h:Low n ε X)(g:Y.Rat n):Low n ε (X*Y):=by
 obtain ⟨L,F,R,a,b,c,p,q,rfl⟩:=h
 exact⟨L,F,R*Y,a,b,c.mul g,p,q,AK ..⟩
lemma Low.mul_left(h:Low n ε X)(g:Y.Rat n):Low n ε (Y*X):=by
 obtain ⟨L,F,R,a,b,c,p,q,rfl⟩:=h
 exact⟨Y*L,F,R,g.mul a,b,c,p,q,by simp[AK]⟩
end
variable {E:Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
 {W:Workshop D s} {J:ArchKit D.arena} {l:Layout u M} {S:Switch D.arena M}
lemma O9.mul_right{X Y:D.script.R}(h:O9 W X)(g:Tri W Y):
  O9 W (X*Y):=by
 intro x y a ha
 obtain ⟨_,_,_,h₁,h₂⟩:=via ha
 exact(h _ _ _ h₁).trans (by gcongr;exact g _ _ _ h₂)
lemma Step.mul_right{X Y Z:D.script.R}(h:Step W J l S X Y)
  (r:Z.Rat D.n) (t:Tri W Z):
  Step W J l S (X*Z) (Y*Z):=by
 rcases h with ⟨i,P,Q,p,q,h⟩|⟨Q,o,p,q,a,b,h⟩
 · exact .inl ⟨i,P,Q,p,q,by rw[← AK, <- sub_mul];exact h.mul_right r⟩
 ·exact .inr ⟨Q,o,p,q,a,b,by rw[← AK, <- sub_mul];exact h.mul_right t⟩
namespace Workshop
lemma close(σ:D.script.Br)(P:u.Index->Pt)(a:u.Index->Option (Arc E D.K))
   (hp:∀ i,(S.Q1 i).Site (P i))
   (hs:∀ i,Step W J l S (W.term l S i (P i) none) (W.term l S i (P i) (a i))):
   Close W J l S (W.ride l S σ P (λ _=>none)) (W.ride l S σ P a):=by
 let L:=wheel u
 let f i:=W.term l S i (P i) none
 let g i:=W.term l S i (P i) (a i)
 let q:=(perm D l σ)⁻¹
 let p (A B:List u.Index):=run A f*(run B g*Op.gate q)
 have tri A B:Tri W (p A B):=
   (s9 Tri.one Tri.mul (λ i=>W.zGD l S i _ (hp i))).mul
     ((s9 Tri.one Tri.mul (λ i=>W.zGD l S i _ (hp i))).mul (Tri.gate _))
 have rat A B:(p A B).Rat D.n:=
   (s9 Op.rat_one Op.Rat.mul (λ i=>W.zGA l S i (hp i) _)).mul
     ((s9 Op.rat_one Op.Rat.mul (λ i=>W.zGA l S i (hp i) _)).mul (Op.rat_gate _))
 have nd:L.Nodup:=yR u
 have len:L.length=u.cap+1:=zNI u
 refine ⟨W.eligible l S hp σ a,λ n=>
   p (L.take (L.length - n)) (L.drop (L.length - n)), ?_, ?_,λ n=>⟨?_,tri _ _⟩, ?_⟩
 · simp [p];rfl
 · rw[← len];simp [p];rfl
 · let k:=L.length - n
   let b i:=if i∈L.drop k then a i else none
   have e:p (L.take k) (L.drop k)=W.ride l S σ P b:=by
     have disj:=List.nodup_append.mp (show (L.take k ++ L.drop k).Nodup from by simpa)
     change _=run L _*_
     conv=>rhs;rw[← List.take_append_drop k L,zsB,AK]
     refine congrArg₂ (· * ·) (run_congr (λ i hi=> ?_))
      (congrArg₂ (· * ·) (run_congr (λ i hi=> ?_)) rfl)
     · rw[show b i=none from BJ (λ h=>disj.2.2 _ hi _ h rfl)]
     · rw[show b i=a i from SJ hi]
   change Eligible _ _ (p (L.take k) (L.drop k))
   rw[e]
   exact W.eligible l S hp σ b
 · intro n hn
   let k:=L.length - (n+1)
   have hk:k<L.length:=by omega
   dsimp only
   rw[show L.length - n=k+1 by omega,
     List.take_succ_eq_append_getElem hk,List.drop_eq_getElem_cons hk]
   let A:=L.take k
   let i:=L[k]
   let B:=L.drop (k+1)
   have hi:i∉A:=
     λ h=>(List.nodup_append.mp (show (A ++ i:: B).Nodup by
      rw[show i:: B=L.drop k from (List.drop_eq_getElem_cons hk).symm]
      unfold A;simpa)).2.2 i h i (List.mem_cons_self) rfl
   have c d:Commute (run A f) (W.term l S i (P i) d):=
     (zsF (λ j hj=>
      (W.qmN l S (by rintro rfl;exact hi hj) (hp j) _ _).symm)).symm
   change Step _ _ _ _ (p (A ++ [i]) B) (p A (i:: B))
   unfold p;rw[zsB,pD,zsJ,XU,pD,
     (show Commute (run A f) (f i) from c _).eq,AK,AK,
     (show Commute (run A f) (g i) from c _).left_comm]
   exact(hs i).mul_right (rat A B) (tri A B)
end RFS.Jets.Workshop
section
open RankCircuits.NSA.Pin21
namespace RFS.Jets
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps RankCircuits EC NSA Pas Growth Classical
def wA(u:Param):=upDy ((tiny u)⁻¹)
lemma zd3{n k:(ND ℕ)}{x:ℝ}(h:Sized n k x)(u:Param):
  std (wA u) ∣ k:=by
 apply (PowTwo.std (upDySpec _).2.1).dvd h.dyadic
 have e:std ((wA u:ℕ):ℝ)<=(k:(ND ℝ)):=by (exact (Much.lt_of_mod (Sized.large h) ((trop_std ↑(wA u)).1) (U5 k)).le)
 (revert e;refine (askSt (adB1 start k) _).use ?_;rintro ⟨_,k⟩ e)
 exact_mod_cast e
private lemma zPV{a b k:ℕ}{t:ℝ}(h:a*k<=b)
  (hp:t⁻¹<=k) (h₀:0<t):(a:ℝ)/b<=t:=by
 rcases b.eq_zero_or_pos with rfl|hb
 · simpa using h₀.le
 have h':(a:ℝ)*k<=b:=by exact_mod_cast h
 rw[UK (by exact_mod_cast hb),WU,←UK h₀,JJ]
 exact(MX hp (db5 _)).trans h'
private lemma qq0(x:ℝ)(hx:0<x)(n:ℕ){a b:ℕ}
  (h:a*upDy ((1/x^n)⁻¹)<=b):(a:ℝ)/b<=1/x^n:=
 zPV h (upDySpec _).2.2.1 (one_div_pos.mpr (pow_pos hx n))
set_option maxRecDepth 8192 in
lemma zd4{u:Param}{a b:ℕ}(h:a*wA u<=b):
  (a:ℝ)/b<=tiny u:=by
 unfold wA tiny at h
 unfold tiny
 exact @qq0 (Param.P u) (Param.P_pos u) (20*Param.A) a b h
namespace Workshop
variable {E:Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
 (W:Workshop D s) (l:Layout u M) (S:Switch D.arena M) (i:u.Index)
section
variable{A:Obj.{0}}[HIdx A]{p:HP D.S A}{B:HMatrix A A D.K}
def short(u:Param){K:Type} [Field K] (B:HMatrix A A K):Prop:=
 (by refine Pin21.pred (adB1 (adB1 (adB1 start A) (idxFin (I:=A))) B) ?_;exact(λ ρ=> @LE.le ℕ _ (@HMul.hMul ℕ ℕ ℕ _ (@Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2) (wA u)) (@Fintype.card ρ.1.1.2 ρ.1.2)))
private lemma qAx(t:ℝ)(v:∀ {a b:ℕ},a*wA u<=b->(a:ℝ)/b<=t)
  (h:short u B):(Op.ofMatrix B:Op A D.K Gate).rank<=t:=by
 refine ((Op.rank_hasSt _).le (M3 t)).mpr (.of_le ?_)
 have e:(Op.ofMatrix B:Op A D.K Gate).matrix=B:=Op.matrix_ofMatrix B
 (revert e;revert h;refine (askSt (adB1 (adB1 (adB1 start A) (idxFin (I:=A))) B) _).use ?_;rintro ⟨⟨⟨_,A⟩,cap1⟩,B⟩ h e;letI:=cap1)
 rw[e,Nat.card_eq_fintype_card]
 exact v h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 480000 in
lemma zKv(h:short u B)(r:(mount D.script p B).Rat D.n):
  Low D.n (tiny u) (W.turn l S i (mount D.script p B)):=by
 refine ⟨_,_,_,(W.WZ l S i).rat,r,(W.bend_good l S i).rat,c9,?_,rfl⟩
 rw[I6,Op.rank_inflate]
 exact qAx (tiny u) (λ h=>zd4 h) h
lemma qGj{S K:Type} [Field K] (M:Matrix S S K)
  [f:Fintype S] [d:DecidableEq S] (h:IsUnit M):
  ∀ f':Fintype S, ∀ d':DecidableEq S,letI:=f';letI:=d';IsUnit M:=by
 intro f' d'
 cases HV f f'
 cases HV d d'
 exact h
def qcm{S:Obj.{0}}{K:Type} [Field K] (M:HMatrix S S K):Prop:=
 Transfer.Prog.readProp ((ρ:(_:Unit)×Type)×Matrix ρ.2 ρ.2 K)
  (λ ρ=>∀ f:Fintype ρ.1.2, ∀ d:DecidableEq ρ.1.2,letI:=f;letI:=d;IsUnit ρ.2)
  (Transfer.Prog.push _ (λ ρ:(_:Unit)×Type=>Matrix ρ.2 ρ.2 K) (HMatrix S S K)
   (Transfer.Prog.push Unit (λ _=>Type) (ND Type) Transfer.Prog.empty S) M)
private lemma qcm.out{S:Obj.{0}} [HIdx S] {K:Type} [Field K]
  (M:HMatrix S S K) (h:qcm M):IsUnit M:=by
 rw[isUnit_iff_exists]
 revert h
 refine (askSt (adB1 (adB1 (adB1 (adB1 start S) M) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 dsimp only [askSt,imB1]
 rintro ⟨⟨⟨⟨_,S⟩,M⟩,f⟩,d⟩ h
 letI:=f
 letI:=d
 exact isUnit_iff_exists.mp (h f d)
private lemma qcn{T:Script}{q:HP T.S A}{Z:HMatrix A A T.K}
  (hu:qcm Z):IsUnit (mount T q Z):=
 (qcm.out Z hu).map (mount T q)
set_option maxHeartbeats 520000 in
lemma qXM{a:ND ℝ}(h:D7 B a)(hu:qcm B)
  (ha:Grow 2 a (D.n:ND ℝ)):
  Plain D.n p (mount D.script p B):=by
 refine ⟨qXL (D:=D.script) (p:=p) (X:=B),c9 (D:=D.script) (p:=p) (X:=B),?_,qcn (T:=D.script) (q:=p) (Z:=B) hu⟩
 rw[I6]
 exact D7.rat (K:=D.K) (S:=D.S) (A:=A) (M:=B) (n:=D.n) h ha p
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 480000 in
lemma Av(B):OnPort W.port (mount D.script (W.both i) B):=by
 obtain ⟨p,hp⟩:=W.both_inside i
 have on:=qXL (D:=D.script) (p:=W.both i) (X:=B)
 exact OnPort.larger (q':=p) (Eq.mp (HY (λ q=>OnPort q (mount D.script (W.both i) B)) hp) on)
lemma fS{B}{x y g}(h:(mount D.script (W.both i) B).coeff x y g≠0):
  B (ipair (W.station i x) (W.probe x)) (ipair (W.station i y) (W.probe y))≠0:=by
 rw[IG h,sI,sI] at h
 exact h
abbrev lC(D:ActData E u)(s:ℝ)(i:u.Index):=
 HMatrix (MD D s i) (MD D s i) D.K
def AX{i}(B:lC D s i):Prop:=
 (by refine Pin21.pred (adB1 (adB1 start D.toSpectator.2) B) ?_;exact(λ ρ=>∀ (x y:(Grid (Param.lvl u i)×Fin (upDy (Nat.cast ρ.1.2*Param.jScale u s i)))×Fin (upDy (Nat.cast ρ.1.2*(s*Param.L u^2)))),ρ.2 x y≠0->edge x y))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 480000 in
private lemma jet117{B:lC D s i}(hb:AX B){x y g}(h:(mount D.script (W.both i) B).coeff x y g≠0):
  ifst (W.station i x)=ifst (W.station i y) ∧ hval (W.probe x)<=hval (W.probe y):=by
 have k:=W.fS i h
 (revert k;revert hb;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) B) D.S) (W.station i)) x) W.probe) y) _).use ?_;intro w hb k)
 exact hb _ _ k
lemma zyO{B:lC D s i}(hb:AX B):
  W.turn l S i (mount D.script (W.both i) B)=mount D.script (W.both i) B:=by
 exact W.zKt l S i c9 (λ x y _ h=>(W.jet117 i hb h).1)



set_option maxRecDepth 8192 in
set_option maxHeartbeats 480000 in
lemma zyN{B:lC D s i}(hb:AX B):
  Tri W (mount D.script (W.both i) B):=by
 exact λ x y g h=>(W.jet117 i hb h).2



end RFS.Jets.Workshop
end
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits.NSA.Pin21
section
open RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
section
open scoped EllipticRank.FQ
namespace Run
variable(z:Run){R S T:z.Reg}
open NSA.Tiny NSA.Transfer NSA.ShelfModel
open NSA.Tiny NSA.Transfer NSA.ShelfModel
lemma zjU(x:z.Pool R):z.Projects x x (Knobs.id (K:=z.feed.knobs) R):=by
 obtain⟨j,t,h⟩:=(aB (aB (aB pS z.feed.f) R.val) x).ok
 have k:rR j (Knobs.id (K:=z.feed.knobs) R)
  (λi=>(LinearMap.id:Shape.Hom (t i).1.2 (t i).1.2)):=zr (zm (zm zk h.1.1.2) h.1.2)
 exact finish _ _ (z.qhb h.1.1.2 h.1.2 h.1.2 h.2 h.2 k) λ _=>FQ.Projects.refl _
lemma Kk(x:z.Pool R)(y:z.Pool S):
  z.Projects (z.combine x y) x (Knobs.fst (K:=z.feed.knobs) ..):=by
 obtain⟨j,t,h⟩:=(aB (aB (aB (aB (aB pS z.feed.f) R.val) S.val) x) y).ok;have k:=h.1.1.1.1.2;have l:=h.1.1.1.2;have s:=h.1.1.2;have m:=z.qgx k l s h.1.2 h.2
 have u:rR j (Knobs.fst (K:=z.feed.knobs) R S)
   (λi=>LinearMap.fst (show Frame from(t i).1.1.1.1.2).g.𝕜 (Shape.Sig (t i).1.1.1.2) (Shape.Sig (t i).1.1.2)):=
  zr (zm (zm (zm zk k) l) s)
 exact finish _ _ (z.qhb k m.1 h.1.1.1.2 m.2 h.1.2 u)
  λ _=>FQ.Projects.fst _ _
lemma Mk(x:z.Pool R)(y:z.Pool S):
  z.Projects (z.combine x y) y (Knobs.snd (K:=z.feed.knobs) ..):=by
 obtain⟨j,t,h⟩:=(aB (aB (aB (aB (aB pS z.feed.f) R.val) S.val) x) y).ok;have k:=h.1.1.1.1.2;have l:=h.1.1.1.2;have s:=h.1.1.2;have m:=z.qgx k l s h.1.2 h.2
 have u:rR j (Knobs.snd (K:=z.feed.knobs) R S)
   (λi=>LinearMap.snd (show Frame from(t i).1.1.1.1.2).g.𝕜 (Shape.Sig (t i).1.1.1.2) (Shape.Sig (t i).1.1.2)):=
  zr (zm (zm (zm zk k) l) s)
 exact finish _ _ (z.qhb k m.1 h.1.1.2 m.2 h.2 u)
  λ _=>FQ.Projects.snd _ _
variable{z}{x:z.Pool R}{y:z.Pool S}
lemma qg0{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A B:∀i,(P i).Shape}{X:∀i,(P i).Ore (A i)}{Y:∀i,(P i).Ore (B i)}(hp:rR j z.p P)(ha:rR j R.val A)(hb:rR j S.val B)(hx:rR j x X)(hy:rR j y Y)(h:z.Feed x)(g:z.Feed y):
  z.Cue (z.combine x y):=by
 have k:rR j z.feed.f (λi=>(P i).frame):=zr (zm zk hp);have m:=z.qgx k ha hb hx hy;refine(z.qgy hp m.1 m.2).mpr ?_
 filter_upwards [(z.qgy hp ha hx).mp h.cue,(z.qgy hp hb hy).mp g.cue] with i a b
 exact(P i).qqZ a b
lemma Feed.combine(h:z.Feed x)(g:z.Feed y):z.Feed (z.combine x y):=by
 refine⟨z.feed.fine_prodOre h.fine g.fine, ?_⟩;let k:=pT pS z.p C2;let l:=pT k R.val (Q2 (Y1 W1 (dataV (Y1 W1 here))));let s:=pT l S.val (Q2 (Y1 W1 (dataV (Y1 W1 L2))));let r:=pT s x (Q2 (Y1 (Y1 W1 (dataV (Y1 W1 C3))) L2));let u:=pT r y (Q2 (Y1 (Y1 W1 (dataV (Y1 W1 qh3))) L2));obtain⟨j,t,d⟩:=u.ok;exact qg0 d.1.1.1.1.2 d.1.1.1.2 d.1.1.2 d.1.2 d.2 h g
lemma qhm{j:NSA.ShelfModel.Stage}{P:Sample->Frame}
  {A B C:∀i,Shape (P i).g} {X:∀i,Bundle (P i).C (A i)}
  {Y:∀i,Bundle (P i).C (B i)} {W:∀i,Bundle (P i).C (C i)}
  {w:z.Pool T} {f:z.Via R S} {g:z.Via S T} {F:∀i,(A i).Hom (B i)}
  {H:∀i,(B i).Hom (C i)}
  (hp:rR j z.feed.f P) (hr:rR j R.val A) (hs:rR j S.val B)
  (hx:rR j x X) (hy:rR j y Y) (hf:rR j f F)
  (ht:rR j T.val C) (hw:rR j w W) (hg:rR j g H)
  (a:z.Projects x y f) (b:z.Projects y w g):z.Projects x w (g.comp f):=by
 refine(z.qhb hp hr ht hx hw (qdj hp hr hs ht hg hf)).mpr ?_
 filter_upwards [(z.qhb hp hr hs hx hy hf).mp a,(z.qhb hp hs ht hy hw hg).mp b] with i m n
 exact FQ.Projects.trans m n
lemma Projects.trans{w:z.Pool T}{f g}(a:z.Projects x y f)(b:z.Projects y w g):
  z.Projects x w (g.comp f):=by
 let k:=pT pS z.feed.f C2;let l:=pT k R.val (Q2 (Y1 W1 here));let s:=pT l S.val (Q2 (Y1 W1 L2));let r:=pT s x (Q2 (Y1 (Y1 W1 C3) L2));let u:=pT r y (Q2 (Y1 (Y1 W1 qh3) L2));let v:=pT u f (Q2 (Y1 (Y1 (Y1 W1 qh4) qh3) C3));let p:=pT v T.val (Q2 (Y1 W1 qh5));let q:=pT p w (Q2 (Y1 (Y1 W1 qh6) here))
 let h:=pT q g (Q2 (Y1 (Y1 (Y1 W1 (pR qh6)) qh5) L2));obtain⟨j,t,d⟩:=h.ok
 exact qhm d.1.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.2
  d.1.1.1.1.1.2 d.1.1.1.1.2 d.1.1.1.2 d.1.1.2 d.1.2 d.2 a b
variable(z)
lemma cH(h:z.Feed x)(g:z.Feed y):
  z.rc (z.combine x y)=(z.rc x).prod (z.rc y):=
 z.press.prod_ingot h.fine g.fine
end Run
end
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
namespace OAI.NumberTheory.EllipticRank
namespace Casting
open RankCircuits Square Gate Gems
section
open DeskTheory Real
namespace Production.Panel
variable{z:Production}{S:z.Shape}(p:z.Panel S)
section
open Glaze
open scoped Classical
def mix(M:z.Beam):p.Line →+ p.Line where
 toFun x j v:=z.decode<|M.mulVec<|z.encode<|x j v
 map_zero':=by funext j v;simp
 map_add' x y:=by funext j v;simp[Matrix.mulVec_add]
lemma fV(M:z.Beam)(x j v):z.encode (p.mix M x j v)=M.mulVec (z.encode<|x j v):=z.encode.apply_symm_apply _
lemma nm(A:Matrix z.L z.L z.K)(x j v):p.mix (z.kit.table A) x j v=Track.act A (x j v):=z.encode.injective (by rw[fV,Kit.table_coord])
lemma nw(m:ℕ)(x):p.mix (m•1) x=m•x:=by funext j v;apply z.encode.injective;rw[fV,Matrix.smul_mulVec,Matrix.one_mulVec];exact(map_nsmul ..).symm
lemma nq(M:z.Beam)(x i):p.record (p.mix M x) i=p.strut M (p.record x i):=by apply p.ext;intro j;rw[zEN,Bm,Bm];apply(z.Raw z.shard).coord.injective;funext a;obtain⟨s,r⟩:=a;rw[Scenery.strut_coord];simp only[z.Am _ (i,s),fV,finsum_eq_sum_of_fintype];simp[Matrix.mulVec,dotProduct]
variable{p}{w u:ℝ}{M:z.Beam}
def PH(p:z.Panel S)(M:z.Beam)(u:ℝ):=∀w x,p.Box w x->p.Box (w+u) (p.mix M x)
lemma Box.mix{x}(h:p.Box w x)(b:p.PH M u):p.Box (w+u) (p.mix M x):=b _ _ h
lemma Timbre.mix{c:z.E7}{x}(h:p.Timbre c x)(M:z.Beam):p.Timbre c (p.mix M ∘ x):=λj v=>(h j v).by_eq λ _ _=>vW λt=>z.decode<|M.mulVec<|z.encode t
lemma Blend.mix{c:z.E7}{x}(h:p.Blend c w x)(b:p.PH M u):p.Blend c (w+u) (p.mix M ∘ x):=⟨λt=>(h.range t).mix b,h.timbre.mix M⟩
variable(p)
lemma qkv(g:Guard u (pushZ M)):p.PH M u:=by intro w x h j v i;rw[fV];exact g.box _ (h j v) _
lemma Lv{A:Matrix z.L z.L z.K}(k:Integral A):p.PH (z.kit.table A) (rowHt A+2*z.kit.surcharge):=by intro w x h j v i;rw[nm,<-ddv];exact z.kit.size_act k (h j v) _
lemma zEO(m:ℕ)(x):p.strut (m•1) x=m•x:=by apply p.ext;intro j;rw[zEN,map_nsmul];apply(z.Raw z.shard).coord.injective;funext a;obtain⟨s,r⟩:=a;rw[Scenery.strut_coord,map_nsmul];simp[finsum_eq_sum_of_fintype,Matrix.one_apply]
lemma zEP:p.strut ((2^z.dial.k:ℕ)•1)=0:=by
 letI:Module (z.stage.g z.shard).𝕜 S.Sig:=S.mod
 apply LinearMap.ext;intro x;rw[zEO,LinearMap.zero_apply];apply p.ext;intro j;rw[map_nsmul,map_zero];apply(z.Raw z.shard).coord.injective;funext a;rw[map_nsmul,map_zero];change(2^z.dial.k:ℕ)•_=(0:ZMod (2^z.dial.k:ℕ));exact(nsmul_eq_mul _ _).trans (by rw[ZMod.natCast_self];exact zero_mul _)
end
open FQ
open scoped Classical
abbrev duo(k l:z.U):=(p.lot k).prod<|p.lot l
abbrev Twin:=p.Sock.prod p.Sock
def HO(a:z.Path):p.Twin.Hom S:=(p.spool a).comp (LinearMap.fst ..)
def JO(b:z.Path):p.Twin.Hom S:=(p.spool b).comp (LinearMap.snd ..)
def zip(a b:z.Path)(M:z.Beam):p.Twin.Hom S:=p.HO a+(p.strut M).comp (p.JO b)
abbrev JA(k l:z.U)(s:p.Twin.Hom S):=p.replay ∘ z.hear (p.duo k l) s
variable{k l:z.U}{f g:Flyer z.toScenery}
variable(x:f.Print (z.item k).sku z.tix)(y:g.Print (z.item l).sku z.tix)
 (h:z.Curtained)
include h x in
lemma Wu(a:z.Path):p.Blend (z.floor<|p.duo k l) (z.n*(f.span a-z.fold)) (p.JA k l<|p.HO a):=p.KB (Projects.fst ..) x h a
include h y in
lemma Xu(b:z.Path):p.Blend (z.floor<|p.duo k l) (z.n*(g.span b-z.fold)) (p.JA k l<|p.JO b):=p.KB (Projects.snd ..) y h b
lemma Ke(a b M)(t:(z.floor<|p.duo k l).Ω):z.hear (p.duo k l) (p.zip a b M) t=p.record (p.JA k l (p.HO a) t+p.mix M (p.JA k l (p.JO b) t)):=by funext i;simp only[JA,db9,map_add,Pi.add_apply,nq,record_replay];rfl
include x y h
lemma qG3[Laws z.theater.P](a b){u:ℝ}{M}(B:p.PH M u)(t:0<=f.span a):(z.floor<|p.duo k l).ent (z.hear _<|p.zip a b M)/z.stage.E z.shard <= Nat.card p.T*(max (f.span a) (g.span b+u/z.n)+3/z.n):=by
 have n:=z.stage.n_pos;change 0<(z.n:ℝ) at n;let w:=max (f.span a) (g.span b+u/z.n);have j:=t.trans<|q8 (b:=g.span b+u/z.n) _
 have r:z.n*(f.span a-z.fold)<=z.n*w:=MX ((dcj _ z.jJ.le).trans<|q8 _ _) n.le
 have s:z.n*(g.span b-z.fold)+u<=z.n*w:=by
  rw[<-div_le_iff₀' n,add_div,mul_div_cancel_left₀ _ n.ne'];exact(ddI (dcj _ z.jJ.le) _).trans (AU _ _)
 have c:=((p.Wu x h a).add<|(p.Xu y h b).mix B).mono
  (ddI (deG r s) 1)
 rw[funext<|p.Ke a b M];apply(c.zoy (by positivity)).trans
 rw[ddv,add_div,mul_div_cancel_left₀ _ n.ne'];norm_num[w]
lemma qG8(a:z.Path)(m:ℕ)(r:0 < m) (u:∀i,i≠a->f.span i=0/\g.span i=0) (v:z.n*(f.span a-z.fold)+4<=log m) (q:max (z.n*(f.span a-z.fold)) (z.n*(g.span a-z.fold)+log m)+4 <= z.dial.k*log 2):Function.Injective (z.hear (p.duo k l)<|p.zip a a (m•1)):=by
 intro t s e;rw[p.Ke,p.Ke,p.nw,p.nw] at e
 suffices E:∀i,p.JA k l (p.HO i) t=p.JA k l (p.HO i) s /\ p.JA k l (p.JO i) t=p.JA k l (p.JO i) s by
   apply z.EF;funext j;apply Prod.ext
   · apply p.IQ
     intro i;have h:=vW p.record (E i).1;simp only[JA,db9,record_replay] at h;exact congrFun h j
   · apply p.IQ
     intro i;have h:=vW p.record (E i).2;simp only[JA,db9,record_replay] at h;exact congrFun h j
 intro i;have L:=(p.Wu (l:=l) x h i).range;have R:=(p.Xu (k:=k) y h i).range
 by_cases eq:i=a
 · subst i
   exact separate r v q (L t) (R t) (L s) (R s) e
 rw[(u i eq).1] at L;rw[(u i eq).2] at R
 have neg:z.n*(0-z.fold)<0:=mul_neg_of_pos_of_neg z.stage.n_pos<|sub_neg.mpr z.jJ;rw[(L t).zero neg,(L s).zero neg,(R t).zero neg,(R s).zero neg];exact⟨rfl,rfl⟩
end Production.Panel
end
open FQ NumberField WPrism DeskTheory
open RankCircuits.Flow (Test)
namespace Production
section
local instance sgMod20 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable(P:Production){R:P.Shape}{p:Nat.Primes}
abbrev f8(p:Nat.Primes)(a:FinEmb P.K p->ℝ):=(∑ v,wt P.K*a v)/P.stage.Z P.shard
variable(x:P.Ore R){r:FQ.Voice R}
open Classical in
def L4(t:P.frame.Cmd r)(v:FinEmb P.K p):Sheet P.scene p (P.floor x).Ω:=if h:p∈P.primes then (((t<|P.emb h v).shift P.frame.depth).retime (P.n * ·)).pull (r.code ∘ P.call x) else 0
lemma hK(t u:P.frame.Cmd r)(v:FinEmb P.K p):P.L4 x (t+u) v=P.L4 x t v+P.L4 x u v:=by
 unfold L4
 by_cases h:p∈P.primes
 · simp[h]
   change(((t (P.emb h v)+u (P.emb h v)).shift _).retime _).pull _=_
   erw [Test.add_shift,Test.add_retime,Test.add_pull]
   rfl
 ·simp[h]
def fee(p:Nat.Primes)(t:P.frame.Cmd r):=P.f8 p λv=>rate (P.floor x) v<|P.L4 x t v
variable{x}
lemma qHd(j:p∈P.primes)(h:P.Plain x){w}(k:P.frame.Good w)(t:P.frame.Cmd r)(v:FinEmb P.K p):P.reader.fresh (P.frame.beam x t<|P.emb j v) w = rate (P.floor x) v (P.L4 x t v)/P.stage.Z P.shard:=by
 unfold FQ.Frame.beam;rw[P.fresh h k];simp[L4,j];simp only[Cast.physical,Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,add_zero];let T:=(t<|P.emb j v).shift P.frame.depth
 change rate (P.floor x) v (((T.pull r.code).retime (P.n * ·)).pull<|P.call x) /
  P.stage.Z P.shard=_
 rw[Test.pull_retime,Test.pull_pull]
lemma meter(j:p∈P.primes)(h:P.Plain x){w}(k:P.frame.Good w)(t:P.frame.Cmd r):P.frame.meter p x t w=P.fee x p t:=by change ∑ v∈P.group p,wt P.K*P.reader.fresh _ w=_;rw[P.group_eq j,Finset.sum_map];rw[fee,f8,Finset.sum_div];refine Finset.sum_congr rfl λv _=> ?_;rw[P.qHd j h k,<-mul_div_assoc]
lemma kc{a b}(h:∀v,a v<=b v):P.f8 p a<=P.f8 p b:=by
 apply LY _ (P.stage.Z_pos _).le
 exact dci λv _=>MX (h v) (by unfold wt;positivity)
def gB(x:P.Ore R)(p:Nat.Primes)(t u:P.frame.Cmd r):=∀v:FinEmb P.K p,Pays (P.floor x) v (P.L4 x t v) (P.L4 x u v) 0
lemma qjn{t u:P.frame.Cmd r}(h:P.gB x p t u):P.fee x p (t+u)<=P.fee x p t:=by
 refine P.kc λv=> ?_;have a:=h v 0
 erw [add_zero,add_zero] at a
 rw[hK];exact a
end
local instance sgMod83 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable(P:Production){R S T:P.Shape}{r:Voice R}{s:Voice S}{q:Voice T}
def Relay(f:R.Hom S)(a:P.frame.Cmd r)(b:P.frame.Cmd s):Prop:=∀v,(a v).pull r.code=(b v).pull (s.code ∘ λu i=>f<|u i)
lemma Relay.refl(a:P.frame.Cmd r):P.Relay LinearMap.id a a:=λ _=>rfl
variable{P} in
lemma Relay.trans{f:R.Hom S}{g:S.Hom T}{a:P.frame.Cmd r}{b:P.frame.Cmd s}{c:P.frame.Cmd q}(h:P.Relay f a b)(k:P.Relay g b c):P.Relay (g.comp f) a c:=by intro v;rw[h,<-Test.pull_pull,k,Test.pull_pull];rfl
lemma Relay.fst(a:P.frame.Cmd r)(s:Voice S):P.Relay (LinearMap.fst ..) (P.frame.stereo a (0:P.frame.Cmd s)) a:=by intro v;unfold FQ.Frame.stereo;rw[Pi.zero_apply,Test.zero_pull,add_zero,Test.pull_pull];rfl
lemma Relay.snd(r:Voice R)(b:P.frame.Cmd s):P.Relay (LinearMap.snd ..) (P.frame.stereo (0:P.frame.Cmd r) b) b:=by intro v;unfold FQ.Frame.stereo;rw[Pi.zero_apply,Test.zero_pull,zero_add,Test.pull_pull];rfl
variable{P}
lemma Relay.heard{f:R.Hom S}{a:P.frame.Cmd r}{b:P.frame.Cmd s}(h:P.Relay f a b){p:Nat.Primes}(j:p∈P.primes)(x:P.Ore R)(v:FinEmb P.K p):P.L4 x a v = (((b<|P.emb j v).shift P.frame.depth).retime (P.n * ·)).pull (s.code ∘ P.hear x f):=by
 simp[L4,j]
 rw[<-Test.pull_pull,<-Test.pull_retime,<-Test.pull_shift]
 erw [h<|P.emb j v]
 rw[Test.pull_shift,Test.pull_retime,Test.pull_pull];rfl
end EllipticRank.Casting.Production
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,HX.Knobs.prod-> vq,HX.Knobs.id-> q2
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits Square NSA Pin21 Growth HX ScaleSeq Gate Gems FQ
open scoped Performance
namespace Run
variable(z:Run)
abbrev Double:=vq (K:=z.feed.knobs) z.Sock z.Sock
abbrev duet(k l:z.Ticket):z.Pool z.Double:=z.combine (z.lot k)<|z.lot l
lemma mq(k l:z.Ticket):z.Feed (z.duet k l):=(z.dA k).combine<|z.dA l
def sL(a:z.Path)(M:z.cfg.intGrid):z.Via z.Double z.B0:=(imB1 (aB (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) a) M) _).pick λR=>Production.Panel.zip R.1.1.2 (.inl 0) R.1.2 R.2
open NSA.Tiny NSA.Transfer NSA.ShelfModel
lemma qha{j:NSA.ShelfModel.Stage}{t:Input}{P:Sample->Frame}{a b:t.Reg}{A B:∀i,Shape (P i).g}(h:rR j t.f P)(ha:rR j a.val A)(k:rR j b.val B){f g:t.Map a b}{F G:∀i,(A i).Hom<|B i}(hf:rR j f F)(hg:rR j g G):rR j (f+g) (λi=>F i+G i):=zr<|zm (zm (zm (zm (zm zk h) ha) k) hf) hg
lemma qh7{j:NSA.ShelfModel.Stage}{t:Input}{P:Sample->Frame}{a b:t.Reg}{A B:∀i,Shape (P i).g}(h:rR j t.f P)(ha:rR j a.val A)(q:rR j b.val B){f g:t.Map a b}{F G:∀i,(A i).Hom<|B i}(hf:rR j f F)(hg:rR j g G):rR j ((Knobs.add (K:=t.knobs) b).comp<|@Knobs.Arr.prod t.knobs a b a b f g) (λi=>(LinearMap.fst (P i).g.𝕜 (B i).Sig (B i).Sig+LinearMap.snd ..).comp<|(F i).prodMap<|G i):=by
 have r:rR j (Knobs.fst (K:=t.knobs) a a)
  (λi=>LinearMap.fst (P i).g.𝕜 (A i).Sig (A i).Sig):=zr<|zm (zm (zm zk h) ha) ha
 have u:rR j (Knobs.snd (K:=t.knobs) a a)
  (λi=>LinearMap.snd (P i).g.𝕜 (A i).Sig (A i).Sig):=zr<|zm (zm (zm zk h) ha) ha
 have v:rR j (Knobs.fst (K:=t.knobs) b b)
  (λi=>LinearMap.fst (P i).g.𝕜 (B i).Sig (B i).Sig):=zr<|zm (zm (zm zk h) q) q
 have p:rR j (Knobs.snd (K:=t.knobs) b b)
  (λi=>LinearMap.snd (P i).g.𝕜 (B i).Sig (B i).Sig):=zr<|zm (zm (zm zk h) q) q
 have l:=qdo h ha;have s:=qdo h q;have k:=qha h s q v p;exact qdj h l s q k<|qdl h l q (qdj h l ha q hf r)<|qdj h l ha q hg u
lemma qh2{j:NSA.ShelfModel.Stage}{P:Sample->Production}{S:∀t,(P t).Shape}{F:∀t,(P t).Panel<|S t}{a:z.Path}{A:∀t,(P t).Path}{M:z.cfg.intGrid}{U:∀t,(P t).Beam}(x:rR j z.p P)(y:rR j z.B0.val S)(hf:rR j z.panel F)(ha:rR j a A)(hm:rR j M U):z.sL a M=(Knobs.add (K:=z.feed.knobs) z.B0).comp (z.pull.prod<|(z.qah M).comp<|z.spool a):=by
 have k:rR j z.feed.f (λt=>(P t).frame):=zr<|zm zk x;have l:rR j z.Sock.val (λt=>(F t).Sock):=zr<|zm (zm (zm zk x) y) hf;have r:rR j (0:z.view.Pad) (λt=>(0:(P t).Pad)):=zr<|zm zk x;have h:rR j z.here (λt=>(Sum.inl 0:(P t).Path)):=zr<|zm (zm zk x) r;have u:rR j z.pull (λt=>(F t).spool (.inl 0)):=zr<|zm (zm (zm (zm zk x) y) hf) h;have v:rR j (z.spool a) (λt=>(F t).spool<|A t):=zr<|zm (zm (zm (zm zk x) y) hf) ha;have q:rR j (z.qah M) (λt=>(F t).strut<|U t):=zr<|zm (zm (zm (zm zk x) y) hf) hm
 have w:rR j (z.sL a M) (λt=>(F t).zip (.inl 0) (A t)<|U t):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) × Production.Panel ρ.1.2 ρ.2)×Scenery.Path ρ.1.1.2.toScenery) × Scenery.Beam ρ.1.1.1.2.toScenery)
   (s:=λi=>⟨⟨⟨⟨⟨(),P i⟩,S i⟩,F i⟩,A i⟩,U i⟩) ?_
  exact zm (zm (zm (zm (zm zk x) y) hf) ha) hm
 letI mg (t:Sample):Module (P t).frame.g.𝕜 (S t).Sig:=(S t).mod;letI md (t:Sample):Module (P t).frame.g.𝕜 (F t).Twin.Sig:=(F t).Twin.mod;refine(w.eq_iff<|qh7 k l y u<|qdj k l y y q v).mpr (Filter.Eventually.of_forall λt=> ?_);rfl
lemma zAo(a M):z.sL a M=(Knobs.add (K:=z.feed.knobs) z.B0).comp (z.pull.prod<|(z.motor.strut M).comp<|z.spool a):=by
 let k:=pT pS z.p vM;let l:=aB k z.B0.val;let s:=aB l z.panel;let r:=aB s a;let u:=aB r M;obtain⟨j,t,h⟩:=u.ok;have e:=z.qh2 (a:=a) (M:=M) h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
 exact e.trans<|vW (λY:z.Via z.B0 z.B0=>(Knobs.add (K:=z.feed.knobs) z.B0).comp<|z.pull.prod<|Y.comp<|z.spool a) (z.Fj M).symm
def WH(M:z.cfg.intGrid)(u:qt):Prop:=pred (aB (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) M) u) λR=>Production.Panel.PH R.1.1.2 R.1.2 R.2
variable[PrismAPI][z.qr.OffBook]
lemma pc(x k a M):(z.rc (z.duet (z.N3 x) k)).image (z.sL a M)=z.axis x⊔((z.cable k).image (z.spool a)).image (z.motor.strut M):=by rw[zAo,duet,z.cH (z.dA (z.N3 x)) (z.dA k),dbv,Zone.image_prod,dbv];rfl
lemma XA{x}(h:z.Size x):(z.cube x).Print (z.N3 x):=(z.ZM z.v h).stamp
omit [PrismAPI] [z.qr.OffBook] in
lemma AC(x):(z.cube x).width z.here=x:=by rw[Advert.zNZ,Playhouse.cube,Playhouse.Ma]
open Filter NSA.Tiny NSA.Transfer NSA.ShelfModel
section
variable{j:NSA.ShelfModel.Stage}{P:Sample->Production}
 {S:∀t,(P t).Shape} {F:∀t,(P t).Panel<|S t}
 {a:z.Path} {A:∀t,(P t).Path} {M:z.cfg.intGrid} {U:∀t,(P t).Beam}
 {i k:z.Ticket} {I K:∀t,(P t).U}
lemma lZ(u:rR j z.p P)(v:rR j z.B0.val S)(hf:rR j z.panel F)(q:rR j i I)(w:rR j k K):rR j z.Double.val (λt=>(F t).Twin)/\rR j (z.duet i k) (λt=>(F t).duo (I t)<|K t):=by have l:rR j z.feed.f (λt=>(P t).frame):=zr<|zm zk u;have h:rR j z.Sock.val (λt=>(F t).Sock):=zr<|zm (zm (zm zk u) v) hf;have s:rR j (z.lot i) (λt=>(F t).lot<|I t):=zr<|zm (zm (zm (zm zk u) v) hf) q;have r:rR j (z.lot k) (λt=>(F t).lot<|K t):=zr<|zm (zm (zm (zm zk u) v) hf) w;exact z.qgx l h h s r
lemma lY(l:rR j z.p P)(r:rR j z.B0.val S)(hf:rR j z.panel F)(u:rR j i I)(v:rR j k K)(ha:rR j a A)(hm:rR j M U):rR j (z.heard (z.duet i k)<|z.sL a M) (λt=>(P t).l8 ((F t).duo (I t)<|K t)<|(F t).zip (.inl 0) (A t)<|U t):=by
 have d:=z.lZ l r hf u v
 have h:rR j (z.sL a M) (λt=>(F t).zip (.inl 0) (A t)<|U t):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) × Production.Panel ρ.1.2 ρ.2)×Scenery.Path ρ.1.1.2.toScenery) × Scenery.Beam ρ.1.1.1.2.toScenery)
   (s:=λt=>⟨⟨⟨⟨⟨(),P t⟩,S t⟩,F t⟩,A t⟩,U t⟩) ?_
  exact zm (zm (zm (zm (zm zk l) r) hf) ha) hm
 refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) × Production.Shape ρ.1.2)×Production.Ore ρ.1.1.2 ρ.1.2)×ρ.1.1.2.Hom ρ.1.2)
  (s:=λt=>⟨⟨⟨⟨⟨(),P t⟩,(F t).Twin⟩,S t⟩,(F t).duo (I t)<|K t⟩,(F t).zip (.inl 0) (A t)<|U t⟩) ?_
 exact zm (zm (zm (zm (zm zk l) d.1) r) d.2) h
lemma co{f:Advert z.qr}{X:∀t,Flyer (P t).toScenery}(h:rR j z.p P)(hf:rR j f X)(k:rR j i I):Tr j (f.Print i) (λt=>(X t).Print ((P t).item<|I t).sku (P t).tix):=by
 refine NSA.Transfer.Prog.tr_readProp ((ρ:(ρ:(_:Unit)×Production)×Flyer ρ.2.toScenery)×ρ.1.2.U)
  (λR=>Flyer.Print R.1.2 (R.1.1.2.item R.2).sku R.1.1.2.tix) _
  (λt=>⟨⟨⟨(),P t⟩,X t⟩,I t⟩) ?_
 exact zm (zm (zm zk h) hf) k
lemma li{u:qt}{V:Sample->ℝ}(h:rR j z.p P)(k:rR j z.B0.val S)(hf:rR j z.panel F)(hm:rR j M U)(hu:rR j u V):Tr j (z.WH M u) (λt=>(F t).PH (U t)<|V t):=by
 refine NSA.Transfer.Prog.tr_readProp ((_:(ρ:(ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) × Production.Panel ρ.1.2 ρ.2)×Scenery.Beam ρ.1.1.2.toScenery)×ℝ)
  (λR=>Production.Panel.PH R.1.1.2 R.1.2 R.2) _
  (λt=>⟨⟨⟨⟨⟨(),P t⟩,S t⟩,F t⟩,U t⟩,V t⟩) ?_
 exact zm (zm (zm (zm (zm zk h) k) hf) hm) hu
lemma lh(h:rR j z.p P):∀ᶠ t in NSA.base j,(P t).Curtained/\Score (P t).theater.P (P t).K0:=by
 have a:=NSA.Transfer.Prog.tr_readProp ((_:Unit)×Production)
  (λR=>Scenery.Curtained R.2.toScenery) _ (λt=>⟨(),P t⟩)<|zm zk h
 have b:=NSA.Transfer.Prog.tr_readProp ((_:Unit)×Production)
  (λR=>Score R.2.theater.P R.2.K0) _ (λt=>⟨(),P t⟩)<|zm zk h
 exact(a.mp z.curtain).and (b.mp z.score)
lemma cm(h:rR j z.p P):rR j (z.n:qt) (λt=>((P t).n:ℝ)):=by
 have e:z.n=((by refine(imB1 (aB pS z.p) _).pick ?_;exact λt=>t.2.n):qw):=by
   refine(w7 (aB pS z.p) _) ?_;intro;rfl
 rw[e];exact phnat (α:=ℝ)<|zr<|zm zk h
lemma qii{f g:Advert z.qr}{u:qt}{X Y:∀t,Flyer (P t).toScenery}{V:Sample->ℝ}(y:rR j z.p P)(c:rR j z.B0.val S)(hf:rR j z.panel F)(hm:rR j M U)(ha:rR j a A)(hu:rR j u V)(e:rR j f X)(m:rR j i I)(o:rR j g Y)(Q:rR j k K)(p:f.Print i)(t:g.Print k)(b:z.WH M u)(n:0<=f.width z.here):z.heard (z.duet i k) (z.sL a M) <= z.Z0*(max (f.width z.here) (g.width a+u/z.n)+3/(z.n:qt)):=by
 have s:rR j (0:z.view.Pad) (λt=>(0:(P t).Pad)):=zr<|zm zk y;have r:rR j z.here (λt=>(Sum.inl 0:(P t).Path)):=zr<|zm (zm zk y) s;have h:rR j (f.width z.here) (λt=>(X t).span (.inl 0)):=zr<|zm (zm (zm zk y) e) r;have q:rR j (g.width a) (λt=>(Y t).span<|A t):=zr<|zm (zm (zm zk y) o) ha;have w:rR j z.Voices (λt=>(F t).T):=zt<|zm (zm (zm zk y) c) hf;have l:=z.cm y;have x:rR j (3:qt) (λ _=>(3:ℝ)):=rep_std j 3;have right:=pm (phnat (α:=ℝ)<|rep_hcard w)<|pa (pmax h<|pa q<|pd hu l)<|pd x l;refine(ple (z.lY y c hf m Q ha hm) right).mpr ?_
 filter_upwards [z.lh y,(z.co y e m).mp p,(z.co y o Q).mp t,(z.li y c hf hm hu).mp b,(ple (pz j) h).mp n] with v d px py sc ge
 letI:=d.2.laws;exact(F v).qG3 px py d.1 _ _ sc ge
end
lemma qih{f g:Advert z.qr}{i k}{a M u}(p:f.Print i)(t:g.Print k)(b:z.WH M u)(n:0<=f.width z.here):z.heard (z.duet i k) (z.sL a M) <= z.Z0*(max (f.width z.here) (g.width a+u/z.n)+3/(z.n:qt)):=by
 let r:=pT pS z.p vM;let v:=pT r z.B0.val<|vC<|w3<|wi<|w3 here;let q:=pT v z.panel<|vC<|w4 vI here;let w:=aB q M;let d:=pT w a<|vC<|w3 qh3;let x:=pT d u vM;let y:=pT x f<|vC<|w3 qh5;let c:=pT y i<|vC<|w3 qh6;let l:=pT c g<|vC<|w3<|pR qh6;let s:=pT l k<|vC<|w3<|pR<|pR qh6;obtain⟨j,e,h⟩:=s.ok
 exact z.qii (f:=f) (g:=g) (u:=u) (i:=i) (k:=k) (M:=M) (a:=a) h.1.1.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.1.2
  h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2 p t b n
lemma Jy{x}(j:z.Size x){g:Advert z.qr}{k}(t:g.Print k){a M u}(b:z.WH M u)(l:(lE z.G.v (g.width a+u/z.n) x)):(z.axis x⊔((z.cable k).image<|z.spool a).image (z.motor.strut M)).dim <= z.base.unit*z.G.res x:=by
 have h:z.heard (z.duet (z.N3 x) k) (z.sL a M) ≤
   z.Z0*(max x (g.width a+u/z.n)+3/(z.n:qt)):=by
  have d:=z.qih (a:=a) (z.XA j) t b (by rw[AC];exact j.1)
  rwa[AC] at d
 have q:=z.Ai (show(lE z.G.v (max x (g.width a+u/z.n)+3/(z.n:qt)) x) by
  have u:=(AlmostLE.refl x).congrMax l;rw[max_self] at u
  have c:z.G.Mod 3:=C1
   ((show z.G.Mod 2 from qb _).pow 2) (by norm_num) (by norm_num)
  have e:=u.add (C5<|(z.nv.shrink<|dcc.mp z.v.range.2).divTiny c).le
  rwa[add_zero] at e)
 have d:=z.size_image (z.mq (z.N3 x) k)<|z.sL a M;rw[<-z.pc,z.unit,<-L3 z.O2.2.2 (z.H8 j)];exact(z.O2.2.2.mul<|z.H8 j).leRes (d.le.trans<|(vz h).trans q)
omit [PrismAPI] [z.qr.OffBook] in
lemma jf{M u}(b:z.cfg.Scoped u (z.cfg.gloss M)):z.WH M u:=by
 (revert b;refine(w6 (aB (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) u) M) _) ?_;intro K b)
 exact K.1.1.2.qkv b
omit [PrismAPI] [z.qr.OffBook] in
lemma Tn:z.WH 1 0:=by
 apply z.jf
 (refine(w6 (aB (aB (aB pS z.p) z.B0.val) z.panel) _) ?_;intro W)
 classical
 letI:DecidableEq (W.1.1.2.L×Arch W.1.1.2.K):=λa b=>Classical.propDecidable (a=b)
 simpa[Glaze.pushZ] using
  (Glaze.Guard.one (I:=W.1.1.2.Rows) (K:=ℝ))
lemma hZ{x}(h:z.Size x):(z.axis x).dim<=z.base.unit*z.G.res x:=(Zone.dim_mono le_sup_left).trans<|z.Jy h (z.XA h) (a:=z.here) z.Tn (by rw[AC,zero_div,add_zero];exact AlmostLE.refl _)
lemma l1:z.axis 0=⊥ := by
 have h:=z.hZ z.size_zero;rw[db7,mul_zero] at h;exact ddp.mp<|vt h<|Zone.dim_nonneg _
end Run
namespace Production.Panel
variable{z:Production}{S:z.Shape}(p:z.Panel S){f g:Flyer z.toScenery}{k l:z.U}
open scoped Classical
lemma through[DeskTheory.Laws z.theater.P](j:f.Print (z.item k).sku z.tix)(s:g.Print (z.item l).sku z.tix)(r:z.Curtained){m:ℕ}(t:0 < m){a:z.Path}{x y:ℝ}(u:f.span a=x)(v:g.span a=y)(q:∀i,i≠a->f.span i=0)(w:∀i,i≠a->g.span i=0)(b:x<=z.dial.width)(c:10<=z.n*z.fold)(d:x<=Real.log m/z.n)(e:y+Real.log m/z.n<=z.dial.width+1/z.n):z.l8 (p.duo k l) (p.zip a a (m•1))=z.l8 (p.duo k l) LinearMap.id:=by
 unfold Production.l8
 apply vW (· / z.GC)
 refine Eq.trans (Flow.Ctx.ent_inj _ ?_) (Flow.Ctx.ent_inj _ ?_).symm
 · have n:=z.stage.n_pos
   change 0<(z.n:ℝ) at n;rw[le_div_iff₀' n] at d;rw[Gate.Dial.width,<-add_div,le_div_iff₀' n,MV,mul_div_cancel₀ _ n.ne'] at e;rw[Gate.Dial.width,le_div_iff₀' n] at b;apply p.qG8 j s r _ _ t λi h=>⟨q i h,w i h⟩
   · rw[u]
     linarith only[d,c]
   rw[u,v,<-le_sub_iff_add_le];exact deG (by linarith only[b,c]) (by linarith only[e,c])
 ·exact z.EF _
end Production.Panel
namespace Run
variable(z:Run)
lemma zT(x)(a)(h:a≠z.here):(z.cube x).width a=0:=by
 rcases z.paths a with ⟨j,rfl⟩|⟨j,rfl⟩
 · rw[Advert.BR,Playhouse.cube,Playhouse.card_x']
   exact λe=>h<|vW z.stepIn e
 · by_cases e:j=0
   · subst j
     rw[Advert.zY,Playhouse.cube,Playhouse.wI]
   ·exact Advert.yY _ e
section
variable[z.qr.OffBook]
lemma Gd:2*z.master+1<=z.A7:=by
 have e:Much StageSize.R.v 1 (StageSize.rolls:Hy ℝ):=(Q_gap (show 300000000<500000000 by decide)).shrink (QS_cmp _).1
 have a:StageSize.R.Mod 2:=qb _;apply le_trans _ z.tape.1;rw[le_div_iff₀ zero_lt_two];exact e.leftDrop (((a.mul z.Z8).add StageSize.R.mod_one).mul a)<|UW _
lemma qU9:2*z.master<=z.A7:=(YZ q3).trans z.Gd
lemma Lh:z.master<=z.A7:=(le_mul_of_one_le_left (zero_le_two.trans z.sE) one_le_two).trans z.qU9
lemma Vd:10<=z.n*z.fold:=by
 have p:0<z.F1:=zero_lt_two.trans_le z.E6;rw[z.weather.2.2.1,inv_pow,<-JJ];apply(le_div_iff₀<|pow_pos p _).mpr
 have a:(10:Hy ℝ)<=z.F1^4:=(show(10:Hy ℝ)<=2^4 by norm_num).trans<|pow_le_pow_left₀ zero_le_two z.E6 _
 refine(GX a<|deK p.le _).trans ?_;rw[<-pow_add];exact z.Hd _
variable[PrismAPI]
abbrev clips(x y:qt):z.Pool z.Double:=z.duet (z.N3 x)<|z.N3 y
open NSA.Tiny NSA.Transfer NSA.ShelfModel
section
variable{j:NSA.ShelfModel.Stage}{P:Sample->Production}
 {S:∀t,(P t).Shape} {F:∀t,(P t).Panel<|S t}
 {i k:z.Ticket} {I K:∀t,(P t).U} {m:qw} {N:Sample->ℕ}
lemma qhK{p:Input}{T:Sample->Frame}{R:p.Reg}{D:∀t,Shape (T t).g}(h:rR j p.f T)(d:rR j R.val D):rR j (q2 (K:=p.knobs) R) (λt=>(LinearMap.id:Shape.Hom (D t) (D t))):=zr<|zm (zm zk h) d
lemma qjv(r:rR j z.p P)(u:rR j z.B0.val S)(hf:rR j z.panel F)(v:rR j i I)(q:rR j k K):rR j (z.heard (z.duet i k)<|q2 (K:=z.feed.knobs) _) (λt=>(P t).l8 ((F t).duo (I t)<|K t) LinearMap.id):=by
 have d:=z.lZ r u hf v q;have h:rR j z.feed.f (λt=>(P t).frame):=zr<|zm zk r
 have l:rR j (q2 (K:=z.feed.knobs) z.Double)
   (λt=>(LinearMap.id:Shape.Hom (F t).Twin (F t).Twin)):=qhK h d.1
 refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) × Production.Shape ρ.1.2)×Production.Ore ρ.1.1.2 ρ.1.2)×ρ.1.1.2.Hom ρ.1.2)
  (s:=λt=>⟨⟨⟨⟨⟨(),P t⟩,(F t).Twin⟩,(F t).Twin⟩,(F t).duo (I t)<|K t⟩,LinearMap.id⟩) ?_
 exact zm (zm (zm (zm (zm zk r) d.1) d.1) d.2) l
open scoped Classical in
lemma qj6(h:rR j z.p P)(hm:rR j m N):rR j (m•(1:z.cfg.intGrid)) (λt=>(N t)•(1:(P t).Beam)):=by
 have e:m•(1:z.cfg.intGrid) = ((by refine(imB1 (aB (aB pS z.p) m) _).pick ?_;exact λt=>t.2•(1:Scenery.Beam t.1.2.toScenery)):z.cfg.intGrid):=by
  refine(w7 (aB (aB pS z.p) m) _) ?_;intro t;apply Matrix.ext;intro i k;simp[Matrix.one_apply]
 rw[e];exact zr<|zm (zm zk h) hm
lemma lb(P:Production)(s:Stamp)(x:ℝ)(B:P.Col):∀i,i≠(Sum.inl 0:P.Path)->(Flyer.single P.toScenery s x 0 B).span i=0:=by
 intro i h;cases i with
 | inl j=>
   have k:j≠0:=λe=>h<|vW Sum.inl e;simp[Flyer.span,Scenery.format,Flyer.single,k]
 | inr j=>simp[Flyer.span,Scenery.format,Flyer.single]
open scoped Classical in
lemma qkt{P:Production}{S:P.Shape}(F:P.Panel S)[DeskTheory.Laws P.theater.P]{i k:P.U}{m:ℕ}{x y:ℝ}{D:Stamp}{B:P.Col}(a:(Flyer.single P.toScenery D x 0 B).Print (P.item i).sku P.tix)(b:(Flyer.single P.toScenery D y 0 B).Print (P.item k).sku P.tix)(h:P.Curtained)(c:0 < m)(w:x<=P.dial.width)(e:10<=P.n*P.fold)(r:x<=Real.log m/P.n)(q:y+Real.log m/P.n<=P.dial.width+1/P.n):P.l8 (F.duo i k) (F.zip (.inl 0) (.inl 0) (m•1))=P.l8 (F.duo i k) LinearMap.id:=by
 exact F.through (a:=.inl 0) a b h c (by simp[Flyer.single,Flyer.span,Scenery.format])
   (by simp[Flyer.single,Flyer.span,Scenery.format]) (lb P D x B) (lb P D y B) w e r q
lemma lV{x:qt}{X:Sample->ℝ}{D:Sample->Stamp}{B:∀t,(P t).Col}(k:rR j z.p P)(hd:rR j (default:Slot) D)(l:rR j x X)(s:rR j (0:z.Col) B)(r:rR j (z.N3 x) I)(p:z.Size x):∀ᶠ t in NSA.base j,(Flyer.single (P t).toScenery (D t) (X t) 0<|B t).Print ((P t).item<|I t).sku (P t).tix:=by have h:rR j (z.cube x) (λt=>Flyer.single (P t).toScenery (D t) (X t) 0<|B t):=zr<|zm (zm (zm (zm (zm zk k) hd) l)<|pz j) s;exact(z.co k h r).mp (z.XA p)
lemma qjB(h:rR j z.p P)(hm:rR j m N):rR j (z.cfg.logSize m) (λt=>Real.log (N t)/(P t).n):=pd (Lift.rep_map Real.log<|phnat hm)<|z.cm h
set_option maxHeartbeats 360000 in
lemma qju{x y:qt}{X Y:Sample->ℝ}{D:Sample->Stamp}{B:∀t,(P t).Col}(i:rR j z.p P)(o:rR j z.B0.val S)(hf:rR j z.panel F)(Q:rR j (z.N3 x) I)(W:rR j (z.N3 y) K)(hm:rR j m N)(E:rR j x X)(R:rR j y Y)(hd:rR j (default:Slot) D)(T:rR j (0:z.Col) B)(Z:z.Size x)(U:z.Size y)(p:0 < m)(V:x<=z.cfg.logSize m)(A:y+z.cfg.logSize m<=z.A7+1/z.n):z.heard (z.clips x y) (z.sL z.here (m•1)) = z.heard (z.clips x y) (q2 (K:=z.feed.knobs) _):=by
 have v:rR j (0:z.view.Pad) (λt=>(0:(P t).Pad)):=zr<|zm zk i;have g:rR j z.here (λt=>(Sum.inl 0:(P t).Path)):=zr<|zm (zm zk i) v;have l:=z.cm i
 have u:rR j z.A7 (λt=>(P t).dial.width):=zr (Γ:=(_:PUnit.{1})×Production) (s:=λt=>⟨(),P t⟩)<|zm zk i
 have f:rR j z.fold (λt=>(P t).fold):=zr (Γ:=(_:PUnit.{1})×Production) (s:=λt=>⟨(),P t⟩)<|zm zk i;have h:=z.qjB i hm;have k:rR j (10:qt) (λ _=>(10:ℝ)):=rep_std j 10
 refine((z.lY i o hf Q W g<|z.qj6 i hm).eq_iff<|z.qjv i o hf Q W).mpr ?_
 filter_upwards [z.lh i,z.lV i hd E T Q Z,z.lV i hd R T W U,(plt (pz j) hm).mp p,(ple E u).mp<|Z.2.trans z.Lh,(ple k<|pm l f).mp z.Vd,(ple E h).mp V,(ple (pa R h)<|pa u<|pd (po j) l).mp A] with t d a b c w e r q
 letI:=d.2.laws;exact qkt (F t) a b d.1 c w e r q
end
lemma qGZ{x y}(d:z.Size x)(g:z.Size y){m:qw}(p:0 < m)(f:x<=z.cfg.logSize m)(e:y+z.cfg.logSize m<=z.A7+1/z.n):z.heard (z.clips x y) (z.sL z.here (m•1)) = z.heard (z.clips x y) (q2 (K:=z.feed.knobs) _):=by
 let s:=pT pS z.p vM;let r:=pT s z.B0.val<|vC<|w3<|wi<|w3 here;let t:=pT r z.panel<|vC<|w4 vI here;let u:=aB t (0:z.Col);let v:=pT u (z.N3 x)<|vC<|w3 qh3;let q:=pT v (z.N3 y)<|vC<|w3 qh4;let w:=pT q m vM;let b:=pT w x vM;let k:=pT b y vM;let l:=pT k (default:Slot) vM;obtain⟨j,c,h⟩:=l.ok
 exact z.qju (x:=x) (y:=y) (m:=m)
  h.1.1.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.1.2
  h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2 h.1.1.1.1.1.1.2 d g p f e
lemma Bj{x y}(k:z.Size x)(l:z.Size y){m:qw}(p:0 < m)(s:x<=z.cfg.logSize m)(r:y+z.cfg.logSize m<=z.A7+1/z.n):z.base.unit*z.G.res x+z.base.unit*z.G.res y<=(z.axis x⊔(z.axis y).image (z.motor.slide m)).dim:=by have h:=z.mq (z.N3 x)<|z.N3 y;have d:=z.size_image h<|z.sL z.here (m•1);have e:=z.size_image h<|q2 (K:=z.feed.knobs) _;rw[z.qGZ k l p s r] at d;have j:=d.trans e.symm;rw[z.pc,dcx,duet,z.cH (z.dA (z.N3 x)) (z.dA (z.N3 y)),Zone.dim_prod] at j;apply(qa (z.qMU k)<|z.qMU l).trans;exact(deA.mpr j).ge
end
variable[PrismAPI][z.qr.OffBook]
lemma yF{x}(h:z.Size x):(z.axis x).dim=z.base.unit*z.G.res x:=by
 have e:z.cfg.logSize 1=0:=by
  (refine(w6 (aB pS z.p) _) ?_;intro _);simp
 have j:=z.Bj z.size_zero h (m:=1) (by(refine(w6 pS _) ?_;rintro _);norm_num) e.ge (by
  rw[e,add_zero]
  exact(h.2.trans z.Lh).trans (YZ<|qd q3 z.np.le))
 rw[z.l1,db7,mul_zero,zero_add,bot_sup_eq] at j;exact vt (z.hZ h)<|j.trans (Zone.dim_image_le ..)
lemma bc{y}(h:z.Size y){g:Advert z.qr}{k}(t:g.Print k){a M u}(b:z.WH M u)(c:(lE z.G.v (g.width a+u/z.n) y)):((z.cable k).image<|z.spool a).image (z.motor.strut M)<=z.axis y:=by rw[<-sup_eq_left];refine(dbw le_sup_left ?_).symm;rw[z.yF h];exact z.Jy h t b c
lemma KZ{x y}(h:z.Size x)(j:z.Size y){M u}(b:z.WH M u)(c:(lE z.G.v (x+u/z.n) y)):(z.axis x).image (z.motor.strut M)<=z.axis y:=z.bc j (z.XA h) b (by rw[AC];exact c)
lemma LZ{x y}(j:z.Size x)(k:z.Size y)(c:(lE z.G.v x y)):z.axis x<=z.axis y:=by
 have h:=z.KZ j k z.Tn (by rw[zero_div,add_zero];exact c)
 rwa[z.motor.strut_one,dcx] at h
lemma star_on:z.Starry where
 dims:=z.yF
 widen:=z.LZ
 sheath fit t a:=by
  have h:=z.bc (fit.qV a) t (a:=a) z.Tn (by rw[zero_div,add_zero];exact .refl _)
  rwa[z.motor.strut_one,dcx] at h
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Rep-> rR
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open RankCircuits Square NSA Pin21 Growth HX ScaleSeq Gate Gems FQ
open scoped Performance
namespace Run
variable(z:Run)
variable[PrismAPI][z.qr.OffBook]
omit [PrismAPI] [z.qr.OffBook] in
lemma j6{x}(h:0<=x/\x<=z.cfg.bar):z.Size x:=by change 0<=x/\x<=z.bar at h;exact⟨h.1,h.2.trans z.PZ⟩
lemma jS:ScopeLaw (t:=z.sheets) z.motor where
 image_strut b hx hy c:=by
  rw[z.iI hx,z.iI hy]
  exact z.KZ (z.j6 hx.strip) (z.j6 hy.strip)
   (z.jf b) c
open NSA.Tiny NSA.Transfer NSA.ShelfModel
open NSA.Transfer.Prog in
lemma qkr{z:Params}{j:NSA.ShelfModel.Stage}{k:Sample->StationField}{L:Sample->Type}{u:∀i,Kit (k i).K}{A:z.mat}{v:∀i,Matrix (L i) (L i) (k i).K}(h:Rep j z.k k)(l:Rep j z.L L)(hu:Rep j z.kit u)(s:Rep j A v)(hf:∀i,Finite<|L i):Rep j (z.table A) (λi=>letI:=hf i;letI:=vl<|L i;(u i).table<|v i):=by
 unfold Params.table
 refine rep_read {ρ:(ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K) × Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K // Finite ρ.1.1.2} _ _ _ _ _
  (λi=>⟨⟨⟨⟨⟨(),k i⟩,L i⟩,u i⟩,v i⟩,hf i⟩) ?_
 refine models_assumeProof ((ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K) × Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (λρ=>Finite ρ.1.1.2) _ _ _
  (λi=>⟨⟨⟨⟨(),k i⟩,L i⟩,u i⟩,v i⟩) hf ?_
 exact zm (zm (zm (zm zk h) l) hu) s
open NSA.Transfer.Prog in
lemma qj9{j:NSA.ShelfModel.Stage}{P:Sample->Production}{S:∀t,(P t).Shape}{F:∀t,(P t).Panel<|S t}{A:z.cfg.mat}{X:∀t,Matrix (P t).L (P t).L (P t).K}(w:rR j z.p P)(x:rR j z.B0.val S)(hf:rR j z.panel F)(ha:rR j A X)(y:z.cfg.OK A):z.WH (z.cfg.table A) (NF.ht A+2*z.cfg.overhead):=by
 have h:Rep j (pH z.p) (λi=>(P i).toScenery):=zr<|zm zk w;have r:Rep j z.cfg.k (λi=>(P i).toStationField):=zr<|zm zk h;have l:Rep j z.cfg.L (λi=>(P i).L):=zt<|zm zk h;have v:Rep j z.cfg.kit (λi=>(P i).kit):=zr<|zm zk h;have ht:=qkr (z:=z.cfg) r l v ha λi=>inferInstance
 have q:Rep j z.cfg.overhead (λi=>(P i).kit.surcharge):=zr (Γ:=(ρ:(_:PUnit.{1})×StationField)×Kit ρ.2.K)
  (s:=λi=>⟨⟨(),(P i).toStationField⟩,(P i).kit⟩)<|zm (zm zk r) v
 have u:Rep j (2:qt) (λ _=>(2:ℝ)):=rep_std j 2;refine(z.li w x hf ht<|pa (NF.rep_ht r l l ha)<|pm u q).mpr ?_;refine((NF.rep_OK r l l ha).mp y).mono ?_;intro i hi;have e:vl (P i).L=(inferInstance:Fintype (P i).L):=HV _ _;rw[e];exact(F i).Lv hi
lemma qgF{x y}(w:z.Size x)(d:z.Size y){A}(ok:z.cfg.OK A)(c:(lE z.cfg.sharp.v (x+z.cfg.ht A) y)):(z.axis x).image (z.base.track A)<=z.axis y:=by
 rw[<-z.motor.strut_table ok]
 have b:z.WH (z.cfg.table A) (NF.ht A+2*z.cfg.overhead):=by
  let k:=pT pS z.p vM;let l:=pT k z.B0.val<|vC<|w3<|wi<|w3 here;let r:=pT l z.panel<|vC<|w4 vI here;let q:=aB r A;obtain⟨j,s,h⟩:=q.ok;exact z.qj9 h.1.1.1.2 h.1.1.2 h.1.2 h.2 ok
 apply z.KZ w d b;rw[add_div];change(lE z.cfg.sharp.v (x+(z.cfg.ht A+2*z.cfg.overhead/z.cfg.n)) y);have u:=z.nv.shrink<|dcc.mp z.v.range.2;have o:=z.cfg.overhead_mod.2.mono<|z.cfg.ur.le.trans z.cfg.rG.le;have t:=u.divTiny<|(show z.G.Mod 2 from qb _).mul o;apply c.absorb (C5 t).le;exact le_of_eq (by ring)
end OAI.NumberTheory.EllipticRank.Casting.Run
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA Pin21
abbrev w1{A:Obj}(a:A){B:Obj}(b:B){C:Obj}(c:C){D:Obj}(d:D)(u0:Image start A:=by exact im _ _)(u1:Image (ad start a u0) B:=by exact im _ _)(u2:Image (ad (ad start a u0) b u1) C:=by exact im _ _)(u3:Image (ad (ad (ad start a u0) b u1) c u2) D:=by exact im _ _):=(ad (ad (ad (ad start a u0) b u1) c u2) d u3)
abbrev w2{A:Obj}(a:A){B:Obj}(b:B){C:Obj}(c:C){D:Obj}(d:D){E:Obj}(e:E){F:Obj}(f:F)(u0:Image start A:=by exact im _ _)(u1:Image (ad start a u0) B:=by exact im _ _)(u2:Image (ad (ad start a u0) b u1) C:=by exact im _ _)(u3:Image (ad (ad (ad start a u0) b u1) c u2) D:=by exact im _ _)(u4:Image (ad (ad (ad (ad start a u0) b u1) c u2) d u3) E:=by exact im _ _)(u5:Image (ad (ad (ad (ad (ad start a u0) b u1) c u2) d u3) e u4) F:=by exact im _ _):=(ad (ad (ad (ad (ad (ad start a u0) b u1) c u2) d u3) e u4) f u5)
end
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Rep-> rR
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square NSA
section
open Pin21 Growth HX ScaleSeq Gate Gems FQ
open scoped Performance
namespace Run
variable(z:Run)
section
variable[PrismAPI][z.qr.OffBook]
open NSA.Tiny NSA.Transfer NSA.ShelfModel
lemma qgA{x y}(r:z.Size x)(t:z.Size y){m:qw}(p:0 < m)(e:(eG z.G.v (z.cfg.logSize m) x)):(z.axis x).dim+(z.axis y).dim <= (z.axis x⊔(z.axis y).image (z.base.track<|z.cfg.natMat m)).dim:=by
 let w:=min x<|z.cfg.logSize m
 have j:(eG z.G.v w x):=by
  have v:=(AlmostLE.refl x).congrMin e.symm.le;rw[min_self] at v;exact(vz (dcB ..)).antisymm v
 have h:z.Size w:=by
  have l:=(z.cfg.ht_nonneg _).trans<|z.cfg.ht_natMat m;exact⟨le_min r.1 l,(dcB ..).trans r.2⟩
 have s:z.axis w=z.axis x:=vt (z.LZ h r j.le)<|z.LZ r h j.symm.le;rw[<-s,z.yF h,z.yF t,<-z.motor.slide_track]
 exact z.Bj h t p (dck ..) (by
  have k:=(Much.tinyBound e).2;have v:=qd q3 z.np.le
  linarith only[z.Gd,k,v,r.2,t.2])
end
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Pin21.adB1-> aB,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,HX.Knobs.prod-> vq,HX.Knobs.id-> q2
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits Square Gate Gems FQ
section
open NumberField WPrism DeskTheory
section
open RankCircuits.Flow (Test)
namespace Scenery
variable(z:Scenery){p:Nat.Primes}(A:z.Port p)
 {I T:Type} [Finite I] [Finite T] (X:A.Land I) {α:Type}
lemma Vf(v h)(x:α->T->z.Tape I)(f:ℝ->ℝ):(z.klaxon A X v h x).retime f=z.klaxon A X v (f h) x:=by simp only[klaxon,Scanner.scan,Ray.radio,Test.sum_retime];rfl
end Scenery
namespace Production
local instance sgMod138 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable(P:Production){p:Nat.Primes}(A:P.Port p)
 {I T:Type} [Finite I] [Finite T] {R:P.Shape} {r:Voice R}
abbrev PA(T I:Type)(r:Voice R):=r.Band →+ (T->P.Tape I)
variable(f:P.PA T I r)(X:A.Land I)
def ya:P.frame.Cmd r | ⟨⟨q,v⟩,_⟩=>if e:p=q then (e ▸ (λw=>P.klaxon A X w 0 f):FinEmb P.K q->Sheet P.scene q r.Band) v else 0
lemma y2(h:P.qbn):P.frame.Valid (P.ya A f X):=by
 rintro⟨⟨q,v⟩,j⟩
 by_cases e:p=q
 · subst q
   simp[ya];refine⟨P.qLR A X v 0 f,P.qLS A X v 0 f, ?_⟩;refine Qualified.sum λ _ _=>Qualified.sum λ _ _=>Qualified.sum λ _ _ u m=>?_;cases Test.mem_probe.mp m;exact h _ _ rfl
 ·simp[ya,e]
abbrev tC(x:P.Ore R)(f:P.PA T I r):=f ∘ (r.code ∘ P.call x)
lemma Lo(h:p∈P.primes)(v:FinEmb P.K p):P.ya A f X (P.emb h v)=P.klaxon A X v 0 f:=by simp[ya,show(P.emb h v).val=⟨p,v⟩ from rfl];rfl
lemma EX(h:p∈P.primes)(x:P.Ore R)(v:FinEmb P.K p):P.L4 x (P.ya A f X) v=P.klaxon A X v P.I2 (P.tC x f):=by simp only[L4];simp[h,Lo];change(((P.klaxon A X v 0 f).shift _).retime _).pull _=_;rw[Scenery.Wf,zero_add,Scenery.Vf,vs,Scenery.yU]
lemma h7(h:p∈P.primes)(x:P.Ore R):P.fee x p (P.ya A f X)= P.f8 p (λv=>P.R9 A X v (P.floor x)<|P.tC x f):=by unfold fee;simp_rw [P.EX _ f X h];rfl
end Production
namespace Scenery
variable(z:Scenery){p:Nat.Primes}(A:z.Port p)
 {I T:Type} [Finite I] [Finite T]
omit [Finite I]in
lemma zkO(j:ℕ)(v):z.b4 A (A.crates j I) v = (z.horn A v).pad j (I×Arch z.K):=by funext i;let c:A.Chip:=⟨v,i⟩;rw[b4,Atlas.crates,c.P.trace_crate ⟨j,c.D.d⟩,Pane.flat_plinth];rfl
variable[Laws z.theater.P]
lemma qnR{w:ℝ}{j:ℕ}(u:j<=A.k)(q:w+2<=j*ell p){s c x}(h:z.Focus (T:=T) (I:=I) s w c x){α:Type}(g:c.Ω->α)(v:FinEmb z.K p):Pays c v (z.klaxon A (A.crates j I) v z.I2 x) (Test.exact z.I2 g) 0:=by
 let:=vl T;let:=vl I;rw[Tf,z.zkO]
 let t(a:T):Sheet z.scene p c.Ω:=Test.exact z.I2 (digit p j ∘ (λi=>x i a))
 have l:0<=z.I2:=by
   unfold I2;have:=z.depth_fit.1;positivity
 letI afLaws:RankCircuits.Flow.Laws z.theater.P.flow:=Grading.laws (P:=z.theater.P);refine @Pays.smaller _ _ _ _ _ z.theater.P c v afLaws _ _ _ _ (@Pays.gratis _ _ _ _ _ z.theater.P c v afLaws _ _ t (λa=>?_) Finset.univ) (Test.exact_le.mpr ?_)
 · apply @Pays.enlarge _ _ _ _ _ z.theater.P c v afLaws _ _ _ _ (@Scanner.pad_free _ _ _ _ _ _ _ _ _ _ _ (z.horn A v) _ _ _ _ z.theater.P c v afLaws (‹Laws z.theater.P›.toProbing) (A.fits v _) l (λi=>x i a) j u)
   exact Test.le_total (λb=>(z.horn A v).scan _ (λi=>x i b) _) _
 · intro i k ag
   refine vW g<|h.inj (funext λa=>funext λr=>Tin.mod_inj ?_ (congrFun (ag.eq<|Test.le_total t a) r));apply(abs_sub _ _).trans_lt;apply(qa (h.box i a r)<|h.box k a r).trans_lt
   suffices Real.exp (w+2)<=(↑(p.val^j:ℕ):ℝ) by
    refine lt_of_lt_of_le ?_ this;rw[Real.exp_add];nlinarith[Real.exp_pos w,Real.add_one_le_exp 2]
   apply(Real.exp_le_exp.mpr q).trans;rw[Real.exp_nat_mul,WPrism.ell,Real.exp_log<|prime_pos p,Nat.cast_pow]
end Scenery
namespace Production
local instance sgMod228 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
local instance sgMod228b (P:Production) (S:P.Shape):Module P.frame.g.𝕜 S.Sig:=S.mod
variable(P:Production){p:Nat.Primes}{R:P.Shape}{r:Voice R}
lemma mA(h:p∈P.primes){S}(g:R.Hom S)(x:P.Ore R)(v:FinEmb P.K p):P.L4 x (P.frame.tap r g) v=Test.exact P.I2 (P.hear x g):=by
 simp[L4,h];unfold FQ.Frame.tap
 rw[Test.exact_shift,Test.exact_retime,Test.exact_pull,zero_add,vs];apply vW<|Test.exact _;funext i a;change g (r.cast (r.code<|P.call x i) a)=_;rw[Voice.cast_code]
variable[Laws P.theater.P]
lemma zzo(l:p∈P.primes){A:P.Port p}{T I:Type}[Finite I][Finite T]{x:P.Ore R}{f:P.PA T I r}{j:ℕ}{w}(t:j<=A.k)(u:w+2<=j*ell p){s}(h:P.Focus s w (P.floor x) (P.tC x f)):P.gB x p (P.ya A f<|A.crates j I) (P.frame.tap r LinearMap.id):=by
 intro v
 erw [P.mA l (r:=r) (S:=R) LinearMap.id x v,P.EX _ _ _ l]
 exact P.qnR _ t u h _ v
end Production
namespace Scenery
variable(z:Scenery){p:Nat.Primes}(A:z.Port p)
 {I:Type} (d:A.Chip->ℕ) {X:A.Land I}
open Atlas
lemma zkQ(c:A.Chip)(y):y∈z.b4 A ((time d).pull X) c.v c.i ↔ c.P.u^d c•y∈z.b4 A X c.v c.i:=by
 obtain⟨x,rfl⟩:=(xray z.kit.b).surjective y;rw[b4,b4,<-map_smul,xray_flat,xray_flat]
 change c.P.U^d c•c.P.push x∈X c ↔
  c.P.push (c.P.u^d c•x)∈X c
 rw[<-map_smul];congr! 2;change(algebraMap _ _ c.P.u)^d c•x=_;rw[<-map_pow,algebraMap_smul]
open Spectrum
lemma qA0(v){a:ℝ}(ha:0<=a):(z.horn A v).Fits (z.I2-a):=λi=>(dae (dcj _ ha) (A.g.cell i).pos'.le).trans<|A.fits v z.wf i
lemma n0[Fintype I](h:A.sea I<=X){α:Type}(v)(w:World z.scene p α)(x:α->I×Arch z.K->ℤ):let M:=z.horn A v
  M.Reads (z.I2) w x (z.b4 A ((time d).pull X) v)↔
   ∀i,∀r∈(M.ray i).D.dual (z.b4 A X v i),(A.P v).u^d ⟨v,i⟩•r∈(M.ray i).hears (z.I2) w x:=forall_congr' λi=>Pane.turn _ (z.oW A h v i)
  (Ray.hear_floor _ (A.fits v z.wf i) w x) _<|z.zkQ A d ⟨v,i⟩
variable[Laws z.theater.P]{c:z.E7}[Fintype I]{T:Type}[Finite T]
lemma checks{v b}(h:(z.horn A v).Fits b)(x:c.Ω->T->z.Tape I)(X:A.Land I):Checks c v (z.klaxon A X v b x) (λw=>∀j,(z.horn A v).Reads b w (λi=>x i j)<|z.b4 A X v):=by let:=vl T;rw[Tf];letI afLaws:RankCircuits.Flow.Laws z.theater.P.flow:=Grading.laws (P:=z.theater.P);exact @Checks.sum _ _ _ _ _ z.theater.P c v afLaws _ _ _ _ λj=> @Scanner.checks _ _ _ _ _ _ _ _ _ _ _ (z.horn A v) _ _ _ _ z.theater.P c v afLaws h _ _
end Scenery
namespace Production
local instance sgMod301 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable(P:Production){p:Nat.Primes}(A:P.Port p)
 {R:P.Shape} {r:Voice R}
 {I T:Type} [Finite I] [Finite T] (x:P.Ore R) (f:P.PA T I r)
abbrev delay(t:P.frame.Cmd r)(a:ℝ):P.frame.Cmd r:=λv=>(t v).shift (-a)
lemma Ez(h:p∈P.primes)(X:A.Land I)(a:ℝ)(v:FinEmb P.K p):P.L4 x (P.delay (P.ya A f X) a) v = P.klaxon A X v (P.I2-a*P.n) (P.tC x f):=by
 simp[L4,h,delay,Lo];change((((P.klaxon A X v 0 f).shift (-a)).shift _).retime _).pull _=_
 rw[Test.shift_shift,Scenery.Wf,zero_add,Scenery.Vf,neg_add_eq_sub,vs,sub_mul,Scenery.yU]
variable[Laws P.theater.P](hp:p∈P.primes)
 (d:A.Chip->ℕ) {a:ℝ} {X:A.Land I} (h:A.sea I<=X) (ha:0<=a*P.n)
include hp h ha
lemma qsb(l:∀c:A.Chip,a*P.n*c.cell.b<=d c*c.P.μ):P.gB x p (P.delay (P.ya A f X) a) (P.ya A f<|(Atlas.time d).pull X):=by
 let:=vl I;intro v;rw[P.Ez _ _ _ hp,P.EX _ _ _ hp]
 refine(P.checks A (P.qA0 A v ha) _ _).implies
  (P.checks A (A.fits v P.wf) _ _) λw k j=>?_
 exact(P.n0 A d h v w _).mpr λi _ hr=>Ray.played_lo _ ha (l ⟨v,i⟩)<|k j i hr
lemma qsa(l:∀c:A.Chip,d c*c.P.μ<=a*P.n*c.cell.a):P.gB x p (P.ya A f<|(Atlas.time d).pull X) (P.delay (P.ya A f X) a):=by
 let:=vl I;intro v;rw[P.Ez _ _ _ hp,P.EX _ _ _ hp]
 refine(P.checks A (A.fits v P.wf) _ _).implies
  (P.checks A (P.qA0 A v ha) _ _) λw k j i _ hr=>?_
 exact Ray.played_hi _ ha (l ⟨v,i⟩)
  ((P.n0 A d h v w _).mp (k j) i _ hr)
end Production
end
section
open DeskTheory.Proof
namespace Production
local instance sgMod351 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable(P:Production){p:Nat.Primes}
abbrev BU(I:Type):ℝ:=Nat.card I/(Nat.card P.L:ℝ)
def iY(A:P.Port p){I}(X Y:A.Land I):ℝ:=(∑ v,wt P.K*A.fee X Y v)/P.rent
lemma dial_add(a b:FinEmb P.K p->ℝ):P.f8 p (λv=>a v+b v)=P.f8 p a+P.f8 p b:=by simp only[f8,dch,Finset.sum_add_distrib,add_div]
lemma Yz(x:ℝ):P.f8 p (λ _=>P.I2*x)=2*P.bar*(x/P.GC):=by unfold f8 Scenery.I2 GC Stage.Z;rw[<-deu,Atlas.wt_total,dbr];have n:(P.n:ℝ)≠0:=P.stage.n_pos.ne';change _/(_*(P.n:ℝ))=_;field_simp
namespace Panel
variable{P}{S:P.Shape}(F:P.Panel S)
abbrev Seats:=F.T×P.Seat P.shard
abbrev count:ℝ:=Nat.card F.T
def xD:P.nC F.Seats:=λi=>P.aperture i.2
lemma stopMass:P.stopMass F.xD=F.count*P.xF P.shard:=by rw[Scenery.stopMass,FSum.prod];simp only[xD,FSum.const];rfl
lemma taper(I):P.taper F.xD I/P.GC=F.count*P.BU I/P.n:=by
 rw[GC,<-P.VR,Scenery.par,<-P.rows,Scenery.taper,stopMass];simp only[Scenery.Rows,Nat.card_prod,Nat.cast_mul,BU];have a:=(P.Rt P.shard).ne'
 have k:(Nat.card (Arch P.K):ℝ)≠0:=by
  rw[Nat.card_eq_fintype_card,NumberField.Embeddings.card];exact_mod_cast Module.finrank_pos.ne'
 field_simp
lemma d5(A:P.Port p){I}(X Y:A.Land I):P.f8 p (λv=>P.stopMass F.xD*P.charge A X Y v)= F.count*P.iY A X Y:=by
 unfold f8
 simp_rw [mul_left_comm (wt P.K)<|P.stopMass F.xD]
 rw[<-dew,<-P.qgh,iY,stopMass];change(_*_*(∑ v,wt P.K*A.fee X Y v))/_=_;rw[dbd F.count,mul_div_assoc,mul_div_mul_left _ _ (P.Rt _).ne']
variable{R:P.Shape}{r:Voice R}{I:Type}[Finite I]
lemma zNw[Spectrum.WAPI][Laws P.theater.P](E:Estate P.desk){w}(k:0<=w){x:P.Ore R}{f:P.PA F.Seats I r}(h:P.Focus F.xD w (P.floor x) (P.tC x f))(l:p∈P.primes){A:P.Port p}{X:A.Land I}(s:A.sea I<=X):P.fee x p (P.ya A f X)≤ F.count*P.iY A X (A.earth I)+ 2*P.bar*(8*(F.count*P.BU I/P.n))∧ P.fee x p (P.ya A f<|A.sea I)≤ P.fee x p (P.ya A f X)+ F.count*P.iY A (A.sea I) (X⊓A.earth I)+ 2*P.bar*((w+8)*(F.count*P.BU I/P.n)-P.l8 x LinearMap.id):=by
 have:Flow.Laws P.script.P.flow:=DeskTheory.Proof.Kit.flow_laws P.script.kit
 have j:P.l8 x LinearMap.id = (P.floor x).ent (P.tC x f)/P.GC:=by
   rw[l8,Flow.Ctx.ent_inj _ h.inj,Flow.Ctx.ent_inj];exact P.EF x
 rw[P.h7 _ _ _ l,P.h7 _ _ _ l];have u:=zBu _ E k h s;constructor
 · apply(P.kc λv=>(u v).1).trans_eq
   rw[P.dial_add,F.d5,P.Yz,mul_div_assoc 8,F.taper]
 · apply(P.kc λv=>(u v).2).trans_eq
   rw[P.dial_add,P.dial_add,F.d5,P.Yz,sub_div,mul_div_assoc,F.taper,j]
end Production.Panel
end
open Spectrum
section
open RankCircuits.Flow (Test)
namespace Production
local instance sgMod431 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
abbrev qAD{F:Flow}(c:Flow.Ctx F):Fintype c.Ω:=vl _
scoped instance floorFinite (P:Production) {R:P.Shape} (x:P.Ore R):Fintype (P.floor x).Ω:=qAD<|P.floor x
variable(P:Production){p:Nat.Primes}(A:P.Port p){R:P.Shape}
structure Trial(x:P.Ore R)(T:Type) where
 c:A.Chip
 w:World P.scene p (P.floor x).Ω
 t:Sheet P.scene p (P.floor x).Ω
 att:Attest (P.floor x) c.v t w
 hue:(P.floor x).Ω->c.P.R
 mem:hue∈((P.horn A c.v).ray c.i).palette P.I2 w
 seat:T
variable{P A}{x:P.Ore R}{I T:Type}{r:Voice R}
namespace Trial
variable(D:P.Trial A x T)
def Sees(a:P.frame.Cmd r):=∀q∈P.L4 x a D.c.v,q∈D.t
lemma cc(a b:P.frame.Cmd r):D.Sees (a+b)↔D.Sees a/\D.Sees b:=by
 unfold Sees;rw[hK];constructor
 · intro h
   exact⟨λq m=>h q<|Test.mem_add.mpr (.inl m),λq m=>h q<|Test.mem_add.mpr (.inr m)⟩
 · rintro⟨h,g⟩ q m
   exact(Test.mem_add.mp m).elim (h q) (g q)
def val(y:(P.floor x).Ω->T->I->𝓞 P.K):D.c.Vec I:=D.c.P.blend D.hue λi=>y i D.seat
end Trial
variable[Fintype I]{X:A.Land I}
variable(P) in
lemma reads(h:A.sea I<=X)(y:(P.floor x).Ω->I->𝓞 P.K)(v:FinEmb P.K p)(w:World P.scene p (P.floor x).Ω):(P.horn A v).Reads P.I2 w (P.kit.coord I ∘ y) (P.b4 A X v)↔ ∀i,∀hue∈((P.horn A v).ray i).palette P.I2 w,(A.P v).blend hue y∈X ⟨v,i⟩:=by
 refine forall_congr' λi=>?_
 have j:=Ray.hears_iff ((P.horn A v).ray i) (A.fits v P.wf i)
  (P.oW A h v i) w (P.kit.coord I ∘ y)
 refine j.trans (forall_congr' λhue=>forall_congr' λ _=>?_)
 rw[show(P.kit.coord I ∘ y)=λa=>stave P.kit.b (y a) by
  ext;simp[Kit.coord,stave]]
 rw[Scenery.b4,<-(A.P v).ink_coord,xray_flat];rfl
variable[Finite T]{S:P.Shape}{s:Voice S}
 {g:R.Hom S} {a:P.frame.Cmd r} {f:P.PA T I s}
variable(P) in
abbrev pC(x:P.Ore R)(g:R.Hom S)(f:P.PA T I s):=λi j=>(P.kit.coord I).symm<|f (s.code<|P.hear x g i) j
variable(hp:p∈P.primes)
include hp
lemma Relay.klaxon(e:P.Relay g a (P.ya A f X))(x:P.Ore R)(v:FinEmb P.K p):P.L4 x a v=P.klaxon A X v P.I2 (λi j=>P.kit.coord I<|P.pC x g f i j):=by
 simp only[pC,AddEquiv.apply_symm_apply];rw[e.heard hp,Lo];change(((P.klaxon A X v 0 f).shift _).retime _).pull _=_
 rw[Scenery.Wf,zero_add,Scenery.Vf,vs,Scenery.yU];rfl
variable[Laws P.theater.P](h:A.sea I<=X)
include h
lemma Relay.sees(e:P.Relay g a (P.ya A f X))(D:P.Trial A x T)(k:D.Sees a):D.val (P.pC x g f)∈X D.c:=by
 rw[Trial.Sees,e.klaxon hp]at k;have j:=(P.checks A (A.fits _ P.wf) _ _).forces D.att k D.seat
 exact(P.reads h (P.pC x g f · D.seat) _ _).mp j _ _ D.mem
lemma Relay.free(e:P.Relay g a (P.ya A f X))(b:P.frame.Cmd r)(l:∀D:P.Trial A x T,D.Sees b->D.val (P.pC x g f)∈X D.c):P.gB x p b a:=by
 have:Probing P.script.P:=(‹Laws P.theater.P›).toProbing;intro v;obtain⟨w,k⟩:=attest (P.floor x) v<|P.L4 x b v;rw[e.klaxon hp]
 refine(P.checks A (A.fits v P.wf) _ _).free k (λj=>(P.reads h (P.pC x g f · j) v w).mpr λi hue hm=>?_)
 exact l ⟨⟨v,i⟩,w,_,k,hue,hm,j⟩ λ _=>id
end Production
end
open Atlas.Chip
namespace Production.Trial
variable{P:Production}{p:Nat.Primes}{A:P.Port p}
 {R:P.Shape} {x:P.Ore R} {T:Type}
 (D:P.Trial A x T)
abbrev ray:=(P.horn A D.c.v).ray D.c.i
lemma post[PrismAPI]{s:Stamp}(l:s.b<=P.bar)(k:P.Safe s D.c)(i:(P.floor x).I){u:Gal(P.K/ℚ)}{f:((P.floor x).desk i).1->𝓞 P.K}(tag:∀r,((P.floor x).desk i).2.Tagged (Frost.entry P.n (P.qAp s r) u) f):(D.c.room s).Posted D.ray D.w u (f ∘ (P.floor x).sym i):=by
 unfold Cabin.Posted Cabin.beta B
 by_cases t:D.c.Lit s
 · obtain⟨r,y⟩:=k t
   let j:=D.ray.c.scale<|rho p (D.c.room s).j
   have h:A.g.At (P.qAp s r).toBand D.c.i (D.c.room s).j:=by
    rw[slot_lap t l,lap_of_sub (P.qAr r) y];exact Mesh.lap_at y
   rw[room_on t,wave_tag]
   exact((D.att.carry i).comp f).tag (D.ray.E.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩<|tag r ⟨p,D.c.v⟩ _ _ h
 ·simp[room_off t]
end Production.Trial
end
section
open NSA Pin21 Growth HX ScaleSeq
section
open scoped Performance
namespace Production
local instance sgMod557 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable(P:Production){R:P.Shape}
abbrev delta(R:P.Shape):(R.prod R).Hom R:=LinearMap.fst ..-LinearMap.snd ..
def RI(r:FQ.Voice R)(a:(R.prod R).Label):=r.code (λi=>(a i).1)-r.code (λi=>(a i).2)
def gT(x:P.Ore R)(r:FQ.Voice R):=∀a b,P.hear (x.prod x) (P.delta R) a=P.hear (x.prod x) (P.delta R) b → P.RI r (P.call (x.prod x) a)=P.RI r (P.call (x.prod x) b)
lemma zzi[DeskTheory.Laws P.theater.P]{x}{r:FQ.Voice R}(h:P.Plain (x.prod x))(a:P.gT x r){w}(j:P.frame.Good w):P.frame.joint x r w<=P.l8 (x.prod x) (P.delta R):=by have e:P.frame.joint x r w = P.reader.fresh ⟨(x.prod x).ctx,none,0,.exact 1 (P.RI r)⟩ w:=((P.reader.blanket w).reindex ((x.prodView x).map P.frame.C.offer) none 0 (.exact 1 (λu=>r.code u.1-r.code u.2))).symm;rw[e,P.cold h j];exact daA ((P.floor _).ent_mono a) (P.stage.E_pos _).le
end Production
namespace Run
variable(z:Run)
abbrev Horn:=z.feed.Voices
section
variable{R:z.feed.sig.Wire}
def gT(x:z.Pool R)(r:z.Horn R):=(Pin21.pred (let g1:=pT pS z.qr.1 vM;
 let g2:=pT g1 R.1<|vC<|w3<|wi<|w3 here;let g3:=pT g2 x<|vC<|w4 (wi<|w3 vI) here;let g4:=pT g3 r<|vC<|w4 (wi<|w3 vJ) vI;
 g4) (λR=>Production.gT R.1.1.1.2 R.1.2 R.2))
open NSA.Tiny NSA.Transfer NSA.ShelfModel Filter
local instance sgModClear (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
private lemma jj{x:z.Pool R}{r:z.Horn R}{w:Oracle.Worlds}{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A:∀i,(P i).Shape}{X:∀i,(P i).Ore<|A i}{V:∀i,Voice<|A i}{W:Sample->Oracle.World}(y:rR j z.p P)(ha:rR j R.val A)(c:rR j x X)(hv:rR j r V)(n:rR j w W)(a:z.gT x r)(b:Pin21.pred (aB (aB (aB pS z.p) (vq (K:=z.feed.knobs) R R).val)<|z.combine x x) (λR=>Production.Plain R.1.1.2 R.2))(s:Pin21.pred (aB pS z.p) (λ(ρ:(_:Unit)×Production)=>Score ρ.2.theater.P ρ.2.K0))(o:z.feed.Good w):z.feed.joint x r w<=z.heard (z.combine x x) (Knobs.fst ..-Knobs.snd ..):=by
 have h:rR j z.feed.f (λi=>(P i).frame):=zr<|zm zk y;have m:=z.qgx h ha ha c c
 have l:rR j (Knobs.fst (K:=z.feed.knobs) R R)
   (λi=>(LinearMap.fst .. : ((A i).prod<|A i).Hom (A i))):=by
  refine zr (Γ:=(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),(P i).frame⟩,A i⟩,A i⟩) ?_
  exact(zm (zm (zm zk h) ha) ha)
 have k:rR j (Knobs.snd (K:=z.feed.knobs) R R)
   (λi=>(LinearMap.snd .. : ((A i).prod<|A i).Hom (A i))):=by
  refine zr (Γ:=(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),(P i).frame⟩,A i⟩,A i⟩) ?_
  exact(zm (zm (zm zk h) ha) ha)
 have d:rR j (Knobs.fst (K:=z.feed.knobs) R R-Knobs.snd ..)
   (λi=>(P i).delta<|A i):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨(),(P i).frame⟩,(A i).prod<|A i⟩,A i⟩,LinearMap.fst ((P i).stage.g (P i).shard).𝕜 (A i).Sig (A i).Sig⟩,LinearMap.snd ((P i).stage.g (P i).shard).𝕜 (A i).Sig (A i).Sig⟩) ?_
  exact(zm (zm (zm (zm (zm zk h) m.1) ha) l) k)
 have t:rR j (z.feed.joint x r) (λi=>(P i).frame.joint (X i)<|V i):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C ρ.2)×Voice ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨(),(P i).frame⟩,A i⟩,X i⟩,V i⟩) ?_
  exact(zm (zm (zm (zm zk h) ha) c) hv)
 have e:rR j (z.heard (z.combine x x) (Knobs.fst ..-Knobs.snd ..))
   (λi=>(P i).l8 ((X i).prod<|X i)<|(P i).delta<|A i):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Shape (ρ.1.2.frame).g)×Bundle (ρ.1.1.2.frame).C ρ.1.2)×ρ.1.1.2.Hom ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨(),P i⟩,(A i).prod<|A i⟩,A i⟩,(X i).prod<|X i⟩,(P i).delta<|A i⟩) ?_
  exact(zm (zm (zm (zm (zm zk y) m.1) ha) m.2) d)
 have u:Tr j (z.gT x r) (λi=>(P i).gT (X i)<|V i):=by
  refine zq (Γ:=(ρ:(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Bundle (ρ.1.2.frame).C ρ.2)×Voice ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨(),P i⟩,A i⟩,X i⟩,V i⟩) ?_
  exact(zm (zm (zm (zm zk y) ha) c) hv)
 have v:Tr j (Pin21.pred (aB (aB (aB pS z.p) (vq (K:=z.feed.knobs) R R).val)<|z.combine x x) λR=>Production.Plain R.1.1.2 R.2) (λi=>(P i).Plain<|(X i).prod<|X i):=by
  refine zq (Γ:=(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Bundle (ρ.1.2.frame).C ρ.2)
   (s:=λi=>⟨⟨⟨(),P i⟩,(A i).prod<|A i⟩,(X i).prod<|X i⟩) ?_
  exact(zm (zm (zm zk y) m.1) m.2)
 have q:Tr j (Pin21.pred (aB pS z.p) λ(ρ:(_:Unit)×Production)=>Score ρ.2.theater.P ρ.2.K0)
   (λi=>Score (P i).theater.P (P i).K0):=zq<|zm zk y
 have g:Tr j (z.feed.Good w) (λi=>(P i).frame.Good<|W i):=zq<|zm (zm zk h) n;refine(ple (db2 (rep_std j Oracle.World) (rep_std j ℝ) t n) e).mpr ?_
 filter_upwards [u.mp a,v.mp b,q.mp s,g.mp o]with i aa bb ss gg
 have:=ss.laws;exact(P i).zzi bb aa gg
lemma clear[z.qr.OffBook]{x:z.Pool R}{r}(h:z.Feed x)(a:z.gT x r):z.feed.Clear x r:=by
 let g:=h.combine h;let f:z.Via (vq R R) R:=Knobs.fst ..-Knobs.snd ..
 have k:((z.rc<|z.combine x x).image f).dim<=(z.rc x).dim:=by
  apply Zone.dim_mono;rw[z.cH h h];refine dcP.mpr λy hy=>?_;rw[Zone.mem_prod]at hy;unfold f;rw[HX.act_sub_map];exact Zone.sub_mem _ hy.1 hy.2
 have b:=g.plain;have s:=z.score;refine z.feed.clear_of h.fine λw hw=>?_
 have le:z.feed.joint x r w<=z.heard (z.combine x x) f:=by
  let l:=pT pS z.p vM;let t:=pT l R.val<|vC<|w3<|wi<|w3 here;let u:=pT t x<|vC<|w4 (wi<|w3 vI) here;let q:=pT u r<|vC<|w4 (wi<|w3 vJ) vI;let c:=aB q w;obtain⟨j,v,d⟩:=c.ok;exact z.jj d.1.1.1.1.2 d.1.1.1.2 d.1.1.2 d.1.2 d.2 a b s hw
 exact(vz le).trans ((z.size_image g f).symm.le.trans<|(dbI.mp k).trans (z.press.dim_ingot h.fine).symm.le)
end
open Forge (qh3 qh4 qh5 qh6)
section
variable{R S:z.feed.sig.Wire}
abbrev Both:=z.feed.prodVoice (a:=R) (b:=S)
abbrev Call:=z.feed.Cmd (a:=R)
abbrev Valid:= @FQ.Input.Valid z.feed R
abbrev Clear:= @FQ.Input.Clear z.feed R
structure Cued(x:z.Pool R)(r:z.Horn R):Prop extends z.Feed x where
 listen:z.feed.Clear x r
variable{r:z.Horn R}
abbrev flood(p:HPrime)(x:z.Pool R):=z.base.red₂ p<|z.rc x
abbrev mute(p:HPrime)(x:z.Pool R)(t:z.Call r):z.H.Zone R:=z.press.mute (z.label z.v p) x t
def meter(p:HPrime)(x:z.Pool R)(t:z.Call r):qt:=by refine(imB1 (let g1:=pT pS z.qr.1 vM;let g2:=pT g1 R.1<|vC<|w3<|wi<|w3 here;let g3:=pT g2 x<|vC<|w4 (wi<|w3 vI) here;let g4:=pT g3 r<|vC<|w4 (wi<|w3 vJ) vI;let g5:=pT g4 p vM;let g6:=pT g5 t<|vC<|v0 (w4 (wi<|w3 qh4) qh3) vI;g6) _).pick ?_;exact(λR=>Production.fee R.1.1.1.1.1.2 R.1.1.1.2 R.1.2 R.2)
def gB(p:HPrime)(x:z.Pool R)(t u:z.Call r):Prop:=(Pin21.pred (let g1:=pT pS z.qr.1 vM;
  let g2:=pT g1 R.1<|vC<|w3<|wi<|w3 here;let g3:=pT g2 r<|vC<|w4 (wi<|w3 vI) here;let g4:=pT g3 x<|vC<|w4 (wi<|w3 vJ) vI;let g5:=pT g4 p vM;let g6:=pT g5 t<|vC<|v0 (w4 (wi<|w3 qh4) qh3) vJ;
  let g7:=pT g6 u<|vC<|v0 (w4 (wi<|w3 qh5) qh4) qh3;
  g7) (λR=>Production.gB R.1.1.1.1.1.1.2 R.1.1.1.2 R.1.1.2 R.1.2 R.2))
variable{x:z.Pool R}{t u:z.Call r}
lemma mute_le(p)(h:z.Cued x r)(j:z.Valid t):z.mute p x t<=z.flood p x:=z.press.mute_le _ h.listen j
lemma mute_add(p)(h:z.Cued x r)(j:z.Valid t)(hu:z.Valid u):z.mute p x (t+u)=z.mute p x t⊓z.mute p x u:=z.press.mute_add _ h.listen j hu
lemma mute_tap(p)(h:z.Cued x r)(f:z.Via R S):z.mute p x (z.feed.tap r f)=(z.flood p x).ker f:=z.press.mute_tap _ h.listen f
lemma Sd{y:z.Pool S}(p)(h:z.Feed x)(g:z.Feed y):z.flood p (z.combine x y)=(z.flood p x).prod (z.flood p y):=by rw[flood,z.cH h g];exact z.base.Q.red_prod ..
lemma Cued.combine{z:Run}{R S}{x:z.Pool R}{r}{y:z.Pool S}{s}(h:z.Cued x r)(g:z.Cued y s):z.Cued (z.combine x y) (z.Both r s):=⟨h.toFeed.combine g.toFeed,z.press.clear_prod h.listen g.listen⟩
variable{p:HPrime}
lemma Ci(j:z.cfg.Has p)(h:z.Cued x r)(c:z.Valid t):(eG z.G.v (((z.flood p x).dim-(z.mute p x t).dim).val)<|z.meter p x t):=by
 refine(z.press.mute_price ((z.Yf _ _).mp j) h.listen c).symm.trans ?_;refine z.listen _ (z.feed.meter_bounded _ _ _) ?_;have b:=h.toFeed.plain;intro w hw
 (revert j b hw;refine(aW (let k:=pT pS z.p vM;
  let l:=pT k p vM;let s:=pT l R.val<|vC<|w3<|wi<|w3 vI;let u:=pT s x<|vC<|w4 (wi<|w3 vJ) here;let q:=pT u r<|vC<|w4 (wi<|w3 qh3) vI;let y:=pT q t<|vC<|v0 (w4 (wi<|w3 qh4) vJ) here;
  aB y w) _).use ?_;intro K j b hw)
 exact K.1.1.1.1.1.1.2.meter j b hw K.1.2
open NSA.Tiny NSA.Transfer NSA.ShelfModel Filter
private lemma jk{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A:∀i,(P i).Shape}{X:∀i,(P i).Ore<|A i}{V:∀i,Voice<|A i}{Q:Sample->Nat.Primes}{T U:∀i,(P i).frame.Cmd<|V i}(v:rR j z.p P)(ha:rR j R.val A)(hv:rR j r V)(q:rR j x X)(w:rR j p Q)(c:rR j t T)(hu:rR j u U)(a:z.gB p x t u):z.meter p x (t+u)<=z.meter p x t:=by
 have k:rR j z.feed.f (λi=>(P i).frame):=zr<|zm zk v
 have d:rR j (t+u) (λi=>T i+U i):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Voice ρ.2)×ρ.1.1.2.Cmd ρ.2)×ρ.1.1.1.2.Cmd ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨(),(P i).frame⟩,A i⟩,V i⟩,T i⟩,U i⟩) ?_
  exact(zm (zm (zm (zm (zm zk k) ha) hv) c) hu)
 have l:rR j (z.meter p x (t+u)) (λi=>(P i).fee (X i) (Q i) (T i+U i)):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Bundle (ρ.1.2.frame).C ρ.2)×Voice ρ.1.2)×Nat.Primes)×(ρ.1.1.1.1.2.frame).Cmd ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,X i⟩,V i⟩,Q i⟩,T i+U i⟩) ?_
  exact(zm (zm (zm (zm (zm (zm zk v) ha) q) hv) w) d)
 have b:rR j (z.meter p x t) (λi=>(P i).fee (X i) (Q i)<|T i):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Bundle (ρ.1.2.frame).C ρ.2)×Voice ρ.1.2)×Nat.Primes)×(ρ.1.1.1.1.2.frame).Cmd ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,X i⟩,V i⟩,Q i⟩,T i⟩) ?_
  exact(zm (zm (zm (zm (zm (zm zk v) ha) q) hv) w) c)
 have y:Tr j (z.gB p x t u) (λi=>(P i).gB (X i) (Q i) (T i)<|U i):=by
  refine zq (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Voice ρ.2)×Bundle (ρ.1.1.2.frame).C ρ.1.2)×Nat.Primes)×(ρ.1.1.1.1.2.frame).Cmd ρ.1.1.2)×(ρ.1.1.1.1.1.2.frame).Cmd ρ.1.1.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,V i⟩,X i⟩,Q i⟩,T i⟩,U i⟩) ?_
  exact(zm (zm (zm (zm (zm (zm (zm zk v) ha) hv) q) w) c) hu)
 exact(ple l b).mpr ((y.mp a).mono λi h=>(P i).qjn h)
lemma bonus(g:z.cfg.Has p)(h:z.Cued x r)(f:z.Valid t)(hu:z.Valid u)(a:z.gB p x t u):z.mute p x t<=z.mute p x u:=by
 have l:z.meter p x (t+u)<=z.meter p x t:=by
  let k:=pT pS z.p vM;let s:=pT k R.val<|vC<|w3<|wi<|w3 here;let q:=pT s r<|vC<|w4 (wi<|w3 vI) here;let w:=pT q x<|vC<|w4 (wi<|w3 vJ) vI;let y:=pT w p vM;let b:=pT y t<|vC<|v0 (w4 (wi<|w3 qh4) qh3) vJ;let c:=pT b u<|vC<|v0 (w4 (wi<|w3 qh5) qh4) qh3;obtain⟨j,v,d⟩:=c.ok;exact z.jk d.1.1.1.1.1.1.2 d.1.1.1.1.1.2 d.1.1.1.1.2 d.1.1.1.2 d.1.1.2 d.1.2 d.2 a
 rw[<-inf_eq_left,<-z.mute_add p h f hu];refine dbw ((z.mute_add p h f hu).le.trans inf_le_left) ?_;apply(sub_le_sub_iff_left (z.flood p x).dim).mp
 exact dbI.mpr<|(z.Ci g h<|f.add hu).le.trans<|(vz l).trans (z.Ci g h f).symm.le
end
def Relay{R S:z.feed.sig.Wire}{r:z.Horn R}{s:z.Horn S}(f:z.Via R S)(a:z.Call r)(b:z.Call s):=(Pin21.pred (let g1:=pT pS z.qr.1 vM;
  let g2:=pT g1 R.1<|vC<|w3<|wi<|w3 here;let g3:=pT g2 S.1<|vC<|w3<|wi<|w3 vI;let g4:=pT g3 r<|vC<|w4 (wi<|w3 vJ) vI;let g5:=pT g4 s<|vC<|w4 (wi<|w3 qh3) vI;let g6:=pT g5 f<|vC<|v0 (w4 (wi<|w3 qh4) qh3) vJ;
  let g7:=pT g6 a<|vC<|v0 (w4 (wi<|w3 qh5) qh4) vJ;let g8:=pT g7 b<|vC<|v0 (w4 (wi<|w3 qh6) qh4) vJ;
  g8) (λR=>Production.Relay R.1.1.1.1.1.1.1.2 R.1.1.2 R.1.2 R.2))
structure Session(p:HPrime)(o:Obs z.G) where
 port:z.feed.sig.Wire
 load:z.Pool port
 horn:z.Horn port
 x8:z.Cued load horn
 pin:z.H.Pin o port
 mem:((z.flood p load).contains pin)
section
variable{R S T:z.feed.sig.Wire}{r:z.Horn R}{s:z.Horn S}{q:z.Horn T}
lemma relay_id(a:z.Call r):z.Relay (q2 (K:=z.feed.knobs) _) a a:=by
 (refine(aW (let j:=pT pS z.p vM;
  let k:=pT j R.val<|vC<|w3<|wi<|w3 here;let l:=pT k r<|vC<|w4 (wi<|w3 vI) here;let s:=pT l a<|vC<|v0 (w4 (wi<|w3 vJ) vI) here;
  s) _).use ?_;intro W);exact Production.Relay.refl W.1.1.1.2 W.2
open NSA.Tiny NSA.Transfer NSA.ShelfModel Filter
private lemma gk{z:Run}{R S:z.feed.sig.Wire}{r:z.Horn R}{s:z.Horn S}{f:z.Via R S}{a:z.Call r}{b:z.Call s}{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A B:∀i,(P i).Shape}{V:∀i,Voice<|A i}{W:∀i,Voice<|B i}{M:∀i,(A i).Hom<|B i}{X:∀i,(P i).frame.Cmd<|V i}{Y:∀i,(P i).frame.Cmd<|W i}(h:rR j z.p P)(ha:rR j R.val A)(k:rR j S.val B)(hv:rR j r V)(l:rR j s W)(hm:rR j f M)(t:rR j a X)(u:rR j b Y):Tr j (z.Relay f a b) (λi=>(P i).Relay (M i) (X i)<|Y i):=by
 refine zq (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Shape (ρ.1.2.frame).g)×Voice ρ.1.2)×Voice ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.1.2)×(ρ.1.1.1.1.1.2.frame).Cmd ρ.1.1.2)×(ρ.1.1.1.1.1.1.2.frame).Cmd ρ.1.1.2)
  (s:=λi=>⟨⟨⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,B i⟩,V i⟩,W i⟩,M i⟩,X i⟩,Y i⟩) ?_
 exact(zm (zm (zm (zm (zm (zm (zm (zm zk h) ha) k) hv) l) hm) t) u)
lemma qn5{z:Run}{R S T:z.feed.sig.Wire}{r:z.Horn R}{s:z.Horn S}{q:z.Horn T}{f:z.Via R S}{a:z.Call r}{b:z.Call s}{g:z.Via S T}{c:z.Call q}{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A B D:∀i,(P i).Shape}{V:∀i,Voice<|A i}{W:∀i,Voice<|B i}{M:∀i,(A i).Hom<|B i}{X:∀i,(P i).frame.Cmd<|V i}{Y:∀i,(P i).frame.Cmd<|W i}{U:∀i,Voice<|D i}{N:∀i,(B i).Hom<|D i}{Z:∀i,(P i).frame.Cmd<|U i}(t:rR j z.p P)(ha:rR j R.val A)(u:rR j S.val B)(hv:rR j r V)(v:rR j s W)(hm:rR j f M)(w:rR j a X)(x:rR j b Y)(hd:rR j T.val D)(hu:rR j q U)(y:rR j g N)(d:rR j c Z)(h:z.Relay f a b)(k:z.Relay g b c):z.Relay (g.comp f) a c:=by
 have l:rR j z.feed.f (λi=>(P i).frame):=zr<|zm zk t
 have m:rR j (g.comp f) (λi=>(N i).comp<|M i):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨⟨(),(P i).frame⟩,A i⟩,B i⟩,D i⟩,N i⟩,M i⟩) ?_
  exact(zm (zm (zm (zm (zm (zm zk l) ha) u) hd) y) hm)
 refine(gk t ha hd hv hu m w d).mpr ?_
 filter_upwards [(gk t ha u hv v hm w x).mp h,(gk t u hd v hu y x d).mp k]with i a b
 exact a.trans b
variable{z} in
lemma Relay.trans{f:z.Via R S}{g:z.Via S T}{a:z.Call r}{b:z.Call s}{c:z.Call q}(h:z.Relay f a b)(k:z.Relay g b c):z.Relay (g.comp f) a c:=by let w:=pT pS z.p vM;let x:=pT w R.val<|vC<|w3<|wi<|w3 here;let y:=pT x S.val<|vC<|w3<|wi<|w3 vI;let e:=pT y r<|vC<|w4 (wi<|w3 vJ) vI;let n:=pT e s<|vC<|w4 (wi<|w3 qh3) vI;let m:=pT n f<|vC<|v0 (w4 (wi<|w3 qh4) qh3) vJ;let i:=pT m a<|vC<|v0 (w4 (wi<|w3 qh5) qh4) vJ;let o:=pT i b<|vC<|v0 (w4 (wi<|w3 qh6) qh4) vJ;let Q:=pT o T.val<|vC<|w3<|wi<|w3<|pR qh6;let l:=pT Q q<|vC<|w4 (wi<|w3<|pR<|pR qh6) here;let t:=pT l g<|vC<|v0 (w4 (wi<|w3<|pR<|pR<|pR qh6)<|pR qh6) vI;let u:=pT t c<|vC<|v0 (w4 (wi<|w3<|pR<|pR<|pR<|pR<|pR<|pR<|pR<|prev vJ) vJ) vI;obtain⟨j,v,d⟩:=u.ok;exact qn5 d.1.1.1.1.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.1.2 d.1.1.1.1.1.1.2 d.1.1.1.1.1.2 d.1.1.1.1.2 d.1.1.1.2 d.1.1.2 d.1.2 d.2 h k
lemma zoY(a:z.Call r)(s:z.Horn S):z.Relay (Knobs.fst (K:=z.feed.knobs) ..) (z.feed.stereo a (0:z.Call s)) a:=by
 (refine(aW (let k:=pT pS z.p vM;
  let l:=pT k R.val<|vC<|w3<|wi<|w3 here;let t:=pT l S.val<|vC<|w3<|wi<|w3 vI;let u:=pT t r<|vC<|w4 (wi<|w3 vJ) vI;let v:=pT u s<|vC<|w4 (wi<|w3 qh3) vI;let q:=pT v a<|vC<|v0 (w4 (wi<|w3 qh4) qh3) vI;
  q) _).use ?_;intro W);exact Production.Relay.fst W.1.1.1.1.1.2 W.2 W.1.2
lemma zo1(r:z.Horn R)(b:z.Call s):z.Relay (Knobs.snd (K:=z.feed.knobs) ..) (z.feed.stereo (0:z.Call r) b) b:=by
 (refine(aW (let k:=pT pS z.p vM;
  let l:=pT k R.val<|vC<|w3<|wi<|w3 here;let t:=pT l S.val<|vC<|w3<|wi<|w3 vI;let u:=pT t r<|vC<|w4 (wi<|w3 vJ) vI;let v:=pT u s<|vC<|w4 (wi<|w3 qh3) vI;let q:=pT v b<|vC<|v0 (w4 (wi<|w3 qh4) vJ) here;
  q) _).use ?_;intro W);exact Production.Relay.snd W.1.1.1.1.1.2 W.1.1.2 W.2
end
variable{z}{p:HPrime}{o:Obs z.G}
namespace Session
variable(b d:z.Session p o)
def Silent(t:z.Call b.horn):=(z.mute p b.load t).contains b.pin
lemma Ho:b.Silent 0:=by rw[Silent,mute,z.press.mute_zero _ b.x8.listen];exact b.mem
lemma zyZ{t u:z.Call b.horn}(h:z.Valid t)(hu:z.Valid u):b.Silent (t+u)↔b.Silent t/\b.Silent u:=by rw[Silent,z.mute_add p b.x8 h hu,Zone.mem_inf];rfl
structure Access(f:z.Via b.port d.port):Prop where
 projects:z.Projects b.load d.load f
 pin:z.H.act f b.pin=d.pin
 listen {t}:z.Valid t->∃a,z.Valid a/\z.Relay f a t/\(b.Silent a↔d.Silent t)
lemma qdI:b.Access b (q2 (K:=z.feed.knobs) _):=⟨z.zjU _,act_id ..,λht=>⟨_,ht,z.relay_id _,Iff.rfl⟩⟩
variable{b d} in
lemma Access.trans{e:z.Session p o}{f g}(h:b.Access d f)(k:d.Access e g):b.Access e (g.comp f):=by
 refine⟨h.projects.trans k.projects,by rw[act_comp,h.pin,k.pin],λht=>?_⟩;obtain⟨_,j,r,s⟩:=k.listen ht;obtain⟨_,l,t,u⟩:=h.listen j;exact⟨_,l,t.trans r,u.trans s⟩
instance:Preorder (z.Session p o) where
 le b d:=∃f,d.Access b f
 le_refl b:=⟨_,b.qdI⟩
 le_trans _ _ _:=by rintro⟨_,h⟩ ⟨_,k⟩;exact⟨_,k.trans h⟩
abbrev prod:z.Session p o where
 port:=vq (K:=z.feed.knobs) b.port d.port
 load:=z.combine b.load d.load
 horn:=z.Both b.horn d.horn
 x8:=b.x8.combine d.x8
 pin:=b.pin.pair d.pin
 mem:=by
  rw[z.Sd p b.x8.toFeed d.x8.toFeed];simpa using And.intro b.mem d.mem
lemma hP{t:z.Call b.horn}{u:z.Call d.horn}(h:z.Valid t)(hu:z.Valid u):(b.prod d).Silent (z.feed.stereo t u)↔b.Silent t/\d.Silent u:=by
 simp only[Silent,mute,prod,combine]
 erw [z.press.mute_stereo _ b.x8.listen d.x8.listen h hu]
 simp
open FQ.Input
instance:IsDirectedOrder (z.Session p o) where
 directed b d:=by
  refine⟨b.prod d,⟨_,z.Kk ..,by simp[prod],?_⟩,⟨_,z.Mk ..,by simp[prod],?_⟩⟩
  · exact λht=>⟨_,ht.stereo valid_zero,z.zoY ..,
     (hP b d ht valid_zero).trans<|and_iff_left d.Ho⟩
  · exact λht=>⟨_,valid_zero.stereo ht,z.zo1 ..,
     (hP b d valid_zero ht).trans<|deI b.Ho⟩
open Filter
lemma reaches:∀ᶠ b in atTop,∃f,Session.Access b d f:=eventually_ge_atTop d
end Run.Session
end
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ DeskTheory
namespace Production.Panel
variable{P:Production}{S:P.Shape}(F:P.Panel S)
 {B:P.Shape} (x:P.Ore B)
section
open Real
def Tight(w:ℝ)(f:B.Hom S):=∀a,F.Box w<|F.l5 x f a
variable{x F}{w u:ℝ}{f g:B.Hom S}
lemma Tight.mono(h:F.Tight x w f)(l:w<=u):F.Tight x u f :=λa=>(h a).mono l
lemma qDz{line:(P.floor x).Ω->F.Line}(box:∀a,F.Box w<|line a)(room:2*exp w<(2:ℝ)^P.dial.k)(eq:∀a i,F.record (line a) i=P.hear x f a i):F.Tight x w f/\F.l5 x f=line:=by
 have e:F.l5 x f=line:=by
  funext a;change F.replay _=_;rw[←funext (eq a),(box a).Dm room]
 exact⟨by unfold Tight;rw[e];exact box,e⟩
set_option synthInstance.maxSize 2048 in
lemma qww(h:F.Tight x w f)(k:F.Tight x w g)(room:2*exp (w+1)<(2:ℝ)^P.dial.k):F.Tight x (w+1) (f-g) /\ F.dye x (f-g)=F.dye x f-F.dye x g:=by
 have e:=qDz (F:=F) (x:=x) (f:=f-g)
  (line:=λa=>F.l5 x f a-F.l5 x g a)
  (λa=>by simpa[dcT] using(h a).add (k a).neg)
  room (λa i=>by rw[map_sub,PL,PL];rfl)
 refine⟨e.1, ?_⟩;funext j a;simp only[dye,e.2,Pi.sub_apply,map_sub]
set_option maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma gv(h:F.Tight x w f){A:Matrix P.L P.L P.K}(ok:Integral A)(room:2*exp (w+(rowHt A+2*P.kit.surcharge))<(2:ℝ)^P.dial.k):let g:=(F.strut<|P.kit.table A).comp f
  F.Tight x (w+(rowHt A+2*P.kit.surcharge)) g /\ F.dye x g=F.belt (λ _=>A) (F.dye x f):=by
 intro g
 have e:=qDz (F:=F) (x:=x) (f:=g)
  (λa=>(h a).mix<|F.Lv ok)
  room (λa i=>by rw[nq,PL];rfl)
 refine⟨e.1, ?_⟩;funext j a v σ;simp only[dye,e.2,belt];change Frost.spray (F.mix (P.kit.table A) (F.l5 x f a) j v) σ=_;rw[nm];exact Track.coe_act ok _
end
variable[PrismAPI][Spectrum.WAPI][Laws P.theater.P]
 {I:Type} [Fintype I] {s:I->Stamp} {u:ℝ} {x}
set_option synthInstance.maxSize 2048 in
lemma zNf(r:P.Reach s u)(cover:P.Curtained){d:P.Row x}{f:B.Hom S}(h:F.Tight x (P.n*(u-P.fold)) f)(w:∀i,F.dye x f∈F.wash d (s i)):P.tOh x d f<=Nat.card F.T*(1/(P.n:ℝ)):=by rw[tOh,dbb<|P.stage.E_pos _,dbd,← Gate.FSum.const];rw[show P.hear x f=F.record ∘ F.l5 x f from funext λ _=>(F.PL ..).symm];apply(d.ctx.ent_comp_le _ _).trans;apply(subadd d.ctx _).trans;apply FSum.le;intro j;rw[←dbb (P.stage.E_pos _)];exact r.quiet cover.height (λi=>(P.zxp ..).mp<|w i j) (λa=>h a j)
end Production.Panel
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.askWire-> aW,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,HX.Knobs.prod-> vq
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21 OAI.NumberTheory.RankCircuits
namespace Run
variable(z:Run)
structure Bench where
 R:z.feed.sig.Wire
 x:z.Pool R
 play:z.Feed x
 a:z.C.Pin ⊤ R
 mem:((z.rc x).contains a)
namespace Bench
variable{z}(b:z.Bench){S T:z.feed.sig.Wire}
open Filter
def Q9(f:z.Via b.R S):=z.C.act f b.a=0
def GD:NSA.Obj:=(obj (let c1:=Pin21.extend pS z.qr.1 vM;
 let c2:=Pin21.extend c1 ((b.1).1)<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=Pin21.extend c2 b.2<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vI) here;
 c3) (λρ=>Production.Row ρ.1.1.2 ρ.2))
def Pass(d:b.GD)(f:z.Via b.R S):Prop :=(Pin21.pred (let c1:=Pin21.extend pS z.qr.1 vM;
  let c2:=Pin21.extend c1 ((b.1).1)<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=Pin21.extend c2 S.1<|vC<|v0 (v3)<|wi<|v0 (v3) vI;let c4:=Pin21.extend c3 b.2<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vJ) vI;let c5:=Pin21.extend c4 f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR vJ) vJ) vI;let c6:=Pin21.extend c5 d<|vC<|v0 (v0 (v0 (v3)<|pR<|pR vJ)<|pR vJ) vI;
  c6) (λρ=>Production.StepsTo ρ.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))
def Off(d:b.GD)(f:z.Via b.R S):Prop :=(Pin21.pred (let c1:=Pin21.extend pS z.p vM;
   let c2:=Pin21.extend c1 b.R.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=Pin21.extend c2 S.val<|vC<|v0 (v3)<|wi<|v0 (v3) vI;let c4:=Pin21.extend c3 b.x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vJ) vI;let c5:=Pin21.extend c4 d<|vC<|v0 (v0 (v0 (v3)<|pR vJ) vJ) here;let c6:=Pin21.extend c5 f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ)<|pR vJ) vJ;
   c6)
  (λρ=>ρ.1.2.Vanish<|ρ.1.1.1.1.1.2.hear ρ.1.1.2 ρ.2))
def Late(d:b.GD):Prop :=∃(S:z.feed.sig.Wire) (f:z.Via b.R S),b.Q9 f/\b.Pass d f
def samples(f:z.Via b.R S):Set b.GD:={d | b.Late d/\b.Off d f}
lemma Ni(d)(f:z.Via b.R S)(g:z.Via S T)(h:b.Off d f):b.Off d (g.comp f):=by
 (revert h;refine(aW (let r:=Pin21.extend pS z.p vM;
   let t:=Pin21.extend r b.R.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let u:=Pin21.extend t b.x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vI) here;let v:=Pin21.extend u S.val<|vC<|v0 (v3)<|wi<|v0 (v3) vJ;let q:=Pin21.extend v d<|vC<|v0 (v0 (v0 (v3)<|pR vJ) vJ) vI;let w:=Pin21.extend q f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ)<|pR vJ) vI;
   let y:=Pin21.extend w T.val<|vC<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR vJ;let c:=Pin21.extend y g<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR vJ)<|pR vJ) here;
   c) _).use ?_;intro K h)
 exact h.comp (λa i=>K.2<|a i)
def rows:Filter b.GD where
  sets:={E | ∃(S:z.feed.sig.Wire) (f:z.Via b.R S),b.Q9 f/\b.samples f ⊆ E}
  univ_sets:=⟨b.R,0,HX.act_zero_map _,Set.subset_univ _⟩
  sets_of_superset:=by
    rintro _ _ ⟨S,f,n,h⟩ t;exact⟨S,f,n,h.trans t⟩
  inter_sets:=by
    rintro _ _ ⟨S,f,n,h⟩ ⟨T,g,m,k⟩
    let:=z.feed.sig.coherent
    refine⟨_,f.pair g, ?_, ?_⟩
    · unfold Q9 at *
      rw[des,n,m,Pin.pair_zero]
    · rintro d ⟨l,w⟩
      refine⟨h ⟨l,?_⟩,k ⟨l,?_⟩⟩
      · rw[←Knobs.Coherent.fst_pair f g]
        exact b.Ni _ _ _ w
      · rw[←Knobs.Coherent.snd_pair f g]
        exact b.Ni _ _ _ w
lemma late:∀ᶠ d in b.rows,b.Late d :=⟨b.R,0,HX.act_zero_map _,λ _ h=>h.1⟩
lemma off{f:z.Via b.R S}(n:b.Q9 f):∀ᶠ d in b.rows,b.Off d f :=⟨_,f,n,λ _ h=>h.2⟩
lemma carries{d}(l:b.Late d):(Pin21.pred (let c1:=Pin21.extend pS z.qr.1 vM;
   let c2:=Pin21.extend c1 ((b.1).1)<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=Pin21.extend c2 b.2<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vI) here;let c4:=Pin21.extend c3 d<|vC<|v0 (v0 (v0 (v3) vJ) vI) here;
   c4) (λρ=>Production.YL ρ.1.1.1.2 ρ.1.2 ρ.2)):=by
 obtain⟨U,f,_,p⟩:=l
 (revert p;refine(aW (let c1:=Pin21.extend pS z.p vM;
   let c2:=Pin21.extend c1 b.R.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=Pin21.extend c2 U.val<|vC<|v0 (v3)<|wi<|v0 (v3) vI;let c4:=Pin21.extend c3 b.x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vJ) vI;let h:=Pin21.extend c4 d<|vC<|v0 (v0 (v0 (v3)<|pR vJ) vJ) here;let j:=Pin21.extend h f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ)<|pR vJ) vJ;
   j) _).use ?_;intro K p)
 exact p.attends
variable[z.qr.OffBook]
set_option maxHeartbeats 420000 in
private lemma passOff(d:b.GD)(f:z.Via b.R S)(p:b.Pass d f):b.Off d f:=by
 (revert p;refine(aW (let h:=Pin21.extend pS z.p vM;
  let j:=Pin21.extend h b.R.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let k:=Pin21.extend j S.val<|vC<|v0 (v3)<|wi<|v0 (v3) vI;let l:=Pin21.extend k b.x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vJ) vI;let s:=Pin21.extend l d<|vC<|v0 (v0 (v0 (v3)<|pR vJ) vJ) here;let r:=Pin21.extend s f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ)<|pR vJ) vJ;
  r) _).use ?_;intro K p)
 exact p.off
open NSA.Tiny NSA.Transfer
set_option maxHeartbeats 500000 in
instance:b.rows.NeBot:=by
 apply Filter.neBot_iff.mpr;intro h;have e : ∅ ∈ b.rows:=by rw[h];exact Filter.mem_bot
 obtain⟨S,f,n,s⟩:=e
 have:∃d,b.Pass d f:=by
  have t:=z.score
  let D:=(let c1:=Pin21.extend pS z.p vM;
    let c2:=Pin21.extend c1 b.R.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=Pin21.extend c2 b.x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vI) here;let c4:=Pin21.extend c3 S.val<|vC<|v0 (v3)<|wi<|v0 (v3) vJ;let c5:=Pin21.extend c4 f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR vJ) vJ) here;
    c5)
  obtain⟨j,q,r⟩:=D.ok;have P:=r.1.1.1.1.2;have R:=r.1.1.1.2;have X:=r.1.1.2;have B:=r.1.2;have F:=r.2;have v:=(Transfer.Prog.tr_readProp _ _ _ _<|zm zk P).mp t
  have u:NSA.Rep j b.GD (λi=>(q i).1.1.1.1.2.Row (q i).1.1.2) :=zt<|zm (zm (zm zk P) R) X
  refine(tr_ex _ _ _ (λi d =>(q i).1.1.1.1.2.StepsTo (q i).1.1.2 (q i).2 d) u ?_).mpr ?_
  · intro d s V h
    exact zq<|zm (zm (zm (zm (zm (zm zk<|P.reidx s)<|R.reidx s)<|B.reidx s)<|X.reidx s)<|F.reidx s) h
  refine v.mono λi m => ?_;let:=m.laws;exact(q i).1.1.1.1.2.steps (q i).1.1.2 (q i).2
 obtain⟨d,p⟩:=this;exact s (a:=d) ⟨⟨S,f,n,p⟩,b.passOff d f p⟩
end Run.Bench
end
section
open OAI.NumberTheory.RankCircuits
namespace Run
variable(z:Run)
namespace Bench
open Filter
variable{z}(b c:z.Bench)
instance:Preorder z.Bench where
 le b c:=∃f:z.Via c.R b.R,z.Projects c.x b.x f/\z.C.act f c.a=b.a
 le_refl b:=⟨_,z.zjU _,HX.act_id _ _⟩
 le_trans:=by
  rintro b c d ⟨g,p,a⟩ ⟨f,q,h⟩;exact⟨_,q.trans p,by rw[HX.act_comp,h,a]⟩
def cb:z.Bench where
 R:=vq b.R c.R
 x:=z.combine b.x c.x
 play:=b.play.combine c.play
 a:=b.a.pair c.a
 mem:=by
  rw[z.cH b.play c.play];simp[b.mem,c.mem]
instance:IsDirectedOrder z.Bench:=by exact⟨λb c=>⟨b.cb c,⟨_,z.Kk ..,dc9 ..⟩,⟨_,z.Mk ..,ddr ..⟩⟩⟩
lemma lot{k}{a:z.C.Pin ⊤ z.Sock}(h:((z.cable k).contains a)):∀ᶠ b:z.Bench in atTop, ∃g,z.Projects b.x (z.lot k) g/\z.C.act g b.a=a :=eventually_ge_atTop (⟨_,_,z.dA k,a,h⟩:z.Bench)
instance [PrismAPI] [z.qr.OffBook]:Nonempty z.Bench :=⟨⟨_,_,z.dA<|z.N3 0,0,Zone.zero_mem _⟩⟩
end Run.Bench
end
end OAI.NumberTheory.EllipticRank.Casting
end
