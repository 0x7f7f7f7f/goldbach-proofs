import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P073
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P075
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Barrier
lemma Clock.Lbound (c:Clock G):Grow 2 (c.L:fixed ℝ) (c.t:fixed ℝ):=by
  rw [c.t_trigger]
  exact Grow.of_nonneg_le (trop_hnatCast _) (le_mul_of_one_le_right
    (trop_hnatCast _) (c.g_trigger.1.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le)
variable {c:Clock G}
structure Elastic (c:Clock G) (f:V.Flag→G.R):Prop where
  mid (X Y):(f X+f Y)/2≤f (X.mid Y)
  near {X Y:V.Flag}:(Much (G.res c.S) (X.d Y^2) 1)→(AlmostEq c.d (f X) (f Y))
def factor (c:Clock G):=32*G.res (Mix.rate^c.L)
lemma factor_props (c:Clock G) :
    0<factor c∧(Much 2 (factor c) 1) ∧
    (Grow c.d 1 (factor c))∧(Grow ((factor c)⁻¹) c.d 1):=by
  have p:0<Mix.rate:=by unfold Mix.rate;norm_num
  have l:(Grow 2 1 Mix.rate):=by unfold Mix.rate;refine ⟨1,?_⟩;norm_num [max_def]
  have r:Mix.rate<1:=by unfold Mix.rate;norm_num
  have g:(Grow 2 1 (1-Mix.rate)):=by unfold Mix.rate;refine ⟨21,?_⟩;norm_num [max_def]
  have g1:=decay_mod c p l r g (n:=c.L) (Grow.refl _)
  have g2:=decay_gap c p l r g
  unfold factor
  let y:=G.res (Mix.rate^c.L)
  have h32 (z:G.R):Grow z 32 1:=by
    convert (Grow.twoBound z).powOne 5 using 1;norm_num
  refine ⟨mul_pos (by norm_num) g1.1,?_,?_,?_⟩
  · rw [mul_comm];exact g2.1.mul_bounded (h32 _)
  · exact g1.2.2.trans (Grow.of_nonneg_le g1.1.le (by linarith only [g1.1]))
  · apply g2.2.expand
    change Grow (32*y)⁻¹ y⁻¹ 1
    rw [show y⁻¹=32*(32*y)⁻¹ by rw [mul_inv_rev];ring_nf]
    exact (h32 _).mulOne (Grow.selfBound _)
variable {I J A:NSA.Obj.{0}}
variable [Testable I] [Testable J] [Testable A] [Nonempty I] [Nonempty J] [Nonempty A]
omit [Testable J] [Nonempty J] in
lemma Mix.free {n:(fixed ℕ)} {p:Driver n I J} {j₀:J}
    {F:I→V.Flag} {Y:(fixed ℕ)→Deck n J→I→V.Flag}
    (m:Mix c j₀ p F Y) (e:n=c.L) (lF:Legal F)
    (f:I→V.Flag→G.R) (lf:Legal f) (h:∀ i,Elastic c (f i))
    (x:Deck n J)
    (inv:∀ t,t<n → ∀ i,
      f (p t (Deck.cap j₀ x t) (Deck.get j₀ x t) i)=f i) :
    (AlmostLE c.d (ravg (fun i=>f i (F i))) (ravg (fun i=>f i (Y n x i)))):=by
  have ly:Legal Y:=m.lic
  have w:=cost m (by rw [e];exact c.Lbound)
    (fun i X => -f i X) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_fun (fun w5 w6 w7 w8=>(Plot.app (Scale.legal_neg w5) (Plot.app (Plot.app (lf w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5)))) w8))))))))
    (fun i X Z=>by linarith only [(h i).mid X Z])
    x (fun _ l _=>by funext;rw [inv _ l])
  have ls (t):Legal (fun i=>f i (Y t x i)) :=
    legal_fun fun P _ hi=>((lf P).app hi).app ((((ly P).app (legal_auto t P)).app (legal_auto x P)).app hi)
  have r:(AlmostEq c.d (ravg (fun i=>f i (Y 0 x i))) (ravg (fun i=>f i (F i)))):=by
    exact avgNear (ls _) (legal_fun fun P _ hi=>((lf P).app hi).app (lF.map hi))
      (fun i=>(h i).near (m.sharp x i e))
  have a t :
      ravg (fun i => -f i (Y t x i)) = -ravg (fun i=>f i (Y t x i)):=by
    exact avgNeg (ls t)
  rw [a,a] at w
  exact r.symm.le.trans (.of_le (neg_le_neg_iff.mp w))
set_option maxHeartbeats 750000 in
lemma transfer
    [c.Fast] [Testable (Trail c.q J)] [Testable (SplitDeck c.L J A)]
    (p:Net I J) (ex:Expands c.d V p) (vol:(Grow c.d V.dim 1))
    (F:Seed c.q I J A→V.Flag) (lF:Legal F) (v:∀ z,(F z).Within 0 1)
    (S:V.Flag→G.R) (lS:Legal S) (hS:Elastic c S)
    (E P:I→V.Flag→G.R) (lE:Legal E) (lP:Legal P)
    (hP:∀ i,Elastic c (fun X => -P i X))
    (diag:∀ s:HFin c.q,
      (AlmostLE c.d (ravg (fun z=>P (vertex p (hval s) z) (F z))) 0))
    (weak:∀ i (X Y:V.Flag),E i X≤8*X.d Y^2+8*P i Y)
    (b K:G.R) (kn:0≤K) (km:(Grow c.d K 1))
    (bound:∀ X:V.Flag,X.Within 0 1 →
      (∀ g,(∀ z,Holds g (F z))→Holds g X) →
      (AlmostLE c.d (S X) (b+K*ravg (fun i=>E i X))))
    (o:V.Flag) :
    (AlmostLE c.d (ravg (fun z=>S (F z))) (b+(factor c*K)*ravg (fun z=>o.d (F z)^2))):=by
  have:Testable (Deck c.L (Ticket c.q J A)) := ‹Testable (SplitDeck c.L J A)›
  have:Testable (Trail ((2:fixed ℕ)^c.L) J) := ‹Testable (Trail c.q J)›
  let s:Ticket c.q J A:=Classical.ofNonempty
  obtain ⟨Y,m⟩:=Mix.run (I:=Seed c.q I J A) (J:=Ticket c.q J A) (n:=c.L) c c.Lbound s (drive p c.L) F lF v vol
  have ly:Legal Y:=m.lic
  have scatter:=Mix.shrink m
    (fun t _ x=>by erw [drive_eq (A:=A) p t (Deck.cap s x t)];exact mild p ex _)
    c.Lbound lF vol
  have main (x:SplitDeck c.L J A) :
      (AlmostLE c.d (ravg (fun z=>S (F z))) (b+K*(8*variance (Y c.L x)))):=by
    apply (Mix.free m rfl lF (fun _=>S) (by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(lS w1))))) (fun _=>hS) x
      (fun _ _ _=>rfl)).trans
    let a:(Arr (Seed c.q I J A) I):=vertex p (hval (hit x))
    have ha:Balanced a:=balanced ..
    have lx:=(ly.app (legal_auto c.L)).app (legal_auto x)
    have lpx:Legal (fun z=>P (a z) (Y c.L x z)) :=
      legal_fun fun W _ hz=>((lP W).app ((legal_ieval_const a W).app hz)).app (lx.map hz)
    have pay:(AlmostLE c.d (ravg (fun z=>P (a z) (Y c.L x z))) 0):=by
      have u:=Mix.free m rfl lF (fun z X => -P (a z) X) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_fun (fun w5 w6 w7 w8=>(Plot.app (Scale.legal_neg w5) (Plot.app (Plot.app (lP w5) (Plot.app (legal_ieval_const a w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5))))) w8))))))))
        (fun _=>hP _) x (fun t l z=>congrArg (fun i X => -P i X) (keep p s t l x z))
      have neg (B:Seed c.q I J A→V.Flag) (lB:Legal B) :
          ravg (fun z => -P (a z) (B z)) = -ravg (fun z=>P (a z) (B z)):=by
        exact avgNeg (legal_fun fun W _ hz =>
          ((lP W).app ((legal_ieval_const a W).app hz)).app (lB.map hz))
      rw [neg _ lF,neg _ (by exact (fun w0=>(Plot.app (Plot.app (ly w0) (legal_auto _ w0)) (legal_auto x w0))))] at u
      have h:(AlmostLE c.d (ravg (fun z=>P (a z) (F z))) 0):=diag _
      exact (u.balance (by linarith only):AlmostLE c.d (ravg (fun z=>P (a z) (Y c.L x z)))
        (ravg (fun z=>P (a z) (F z)))).trans h
    unfold variance
    have lu:Legal (fun z=>S (Y c.L x z)):=legal_fun fun _ _ hz=>lS.map (lx.map hz)
    have ld:=lavg (ldSq2 lx lx)
    rw [←ravg_mul _ ld,←ravg_mul _ (avgMul ld 8),←ravg_const (I:=Seed c.q I J A) b,
      ←ravg_add (legalK _) (avgMul (avgMul ld 8) K)]
    refine avgAle lu (legal_bin Scale.legal_add (legalK _) (avgMul (avgMul ld 8) K)) ?_
    intro z
    apply (bound _ (m.within _ x z) (fun _ h=>m.holds h _ _ _)).trans
    have e:(AlmostLE c.d (ravg (fun i=>E i (Y c.L x z))) (8*ravg (fun t=>(Y c.L x z).d (Y c.L x t)^2))):=by
      have lv:Legal (fun i=>E i (Y c.L x z)) :=
        legal_fun fun W _ hi=>((lE W).app hi).app (legal_auto _ W)
      rw [←ha.reindex _ lv]
      have h :
          ravg (fun t=>E (a t) (Y c.L x z)) ≤
          8*ravg (fun t=>(Y c.L x z).d (Y c.L x t)^2) +
          8*ravg (fun t=>P (a t) (Y c.L x t)):=by
        exact avgPairBound (legal_fun fun W _ ht=>lv.map ((legal_ieval_const a W).app ht))
          ((ldSq2 lx lx).app (legal_auto z)) lpx (fun _=>weak ..)
      have w:=pay.mul_left_nonneg (show (0:G.R)≤8 by norm_num)
        (show Grow c.d 8 1 by convert (Grow.twoBound c.d).powOne 3 using 1;norm_num)
      rw [mul_zero] at w
      exact (AlmostLE.of_le h).trans (by simpa using (AlmostLE.refl _).add w)
    exact (AlmostLE.refl b).add (e.mul_left_nonneg kn km)
  have lo:=ldSq (legalK o) lF
  have v0:variance F≤4*ravg (fun z=>o.d (F z)^2):=by
    have u z:ravg (fun t=>(F z).d (F t)^2) ≤
        2*o.d (F z)^2+2*ravg (fun t=>o.d (F t)^2):=by
      have e:=avgPairBound (a:=2) (b:=2) ((ldSq2 lF lF).app (legal_auto z))
        (legalK (o.d (F z)^2)) lo (fun t=>by rw [o.d_comm (F z)];exact d_sq_tri ..)
      rwa [ravg_const] at e
    have v:variance F≤ravg (fun z =>
        2*o.d (F z)^2+2*ravg (fun t=>o.d (F t)^2)):=by
      exact ravg_mono (lavg (ldSq2 lF lF))
        (legal_bin Scale.legal_add (avgMul lo 2) (legalK _)) u
    rw [ravg_add (avgMul lo 2) (legalK _),ravg_const,ravg_mul _ lo] at v
    linarith only [v]
  have a :
      (AlmostLE c.d (ravg (fun z=>S (F z))) (b+K*(8*ravg (fun x=>variance (Y c.L x))))):=by
    have lv:Legal (fun x=>variance (Y c.L x)) :=
      legal_fun fun W _ hx=>lVariance.map (((ly W).app (legal_auto _ W)).app hx)
    have k:=avgAle (legalK (ravg (fun z=>S (F z))))
      (legal_bin Scale.legal_add (legalK b) (avgMul (avgMul lv 8) K)) main
    rwa [ravg_const,ravg_add (legalK _) (avgMul (avgMul lv 8) K),
      ravg_const,ravg_mul K (avgMul lv 8),ravg_mul _ lv] at k
  have pos:=(factor_props c).1
  unfold factor at *
  have v1:=mul_le_mul_of_nonneg_left v0
    (show 0≤G.res (Mix.rate^c.L) by linarith only [pos])
  have l:=(scatter.trans (AlmostLE.of_le v1)).mul_left_nonneg kn km
  rw [mul_left_comm K] at a
  rw [show (32*G.res (Mix.rate^c.L)*K)*ravg (fun z=>o.d (F z)^2) =
    8*(K*(G.res (Mix.rate^c.L)*(4*ravg (fun z=>o.d (F z)^2)))) by ring]
  exact a.trans ((AlmostLE.refl b).add (l.mul_left_nonneg (by norm_num)
    (show Grow c.d 8 1 by convert (Grow.twoBound c.d).powOne 3 using 1;norm_num)))
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma Clock.tinyQuot (c:Clock G) {x y:fixed ℝ} (mx:G.Mod x) (my:G.Mod y)
    (hy:1≤y) (h:Much (c.q:fixed ℝ) x y) :
    Much c.d (G.res x/G.res y) 1:=by
  rw [←Scale.res_div mx my (not_not.mpr (Grow.of_nonneg_le zero_le_one hy))]
  apply c.tinyRes;intro k
  have u:=k.mul (Grow.refl y)
  rw [one_mul,div_mul_cancel₀ _ (zero_lt_one.trans_le hy).ne'] at u
  exact h u
lemma Clock.tinyDivS (c:Clock G) {x:G.R} (m:Grow c.d x 1) :
    Much c.d (x/G.res c.S) 1:=by
  have h:=c.bigRes c.modS c.S_trigger.2
  have p:=h.lt_of_mod (Grow.refl _) c.posResS
  intro k
  have u:=k.mul (Grow.refl (G.res c.S))
  rw [one_mul,div_mul_cancel₀ _ (zero_lt_one.trans p).ne'] at u
  exact h (u.trans m)
variable {c:Clock G} {P p B:(fixed ℝ)} {I D:NSA.Obj.{0}}
structure Enough (c:Clock G) (B:(fixed ℝ)) (n:(fixed ℕ)):Prop where
  mod:(Grow ((c.S:(fixed ℝ))) ((n:(fixed ℝ))) 1)
  large:(Much ((c.q:(fixed ℝ))) B n)
  seed:Tiny c (HFin n)
lemma Room.enough (r:Room c B):∃ n,Enough c B n:=by
  obtain ⟨k,m⟩:=r.mod
  have s:=c.S_trigger.2.lt_of_mod (Grow.refl 1) (trop_hnatCast _)
  have t:=zero_lt_one.trans s
  rw [abs_one,mul_one,abs_of_pos (zero_lt_one.trans_le r.low),abs_of_pos t,
    max_eq_right (c.S_trigger.2.le_two t)] at m
  refine ⟨c.S^(k+1),⟨by rw [hnatCast_pow];exact pow_mod _ _,?_,?_⟩⟩
  · rw [hnatCast_pow,pow_succ]
    have h:=c.S_trigger.2.mul_cancel_right (pow_ne_zero k t.ne')
    rw [one_mul,mul_comm] at h
    exact (Grow.of_nonneg_le (zero_le_one.trans r.low) m).trans_much h
  · let d:(fixed ℕ):=c.t*((k:(fixed ℕ))+1)
    rw [show c.S^(k+1)=2^d by
      unfold d
      change (2^c.t:(fixed ℕ))^(k+1)=_
      (refine (ask (ad start c.t) _).use ?_;rintro ⟨_,pc0⟩);simp [pow_mul]]
    refine ⟨d,Bits.fin d,?_⟩
    unfold d
    rw [hnatCast_mul,hnatCast_add,hnatCast_natCast,hnatCast_one,c.t_trigger]
    have q:=c.L_trigger.2.lt_of_mod (Grow.refl _) (trop_hnatCast _)
    have q2:Grow 2 ((c.L:fixed ℝ)*c.g) (c.q:fixed ℝ) :=
      Grow.of_nonneg_le (mul_nonneg (trop_hnatCast _) (trop_hnatCast _))
        ((mul_le_mul_of_nonneg_left c.g_trigger.2 (trop_hnatCast _)).trans
          (c.L_trigger.2.lt_of_mod ((Grow.selfBound _).mulOne (Grow.selfBound _))
            (trop_hnatCast _)).le)
    exact ((nat_bdd k |>.add (Grow.refl 1)).rightOne _).trans q2
variable {n:(fixed ℕ)}
lemma Enough.small (e:Enough c B n):G.Small (HFin n) :=
  Scale.small_hFin (e.mod.expand c.modS)
lemma Enough.slim (e:Enough c B n):Slim c (Coeff c n) :=
  e.seed.deck (by rw [←sq];exact qPow c (by decide))
variable {X Z:C.Obj} {r:Rig I D c X Z} {h:G.R}
open Flag
lemma fee_cap (L:r.Laser P p h) (room:Room c B) (w:Ray I)
    (pose:Pose c P B w) {F:X.Flag} (hf:F.Within 0 1) :
    r.fee w F≤2*G.res B*G.res P:=by
  have sq:(F.norm*(r.warm w).norm)^2≤(G.res B*G.res P)^2:=by
    rw [mul_pow]
    apply (mul_le_mul ((norm_unit hf).trans L.dim_x)
      (L.warm_norm room pose) (sq_nonneg _) ((sq_nonneg _).trans
        ((norm_unit hf).trans L.dim_x))).trans
    exact le_of_eq (by ring)
  have a:=abs_le.mp (pair_CS F (r.warm w))
  have b:=abs_le.mp (pair_CS F (r.cold w))
  rw [←(r.axis _).norm_eq] at b
  have nn:0≤G.res B*G.res P :=
    mul_nonneg (by simpa using (Scale.res_le_iff G.mod_zero room.modG).mpr (.of_le (zero_le_one.trans room.low))) (X.dim_nonneg.trans L.dim_x)
  rw [Rig.fee,width]
  linarith only [a,b,le_of_sq_le_sq sq nn]
private lemma pickMix.{u} {W:Probe} {Γ:Type u} {C:W → Context Γ}
    {I:NSA.Obj.{0}} {a:Γ→Type} {v:∀ i,Val (C i) I a} {f:∀ t,a t}
    (h:Plot (fun i=>(C i).e)) :
    Plot (fun i=>(Image.mk a (v i)).pick f):=plot_read _ _ _ h
private def rayMix (I:NSA.Obj.{0}) (q S:fixed ℕ) (W:Deck q (Ray I)) (b:Deck q (fixed ℕ)):Ray I:=by
  let u:=Prog.push Unit (fun _=>Type) _ Prog.empty I
  let v:=Prog.push _ (fun _=>ℕ) _ u q
  let w:=Prog.push _ (fun _=>ℕ) _ v S
  let x:=Prog.push _ (fun t=>Fin t.1.2→ℕ) _ w b
  let e:=Prog.push _ (fun t=>Fin t.1.1.2 →
    ((t.1.1.1.2→ℝ)→ℕ)×((t.1.1.1.2→ℝ)→ℕ)) _ x W
  refine Prog.read _ (fun t =>
    ((t.1.1.1.1.2→ℝ)→ℕ)×((t.1.1.1.1.2→ℝ)→ℕ))
    (fun ρ=>(fun x => ∑ i,ρ.1.1.2*ρ.1.2 i*(ρ.2 i).1 x,
      fun x => ∑ i,ρ.1.1.2*ρ.1.2 i*(ρ.2 i).2 x)) e _ ?_
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ S) _ q) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx q (zs ℕ) fun _ hq => ?_
  refine zx S (zs ℕ) fun _ hS => ?_
  refine zd b (rep_arr (rep_hfin hq) (zs ℕ)) fun r0 _ hb => ?_
  refine zd W (rep_arr (rep_hfin (hq.reidx r0)) (rep_prod (rep_arr (rep_arr (hI.reidx r0) (zs ℝ)) (zs ℕ)) (rep_arr (rep_arr (hI.reidx r0) (zs ℝ)) (zs ℕ)))) fun r1 _ hW => ?_
  have vI:=((hI.reidx r0).reidx r1)
  have vq:=((hq.reidx r0).reidx r1)
  have vS:=((hS.reidx r0).reidx r1)
  have vb:=(hb.reidx r1)
  have vW:=hW
  exact zb (zg (zm (zm (zm (zm (zm zk vI) vq) vS) vb) vW) (rep_prod (rep_arr (rep_arr vI (zs ℝ)) (zs ℕ)) (rep_arr (rep_arr vI (zs ℝ)) (zs ℕ))))
lemma legalOverlayMix {I:NSA.Obj.{0}} :
    Legal (fun (W:Rays c I) b=>overlay W b):=by
  change Legal (fun W b=>rayMix I c.q c.S W b)
  refine legal_fun fun _ W hw=>plot_fun fun P s b hb => ?_
  dsimp only [rayMix]
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) hb) (hw.reindex s))
lemma legalChargeMix:Legal (fun b:Coeff c n=>charge b):=by
  refine legal_fun fun P b hb => ?_
  let E (j:P):=adPath (adPath (ad start c.q) n) (b j)
  unfold charge
  refine pickMix (C:=E) (v:=fun j=>(imPath (E j) (Deck c.q (fixed ℕ))).val) ?_
  dsimp only [E,adPath,extend]
  exact plot_push _ _ (legal_auto _ P) hb
private lemma temper_tick (v:OK c P) (L:r.Laser P p h) (room:Room c B)
    (e:Enough c B n)
    [G.Small (HFin n)] [Nonempty (HFin n)]
    (W:Rays c I) (pose:∀ i,Pose c P B (W i)) (b:Coeff c n) (i:HFin c.q)
    {F:X.Flag} (hf:F.Within 0 1) :
    (AlmostLE c.d (ravg (fun t:HFin n=>r.fee (W i)
      (r.spin (testRay W b i (hval t+1)) F))) 0):=by
  have pS:0≤(c.S:(fixed ℝ)):=trop_hnatCast _
  have mS:G.Mod c.S:=c.modS
  have r1:=room.bigger e.mod
  have:Testable (HFin n):=e.seed.slim.testable
  have lr:Legal (fun t=>testRay W b i t):=by
    refine legal_fun fun P _ ht=>((legalOverlayMix P).app (legal_auto W P)).app ?_
    unfold Deck.write
    exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) ht) (legal_auto (charge b) P))
  have k:=bend F (n:=n)
    (fun t a=>unit c*r.read (testRay W b i t) a)
    (fun t=>r.warm (testRay W b i t)) (fun t=>r.cold (testRay W b i t))
    (legal_fun fun _ _ h=>r.legal_warm.map (lr.map h)) (legal_fun fun _ _ h=>r.legal_cold.map (lr.map h))
    (fun _ l=>L.warm r1 (test_pose pose _ _ l))
    (fun _ l=>(L.cold r1 (test_pose pose _ _ l)).congr (by simp))
    ((L.warm room (pose i)).scale pS mS)
    (((L.cold room (pose i)).scale pS mS).congr (by simp))
    (fun t _ a=>by simp only [Rig.read_eq,test_succ,hnatCast_add,hnatCast_mul];ring)
  simp only [width_scale pS] at k
  have lfee:Legal (fun t:HFin n=>r.fee (W i) (r.spin (testRay W b i (hval t+1)) F)) :=
    legal_fun fun Q _ ht=>((r.legal_fee Q).app (legal_auto (W i) Q)).app
      ((r.legal_spin.map (lr.map (Lift.plot_map₂ (fun x y:ℕ=>x+y) (legal_hval.map ht) (legal_auto 1 Q)))).app (legal_auto F Q))
  erw [ravg_mul _ lfee,mul_div_assoc] at k
  have q:(Much c.d (r.fee (W i) F/G.res n) 1):=by
    have hn:1≤(n:fixed ℝ) :=
      (e.large.lt_of_mod (Grow.of_nonneg_le zero_le_one room.low) (trop_hnatCast _)).le
    have mn:G.Mod n:=e.mod.expand c.modS
    have l:0<G.res n:=zero_lt_one.trans_le (by
      simpa using (Scale.res_le_iff G.mod_one mn).mpr (.of_le hn))
    have u:=c.tinyQuot room.modG mn hn e.large
    have t:=(u.mul_bounded v.res.2).mul_bounded (Grow.twoBound c.d)
    refine Grow.trans_much (Grow.of_nonneg_le (div_nonneg (r.fee_nonneg _ _) l.le) ?_) t
    apply (div_le_div_of_nonneg_right (fee_cap L room _ (pose i) hf) l.le).trans
    exact le_of_eq (by ring)
  have h:=c.bigRes c.modS c.S_trigger.2
  have l:=zero_lt_one.trans (h.lt_of_mod (Grow.refl _) c.posResS)
  have z:=c.tinyDivS ((Grow.of_nonneg_le (sq_nonneg _) ((norm_unit hf).trans L.dim_x)).trans v.res.2)
  apply tinyBound (z.add q)
  rw [sub_zero]
  apply (mul_le_mul_iff_right₀ l).mp
  rw [mul_add,mul_div_cancel₀ _ l.ne']
  exact k
lemma temper (v:OK c P) (L:r.Laser P p h) (room:Room c B)
    (e:Enough c B n) [Testable (Coeff c n)] [Nonempty (Coeff c n)]
    (W:Rays c I) (pose:∀ i,Pose c P B (W i)) (i:HFin c.q)
    {F:X.Flag} (hf:F.Within 0 1) :
    (AlmostLE c.d (ravg (fun b:Coeff c n=>r.fee (W i) (r.spin (merge W b) F))) 0):=by
  have:=e.small
  have:=e.seed.ne
  have:Testable (HFin n):=e.seed.slim.testable
  have lm:Legal (fun b:Coeff c n=>merge W b) :=
    legal_fun fun P _ hb=>((legalOverlayMix P).app (legal_auto W P)).app (legalChargeMix.map hb)
  have lf:Legal (fun b:Coeff c n=>r.fee (W i) (r.spin (merge W b) F)) :=
    legal_fun fun J _ hb=>((r.legal_fee J).app (legal_auto _ J)).app
      (((r.legal_spin J).app (lm.map hb)).app (legal_auto F J))
  rw [Deck.refresh (hval i) _ lf]
  have lw:Legal (fun (b:Coeff c n) t=>Deck.write b (hval i) t):=by
    exact legal_fun fun _ _ hx=>plot_fun fun P r _ ht=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) ht) (hx.reindex r))
  refine avgAleConst (lavg (legal_fun fun _ _ hb=>plot_fun fun P u _ ht =>
    lf.map (((lw P).app (hb.reindex u)).app ht))) ?_
  intro b
  simp only [merge_write]
  exact temper_tick v L room e W pose b i hf
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma Clock.dS (c:Clock G):Grow (G.res c.S) c.d 1 :=
  samResGrow c.modS (Grow.of_not_flip c.S_trigger.2)
lemma Clock.Lips (c:Clock G) {x y z b:G.R}
    (h:Much (G.res c.S) (z^2) 1) (m:Grow (G.res c.S) b 1)
    (u : |x-y| ≤ z*b):AlmostEq c.d x y :=
  ((Grow.of_abs_le (u.trans (le_abs_self _))).trans_much
    ((tinySqRoot h).mul_bounded m)).shrink c.dS
variable {c:Clock G} {P p B:(fixed ℝ)} {I D J:NSA.Obj.{0}}
variable {X Z:C.Obj} {h:G.R}
structure Draw (c:Clock G) (J:NSA.Obj.{0}) where
  U:NSA.Obj.{0}
  slim:Slim c U
  read:(Arr U J)
instance (d:Draw c J):Testable d.U:=d.slim.testable
instance (d:Draw c J):Nonempty d.U:=d.slim.ne
namespace Rig
variable (r:Rig I D c X Z)
def mark (T:Draw c (Play I D)) (p:(fixed ℝ)) (F:X.Flag) :=
  G.res p*F.tr - ravg fun z=>fill (r.eval (T.read z)) F
def effort (R:Draw c (Ray I)) (F:X.Flag) :=
  ravg fun i=>r.work (R.read i) F
private lemma avgFlagMix {I:NSA.Obj.{0}} [Testable I] [Nonempty I]
    {f:X.Flag→I→G.R} (l:Legal f):Legal (fun F=>ravg (f F)) :=
  legal_fun fun P _ h=>(((((legal_ravg P).app (legal_auto I P)).app
    (plot_proof (fun _=>(inferInstance:Testable I)))).app (plot_proof _)).app (plot_proof _)).app (l.map h)
lemma legal_mark (T p):Legal (r.mark T p):=by
  have l:Legal (fun F=>ravg fun z=>fill (r.eval (T.read z)) F) :=
    avgFlagMix (legal_fun fun _ _ hf=>plot_fun fun W r₁ _ hz =>
      ((((legal_fill W).app (legal_auto X W)).app (legal_auto Z W)).app
        (r.legal_eval.map ((legal_ieval_const T.read).map hz))).app (hf.reindex r₁))
  exact legal_fun fun W _ hf=>((Scale.legal_sub W).app
    (((Scale.legal_mul W).app (legal_auto (G.res p) W)).app
      (((Flag.legal_tr W).app (legal_auto X W)).app hf))).app (l.map hf)
lemma legal_effort (R):Legal (r.effort R) :=
  avgFlagMix (legal_fun fun _ _ hf=>plot_fun fun W s _ hi =>
    (r.legal_work.map ((legal_ieval_const R.read).map hi)).app (hf.reindex s))
open Flag
lemma licDraw (T:Draw c (Play I D)) (F:X.Flag) :
    Legal (fun i=>fill (r.eval (T.read i)) F) :=
  legal_fun fun P _ hi=>((((legal_fill P).app (legal_auto _ P)).app (legal_auto _ P)).app
    (r.legal_eval.map ((legal_ieval_const T.read P).app hi))).app (legal_auto F P)
lemma effort_le (R) {F:X.Flag} (w:F.Within 0 1):r.effort R F≤X.dim:=by
  refine avgLeConst (legal_fun fun P _ hi=>((r.legal_work P).app
    ((legal_ieval_const R.read P).app hi)).app (legal_auto F P)) ?_;intro i
  exact d_sq_unit w ((r.axis _).within w)
variable {r}
namespace Laser
variable (L:r.Laser P p h)
include L
lemma vol (mod:(Grow ((c.q:(fixed ℝ))) P 1)):(Grow c.d X.dim 1):=by
  exact (Grow.of_nonneg_le X.dim_nonneg L.dim_x).trans (c.resMod mod)
lemma mark_elastic (mod:(Grow ((c.q:(fixed ℝ))) P 1)) (T):Elastic c (r.mark T p) where
  mid F H:=by
    unfold mark
    rw [tr_mid]
    have z:=avgMid (r.licDraw T (F.mid H)) (r.licDraw T F) (r.licDraw T H)
      (fun i=>fill_mid (r.eval (T.read i)) F H)
    linarith only [z]
  near {F H} e:=by
    have t:(AlmostEq c.d (G.res p*F.tr) (G.res p*H.tr)):=by
      rw [←moment_top,←moment_top]
      change (Much c.d (G.res p*_ - G.res p*_) 1)
      rw [←mul_sub]
      have g:=(L.vol mod).expand c.dS
      have t:=c.Lips e ((Grow.refl _).add g) (moment_lip ⊤ F H)
      have hp:=samResRange (G:=G) L.nonneg L.le_one
      rw [mul_comm]
      exact Much.mul_bounded t (Grow.of_nonneg_le hp.1 hp.2)
    unfold mark
    refine t.congrSub (avgNear (r.licDraw T F) (r.licDraw T H) ?_);intro i
    have z:=Grow.twoBound (G.res c.S)
    exact c.Lips e (z.add (z.mulOne ((L.vol mod).expand c.dS))) (fill_lip (r.eval (T.read i)) F H)
lemma fee_elastic (mod:(Grow ((c.q:(fixed ℝ))) P 1)) (room:Room c B)
    {w} (pose:Pose c P B w) :
    Elastic c (fun F => -r.fee w F) where
  mid F H:=by
    unfold fee width
    linarith only [mid_pair F H (r.warm w),mid_pair F H (r.cold w)]
  near {F H} e:=by
    have mw:(Grow (G.res c.S) ((r.warm w).norm) 1):=by
      have q:=(samResGrow c.modS room.mod).powOne 2
      have g:=(c.resMod mod).expand c.dS
      have sq:=(Grow.of_nonneg_le (sq_nonneg _) (L.warm_norm room pose)).trans (q.mulOne g)
      exact (Grow.of_nonneg_le (SAM.norm_nonneg _)
        (show (r.warm w).norm≤(r.warm w).norm^2+1 by
          nlinarith only [sq_nonneg ((r.warm w).norm-1/2)])).trans (sq.add (Grow.refl _))
    have l:=pair_lip F H (r.cold w)
    rw [←(r.axis _).norm_eq] at l
    unfold fee width
    have a:=c.Lips e mw (pair_lip F H (r.warm w))
    have b:=c.Lips e mw l
    exact (a.congrNeg.congrSub b).congrNeg
end Laser
end Rig
private def verbMix (a:Play I D) (w:Meter I) (z:fixed ℤ):Play I D:=by
  let u:=Prog.push Unit (fun _=>Type) _ Prog.empty D
  let v:=Prog.push _ (fun _=>Type) _ u I
  let s:=Prog.push _ (fun t=>t.1.2×((t.2→ℝ)→ℤ)) _ v a
  let x:=Prog.push _ (fun t=>(t.1.2→ℝ)→ℕ) _ s w
  let e:=Prog.push _ (fun _=>ℤ) _ x z
  refine Prog.read _ (fun t=>t.1.1.1.1.2×((t.1.1.1.2→ℝ)→ℤ))
    (fun ρ=>(ρ.1.1.2.1,fun y=>ρ.1.1.2.2 y+ρ.2*(ρ.1.2 y:ℤ))) e _ ?_
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ z) _ I) _ D)) fun _ => ?_
  refine zx D (zs Type) fun _ hD => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx z (zs ℤ) fun _ hz => ?_
  refine zd a (rep_prod hD (rep_arr (rep_arr hI (zs ℝ)) (zs ℤ))) fun r0 _ ha => ?_
  refine zd w (rep_arr (rep_arr (hI.reidx r0) (zs ℝ)) (zs ℕ)) fun r1 _ hw => ?_
  have vD:=((hD.reidx r0).reidx r1)
  have vI:=((hI.reidx r0).reidx r1)
  have vz:=((hz.reidx r0).reidx r1)
  have va:=(ha.reidx r1)
  have vw:=hw
  exact zb (zg (zm (zm (zm (zm (zm zk vD) vI) va) vw) vz) (rep_prod vD (rep_arr (rep_arr vI (zs ℝ)) (zs ℤ))))
private lemma legal_verbMix:Legal (fun (a:Play I D) w z=>verbMix a w z):=by
  refine legal_fun fun _ a ha=>plot_fun fun Q i w hw=>plot_fun fun U j z hz => ?_
  dsimp only [verbMix]
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ U)
    ((ha.reindex i).reindex j)) (hw.reindex j)) hz)
lemma push (T:Draw c (Play I D)) (R:Draw c (Ray I))
    (mod:(Grow ((c.q:(fixed ℝ))) P 1)) (room:Room c B)
    (pose:∀ i,Pose c P B (R.read i)) :
    ∃ W:Draw c (Play I D), ∀ {X Z:C.Obj} (r:Rig I D c X Z) {p h},
      r.Laser P p h → ∀ {F},r.u.Oak F →
      (AlmostLE c.d (r.mark W p F) (ravg fun i=>r.mark T p (r.spin (R.read i) F))):=by
  have:Testable c.Time:=(tiny_N c).slim.testable
  obtain ⟨w,e⟩:∃ w:Arr (ProdObj R.U (ProdObj T.U c.Time)) (Play I D),
      ∀ i j z,w (ipair i (ipair j z))=reverb (T.read j) (R.read i) z:=by
    suffices ∃ w:(Arr (((ProdObj R.U (((ProdObj T.U c.Time)))))) (Play I D)), ∀ s,
        w s=reverb (T.read (ifst (isnd s))) (R.read (ifst s)) (isnd (isnd s)) by
      obtain ⟨w,e⟩:=this;exact ⟨w,by simp [e]⟩
    have ht:Legal (fun z:c.Time=>zval z) :=
      legal_fun fun P _ hz=>Lift.plot_map (fun n:ℕ=>(n:ℤ))
        (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hz))
    have lr:Legal (fun s:ProdObj R.U (ProdObj T.U c.Time) =>
        reverb (T.read (ifst (isnd s))) (R.read (ifst s)) (isnd (isnd s))):=by
      refine legal_fun fun P _ hs => ?_
      exact (((legal_verbMix P).app
          ((legal_ieval_const T.read P).app (legal_ifst.map (legal_isnd.map hs)))).app
          (legal_isnd.map ((legal_ieval_const R.read P).app (legal_ifst.map hs)))).app
        (ht.map (legal_isnd.map (legal_isnd.map hs)))
    obtain ⟨w,e⟩:=lr.internal
    exact ⟨w,fun s=>congrFun e.symm s⟩
  refine ⟨⟨_,R.slim.prod (T.slim.prod (tiny_N c).slim),w⟩, ?_⟩
  intro X Z r p h L F oak
  have l0:Legal (fun z=>fill (r.eval (w z)) F) :=
    legal_fun fun P _ hz=>((((legal_fill P).app (legal_auto _ P)).app (legal_auto _ P)).app
      (r.legal_eval.map ((legal_ieval_const w P).app hz))).app (legal_auto F P)
  have l1:Legal (fun i t=>fill (r.eval (w (ipair i t))) F) :=
    legal_fun fun _ _ hi=>plot_fun fun _ u _ ht =>
      l0.map ((legal_ipair.map (hi.reindex u)).app ht)
  have l2:Legal (fun i j=>fill (r.eval (T.read j)) (r.spin (R.read i) F)) :=
    legal_fun fun _ _ hi=>plot_fun fun P u _ hj =>
      ((((legal_fill P).app (legal_auto _ P)).app (legal_auto _ P)).app
        (r.legal_eval.map ((legal_ieval_const T.read P).app hj))).app
          (((r.legal_spin P).app ((legal_ieval_const R.read P).app (hi.reindex u))).app (legal_auto F P))
  simp only [Rig.mark,r.spin_tr]
  rw [ravg_pair _ l0,ravg_sub (legalK _) (lavg l2),ravg_const]
  apply AlmostLE.balance (x:=ravg (fun i=>ravg fun j=>fill (r.eval (T.read j)) (r.spin (R.read i) F)))
    (y:=ravg (fun i=>ravg fun t=>fill (r.eval (w (ipair i t))) F)) _ (by linarith only)
  refine avgAle (lavg l2) (lavg l1) ?_;intro i
  have li:=l1.app (legal_auto i)
  have lp:Legal (fun j z=>fill (r.eval (w (ipair i (ipair j z)))) F) :=
    legal_fun fun _ _ hj=>plot_fun fun _ u _ hz =>
      li.map ((legal_ipair.map (hj.reindex u)).app hz)
  rw [ravg_pair _ li]
  refine avgAle (l2.app (legal_auto i)) (lavg lp) ?_;intro j
  simp only [e]
  exact L.pay (pose i) room (L.vol mod) oak (T.read j)
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma unpairS {A B C:NSA.Obj.{0}} (u:Arr (ProdObj A B) C) :
    ∃ g:Arr A (Arr B C), ∀ a b,g a b=u (ipair a b):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ C) _ B) _ A)) fun _ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx B (zs Type) fun _ hB => ?_
  refine zx C (zs Type) fun _ hC => ?_
  refine zd u (rep_arr (rep_prod hA hB) hC) fun r0 f0 hu => ?_
  have vA:=(hA.reidx r0)
  have vB:=(hB.reidx r0)
  have vC:=(hC.reidx r0)
  have vu:=hu
  refine zb ?_
  obtain ⟨g,hg⟩:=(rep_arr vA (rep_arr vB vC)).exists_represented (fun i a b=>f0 i (a,b))
  refine ⟨g,fun a b => ?_⟩
  obtain ⟨s,_,ha⟩:=vA.exists_rep a
  obtain ⟨t,_,hb⟩:=(vB.reidx s).exists_rep b
  have x:=(vA.reidx s).reidx t
  have y:=(vB.reidx s).reidx t
  have z:=(vC.reidx s).reidx t
  exact ((rep_ieval y z (rep_ieval x (rep_arr y z) ((hg.reidx s).reidx t) (ha.reidx t)) hb).eq_iff
    (rep_ieval (rep_prod x y) z ((vu.reidx s).reidx t) (rep_ipair x y (ha.reidx t) hb))).mpr
      (Filter.Eventually.of_forall fun _=>rfl)
lemma mkPairS {A B C:NSA.Obj.{0}} [Testable A] [Testable B]
    (f:A→B→C) (l:Legal f) :
    ∃ g:Arr A (Arr B C), ∀ a b,g a b=f a b:=by
  obtain ⟨u,hu⟩:=l.internal_pair
  obtain ⟨g,hg⟩:=unpairS u
  exact ⟨g,fun a b=>by rw [hu,hg]⟩
def pathS {A B:NSA.Obj.{0}} {n:fixed ℕ} (p:Net A B) (x:Deck n B)
    (t:fixed ℕ):HPerm A:=by
  let e:=Prog.push Unit (fun _=>Type) _ Prog.empty A
  let a:=Prog.push _ (fun _=>Type) _ e B
  let r:=Prog.push _ (fun _=>ℕ) _ a n
  let j:=Prog.push _ (fun i=>i.1.2→Equiv.Perm i.1.1.2) _ r p
  let k:=Prog.push _ (fun i=>Fin i.1.2→i.1.1.2) _ j x
  let s:=Prog.push _ (fun _=>ℕ) _ k t
  refine Prog.read _ (fun i=>Equiv.Perm i.1.1.1.1.1.2)
    (fun i=>Path.follow i.1.1.2 i.1.2 i.2) s _ ?_
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ n) _ B) _ A)) fun _ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx B (zs Type) fun _ hB => ?_
  refine zx n (zs ℕ) fun _ hn => ?_
  refine zx t (zs ℕ) fun _ ht => ?_
  refine zd p (rep_arr hB (rep_equiv hA hA)) fun r0 _ hp => ?_
  refine zd x (rep_arr (rep_hfin (hn.reidx r0)) (hB.reidx r0)) fun r1 _ hx => ?_
  have vA:=((hA.reidx r0).reidx r1)
  have vB:=((hB.reidx r0).reidx r1)
  have vn:=((hn.reidx r0).reidx r1)
  have vt:=((ht.reidx r0).reidx r1)
  have vp:=(hp.reidx r1)
  have vx:=hx
  exact zb (zg (zm (zm (zm (zm (zm (zm zk vA) vB) vn) vp) vx) vt) (rep_equiv vA vA))
lemma routePS {A B:NSA.Obj.{0}} {n:fixed ℕ} (p:Net A B) :
    Legal (fun (x:Deck n B) t=>Path.route p x t):=by
  change Legal (fun (x:Deck n B) t=>pathS p x t)
  refine legal_fun fun _ _ hx=>plot_fun fun P r _ ht => ?_
  dsimp only [pathS]
  refine plot_read _ _ _ ?_
  refine plot_push _ _ ?_ ht
  exact plot_push _ _ (legal_auto _ P) (hx.reindex r)
lemma routeS {A B:NSA.Obj.{0}} {n:fixed ℕ} (p:Net A B) :
    Legal (fun (x:Deck n B) t i=>Path.route p x t i):=by
  refine legal_fun fun _ _ hx=>plot_fun fun _ r _ ht=>plot_fun fun P s _ hi => ?_
  dsimp only [HEquiv.eval]
  refine plot_read _ _ _ ?_
  refine plot_push _ _ ?_ hi
  exact plot_push _ _ (legal_auto _ P)
    (((routePS (n:=n) p).map ((hx.reindex r).reindex s)).app (ht.reindex s))
lemma revPS {A:NSA.Obj.{0}} :
    Legal (fun (u:HPerm A) i=>hsymm u i):=by
  refine legal_fun fun _ _ hu=>plot_fun fun P r _ hi => ?_
  dsimp only [HEquiv.eval,hsymm]
  refine plot_read _ _ _ ?_
  refine plot_push _ _ ?_ hi
  refine plot_push _ _ (legal_auto _ P) ?_
  refine plot_read _ _ _ ?_
  exact plot_push _ _ (legal_auto _ P) (hu.reindex r)
lemma writePS {B:NSA.Obj.{0}} {n:fixed ℕ} :
    Legal (fun (t:fixed ℕ) (b:B) (x:Deck n B)=>Deck.write x t b):=by
  refine legal_fun fun _ _ ht=>plot_fun fun _ r _ hb=>plot_fun fun P s _ hx => ?_
  dsimp only [Deck.write]
  refine plot_read _ _ _ ?_
  refine plot_push _ _ ?_ hx
  refine plot_push _ _ ?_ (hb.reindex s)
  exact plot_push _ _ (legal_auto _ P) ((ht.reindex r).reindex s)
open Barrier
variable {c:Clock G} {I D:NSA.Obj.{0}} {P:(fixed ℝ)} {ε K:G.R}
structure Level (c:Clock G) (V:C.Obj) (I D:NSA.Obj.{0}) (P:(fixed ℝ)) (ε K:G.R) where
  nn:0≤K
  mod:(Grow c.d K 1)
  T:Draw c (Play I D)
  R:Draw c (Ray I)
  B:(fixed ℝ)
  room:Room c B
  pose (i):Pose c P B (R.read i)
  bound {X Z:C.Obj} (r:Rig I D c X Z) {p h} :
    r.Laser P p h→Embeds X V →
    ∀ {F},r.u.Oak F→(AlmostLE c.d (r.mark T p F) ((h+ε)+K*r.effort R F))
namespace Site
variable (s:Site c V)
lemma slim_trail {k:(fixed ℕ)} (m:(Grow 2 ((k:(fixed ℝ))) ((c.q:(fixed ℝ))^3))):Slim c (Trail k s.J) :=
  (s.tiny.prod (tiny_bit c)).deck (by
    rw [show (c.q:fixed ℝ)^4=(c.q:fixed ℝ)*(c.q:fixed ℝ)^3 by ring]
    exact (Grow.refl (c.q:fixed ℝ)).mul m)
variable {A:NSA.Obj.{0}}
lemma slim_seed (a:Slim c A):Slim c (Seed c.q s.I s.J A) :=
  s.slim.prod ((s.slim_trail (by simpa using qPow c (by decide:1≤3))).prod a)
lemma test_split (a:Slim c A):Testable (SplitDeck c.L s.J A):=by
  have b:=(tiny_bit c).slim
  have t:Slim c (Ticket c.q s.J A) :=
    (b.prod b).prod ((s.slim_trail (by simpa using qPow c (by decide:1≤3))).prod a)
  exact deck_test t ((Grow.of_nonneg_le (trop_hnatCast _)
    (c.L_trigger.2.lt_of_mod (Grow.selfBound _) (trop_hnatCast _)).le).trans
      (by simpa using qPow c (by decide:1≤6)))
end Site
namespace Level
variable (l:Level c V I D P ε K)
variable (s:Site c V) (g:(Arr s.I l.R.U)) {n:(fixed ℕ)}
private lemma horizon (ok:OK c P) (e:Enough c l.B n)
    [Testable (Trail c.q s.J)]
    [Testable (Coeff c n)] [Nonempty (Coeff c n)] :
    ∃ w:(Arr (Seed c.q s.I s.J (Coeff c n)) (Ray I)),
      (∀ z,Pose c P (bigger c n l.B) (w z)) ∧
      ∀ {X Z:C.Obj} (r:Rig I D c X Z) {p h},r.Laser P p h →
      ∀ {F:X.Flag},F.Within 0 1 → ∀ i:HFin c.q,
        (AlmostLE c.d (ravg (fun z =>
          r.fee (l.R.read (g (vertex s.p (hval i) z))) (r.spin (w z) F))) 0):=by
  obtain ⟨D,eD⟩:∃ D:(Arr s.I ((Arr (Trail c.q s.J) (Rays c I)))), ∀ x y i,
      D x y i=l.R.read (g (walk s.p y (hval i) x)):=by
    have:Testable (HFin c.q):=(tiny_q c).slim.testable
    let f (u:ProdObj s.I (Trail c.q s.J)) (i:HFin c.q) :=
      l.R.read (g (walk s.p (isnd u) (hval i) (ifst u)))
    have lf:Legal f:=legal_fun fun _ _ hu=>plot_fun fun _ r _ hi =>
      (legal_ieval_const l.R.read).map ((legal_ieval_const g).map
        ((((routeS (n:=c.q) (Path.stay s.p)).map (legal_isnd.map (hu.reindex r))).app
          (legal_hval.map hi)).app (legal_ifst.map (hu.reindex r))))
    obtain ⟨u,hu⟩:=mkPairS f lf
    obtain ⟨d,hd⟩:=unpairS u
    exact ⟨d,fun x y i=>by rw [hd,hu];simp [f]⟩
  have pose x y i:Pose c P l.B (D x y i):=by rw [eD];exact l.pose _
  obtain ⟨w,ew⟩:∃ w:(Arr (Seed c.q s.I s.J (Coeff c n)) (Ray I)), ∀ z,
      w z=merge (D (ifst z) (ifst (isnd z))) (isnd (isnd z)):=by
    have lm:Legal (fun z:Seed c.q s.I s.J (Coeff c n) =>
        merge (D (ifst z) (ifst (isnd z))) (isnd (isnd z))):=by
      refine legal_fun fun P _ hz => ?_
      have hD:=(legal_ieval_const D).map (legal_ifst.map hz)
      have hW:=((((legal_ieval P).app (legal_auto (Trail c.q s.J) P)).app
        (legal_auto (Rays c I) P)).app hD).app (legal_ifst.map (legal_isnd.map hz))
      exact ((legalOverlayMix P).app hW).app
        (legalChargeMix.map (legal_isnd.map (legal_isnd.map hz)))
    obtain ⟨w,ew⟩:=lm.internal
    exact ⟨w,fun z=>congrFun ew.symm z⟩
  refine ⟨w,fun z=>by rw [ew];exact merge_pose (pose _ _) _, ?_⟩
  intro X Z r p h L F f i
  let u:=fun z:(Seed c.q s.I s.J (Coeff c n))=>r.fee (l.R.read (g (vertex s.p (hval i) z))) (r.spin (w z) F)
  have lu:Legal u:=legal_fun fun Q _ hz =>
    ((r.legal_fee Q).app ((legal_ieval_const l.R.read Q).app
      ((legal_ieval_const g Q).app ((legal_ieval_const (vertex s.p (hval i)) Q).app hz)))).app
      (((r.legal_spin Q).app ((legal_ieval_const w Q).app hz)).app (legal_auto F Q))
  have lv:Legal (fun x y=>u (ipair x y)) :=
    legal_fun fun _ _ hx=>plot_fun fun _ r _ hy =>
      lu.map ((legal_ipair.map (hx.reindex r)).app hy)
  rw [ravg_pair _ lu]
  refine avgAleConst (lavg lv) ?_;intro x
  have lx:=lv.app (legal_auto x)
  rw [ravg_pair _ lx]
  have ly:Legal (fun y b=>u (ipair x (ipair y b))) :=
    legal_fun fun _ _ hy=>plot_fun fun _ r _ hb =>
      lx.map ((legal_ipair.map (hy.reindex r)).app hb)
  refine avgAleConst (lavg ly) ?_;intro y
  unfold u
  simp only [vertex_walk,ew,ifst_ipair,isnd_ipair,←eD]
  exact temper ok L l.room e (D x y) (pose x y) i f
include l
lemma next [c.Fast] (ok:OK c P) (supply:Supply c V) :
    Nonempty (Level c V I D P ε (factor c*K)):=by
  obtain ⟨n,e⟩:=l.room.enough
  obtain ⟨s,g,bal⟩:=supply l.R.slim
  have room:=l.room.bigger e.mod
  have:=e.slim.testable
  have:=e.slim.ne
  have:=(s.slim_trail (k:=c.q) (by simpa using qPow c (by decide:1≤3))).testable
  have:=s.test_split e.slim
  obtain ⟨w,pose,diag⟩:=horizon l s g ok e
  let R:Draw c (Ray I):=⟨_,s.slim_seed e.slim,w⟩
  obtain ⟨T,hT⟩:=push (C:=C) l.T R ok.mod room pose
  refine ⟨⟨?_,?_,T,R,_,room,pose,?_⟩⟩
  · exact mul_nonneg (factor_props c).1.le l.nn
  · exact (((factor_props c).2.1.grow.expand (Grow.twoBound _)).mulOne l.mod)
  intro X Z r p h L embed F oak
  apply (hT r L oak).trans
  have safe z:=L.spin_oak (pose z) room oak
  have:Testable (Trail ((2:(fixed ℕ))^c.L) s.J):=inferInstanceAs (Testable (Trail c.q s.J))
  refine transfer s.p (s.expands.base embed) (L.vol ok.mod)
    (fun z=>r.spin (w z) F) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Rig.legal_spin r w1) (Plot.app (legal_ieval_const w w1) w4)) (legal_auto F w1)))))) (fun z=>(safe z).within)
    (r.mark l.T p) (r.legal_mark _ _) (L.mark_elastic ok.mod _)
    (fun i=>r.work (l.R.read (g i))) (fun i=>r.fee (l.R.read (g i)))
    (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Rig.legal_work r w1) (Plot.app (legal_ieval_const _ w1) (Plot.app (legal_ieval_const g w1) w4))))))) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Rig.legal_fee r w1) (Plot.app (legal_ieval_const _ w1) (Plot.app (legal_ieval_const g w1) w4))))))) (fun i=>L.fee_elastic ok.mod l.room (l.pose (g i)))
    (diag r L oak.within) (fun i=>(r.axis _).weak)
    (h+ε) K l.nn l.mod ?_ F
  intro Y hY holds
  rw [bal.reindex (fun i=>r.work (l.R.read i) Y)
    (legal_fun fun Q _ hi=>((r.legal_work Q).app ((legal_ieval_const l.R.read Q).app hi)).app
      (legal_auto Y Q))]
  exact l.bound r L embed ⟨hY,fun a=>holds _ (fun z=>(safe z).via a)⟩
end Level
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G} {I D:NSA.Obj.{0}} {P:(fixed ℝ)} {ε K:G.R}
structure Short (c:Clock G) (I:NSA.Obj.{0}):Prop where
  bits:∃ n,Bits I n
  bound:(Grow ((c.q:(fixed ℝ))) ((hcard I:(fixed ℝ))) 1)
lemma Short.slim (s:Short c I):Slim c I:=(tiny_of_poly s.bits s.bound).slim
lemma Short.small (s:Short c I):G.Small I:=⟨s.slim.finite,s.bound.expand c.modQ⟩
def blank:(Arr D (Play I D)):=(by refine (im (ad (ad start D) I) _).pick ?_;exact (fun ρ d=>(d,fun x=>0)))
lemma Level.first (ok:OK c P) (i:Short c I) (d:Short c D)
    (pos:0<ε) (low:(Grow c.d 1 ε)) :
    ∃ K,Nonempty (Level c V I D P ε K):=by
  obtain ⟨kn,km⟩:=headFactor_props ok i.bound pos low
  refine ⟨_,⟨⟨kn,km,⟨D,d.slim,blank⟩,⟨I,i.slim,seedRay c P⟩,
    _,ok.initial_room,ok.pose,?_⟩⟩⟩
  have:=i.small;have:=i.slim.ne;have:=i.slim.finite
  have:=d.small;have:=d.slim.ne;have:=d.slim.finite
  intro X Z r p h L _ F oak
  have e (j:D):r.eval (blank j)=r.bare j:=by
    unfold Rig.eval Rig.bare
    congr 1 <;> (refine (ask (ad (ad (ad (ad (ad start r.B) I) D) j) r.y) _).use ?_;rintro ⟨⟨⟨⟨⟨_,B⟩,I⟩,D⟩,j⟩,y⟩;rfl)
  simp only [Rig.mark,e]
  exact AlmostLE.of_le (dawn ok L oak.within pos)
lemma Beat.Stable.oak {u:Beat c V} {U:V.Sub} (h:u.Stable U):u.Oak U.flag:=by
  refine ⟨U.flag_within,?_⟩
  intro a t;rw [Sub.cut_flag];split_ifs <;> simp [h a]
variable [c.Fast]
lemma Level.iter (l:Level c V I D P ε K) (ok:OK c P)
    (s:Supply c V) (n:ℕ) :
    Nonempty (Level c V I D P ε (factor c^n*K)):=by
  induction n with
  | zero=>rw [pow_zero,one_mul];exact ⟨l⟩
  | succ n ih=>rw [pow_succ',mul_assoc];exact ih.some.next ok s
omit [c.Fast] in
private lemma drop (kn:0≤K) (km:(Grow c.d K 1))
    (ok:OK c P) (pos:0<ε) (low:(Grow c.d 1 ε)) :
    ∃ n:ℕ,factor c^n*K*G.res P≤ε:=by
  obtain ⟨p,s,_,r⟩:=factor_props c
  obtain ⟨a,b⟩:=ok.res
  obtain ⟨n,g⟩:(Grow ((factor c)⁻¹) (K*G.res P) ε):=((km.mulOne b).trans low).expand r
  rw [abs_of_nonneg (mul_nonneg kn (zero_le_two.trans a)),abs_of_pos pos] at g
  refine ⟨n,?_⟩
  rw [mul_assoc, ← le_inv_mul_iff₀ (pow_pos p _), ←inv_pow]
  have b₁:2≤(factor c)⁻¹:=by
    rw [inv_eq_one_div,le_div_iff₀ p]
    exact (s.mul_lt (Grow.twoBound _) zero_lt_one).le
  rwa [abs_of_pos (inv_pos.mpr p),max_eq_right b₁] at g
lemma phase (ok:OK c P) (i:Short c I) (d:Short c D)
    (s:Supply c V) (pos:0<ε) (low:(Grow c.d 1 ε)) :
    ∃ T:Draw c (Play I D),
    ∀ {X Z:C.Obj} (r:Rig I D c X Z) {p h},r.Laser P p h→Embeds X V →
    ∀ U:X.Sub,r.u.Stable U →
      (AlmostLE c.d (G.res p*U.dim - ravg (fun t=>((r.eval (T.read t)).image U).dim)) (h+ε)):=by
  have en:0<ε/2:=half_pos pos
  have el:(Grow c.d 1 ((ε/2))):=by
    have x:=(Grow.twoBound c.d).rightOne (ε/2)
    rw [div_mul_cancel₀ _ (by norm_num:(2:G.R)≠0)] at x
    exact low.trans x
  obtain ⟨_,⟨l⟩⟩:=Level.first (V:=V) ok i d en el
  obtain ⟨n,g⟩:=drop l.nn l.mod ok en el
  obtain ⟨w⟩:=l.iter ok s n
  refine ⟨w.T,?_⟩
  intro X Z r p h L embed U stable
  have oak:=stable.oak
  have b:=w.bound r L embed oak
  simp only [Rig.mark,Sub.tr_flag,fill_marker] at b
  apply b.trans;apply AlmostLE.of_le
  exact (add_le_add le_rfl (((mul_le_mul_of_nonneg_left
    ((r.effort_le _ oak.within).trans L.dim_x) w.nn)).trans g)).trans
      (le_of_eq (by ring))
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Keys Flag
variable {c:Clock G} {I D A:NSA.Obj.{0}} {X Z:C.Obj}
variable {m k:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin k)]
variable [Testable A] [Nonempty A]
def Cue (r:Rig I D c X Z) (k:(fixed ℕ)) [G.Small (HFin k)]
    (T:(Arr A (Choir I D m))) (p:(fixed ℝ)) (b:G.R) :=
  ∀ U:(Stage X k).Sub,(r.u.pack k).Stable U → ∀ i,
    (AlmostLE c.d (rexpect (cool p m i) (fun j=>(band X j i⊓U).dim) -
      ravg (fun a=>((r.run k (T a)).image U).dim)) b)
def Ticketed (V:C.Obj) (P:(fixed ℝ)) (ε:G.R) (T:Draw c (Choir I D m)) :=
  ∀ (k:(fixed ℕ)) [G.Small (HFin k)],k<c.M →
    ∀ {X Z:C.Obj},Embeds (Stage X k) V →
    ∀ (r:Rig I D c X Z) {p h},r.Laser P p h →
      Cue r k T.read p (G.res m*(h+ε))
lemma expAle {J:NSA.Obj.{0}} [Testable J] [Nonempty J] (Q:HDist J)
    {d:G.R} {f g:J→G.R} (lf:Legal f) (lg:Legal g)
    (h:∀ j,AlmostLE d (f j) (g j)) :
    AlmostLE d (rexpect Q f) (rexpect Q g):=by
  have l:=legal_bin Scale.legal_sub lf lg
  obtain ⟨i,b⟩:=l.exists_max
  have u:=reval_mono (HDist.measure Q) l (legalK (f i-g i)) b
  rw [reval_sub _ lf lg,reval_const,HDist.mass_eq,Scale.res_one,one_mul] at u
  exact AlmostLE.relax (h i) (le_max_right ..) (u.trans (le_max_left ..))
lemma lCueBand (X:C.Obj) (i:Stop k) :
    Legal (fun j U=>(band X j i⊓U).dim) :=
  legal_fun fun _ _ j=>plot_fun fun P u _ U =>
    ((Sub.legal_dim P).app (legal_auto _ P)).app
      ((((Sub.legal_inf P).app (legal_auto _ P)).app
        (((legal_band X P).app (j.reindex u)).app (legal_auto i P))).app U)
lemma lCueMom (F:(Stage X k).Flag) (i:Stop k) :
    Legal (fun j=>F.moment (band X j i)) :=
  legal_fun fun P _ j=>(((legal_moment P).app (legal_auto _ P)).app (legal_auto F P)).app
    (((legal_band X P).app j).app (legal_auto i P))
lemma lImDim {Y:C.Obj} {J:NSA.Obj.{0}} {f:J→Hom X Y} (l:Legal f) :
    Legal (fun i U=>((f i).image U).dim) :=
  legal_fun fun _ _ i=>plot_fun fun P u _ U =>
    ((Sub.legal_dim P).app (legal_auto _ P)).app
      (((((Hom.legal_image P).app (legal_auto _ P)).app (legal_auto _ P)).app
        ((l.map i).reindex u)).app U)
lemma lCueImage (r:Rig I D c X Z) (k) [G.Small (HFin k)] (T:Arr A (Choir I D m)) :
    Legal (fun a U=>((r.run k (T a)).image U).dim) :=
  lImDim (legal_fun fun P _ i=>(r.legal_run k P).app ((legal_ieval_const T P).app i))
namespace Rig
variable (r:Rig I D c X Z)
def tip (p:(fixed ℝ)) (i:Stop k) (M:Choir I D m) (F:(Stage X k).Flag) :=
  rexpect (cool p m i) (fun j=>F.moment (band X j i)) - fill (r.run k M) F
lemma legal_tip:Legal (r.tip (k:=k) (m:=m)):=by have:=Scale.Small.testable G (Stop k);unfold tip;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_sub w13) (plot_reval (legal_auto (Stop k) w13) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) (((w4.reindex w6).reindex w10).reindex w14)) (legal_auto m w13)) ((w8.reindex w10).reindex w14))))) (plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (legal_moment w17) (legal_auto _ w17)) (w16.reindex w18)) (Plot.app (Plot.app (legal_band X w17) w20) (((w8.reindex w10).reindex w14).reindex w18))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fill w13) (legal_auto _ w13)) (legal_auto _ w13)) (Plot.app (legal_run r k w13) (w12.reindex w14))) w16)))))))))))
variable (p:(fixed ℝ)) (i:Stop k) (M:Choir I D m) (F H:(Stage X k).Flag)
lemma tip_mid :
    (r.tip p i M F+r.tip p i M H)/2≤r.tip p i M (F.mid H):=by
  have:=Scale.Small.testable G (Stop k)
  unfold tip
  let Q:=HDist.measure (cool p m i)
  have lf:=lCueMom F i
  have lh:=lCueMom H i
  have lo:=lCueMom (F.mid H) i
  have u:=reval_mono Q (legal_bin Scale.legal_add lf lh)
    (legal_bin Scale.legal_add lo lo) (fun j=>by linarith only [moment_mid F H (band X j i)])
  rw [reval_add _ lf lh,reval_add _ lo lo] at u
  unfold rexpect
  linarith only [u,fill_mid (r.run k M) F H]
lemma tip_lip :
    r.tip p i M F - r.tip p i M H≤(3+3*(Stage X k).dim)*F.d H:=by
  have:=Scale.Small.testable G (Stop k)
  unfold tip
  have lf:=lCueMom F i
  have lh:=lCueMom H i
  have u:=reval_mono (HDist.measure (cool p m i)) (legal_bin Scale.legal_sub lf lh)
    (legalK (F.d H*(1+(Stage X k).dim)))
    (fun j=>(abs_le.mp (moment_lip (band X j i) F H)).2)
  rw [reval_sub _ lf lh,reval_const,HDist.mass_eq,Scale.res_one,one_mul] at u
  unfold rexpect
  linarith only [u,(abs_le.mp (fill_lip (r.run k M) F H)).1]
end Rig
variable {r:Rig I D c X Z} {p:(fixed ℝ)} {b:G.R} {T:(Arr A (Choir I D m))}
private lemma lExpLast {J:NSA.Obj.{0}} [Testable J] (Q:HDist J)
    {f:J→V.Sub→G.R} (l:Legal f) :
    Legal (fun U=>rexpect Q (fun j=>f j U)) :=
  legal_fun fun P _ z=>plot_reval (legal_auto J P) (legal_auto (HDist.measure Q) P)
    (plot_fun fun _ u _ a=>(l.map a).app (z.reindex u))
private lemma lSubLast {J:NSA.Obj.{0}} {f:J→V.Sub→G.R} (l:Legal f) (U:V.Sub) :
    Legal (fun j=>f j U) :=
  legal_fun fun P _ j=>(l.map j).app (legal_auto U P)
lemma Cue.tip (pay:Cue r k T p b) (i:Stop k) {F}
    (oak:(r.u.pack k).Oak F) :
    (AlmostLE c.d (ravg (fun a=>r.tip p i (T a) F)) b):=by
  have:=Scale.Small.testable G (Stop k)
  have e:(Piece.stair 1 G.mod_one b).integral=b:=by simp [Piece.integral_stair]
  have lf:=lCueBand X i
  have lg:=lCueImage r k T
  have l₁:=lExpLast (cool p m i) lf
  have l₂:=lExpLast (HDist.unif A) lg
  have li:Legal (fun a=>fill (r.run k (T a)) F) :=
    legal_fun fun P _ a=>((((legal_fill P).app (legal_auto _ P)).app (legal_auto _ P)).app
      ((r.legal_run k P).app ((legal_ieval_const T P).app a))).app (legal_auto F P)
  unfold Rig.tip
  rw [ravg_sub (legalK _) li,ravg_const]
  simp only [fill_lift,moment,ravg,rexpect]
  rw [←lift_mix F _ _ lf,←lift_mix F _ _ lg,←lift_sub F _ _ l₁ l₂,
    lift_layer F _ (legal_fun fun P _ ht=>((Scale.legal_sub P).app (l₁.map ht)).app (l₂.map ht)),←e]
  apply Piece.integral_ale
  intro t
  simp only [density_val,Piece.stair_val,cut_zero]
  by_cases h:t≤0
  · left;simp [h,h.trans zero_le_one,oak.within.low h]
  by_cases g:t≤1
  · right;refine ⟨?_,Grow.of_nonneg_le (not_le.mp h).le g⟩
    simp [h,g,rexpect,ravg]
    exact pay _ (oak.stable t) i
  · left;simp [h,g,oak.within.high (not_le.mp g)]
lemma Cue.base {B:NSA.Obj.{0}} [Testable B] [Nonempty B]
    (pay:Cue r k T p b) {g:(Arr B A)} (bal:Balanced g) :
    Cue r k (icomp T g) p b:=by
  intro U s i
  simp only [icomp_apply]
  have h:=pay U s i
  rw [←bal.reindex _ (lSubLast (lCueImage r k T) U)] at h
  exact h
lemma Rig.tip_covers (r:Rig I D c X Z) (p:(fixed ℝ)) (i:Stop k)
    (len:k<c.M) (vol:(Grow c.d ((Stage X k).dim) 1))
    (U:(Stage X k).Sub) (s:(r.u.pack k).Stable U) (M:Choir I D m) :
    (AlmostLE c.d (ravg (fun z:c.Time=>stock (U⊓(r.run k (tremolo M z)).ker) i) -
      rexpect (cool p m i) (stock U)) (r.tip p i M (strum c (left X i⊓U).flag))):=by
  have:=Scale.Small.testable G (Stop k)
  have:=(tiny_N c).testable
  have n:Nonempty (Stop k):=⟨i⟩
  have lm:Legal (fun z:c.Time=>tremolo M z):=legal_tremolo M
  have lr:Legal (fun z:c.Time=>r.run k (tremolo M z)) :=
    legal_fun fun P _ z=>(r.legal_run k P).app (lm.map z)
  let P:=left X i⊓U
  have oak:(r.u.pack k).Oak P.flag:=((r.u.stable_left i).inf s).oak
  have refund :
      ravg (fun z:c.Time=>stock (U⊓(r.run k (tremolo M z)).ker) i) +
        ravg (fun z:c.Time=>fill (r.run k (tremolo M z)) P.flag)=P.dim:=by
    have ls:Legal (fun z:c.Time=>stock (U⊓(r.run k (tremolo M z)).ker) i) :=
      legal_fun fun J _ z=>((legal_stock J).app
        ((((Sub.legal_inf J).app (legal_auto _ J)).app (legal_auto U J)).app
          ((((Hom.legal_ker J).app (legal_auto _ J)).app (legal_auto _ J)).app (lr.map z)))).app (legal_auto i J)
    have lf:Legal (fun z:c.Time=>fill (r.run k (tremolo M z)) P.flag) :=
      legal_fun fun J _ z=>((((legal_fill J).app (legal_auto _ J)).app (legal_auto _ J)).app
        (lr.map z)).app (legal_auto P.flag J)
    rw [←ravg_add ls lf,←ravg_const (I:=c.Time) P.dim]
    apply congrArg ravg
    funext z
    rw [stock,←inf_assoc,fill_marker]
    exact Hom.dim_inf_ker_add_image _ P
  have cost :
      (AlmostLE c.d (P.dim - rexpect (cool p m i) (stock U)) (rexpect (cool p m i) fun j=>(strum c P.flag).moment (band X j i))):=by
    have lu:=legal_stock.app (legal_auto U)
    have lmom:=lCueMom (strum c P.flag) i
    unfold rexpect
    rw [←show reval (HDist.measure (cool p m i)) (fun _=>P.dim)=P.dim from rexpect_const ..,
      ←reval_sub _ (legalK P.dim) lu]
    refine expAle (cool p m i) (legal_bin Scale.legal_sub (legalK P.dim) lu) lmom ?_
    intro j
    apply AlmostLE.trans _ (finds c P.flag oak.within vol len i j)
    rw [Sub.moment_flag,Sub.moment_flag,inf_eq_right.mpr (show P≤left X i from inf_le_left)]
    exact AlmostLE.of_le (sub_le_sub le_rfl (Sub.dim_mono (inf_le_inf le_rfl inf_le_right)))
  unfold tip
  change (AlmostLE c.d _ (_ - fill _ (strum c P.flag)))
  exact (cost.add (r.tremolo_fill M vol oak)).balance (by linarith only [refund])
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Keys Flag
variable {c:Clock G} {I D A:NSA.Obj.{0}} {X Z:C.Obj}
variable {m k:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin k)]
variable {q:(fixed ℕ)} [G.Small (HFin q)]
abbrev Setlist (q:(fixed ℕ)) (I D:NSA.Obj.{0}) (m:(fixed ℕ)) :=
  (Arr (HFin q) (Choir I D m))
def stack (M:Setlist q I D m):Choir I D (q*m) :=
  (by refine (im (ad (ad (ad (ad (ad start q) m) D) I) M) _).pick ?_;exact (fun ρ k=>ρ.2 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
namespace Rig
variable (r:Rig I D c X Z)
open scoped Classical
def pool (U:(Stage X k).Sub) (n:(fixed ℕ)) (M:Setlist q I D m) :=
  U⊓Sub.meet (fun j=>if hval j<n then (r.run k (M j)).ker else ⊤)
lemma legal_pool:Legal (r.pool (k:=k) (q:=q) (m:=m)):=by unfold pool;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Sub.legal_inf w9) (legal_auto _ w9)) ((w4.reindex w6).reindex w10)) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meet w9) (legal_auto _ w9)) (plot_proof _)) (legal_auto _ w9)) (plot_fun (fun w13 w14 _ w16=>(plot_ite (Plot.app (legal_truth _) (Lift.plot_map₂ (· < ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) w16)) ((w8.reindex w10).reindex w14))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker w13) (legal_auto _ w13)) (legal_auto _ w13)) (Plot.app (legal_run r k w13) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w13) (legal_auto _ w13)) (legal_auto _ w13)) (w12.reindex w14)) w16))) (legal_auto _ w13)))))))))))))
variable (U:(Stage X k).Sub) (M:Setlist q I D m)
lemma pool_low (n):r.pool U n M≤U:=inf_le_left
lemma le_pool (W:(Stage X k).Sub) (n) :
    W≤r.pool U n M↔W≤U ∧ ∀ j,hval j<n→W≤(r.run k (M j)).ker:=by
  rw [pool,le_inf_iff,Sub.le_meet_iff _]
  swap
  · exact legal_fun fun Q _ h=>plot_ite
      ((legal_truth Q).app (Lift.plot_map₂ (fun x y:ℕ=>x<y) (legal_hval.map h) (legal_auto n Q)))
      ((((Hom.legal_ker Q).app (legal_auto _ Q)).app (legal_auto _ Q)).app
        ((r.legal_run k Q).app ((legal_ieval_const M).map h))) (legal_auto _ Q)
  refine and_congr_right' (forall_congr' fun j => ?_)
  split <;> simp [*]
lemma pool_zero:r.pool U 0 M=U:=by
  apply le_antisymm (r.pool_low ..)
  rw [le_pool]
  exact ⟨le_rfl,fun j h=>False.elim (by (revert h;refine (ask (ad (ad start q) j) _).use ?_;rintro ⟨⟨_,q⟩,j⟩ h);omega)⟩
lemma pool_stable (s:(r.u.pack k).Stable U) (n) :
    (r.u.pack k).Stable (r.pool U n M):=by
  intro a
  rw [le_pool]
  obtain ⟨w,g⟩:=(r.le_pool U M _ n).mp le_rfl
  exact ⟨(Hom.image_mono _ w).trans (s a),fun j h =>
    (Hom.image_mono _ (g j h)).trans ((r.run_lock _).ker a)⟩
lemma pool_congr {M N:Setlist q I D m} {n} (e:∀ j,hval j<n→M j=N j) :
    r.pool U n M=r.pool U n N:=by
  unfold pool;congr 2
  funext j;split
  · rw [e j ‹_›]
  · rfl
lemma pool_step (j) :
    r.pool U (hval j+1) M=r.pool U (hval j) M⊓(r.run k (M j)).ker:=by
  apply eq_of_forall_le_iff;intro W
  rw [le_pool,le_inf_iff,le_pool,and_assoc]
  have hh (i:HFin q):hval i<hval j+1↔hval i<hval j∨i=j:=by
    refine (ask (ad (ad (ad start q) i) j) _).use ?_
    rintro ⟨⟨⟨_,q⟩,i⟩,j⟩
    change i.val<j.val+1↔i.val<j.val∨i=j
    rw [Nat.lt_add_one_iff,Nat.le_iff_lt_or_eq,Fin.ext_iff]
  simp [hh,
    or_imp,forall_and]
variable [G.Small (HFin (q*m))]
lemma runColsLegal {n:fixed ℕ} [G.Small (HFin n)] (B:Choir I D n) :
    Legal (fun i=>Hom.copi fun j:HFin k=>r.eval (B i (hval j))) :=
  legal_fun fun P _ hi =>
    (((((Hom.legal_copi P).app (legal_auto _ P)).app (plot_proof _)).app
      (legal_auto _ P)).app (legalK X P)).app
        (plot_fun fun Q u _ hj=>(r.legal_eval Q).app
          (((((legal_ieval Q).app (legal_auto _ Q)).app (legal_auto _ Q)).app
            ((legal_ieval_const B Q).app (hi.reindex u))).app
              (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q) hj))))
set_option maxHeartbeats 380000 in
lemma to_pool:U⊓(r.run k (stack M)).ker≤r.pool U q M:=by
  rw [le_pool]
  refine ⟨inf_le_left,fun j _=>inf_le_right.trans ?_⟩
  refine Sub.le_iff.mpr fun x h => ?_
  rw [Hom.mem_ker] at h ⊢
  apply El.pi_ext;intro t
  obtain ⟨v,e⟩:∃ v,stack M v=M j t:=by
    refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ I) _ D) _ m) _ q)) fun _ => ?_
    refine zx q (zs ℕ) fun _ hq => ?_
    refine zx m (zs ℕ) fun _ hm => ?_
    refine zx D (zs Type) fun _ hD => ?_
    refine zx I (zs Type) fun _ hI => ?_
    refine zd j (rep_hfin hq) fun r0 b₀ hj => ?_
    refine zd t (rep_hfin (hm.reidx r0)) fun r1 b₁ ht => ?_
    refine zd M (rep_arr (rep_hfin ((hq.reidx r0).reidx r1)) (rep_arr (rep_hfin ((hm.reidx r0).reidx r1)) (rep_arr (zs ℕ) (rep_prod ((hD.reidx r0).reidx r1) (rep_arr (rep_arr ((hI.reidx r0).reidx r1) (zs ℝ)) (zs ℤ)))))) fun r2 _ hM => ?_
    have vq:=(((hq.reidx r0).reidx r1).reidx r2)
    have vm:=(((hm.reidx r0).reidx r1).reidx r2)
    have vD:=(((hD.reidx r0).reidx r1).reidx r2)
    have vI:=(((hI.reidx r0).reidx r1).reidx r2)
    have vj:=((hj.reidx r1).reidx r2)
    have vt:=(ht.reidx r2)
    have vM:=hM
    refine zb ?_
    have l:=rep_hfin (Lift.rep_map₂ (· * ·) vq vm)
    have row:=rep_arr (zs ℕ) (rep_prod vD (rep_arr (rep_arr vI (zs ℝ)) (zs ℤ)))
    obtain ⟨v,hv⟩:=l.exists_represented (fun i=>finProdFinEquiv (b₀ (r1 (r2 i)),b₁ (r2 i)))
    refine ⟨v,?_⟩
    apply ((rep_ieval l row (f:=stack M) (by exact zr (zm (zm (zm (zm (zm zk vq) vm) vD) vI) vM)) hv).eq_iff
      (rep_ieval (rep_hfin vm) row (rep_ieval (rep_hfin vq) (rep_arr (rep_hfin vm) row) vM vj) vt)).mpr
    exact Filter.Eventually.of_forall fun i=>by dsimp only;rw [Equiv.symm_apply_apply]
  have a:=congrArg (fun y=>El.eval y v) h
  unfold run at a ⊢
  rw [Hom.eval_pi (legalK _) (r.runColsLegal (k:=k) (stack M)),e] at a
  rw [Hom.eval_pi (legalK _) (r.runColsLegal (k:=k) (M j))]
  simpa using a
lemma pool_income (i) :
    stock U i - stock (r.pool U q M) i≤((r.run k (stack M)).image U).dim:=by
  rw [stock,stock,sub_le_iff_le_add',
    ←(r.run k (stack M)).dim_inf_ker_add_image (left X i⊓U),inf_assoc]
  exact add_le_add (Sub.dim_mono (inf_le_inf le_rfl (r.to_pool ..)))
    (Sub.dim_mono (Hom.image_mono _ inf_le_right))
end Rig
variable [G.Small (HFin (q*m))]
variable [Testable A] [Nonempty A]
set_option maxHeartbeats 600000 in
lemma tally {p:(fixed ℝ)} (l:0≤p) (u:p≤1) (qm:(Grow c.d (G.res q) 1))
    (r:Rig I D c X Z) (R:(Arr A (Setlist q I D m)))
    (T:(Arr A (Choir I D (q*m)))) (eq:∀ a,T a=stack (R a))
    (b:G.R)
    (step:∀ U:(Stage X k).Sub,(r.u.pack k).Stable U →
      ∀ (j:HFin q) (i:Stop k),
      (AlmostLE c.d (ravg (fun a=>stock (r.pool U (hval j+1) (R a)) i -
        rexpect (cool p m i) (stock (r.pool U (hval j) (R a))))) b)) :
    Cue r k T p (G.res q*b):=by
  have:=Scale.Small.testable G (Stop k)
  have n:Nonempty (Stop k):=⟨finalStop k⟩
  intro U s i
  let v (n:(fixed ℕ)) :=
    ravg fun a=>rexpect (cool p ((q-n)*m) i) (stock (r.pool U n (R a)))
  have lv:Legal v:=by
    unfold v
    refine lavg (legal_fun fun _ _ hn=>plot_fun fun P u _ ha => ?_)
    refine plot_reval (legal_auto (Stop k) P) ?_ ((legal_stock P).app
      ((((r.legal_pool P).app (legal_auto U P)).app (hn.reindex u)).app ((legal_ieval_const R).map ha)))
    exact plot_read _ _ _ (plot_push _ _ (legal_auto _ P)
      (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
        (Lift.plot_map₂ (fun x y:ℕ=>x*y)
          (Lift.plot_map₂ (fun x y:ℕ=>x-y) (legal_auto q P) (hn.reindex u)) (legal_auto m P))) (legal_auto i P))))
  have cost (j:HFin q):(AlmostLE c.d (v (hval j+1) - v (hval j)) b):=by
    unfold v
    have e:(q-hval j)*m=(q-(hval j+1))*m+m:=by
      refine (ask (ad (ad (ad start q) j) m) _).use ?_
      rintro ⟨⟨⟨_,q⟩,j⟩,m⟩
      change (q-j.val)*m=(q-(j.val+1))*m+m
      have hj:j.val<q:=j.isLt
      have g:∀ x y:ℕ,y<x→x-y=x-(y+1)+1:=by intros;omega
      rw [g q j.val hj,add_mul,one_mul]
    let h t a:=stock (r.pool U (hval j+1) (R a)) t -
        rexpect (cool p m t) (stock (r.pool U (hval j) (R a)))
    have lh:Legal h:=by unfold h;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Scale.legal_sub w5) (Plot.app (Plot.app (legal_stock w5) (Plot.app (Plot.app (Plot.app (Rig.legal_pool r w5) (legal_auto U w5)) (legal_auto _ w5)) (Plot.app (legal_ieval_const R w5) w8))) (w4.reindex w6))) (plot_reval (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (w4.reindex w6))))) (Plot.app (legal_stock w5) (Plot.app (Plot.app (Plot.app (Rig.legal_pool r w5) (legal_auto U w5)) (legal_auto _ w5)) (Plot.app (legal_ieval_const R w5) w8))))))))))
    let Q:=cool p ((q-(hval j+1))*m) i
    have ls (n):Legal (fun a=>stock (r.pool U n (R a))) :=
      legal_fun fun P _ a=>(legal_stock P).app
        ((((r.legal_pool P).app (legal_auto U P)).app (legal_auto n P)).app
          ((legal_ieval_const R P).app a))
    have lc:Legal (fun t a=>rexpect (cool p m t) (stock (r.pool U (hval j) (R a)))) :=
      legal_fun fun _ _ t=>plot_fun fun P w _ a=>plot_reval (legal_auto _ P)
        (plot_read _ _ _ (plot_push _ _ (legal_auto _ P)
          (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) (t.reindex w))))) ((ls _).map a)
    have le:Legal (fun a=>rexpect Q (stock (r.pool U (hval j+1) (R a)))) :=
      legal_fun fun P _ a=>plot_reval (legal_auto _ P) (legal_auto (HDist.measure Q) P)
        ((ls _).map a)
    have lr:Legal (fun a=>rexpect Q fun t=>rexpect (cool p m t) (stock (r.pool U (hval j) (R a)))) :=
      legal_fun fun P _ a=>plot_reval (legal_auto _ P) (legal_auto (HDist.measure Q) P)
        ((lFlip lc).map a)
    have g:(AlmostLE c.d (rexpect (cool p ((q-(hval j+1))*m) i) (fun t=>ravg (h t))) b):=by
      simpa only [rexpect_const] using expAle Q (lavg lh) (legalK b) (step U s j)
    unfold ravg rexpect at g;rw [reval_comm _ _ lh] at g
    apply AlmostLE.trans _ g
    apply AlmostLE.of_le
    apply le_of_eq
    rw [e]
    simp only [cool_add p _ m i _ (legal_stock.app (legal_auto _))]
    rw [←ravg_sub le lr]
    change ravg _=ravg (fun a=>rexpect Q fun t=>h t a)
    apply congrArg ravg
    funext a
    exact (reval_sub (HDist.measure Q) ((ls (hval j+1)).app (legal_auto a))
      ((lFlip lc).app (legal_auto a))).symm
  have gain:(AlmostLE c.d (v q - v 0) (G.res q*b)):=by
    rw [←lv.sum_step]
    have ld:Legal (fun i:HFin q=>v (hval i+1) - v (hval i)) :=
      legal_fun fun P _ hi=>((Scale.legal_sub P).app
        (lv.map (Lift.plot_map₂ (· + ·) (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi))
          (legal_auto _ P)))).app (lv.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi)))
    have:=Scale.Small.testable G (HFin q)
    rcases isEmpty_or_nonempty (HFin q) with hem|hne
    · have ht:=Scale.sum_mono ld (legalK b) (fun j=>isEmptyElim j)
      rw [Scale.sum_const,hcard_hFin] at ht
      exact AlmostLE.of_le ht
    obtain ⟨j,mx⟩:=ld.exists_max
    have z:=Scale.sum_mono ld (legalK (v (hval j+1)-v (hval j))) mx
    rw [Scale.sum_const,hcard_hFin] at z
    have pos:0≤(q:Hy ℝ):=by
      refine (ask (ad start q) _).use ?_;rintro ⟨_,q⟩;positivity
    exact (AlmostLE.of_le z).trans ((cost j).mul_left_nonneg
      (by simpa using (Scale.res_le_iff G.mod_zero (mod_fin G q)).mpr (.of_le pos)) qm)
  apply AlmostLE.trans _ gain
  apply AlmostLE.of_le
  have last:v q=ravg fun a=>stock (r.pool U q (R a)) i:=by
    unfold v
    apply congrArg ravg;funext a;rw [show (q-q)*m=0 by (refine (ask (ad (ad start q) m) _).use ?_;rintro ⟨⟨_,q⟩,m⟩);simp,cool_zero _ _ _ (legal_stock.app (legal_auto _))]
  have start:v 0=rexpect (cool p (q*m) i) (stock U):=by
    unfold v;rw [show q-0=q by (refine (ask (ad start q) _).use ?_;rintro ⟨_,q⟩);simp]
    simp [Rig.pool_zero]
  have x:stock U i - v q≤ravg (fun a=>((r.run k (T a)).image U).dim):=by
    have ls:Legal (fun a=>stock (r.pool U q (R a)) i) :=
      legal_fun fun P _ a=>((legal_stock P).app
        ((((r.legal_pool P).app (legal_auto U P)).app (legal_auto q P)).app
          ((legal_ieval_const R P).app a))).app (legal_auto i P)
    rw [last,←ravg_const (I:=A) (stock U i),←ravg_sub (legalK _) ls]
    refine ravg_mono (legal_bin Scale.legal_sub (legalK _) ls) (lSubLast (lCueImage r k T) U) ?_
    intro a
    rw [eq];exact r.pool_income ..
  have y:rexpect (cool p (q*m) i) (fun j=>(band X j i⊓U).dim) ≤ stock U i - v 0:=by
    have ls:=legal_stock.app (legal_auto U)
    rw [start,←rexpect_const (cool p (q*m) i) (stock U i)]
    unfold rexpect
    rw [←reval_sub _ (legalK _) ls]
    refine reval_mono_on _ (lSubLast (lCueBand X i) U)
      (legal_bin Scale.legal_sub (legalK _) ls) ?_
    intro j h
    exact band_bound U (cool_support l u _ _ _ h)
  linarith only [x,y]
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Keys Flag
variable {c:Clock G} {I D A:NSA.Obj.{0}} {X Z:C.Obj}
variable {m k:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin k)]
lemma Rig.Laser.error_nonneg {r:Rig I D c X Z} {P p h} [Nonempty D] (L:r.Laser P p h) :
    0≤h :=
  le_trans (add_nonneg (sub_nonneg.mpr (Sub.dim_mono le_top)) (Sub.dim_nonneg _))
    (L.loss Classical.ofNonempty)
def monoRow (T:(Arr A (Play I D))):(Arr A (Choir I D 1)) :=
  (by refine (im (ad (ad (ad (ad start A) D) I) T) _).pick ?_;exact (fun ρ a x x_1=>ρ.2 a))
private lemma monoRowEval (T:Arr A (Play I D)):∀ a u t,monoRow T a u t=T a:=by
  intro a u t
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ I) _ D) _ A)) fun _ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx D (zs Type) fun _ hD => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx t (zs ℕ) fun _ ht => ?_
  refine zd a hA fun r0 _ ha => ?_
  refine zd u (rep_hfin (zs 1)) fun r1 _ hu => ?_
  refine zd T (rep_arr ((hA.reidx r0).reidx r1) (rep_prod ((hD.reidx r0).reidx r1) (rep_arr (rep_arr ((hI.reidx r0).reidx r1) (zs ℝ)) (zs ℤ)))) fun r2 _ hT => ?_
  have vA:=(((hA.reidx r0).reidx r1).reidx r2)
  have vD:=(((hD.reidx r0).reidx r1).reidx r2)
  have vI:=(((hI.reidx r0).reidx r1).reidx r2)
  have vt:=(((ht.reidx r0).reidx r1).reidx r2)
  have va:=((ha.reidx r1).reidx r2)
  have vu:=(hu.reidx r2)
  have vT:=hT
  have l:=rep_prod vD (rep_arr (rep_arr vI (zs ℝ)) (zs ℤ))
  have k:=rep_hfin (zs (j:=r2.stage) (1:ℕ))
  refine zb ?_
  apply ((rep_ieval (zs ℕ) l
    (rep_ieval k (rep_arr (zs ℕ) l)
      (rep_ieval vA (rep_arr k (rep_arr (zs ℕ) l)) (f:=monoRow T)
        (by exact zr (zm (zm (zm (zm zk vA) vD) vI) vT)) va) vu) vt).eq_iff
      (rep_ieval vA l vT va)).mpr
  exact Filter.Eventually.of_forall fun _=>rfl
lemma first_row {P ε} [c.Fast] [G.Small (HFin 1)] (ok:OK c P)
    (i:Short c I) (d:Short c D) (s:Supply c V)
    (pos:0<ε) (low:(Grow c.d 1 ε)) :
    ∃ T:Draw c (Choir I D 1),Ticketed V P ε T:=by
  obtain ⟨T,good⟩:=phase ok i d s pos low
  have:=d.slim.ne
  let S:Draw c (Choir I D 1):=⟨T.U,T.slim,monoRow T.read⟩
  refine ⟨S,?_⟩
  intro k _ _ X Z embed r p h L U stable v
  have:=Scale.Small.testable G (Stop k)
  have lg:=lSubLast (lCueImage r k S.read) U
  rw [hnatCast_one,Scale.res_one,one_mul,
    cool_one L.nonneg L.le_one _ _ (lSubLast (lCueBand X v) U),Keys.diagonal,
    bot_inf_eq,Sub.dim_bot,mul_zero,zero_add]
  rcases em (hval v=0) with e|e
  · rw [band,empty X e,bot_inf_eq,bot_inf_eq,Sub.dim_bot,mul_zero]
    exact AlmostLE.of_le ((sub_le_self _ (avgNoneg lg (fun _=>Sub.dim_nonneg _))).trans
      (add_nonneg L.error_nonneg pos.le))
  obtain ⟨j,ej⟩:∃ j:HFin k,hval v=hval j+1:=by
    (revert e;refine (ask (ad (ad start k) v) _).use ?_;rintro ⟨⟨_,k⟩,v⟩ e)
    change v.val≠0 at e
    have hl:v.val<k+1:=v.isLt
    change ∃ i:Fin k,v.val=i.val+1
    exact ⟨⟨v.val-1,by omega⟩,by simp;omega⟩
  obtain ⟨o⟩:Nonempty (HFin 1):=by
    refine (ask start _).use ?_
    intro
    infer_instance
  have em:Embeds X V:=Embeds.trans ⟨_,key_inj X j⟩ embed
  let W:=(key X j).preimage U
  apply AlmostLE.trans _ (good r L em W (stable.preimage (r.u.key_lock j)))
  apply AlmostLE.of_le
  apply sub_le_sub
  · refine mul_le_mul_of_nonneg_left ?_ (samResRange (G:=G) L.nonneg L.le_one).1
    rw [←(key_inj X j).dim_image W]
    unfold W;rw [Hom.image_preimage]
    exact Sub.dim_mono (inf_le_inf (band_key X v j ej) le_rfl)
  · change _≤ravg (fun a:T.U=>((r.run k (S.read a)).image U).dim)
    have le:Legal (fun a=>r.eval (T.read a)) :=
      legal_fun fun J _ h=>(r.legal_eval J).app ((legal_ieval_const T.read J).app h)
    refine ravg_mono (lSubLast (lImDim le) W) lg ?_
    intro a
    have eq:S.read a o (hval j)=T.read a:=by
      change monoRow T.read a o (hval j)=_
      exact monoRowEval _ _ _ _
    rw [←eq, ←Rig.entry,Hom.image_comp,Hom.image_comp]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (Hom.image_mono _ (Hom.image_le.mpr le_rfl)))
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Keys Flag
variable {c:Clock G} {I D A:NSA.Obj.{0}} {X Z:C.Obj}
variable {m k:(fixed ℕ)} [G.Small (HFin k)]
namespace Site
variable (s:Site c V)
abbrev PathSeed:=Trail c.t s.J
abbrev Chip:=(ProdObj s.PathSeed c.Time)
abbrev Book:=Deck c.q s.Chip
abbrev Trip:=(ProdObj s.Book s.I)
private lemma trailRate (c:Clock G):Grow 2 (c.t:Hy ℝ) (c.q:Hy ℝ):=by
  have h:Grow (c.L:Hy ℝ) (c.t:Hy ℝ) 1:=by
    rw [c.t_trigger]
    exact (Grow.selfBound _).mulOne
      ((Grow.of_nonneg_le (trop_hnatCast _) c.g_trigger.2).trans (Grow.selfBound _))
  exact (c.L_trigger.2.lower h).toWeaker.grow
private lemma trailBudget:Budget s.PathSeed ((c.q:Hy ℝ)^2):=by
  refine (s.tiny.prod (tiny_bit c)).deck ?_
  rw [sq]
  exact (Grow.refl _).mul (trailRate c)
lemma book_slim:Slim c s.Book:=by
  have m:Grow 2 (c.q:Hy ℝ) ((c.q:Hy ℝ)^2):=by
    simpa using qPow c (by decide:1≤2)
  refine (s.trailBudget.prod ((tiny_N c).mono m)).deck ?_
  rw [←pow_succ];exact (qPow c (by decide:3≤4))
lemma trip_slim:Slim c s.Trip:=s.book_slim.prod s.slim
instance:Testable (Trail c.t s.J):=s.trailBudget.test c (qPow c (by decide:2≤10))
instance:Testable s.Chip:=by
  have:Testable c.Time:=(tiny_N c).testable
  unfold Chip PathSeed
  infer_instance
instance:Testable (Deck c.t s.J) :=
  deck_test s.tiny.slim ((trailRate c).trans (by simpa using qPow c (by decide:1≤6)))
instance:Testable s.Book:=s.book_slim.testable
structure March (T:(Arr s.I (Choir I D m))) where
  g:Net s.I s.Chip
  back (h):g h=hsymm (walk s.p (ifst h) c.t)
  path:(Arr s.Trip (Setlist c.q I D m))
  leg (w) (j):path w j =
    tremolo (T (Path.route g (ifst w) (hval j+1) (isnd w))) (isnd (ifst w j))
  out:(Arr s.Trip (Choir I D (c.q*m)))
  piled (w):out w=stack (path w)
private def tuneSamp (I D:NSA.Obj.{0}) (n:fixed ℕ) :
    Arr (fixed ℤ) (Arr (Arr (fixed ℕ) (Play I D)) (Arr (fixed ℕ) (Play I D))) :=
  (by refine (im (ad (ad (ad start I) D) n) _).pick ?_
      exact (fun ρ z a j=>((a j).1,fun y=>(a j).2 y+z*((ρ.2-(j+1):ℕ):ℤ))))
private def pileS (M:Setlist c.q I D m):Choir I D (c.q*m):=by
  let q:=c.q
  let a:=Prog.push Unit (fun _=>ℕ) _ Prog.empty q
  let b:=Prog.push _ (fun _=>ℕ) _ a m
  let h:=Prog.push _ (fun _=>Type) _ b D
  let t:=Prog.push _ (fun _=>Type) _ h I
  let u:=Prog.push _ (fun v=>Fin v.1.1.1.2→Fin v.1.1.2→ℕ →
    v.1.2×((v.2→ℝ)→ℤ)) _ t M
  refine Prog.read _ (fun v=>Fin (v.1.1.1.1.2*v.1.1.1.2)→ℕ →
    v.1.1.2×((v.1.2→ℝ)→ℤ)) (fun ρ k =>
      ρ.2 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) u _ ?_
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ I) _ D) _ m) _ q)) fun _ => ?_
  refine zx q (zs ℕ) fun _ hq => ?_
  refine zx m (zs ℕ) fun _ hm => ?_
  refine zx D (zs Type) fun _ hD => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zd M (rep_arr (rep_hfin hq) (rep_arr (rep_hfin hm) (rep_arr (zs ℕ) (rep_prod hD (rep_arr (rep_arr hI (zs ℝ)) (zs ℤ)))))) fun r0 _ hM => ?_
  have vq:=(hq.reidx r0)
  have vm:=(hm.reidx r0)
  have vD:=(hD.reidx r0)
  have vI:=(hI.reidx r0)
  have vM:=hM
  exact zb (zg (zm (zm (zm (zm (zm zk vq) vm) vD) vI) vM)
    (rep_arr (rep_hfin (Lift.rep_map₂ (· * ·) vq vm))
      (rep_arr (zs ℕ) (rep_prod vD (rep_arr (rep_arr vI (zs ℝ)) (zs ℤ))))))
private lemma fWriteS {B:NSA.Obj.{0}} {n:fixed ℕ} (x:Deck n B) (j:HFin n) (b:B) :
    Deck.write x (hval j) b j=b:=by
  refine (ask (ad (ad (ad (ad (ad start B) n) x) j) b) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,B⟩,n⟩,x⟩,j⟩,b⟩;simp
private lemma fOtherS {B:NSA.Obj.{0}} {n:fixed ℕ} (x:Deck n B) (i j:HFin n) (b:B)
    (h:hval i<hval j):Deck.write x (hval j) b i=x i:=by
  revert h
  refine (ask (ad (ad (ad (ad (ad (ad start B) n) x) i) j) b) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,B⟩,n⟩,x⟩,i⟩,j⟩,b⟩ h;simp [h.ne]
lemma march (T):Nonempty (s.March (m:=m) (I:=I) (D:=D) T):=by
  obtain ⟨g,back⟩:∃ g:Net s.I s.Chip, ∀ h,g h=hsymm (walk s.p (ifst h) c.t):=by
    have l:Legal (fun h:s.Chip=>hsymm (walk s.p (ifst h) c.t)):=by
      refine legal_fun fun Q _ hh => ?_
      unfold hsymm
      exact plot_read _ _ _ (plot_push _ _ (legal_auto _ Q)
        (((routePS (n:=c.t) (Path.stay s.p)).map (legal_ifst.map hh)).app (legal_auto c.t Q)))
    obtain ⟨g,e⟩:=l.internal
    exact ⟨g,fun h=>congrFun e.symm h⟩
  obtain ⟨path,leg⟩:∃ path:(Arr s.Trip (Setlist c.q I D m)), ∀ w j,
      path w j=tremolo (T (Path.route g (ifst w) (hval j+1) (isnd w))) (isnd (ifst w j)):=by
    have:Testable (HFin c.q):=(tiny_q c).slim.testable
    refine mkPairS _ ?_
    have le:Legal (fun M:Choir I D m=>fun z:c.Time=>tremolo M z):=by
      refine legal_fun fun _ _ hM=>plot_fun fun Q v _ hz => ?_
      unfold tremolo icomp
      exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ Q)
        ((legal_ieval_const (tuneSamp I D c.M)).map (Lift.plot_map (fun j:ℕ=>(j:ℤ)) (legal_hval.map hz)))) (hM.reindex v))
    refine legal_fun fun _ _ hw=>plot_fun fun Q r _ hj => ?_
    have hx:=legal_ifst.map (hw.reindex r)
    have hi:=legal_isnd.map (hw.reindex r)
    have ht:=Lift.plot_map₂ (fun a b:ℕ=>a+b) (legal_hval.map hj) (legal_auto 1 Q)
    have hf:=(((routeS (n:=c.q) g).map hx).app ht).app hi
    exact (le.map ((legal_ieval_const T).map hf)).app (legal_isnd.map
      (((((legal_ieval Q).app (legal_auto (HFin c.q) Q)).app (legal_auto s.Chip Q)).app hx).app hj))
  obtain ⟨out,piled⟩:∃ out:(Arr s.Trip (Choir I D (c.q*m))), ∀ w,out w=stack (path w):=by
    have ls:Legal (fun w=>pileS (c:=c) (path w)):=by
      refine legal_fun fun P _ hw => ?_
      dsimp only [pileS]
      refine plot_read _ _ _ ?_
      exact plot_push _ _ (legal_auto _ P) ((legal_ieval_const path).map hw)
    obtain ⟨v,hv⟩:=ls.internal
    exact ⟨v,fun w=>congrFun hv.symm w⟩
  exact ⟨⟨g,back,path,leg,out,piled⟩⟩
namespace March
variable {s} {T:(Arr s.I (Choir I D m))} (μ:s.March T)
variable (j:HFin c.q)
def anchor (x:s.Book) (v:s.I):s.Trip :=
  ipair x (hsymm (Path.route μ.g x (hval j)) v)
def view (x:s.Book) (v:s.I) (y:s.PathSeed) (z:c.Time):s.Trip :=
  μ.anchor j (Deck.write x (hval j) (ipair y z)) (walk s.p y c.t v)
lemma legal_anchor:Legal μ.anchor :=
  legal_fun fun _ _ hj=>plot_fun fun _ v _ hx=>plot_fun fun P w _ hi =>
    (legal_ipair.map (hx.reindex w)).app
      ((revPS.map (((routePS (n:=c.q) μ.g).map (hx.reindex w)).app
        (legal_hval.map ((hj.reindex v).reindex w)))).app hi)
lemma legal_view:Legal μ.view:=by
  refine legal_fun fun _ _ hj=>plot_fun fun _ v _ hx=>plot_fun fun _ r _ hi =>
    plot_fun fun _ u _ hy=>plot_fun fun P t _ hz => ?_
  have j':=(((hj.reindex v).reindex r).reindex u).reindex t
  have x':=((hx.reindex r).reindex u).reindex t
  have i':=(hi.reindex u).reindex t
  have y':=hy.reindex t
  have m:=(((writePS (B:=s.Chip) (n:=c.q)).map (legal_hval.map j')).app
    ((legal_ipair.map y').app hz)).app x'
  have a:=(((routeS (n:=c.t) (Path.stay s.p)).map y').app (legal_auto c.t P)).app i'
  exact ((μ.legal_anchor.map j').app m).app a
lemma refresh (f:s.Trip→G.R) (lf:Legal f) :
    ravg f=ravg fun x=>ravg fun v=>ravg fun y=>ravg fun z=>f (μ.view j x v y z):=by
  have lf₁:Legal (fun x:s.Book=>fun v:s.I=>f (ipair x v)) :=
    legal_fun fun _ _ x=>plot_fun fun _ w _ v =>
      lf.map ((legal_ipair.map (x.reindex w)).app v)
  have:Testable c.Time:=(tiny_N c).testable
  rw [ravg_pair _ lf,Deck.refresh (hval j) _ (lavg lf₁)]
  apply congrArg ravg
  funext x
  have l₀:Legal (fun a:s.Chip=>fun v:s.I =>
      f (ipair (Deck.write x (hval j) a) v)) :=
    legal_fun fun P _ a=>lf₁.map
      (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) a) (legal_auto x P)))
  have l₁:Legal (fun v y z=>f (μ.view j x v y z)) :=
    legal_fun fun _ _ v=>plot_fun fun _ u _ y=>plot_fun fun P w _ z =>
      lf.map ((((((μ.legal_view P).app (legal_auto j P)).app (legal_auto x P)).app
        ((v.reindex u).reindex w)).app (y.reindex w)).app z)
  rw [ravg_pair _ (lavg l₀),ravg_swap (I:=s.I) _ (lAvgTail l₁)]
  apply congrArg ravg
  funext y
  have l₂:Legal (fun v z=>f (μ.view j x v y z)) :=
    legal_fun fun P _ v=>(l₁.map v).app (legal_auto y P)
  rw [ravg_swap (I:=s.I) _ l₂]
  apply congrArg ravg
  funext z
  let b:=Deck.write x (hval j) (ipair y z)
  let e:=hsymm (Path.route μ.g b (hval j))
  have le:Legal (fun v=>f (ipair b (e v))) :=
    legal_fun fun P _ v=>(lf₁.map (legal_auto b P)).app
      (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) v))
  change ravg (fun v=>f (ipair b v)) =
    ravg (fun v=>f (ipair b (e (walk s.p y c.t v))))
  rw [ravg_equiv (walk ..) _ le,ravg_equiv e _ (lf₁.app (legal_auto b))]
variable (x:s.Book) (v:s.I) (y:s.PathSeed) (z:c.Time)
lemma here:μ.path (μ.view j x v y z) j=tremolo (T v) z:=by
  rw [leg]
  simp only [view,anchor,ifst_ipair,isnd_ipair]
  rw [Path.route_write _ _ _ _ le_rfl,
    Path.route_step _ _ _ (by (refine (ask (ad (ad start c.q) j) _).use ?_;rintro ⟨⟨_,pc0⟩,j⟩);exact j.isLt),happly_symm_apply,
    back,ifst_ipair,hsymm_apply_apply]
  rw [fWriteS,isnd_ipair]
lemma earlier (i:HFin c.q) (h:hval i<hval j) :
    μ.path (μ.view j x v y z) i=μ.path (μ.anchor j x (walk s.p y c.t v)) i:=by
  rw [leg,leg]
  simp only [view,anchor,ifst_ipair,isnd_ipair]
  rw [Path.route_write _ _ _ _ le_rfl,Path.route_write _ _ _ _ (by (revert h;refine (ask (ad (ad (ad start c.q) i) j) _).use ?_;rintro ⟨⟨⟨_,pc0⟩,i⟩,j⟩ h);exact Nat.succ_le_of_lt h)]
  rw [fOtherS _ _ _ _ h]
variable [G.Small (HFin c.q)] [G.Small (HFin (c.q*m))] [c.Fast]
variable [G.Small (HFin m)]
set_option maxHeartbeats 430000 in
lemma cue (r:Rig I D c X Z) (p:(fixed ℝ)) (l:0≤p) (u:p≤1)
    (len:k<c.M) (vol:(Grow c.d V.dim 1)) (embed:Embeds (Stage X k) V)
    (b:G.R) (pay:Cue r k T p b) :
    Cue r k μ.out p (G.res c.q*b):=by
  have size:=embed.vol vol
  have:Testable c.Time:=(tiny_N c).testable
  have:=Scale.Small.testable G (Stop k)
  apply tally l u (c.resMod (Grow.selfBound _)) r μ.path _ μ.piled
  intro U h j i
  let f (a:s.Trip):=stock (r.pool U (hval j+1) (μ.path a)) i -
    rexpect (cool p m i) (stock (r.pool U (hval j) (μ.path a)))
  have lf:Legal f:=by
    refine legal_fun fun Q _ ha => ?_
    have lR:=(legal_ieval_const μ.path).map ha
    have hU:=((r.legal_pool (k:=k) (q:=c.q) (m:=m) Q).app (legal_auto U Q))
    exact ((Scale.legal_sub Q).app
      (((legal_stock Q).app ((hU.app (legal_auto (hval j+1) Q)).app lR)).app (legal_auto i Q))).app
      (plot_reval (legal_auto (Stop k) Q) (legal_auto (HDist.measure (cool p m i)) Q)
        ((legal_stock Q).app ((hU.app (legal_auto (hval j) Q)).app lR)))
  have ls:Legal (fun x v y z=>f (μ.view j x v y z)) :=
    legal_fun fun _ _ hx=>plot_fun fun _ u _ hv=>plot_fun fun _ w _ hy =>
      plot_fun fun P t _ hz=>lf.map
        ((((((μ.legal_view P).app (legal_auto j P)).app (((hx.reindex u).reindex w).reindex t)).app
          ((hv.reindex w).reindex t)).app (hy.reindex t)).app hz)
  change AlmostLE c.d (ravg f) b
  rw [μ.refresh j f lf]
  refine avgAleConst (lavg (lAvgTail (lAvgTail₂ ls))) ?_
  intro x
  let W v:=r.pool U (hval j) (μ.path (μ.anchor j x v))
  have stable (v):(r.u.pack k).Stable (W v):=r.pool_stable _ _ h _
  let F v:=strum c (left X i⊓W v).flag
  have oak (v):(r.u.pack k).Oak (F v) :=
    Beat.strum_oak ((r.u.stable_left i).inf (stable v)).oak
  have lt:Legal (fun v=>r.tip p i (T v)) :=
    legal_fun fun J _ a=>((((r.legal_tip J).app (legal_auto p J)).app (legal_auto i J)).app
      ((legal_ieval_const T J).app a))
  have lF:Legal F:=by
    unfold F W
    exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (legal_strum c w1) (Plot.app (Plot.app (Sub.legal_flag w1) (legal_auto _ w1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf w1) (legal_auto _ w1)) (legal_auto _ w1)) (Plot.app (Plot.app (Plot.app (Rig.legal_pool r w1) (legal_auto U w1)) (legal_auto _ w1)) (Plot.app (legal_ieval_const μ.path w1) (Plot.app (Plot.app (Plot.app (legal_anchor μ w1) (legal_auto j w1)) (legal_auto x w1)) w4)))))))))
  have l₃:Grow c.d 3 1:=by
    have u:=(Grow.twoBound c.d).add (Grow.refl 1)
    norm_num at u
    exact u
  have d:=decouple s.p (s.expands.base embed) size F lF
    (fun v=>(oak v).within)
    (fun v=>r.tip p i (T v)) lt (fun v=>r.tip_mid p i (T v))
    (l₃.add (l₃.mulOne size)) (fun v=>r.tip_lip p i (T v)) b
    (fun H w inv=>pay.tip i ⟨w,fun a=>inv _ (fun v=>(oak v).via a)⟩)
  apply AlmostLE.trans _ d
  have lh:Legal (fun v=>fun y:s.PathSeed=>r.tip p i (T v) (F (walk s.p y c.t v))) :=
    legal_fun fun _ _ hv=>plot_fun fun J w _ hy=>(lt.map (hv.reindex w)).app
      (lF.map ((((routeS (n:=c.t) (Path.stay s.p)).map hy).app (legal_auto c.t J)).app (hv.reindex w)))
  have lx:=ls.app (legal_auto x)
  refine avgAle (lavg (lAvgTail lx)) (lavg lh) ?_
  intro v
  refine avgAle (lavg (lx.app (legal_auto v))) (lh.app (legal_auto v)) ?_
  intro y
  apply AlmostLE.trans _ (r.tip_covers p i len size _ (stable (walk s.p y c.t v)) (T v))
  apply AlmostLE.of_le
  apply le_of_eq
  let B:=W (walk s.p y c.t v)
  have lm:Legal (fun z:c.Time=>tremolo (T v) z):=legal_tremolo _
  have lz:Legal (fun z:c.Time=>stock (B⊓(r.run k (tremolo (T v) z)).ker) i) :=
    legal_fun fun J _ z=>((legal_stock J).app
      ((((Sub.legal_inf J).app (legal_auto _ J)).app (legal_auto B J)).app
        ((((Hom.legal_ker J).app (legal_auto _ J)).app (legal_auto _ J)).app
          ((r.legal_run k J).app (lm.map z))))).app (legal_auto i J)
  rw [←ravg_const (I:=c.Time) (rexpect (cool p m i) (stock B)),←ravg_sub lz (legalK _)]
  apply congrArg ravg
  funext z
  unfold f B W
  rw [r.pool_step,r.pool_congr U (μ.earlier j x v y z),μ.here]
end March
end Site
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Keys Flag
variable {c:Clock G} {I D A:NSA.Obj.{0}} {X Z:C.Obj}
variable {m k:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin k)]
variable {P:(fixed ℝ)} {ε:G.R}
def Can (c:Clock G) (I D:NSA.Obj.{0}) (V:C.Obj) (P:(fixed ℝ)) (ε:G.R) (n:(fixed ℕ)) :=
  ∀ [G.Small (HFin n)], ∃ T:Draw c (Choir I D n),Ticketed V P ε T
namespace Can
variable [c.Fast]
lemma step (supply:Supply c V) (vol:(Grow c.d V.dim 1))
    (win:Can c I D V P ε m) :
    Can c I D V P ε (c.q*m):=by
  intro _
  have:G.Small (HFin c.q):=Scale.small_hFin c.modQ
  obtain ⟨T,w⟩:=win
  obtain ⟨s,g,bal⟩:=supply T.slim
  obtain ⟨μ⟩:=s.march (icomp T.read g)
  refine ⟨⟨_,s.trip_slim,μ.out⟩, ?_⟩
  intro k _ len X Z embed r p h L
  rw [hnatCast_mul,Scale.res_mul (mod_fin G c.q) (mod_fin G m),mul_assoc]
  exact μ.cue r p L.nonneg L.le_one len vol embed _ ((w k len embed r L).base bal)
omit [c.Fast] in
lemma powers (a:ℕ) :
    (1:(fixed ℝ))≤(c.q^a:(fixed ℕ))∧(Grow ((c.q:(fixed ℝ))) (((c.q^a:(fixed ℕ)):(fixed ℝ))) 1):=by
  rw [hnatCast_pow]
  exact ⟨one_le_pow₀ (c.q_trigger.2.lt_of_mod (Grow.refl 1) (trop_hnatCast _)).le,pow_mod _ _⟩
lemma run (ok:OK c P) (i:Short c I) (d:Short c D)
    (supply:Supply c V) (vol:(Grow c.d V.dim 1))
    (pos:0<ε) (low:(Grow c.d 1 ε)) (a:ℕ) :
    Can c I D V P ε (c.q^a):=by
  induction a with
  | zero =>
    rw [pow_zero];intro _
    exact first_row ok i d supply pos low
  | succ a ih =>
    rw [pow_succ']
    have:G.Small (HFin (c.q^a)) :=
      Scale.small_hFin ((powers (c:=c) a).2.expand c.modQ)
    intro _
    exact ih.step supply vol
end Can
lemma lKerDim (r:Rig I D c X Z) (k) [G.Small (HFin k)]
    (T:Arr A (Choir I D m)):Legal (fun a=>(r.run k (T a)).ker.dim) :=
  legal_fun fun P _ a=>((Sub.legal_dim P).app (legal_auto _ P)).app
    ((((Hom.legal_ker P).app (legal_auto _ P)).app (legal_auto _ P)).app
      ((r.legal_run k P).app ((legal_ieval_const T P).app a)))
lemma Cue.cash [Testable A] [Nonempty A]
    (r:Rig I D c X Z) {p:(fixed ℝ)} (l:0≤p) (u:p≤1)
    (len:(k:(fixed ℝ))≤p*m)
    {T:(Arr A (Choir I D m))} {b h:G.R}
    (nn:0≤b) (sq:G.res m≤b^2) (pay:Cue r k T p h) :
    (AlmostLE c.d (ravg (fun a=>(r.run k (T a)).ker.dim)) (h+b*X.dim)):=by
  have:=Scale.Small.testable G (Stop k)
  let S:=cool p m (finalStop k)
  have e:(Stage X k).dim - b*X.dim ≤
      rexpect S (fun j=>(band X j (finalStop k) ⊓ ⊤).dim):=by
    have e:rexpect S (index G)≤b:=cool_end l u m (mod_fin G m) len nn sq
    apply (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right e X.dim_nonneg)).trans
    have li:=legal_index (k:=k) (G:=G)
    rw [mul_comm (rexpect S (index G)),←rexpect_const S (Stage X k).dim]
    unfold rexpect
    rw [←reval_mul _ _ li,←reval_sub _ (legalK _) (avgMul li X.dim)]
    refine reval_mono _ (legal_bin Scale.legal_sub (legalK _) (avgMul li X.dim))
      (lSubLast (lCueBand X (finalStop k)) ⊤) ?_
    intro j
    rw [inf_top_eq,band_last,mul_comm]
  have g:ravg (fun a=>((r.run k (T a)).image ⊤).dim) =
      (Stage X k).dim - ravg (fun a=>(r.run k (T a)).ker.dim):=by
    rw [←ravg_const (I:=A) (Stage X k).dim,←ravg_sub (legalK _) (lKerDim r k T)]
    apply congrArg ravg
    funext a
    rw [Hom.image_top,eq_sub_iff_add_eq']
    exact Hom.dim_ker_add_range _
  have t:=pay ⊤ (Beat.stable_top _) (finalStop k)
  rw [g] at t
  unfold S at e
  exact t.balance (by linarith only [e])
lemma sampling (c:Clock G) (V:C.Obj):Sampling c V:=by
  intro _ port vol I D _ _ ii dd ni nd P p2 pm ε pos low a _
  have n:=Can.powers (c:=c) a
  let j:=G.res (c.q^a:(fixed ℕ))
  have jp:0<j:=by
    have m:=n.2.expand c.modQ
    exact zero_lt_one.trans_le (by simpa [j] using (Scale.res_le_iff G.mod_one m).mpr (.of_le n.1))
  have jm:Grow c.d j 1:=c.resMod n.2
  let δ:=ε/2/j
  obtain ⟨T,w⟩:=Can.run (c:=c) (ε:=δ) ⟨p2,pm⟩ ⟨ii,ni⟩ ⟨dd,nd⟩ (port.supply vol) vol
    (by unfold δ;positivity) (by
      have ld:=jm.rightOne δ
      unfold δ at ld
      rw [div_mul_cancel₀ _ jp.ne'] at ld
      have lh:=(Grow.twoBound c.d).rightOne (ε/2)
      rw [div_mul_cancel₀ _ (by norm_num:(2:G.R)≠0)] at lh
      exact (low.trans lh).trans ld) a
  refine ⟨⟨T.U,T.read⟩,?_⟩
  intro k _ X Z r p h L len f hf b nn sq
  change ∃ s,(r.run k (T.read s)).ker.dim≤j*h+b*X.dim+ε
  have cap:k<c.M:=by
    apply (hnatCast_lt (α:=ℝ)).mp
    apply lt_of_le_of_lt len
    apply c.M_trigger.2.lt_of_mod _ (trop_hnatCast _)
    exact ((Grow.of_nonneg_le L.nonneg L.le_one).mulOne n.2).expand
      (Grow.of_not_flip c.S_trigger.2)
  have t:=Cue.cash r L.nonneg L.le_one len nn sq
    (w k cap ⟨f,Hom.ker_eq_bot_iff.mp hf⟩ r L)
  rw [mul_add,show j*δ=ε/2 by exact mul_div_cancel₀ _ jp.ne'] at t
  by_contra! bad
  have g:j*h+b*X.dim+ε≤ravg fun s=>(r.run k (T.read s)).ker.dim:=by
    rw [←ravg_const (I:=T.U) (j*h+b*X.dim+ε)]
    exact ravg_mono (legalK _) (lKerDim r k T.read) (fun i=>(bad i).le)
  change AlmostLE c.d _ (j*h+ε/2+b*X.dim) at t
  have z:AlmostLE c.d (ε/2) 0:=t.balance (by linarith only [g])
  unfold AlmostLE at z
  rw [sub_zero,max_eq_left (half_pos pos).le] at z
  have lh:=(Grow.twoBound c.d).rightOne (ε/2)
  rw [div_mul_cancel₀ _ (by norm_num:(2:G.R)≠0)] at lh
  exact z (low.trans lh)
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth Tally
variable {G H:Scale} {I S:NSA.Obj} [Testable I] [Testable S] [HFinite S] [Nonempty S]
open Classical
set_option synthInstance.maxSize 2048 in
lemma typical {f:I→S→H.R} (lf:Legal f) (p:∀ i s,0≤f i s)
    (gh:G≤H) (low:∀ i,(AlmostLE (H.res G.v) (ravg (f i)) 0)) :
    ∃ ok:I→S→Prop,Legal ok∧(∀ i s,ok i s→(AlmostLE (H.res G.v) (f i s) 0)) ∧
      ∀ i,ravg (fun s=>if ok i s then 0 else (1:G.R))=0:=by
  obtain ⟨ε,pos,tiny⟩:=G.exists_tiny
  obtain ⟨g,lg,r⟩:=lf.approxRes2 (by exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto S w1)))))
  have hm:H.Mod G.v:=gh
  have h₁:Grow G.v (H.res G.v).val 1 :=
    ((Scale.res_approx hm).shrink hm).grow (Grow.selfBound _)
  have h₂:Grow (H.res G.v).val G.v 1 :=
    ((Scale.res_approx hm).shrink (H.res G.v).mod).symm.grow (Grow.selfBound _)
  let z i s:=max (g i s) 0
  have lz:Legal z:=by
    refine legal_fun fun _ _ hi=>plot_fun fun P u _ hs => ?_
    have x:=((((legal_ieval P).app (legal_auto S P)).app (legal_auto (fixed ℝ) P)).app
      (lg.map (hi.reindex u))).app hs
    exact Lift.plot_map₂ (fun x y:ℝ=>max x y) x (legal_auto 0 P)
  have rz i s:(AlmostEq H.v (z i s) ((f i s).val)):=by
    have u:0≤(f i s).val:=p i s
    simpa only [z,max_eq_left u] using (r i s).max (AlmostEq.refl 0)
  let b i:=hexpect (HDist.unif S) (z i)
  have b0 i:0≤b i:=by
    have l:=lz.app (legal_auto i)
    simpa only [heval_zero] using heval_mono (HDist.measure (HDist.unif S))
      (legalK 0) l (fun _=>le_max_right ..)
  have tb i:G.Tiny (b i):=by
    have u:(AlmostEq H.v (b i) ((ravg (f i)).val)):=reval_approx _ (by exact (fun w0=>(Plot.app (lz w0) (legal_auto i w0)))) (rz i)
    have q:AlmostLE (H.res G.v).val (ravg (f i)).val 0:=low i
    have w:=(u.le.shrink hm).trans (q.shrink h₂)
    unfold AlmostLE at w
    rwa [sub_zero,max_eq_left (b0 i)] at w
  let c i:=hsqrt (b i+ε)
  have lb:Legal b:=by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_heval (legal_auto S w1) (legal_auto _ w1) (Plot.app (lz w1) w4)))))
  have lc:Legal c:=by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty w1) (Lift.plot_map₂ (· + ·) (Plot.app (lb w1) w4) (legal_auto ε w1)))))))
  have cp i:0<c i∧G.Tiny (c i)∧b i≤c i*c i:=by
    have p0:=add_pos_of_nonneg_of_pos (b0 i) pos
    obtain ⟨r,w⟩:=trop_hsqrt (b i+ε)
    rw [max_eq_left p0.le,sq] at w
    unfold c
    refine ⟨lt_of_le_of_ne r (fun e => ?_), ?_,by rw [w];exact le_add_of_nonneg_right pos.le⟩
    · rw [←e,zero_mul] at w;exact p0.ne w
    · intro q
      have h:=q.mul q
      rw [one_mul,w] at h
      exact ((show Much G.v (b i) 1 from tb i).add tiny) h
  let ok i s:=z i s≤c i
  have lo:Legal ok:=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (legal_truth _) (Lift.plot_map₂ (· ≤ ·) (Plot.app (Plot.app (lz w5) (w4.reindex w6)) w8) (Plot.app (lc w5) (w4.reindex w6)))))))))
  refine ⟨ok,lo,fun i s h => ?_,fun i => ?_⟩
  · change z i s≤c i at h
    have z0:AlmostLE G.v (z i s) 0:=AlmostLE.relax (cp i).2.1 (cp i).1.le (by simpa using h)
    exact (((rz i s).symm.le.shrink hm).trans z0).shrink h₁
  · let pr:=hexpect (HDist.unif S) (fun s=>if ok i s then 0 else 1)
    have lp:Legal (fun s=>if ok i s then (0:Hy ℝ) else 1) :=
      legal_fun fun J _ a=>plot_ite (((lo J).app (legal_auto i J)).app a)
        (legal_auto _ J) (legal_auto _ J)
    have pp:0≤pr:=by
      simpa only [heval_zero] using heval_mono (HDist.measure (HDist.unif S)) (legalK 0)
        lp (fun s=>by split <;> norm_num)
    have le:c i*pr≤b i:=by
      unfold pr b
      unfold hexpect
      rw [←heval_mul _ _ lp]
      refine heval_mono _ (legalR₂ (· * ·) (legalK _) lp) (lz.app (legal_auto i)) ?_
      intro s;split
      · rw [mul_zero];exact le_max_right ..
      · next h=>rw [mul_one];exact (not_le.mp h).le
    have e:(AlmostEq G.v pr ((ravg (fun s=>if ok i s then 0 else (1:G.R))).val)) :=
      reval_approx _ (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_ite (Plot.app (Plot.app (lo w1) (legal_auto i w1)) w4) (legal_auto _ w1) (legal_auto _ w1)))))) (fun s=>by split <;> (first | exact AlmostEq.fromEq (Eq.refl 0) | exact AlmostEq.fromEq (Eq.refl 1)))
    have u:pr≤c i:=le_of_mul_le_mul_left (le.trans (cp i).2.2) (cp i).1
    have tinyPr:=(Grow.of_nonneg_le pp u).trans_much (show Much G.v (c i) 1 from (cp i).2.1)
    apply Scale.R.eq_iff.mpr
    exact e.symm.trans (by simpa only [AlmostEq,Scale.R.val_zero,sub_zero] using tinyPr)
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq
def Coins (n:(fixed ℕ)):NSA.Obj:=(readType ((_:PUnit.{1})×ℕ) (fun ρ=>Fin ρ.2→Bool) (push _ (fun ρ=>ℕ) _ Prog.empty (n)))
instance (n):HFinite (Coins n):=by (suffices q7:∀ (n:ℕ),Finite (Fin n→Bool) by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (zy (rep_finite (zt (zm zk w2)))) (fun w3=>(@q7 (w1 w3))))))))));intro n;infer_instance
instance (n):Nonempty (Coins n):=by (suffices q7:∀ (n:ℕ),Nonempty (Fin n→Bool) by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zb (zf (zj (zt (zm zk w2))) (fun w3=>(@q7 (w1 w3))))))))));intro n;infer_instance
namespace Coins
variable {n:(fixed ℕ)}
lemma testable (hn:n ≤ iterCap):Testable (Coins n):=by
  rw [testable_iff_card]
  have u:(hcard (Coins n):(fixed ℝ))≤hexp n:=by
    refine (ask (ad start n) _).use ?_
    rintro ⟨_,n⟩
    simp
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have w:hexp n≤Cloud 680000000:=by
    change hexp n≤hexp iterCap
    have e:(n:(fixed ℝ)) ≤ iterCap:=hnatCast_le.mpr hn
    generalize (iterCap:(fixed ℝ))=p at *
    revert e;refine (ask (ad (ad start n) p) _).use ?_
    rintro ⟨⟨_,n⟩,p⟩ e
    exact Real.exp_le_exp.mpr e
  have:0≤(hcard (Coins n):(fixed ℝ)):=trop_hnatCast _
  exact (Grow.of_nonneg_le this (u.trans w)).trans
    (Grow.of_not_flip (Cloud_below (by decide:0<680000000)))
def bit (s:Coins n) (t:(fixed ℕ)):(fixed ℤ) :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×ℕ)×ℕ)×(Fin ρ.2→Bool)) (fun ρ=>ℤ) (fun ρ=>if h:ρ.1.1.2<ρ.1.2 then if ρ.2 ⟨ρ.1.1.2,h⟩=true then 1 else 0 else 0) (push _ (fun ρ=>Fin ρ.2→Bool) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (t)) (n)) (s)) _ (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zd (s) (zt (zm zk w4)) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7) (zs (ℤ)))))))))))))
def flip (t:(fixed ℕ)) (s:Coins n):Coins n :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×ℕ)×ℕ)×(Fin ρ.1.2→Bool)) (fun ρ=>Fin ρ.1.1.2→Bool) (fun ρ i=>if ↑i=ρ.1.2 then !ρ.2 i else ρ.2 i) (push _ (fun ρ=>Fin ρ.1.2→Bool) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (t)) (s)) _ (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zd (s) (zt (zm zk w4)) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w4.reidx w5)) (w2.reidx w5)) w7) (zt (zm zk (w4.reidx w5))))))))))))))
def keep (t:(fixed ℕ)) (s:Coins n):Coins n :=
  (Prog.read ((ρ:(_:(_:PUnit.{1})×ℕ)×ℕ)×(Fin ρ.1.2→Bool)) (fun ρ=>Fin ρ.1.1.2→Bool) (fun ρ i=>if ↑i<ρ.1.2 then ρ.2 i else false) (push _ (fun ρ=>Fin ρ.1.2→Bool) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (t)) (s)) _ (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zd (s) (zt (zm zk w4)) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w4.reidx w5)) (w2.reidx w5)) w7) (zt (zm zk (w4.reidx w5))))))))))))))
lemma choices (s:Coins n) (t):bit s t=0∨bit s t=1:=by
  refine (ask (ad (ad (ad start n) t) s) _).use ?_
  rintro ⟨⟨⟨_,n⟩,t⟩,s⟩
  dsimp +instances only [ask,im,Sigma.casesOn]
  split
  · split <;> simp
  · simp
lemma flip_bij (t):Function.Bijective (flip (n:=n) t) :=
  Function.Involutive.bijective (by
    intro s;(suffices q7:∀ {n:ℕ} (t:ℕ) (s:Fin n→Bool),(fun (i:Fin n)=>if ↑i=t then !(fun (i:Fin n)=>if ↑i=t then !s i else s i) i else (fun (i:Fin n)=>if ↑i=t then !s i else s i) i)=s by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (t) (zs (ℕ)) (fun w3 w4=>(zd (s) (zt (zm zk w2)) (fun w5 w6 w7=>(zb (zf (ze (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7)))) w7) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro n t s
    funext i;by_cases h:i.val=t <;> simp [h])
lemma bit_flip (s:Coins n) {t} (k:t<n) :
    bit (flip t s) t=1 - bit s t:=by
  revert k
  refine (ask (ad (ad (ad start n) t) s) _).use ?_
  rintro ⟨⟨⟨_,n⟩,t⟩,s⟩ k
  change t<n at k
  cases h:s ⟨t,k⟩ <;> simp [k,h]
lemma keep_flip (s:Coins n) (t) :
    keep t (flip t s)=keep t s:=by
  (suffices q7:∀ {n:ℕ} (t:ℕ) (s:Fin n→Bool),(fun (i:Fin n)=>if ↑i<t then (fun (i:Fin n)=>if ↑i=t then !s i else s i) i else false)=fun (i:Fin n)=>if ↑i<t then s i else false by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (t) (zs (ℕ)) (fun w3 w4=>(zd (s) (zt (zm zk w2)) (fun w5 w6 w7=>(zb (zf (ze (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7)))) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7))) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro n t s
  funext i;by_cases h:i.val=t <;> simp [h]
lemma bit_keep (s:Coins n) (t) :
    bit (keep (t+1) s) t=bit s t:=by
  refine (ask (ad (ad (ad start n) t) s) _).use ?_
  rintro ⟨⟨⟨_,n⟩,t⟩,s⟩
  simp
lemma keep_keep (s:Coins n) (t) :
    keep t (keep (t+1) s)=keep t s:=by
  (suffices q7:∀ {n:ℕ} (t:ℕ) (s:Fin n→Bool),(fun (i:Fin n)=>if ↑i<t then (fun (i:Fin n)=>if ↑i<t+1 then s i else false) i else false)=fun (i:Fin n)=>if ↑i<t then s i else false by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (t) (zs (ℕ)) (fun w3 w4=>(zd (s) (zt (zm zk w2)) (fun w5 w6 w7=>(zb (zf (ze (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (pa (w4.reidx w5) (zs (1)))) w7)))) (by exact zr (zm (zm (zm zk (w2.reidx w5)) (w4.reidx w5)) w7))) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro n t s
  funext i;by_cases h:i.val<t
  · simp [h,show i.val<t+1 by omega]
  · simp [h]
end Coins
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
variable {P Q:Window p} {u v:Chips p} {f g:GatesH p}
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma swap
    (h:(by refine (pred (adFast (adFast (adFast (adFast (adFast start p) f) g) u) v) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2∧Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2∧Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2∧Scalar (Stage.stock ρ.1.1.1.1.2) ρ.2∧Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.2=Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.2 ρ.1.1.2))) :
    (a.play f).comp (a.chip u)=(a.chip v).comp (a.play g):=by
  rw [← a.pre (g:=(by refine (imFast (adFast (adFast (adFast start p) f) u) _).pick ?_;exact (fun ρ=>Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2))) (by
    (revert h;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) u) v) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,u⟩,v⟩ h);exact ⟨h.1,h.2.2.1,rfl⟩)]
  exact a.post (by (revert h;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) u) v) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,u⟩,v⟩ h);exact ⟨h.2.1,h.2.2.2⟩)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma sandwich
    (h:(by refine (pred (adFast (adFast (adFast (adFast (adFast start p) f) u) v) g) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2∧Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2∧Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2∧ρ.2=Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.1.2 (Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2)))) :
    a.play g=(a.chip v).comp ((a.play f).comp (a.chip u)):=by
  rw [← a.pre (g:=(by refine (imFast (adFast (adFast (adFast start p) f) u) _).pick ?_;exact (fun ρ=>Stock.pre (Stage.stock ρ.1.1.2) ρ.1.2 ρ.2))) (by
    (revert h;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) u) v) g) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,u⟩,v⟩,g⟩ h);exact ⟨h.1,h.2.1,rfl⟩)]
  exact a.post (by (revert h;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) u) v) g) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,u⟩,v⟩,g⟩ h);exact ⟨h.1.pre h.2.1,h.2.2⟩)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma corner (h:(by refine (pred (adFast (adFast (adFast (adFast (adFast start p) f) g) Q) P) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2∧ρ.1.1.2=onGate ρ.1.2 ρ.1.1.1.2 ρ.2))) :
    a.play g=(a.proj Q).comp ((a.play f).comp (a.proj P)):=by
  unfold proj
  apply a.sandwich
  (revert h;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) Q) P) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,Q⟩,P⟩ h)
  exact ⟨h.1,diag.scalar _,diag.scalar _,h.2⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
private lemma sends {w:(HX.Hom V V)}
    (h:(a.proj (by refine (imFast (adFast (adFast start p) Q) _).pick ?_;exact (fun ρ i=>¬ρ.2 i))).comp (w.comp (a.proj P))=0) :
    w.image (a.view P)≤a.view Q:=by
  rw [Hom.image_le_iff]
  intro x hx
  rw [a.mem_not (P:=(by refine (imFast (adFast (adFast start p) Q) _).pick ?_;exact (fun ρ i=>¬ρ.2 i))) (by (refine (askFast (adFast (adFast start p) Q) _).use ?_;rintro ⟨⟨_,p⟩,Q⟩);simp)]
  simpa [a.mem_view.mp hx] using Hom.congr h x
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma play_missing (h:(by refine (pred (adFast (adFast (adFast (adFast start p) g) Q) P) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2∧Missing (Stage.e ρ.1.1.1.2) (Stage.stock ρ.1.1.1.2) (onGate (fun i=>¬ρ.1.2 i) ρ.1.1.2 ρ.2)))) :
    (a.play g).image (a.view P)≤a.view Q:=by
  apply a.sends
  rw [← a.corner (g:=(by refine (imFast (adFast (adFast (adFast (adFast start p) Q) g) P) _).pick ?_;exact (fun ρ=>onGate (fun i=>¬ρ.1.1.2 i) ρ.1.2 ρ.2))) (by
    (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) g) Q) P) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,g⟩,Q⟩,P⟩ h);exact ⟨h.1,rfl⟩)]
  apply a.silent
  (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) g) Q) P) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,g⟩,Q⟩,P⟩ h)
  exact ⟨(h.1.pre (diag.scalar _)).post (diag.scalar _),h.2⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma play_sends
    (h:(by refine (pred (adFast (adFast (adFast (adFast start p) g) P) Q) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i:(Stage.stock ρ.1.1.1.2).slot) (y:(Stage.stock ρ.1.1.1.2).Y),ρ.1.1.2 j i y≠0→ρ.1.2 i→ρ.2 j))) :
    (a.play g).image (a.view P)≤a.view Q:=by
  apply a.play_missing
  (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) g) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,g⟩,P⟩,Q⟩ h)
  refine ⟨h.1,?_⟩
  intro z x y _ _ _ _ _ _ _ _
  rw [onGate_eval]
  split
  · rename_i e;by_contra k
    exact e.2 (h.2 _ _ _ k e.1)
  rfl
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4096 in
lemma chip_sends
    (h:(by refine (pred (adFast (adFast (adFast (adFast start p) u) P) Q) ?_);exact (fun ρ=>Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i:(Stage.stock ρ.1.1.1.2).slot),ρ.1.1.2 j i≠0→ρ.1.2 i→ρ.2 j))) :
    (a.chip u).image (a.view P)≤a.view Q:=by
  apply a.sends
  unfold proj
  rw [← a.chip_mul (w:=(by refine (imFast (adFast (adFast (adFast start p) u) P) _).pick ?_;exact (fun ρ=>Stock.mul (Stage.stock ρ.1.1.2) ρ.1.2 (diag ρ.2)))) (by
    (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) u) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,P⟩,Q⟩ h);exact ⟨h.1,diag.scalar _,rfl⟩)]
  rw [← a.chip_zero (u:=(by refine (imFast (adFast start p) _).pick ?_;exact (fun ρ=>0))) (by (refine (askFast (adFast start p) _).use ?_;rintro ⟨_,p⟩);rfl)]
  symm
  apply a.chip_mul
  (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) u) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,P⟩,Q⟩ h)
  refine ⟨diag.scalar _,h.1.mul (diag.scalar _),?_⟩
  dsimp only at *
  funext z x
  rw [diag.left,diag.right]
  split_ifs with hz hx <;> try rfl
  symm
  change u z x=0
  by_contra k
  exact hz (h.2 _ _ k hx)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma test_ready (P:Window p) (f:GatesH p)
    (h:(by refine (pred (adFast (adFast (adFast start p) f) P) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.2) ρ.1.2 ∧ ∃ g Q,Ready (Stage.e ρ.1.1.2) (Stage.stock ρ.1.1.2) ρ.1.1.2.L⁻¹ g∧onGate Q ρ.1.2 ρ.2=Stock.pre (Stage.stock ρ.1.1.2) g (diag ρ.2)))) :
    a.view P⊓(a.play f).ker = ⊥ := by
  obtain ⟨g,Q,e⟩:∃ (g:GatesH p) (Q:Window p),
      (by refine (pred (adFast (adFast (adFast (adFast (adFast start p) f) P) g) Q) ?_);exact (fun ρ=>Ready (Stage.e ρ.1.1.1.1.2) (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.1.2.L⁻¹ ρ.1.2∧onGate ρ.2 ρ.1.1.1.2 ρ.1.1.2=Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.2 (diag ρ.1.1.2))):=by
    (revert h;refine (askFast (adFast (adFast (adFast start p) f) P) _).use ?_;rintro ⟨⟨⟨_,p⟩,f⟩,P⟩ h);exact h.2
  have eq:(a.proj Q).comp ((a.play f).comp (a.proj P))=(a.play g).comp (a.proj P):=by
    rw [← a.corner (g:=(by refine (imFast (adFast (adFast (adFast (adFast start p) Q) f) P) _).pick ?_;exact (fun ρ=>onGate ρ.1.1.2 ρ.1.2 ρ.2))) (by (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) f) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,P⟩,Q⟩ h);exact ⟨h.1,rfl⟩)]
    apply a.pre
    (revert e;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) g) Q) f) P) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,g⟩,Q⟩,f⟩,P⟩ e);exact ⟨e.1.gate,diag.scalar _,e.2⟩
  refine bot_unique (Sub.le_iff.mpr ?_)
  intro x hx
  rw [Sub.mem_inf,a.mem_view,Hom.mem_ker] at hx
  rw [← a.ready g (by (revert e;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) g) Q) f) P) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,g⟩,Q⟩,f⟩,P⟩ e);exact e.1),Hom.mem_ker]
  simpa [hx.1,hx.2] using Hom.congr eq.symm x
end Console
end OAI.NumberTheory.EllipticRank.Geo
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
open DeskTheory FMeasure
lemma wt_total (k₀:StationField) (p:Nat.Primes) :
    ∑ _v:FinEmb k₀.K p,wt k₀.K=1:=by
  simp [wt,FinEmb,Embeddings.card,Module.finrank_pos.ne']
def measure:FMeasure A.Chip :=
  ((count (Finset.univ:Finset (FinEmb k₀.K p))).density (fun _=>wt k₀.K)
    (by simp [wt])).bind fun v =>
    ((count Finset.univ).density (fun i=>(A.g.cell i).b*(A.g.cell i).mu)
      (fun i _=>mul_nonneg (A.g.cell i).pos'.le (A.g.cell i).mu_pos.le)).map (Chip.mk v)
lemma measure_eval (f):A.measure.eval f = ∑ v,wt k₀.K *
    ∑ i,((A.g.cell i).b*(A.g.cell i).mu)*f ⟨v,i⟩:=by
  rfl
lemma measure_vary (f:A.g.Tile→ℝ) :
    A.measure.eval (fun c=>f c.i) = ∑ i,((A.g.cell i).b*(A.g.cell i).mu)*f i:=by
  rw [A.measure_eval];dsimp;rw [← Finset.sum_mul,wt_total,one_mul]
lemma mass_est :
    ell p≤A.measure.mass∧A.measure.mass≤(1+A.g.err)*ell p:=by
  rw [← A.measure.eval_one,A.measure_vary (fun _=>1), ← A.g.shell_ell]
  simp only [mul_one,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _=>A.g.cell_upper i),
    Finset.sum_le_sum (fun i _=>A.g.cell_over i)⟩
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def dust (p:HPrime):fixed ℝ:=(by refine (imLand (adLand (adLand (adLand (adLand (adLand start p) z.toAmbient.1) z.toSettings.9) z.toSettings.6) (maps z)) _).pick ?_;exact (fun ρ=>Mesh.err (ρ.2 ρ.1.1.1.1.2).g))
def cloud (p:HPrime):HMeasure (z.chip p):=(by refine (imLand (adLand (adLand (adLand (adLand (adLand start z.toAmbient.1) p) z.toSettings.9) z.toSettings.6) (maps z)) _).pick ?_;exact (fun ρ=>Atlas.measure (ρ.2 ρ.1.1.1.2)))
omit [PrismAPI] in
set_option maxHeartbeats 540000 in
set_option maxRecDepth 4096 in
lemma inv_large (r:(fixed ℝ)) :
    0<r→(0<hexp (-r)∧hexp (-r)≤r⁻¹):=by
  (refine (askLand (adLand start r) _).use ?_;rintro ⟨_,r⟩)
  change (0:ℝ)<r→(0<Real.exp (-r)∧Real.exp (-r)≤r⁻¹)
  intro h
  exact ⟨Real.exp_pos _,by
    rw [Real.exp_neg];exact inv_anti₀ h (by linarith [Real.add_one_le_exp r])⟩
set_option maxHeartbeats 540000 in
set_option maxRecDepth 4096 in
lemma dust_fine (p:HPrime) :
    0<z.dust p∧z.dust p≤hexp (-z.n)∧hexp (-z.n)≤(z.n:(fixed ℝ))⁻¹:=by
  rw [← and_assoc];refine ⟨?_,(inv_large _ (by (exact (Settings.on_n z.toSettings).left))).2⟩
  (refine (askLand (adLand (adLand (adLand (adLand (adLand start z.k) z.n) z.bar) z.maps) p) _).use ?_;rintro ⟨⟨⟨⟨⟨_,fld⟩,n⟩,bar⟩,maps⟩,p⟩;let a₀:=maps p)
  exact ⟨a₀.g.err_pos,a₀.fine⟩
open HMeasure
private lemma tinyCloud {x:Hy ℝ} (m:z.u.Mod x):z.sharp.Tiny (x/z.n):=by
  have k:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
  have b:Much z.sharp.v x (z.n:Hy ℝ):=
    Grow.trans_much (m.mono ((z.ur.trans z.rG).le.trans z.sharp_ge)) (k.trans_much z.on_n.2)
  intro w
  apply b
  simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using
    Grow.mul w (Grow.refl (z.n:Hy ℝ))
set_option maxHeartbeats 540000 in
set_option maxRecDepth 4096 in
lemma mass_cloud (hp:z.Has p) :
    (AlmostEq z.G.v (mass (z.cloud p)) p.log):=by
  obtain ⟨h,k⟩:p.log ≤ mass (z.cloud p) ∧
      mass (z.cloud p)≤(1+z.dust p)*p.log:=by (refine (askLand (adLand (adLand (adLand (adLand (adLand start z.k) z.n) z.bar) z.maps) p) _).use ?_;rintro ⟨⟨⟨⟨⟨_,fld⟩,n⟩,bar⟩,maps⟩,p⟩;let a₀:=maps p);exact a₀.mass_est
  rw [add_mul] at k
  rw [one_mul] at k
  have tiny:=(z.tinyCloud (z.log_mod p hp)).mono z.sharp_ge
  refine Grow.trans_much (Grow.of_abs_le ?_) tiny
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have u:=mul_le_mul_of_nonneg_right ((z.dust_fine p).2.1.trans (z.dust_fine p).2.2) p.log_pos.le
  rw [inv_mul_eq_div] at u
  exact ((sub_le_iff_le_add'.mpr k).trans u).trans (le_abs_self _)
lemma mod_cloud (hp:z.Has p):z.G.ModMass (z.cloud p) :=
  ⟨(z.mass_cloud hp).symm.grow ((z.log_mod p hp).mono (z.ur.trans z.rG).le)⟩
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open Real NumberField Module
namespace Kit
variable {K:Type} [Field K] [NumberField K] (k:Kit K)
def surcharge:ℝ:=log (finrank ℚ K)+k.cost+1
lemma surcharge_nonneg:0≤k.surcharge:=by
  have p:1≤(finrank ℚ K:ℝ):=by exact_mod_cast finrank_pos
  unfold surcharge;linarith [log_nonneg p,k.nonneg]
lemma size_fwd {x:𝓞 K} {w:ℝ} (h:∀ i, |(k.b.repr x i:ℝ)| ≤ exp w) (i:Arch K) :
    ‖i x‖ ≤ exp (k.surcharge+w):=by
  apply (k.arch_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by norm_num))
lemma size_bwd {x:𝓞 K} {w:ℝ} (h:∀ i:Arch K, ‖i x‖ ≤ exp w) (i:Arch K) :
    |(k.b.repr x i:ℝ)| ≤ exp (k.surcharge+w):=by
  apply (k.repr_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  simp only [←mul_assoc]
  gcongr
  linarith [add_one_le_exp 1]
set_option maxHeartbeats 540000 in
set_option maxRecDepth 4096 in
private lemma coordinate {L:Type} (x:L→𝓞 K) (j:L) (i:Arch K) :
    k.coord L x (j,i)=k.b.repr (x j) i:=by
  change k.b.equivFun (x j) i=_
  exact congrFun (Basis.equivFun_apply k.b (x j)) i
set_option maxRecDepth 4096 in
set_option maxHeartbeats 620000 in
private lemma act_bound {L D:Type} [Fintype L] [Finite D] {A:Matrix D L K} (h:Integral A)
    {x:L→𝓞 K} {w:ℝ} (hx:∀ j, ∀ i:Arch K, ‖i (x j)‖ ≤ exp w) (i:D) (s:Arch K) :
    ‖s (Track.act A x i)‖ ≤ exp (rowHt A+w):=by
  have e:((Track.act A x i:𝓞 K):K) = ∑ j,A i j*x j :=
    congrFun (Track.coe_act h x) i
  rw [e,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_mul,norm_mul]
  refine (Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hx j s) (norm_nonneg _)).trans ?_
  rw [← Finset.sum_mul,exp_add]
  exact mul_le_mul_of_nonneg_right (le_rowHt A s i) (exp_pos _).le
set_option maxRecDepth 4096 in
set_option maxHeartbeats 620000 in
lemma size_act {L D:Type} [Fintype L] [Finite D] {A:Matrix D L K} (h:Integral A)
    {x:L→𝓞 K} {w:ℝ} (hw:∀ i, |(k.coord L x i:ℝ)| ≤ exp w) (i:D×Arch K) :
    |(k.coord D (Track.act A x) i:ℝ)| ≤ exp (w+rowHt A+2*k.surcharge):=by
  obtain ⟨i,r⟩:=i
  rw [k.coordinate,show w+rowHt A+2*k.surcharge =
    k.surcharge+(rowHt A+(k.surcharge+w)) by ring]
  have hx:∀ j, ∀ i:Arch K, ‖i (x j)‖ ≤ exp (k.surcharge+w):=by
    intro j
    refine k.size_fwd ?_
    intro i
    rw [← k.coordinate]
    exact hw (j,i)
  exact k.size_bwd (x:=Track.act A x i) (act_bound h hx i) r
end Kit
namespace Params
variable (z:Params)
def overhead:(fixed ℝ):=(by refine (imLand (adLand (adLand start z.k) z.kit) _).pick ?_;exact fun t=>Kit.surcharge t.2)
set_option maxHeartbeats 540000 in
set_option maxRecDepth 4096 in
lemma overhead_mod:0≤z.overhead∧z.u.Mod z.overhead:=by
  constructor
  · (refine (askLand (adLand (adLand start z.k) z.kit) _).use ?_;rintro ⟨⟨_,fld⟩,kit⟩);exact kit.surcharge_nonneg
  have e:z.overhead=hlog z.k.dg+z.k.kitCost z.kit+1:=by (refine (askLand (adLand (adLand start z.k) z.kit) _).use ?_;rintro ⟨⟨_,fld⟩,kit⟩);rfl
  rw [e]
  exact (z.fits.log_dg.add z.fits.kit).add z.u.mod_one
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
end
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable (z:Params) {p:HPrime}
lemma tinyRatio {x:Hy ℝ} (m:z.u.Mod x):z.sharp.Tiny (x/z.n):=by
  have k:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
  have b:Much z.sharp.v x (z.n:Hy ℝ):=
    Grow.trans_much (m.mono ((z.ur.trans z.rG).le.trans z.sharp_ge)) (k.trans_much z.on_n.2)
  intro w
  apply b
  simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using
    Grow.mul w (Grow.refl (z.n:Hy ℝ))
lemma smallRounding {x y:Hy ℝ} (l:x≤y) (u:y≤x+1/(z.n:Hy ℝ)) :
    AlmostEq z.G.v y x:=by
  apply Grow.trans_much _ ((z.tinyRatio z.u.mod_one).mono z.sharp_ge)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact (sub_le_iff_le_add'.mpr u).trans (le_abs_self _)
variable [PrismAPI]
namespace Cell
variable {z} (c:z.Cell p)
def lo:fixed ℝ:=(by refine (imLand (adLand (adLand (adLand (adLand (adLand (adLand start z.toAmbient.1) p) z.toSettings.9) z.toSettings.6) (maps z)) c) _).pick ?_;exact (fun ρ=>(Atlas.Chip.cell ρ.2).a))
def freq:fixed ℝ:=(by refine (imLand (adLand (adLand (adLand (adLand (adLand (adLand start z.toAmbient.1) p) z.toSettings.9) z.toSettings.6) (maps z)) c) _).pick ?_;exact (fun ρ=>(Atlas.Chip.cell ρ.2).b))
def tick:fixed ℝ:=(by refine (imLand (adLand (adLand (adLand (adLand (adLand (adLand start z.toAmbient.1) p) z.toSettings.9) z.toSettings.6) (maps z)) c) _).pick ?_;exact (fun ρ=>(Atlas.Chip.P ρ.2).μ))
def height (d:(fixed ℕ)):(fixed ℝ):=d*c.tick/c.freq/z.n
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma frequencies :
    1≤c.lo∧c.lo≤c.freq∧c.freq=(1+z.dust p)*c.lo:=by
  (refine (askLand (adLand (adLand (adLand (adLand (adLand (adLand start z.k) z.n) z.bar) z.maps) p) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,fld⟩,n⟩,bar⟩,maps⟩,p⟩,c⟩;let a₀:=maps p)
  exact ⟨a₀.g.cell_a _,c.cell.lt.le,by simpa [Mesh.err] using a₀.g.cell_step c.i⟩
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma tick_bounds :
    0<c.tick∧c.tick≤(z.n:(fixed ℝ))⁻¹:=by
  have le:c.tick≤hexp (-z.n):=by (refine (askLand (adLand (adLand (adLand (adLand (adLand (adLand start z.k) z.n) z.bar) z.maps) p) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,fld⟩,n⟩,bar⟩,maps⟩,p⟩,c⟩;let a₀:=maps p);exact a₀.tiny _
  exact ⟨by (refine (askLand (adLand (adLand (adLand (adLand (adLand (adLand start z.k) z.n) z.bar) z.maps) p) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,fld⟩,n⟩,bar⟩,maps⟩,p⟩,c⟩);exact c.P.μ_pos,le.trans (z.dust_fine p).2.2⟩
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma height_nonneg (d):0≤c.height d :=
  div_nonneg (div_nonneg (mul_nonneg (by (exact trop_hnatCast d)) (by (exact le_of_lt (tick_bounds c).left))) (by (linarith only [(frequencies c).left,(frequencies c).right.left]))) (by (exact le_of_lt (Settings.on_n z.toSettings).left))
end Cell
abbrev Pulse (p:HPrime):=(Arr (z.chip p) (fixed ℕ))
def Beats (d:z.Pulse p) (h:(fixed ℝ)):Prop :=
  ∀ c:z.Cell p,(AlmostEq z.G.v (c.height (d c)) h)
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
def pulse (p) (h:(fixed ℝ)):z.Pulse p :=
  (by refine (imLand (adLand (adLand (adLand (adLand (adLand (adLand start z.toAmbient.1) p) z.toSettings.9) z.toSettings.6) (maps z)) h) _).pick ?_;exact (fun ρ c=>(ρ.1.2 ρ.1.1.1.1.2).g.depth c.P (ρ.2*ρ.1.1.1.2) c.i))
set_option maxHeartbeats 375000 in
set_option maxRecDepth 4096 in
private lemma pulse_eq (h:fixed ℝ) (c:z.Cell p) :
    z.pulse p h c=Lift.map (fun x:ℝ => ⌈x⌉₊) (c.freq*(h*(z.n:fixed ℝ))/c.tick):=by
  let E:=adLand (adLand (adLand (adLand (adLand start z.k) p) z.n) z.bar) z.maps
  refine (askLand (adLand (adLand E h) c) _).use ?_
  intro t
  rfl
private lemma ceil_le_hy (x:fixed ℝ) (d:fixed ℕ) :
    Lift.map (fun x:ℝ => ⌈x⌉₊) x≤d↔x≤(d:fixed ℝ):=by
  refine (askLand (adLand (adLand start x) d) _).use ?_
  intro t
  exact Nat.ceil_le
private lemma ceil_lt_hy (x:fixed ℝ) (hx:0≤x) :
    hnatCast (Lift.map (fun x:ℝ => ⌈x⌉₊) x)≤x+1:=by
  revert hx
  refine (askLand (adLand start x) _).use ?_
  intro t h
  exact (Nat.ceil_lt_add_one h).le
lemma pulse_le {c:z.Cell p} {h d}:z.pulse p h c≤d↔h≤c.height d:=by
  have hf:=zero_lt_one.trans_le (c.frequencies.1.trans c.frequencies.2.1)
  rw [z.pulse_eq,ceil_le_hy,div_le_iff₀ c.tick_bounds.1,Cell.height,
    le_div_iff₀ z.on_n.1,le_div_iff₀ hf,mul_comm (h*_)]
private lemma height_bound {A:Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    {x n f t d:A}
    (hn:0<n) (hf:0<f) (ht:0<t)
    (hb:d≤f*(x*n)/t+1) :
    d*t/f/n≤x+t/f/n:=by
  apply (div_le_iff₀ hn).mpr
  apply (div_le_iff₀ hf).mpr
  refine (mul_le_mul_of_nonneg_right hb ht.le).trans_eq ?_
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul,add_mul _ _ n,
    div_mul_cancel₀ _ hn.ne',add_mul _ _ f,div_mul_cancel₀ _ hf.ne',mul_comm f]
private lemma height_of_ceil {x n f t:fixed ℝ} {d:fixed ℕ} (hx:0≤x)
    (hn:0<n) (hf:0<f) (ht:0<t)
    (hd:d=Lift.map (fun y:ℝ => ⌈y⌉₊) (f*(x*n)/t)) :
    d*t/f/n≤x+t/f/n:=by
  apply height_bound hn hf ht
  subst d
  exact ceil_lt_hy (f*(x*n)/t)
    (div_nonneg (mul_nonneg hf.le (mul_nonneg hx hn.le)) ht.le)
set_option maxHeartbeats 420000 in
set_option maxRecDepth 4096 in
lemma pulse_est {h} (hh:0≤h) (c:z.Cell p) :
    h≤c.height (z.pulse p h c) ∧
    c.height (z.pulse p h c)≤h+c.tick/c.freq/z.n:=by
  have hf:=zero_lt_one.trans_le (c.frequencies.1.trans c.frequencies.2.1)
  exact ⟨(z.pulse_le (c:=c) (h:=h)).mp le_rfl,
    height_of_ceil hh z.on_n.1 hf c.tick_bounds.1 (z.pulse_eq h c)⟩
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma beats_pulse {h} (hh:0≤h) (p):z.Beats (z.pulse p h) h:=by
  intro c
  obtain ⟨lo,hi⟩:=z.pulse_est hh c
  apply z.smallRounding lo
  have hn:(1:Hy ℕ)≤z.n:=by simpa using hnat_lt.mp z.n_pos
  have hn':1≤(z.n:Hy ℝ):=by simpa using (hnatCast_le (α:=ℝ)).mpr hn
  have hf:=c.frequencies.1.trans c.frequencies.2.1
  have h₁:c.tick≤1:=c.tick_bounds.2.trans (inv_le_one_of_one_le₀ hn')
  refine hi.trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right ((div_le_one (zero_lt_one.trans_le hf)).mpr (h₁.trans hf)) z.on_n.1.le
def rhythm (r:(fixed ℕ)):z.Pulse p:=(by refine (imLand (adLand (adLand (adLand (adLand (adLand (adLand start z.toAmbient.1) p) z.toSettings.9) z.toSettings.6) (maps z)) r) _).pick ?_;exact (fun ρ c=>ρ.2*Atlas.Chip.beat c))
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma beats_rhythm (r:(fixed ℕ)) (hr:z.G.Mod (r:(fixed ℝ))) :
    z.Beats (p:=p) (z.rhythm r) (r*(z.bar/4)):=by
  intro c
  have er:z.rhythm r c=r*z.pulse p (z.bar/4) c:=by
    let E:=adLand (adLand (adLand (adLand (adLand start z.k) p) z.n) z.bar) z.maps
    refine (askLand (adLand (adLand E r) c) _).use ?_
    intro t
    rfl
  rw [show c.height (z.rhythm r c)=r*c.height (z.pulse p (z.bar/4) c) by
    rw [er,Cell.height,Cell.height,hnatCast_mul]
    ring]
  have:=z.beats_pulse (h:=z.bar/4) (by (linarith only [z.gaps.right.right.left])) p c
  exact this.mul_left hr
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma beats_full (p):z.Beats (p:=p) (z.rhythm 8) (2*z.bar):=by
  convert z.beats_rhythm (p:=p) 8 (by norm_num;(exact Scale.mod_std _ _)) using 1
  norm_num;ring
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma beats_bar (p):z.Beats (p:=p) (z.rhythm 4) z.bar:=by
  convert z.beats_rhythm (p:=p) 4 (by norm_num;(exact Scale.mod_std _ _)) using 1
  norm_num;ring
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma beats_film (p):z.Beats (p:=p) (z.rhythm 2) (z.bar/2):=by
  convert z.beats_rhythm (p:=p) 2 (by norm_num;(exact Scale.mod_std _ _)) using 1
  norm_num;ring
def wideMaster:=z.bar^2
def countMaster (p):=z.step p z.wideMaster
def runs (k:(fixed ℕ)):(fixed ℝ):=k/(z.n:(fixed ℝ))
omit [PrismAPI]
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma runs_step (p) {x} (hx:0≤x) :
    x/p.log≤z.runs (z.step p x)∧z.runs (z.step p x)≤x/p.log+1/z.n:=by
  have h:=z.fare_step p x
  rw [max_eq_left hx,z.fare_eq,load] at h
  simp only [hintCast_hnatCast] at h
  rw [div_le_iff₀ p.log_pos, ← mul_le_mul_iff_left₀ p.log_pos
    (b:=z.runs (z.step p x)),add_mul,div_mul_cancel₀ _ p.log_pos.ne',
    one_div, ← div_eq_inv_mul]
  exact h
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma run_master (p) :
    0≤z.runs (z.countMaster p) ∧
    (AlmostEq z.G.v (z.runs (z.countMaster p)) (z.wideMaster/p.log)):=by
  unfold countMaster
  have w:0≤z.wideMaster:=sq_nonneg _
  obtain ⟨lo,hi⟩:=z.runs_step p w
  exact ⟨(div_nonneg w p.log_pos.le).trans lo,z.smallRounding lo hi⟩
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
namespace Stage
def march (p:Stage):Parade p where
  X _:=False
  Z _:=False
  balanced:=(Close.refl (shareCount_nonneg _)).widen (pow_nonneg p.s_rule.1.le _)
  star:=Piece.union (Empty.elim:Empty→Piece p.stock)
  packed:=Piece.Packed.union (by rintro ⟨⟩) {
    x:=by rintro ⟨⟩
    y:=by rintro ⟨⟩
    z:=by rintro ⟨⟩
  }
  xs _:=by simp [Piece.union,Seat]
  zs _:=by simp [Piece.union]
  dark _:=by simp [Piece.union]
def walk (p:Stage):=p.march.out.table
set_option maxRecDepth 4096 in
lemma walk_ready (p:Stage):Ready p.e p.stock p.L⁻¹ p.walk:=p.march.ready
set_option maxRecDepth 4096 in
private lemma event_march (k h) (x z:Slot p)
    (hx:x∈(p.march.event k h).xs) (hz:z∈(p.march.event k h).zs) :
    x.node=z.node∧x.house≠z.house:=by
  cases k with
  | star =>
    have:=(p.march.xs x).mp hx
    exact this.2.elim
  | upOver j =>
    change x∈j.roof p.march.Z at hx
    exact hx.2.2.elim
  | down j u =>
    change x∈j.roof (· = u) at hx
    change z∈j.ground u at hz
    simp [hx.2.1,hz.2.1,hx.2.2,hz.2.2]
  | up j u =>
    change x∈j.ground u at hx
    change z∈(j.next h.1).roof (· = u) at hz
    simp [hx.2.1,hz.2.1,hx.2.2,hz.2.2]
set_option maxRecDepth 4096 in
lemma walk_edge {x z:Slot p} {y} (e:p.walk z x y≠0) :
    x.node=z.node∧x.house≠z.house:=by
  obtain ⟨⟨k,h⟩,t⟩:=Piece.table_ne.mp e
  have g:=(p.march.event_pack k h).good
  exact event_march k h x z (g.x t) (g.z t)
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D}
namespace Square.PrefixClosed
variable {T U:S.Sections} (h:S.PrefixClosed T)
include h
lemma tendsto_comap (k:Tendsto (fun w=>dist (U w) (T w)) atTop (𝓝 0)) (v) :
    Tendsto (fun w=>(S.send 1 v w).comap (U w)) atTop (𝓝 (T v)):=by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_ k)
  filter_upwards [eventually_ge_atTop v] with w hw
  rw [← h hw]
  exact Hom.dist_comap_le ..
lemma recover (hle:U≤T) (k:Tendsto (fun w=>dist (U w) (T w)) atTop (𝓝 0)) (v) :
    T v = ⨆ w, ⨆ (_:v≤w),(S.send 1 v w).comap (U w):=by
  refine le_antisymm ?_ (iSup_le fun w=>iSup_le fun hw =>
    ((S.send 1 v w).comap_mono (hle w)).trans_eq (h hw))
  apply le_of_tendsto (h.tendsto_comap k v)
  filter_upwards [eventually_ge_atTop v] with w hw
  exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
end Square.PrefixClosed
end OAI.NumberTheory.RFS
end
