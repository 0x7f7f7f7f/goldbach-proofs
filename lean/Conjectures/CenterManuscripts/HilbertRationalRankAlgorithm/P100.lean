import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P096
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
variable {z:Input} (ω:Oracle.Eye) {x y:Bed z} {v:Mode z}
namespace Song
lemma dpi {f:Link x y} (s:f.Sink ω) {t:Song y v} (h:t.Good) :
  (t.pull f).price ω<=t.price ω:=by
 have k:=h.pull f.twist (s.source.prod s.target)
 refine le_trans ?_ ((restrict ω s.source s.target k).trans (augment ω s h))
 refine (h.pull f s.source).mono ω (k.pull (.inl x y) s.source) ?_
 exact dpLe f t h.clear
end Song
def Link.tern (f g h:Link x y):Link x y:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (bedCtx z x) y (typeV (pushV emptyV here1))) f (typeV (pushV (pushV (pushV emptyV here2) here1) here))) g (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here1))) h (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) (prev here2)) here2))) _).pick ?_;exact (λρ=>ρ.1.1.2 - ρ.1.2+ρ.2))
namespace Song
private lemma ternStd {P:Ports} {X Y:Type} [AddCommGroup X] [AddCommGroup Y]
  (t:Test P Y) (f g h:X →+ Y) :
  t.pull (λi=>f i - g i+h i) =
   ((t.pull (λp:Y×Y=>p.2 - p.1)).pull
    (λq:(Y×Y)×Y×Y=>q.2 - q.1)).pull
    (λi=>((h i,g i),(0,f i))):=by
 rw [Test.pull_pull,Test.pull_pull]
 apply congrArg
 funext i
 change f i - g i+h i=(f i - g i) - (0 - h i)
 rw [zero_sub,sub_neg_eq_add]
section
variable (t:Song y v) (f g h:Link x y)
private abbrev tsCtx:=(Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (Pin21.extend (modeCtx z v) x (typeV (pushV emptyV here1))) y (typeV (pushV emptyV here2))) t (typeV (pushV (pushV (pushV emptyV (prev here2)) here2) here))) f (typeV (pushV (pushV (pushV emptyV (prev (prev here2))) here2) here1))) g (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here2)))) (prev here2)) here2))) h (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here2))))) (prev (prev here2))) (prev here2))))
private lemma tsF:Val (tsCtx t f g h) (z.f)
  (a:=λρ=>Frame) (λρ=>ρ.1.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev (prev here2))))
private lemma tsV:Val (tsCtx t f g h) (v)
  (a:=λρ=>Option ρ.1.1.1.1.1.1.1.2.K.V) (λρ=>ρ.1.1.1.1.1.1.2):=by
 exact prev (prev (prev (prev here2)))
private lemma tsY:Val (tsCtx t f g h) (y)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>ρ.1.1.1.1.2):=by
 exact prev (prev here2)
private lemma tsQ:Val (tsCtx t f g h) (y.prod y)
  (a:=λρ=>Slab ρ.1.1.1.1.1.1.1.2.C.tokens.Sym) (λρ=>(ρ.1.1.1.1.2.prod ρ.1.1.1.1.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsY t f g h;exact tsY t f g h;rfl;rfl)
private lemma tsA:Val (tsCtx t f g h) (t.pull (Link.refl y).twist)
  (a:=λρ=>Test (ρ.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.2) (ρ.1.1.1.1.2.prod ρ.1.1.1.1.2).A) (λρ=>(Test.pull ρ.1.1.1.2 (ρ.1.1.1.1.2.twist ρ.1.1.1.1.2 (AddMonoidHom.id _)))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsV t f g h;exact tsY t f g h;exact tsQ t f g h;exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsY t f g h;exact tsY t f g h;(apply dataD;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsY t f g h;rfl;rfl);rfl;rfl);rfl;rfl)
private lemma tsB:Val (tsCtx t f g h) ((t.pull (Link.refl y).twist).pull (Link.refl (y.prod y)).twist)
  (a:=λρ=>Test (ρ.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.2) ((ρ.1.1.1.1.2.prod ρ.1.1.1.1.2).prod (ρ.1.1.1.1.2.prod ρ.1.1.1.1.2)).A) (λρ=>(Test.pull (Test.pull ρ.1.1.1.2 (ρ.1.1.1.1.2.twist ρ.1.1.1.1.2 (AddMonoidHom.id _))) ((ρ.1.1.1.1.2.prod ρ.1.1.1.1.2).twist (ρ.1.1.1.1.2.prod ρ.1.1.1.1.2) (AddMonoidHom.id _)))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsV t f g h;exact tsQ t f g h;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsQ t f g h;exact tsQ t f g h;rfl;rfl);exact tsA t f g h;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsQ t f g h;exact tsQ t f g h;(apply dataD;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsQ t f g h;rfl;rfl);rfl;rfl);rfl;rfl)
private lemma tsHG:Val (tsCtx t f g h) (h.pair g)
  (a:=λρ=>ρ.1.1.1.1.1.2.A →+ ρ.1.1.1.1.2.A×ρ.1.1.1.1.2.A) (λρ=>ρ.2.prod ρ.1.2):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact prev (prev (prev here2));exact tsY t f g h;exact tsY t f g h;exact here;exact here1;rfl;rfl)
private lemma tsZF:Val (tsCtx t f g h) ((0:Link x y).pair f)
  (a:=λρ=>ρ.1.1.1.1.1.2.A →+ ρ.1.1.1.1.2.A×ρ.1.1.1.1.2.A) (λρ=>(0:ρ.1.1.1.1.1.2.Hom ρ.1.1.1.1.2).prod ρ.1.1.2):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact prev (prev (prev here2));exact tsY t f g h;exact tsY t f g h;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact prev (prev (prev here2));exact tsY t f g h;rfl;rfl);exact here2;rfl;rfl)
private lemma tsPair:Val (tsCtx t f g h) ((h.pair g).pair ((0:Link x y).pair f))
  (a:=λρ=>ρ.1.1.1.1.1.2.Hom ((ρ.1.1.1.1.2.prod ρ.1.1.1.1.2).prod (ρ.1.1.1.1.2.prod ρ.1.1.1.1.2))) (λρ=>((ρ.2.prod ρ.1.2).prod ((0:ρ.1.1.1.1.1.2.Hom ρ.1.1.1.1.2).prod ρ.1.1.2))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact prev (prev (prev here2));exact tsQ t f g h;exact tsQ t f g h;exact tsHG t f g h;exact tsZF t f g h;rfl;rfl)
private lemma tsL:Val (tsCtx t f g h) (t.pull (f.tern g h))
  (a:=λρ=>Test (ρ.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.2) ρ.1.1.1.1.1.2.A) (λρ=>Test.pull ρ.1.1.1.2 (ρ.1.1.2-ρ.1.2+ρ.2:ρ.1.1.1.1.1.2.Hom ρ.1.1.1.1.2)):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsV t f g h;exact tsY t f g h;exact prev (prev (prev here2));exact prev here2;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact prev (prev (prev here2));exact tsY t f g h;exact here2;exact here1;exact here;rfl;rfl);rfl;rfl)
private lemma tsR:Val (tsCtx t f g h) (((t.pull (Link.refl y).twist).pull (Link.refl (y.prod y)).twist).pull ((h.pair g).pair ((0:Link x y).pair f)))
  (a:=λρ=>Test (ρ.1.1.1.1.1.1.1.2.K.ports ρ.1.1.1.1.1.1.2) ρ.1.1.1.1.1.2.A) (λρ=>Test.pull (Test.pull (Test.pull ρ.1.1.1.2 (ρ.1.1.1.1.2.twist ρ.1.1.1.1.2 (AddMonoidHom.id _))) ((ρ.1.1.1.1.2.prod ρ.1.1.1.1.2).twist (ρ.1.1.1.1.2.prod ρ.1.1.1.1.2) (AddMonoidHom.id _))) ((ρ.2.prod ρ.1.2).prod ((0:ρ.1.1.1.1.1.2.Hom ρ.1.1.1.1.2).prod ρ.1.1.2))):=by
 (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsV t f g h;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;exact tsF t f g h;exact tsQ t f g h;exact tsQ t f g h;rfl;rfl);exact prev (prev (prev here2));exact tsB t f g h;exact tsPair t f g h;rfl;rfl)
private lemma tsEq:t.pull (f.tern g h)=((t.pull (Link.refl y).twist).pull (Link.refl (y.prod y)).twist).pull ((h.pair g).pair ((0:Link x y).pair f)):=by
 (refine (ask (tsCtx t f g h) _ (d := ?_)).use ?_;(constructor;(apply eqV;exact tsL t f g h;exact tsR t f g h));intro ρ)
 exact ternStd ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
end
lemma tern {f g h:Link x y} (sf:f.Sink ω) (sg:g.Sink ω) (sh:h.Sink ω)
  (hy:y.Mirror ω) {t:Song y v} (ht:t.Good) :
  (t.pull (f.tern g h)).price ω<=t.price ω:=by
 have m:=hy.prod hy
 have a:=ht.pull (Link.refl y).twist m.ready
 have b:=a.pull (Link.refl (y.prod y)).twist (m.ready.prod m.ready)
 have s:=(sh.pair sg).pair ((Link.sink_zero sf.source hy.ready).pair sf)
 have p:=(dpi ω s b).trans ((augment ω m a).trans (augment ω hy ht))
 exact (congrArg (price ω) (tsEq t f g h)).le.trans p
end Song
end Press
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RFS.Gauge
open Filter OAI.NumberTheory.RankCircuits NSA Growth
open Pas
open Pas
variable {D:Script} {g:Gauge D}
structure Pad (g:Gauge D) where
 R:ℕ
 enough:Module.finrank ℚ D.K<R
 port:HP D.S (fixed (Fin R))
 orth:hpOrth port g.port
lemma zAg (g:Gauge D) (h:Room D.S D.n):SmallPort (HFin g.J) D.n:=by
 constructor <;> rw [hcard_hFin]
 · have d:=h.dyadic
   have hs:Nonempty D.S:=inferInstance
   suffices ∀ _:HP D.S (HFin g.J),PowTwo g.J from this g.port
   (revert hs d;refine (askSt (adB1 (adB1 start D.S) g.J) _).use ?_;rintro ⟨⟨_,cap0⟩,cap3⟩ d hs)
   obtain ⟨k,e⟩:=d
   intro x
   rw [Nat.card_congr (x.split (x.get hs.some)),Nat.card_prod,Nat.card_fin] at e
   obtain ⟨l,-,a⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (dvd_of_mul_right_eq _ e)
   exact ⟨l,a⟩
 · refine ⟨2, ?_⟩
   have:(g.J:(fixed ℝ))<=(D.n:(fixed ℝ))^2:=by
    have l:=Fits.large D.S (n:=D.n)
    have b:=l.mul_cancel_right (Op.cast_pos l).ne'
    rw [one_mul, <- pow_two] at b
    exact (b.lt_of_mod g.fits (sq_nonneg _)).le
   apply (hnatCast_le (α:=ℝ)).mp;rw [hnatCast_pow];exact this
lemma pad (g:Gauge D) (h:Room D.S D.n):Nonempty g.Pad:=by
 let k:=Module.finrank ℚ D.K
 let R:=2^k
 have hp:SmallPort (fixed (Fin R)) D.n:=by
  have:hcard (fixed (Fin R))=std R:=by (refine (askSt start _).use ?_;rintro _);simp
  constructor <;> rw [this]
  · exact .std ⟨_,rfl⟩
  refine ⟨1, ?_⟩
  have:((std R:(fixed ℕ)):(fixed ℝ))<=(D.n:(fixed ℝ))^1:=by
   rw [show ((std R:(fixed ℕ)):(fixed ℝ))=std (R:ℝ) from by simp]
   rw [pow_one]
   exact ((Fits.large D.S (n:=D.n)).lt_of_mod (trop_std (R:ℝ)).1 (Op.cast_nonneg _)).le
  apply (hnatCast_le (α:=ℝ)).mp;rw [hnatCast_pow];exact this
 obtain ⟨p,k⟩:=h.fresh (g.zAg h) hp g.port
 exact ⟨⟨_,Nat.lt_two_pow_self,p,k.symm⟩⟩
namespace Pad
variable (p:g.Pad)
instance:NeZero p.R:=⟨by have:=p.enough;omega⟩
def weave {R} [NeZero R] (j:Fin R) (J:ℕ) :
  Fin R×Fin J ≃ Fin (R*J) :=
 ((Equiv.swap j 0).prodCongr (.refl _)).trans finProdFinEquiv
def pair:=hpPair p.port g.port p.orth
def big (j:Fin p.R):Gauge D where
 theta:=g.theta
 unit:=g.unit
 arch:=g.arch
 J:=std p.R*g.J
 port:=hpSub p.pair (hpFull (by refine (imB1 (adB1 start g.J) _).pick ?_;exact (λρ => @weave p.R inferInstance j ρ.2)))
 fits:=by
  have h:((std p.R:(fixed ℕ)):(fixed ℝ))=std (p.R:ℝ):=by simp
  rw [hnatCast_mul,h]
  simpa only [one_mul] using (trop_std (p.R:ℝ)).1.mul g.fits
abbrev block:=hpGet p.port
abbrev proj (j:Fin p.R):D.R:=Op.block p.block j
lemma inflate (j:Fin p.R) :
  p.proj j=Op.inflate p.port (Op.block (iid _) j):=by
 rw [Op.inflate_block,proj]
 congr 1;(refine (askSt (adB1 (adB1 start D.S) p.port) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);rfl
lemma zjJ (j r):Commute (D.lift (p.proj j)) (g.G r):=by
 rw [p.inflate]
 exact funext λσ=>((Op.pure_block ..).qpu p.orth _).eq
lemma zjI (j):Commute (D.lift (p.proj j)) g.B:=by
 rw [p.inflate]
 exact funext λσ=>((Op.pure_block ..).qpu p.orth _).eq
lemma zjK (j r):Commute (D.lift (p.proj j)) (g.extra r) :=
 (p.zjJ j r).mul_right (p.zjI j)
end Pad
end Gauge
namespace Gauge.Pad
open Filter OAI.NumberTheory.RankCircuits NSA Growth
open Pas
variable {R J:ℕ} {K:Type} [Field K]
def eye (j k:Fin R):Matrix (Fin R) (Fin R) K :=
 Matrix.of λa b=>if a=j/\b=k then 1 else 0
private lemma left (j k:Fin R) (M:Matrix (Fin R×Fin J) (Fin R×Fin J) K) (a b t) :
  ((Port.fst.infM (eye j k):Matrix (Fin R×Fin J) _ K)*M) (a,b) t =
   if a=j then M (k,b) t else 0:=by
 by_cases h:a=j <;>
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Port.infM,Port.vary,Port.Fiber,
   Port.fst,eye,h]
private lemma right (j:Fin R) (M:Matrix (Fin R×Fin J) (Fin R×Fin J) K) (s a b) :
  (M*(Port.fst.infM (eye j j):Matrix (Fin R×Fin J) _ K)) s (a,b) =
   if a=j then M s (a,b) else 0:=by
 by_cases h:a=j <;>
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Port.infM,Port.vary,Port.Fiber,
   Port.fst,eye,h]
variable [NeZero R]
lemma zNv (j a:Fin R) (b:Fin J) :
  (weave j J (a,b)).val=b.val+(Equiv.swap j 0 a).val*J:=by
 simp [weave,Nat.mul_comm]
def zm8 (J) (j r:Fin R):Matrix (Fin R×Fin J) (Fin R×Fin J) K :=
 Port.fst.infM (eye j (Equiv.swap j 0 r))
lemma zm9 (h:K) (j r:Fin R) :
   zm8 (K:=K) J j r*((Port.full (weave j J)).infM (rows h (R*J) 0))*zm8 (K:=K) J j 0 =
    Port.snd.infM (rows h J r.val)*zm8 (K:=K) J j 0:=by
 unfold zm8
 rw [Equiv.swap_apply_right]
 ext ⟨a,b⟩ ⟨c,d⟩
 rw [right,right,left]
 split
 · subst c
   simp [Port.infM,Port.vary,Port.Fiber,Port.full,Port.snd,rows,zNv]
 · rfl
variable {D:Script} {g:Gauge D} (p:g.Pad)
def znj (j r:Fin p.R):Op (fixed (Fin p.R)) D.K Gate :=
 Op.ofMatrix (by refine (imB1 start _).pick ?_;exact (λρ => @eye p.R D.K _ j (@DFunLike.coe (Equiv.Perm (Fin p.R)) (Fin p.R) (λx=>Fin p.R) _ (@Equiv.swap (Fin p.R) _ j (@OfNat.ofNat (Fin p.R) (nat_lit 0) (@Fin.instOfNat p.R (by (exact @instNeZeroNatR D g p)) (nat_lit 0)))) r)))
def read (j r:Fin p.R):D.R :=
 Op.inflate p.port (p.znj j r)
lemma znr (j r):(p.read j r).Good D.n:=by
 rw [read,Op.inflate_good,znj]
 apply Op.Binary.good _ (Op.pure_ofMatrix _).supp
 intro x y k
 (refine (askSt (adB1 (adB1 (adB1 start x) y) k) _).use ?_;rintro ⟨⟨⟨_,x⟩,y⟩,k⟩)
 classical
 simp only [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,eye,Matrix.of_apply]
 split_ifs <;> simp
lemma znD (j):p.read j 0=p.proj j:=by
 rw [p.inflate,read]
 congr 1
 unfold znj
 (refine (askSt (adB1 start (idxDec (I:=fixed (Fin p.R)))) _).use ?_;rintro ⟨_,d⟩;letI:=d)
 classical
 apply Matrix.ext;intro x y
 simp [eye,Matrix.diagonal_apply]
 split_ifs <;> simp_all
 rfl
private abbrev zjF (a b:ℕ):Fintype (Fin a×Fin b):=inferInstance
set_option maxHeartbeats 440000 in
lemma znn (j r) :
   D.lift (p.read j r)*(p.big j).G 0*D.lift (p.proj j) =
    g.G r.val*D.lift (p.proj j):=by
 have pf:hpSub p.pair hpFst=p.port:=hpPair_fst p.orth
 have ps:hpSub p.pair hpSnd=g.port:=hpPair_snd p.orth
 rw [←p.znD]
 funext σ
 simp only [Pi.mul_apply,Script.lift_apply,G,read,big]
 rw [←pf,←ps]
 simp only [Op.inflate_subport, <- Op.inflate_mul]
 congr 1
 simp only [znj,Gmat,Op.inflate_ofMatrix, <- Op.ofMatrix_mul]
 congr 1
 (refine (askSt (adB1 (adB1 start g.J) (idxFin (I:=ProdObj (fixed (Fin p.R)) (HFin g.J)))) _).use ?_
  dsimp only [askSt,imB1]
  rintro ⟨⟨_,J⟩,f⟩ )
 change Fintype (Fin p.R×Fin J) at f
 have hf:f=zjF p.R J:=Subsingleton.elim _ _
 rw [hf]
 exact zm9 (J:=J) (g.h σ) j r
end Gauge.Pad
open Filter OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Pas Gauge Ramp
variable {D:Script}
namespace Gauge.Ramp
variable {g:Gauge D} (r:g.Ramp)
def delta:=2*slack D*r.slot.t
def zNU:=Fee.shorten r.delta ∘ r.thinner
def bands:=icomp (bucket r.N g.J) (hpGet g.port)
lemma qyL (h:r.Eligible):Cabinet.Even r.bands:=by
 intro i j
 obtain ⟨π,hπ,_⟩:=Op.perm_bucket (K:=D.K) (G:=Gate) g.port h.dvd i j
 exact ⟨π,hπ⟩
lemma delta_pos:0<r.delta :=
 mul_pos (mul_pos (by norm_num) (slack_pos D)) r.slot.t_pos
lemma fits_slot (h:r.Eligible):r.slot.t <= sts ((g.J:(fixed ℝ))/D.n):=by
 have hn:0<(D.n:(fixed ℝ)):=Op.cast_pos (Fits.large D.S)
 have l:std r.slot.t<=((g.J:(fixed ℝ))/D.n):=by
  rw [le_div_iff₀ hn,mul_comm]
  have a:=h.padding
  unfold order at a
  (revert a;refine (askSt (adB1 (adB1 start D.n) g.J) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩ a)
  apply (Nat.le_ceil _).trans
  exact_mod_cast (le_trans (Nat.le_mul_of_pos_left _ (by decide)) a)
 exact ((HasSt.of_std _).le (has_sts (by
  rw [div_eq_mul_inv]
  have q:=g.fits.mul (Growth.Grow.refl (D.n:fixed ℝ)⁻¹)
  rw [mul_inv_cancel₀ (Op.cast_pos (Fits.large D.S (n:=D.n))).ne'] at q
  exact q))).mpr (.of_le l)
end Gauge.Ramp
namespace CoreStamp
variable {s:Stamp} (h:CoreStamp s)
include h
lemma width:s.width <= s.t:=by
 rw [OAI.NumberTheory.RankCircuits.Square.Stamp.width,h.2]
 linarith [s.t_pos]
lemma nu:s.nu<=1:=by
 rw [←s.rate_mul]
 exact (mul_le_mul s.rate_le_inv_a (h.width.trans_eq h.1.symm) s.width_pos.le
  (inv_pos.mpr s.pos).le).trans_eq (inv_mul_cancel₀ s.pos.ne')
end CoreStamp
namespace Square
variable (S:Square D)
def qc6 (C:ℝ):Prop :=
 ∀ {s:Stamp},CoreStamp s -> ∀ t:S.menu,t.val.Thin s->S.ordinary t<=C*s.t
def Forward {g:Gauge D} (r:g.Ramp) (h:g.OK) (hs:r.slot∈S.menu):Prop :=
 let s:S.menu:=⟨_,hs⟩
 (S.slot s).gain (S.shrink s (r.probe h)) (S.probe s (r.probe h)) ≤
  (S.slot s).gain (S.slot s).base (S.web s r.bands r.zNU)
variable (hm:S.menu = ⊤)
include hm
lemma entry {C:ℝ} (hC:0<=C) (hb:S.qc6 C) {g:Gauge D}
    (r:g.Ramp) (hr:r.Eligible) (hs:r.slot∈S.menu) :
    let s:S.menu:=⟨_,hs⟩;
    -((C+1)*r.slot.t)<=((S.slot s).can s.val.width).price (S.web s r.bands r.thinner):=by
  intro s
  apply S.price_web_lb s _ _ (r.qyL hr)
  intro i
  cases he:r.thinner i with
  | none =>
    rw [S.suffix_none]
    exact le_trans (neg_nonpos.mpr (mul_nonneg (by linarith) r.slot.t_pos.le))
      (S.ordinary_nonneg s)
  | some v =>
    let t:S.menu:=⟨v,hm.symm ▸ Menu.mem_top _⟩
    have h:t.val.Thin s.val:=r.thin i v he
    apply le_trans _ (S.price_suffix h)
    have nu:t.val.nu<=1:=by
      rw [←t.val.rate_mul,h.rate]
      exact (mul_le_mul_of_nonneg_left h.width_le s.val.rate_pos.le).trans
        ((s.val.rate_mul).le.trans hr.core.nu)
    rw [neg_le_neg_iff,add_mul]
    exact add_le_add (hb hr.core t h)
      ((mul_comm _ _).le.trans (mul_le_mul nu hr.core.width s.val.width_pos.le zero_le_one))
lemma drift {g:Gauge D} (r:g.Ramp) (hr:r.Eligible) (hs:r.slot∈S.menu) :
  let s:S.menu:=⟨_,hs⟩
  (S.slot s).gain (S.slot s).base (S.web s r.bands r.zNU) -
   (S.slot s).gain (S.slot s).base (S.web s r.bands r.thinner)<=12*r.slot.t:=by
 intro s
 obtain ⟨le,d⟩:=S.web_shorten hm s r.bands r.delta_pos.le r.thin
 apply ((S.slot s).gain_sub_le le).trans
 have b:6*s.val.t*rdLog D.K/s.val.a=6*rdLog D.K:=by
  have e:s.val.a=s.val.t:=hr.core.1
  rw [e]
  field_simp [s.val.t_pos.ne']
 rw [b]
 have hz:=rdLog_nonneg D.K
 apply (mul_le_mul_of_nonneg_right d (show 0<=6*rdLog D.K by positivity)).trans
 rw [delta,slack,show s.val.ell=_ from hr.core.2]
 field_simp
 nlinarith [r.slot.t_pos]
lemma opening {C:ℝ} (hC:0<=C) (hb:S.qc6 C)
   (hf:∀ (g:Gauge D) h (r:g.Ramp) hs,r.Eligible->S.Forward r h hs) :
   Opening (2*C+32) D S.fee:=by
 have ok (s):s∈S.menu:=hm.symm ▸ Menu.mem_top _
 constructor
 · intro t ht
   let s:S.menu:=⟨t,ok t⟩
   rw [S.fee_ordinary s]
   exact (hb ht s (.refl t)).trans (mul_le_mul_of_nonneg_right (by linarith) t.t_pos.le)
 intro g h r hr
 let s:S.menu:=⟨_,ok r.slot⟩
 let p:=r.probe h
 let j:=sts ((g.J:(fixed ℝ))/D.n)
 have hv:Fee.Valid S.menu (r.fee h):=hm.symm ▸ r.valid_top h
 change S.fee ⟨s.val,some p⟩<=_*j
 rw [S.fee_extra hv,Cabinet.extra]
 have hj:r.slot.t<=j:=r.fits_slot hr
 have hz:0<=2*j:=by linarith [r.slot.t_pos]
 have low:=S.probe_sep_lb s p s.val.width hz h.cost
 rw [S.price_gain s p (S.good_probe s p),(S.slot s).price_gain_can (S.good_web s p.block p.thinner),
   Plate.capacity,S.slot_vol,s.val.rate_mul] at low
 have bound:2*j*s.val.nu<=2*j:=mul_le_of_le_one_right hz hr.core.nu
 have e:=S.entry hm hC hb r hr s.prop
 have d:=S.drift hm r hr s.prop
 have fw:=hf g h r s.prop hr
 have o:=hb hr.core s (.refl r.slot)
 unfold Forward at fw
 rw [show S.web s p.block p.thinner=S.web s r.bands r.thinner from rfl] at low
 linarith only [low,bound,e,d,fw,o,hj,hz,mul_le_mul_of_nonneg_left hj hC]
end Square
end OAI.NumberTheory.RFS
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Growth
open Tower Gauge
variable {D:Script} (C:Cabinet D) (s:C.menu) (u:FinPlace D.K)
def qD8 (g:Gauge D):(OAI.NumberTheory.RFS.Tower.Iso (((C.slot s)).loc u) (((C.slot s)).loc u)) where
 hom:=((C.slot s)).hot u (g.G 0)
 inv:=((C.slot s)).hot u g.B
 left x:=by
  rw [← Hom.mul_apply, <- ((C.slot s)).hot_mul g.Bgood.rat (g.Ggood 0).rat,
   g.BG,((C.slot s)).hot_one,Hom.one_apply]
 right x:=by
  rw [← Hom.mul_apply, <- ((C.slot s)).hot_mul (g.Ggood 0).rat g.Bgood.rat,
   g.GB,((C.slot s)).hot_one,Hom.one_apply]
lemma zkf (g:Gauge D) (X L) :
  (((C.slot s)).red u ((((C.slot s)).act (g.G 0)).map X)).idx (((C.slot s)).enf u) L =
   (((C.slot s)).red u X).idx (((C.slot s)).enf u) ((C.qD8 s u g).symm.lat L):=by
 let e:=C.qD8 s u g
 have a:e.lat (((C.slot s)).enf u)=((C.slot s)).enf u :=
  e.lat_eq ((C.full s).sends_enf_good (g.Ggood 0) u)
   ((C.full s).sends_enf_good g.Bgood u)
 have b:e.sub (((C.slot s)).red u X)=((C.slot s)).red u ((((C.slot s)).act (g.G 0)).map X):=by
  apply e.sub_eq (((C.slot s)).carries u (g.Ggood 0).rat le_rfl)
  apply ((C.slot s)).carries u g.Bgood.rat
  rw [← Stage.Obj.Hom.mul_map, <- ((C.slot s)).act_mul g.Bgood.rat (g.Ggood 0).rat,
   g.BG,((C.slot s)).act_one,Stage.Obj.Hom.one_map]
 rw [← e.idx_sub (((C.slot s)).red u X),a,b,e.lat_lat_symm]
lemma qIm {T A B:D.Bop} (ht:T.Rat) (ha:A.Rat) (hb:B.Rat)
  (e:A*T=B*T) {X x} (hx:x∈((C.slot s)).red u ((((C.slot s)).act T).map X)) :
  ((C.slot s)).hot u A x=((C.slot s)).hot u B x:=by
 have n:(((C.slot s)).act (A-B)).map ((((C.slot s)).act T).map X) <= ⊥ := by
  rw [← Stage.Obj.Hom.mul_map, <- ((C.slot s)).act_mul (ha.sub hb) ht,sub_mul,e,sub_self,
   ((C.slot s)).act_zero,Stage.Obj.Hom.zero_map]
 have v:=((C.slot s)).carries u (ha.sub hb) n hx
 rw [((C.slot s)).red_bot,((C.slot s)).hot_sub u ha hb] at v
 exact sub_eq_zero.mp v
variable {g:Gauge D} (p:g.Pad) (j:Fin p.R)
lemma qzz {X x} (hx:x∈((C.slot s)).red u ((((C.slot s)).vert (p.proj j)).map X))
  (h:((C.slot s)).hot u ((p.big j).G 0) x∈((C.slot s)).base u)
  (r:Fin p.R):((C.slot s)).hot u (g.G r.val) x∈((C.slot s)).base u:=by
 have a:=D.rat_lift (p.znr j r).rat
 have b:=((p.big j).Ggood 0).rat
 rw [← C.qIm s u (D.rat_lift (Op.rat_block ..)) (a.mul b)
  (g.Ggood _).rat (p.znn j r) hx,((C.slot s)).hot_mul a b,Hom.mul_apply]
 exact C.sends_lift s (p.znr j r) u h
lemma qV6 (r:g.Ramp) {X x} (hx:x∈((C.slot s)).red u ((((C.slot s)).vert (p.proj j)).map X))
  (h:((C.slot s)).hot u ((p.big j).G 0) x∈((C.slot s)).base u) :
  ((C.slot s)).hot u (g.G 0) x∈C.shrink s (r.probe g.ok) u:=by
 classical
 refine (C.mem_shrink s _).mpr ⟨C.qzz s u p j hx h 0, ?_⟩
 intro T hT
 obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hT
 rw [← Hom.mul_apply, <- ((C.slot s)).hot_mul (g.ok.extraGood _).rat (g.Ggood 0).rat,
  Gauge.extra,mul_assoc,g.BG,mul_one]
 exact C.qzz s u p j hx h ⟨k,lt_of_le_of_lt
  (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) p.enough⟩
lemma qEc (r:g.Ramp) (X) :
  ((C.slot s)).gain (C.shrink s (r.probe g.ok)) ((((C.slot s)).act (g.G 0)).map ((((C.slot s)).block p.block j).map X)) ≤
   ((C.slot s)).gain ((C.slot s)).base ((((C.slot s)).act ((p.big j).G 0)).map ((((C.slot s)).block p.block j).map X)):=by
 refine Finset.sum_le_sum λq _=>Finset.sum_le_sum λv _ =>
  mul_le_mul_of_nonneg_left ?_ (D.wt_pos _).le
 rw [C.zkf,C.zkf, <- Sub.idx_subLat, <- Sub.idx_subLat,Lat.idx_eq,Lat.idx_eq]
 apply sub_le_sub_left
 apply Conjectures.Bsd.SeedC03.HeckeWeil.AR.len_mono
 intro x hx
 rw [Sub.mem_subLat] at hx ⊢
 exact C.qV6 s _ p j r x.property hx
end OAI.NumberTheory.RFS.Cabinet
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RFS.Gauge.Pad
open Filter OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.RankCircuits.Square (Stamp Slot)
open Ramp Pas
variable {D:Script} {g:Gauge D} (p:g.Pad) (j:Fin p.R)
def clip {s:Stamp} {ι} (b:(Arr D.S (fixed ι))) (t:ι->Option Stamp)
  (h:∀ i v,t i=some v->v.Thin s):Layer D s (Fin p.R×ι) where
 block:=(by refine (imB1 (adB1 (adB1 (adB1 start D.5) p.3) b) _).pick ?_;exact (λρ x=>(ρ.1.2.get x,ρ.2 x)))
 t a:=if a.1=j then t a.2 else some s
 thin a v e:=by
  split at e
  · exact h _ _ e
  · cases e;exact .refl _
variable (r:g.Ramp)
def hi:=p.clip j r.bands r.thinner r.thin
lemma zHw (i v) (e:r.zNU i=some v):v.Thin r.slot:=by
  rw [Ramp.zNU,Function.comp_apply] at e
  cases h:r.thinner i with
  | none=>rw [h,Fee.shorten] at e;contradiction
  | some t =>
    rw [h,Fee.shorten] at e
    split at e
    · cases e
      apply OAI.NumberTheory.RankCircuits.Square.Stamp.Thin.trans _ (r.thin _ _ h)
      exact ⟨rfl,sub_le_self _ r.delta_pos.le⟩
    · contradiction
def lo:=p.clip j r.bands r.zNU (zHw r)
lemma qJy {x} (h:p.block x=std j) :
  (p.big j).index x=hval (hpGet g.port x):=by
 unfold block at h
 rw [← show hpSub p.pair hpFst=p.port from hpPair_fst p.orth] at h
 unfold Gauge.index big
 rw [← show hpSub p.pair hpSnd=g.port from hpPair_snd p.orth]
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) g.J) p.pair) x) _).use ?_;rintro ⟨⟨⟨⟨_,U⟩,J⟩,P⟩,x⟩ h)
 change (P.get x).1=j at h
 change (weave j J (P.get x)).val=(P.get x).2.val
 rw [show P.get x=((P.get x).1,(P.get x).2) by rfl,zNv,h,Equiv.swap_apply_left]
 simp
lemma qJA {x} (h:p.block x≠std j) :
  g.J<=(p.big j).index x:=by
 unfold block at h
 rw [← show hpSub p.pair hpFst=p.port from hpPair_fst p.orth] at h
 unfold Gauge.index big
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) g.J) p.pair) x) _).use ?_;rintro ⟨⟨⟨⟨_,U⟩,J⟩,P⟩,x⟩ h)
 change (P.get x).1≠j at h
 change J<=(weave j J (P.get x)).val
 rw [show P.get x=((P.get x).1,(P.get x).2) by rfl,zNv]
 apply le_add_left
 apply Nat.le_mul_of_pos_left
 simpa [Fin.pos_iff_ne_zero,← Equiv.eq_symm_apply] using h
lemma qHz {x} (h:p.block x=std j) :
  (p.hi j r).level x=r.l (hpGet g.port x):=by
 unfold Layer.level hi clip depth Ramp.l Ramp.bands
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) p.port) x) D.n) g.J) g.port) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,x⟩,cap4⟩,cap5⟩,cap6⟩ h)
 change cap1.get x=j at h;simp [h]
lemma qHB {x} (h:p.block x≠std j) :
  (p.hi j r).level x=r.order:=by
 unfold Layer.level hi clip depth Ramp.order
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) p.port) x) D.n) (bands r)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,x⟩,cap4⟩,cap5⟩ h)
 simp [h]
private lemma tol :
  std (slack D)*r.order+1<=D.n*std r.delta:=by
 have l:(Much 2 1 ((D.n:(fixed ℝ)))):=Fits.large D.S
 have hz:=Ramp.slack_pos D
 have b:std (slack D)+1<=D.n*std (slack D*r.slot.t):=by
  have q:0<std (slack D*r.slot.t):=std_strictMono (mul_pos hz r.slot.t_pos)
  have a:=l.mul_cancel_right q.ne'
  rw [one_mul] at a
  exact (a.lt_of_mod (((trop_std (slack D)).1.add Grow.rfl).trans
   ((trop_std _).2.resolve_left q.ne')) (mul_pos (Op.cast_pos l) q).le).le
 unfold Ramp.order Ramp.delta
 (revert b;refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,n⟩ b)
 unfold OAI.NumberTheory.RankCircuits.Square.Stamp.m
 apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
  (mul_nonneg (Nat.cast_nonneg _) r.slot.t_pos.le)).le hz.le) _)
 linarith
private lemma drop (n:ℕ) (t:Option Stamp) (d η:ℝ) (h:η+1<=n*d) :
    let a:=(Fee.shorten d t).elim 0 (λs=>s.m n)
    a=0\/a+η<=((t.elim 0 (λs=>s.m n):ℕ):ℝ):=by
  cases t with
  | none=>exact Or.inl rfl
  | some s =>
    rw [Fee.shorten]
    split
    · right
      change (⌈(n:ℝ)*(s.t-d)⌉₊ : ℝ)+η<=(⌈(n:ℝ)*s.t⌉₊ : ℝ)
      have:0 <= s.t - d:=by linarith
      linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) this),Nat.le_ceil ((n:ℝ)*s.t)]
    · exact Or.inl rfl
lemma qSS {x} (h:p.block x=std j) :
  (p.lo j r).level x=0\/(p.lo j r).level x+std (slack D)*r.order ≤
   (r.l (hpGet g.port x):(fixed ℝ)):=by
 have b:=tol r
 unfold Layer.level lo clip depth Ramp.l Ramp.bands Ramp.zNU
 (revert b h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start (order r)) D.n) D.S) p.port) x) g.J) g.port) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap3⟩,cap4⟩,x⟩,cap7⟩,cap8⟩ h b)
 change cap4.get x=j at h
 simp only [Function.comp_apply,h,ite_true]
 exact drop _ _ _ _ b
set_option maxHeartbeats 440000 in
lemma slides (hr:r.Eligible) :
   Slides (p.big j) (p.lo j r) (p.hi j r):=by
 intro a b
 have w:(p.lo j r).level a<=r.order:=(p.lo j r).bound _
 by_cases hb:p.block b=std j
 swap
 · rw [p.qHB j r hb]
   exact le_add_right w
 rw [p.qHz j r hb,p.qJy j hb]
 let x:=hpGet g.port a
 let y:=hpGet g.port b
 by_cases ha:p.block a=std j
 swap
 · by_cases h:g.J<=2*hval y
   · rw [hr.edge h]
     exact le_add_right w
   have m:=p.qJA j ha
   have k:=hr.padding
   change _<=r.l y+(_ - hval y)
   (revert h m k w;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start g.J) (hval y)) r.order) ((p.lo j r).level a)) ((p.big j).index a)) (r.l y)) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,J⟩,t⟩,o⟩,i⟩,m₀⟩,j₀⟩ w k m h)
   dsimp only at *; norm_num at h k;omega
 rw [p.qJy j ha]
 change _<=r.l y+(hval x - hval y)
 obtain h|h:=p.qSS j r ha
 · rw [h];(refine (askSt (adB1 (adB1 (adB1 start (r.l y)) (hval x)) (hval y)) _).use ?_;rintro ⟨⟨⟨_,u⟩,i⟩,k⟩);omega
 change _<=(r.l x:(fixed ℝ)) at h
 rcases le_total (hval x) (hval y) with l|l
 · apply le_add_right
   apply le_trans _ (hr.mono l)
   (revert h;refine (askSt (adB1 (adB1 (adB1 start ((p.lo j r).level a)) r.order) (r.l x)) _).use ?_;rintro ⟨⟨⟨_,i⟩,o⟩,k⟩ h)
   exact_mod_cast (le_trans (le_add_of_nonneg_right (mul_nonneg (slack_pos D).le (by positivity))) h)
 · have k:=hr.ramp l
   (revert k l h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start ((p.lo j r).level a)) r.order) (r.l x)) (r.l y)) (hval x)) (hval y)) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,i⟩,o⟩,X⟩,Y⟩,u⟩,v⟩ k l h)
   dsimp only at *; rw [← Nat.cast_le (α:=ℝ),Nat.cast_add,Nat.cast_sub l]
   linarith
open Stage.Obj
set_option maxHeartbeats 480000 in
lemma curtain (S:Square D) (s:S.menu) {ι} [Fintype ι] b (t:ι->Option Stamp) h :
   S.curtain s (p.clip j b t h)=((S.slot s).block p.block j).map (S.web s b t):=by
 let M:=p.clip j b t h
 have row (i:ι):(S.slot s).block M.block (j,i) =
     (S.slot s).block p.block j*(S.slot s).block b i:=by
   unfold BAction.block
   rw [← (S.slot s).vert_mul (Op.rat_block ..) (Op.rat_block ..)]
   congr 1
   simp only [Op.block,Op.mask_mul]
   congr 1
   unfold M clip;(refine (askSt (adB1 (adB1 (adB1 start D.S) p.port) b) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,b⟩)
   funext x;simp
 have focus (i):M.t (j,i)=t i:=ite_eq_left rfl
 change S.web s M.block M.t=_
 rw [Cabinet.web,Cabinet.web,Hom.map_iSup]
 apply le_antisymm
 · apply iSup_le;rintro ⟨k,i⟩
   by_cases h:k=j
   · subst k;rw [row,focus,Hom.mul_map]
     exact le_iSup_of_le i le_rfl
   rw [show M.t (k,i)=some s.val from ite_eq_right h,S.suffix_self,Hom.map_bot]
   exact bot_le
 apply iSup_le;intro i
 apply le_iSup_of_le (j,i)
 rw [row,focus,Hom.mul_map]
end OAI.NumberTheory.RFS.Gauge.Pad
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Filter OAI.NumberTheory.RankCircuits NSA Growth
open Gauge
variable {D:Script} (S:Square D)
set_option maxHeartbeats 380000 in
lemma qE6 (h:S.LeakLaw) (room:Room D.S D.n) (g:Gauge D) (r:g.Ramp)
  (hs:r.slot∈S.menu) (hr:r.Eligible):S.Forward r g.ok hs:=by
 classical
 obtain ⟨p⟩:=g.pad room
 unfold Forward
 intro s
 have e (j E) (hE:E∈(r.probe g.ok).extra):Commute (D.lift (p.proj j)) E:=by
  obtain ⟨k,-,rfl⟩:=Finset.mem_image.mp hE
  exact p.zjK j k
 apply (S.gain_probe s p.block (r.probe g.ok) (λj=>p.zjJ j 0) e).le.trans
 refine le_trans ?_ (S.gain_web s p.block r.bands r.zNU).ge
 apply Finset.sum_le_sum
 intro j _
 have a:=h s (p.big j) (p.lo j r) (p.hi j r) (p.slides j r hr)
 have u:=p.curtain j S s r.bands r.thinner r.thin
 have v:=p.curtain j S s r.bands r.zNU (Pad.zHw r)
 apply (S.qEc s p j r (S.web s r.bands r.thinner)).trans
 apply le_trans _ (congrArg ((S.slot s).gain (S.slot s).base) v).le
 exact (congrArg (λY=>(S.slot s).gain (S.slot s).base
  (((S.slot s).act ((p.big j).G 0)).map Y)) u.symm).le.trans a
end OAI.NumberTheory.RFS.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum.Bin
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
structure Rack (h:b.Respects e) where
 V (w:ℝ):S.W.Bundle
 neutral (w):(V w).Semistable
 ev (s) (w):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((V w).obj) (b.spanObj s))
 integral_ev (s w):(V w).Integral (b.span s w) (ev s w)
 surj (s) {w}:s.val.width+b.δ<=w->Function.Surjective (ev s w)
 inj (s) {w}:w <= s.val.width->Function.Injective (ev s w)
 send (T:D.R) (w w'):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((V w).obj) ((V w').obj))
 integral_send {T:D.R}:T.Good D.n -> ∀ {w w'},w+T.cost D.n<=w' →
  (V w).Integral (V w') (send T w w')
 ev_send (s) {T:D.R}:T.Good D.n -> ∀ {w w'},w+T.cost D.n<=w' →
  (ev s w').comp (send T w w')=((h.slot s).vert T).comp (ev s w)
 radix (q) {d w w'}:0<=d->0<=w->w'=d+w →
  (send 1 d w').range⊓(send (D.pow q d) w w').range = ⊥
 res_ev {s t:S.menu}:t.val.Thin s.val -> ∀ w,(b.res s t).comp (ev s w)=ev t w
variable {h:b.Respects e}
abbrev Rack.qkX (r:Rack h):Cabinet D where
 W:=S.W
 menu:=S.menu
 slot:=h.slot
 full:=h.full
 V:=r.V
 neutral:=r.neutral
 ev:=r.ev
 ev_integral:=r.integral_ev
 surj s:=⟨_,r.surj s le_rfl⟩
 inj:=r.inj
 send:=r.send
 send_integral:=r.integral_send
 ev_send:=r.ev_send
 radix:=r.radix
 res:=b.res
 rhot:=b.rhot
 res_ev:=r.res_ev
 res_act k:=h.res_act k
 rsync k:=b.rsync k
 rhot_base k:=h.rhot_base k
 rhot_enf k:=h.rhot_enf k
end FinSum.Bin
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open Little
variable {D:Scale}
structure Plate (h:D<=G) (X:C.Obj) where
 Tight {A:Little.Wire D}:(on h X A).Sub->Prop
 length {A:Little.Wire D}:(on h X A).Sub->D.R
 tight_bot (A):Tight (A:=A) ⊥
 tight_top (A):Tight (A:=A) ⊤
 tight_inf {A} {U V:(on h X A).Sub}:Tight U->Tight V->Tight (U⊓V)
 tight_sup {A} {U V:(on h X A).Sub}:Tight U->Tight V->Tight (U⊔V)
 tight_image {A B} (f:Little.Arr A B) {U}:Tight U->Tight ((run h X f).image U)
 tight_preimage {A B} (f:Little.Arr A B) {V}:Tight V->Tight ((run h X f).preimage V)
 tight_pi {I:NSA.Obj.{0}} [D.Small I] [G.Small I] {W:I->Little.Wire D}
  (hw:Legal W) {U:∀ i,(on h X (W i)).Sub} (hu:Legal U) (t:∀ i,Tight (U i)) :
  Tight ((onPi h X W hw).hom.preimage (.pi U))
 legal_length:Legal (λA U (_:Tight U) => @length A U)
 length_bot (A) : @length A ⊥ = 0
 length_mono {A} {U V:(on h X A).Sub} :
  Tight U->Tight V->U<=V->length U<=length V
 length_modular {A} {U V:(on h X A).Sub} :
  Tight U->Tight V->length (U⊓V)+length (U⊔V)=length U+length V
 length_split {A B} (f:Little.Arr A B) {U} (t:Tight U) :
  length (U⊓(run h X f).ker)+length ((run h X f).image U)=length U
 browse (n:ℕ) (A:Little.Wire D):(fixed ℕ)->(on h X A).Sub
 legal_browse (n:ℕ):Legal (browse n)
 enum_all {P:Probe} {A:P->Little.Wire D} (ha:Legal A)
  {U:∀ p,(on h X (A p)).Sub} (hu:Legal U) (t:∀ p,Tight (U p)) :
  ∃ N:ℕ, ∀ n≥N, ∃ i:(Arr P (fixed ℕ)), ∀ p,browse n (A p) (i p)=U p
namespace Plate
variable {h:D<=G} {X:C.Obj}
structure Strict (p:Plate h X) where
 K:HX D (Little.sig D)
 pass {A:Little.Wire D}:(on h X A).Sub->K.Zone A
 legal_pass:Legal (λA U (_:p.Tight U) => @pass A U)
 dim_pass {A} {U:(on h X A).Sub} (t:p.Tight U) :
  (pass U).dim=p.length U
 pass_inf {A} {U V:(on h X A).Sub} (t:p.Tight U) (v:p.Tight V) :
  pass (U⊓V)=pass U⊓pass V
 pass_image {A B} (f:Little.Arr A B) {U} (t:p.Tight U) :
  pass ((run h X f).image U)=(pass U).image f
 onto {P:Probe} {A:P->Little.Wire D} (ha:Legal A)
  {V:∀ p,K.Zone (A p)} (hv:Legal V) :
  ∃ U:∀ i,(on h X (A i)).Sub,Legal U/\(∀ i,p.Tight (U i)) /\ ∀ i,pass (U i)=V i
def Theorem:Prop :=
 ∀ {D G:Scale} {kx:Sig G} {C:HX G kx} {h:D<=G} {X:C.Obj}
  (p:Plate h X),Nonempty p.Strict
end Plate
end OAI.NumberTheory.RankCircuits.HX
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
abbrev Letter:=List Bool->List Bool->ℤ
abbrev Sheet:=ℕ->ℕ->Letter
def bit (A:Letter) (s t:Bool):Letter:=λi j=>A (s :: i) (t :: j)
def hbit (A:Hy Letter) (s t:Bool):Hy Letter :=
 (by refine (im (ad start A) _).pick ?_;exact (λρ=>bit ρ.2 s t))
def zdp (n:ℕ):Bool:=n % 2 == 1
def zKX (A:Sheet):Sheet :=
 λi j=>bit (A (i/2) (j/2)) (zdp i) (zdp j)
def zbt (m n t z:ℕ) (A B:Sheet):Sheet :=
 let U:Sheet:=λi j =>
  (A m j - (i:ℤ)•A i j)+(t:ℤ)•(B i n - ((m+j:ℕ):ℤ)•B i j)
 let V:Sheet:=λi j=>A i j+(t:ℤ)•B i j
 if z=0 then V else U+((z-1:ℕ):ℤ)•V
def letter (A:Hy Sheet) (i j:(fixed ℕ)):Hy Letter:=(by refine (im (ad (ad (ad start A) i) j) _).pick ?_;exact (λρ=>ρ.1.1.2 ρ.1.2 ρ.2))
def qzf (A:Hy Sheet):Hy Sheet:=(by refine (im (ad start A) _).pick ?_;exact (λρ=>zKX ρ.2))
def zyE (m n t z:(fixed ℕ)) (A B:Hy Sheet):Hy Sheet :=
 (by refine (im (ad (ad (ad (ad (ad (ad start m) n) t) z) A) B) _).pick ?_;exact (λρ=>zbt ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))
def ztY (t:(fixed ℤ)) (a:Hy Letter):Hy Letter:=(by refine (im (ad (ad start t) a) _).pick ?_;exact (λρ=>ρ.1.2•ρ.2))
structure Runner (X Y:C.Obj) where
 read:(fixed ℕ)->Hy Letter->(HX.Hom X Y)
 legal:Legal read
namespace Runner
variable (R:Runner X Y)
structure Rules (k:(fixed ℕ)):Prop where
 zero (A):R.read 0 A=0
 add {d} (hd:d<=k) (A B):R.read d (A+B)=R.read d A+R.read d B
 scale {d} (hd:d<=k) (t:G.Integer) (A) :
  R.read d (ztY t A)=t•R.read d A
 recovery {d} (hd:d<k) :
  ∃ (inlet:Bool->Bool->((HX.Hom X X))) (outlet:Bool->Bool->((HX.Hom Y Y))), ∀ (a b:Bool) (A:Hy Letter),
   twin (λs t=>R.read d (hbit A s t)) (inlet b) (outlet a) =
    if a=b then R.read (d+1) A else 0
def block (d m n:(fixed ℕ)) [G.Small (HFin m)] [G.Small (HFin n)] (A:Hy Sheet) :
  (HX.Hom (X.pow (HFin n)) (Y.pow (HFin m))) :=
 Hom.matrix λi j=>R.read d (letter A (hval i) (hval j))
set_option synthInstance.maxSize 2048 in
private lemma qrD {T:Probe} {A:T->Hy Sheet} {i j:T->fixed ℕ}
  (hA:Plot A) (hi:Plot i) (hj:Plot j) :
  Plot (λt=>letter (A t) (i t) (j t)) :=
 Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Sheet)×ℕ)×ℕ)
  (λ _=>Letter) (λρ=>ρ.1.1.2 ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push _ (λ _=>ℕ) (Transfer.Prog.plot_push _ (λ _=>ℕ)
   (Transfer.Prog.plot_push _ (λ _=>Sheet) (legal_auto Transfer.Prog.empty T) hA) hi) hj)
set_option maxHeartbeats 600000 in
private lemma qrE {T:Probe} {d m n:T->fixed ℕ} {A:T->Hy Sheet}
  (hd:Plot d) (hm:Plot m) (hn:Plot n) (hA:Plot A) :
  Plot (λt=>λ(i:HFin (m t)) (j:HFin (n t)) =>
   R.read (d t) (letter (A t) (hval i) (hval j))):=by
 refine plot_fun λP u i hi=>plot_fun λU v j hj =>
  ((R.legal U).app ((hd.reindex u).reindex v)).app ?_
 have a:Plot (λt=>hval (i (v t))):=Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty U)
   ((hm.reindex u).reindex v)) (hi.reindex v))
 have b:Plot (λt=>hval (j t)):=Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty U)
   ((hn.reindex u).reindex v)) hj)
 exact qrD ((hA.reindex u).reindex v) a b
lemma legal_block:Legal R.block:=by
 refine legal_fun λP d hd=>plot_fun λQ u m hm=>plot_fun λV v n hn =>
  plot_fun λS w x hx=>plot_fun λU r y hy=>plot_fun λT t A hA => ?_
 have d':=((((hd.reindex u).reindex v).reindex w).reindex r).reindex t
 have m':=(((hm.reindex v).reindex w).reindex r).reindex t
 have n':=((hn.reindex w).reindex r).reindex t
 exact (((((((Hom.legal_matrix T).app
  (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T) n'))).app
  (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T) m'))).app
   (hy.reindex t)).app ((hx.reindex r).reindex t)).app (plot_fun λZ _ _ _=>legal_auto X Z)).app
   (plot_fun λZ _ _ _=>legal_auto Y Z)).app (R.qrE d' m' n' hA)
variable {R} {k d m n:(fixed ℕ)}
@[simp] lemma qjc [G.Small (HFin m)] [G.Small (HFin n)] (A:Hy Sheet) (i j) :
  (R.block d m n A).entry i j=R.read d (letter A (hval i) (hval j)) :=
 Hom.entry_matrix (legalK _) (legalK _) (λT =>
  R.qrE (legal_auto d T) (legal_auto m T) (legal_auto n T) (legal_auto A T))
def score (R:Runner X Y) (d m n:(fixed ℕ)) (hm:G.Mod m) (hn:G.Mod n)
  (A:Hy Sheet):G.R :=
 have:=Scale.small_hFin hm
 have:=Scale.small_hFin hn
 (R.block d m n A).rank
lemma legal_score:Legal R.score:=by unfold score;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>plot_fun λJ_4 r_3 x_4 a=>plot_fun λJ_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.app (Hom.legal_rank J_5) (Plot.app (Plot.app (Plot.app (legal_pow J_5) (legal_auto X J_5)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof λi=>Scale.small_hFin (x_4 (ieval r_4 i))))) (Plot.app (Plot.app (Plot.app (legal_pow J_5) (legal_auto Y J_5)) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (plot_proof λi=>Scale.small_hFin (x_3 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_block R J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (plot_proof λi=>Scale.small_hFin (x_3 (ieval r_3 (ieval r_4 i))))) (plot_proof λi=>Scale.small_hFin (x_4 (ieval r_4 i)))) ‹Plot x_5›)
lemma nonneg (hm:G.Mod m) (hn:G.Mod n) (A:Hy Sheet) :
 0<=R.score d m n hm hn A:=Hom.rank_nonneg _
lemma zuO (h:R.Rules k) (hm:G.Mod m) (hn:G.Mod n) (A:Hy Sheet) :
  R.score 0 m n hm hn A=0:=by
 have:=Scale.small_hFin hm
 have:=Scale.small_hFin hn
 unfold score
 have hz:R.block 0 m n A=0:=Hom.entry_ext (λi j=>by simp [h.zero]) (legalK _)
 dsimp only
 rw [hz,Hom.rank,Sub.dim_eq_zero]
 apply Obj.Sub.ext;intro;simp [Hom.mem_range];exact eq_comm
lemma zuE
  (h:R.Rules k) (hd:d<k) (hm:G.Mod m) (hn:G.Mod n)
  {m' n':(fixed ℕ)} (hm':G.Mod m') (hn':G.Mod n') (me:2*m <= m') (ne:2*n<=n')
  (A:Hy Sheet) :
  2*R.score (d+1) m n hm hn A<=R.score d m' n' hm' hn' (qzf A):=by
 have:=Scale.small_hFin hm
 have:=Scale.small_hFin hn
 have:=Scale.small_hFin hm'
 have:=Scale.small_hFin hn'
 obtain ⟨inlet,outlet,recov⟩:=h.recovery hd
 have pair (a b:(fixed ℕ)) (hab:2*a<=b) (s:Bool) :
   ∃ r:(Arr (HFin a) (HFin b)), ∀ i,hval (r i)=2*hval i+(std s.toNat):=by
  cases s <;> revert hab <;> refine (askSt (adB1 (adB1 start a) b) _).use ?_ <;>
   rintro ⟨⟨_,a⟩,b⟩ hab <;> push_cast at hab
  · exact ⟨λ(i:Fin a)=>⟨2*i.val+0,by change 2*i.val+0<b;omega⟩,λ _=>rfl⟩
  · exact ⟨λ(i:Fin a)=>⟨2*i.val+1,by change 2*i.val+1<b;omega⟩,λ _=>rfl⟩
 choose r hr using pair m m' me
 choose c hc using pair n n' ne
 rw [two_mul]
 refine double_bit _ _ (λs i=>r s i) (λs i=>c s i)
  inlet outlet ?_ (λ _=>legal_ieval_const _) (λ _=>legal_ieval_const _)
 intro a b i j
 have g (s t:Bool) :
   letter (qzf A) (hval (r s i)) (hval (c t j)) =
   hbit (letter A (hval i) (hval j)) s t:=by
  rw [hr,hc]
  cases s <;> cases t <;>
   refine (ask (ad (ad (ad start A) (hval i)) (hval j)) _).use ?_ <;>
   rintro ⟨⟨⟨_,A⟩,i⟩,j⟩ <;>
   simp [zKX,zdp,Nat.mul_add_div]
 simp_rw [qjc,g]
 exact recov ..
end Runner
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum.Bin.Rack
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 {h:b.Respects e} (r:Rack h) (s:S.menu) (p:Fee.Probe D)
private lemma qox (v:Option Stamp) (x:(b.vHi s).sub)
    (k:(b.vHi s).incl x∈S.suffix s v) :
    (b.vLo s).cls _ x∈r.qkX.suffix s v:=by
  change _∈(Fee.request S.menu s.val v).elim ⊤ (λt=>(b.res s t).ker)
  rw [Cabinet.suffix] at k
  cases req:Fee.request S.menu s.val v with
  | none=>exact Cut.mem_top
  | some t =>
    rw [req] at k
    have kt:=(Fee.request_spec req).2
    change _∈(b.res s t).ker
    rw [Hom.mem_ker,b.res_intervalMap kt,Hom.intervalMap_cls,Cut.cls_eq_zero,
      Hom.incl_subMap,Hom.mem_ker.mp k]
    exact Cut.zero_mem _
private lemma qov {T:D.Bop} (kt:T.Rat) (kp:T.Pure) (x:(b.vHi s).sub) :
   ∃ y:(b.vHi s).sub,
    (b.vHi s).incl y=(S.slot s).act T ((b.vHi s).incl x) ∧
    (r.qkX.slot s).act T ((b.vLo s).cls _ x)=(b.vLo s).cls _ y:=by
 use ((S.slot s).act (D.rename e T)).subMap _ _ (h.stable_vHi s kt) x
 erw [Hom.incl_subMap]
 constructor
 · rw [D.rename_pure e kp]
 · change b.patch s s _ _=_
   rw [patch,Hom.patch_eq (h.stable_vLo s kt) (h.stable_vHi s kt)]
   rfl
private lemma qow (x:(b.vHi s).sub) (k:(b.vHi s).incl x∈S.probe s p) :
  (b.vLo s).cls _ x∈r.qkX.probe s p:=by
 rw [Cabinet.probe_eq_comap,Hom.mem_comap,Cabinet.mem_web] at k ⊢
 intro i
 obtain ⟨y,ey,ey'⟩:=r.qov s p.okB.rat p.okB.pure x
 rw [ey']
 obtain ⟨z,ez,ez'⟩:=r.qov s (D.rat_lift (Op.rat_block p.block i _))
  (λ _=>Op.pure_block ..) y
 refine ez' ▸ r.qox s _ z ?_
 rw [ez,ey]
 exact k i
lemma zqa:r.qkX.Resizes s ⊤ := by
 intro t ht
 rw [Hom.map_top,Hom.range_eq_top.mpr (r.qkX.res_surjective ht)]
 change (h.slot t).obj.vol=(h.slot s).obj.vol*_
 rw [h.slot_vol,h.slot_vol]
 field_simp [s.val.width_pos.ne']
lemma zdB:b.part s (S.probe s p)=r.qkX.probe s p:=by
 apply eq_of_len_eq
 · exact Hom.map_le.mpr (λx=>r.qow s p x)
 rw [part,Cut.len_part,gap,inf_comm _ (S.probe s p),inf_assoc,
  inf_eq_right.mpr (b.vLe s)]
 unfold vLo vHi
 erw [b.fine_hi.good.len_probe_inf_view s p b.sp_hi,b.fine_lo.good.len_probe_inf_view s p b.sp_lo,
  S.tie.len_view s b.fine_lo.good,S.tie.len_view s b.fine_hi.good,
  r.qkX.len_probe_eq s (r.zqa s)]
 change _=(h.slot s).obj.vol*p.keep S.menu _
 rw [h.slot_vol,mass,wt,mul_sub,sub_mul]
lemma ziC :
  b.pre s (r.qkX.probe s p)=b.vLo s⊔(S.probe s p⊓b.vHi s):=by
 rw [← r.zdB,b.pre_part,inf_comm]
end FinSum.Bin.Rack
end OAI.NumberTheory.RFS
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj VF
namespace Params.Pairing
variable {z:Params} {s t p k} (h:z.Pairing s t p k)
include h
lemma zlR:t.b/t.a=s.b/s.a:=by
 have p0:0<p.num^k:=by
  have i:=p.num_pos
  (revert i;refine (askSt (adB1 (adB1 start p) k) _).use ?_;rintro ⟨⟨_,p⟩,k⟩ i);positivity
 rw [h.left,h.right,mul_div_mul_left _ _ p0.ne']
lemma bands:s.ell=t.ell:=by
 have w (s:Slot):s.ell=hlog (s.b/s.a):=by (refine (askSt (adB1 start s) _).use ?_;rintro ⟨_,s⟩);rfl
 rw [w,w,h.zlR]
end Params.Pairing
namespace Plates
variable (z:Plates true) [Rooted z]
variable {s t p k} (h:z.Pairing s t p k)
include h
omit h in
lemma zKG {s t:Slot} {p:HPrime} (l:z.Live s) (r:z.Live t) (hp:z.Has p) :
  z.Slim ((s.t+t.t)*p.log):=by
 have fy:z.u.mid z.basic<z.basic:=z.qNn.2.1
 have n:z.basic.Mod z.floorWide:=Scale.le_def.mp fy.le
 have k:=B35.far (n.add n) z.qNn.2.2.1 (zero_lt_one.trans z.qNn.1)
 exact ⟨(mul_pos (add_pos s.t_pos t.t_pos) p.log_pos).le,
  by rw [add_mul];exact (add_le_add (z.qzV l hp) (z.qzV r hp)).trans k.le⟩
lemma qGr :
  ((HX.Obj.prod ((z.Y s p .canon)) ((z.Y t p .canon)))).rollIm (z.B/2) ≤
   ((z.lo s t p).copair (-(z.hi s t p))).ker:=by
 have l:=h.low
 have r:=h.high
 have hp:=h.has
 have nil:(z.Lens s t p).rollIm (z.B/2) = ⊥ := by
  rw [rollIm, <- (z.lo_surj h).range, <- Hom.image_rollIm]
  apply bot_unique
  rw [Hom.image_le]
  refine le_trans ?_ (z.le_lo_ker h)
  have md:z.d.Mod ((t.t+s.t)*p.log/t.a):=by
   rw [div_eq_mul_inv]
   exact (((z.t29 r).add (z.t29 l)).mul (z.log29 hp)).mul r.mod.2.1
  exact Sub.roll_anti _ (by linarith only [z.bar29 md,z.B_pos])
 rw [Hom.ker,← Hom.image_le,Hom.image_rollIm]
 exact le_trans (Sub.roll_le_rollIm ..) nil.le
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
include u
lemma arc_free {x p a b} (hp:z.Has p) (hx:z.Slim x) (r:SliceOK p a b) :
  ((z.arc p x a b).image (z.bind U p x)).Free z.B
   (z.mass U*z.G.res (x*share p a b)):=by
 have w:=z.zzS hx
 refine qDl ((z.arc_on hp w r.1).proj b)
  (u.qDc hp w) (u.arc hp hx r.1 b) ?_
 rw [← Plates.heat,u.qHh hp hx r,
  Scale.res_mul (w.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (r.share_mod _)]
 ring
variable {s t p k} (h:z.Pairing s t p k)
include h
lemma joint {x} (e:(s.t+t.t)*p.log=x) :
   ((z.ey s p x).pair (z.ey t p x)).image
      ((z.arc p x s.a s.b).image (z.bind U p x)) =
     (z.knot U s p .canon).prod (z.knot U t p .canon) ⊓
      ((z.lo s t p).copair (-(z.hi s t p))).ker:=by
 have l:=h.low
 have r:=h.high
 have hp:=h.has
 have hx:z.Slim x:=e ▸ z.zKG l r hp
 have w:=z.zzS hx
 have arc:=slot_slice p s
 have share_eq (m:z.G.R):m*z.G.res (x*share p s.a s.b) =
     m*z.G.res s.mu+m*z.G.res t.mu:=by
   have same:share p t.a t.b=share p s.a s.b:=by unfold share;rw [h.zlR]
   rw [← mul_add, <- Scale.res_add (l.mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (r.mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)),← slot_share p s,← slot_share p t,
     same, <- e,add_mul,add_mul]
 rw [← z.ey_joint h w e]
 refine zEY _ (z.arc_free_mass hp w s.a_pos s.lt.le arc.2.2) ?_
   (u.arc_free hp hx arc) ?_ (Hom.image_le_range ..)
   (half_lt_self z.B_pos) ?_ ?_
 · change Obj.Free _ _ (_*z.G.res (x*share p s.a s.b))
   rw [share_eq]
   exact Free.prod (z.free_Y_mass l hp z.valid_canon) (z.free_Y_mass r hp z.valid_canon)
 · rw [share_eq]
   exact (u.qDg l hp _).prod (u.qDg r hp _)
 · rw [z.ey_joint h w e];exact z.qGr h
 apply le_trans (Hom.image_mono _ (u.arc hp hx s.a_pos s.b))
 rw [Hom.image_le];intro _ y hy
 rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
 simp
 exact ⟨u.ey l hp w (Hom.mem_image_of_mem _ hy),u.ey r hp w (Hom.mem_image_of_mem _ hy)⟩
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable (z:Plates true) [Rooted z]
variable {s t p k} (h:z.Pairing s t p k)
include h
lemma zpY {r w} (lr:r <= s) (lw:w<=t) (hr:z.Pairing r w p k) :
  (z.resY s r p .canon).image (z.lo s t p).ker<=(z.lo r w p).ker:=by
 rw [Hom.image_le]
 intro _ x hx
 rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,
  <- (z.focus_comm h lr lw hr).1,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s t p k} (h:z.Pairing s t p k)
include u h
lemma zpX {w} (lw:w <= s) (hw:z.Pairing w t p k) :
   (z.resY s w p .canon).image (z.knot U s p .canon⊓(z.lo s t p).ker) =
    z.knot U w p .canon⊓(z.lo w t p).ker:=by
 apply le_antisymm
 · exact le_inf
    ((Hom.image_mono _ inf_le_left).trans (u.zpV h.low h.has lw).le)
    ((Hom.image_mono _ inf_le_right).trans (z.zpY h lw le_rfl hw))
 intro _ y hy
 obtain ⟨my,ky⟩:=Sub.mem_inf.mp hy
 let x:=(w.t+t.t)*p.log
 have hx:z.Slim x:=z.zKG hw.low hw.high hw.has
 have width:=z.zzS hx
 have i:((((z.ey w p x).pair (z.ey t p x)).image (z.bind U p x)).contains (y.pair 0)):=by
   apply Hom.image_mono _ (u.arc h.has hx w.a_pos w.b)
   rw [u.joint hw rfl]
   simp [my,Hom.mem_ker.mp ky]
 obtain ⟨a,ma,e⟩:=Hom.mem_image.mp i
 have et:z.ey t p x a=0:=by simpa using congrArg El.snd e
 refine Hom.mem_image.mpr ⟨_,Sub.mem_inf.mpr
   ⟨u.ey h.low h.has width (Hom.mem_image_of_mem _ ma),?_⟩,?_⟩
 · rw [Hom.mem_ker,← Hom.comp_apply,z.lo_ey h width,Hom.comp_apply,et,Hom.apply_zero]
 rw [← Hom.comp_apply,z.resY_ey h.low lw h.has width]
 simpa using congrArg El.fst e
lemma layer {w} (lw:w <= s) (hw:z.Pairing w t p k) :
  (z.knot U s p .canon).leak (z.lo s t p).ker -
   (z.knot U w p .canon).leak (z.lo w t p).ker =
  (z.knot U s p .canon⊓(z.resY s w p .canon).ker).leak (z.lo s t p).ker:=by
 unfold Sub.leak
 rw [← u.zpX h lw hw, <- u.zpV h.low h.has lw,
  inf_assoc,inf_comm (z.resY s w p .canon).ker _,← inf_assoc]
 linarith [(z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon),
  (z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon⊓(z.lo s t p).ker)]
lemma qDh {w} (lw:w <= s) (wi:w.I=s.I) :
  (z.knot U s p .canon⊓(z.resY s w p .canon).ker).Free z.B
   (z.mass U*z.G.res ((s.t - w.t)*t.ell)):=by
 have l:=h.low
 have lw':=l.mono lw
 rw [← h.bands,show (s.t-w.t)*s.ell=s.mu-w.mu by
  unfold Slot.mu Slot.ell;rw [wi,sub_mul],
  Scale.res_sub (l.mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (lw'.mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)),mul_sub]
 apply (u.qDg l h.has _).kernel
 rw [u.zpV l h.has lw]
 exact u.qDg lw' h.has _
end Sync
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
def angle (s t p):=b.spread (z.lo s t p).ker
omit [Rooted z] in
lemma qNZ:Legal b.angle:=by unfold angle;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_spread b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto Mode.canon J_2)) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto Mode.canon J_2))) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plates.legal_lo z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))
variable {s t p k} (h:z.Pairing s t p k)
include h
lemma qMQ {w} (lw:w <= s) (wi:w.I=s.I)
  (hw:z.Pairing w t p k) :
  b.amount*z.G.res ((t.t - (s.t - w.t))*p.log/t.b) *
   z.G.res ((s.t - w.t)*t.ell)<=b.angle s t p - b.angle w t p:=by
 have l:=h.low
 have r:=h.high
 have hp:=h.has
 have lw':=hw.low
 have t0:=((w.le_def s).mp lw).2
 rw [mul_comm b.amount,mul_assoc,amount,sub_mul (z.mass _)]
 unfold angle spread
 rw [sub_sub_sub_comm,b.syncU.layer h lw hw,b.syncL.layer h lw hw]
 exact zC0 (inf_le_inf (z.knot_mono b.le ..) le_rfl) (z.free_Y_mass l hp z.valid_canon)
  (b.syncL.qDh h lw wi) (b.syncU.qDh h lw wi)
  (mul_le_mul_of_nonneg_right (z.mass_mono b.le) (B35.nonneg
   ((((z.t29 l).sub (z.t29 lw')).mul (z.d.mod_one.of_between t.ell_pos.le t.ell_lt.le)).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))
   (mul_nonneg (sub_nonneg.mpr t0) t.ell_pos.le)))
  (by
   have md:z.d.Mod ((t.t - (s.t - w.t))*p.log/t.b):=by
    rw [div_eq_mul_inv]
    exact (((z.t29 r).sub ((z.t29 l).sub (z.t29 lw'))).mul (z.log29 hp)).mul r.mod.zn2
   linarith only [z.bar29 md,z.B_pos])
  ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (z.lo_ker_layer h lw wi))
end Span
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
lemma zzY {G:Scale} {a b:(fixed ℝ)}
  (ha:G.Mod a) (hb:G.Mod b) (hab:a<=b)
  (f:(fixed ℝ)->G.R) (d C:G.R)
  (step:∀ x y,a<=x->x<y->y<=b →
   d*G.res (y-x) - C*G.res ((y-x)^2)<=f y - f x)
  (hf:Legal f:=by assumption) :
  d*G.res (b-a)<=f b - f a:=by
 rcases hab.eq_or_lt with rfl|l
 · simp
 let t x:=max a (min x b)
 have fix {x} (i:a<=x) (j:x<=b):t x=x:=by unfold t;(grind)
 have mt (x):G.Mod (t x):=by
  have p:a<=t x:=le_max_left _ _
  have q:t x<=b:=max_le hab (min_le_right _ _)
  simpa only [sub_add_cancel] using
   (((hb.sub ha).of_between (sub_nonneg.mpr p) (by linarith only [q])).add ha)
 have h:=zHO ha hb l
  (λx y=>f y - f x - d*G.res' (t y - t x) ((mt y).sub (mt x)))
  C (λx y i j k=>by
   unfold Scale.res'
   rw [fix (i.trans j).le k,fix i.le (j.le.trans k),fix le_rfl hab,
    <- sub_add_sub_cancel y x a,Scale.res_add
     ((hb.sub ha).of_between (sub_nonneg.mpr j.le) (by linarith only [k,i]))
     ((hb.sub ha).of_between (sub_nonneg.mpr i.le) (by linarith only [j,k])),mul_add]
   exact le_of_eq (by ring))
  (λx y i j k=>by
   unfold Scale.res'
   rw [fix (i.trans j.le) k,fix i (j.le.trans k)]
   linarith [step x y i j k]) (legal_start:=by
    apply legal_fun
    intro J x hx
    have ht:Plot (λi=>t (x i)):=Lift.plot_map₂ (max (α:=ℝ)) (legal_auto a J)
     (Lift.plot_map₂ (min (α:=ℝ)) hx (legal_auto b J))
    exact ((Scale.legal_sub J).app (((Scale.legal_sub J).app (hf.map hx)).app (legal_auto (f a) J))).app
     (((Scale.legal_mul J).app (legal_auto d J)).app
      (((Scale.legal_res' J).app (Lift.plot_map₂ (λl r:ℝ=>l-r) ht (legal_auto (t a) J))).app
       (plot_proof λi=>(mt (x i)).sub (mt a)))))
 unfold Scale.res' at h
 rwa [fix hab le_rfl,fix le_rfl hab,sub_nonneg] at h
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s t p k} (h:z.Pairing s t p k)
include h
lemma qT3 :
  b.amount*z.G.res ((s.t*p.log)*(t.mu/t.b))<=b.angle s t p:=by
 have sl:=h.low
 have tl:=h.high
 have hp:=h.has
 let a:=min s.t (z.n:(fixed ℝ))⁻¹
 have ms:=(z.t29 sl).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have ax:0<a/\a <= s.t/\z.G.res (s.t-a)=z.G.res s.t:=by
  have g:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
  have ti:z.G.Tiny (z.n:Hy ℝ)⁻¹:=Scale.Tiny.mono (g.trans_much z.on_n.2).invTiny z.sharp_ge
  have p:=lt_min s.t_pos (inv_pos.mpr z.on_n.1)
  have small:z.G.Tiny a :=
    Grow.trans_much (Grow.of_nonneg_le p.le (min_le_right _ _)) ti
  refine ⟨p,min_le_left _ _,Scale.res_eq ?_⟩
  refine AlmostEq.trans ?_ (Scale.res_approx ms)
  change z.G.Tiny (s.t-a-s.t)
  rw [show s.t-a-s.t = -a by ring]
  exact small.neg
 let g (x:(fixed ℝ)):=Slot.mk s.I (max a x) (lt_max_of_lt_left ax.1) s.b_le
 have gi x:(g x).I=s.I:=by simp [g]
 have gt {x} (i:a<=x):(g x).t=x:=by simp [g,i]
 have ge:g s.t=s:=Slot.ext (gi _) (gt ax.2.1)
 have gl:Monotone g:=by
  intro x y le
  rw [Slot.le_def,HB.subset,gi,gi]
  unfold g;rw [Slot.t_mk,Slot.t_mk]
  exact ⟨⟨le_rfl,le_rfl⟩,max_le_max le_rfl le⟩
 have pair {x} (i:x <= s.t):z.Pairing (g x) t p k :=
  ⟨sl.mono ((gl i).trans ge.le),tl,hp,h.pos,
   by unfold Slot.a;rw [gi];exact h.left,
   by unfold Slot.b;rw [gi];exact h.right⟩
 let d:=p.log*(t.mu/t.b)
 let c:=t.ell*p.log/t.b
 have ml:=(z.log29 hp).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have mt:=tl.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have me:=z.G.mod_one.of_between t.ell_pos.le t.ell_lt.le
 have md:z.G.Mod d:=by
  unfold d;rw [div_eq_mul_inv];exact ml.mul (mt.zn7.mul mt.zn2)
 have mc:z.G.Mod c:=by
  unfold c;rw [div_eq_mul_inv];exact (me.mul ml).mul mt.zn2
 have w:=zzY (hf:=by
    apply legal_fun
    intro J x hx
    have hg:Plot (λi=>g (x i)):=Slot.zn5 (legal_auto s.I J) (Lift.plot_map₂ (max (α:=ℝ)) (legal_auto a J) hx)
    exact (((b.qNZ J).app hg).app (legal_auto t J)).app (legal_auto p J))
  (ms.of_between ax.1.le ax.2.1) ms ax.2.1
  (λx=>b.angle (g x) t p) (b.amount*z.G.res d) (b.amount*z.G.res c)
  (λx y i j l=>by
    apply le_trans _ (b.qMQ (pair l) (gl j.le)
     ((gi x).trans (gi y).symm) (pair (j.le.trans l)))
    apply le_of_eq
    rw [gt i,gt (i.trans j.le),mul_assoc,mul_assoc b.amount,mul_assoc b.amount,← mul_sub]
    congr 1
    have mxy:=ms.of_between (sub_nonneg.mpr j.le)
     (by linarith only [i,l,ax.1]:y-x <= s.t)
    have mp:z.G.Mod ((t.t-(y-x))*p.log/t.b):=by
     rw [div_eq_mul_inv];exact ((mt.2.2.sub mxy).mul ml).mul mt.zn2
    rw [← Scale.res_mul md mxy,← Scale.res_mul mc (mxy.pow 2),
     <- Scale.res_sub (md.mul mxy) (mc.mul (mxy.pow 2)),
     <- Scale.res_mul mp (mxy.mul me)]
    congr 1
    unfold d c Slot.mu;ring)
 rw [ax.2.2,ge,mul_assoc,← Scale.res_mul md ms] at w
 rw [show s.t*p.log*(t.mu/t.b)=d*s.t by unfold d;ring]
 exact le_trans w (sub_le_self _ (sub_nonneg.mpr
  (Obj.Sub.leak_mono_left (z.knot_mono b.le ..) _)))
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s t p k} (h:z.Pairing s t p k)
include h
lemma qfj:b.amount*z.G.res (s.t*t.nu*p.log)<=b.angle s t p:=by
 have sl:=h.low
 have tl:=h.high
 have hp:=h.has
 let d:=p.num^k
 have pos:0<d:=by
   have i:=p.num_pos
   unfold d;(revert i;refine (askSt (adB1 (adB1 start p) k) _).use ?_;rintro ⟨⟨_,p⟩,k⟩ i);positivity
 let f (m:Slot):=s.trim (m.a/d) (m.b/d)
 have a:t.a/d=s.a:=(div_eq_iff pos.ne').mpr (h.left.trans (mul_comm ..))
 have c:t.b/d=s.b:=(div_eq_iff pos.ne').mpr (h.right.trans (mul_comm ..))
 have ft:f t=s:=by unfold f;rw [a,c,(Slot.Carve.refl s).zJ5]
 have wt (m):(f m).t=s.t:=s.trim_t ..
 have ends {m:Slot} (i:m.Carve t):(f m).a=m.a/d/\(f m).b=m.b/d:=by
   have l:=div_lt_div_of_pos_right m.lt pos
   exact Slot.Cell.trim
    ⟨a ▸ div_le_div_of_nonneg_right i.1 pos.le,l.le,c ▸ div_le_div_of_nonneg_right i.2.1 pos.le⟩ l
 have pair {m} (i:Slot.Carve m t):z.Pairing (f m) m p k:=by
   refine ⟨sl.mono (s.trim_le ..),tl.mono i.le,hp,h.pos,?_,?_⟩
   · rw [(ends i).1];exact (mul_div_cancel₀ _ pos.ne').symm
   · rw [(ends i).2];exact (mul_div_cancel₀ _ pos.ne').symm
 rw [show s.t*t.nu*p.log=s.t*p.log*t.nu by ring,Scale.res_mul (((z.t29 sl).mul (z.log29 hp)).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) ((z.nu29 tl).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)),← mul_assoc]
 conv_rhs=>rw [← ft]
 refine Slot.tighten (tl.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (λm=>b.angle (f m) m p) (mul_nonneg b.qfa (B35.nonneg (((z.t29 sl).mul (z.log29 hp)).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (mul_pos s.t_pos p.log_pos).le))
   ?_ ?_ (hf:=by
    apply legal_fun
    intro J x hx
    have hI:=Lift.plot_map Stamp.toBand hx
    have hm:Plot (λi=>f (x i)):=Slot.zod s
     (Lift.plot_map₂ (λl r:ℝ=>l/r) (Lift.plot_map Band.a hI) (legal_auto d J))
     (Lift.plot_map₂ (λl r:ℝ=>l/r) (Lift.plot_map Band.b hI) (legal_auto d J))
    exact (((b.qNZ J).app hm).app hx).app (legal_auto p J))
 · intro m l r i j
   have il:=j.left.zHq i
   have ir:=j.right.zHq i
   have g:(f m).qcU (f l) (f r):=by
    unfold Slot.qcU
    rw [wt,wt,wt,(ends i).1,(ends i).2,(ends il).1,(ends il).2,(ends ir).1,(ends ir).2,
     j.1,j.2.1,j.2.2.1]
    simp
   exact b.zCM (pair i).low hp z.valid_canon g
    (z.zpY (pair i) g.left.le j.left.le (pair il))
    (z.zpY (pair i) g.right.le j.right.le (pair ir))
 intro m i
 have v:=b.qT3 (pair i)
 have mm:=(i.mod tl.mod).zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have mu:z.G.Mod (m.mu/m.b):=by rw [div_eq_mul_inv];exact mm.zn7.mul mm.zn2
 rwa [wt,Scale.res_mul (((z.t29 sl).mul (z.log29 hp)).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) mu,← mul_assoc] at v
end Span
namespace Plates
variable (z:Plates true)
def glaze (U s t p):=(z.lo s t p).image (z.knot U s p .canon)
lemma qO3:Legal z.glaze:=by unfold glaze;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_lo z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (qPk z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))
lemma qFx {U V} (i:U<=V) (s t p) :
  z.glaze U s t p<=z.glaze V s t p :=
 Hom.image_mono _ (z.knot_mono i ..)
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s t p k} (h:z.Pairing s t p k)
include u h
lemma hi:(z.hi s t p).image (z.knot U t p .canon)=z.glaze U s t p:=by
 have l:=h.low
 have r:=h.high
 have hp:=h.has
 have w:=z.zNP.width
 rw [Plates.glaze,← u.qzD l hp w (AlmostLE.of_le (z.qzV l hp)),← u.qzD r hp w (AlmostLE.of_le (z.qzV r hp)),
  <- Hom.image_comp,← Hom.image_comp,z.lo_ey h w]
lemma quu :
  (z.glaze U s t p).dim=z.mass U*z.G.res (s.t*t.nu*p.log):=by
 rw [← Obj.Sub.leak_bot,Plates.glaze,Hom.leak_image,Hom.preimage_bot]
 refine u.qyS _ ?_ (λb=>b.qfj h)
 rw [Hom.ker,← Hom.leak_image,Obj.Sub.leak_bot,Hom.image_top,(z.lo_surj h).range,
  Obj.Sub.dim_top,z.dim_Lens_mass h]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
open DeskTheory
open Real
variable (z:Scenery)
variable {z} {I:Type} [Fintype I] {s:I->Stamp} {x:ℝ}
open scoped Classical
set_option maxRecDepth 3512 in
lemma Reach.breadth (r:z.Reach s x) :
  DeskTheory.breadth (Frost.profiles (K:=z.K) (z.qp7 s) z.n) ≤
   z.N*((z.n:ℝ)*z.N+1):=by
 apply (Frost.qkl (K:=z.K) (z.qp7 s) z.n (λi=>r.thickness i.1)).trans
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans r.card
set_option maxRecDepth 3512 in
lemma Reach.separate (r:z.Reach s x) :
  Separate (Frost.profiles (K:=z.K) (z.qp7 s) z.n):=by
 refine Frost.zw2 _ _ (λi j h => ?_)
 have a:=Band.subset_iff.mp (z.qAr (s:=s i.val) i.property).1
 have b:=Band.subset_iff.mp (z.qAr (s:=s j.val) j.property).1
 rcases r.apart (show i.1≠j.1 from λe=>h (Subtype.ext e)) with u|u
 · exact .inl (a.2.trans (u.trans b.1))
 · exact .inr (b.2.trans (u.trans a.1))
set_option maxRecDepth 8900 in
lemma Reach.total (r:z.Reach s x) :
   z.n*(x - z.N*(z.N*(2*z.trim))) ≤
    ell (Frost.profiles (K:=z.K) (z.qp7 s) z.n):=by
 apply le_trans _ (Frost.zGr ..)
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have l:(∑ _i:I,(z.N:ℝ)*(2*z.trim))<=z.N*(z.N*(2*z.trim)):=by
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
   have:=z.trim_nn
   exact mul_le_mul_of_nonneg_right r.card (by positivity)
 refine (sub_le_sub r.length l).trans ?_
 rw [← Finset.sum_sub_distrib,
   <- Fintype.sum_subtype_add_sum_subtype (λi=>z.fgRings (s i))]
 refine (add_le_add (show _<=_ from ?_) (show _<=(0:ℝ) from ?_)).trans_eq (add_zero _)
 · have m (i:{i // z.fgRings (s i)}) :
     (s i).t*(s i).ell - z.N*(2*z.trim)<=(z.qp7 s i).t*(z.qp7 s i).ell:=by
    have e:(z.qp7 s i).ell=(s i).ell - 2*z.trim:=z.qAq i.property
    rw [e,mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
     (r.thickness i) (mul_nonneg (by norm_num) z.trim_nn)) _
   exact Finset.sum_le_sum (λi _=>m i)
 · exact Finset.sum_nonpos (λi _=>sub_nonpos.mpr
    (mul_le_mul (r.thickness i) (le_of_not_gt (λh=>i.2 ⟨h⟩)) (s i).ell_pos.le (by positivity)))
end Scenery
end Casting
namespace Geo
open scoped Classical
open FW Housing
variable {p:Stage}
open Rise
namespace Step
variable (f:Step p)
abbrev Columns:=Fin f.r.C
abbrev Rows:=Fin f.r.R
abbrev Patch:=f.Strand×RID p
def tile (j:f.Patch):=f.r.assign j.1.1 j.2
variable (σ:Design p) (l:Layer p)
def sw:=f.s.total l*f.r.side
def qhs (j:f.Patch) (i) :=
 f.s.level l+f.s.total l*f.r.cx σ j.1.1 j.2 i
def qhu (j:f.Patch) (i) :=
 f.t.level l+f.s.total l*f.r.cz σ j.2 i
def qZg (x:Point p.e.d) (i):=(x i - f.s.level l)/f.s.total l
def qZi (y:Point p.e.d) (i):=(f.hop l - y i)/f.s.total l
def qZk (z:Point p.e.d) (i):=(z i - f.t.level l)/f.s.total l
set_option maxRecDepth 4096 in
lemma qZp (x y):f.qZg l x=f.qZi l y+f.qZk l (x+y):=by
 funext i
 simp only [qZg,qZi,qZk,Pi.add_apply,f.level_hop]
 ring
set_option maxRecDepth 4096 in
lemma span_eq:f.spark l=f.r.t*f.sw l:=by rw [spark,sw,Rise.span];ring
set_option maxRecDepth 4096 in
lemma row_eq:(1+f.r.t)*f.sw l=f.s.total l*f.r.row:=by
 rw [f.r.row_split,sw,Rise.span]
 ring
set_option maxRecDepth 4096 in
lemma base_eq (j):f.qhu σ l j=f.qhs σ l j+f.sparkCenter l (f.tile j):=by
 funext i
 simp only [qhu,qhs,f.level_hop,Pi.add_apply,sparkCenter,tile,f.r.cx_eq]
 ring
variable (b:Batch p)
def zHZ (i:f.Columns) (j:f.Patch) :=
 f.farm b f.s i.val j.1 1 (Inside f.r.side (f.r.cx σ j.1.1 j.2))
def zH0 (r:f.Rows) (i:f.Columns) (u:f.r.YID) :=
 Set.range (λd=>f.fuel b ((r,i),u,d))
def zH1 (r:f.Rows) (j:f.Patch) :=
 f.farm b f.t r.val j.1 f.r.h (Inside f.r.row (f.r.cz σ j.2))
abbrev lamp:Panel p.e p.stock where
 I:=f.Columns
 R:=f.Rows
 J:=f.Patch
 T:=f.r.YID
 tile:=f.tile
 X:=f.zHZ σ b
 Y:=f.zH0 b
 Z:=f.zH1 σ b
 z:=f.s.level b.1.1
 t:=f.r.t
 tag:=f.s.paint
 shift:=f.i.stripe
 active:=f.i.tag
 w:=λ _=>f.sw b.1.1
 c:=f.qhs σ b.1.1
 b:=f.sparkCenter b.1.1
 fx:=λj x => - f.r.xScore σ j.1.1 j.2 (f.qZg b.1.1 x)
 fy:=λu y=>f.r.yScore u (f.qZi b.1.1 y)
 fz:=λj z => - f.r.zScore σ j.1.1 j.2 (f.qZk b.1.1 z)
set_option maxRecDepth 4096 in
private lemma qvo {q c w a t:ℝ} (p:0<w)
  (h : |q - (c+w*a)| <= w*t/2) : |(q-c)/w-a| <= t/2:=by
 apply le_of_mul_le_mul_left _ p
 rw [← abs_of_pos p,← abs_mul,abs_of_pos p,mul_sub,mul_div_cancel₀ _ p.ne',sub_sub,
  <-mul_div_assoc]
 exact h
set_option maxRecDepth 4096 in
lemma qp3 {j:f.Patch} {x}
  (h:(((f.lamp σ b).rx j).core p.e.margin).Mem x) :
  Inside ((1-p.e.margin)*f.r.side) (f.r.cx σ j.1.1 j.2) (f.qZg b.1.1 x):=by
 intro i
 apply qvo (f.s.totalPos _)
 rw [mul_left_comm _ (1-p.e.margin)]
 exact h i
set_option maxRecDepth 4096 in
lemma qp6 {j:f.Patch} {z}
  (h:(((f.lamp σ b).rz j).core p.e.margin).Mem z) :
  Inside ((1-p.e.margin)*f.r.row) (f.r.cz σ j.2) (f.qZk b.1.1 z):=by
 intro i
 apply qvo (f.s.totalPos _)
 change |z i - f.qhu σ b.1.1 j i| <= _
 rw [base_eq,mul_left_comm _ (1-p.e.margin),← f.row_eq]
 exact h i
set_option maxRecDepth 4096 in
lemma qp5 {u:f.r.YID} {y}
  (h:(((f.lamp σ b).ry u).core p.e.margin).Mem y) (i) :
  |y i - f.sparkCenter b.1.1 u i| <= (1-p.e.margin)*f.spark b.1.1/2:=by
 rw [f.span_eq]
 exact h i
set_option maxRecDepth 4096 in
lemma qp4 {u:f.r.YID} {y}
  (h:(((f.lamp σ b).ry u).core p.e.margin).Mem y) :
  Inside ((1-p.e.margin)*f.r.span) (f.r.cy u) (f.qZi b.1.1 y):=by
 intro i
 apply qvo (f.s.totalPos _)
 rw [←sub_sub,sub_right_comm,abs_sub_comm,mul_left_comm _ (1-p.e.margin)]
 exact f.qp5 σ b h i
end Step
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
open FW Housing
variable {p:Stage}
open Rise
namespace Step
variable (f:Step p)
variable {σ:Design p} {b:Batch p}
 {i i':f.Columns} {r r':f.Rows} {j j':f.Patch} {u:f.r.YID}
 {x x' z z':Slot p} {y y':Label p}
set_option maxRecDepth 4096 in
lemma zH3 (h:x∈f.zHZ σ b i j):f.west σ b x:=by
 obtain ⟨o,s,d,a,k⟩:=h
 have e:f.pass x.node.tape=j.1.1:=congrArg Prod.fst a
 refine ⟨o,⟨s,d.trans_lt i.isLt⟩,j.2,?_⟩
 rw [e];exact k
set_option maxRecDepth 4096 in
lemma zH2 (h:z∈f.zH1 σ b r j):f.east σ b z:=by
 obtain ⟨o,s,d,-,k⟩:=h
 exact ⟨o,⟨s,d.trans_lt r.isLt⟩,f.r.keepZ_iff.mpr ⟨j.2,k⟩⟩
set_option maxRecDepth 4096 in
lemma zNE (h:f.west σ b x):∃ i j,x∈f.zHZ σ b i j:=by
 obtain ⟨o,⟨s,d⟩,j,k⟩:=h
 exact ⟨⟨_,d⟩,(f.strand x.node,j),o,s,rfl,rfl,k⟩
set_option maxRecDepth 4096 in
lemma interchange_x (h:x∈f.zHZ σ b i j) (h':x'∈f.zHZ σ b i j)
  (e:f.Passes σ b x y z):f.Passes σ b x' y z:=by
 obtain ⟨v,p,d,t⟩:=e.address
 exact ⟨f.zH3 h',e.right,
  h'.2.2.2.1.trans (h.2.2.2.1.symm.trans e.shared),
  v,p,h'.2.2.1.trans (h.2.2.1.symm.trans d),t⟩
set_option maxRecDepth 4096 in
lemma interchange_z (h:z∈f.zH1 σ b r j) (h':z'∈f.zH1 σ b r j)
  (e:f.Passes σ b x y z):f.Passes σ b x y z':=by
 obtain ⟨v,p,d,t⟩:=e.address
 exact ⟨e.left,f.zH2 h',
  e.shared.trans (h.2.2.2.1.trans h'.2.2.2.1.symm),
  v,p,d,h'.2.2.1.trans (h.2.2.1.symm.trans t)⟩
set_option maxRecDepth 4096 in
lemma interchange_y (h:y∈f.zH0 b r i u) (h':y'∈f.zH0 b r i u)
  (e:f.Passes σ b x y z):f.Passes σ b x y' z:=by
 obtain ⟨d,rfl⟩:=h
 obtain ⟨d',rfl⟩:=h'
 obtain ⟨v,p,vx,vz⟩:=e.address
 cases f.fuel_inj b p
 exact ⟨e.left,e.right,e.shared,_,rfl,vx,vz⟩
set_option maxRecDepth 4096 in
lemma qVn (hx:x∈f.zHZ σ b i j) (hy:y∈f.zH0 b r i u)
  (hz:z∈f.zH1 σ b r j):f.Passes σ b x y z:=by
 obtain ⟨d,rfl⟩:=hy
 exact ⟨f.zH3 hx,f.zH2 hz,hx.2.2.2.1.trans hz.2.2.2.1.symm,_,rfl,
  hx.2.2.1,hz.2.2.1⟩
set_option maxRecDepth 4096 in
lemma qpx (h:(f.lamp σ b).Touches (f.beam σ b) i j r i' u r' j') :
  i=i'∧r=r'∧j.1=j'.1:=by
 obtain ⟨x,hx,y,⟨d,rfl⟩,z,hz,e⟩:=h
 obtain ⟨v,p,vx,vz⟩:=e.address
 cases f.fuel_inj b p
 exact ⟨Fin.ext (hx.2.2.1.symm.trans vx),Fin.ext (vz.symm.trans hz.2.2.1),
  hx.2.2.2.1.symm.trans (e.shared.trans hz.2.2.2.1)⟩
set_option maxRecDepth 4096 in
lemma select
  (h:(f.lamp σ b).Touches (f.beam σ b) i j r i' u r' j')
  (a d)
  (ha:(((f.lamp σ b).rx j).core p.e.margin).Mem a)
  (hd:(((f.lamp σ b).ry u).core p.e.margin).Mem d)
  (hz:(((f.lamp σ b).rz j').core p.e.margin).Mem (a+d))
  (le:(f.lamp σ b).fx j a+(f.lamp σ b).fy u d<=(f.lamp σ b).fz j' (a+d)) :
  i=i'∧r=r'∧j=j'∧f.tile j=u:=by
 obtain ⟨e1,e2,st⟩:=f.qpx h
 refine ⟨e1,e2,?_⟩
 have z:Inside f.r.row (f.r.cz σ j'.2) (f.qZk b.1.1 (a+d)):=by
  intro m
  apply (f.qp6 σ b hz m).trans
  gcongr
  exact mul_le_of_le_one_left f.r.row_pos.le (sub_le_self _ (by rw [p.margin_rule];exact (pow_pos p.s_rule.1 _).le))
 dsimp only [lamp] at le
 rw [←st] at le
 obtain ⟨pair,tile⟩:=f.r.select (f.qp3 σ b ha) (f.qp4 σ b hd) z (f.qZp ..)
  (by linarith only [le])
 exact ⟨Prod.ext st pair,tile⟩
set_option maxRecDepth 4096 in
lemma score_add (σ b) (j:f.Patch) (a d) :
  (f.lamp σ b).fx j a+(f.lamp σ b).fy (f.tile j) d=(f.lamp σ b).fz j (a+d):=by
 dsimp only [lamp,tile]
 rw [f.qZp _ a d,f.r.xScore_add]
 abel
end Step
namespace Step
variable (f:Step p)
variable (σ:Design p) (b:Batch p)
set_option maxRecDepth 4096 in
lemma zHX (u:f.r.YID) :
   (Nat.card ((f.lamp σ b).Pairs u):ℝ)<=p.e.s^21000*f.r.C:=by
 let Pairs:={j:f.Patch // f.tile j=u}
 let addr (j:Pairs):=(j.val.1.2,f.r.tail j.val.1.1 j.val.2)
 have ij:Function.Injective addr:=by
   intro j k e
   obtain ⟨pass,rid⟩:=f.r.tail_inj (j.property.trans k.property.symm) (congrArg Prod.snd e)
   exact Subtype.ext (Prod.ext (Prod.ext pass (congrArg Prod.fst e)) rid)
 apply le_trans ((Nat.cast_le (α:=ℝ)).mpr (Nat.card_le_card_of_injective addr ij))
 rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin]
 rw [Nat.cast_mul]
 have hl:p.L<=1/p.e.s:=by
   simpa only [one_div,inv_inv] using one_div_le_one_div_of_le p.s_rule.1
    (by simpa only [pow_one] using p.s_rule_any 1 (by norm_num):p.e.s<=1/p.L)
 have hR:(f.r.I:ℝ)<=f.r.R*p.rows:=by
   have u:=f.r.R_rule.1
   rw [div_le_iff₀ (by norm_num:(0:ℝ)<2),div_le_iff₀ p.rowsR] at u
   linarith only [u]
 have hC:(f.r.R:ℝ)<=512*f.r.C:=by
   have u:=f.r.C_rule.1
   have t:=f.r.plus_t
   have b:(1+f.r.t)^8<=256:=by
    exact (pow_le_pow_left₀ t.le (by linarith only [f.r.t1]:1+f.r.t<=2) 8).trans (by norm_num)
   have h:=mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) f.r.C)
   rw [div_le_iff₀ (by norm_num:(0:ℝ)<2),div_le_iff₀ (pow_pos t _)] at u
   linarith only [h,u]
 have c:=hR.trans (mul_le_mul hC p.rowsS (Nat.cast_nonneg _) (by positivity))
 apply (mul_le_mul (p.half_le.trans hl)
   (f.r.card_tail.trans (mul_le_mul_of_nonneg_left c (Layer.manyPow p 80000)))
   (Nat.cast_nonneg _) (one_div_pos.mpr p.s_rule.1).le).trans
 have q:=mul_le_mul_of_nonneg_right (p.sPay (by norm_num:(512:ℝ)<=2^40) (by decide:21000+2<80000))
   (Nat.cast_nonneg (α:=ℝ) f.r.C)
 have pay {x y a s:ℝ} (hs:0<s) (e:512*x*a<=y*s^2*a) :
    1/s*(x*(512*a*(1/s)))<=y*a:=by
   field_simp
   linarith only [e]
 exact pay p.s_rule.1 (by rw [←pow_add];exact q)
set_option maxRecDepth 4096 in
lemma room (i:f.Columns) (j:f.Patch) :
  Up p.e.margin (p.stock.weight (f.zHZ σ b i j)) (f.lamp σ b).payload:=by
 have e:=(f.r.tile_retention (atlas f.s).fine σ j.1.1 j.2).up
 rw [zHZ]
 have fw:=f.qz2 b f.source ⟨i.val,i.isLt.trans_le f.r.C_fit⟩ j.1 1
  (Inside f.r.side (f.r.cx σ j.1.1 j.2))
 dsimp only at fw
 rw [fw]
 have pay:(f.lamp σ b).payload=f.r.side^p.e.d *
   (f.s.total b.1.1^p.e.d/f.s.level b.1.1^(p.e.d+8)):=by
  simp [Panel.payload,sw,mul_pow]
  ring
 rw [pay]
 have a:=f.s.totalPos b.1.1
 have d:=p.zPos.trans_le (f.s.level_ge b.1.1)
 exact (e.widen (by rw [p.margin_rule];exact pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide))).mul_right (by positivity)
set_option maxRecDepth 4096 in
private lemma zyK (r:Rise p):p.e.s<=r.side:=by
 have h:1/8<=r.side*p.K:=by
  have w:1/4<=r.h/(1+r.t):=(le_div_iff₀ r.plus_t).mpr (by linarith only [r.h_rule.1,r.t1])
  rw [r.side_K]
  exact (by norm_num:(1:ℝ)/8<=1/2*(1/4)).trans (mul_le_mul p.band_rule.1 w (by norm_num) (band_pos (p:=p)).le)
 have u:p.e.s^1<=1/(p.A:ℝ)^501:=p.sA (by decide) (by decide)
 rw [pow_one] at u
 apply u.trans
 rw [show (501:ℕ)=500+1 from rfl,pow_succ,←p.cast_K,div_le_iff₀ (mul_pos p.K_pos p.A_pos'),←mul_assoc]
 linarith only [mul_le_mul_of_nonneg_right h p.A_pos'.le,p.A_big]
set_option maxRecDepth 4096 in
private lemma zrw (s:Board p) {d w:ℝ} (h:p.e.s<=d) (hw:w<=1) :
  w/s.gridN<=p.e.margin*d:=by
 have n:(0:ℝ)<s.gridN:=Nat.cast_pos.mpr (atlas s).fine.pos
 have u:1/(s.gridN:ℝ)<=p.e.s^450:=by
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.s_rule.1 450)) (atlas s).fine
 apply ((div_le_div_of_nonneg_right hw n.le).trans u).trans
 rw [p.margin_rule]
 apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_pos p.s_rule.1 100).le)
 rw [←pow_succ]
 exact pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide)
set_option maxRecDepth 4096 in
lemma cover_x (i:f.Columns) (j:f.Patch) (q)
  (h:(((f.lamp σ b).rx j).core p.e.margin).Mem q) :
  ∃ x∈f.zHZ σ b i j,
   (p.stock.place x).tag=f.s.paint/\(p.stock.place x).box.Mem q :=
 f.qz1 b f.source ⟨i.val,i.isLt.trans_le f.r.C_fit⟩ j.1 (mul_one _).symm
  zero_lt_one (f.s.totalPos _) (zrw f.s (zyK f.r) le_rfl) (f.r.cx_bound σ _ _) (f.qp3 σ b h)
set_option maxRecDepth 4096 in
lemma cover_z (r:f.Rows) (j:f.Patch) (q)
  (h:(((f.lamp σ b).rz j).core p.e.margin).Mem q) :
  ∃ z∈f.zH1 σ b r j,
   (p.stock.place z).tag=f.s.paint+f.i.stripe/\(p.stock.place z).box.Mem q:=by
 rw [← f.paint]
 exact f.qz1 b f.target ⟨r.val,r.isLt.trans_le f.r.R_fit⟩ j.1
  ((f.total_h _).trans (mul_comm ..))
  f.r.h_pos (f.s.totalPos _) (zrw f.t ((zyK f.r).trans (by linarith only [f.r.row_split,f.r.span_pos])) f.r.h_rule.2) (f.r.cz_bound σ _) (f.qp6 σ b h)
set_option maxRecDepth 4096 in
lemma cover_y (r:f.Rows) (i:f.Columns) (u:f.r.YID) (q)
  (h:(((f.lamp σ b).ry u).core p.e.margin).Mem q) :
  ∃ y∈f.zH0 b r i u,(p.stock.brick y).active=f.i.tag ∧
   (p.stock.brick y).shift=f.i.stripe/\(p.stock.brick y).box.Mem q:=by
 obtain ⟨d,hd⟩:=f.spark_cover b.1.1 u (x:=q) (by
  intro m
  apply (f.qp5 σ b h m).trans
  gcongr
  exact mul_le_of_le_one_left (f.sparkPos _).le (sub_le_self _ (by rw [p.margin_rule];exact (pow_pos p.s_rule.1 _).le)))
 exact ⟨_,⟨d,rfl⟩,rfl,rfl,hd⟩
end Step
end Geo
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
namespace Guard
variable {v} {J:NSA.Obj.{0}} {tile:J->V.Sector} {f:v.Forest tile}
variable (g:Guard v f)
def warm (a):=a∈Set.range f.y/\g.charge a<=1/4
private lemma safe {d:ℕ} (le:d<=5) :
  (2:G.R)^d/1000<=1/4:=by
 apply (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) (by norm_num)).trans
 norm_num
lemma move {i:f.I} (lt:f.time i < iterCap) (cheap:g.charge (f.y i)<=1/1000)
    {a} (m:Move (· ∈ Set.range tile) (f.y i) 5 a) :
    g.warm a:=by
  have mem {d a} (w:Move (· ∈ Set.range tile) (f.y i) d a) (le:d<=5) :
      a∈Set.range f.y:=by
    obtain ⟨u,_,e⟩:=f.step i lt _ (w.mono le)
    exact ⟨u,e⟩
  suffices ∀ d a,Move (· ∈ Set.range tile) (f.y i) d a->d<=5 →
      g.charge a<=2^d/1000 from
    ⟨mem m le_rfl,(this _ _ m le_rfl).trans (safe le_rfl)⟩
  intro d a h le
  induction h with
  | read=>simpa using cheap
  | token ha =>
    obtain ⟨j,rfl⟩:=ha
    rw [g.root];positivity
  | inf l r x y | sup l r x y =>
    have k:=Nat.le_of_succ_le le
    have a:=mem (l.inf r) le
    have b:=mem (l.sup r) le
    have c:=g.compare (mem l k) (mem r k) a b
      (((x k).trans (safe k)).trans_lt (by norm_num))
      (((y k).trans (safe k)).trans_lt (by norm_num))
    rw [pow_succ]
    linarith only [c,x k,y k,g.nn a,g.nn b]
lemma zMY {a} (w:g.warm a):v.Tight a :=
 g.tight w.1 (w.2.trans_lt (by norm_num))
lemma zMR {a b} (x:g.warm a) (y:g.warm b) (m:g.warm (a⊓b))
  (j:g.warm (a⊔b)) :
  g.charge (a⊓b)+g.charge (a⊔b)<=g.charge a+g.charge b :=
 g.compare x.1 y.1 m.1 j.1 (x.2.trans_lt (by norm_num)) (y.2.trans_lt (by norm_num))
lemma mass_est :
   ∃ μ:f.I->G.R,Legal μ/\(∀ i,0<=μ i/\μ i<=1) ∧
     ∀ i,g.charge (f.y i)<=1/4->μ i=v.mass (f.y i):=by
 obtain ⟨c,r⟩:=g.leg.approxRes
 have mc i:=(r i).bounded (g.charge (f.y i)).mod
 have e i:G.res (c i)=g.charge (f.y i):=Scale.res_eq (r i)
 have cut:G.res (1/2)=1/2:=by
   rw [Scale.res_div G.mod_one (Grow.twoBound _) (not_not.mpr
     (Grow.of_nonneg_le zero_le_one (by norm_num))),Scale.res_one,Scale.res_ofNat]
 have m:G.Mod (1/2):=Grow.of_nonneg_le (by norm_num) (by norm_num)
 let x i:=if c i<1/2 then f.y i else v.south
 have t i:v.Tight (x i):=by
   unfold x;split
   · next h =>
      apply g.tight (Set.mem_range_self _)
      have u:=resLow (G:=G) (x:=c i) (mc i) m h.le
      rw [cut,e] at u;linarith
   · exact v.tight_south
 refine ⟨λi=>v.mass (x i), ?_,λ _=>⟨mass_nn .., mass_le ..⟩,λi h => ?_⟩
 · change Legal (λi=>(v.send _ (t i)).dim/O.dim)
   have lx:Legal x:=legal_fun λT _ a =>
     plot_ite (legal_truth.map (Lift.plot_map₂ (λx y:ℝ=>x<y)
      ((legal_ieval_const c).map a) (legal_auto (1/2:fixed ℝ) T))) (f.leg.map a) (legal_auto v.south T)
   exact legal_fun λT j a=>(Scale.legal_div_const O.dim).map
     ((Sub.legal_dim.map (legal_auto O T)).app ((v.legal_send.map (lx.map a)).app (plot_proof λi=>t (j i))))
 · dsimp only
   have lt:c i<1/2:=by
     by_contra! u
     have t:=resLow (G:=G) m (mc i) u
     rw [cut,e] at t;linarith only [t,h]
   rw [show x i=f.y i from ite_eq_left lt]
end Guard
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
abbrev z7:=QS 509999990
abbrev wave:=QS 509999960
abbrev b8:=QS 509999930
abbrev G1:=QS 5
def grain:=1/Q 509999970
abbrev bank:=Current.base
def G3:(ND ℕ):=(SlackN 700000001)*bank^2
lemma Fd :
  (G3:(ND ℝ))=(Slack 700000001)*(bank:(ND ℝ))^2:=by
 unfold G3;rw[UQ,hnatCast_pow,SlackN_cast]
abbrev Sheet:=HFin G3
lemma qcN:(hcard Sheet:(ND ℝ))=G3:=by
 unfold Sheet;rw[ZW]
lemma zxG:root.Mod G3:=by
 have b:=Slack_gap (show 700000000<700000001 by decide)
 have w:=(b.lt_of_mod (J6 _) (C8 _).le).le
 have l:root.Mod (Slack 700000001):=(M4 (C8 _).le w).trans root_cmp.2
 rw[Fd];exact l.mul (ddn root_cmp.2 _)
instance:root.Small Sheet:=W3 zxG
abbrev Reed:=(ProdObj Row Sheet)
lemma zoL:(hcard Reed:(ND ℝ))<=rowCap:=by
 rw [show hcard Reed=hcard Piece*hcard Depth*hcard Sheet by
  unfold Reed Row;(refine (ask (ad (ad (ad start chunks) height) G3) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩);simp]
 unfold rowCap;rw [UQ,UQ]
 rw [Piece_card,Depth_card,qcN]
 have b:=(Slack_gap (show 695000000<700000000 by decide)).shrink root_cmp.1
 exact(b.lt_of_mod ((chunksMod.mul heightMod).mul zxG) (C8 _).le).le
abbrev Sea(A):=Tape A Reed
abbrev Board(A) (V:C.Obj):=HFinset A->Sea A->V.Flag
scoped instance (priority:=5) (A:SB.{0}) [locTier.Small A]:root.Small A :=
 ⟨locTier.small_hFinite A,(locTier.small_mod A).mono (by
  have w:=(Q_Slack_gap 700000000).scale_le (C8 _)
  have j:=QS_strictMono.monotone (show 509999900<=509999999 by decide)
  exact le_trans j (((QS_cmp 509999999).1.expand
   ((M4 (Q_large _).1.le w).trans root_cmp.2))))⟩
section
variable{I:SB.{0}}[HFinite I][Nonempty I]
def ex(X Y:I->V.Flag) (r:G.R):=ravg (λi=>(X i).excess (Y i) r)
end
abbrev Small(T:TD) (m x:G.R):=T.Tiny (x/m).val
abbrev Mild(T:TD) (m x:G.R):=T.Mod (x/m).val
variable{A:SB.{0}}[locTier.Small A]
structure Surf (T:TD) (f:Menu A) (X:Board A V) (m:G.R):Prop where
 coarse:ledgerD<=G
 mass:ledgerD.Mod V.dim.val
 pos:0 < m
 size:ledgerD.Mod m.val
 big:¬ ledgerD.Tiny m.val
 legal:LD X
 bounded:∃ b:(ND ℝ),ledgerD.Mod b/\1<=b /\ ∀ S x,(X S x).Within (-b) b
 reads:∀ S x x',(∀ r i,i∈S->x r i=x' r i)->X S x=X S x'
 escape:∀ S,(Grow G1.v ((ex (X S) (X ∅) (1/1000000)/m).val^2) (((HFinset.card S:(ND ℝ))+1)^3))
 tail:∀ S i,i<=509999990->(QS i).Mod (HFinset.card S) →
  Small (QS i) m (ex (X S) (X ∅) (G.res (Q (i+2))/2))
 gate:∀ S g,g∈f->Pure g S->Small T m (cost (X S) (align g))
 perm:∀ S p,Small T m (d2 (X S) (λx=>X (himage p S) (align (sew p) x)))
def Smooth (T:TD) (X:Board A V) (m:G.R) :=
 ∀ a b c d,Rect a b c d->Small T m (gap (X a) (X b) (X c) (X d))
def eM (X:Board A V) (m:G.R) :=
 ∀ i:A, ¬ Small (QS 0) m (ex (X {i}) (X ∅) 1)
def HD (X:Board A V) :=
 ∀ x,(X ∅ x).Within (-grain) grain
end OAI.NumberTheory.RankCircuits.XTR.Reef
end
open OAI.NumberTheory.RankCircuits.NSA Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
variable{I:SB.{0}}[ZF I][Nonempty I]
lemma qOR:LD (λV:C.Obj => @ex G κ C V I _ _):=by unfold ex;exact λI_1=>A4 λJ r x a=>A4 λJ_1 r x_1 a=>A4 λJ_2 r_1 x_2 a=>A4 λJ_3 r_2 x_3 a=>B1 (B1 (B1 (B1 (B1 (legal_ravg J_3) (C4 I J_3)) (E5 λi => ‹ZF I›)) (E5 λi=>instHFiniteOfTestable)) (E5 λi => ‹Nonempty (UB I)›)) (A4 λJ_4 r_3 x_4 a=>B1 (B1 (B1 (B1 (Flag.legal_excess J_4) (B1 (T3 ‹AD x› J_4) (B1 (G4 r J_4) (B1 (G4 r_1 J_4) (B1 (G4 r_2 J_4) (B1 (G4 r_3 J_4) (XX J_4))))))) (B1 (B1 (T3 ‹AD x_1› J_4) (B1 (G4 r_1 J_4) (B1 (G4 r_2 J_4) (B1 (G4 r_3 J_4) (XX J_4))))) ‹AD x_4›)) (B1 (B1 (T3 ‹AD x_2› J_4) (B1 (G4 r_2 J_4) (B1 (G4 r_3 J_4) (XX J_4)))) ‹AD x_4›)) (B1 (T3 ‹AD x_3› J_4) (B1 (G4 r_3 J_4) (XX J_4))))
lemma KT (X Y:V.Flag):X.excess Y 0=e X Y:=by
 unfold Flag.excess e;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->max (x + -0 - y) 0^2+max (y + -0 - x) 0^2=(x - y)^2 from (by have q1:=CQ (@S7 G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (A9 (@C6 G 0));have q2:=CQ (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@S7 G κ C V X Y (stageOf X Y)) (A9 (@C6 G 0));have q3:=dem (@S7 G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y));have q4 := @id (∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @Eq (UB (ND ℝ)) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 0))) y) 0) 2) (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ y (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 0))) x) 0) 2)) ((x - y)^2) :) q0;exact C7 _ (Stage.eq (W9 q1 q2) q3) q4));intro;intros;rw[neg_zero];grind
variable{X Y Z:I->V.Flag}
@[simp] theorem ex_zero:ex X Y 0=d2 X Y:=by simp[ex,d2,KT]
lemma D5 (lx:LD X) (ly:LD Y) (r:G.R) :
  LD (λi=>(X i).excess (Y i) r) :=
 T4 λQ _ hi=>(((Flag.legal_excess.map (C4 V Q)).app
  (lx.map hi)).app (ly.map hi)).app (C4 r Q)
end OAI.NumberTheory.RankCircuits.XTR.Reef
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD,NSA.Testable-> ZF
section
open OAI.NumberTheory.RankCircuits.NSA Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
variable{I:SB.{0}}[ZF I][Nonempty I]{X Y Z:I->V.Flag}
lemma YF (r:G.R) (lx:LD X:=by exact J1 _) (ly:LD Y:=by exact J1 _) :
    0<=ex X Y r:=by unfold ex;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (D5 lx ly r)) True.intro ?_;intro;exact Flag.excess_nonneg ..
lemma excess_down {r s:G.R} (h:s<=r) (X Y:V.Flag) :
  X.excess Y r<=X.excess Y s:=by
 unfold Flag.excess;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->max (x + -Scale.R.val r - y) 0^2+max (y + -Scale.R.val r - x) 0^2 <= max (x + -Scale.R.val s - y) 0^2+max (y + -Scale.R.val s - x) 0^2 from (by have q1:=CQ (@S7 G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (A9 (@C6 G r));have q2:=CQ (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@S7 G κ C V X Y (stageOf X Y)) (A9 (@C6 G r));have q3:=CQ (@S7 G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (A9 (@C6 G s));have q4:=CQ (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@S7 G κ C V X Y (stageOf X Y)) (A9 (@C6 G s));have q5:=Stage.le (W9 q1 q2) (W9 q3 q4);exact C7 _ q5 q0));intro x y _ _
 apply CZ
 all_goals apply pow_le_pow_left₀ (AU ..) (max_le_max (by
  have e:s.val<=r.val:=h
  linarith only[e]) AY)
lemma FT {r s:G.R} (h:s<=r)
 (lx:LD X:=by exact J1 _) (ly:LD Y:=by exact J1 _) :
 ex X Y r<=ex X Y s:=by unfold ex;refine Sums.pointwise _ _ false (Sums.self _ _ (D5 lx ly r)) (Sums.self _ _ (D5 lx ly s)) True.intro ?_;intro;exact excess_down h ..
lemma Dd (X Y Z:I->V.Flag) (a b:G.R)
   (lx:LD X:=by exact J1 _) (ly:LD Y:=by exact J1 _) (lz:LD Z:=by exact J1 _) :
   ex X Z (a+b)<=2*ex X Y a+2*ex Y Z b:=by
 unfold ex;refine Sums.pointwise _ _ false (Sums.self _ _ (D5 lx lz (a+b))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (D5 lx ly a))) (Sums.mul_left _ _ (Sums.self _ _ (D5 ly lz b)))) True.intro ?_;intro i
 unfold Flag.excess
 rw [MV,MV,add_add_add_comm,neg_add_rev]
 have sq {x y z:G.R} (n:0<=x) (h:x<=y+z):x^2<=2*y^2+2*z^2:=by
   linarith only [pow_le_pow_left₀ n h 2,KU (y-z)]
 apply CZ
 · rw [GV (-b)]
   exact sq (Arena.Pt.tail_nonneg ..) (Arena.Pt.tail_triangle ..)
 · rw [GV (2*_)]
   exact sq (Arena.Pt.tail_nonneg ..) (Arena.Pt.tail_triangle ..)
lemma qyN (X Y:I->V.Flag) (r:G.R)
  (lx:LD X:=by exact J1 _) (ly:LD Y:=by exact J1 _) :
  d2 X Y<=2*ex X Y r+2*r^2*V.dim:=by
 unfold d2 ex;refine Sums.pointwise _ _ false (Sums.self _ _ (legE lx ly)) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (D5 lx ly r))) (Display.probability _ _ _ rfl)) True.intro ?_;intro i
 unfold e Flag.excess;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->(x - y)^2<=2*(max (x + -Scale.R.val r - y) 0^2+max (y + -Scale.R.val r - x) 0^2)+2*Scale.R.val r^2*1 from (by have q1 := @S7 G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=CQ q1 q2 (A9 (@C6 G r));have q4:=CQ q2 q1 (A9 (@C6 G r));have q6:=KX (W9 q3 q4) (@C6 G 2);have q7 := @Stage.dim G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q8:=Stage.Scalar.mul (@C6 G 2) (Stage.Scalar.pow (@C6 G r) 2);have q9:=Stage.le (dem q1 q2) (W9 q6 (KX q7 q8));have q10 := @id (∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (UB (ND ℝ)) _ ((x - y)^2) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 2) (max (x + -Scale.R.val r - y) 0^2+max (y + -Scale.R.val r - x) 0^2)) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 2) (Scale.R.val r^2)) 1)) :) q0;exact C7 _ q9 q10))
 intros x y _ _
 have f (x y:(ND ℝ)) (l:y<=x) :
   (x-y)^2<=2*(max (x + -r.val - y) 0)^2+2*r.val^2:=by
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr l)
   (show x-y <= max (x + -r.val - y) 0+r.val by grind) 2,
   KU (max (x + -r.val - y) 0 - r.val)]
 rcases le_total x y with l|l
 · linarith only [f y x l,KU (max (x + -r.val - y) 0)]
 ·linarith only[f x y l,KU (max (y + -r.val - x) 0)]
end OAI.NumberTheory.RankCircuits.XTR.Reef
end
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
namespace Wire
open scoped Classical
variable{A B K:Type}(s:K×A ↪ B)
def packet(k:K) (x:B->Bool):A->Bool:=λi=>x (s (k,i))
def load (x:K->A->Bool) (y:B->Bool):B->Bool :=
 Function.extend s (λp=>x p.1 p.2) y
@[simp] theorem qSZ (x y k i):load s x y (s (k,i))=x k i :=
 s.injective.extend_apply _ _ _
lemma UU {j} (h:j∉Set.range s) (x y):load s x y j=y j :=
 Function.extend_apply' _ _ _ h
def run (c:Finset K) (g:Equiv.Perm (A->Bool)) (x:B->Bool) :=
 load s (λk=>if k∈c then g (packet s k x) else packet s k x) x
@[simp] theorem yV (c g x k) :
  packet s k (run s c g x)=if k∈c then g (packet s k x) else packet s k x :=
 by funext;simp[packet,run]
lemma zsC (c g x):run s c g.symm (run s c g x)=x:=by
 funext j;by_cases h:j∈Set.range s
 · obtain ⟨⟨k,i⟩,rfl⟩:=h
   change packet s k (run s c g.symm (run s c g x)) i=packet s k x i
   rw [yV,yV]
   split <;> simp
 ·simp[run,UU _ h]
def push (c:Finset K) (g:Equiv.Perm (A->Bool)):Equiv.Perm (B->Bool) :=
 ⟨run s c g,run s c g.symm,zsC s c g,zsC s c g.symm⟩
def move (p:Equiv.Perm A):Equiv.Perm B :=
 Equiv.Perm.extendDomain (Equiv.prodCongr (Equiv.refl K) p) (Equiv.ofInjective _ s.injective)
@[simp] theorem qXY (p k i):move s p (s (k,i))=s (k,p i) :=
 Equiv.Perm.extendDomain_apply_image (Equiv.prodCongr (Equiv.refl K) p)
  (Equiv.ofInjective _ s.injective) (k,i)
lemma qXW (p) {j} (h:j∉Set.range s):move s p j=j :=
 Equiv.Perm.extendDomain_apply_not_subtype _ _ h
variable{R I:Type}(e:R×K ≃ I)
def read (x:R->B->Bool):I->A->Bool :=
 λi=>packet s (e.symm i).2 (x (e.symm i).1)
def write (x:I->A->Bool) (y:R->B->Bool) :=
 λr=>load s (λk=>x (e (r,k))) (y r)
@[simp] theorem znC (x y):read s e (write s e x y)=x:=by
 funext i j;simp[read,write,packet]
lemma balanced:Std.Balanced (read s e):=by
 let D:={j // j∉Set.range s}
 refine ⟨R->D->Bool,⟨λx=>(read s e x,λr j=>x r j),
   λz=>write s e z.1 (λr j=>if h:j∉Set.range s then z.2 r ⟨j,h⟩ else false),?_,?_⟩,
   λ _=>rfl⟩
 · intro x;funext r j;by_cases h:j∈Set.range s
   · obtain ⟨⟨k,i⟩,rfl⟩:=h;simp [write,read,packet]
   · simp only [write,UU _ h,dite_eq_left h]
 · intro z;refine Prod.ext (by simp) ?_
   funext r j;simp only [write,UU _ j.prop,dite_eq_left j.prop]
   rfl
end OAI.NumberTheory.RankCircuits.XTR.Reef.Wire
section
open OAI.NumberTheory.RankCircuits.NSA Pin21 OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.Tropic OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
lemma Small.reduce {T:TD} {m x y:G.R} (h:Small T m y) (n:0<=x) (l:x<=y) :
  Small T m x:=by
 refine (ddf ?_).trans_much h
 rw [E3,E3,abs_div,abs_div,dd4
  (show 0<=x.val from n),dd4 (show 0<=y.val from n.trans l)]
 exact LY (show x.val<=y.val from l) (deM _)
lemma Small.plus {T:TD} {m x y:G.R} (h:Small T m x) (k:Small T m y) :
  Small T m (x+y):=by
 unfold Small;rw[add_div,dbX];exact Much.add h k
structure Fish (V:C.Obj) (I:SB.{0}) (_:G.R) where
 cut:I->V.Sub
 legal:LD cut
namespace Fish
variable{I:SB.{0}}[ZF I][Nonempty I]{m:G.R}
end Fish
end Reef
end XTR
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}{m:Mill z}
section
variable{X Y Z:m.C.Obj}{I:SB.{0}}[z.G.Small I]{A:I->m.C.Obj}
lemma charge_nonneg(U:X.Sub):0<=charge m U:=m.ht_isWeight.nonneg _
lemma qm3 (U V:X.Sub):
  charge m U<=charge m V+m.lip*U.travel V:=by
 rw [←HX.Obj.Sub.travel_zone]
 exact m.ht_change ..
lemma qni (U V:X.Sub):
  charge m (U⊓V)+charge m (U⊔V)<=charge m U+charge m V :=
 m.ht_isWeight.submod ..
lemma Rw (U:X.Sub) (V:Y.Sub):
  charge m (U.prod V)=charge m U+charge m V :=
 m.ht_isWeight.prod U.zone V.zone
lemma Va (U:∀ i,(A i).Sub) (hA:LD A:=by exact J1 _) (hU:LD U:=by exact J1 _):
   charge m (HX.Obj.Sub.pi U)=Scale.sum (λi=>charge m (U i)):=by
 rw [charge,HX.Obj.Sub.zone_pi]
 · exact m.ht_isWeight.pi (λi=>(U i).zone)
    (T4 λQ x hx=>HX.Obj.legal_wire.map (hA.map hx))
    (T4 λQ x hx=>(HX.Obj.Sub.legal_zone.map (hA.map hx)).app (hU.map hx))
 all_goals assumption
lemma Pw (U:X.Sub) (I:SB.{0}) [z.G.Small I]:
  charge m (U.pow I)=z.G.res (hcard I)*charge m U:=by
 rw[HX.Obj.Sub.pow,Va (λ _=>U),dbg]
lemma qas.prod (h:qas X) (k:qas Y):qas ((HX.Obj.prod X Y)) :=
 ⟨m.ht_isWeight.prod_zero h.1 k.1,m.ht_isWeight.prod_zero h.2 k.2⟩
lemma qas.pi (h:∀ i,qas (A i)) (hA:LD A:=by exact J1 _):qas ((HX.Obj.pi (λi=>A i))):=by
 rw [qas,HX.Obj.pi_num hA,HX.Obj.pi_den]
 have hw:LD (λi=>(A i).wire) :=
  T4 λQ x hx=>HX.Obj.legal_wire.map (hA.map hx)
 have hn:LD (λi=>(A i).num) :=
  T4 λQ x hx=>HX.Obj.legal_num.map (hA.map hx)
 have hd:LD (λi=>(A i).den) :=
  T4 λQ x hx=>HX.Obj.legal_den.map (hA.map hx)
 exact⟨m.ht_isWeight.pi_zero (λi=>(h i).1) hw hn,m.ht_isWeight.pi_zero (λi=>(h i).2) hw hd⟩
lemma qas.pow (h:qas X) (I:SB.{0}) [z.G.Small I]:qas (X.pow I) :=
 qas.pi (λ _=>h)
lemma qas.zS(h:qas X):charge m (⊥ : X.Sub)=0:=h.2
lemma qas.GM(h:qas X):charge m (⊤ : X.Sub)=0:=h.1
private lemma qFM
  {u:z.sig.Arr X.wire Y.wire} (h:Descends X Y u) (U:X.Sub) (V:Y.Sub):
  charge m (U⊓h.hom.preimage V)+charge m (h.hom.image U⊔V) ≤
   charge m U+charge m V:=by
 unfold charge
 rw [HX.Obj.Sub.zone_inf,HX.Obj.Sub.zone_sup,h.zone_image,h.zone_preimage]
 have e:U.zone⊓X.num.whereIn u V.zone=U.zone.whereIn u V.zone:=by
  apply HX.Zone.ext;intro x
  simp
  exact λhx _=>U.hi hx
 rw [sup_assoc,sup_eq_right.mpr V.lo,e]
 exact m.ht_isWeight.grade_whereIn ..
variable{f:(WD X Y)}
lemma charge_spell (p:Spell f) (U:X.Sub) (V:Y.Sub):
  charge m (U⊓f.preimage V)+charge m (f.image U⊔V)<=charge m U+charge m V:=by
 simpa only[p.hom] using qFM p.desc U V
lemma Ow (U:((HX.Obj.prod X Y)).Sub):
  charge m ((Hom.fst X Y).image U)<=charge m U:=by
 have h:=Zone.image_mono (Knobs.fst X.wire Y.wire) U.lo
 have k:X.den<=U.zone.image (Knobs.fst ..) :=
  le_trans (Zone.prod_image_fst X.den Y.den).symm.le h
 rw [Hom.fst,charge,ddd,sup_eq_left.mpr k]
 exact m.ht_isWeight.image_le ..
lemma Clean.splice (h:Clean f) (U:X.Sub) (V:Y.Sub):
  charge m (U⊓f.preimage V)+charge m (f.image U⊔V)<=charge m U+charge m V:=by
 let G:=f.graph⊓(Hom.fst X Y).preimage U
 let H:=G⊓(Hom.snd X Y).preimage V
 have e:(Hom.snd X Y).image G=f.image U:=by
  apply HX.Obj.Sub.ext;intro el
  simp [G,W6,HX.Obj.El.exists_pair,deH]
 have d:(Hom.fst X Y).image H=U⊓f.preimage V:=by
  apply HX.Obj.Sub.ext;intro el;simp [H,G,W6,HX.Obj.El.exists_pair,deH]
 rw [←d, <-e]
 have s:=charge_spell (Spell.fst X Y) f.graph U
 rw [show charge m f.graph=0 from h,zero_add] at s
 exact (CZ (Ow H) AY).trans
  ((charge_spell (Spell.snd X Y) G V).trans
   (CZ ((YZ (charge_nonneg _)).trans s) AY))
lemma Clean.UL (h:Clean f):charge m (⊤ : X.Sub)=0:=by
 have e:(Hom.fst X Y).image f.graph = ⊤ := by
  apply HX.Obj.Sub.ext;intro el;simp [W6,HX.Obj.El.exists_pair]
 rw [←e]
 exact UJ ((Ow _).trans_eq h) (charge_nonneg _)
lemma Clean.TL (h:Clean f):charge m (⊥ : Y.Sub)=0:=by
 have s:=charge_spell (Spell.fst X Y) f.graph ⊥
 have e:f.graph⊓(Hom.fst X Y).preimage ⊥ = (⊥ : X.Sub).prod ⊥ := by
  apply HX.Obj.Sub.ext;intro el;simp;rw [and_comm];exact and_congr_right λhx=>by rw [hx,dc8,eq_comm]
 rw [e,Rw,show charge m f.graph=0 from h,sup_bot_eq] at s
 exact UJ (by linarith[charge_nonneg ((Hom.fst X Y).image f.graph)]) (charge_nonneg _)
lemma Clean.AS (h:Clean f) (U:X.Sub):
  charge m (f.image U)<=charge m U:=by
 have s:=h.splice U ⊥
 rw [sup_bot_eq,h.TL,add_zero] at s
 exact(JU (charge_nonneg _)).trans s
lemma Clean.BS (h:Clean f) (V:Y.Sub):
  charge m (f.preimage V)<=charge m V:=by
 have s:=h.splice ⊤ V
 rw [top_inf_eq,h.UL,zero_add] at s
 exact(YZ (charge_nonneg _)).trans s
lemma Clean.spell (p:Spell f) (x:qas X) (y:qas Y):Clean f:=by
 have g:((Hom.id X).pair f).image ⊤ = f.graph:=by
  apply HX.Obj.Sub.ext;intro a;rw [W6,Hom.mem_graph];simp only [HX.Obj.Sub.mem_top,true_and,Hom.pair_apply,ddH]
  constructor
  · rintro ⟨_,rfl⟩;simp
  · intro h
    exact ⟨a.fst,by simp [h]⟩
 have s:=charge_spell ((Spell.id X).pair p) ⊤ ⊥
 rw [x.GM,(x.prod y).zS,zero_add,sup_bot_eq,g] at s
 exact UJ ((JU (charge_nonneg _)).trans s) (charge_nonneg f.graph)
lemma Clean.zero (x:qas X) (y:qas Y):Clean (0:(WD X Y)) :=
 .spell (.zero ..) x y
lemma Clean.id(x:qas X):Clean (Hom.id X) := .spell (.id _) x x
def Washed(U:X.Sub):=charge m U=0
lemma Clean.RL(h:Clean f):Washed f.graph:=h
namespace Washed
variable{U:X.Sub}{V:Y.Sub}
lemma image (hu:Washed U) (h:Clean f):Washed (f.image U) :=
 UJ ((h.AS U).trans_eq hu) (charge_nonneg _)
lemma preimage (hv:Washed V) (h:Clean f):Washed (f.preimage V) :=
 UJ ((h.BS V).trans_eq hv) (charge_nonneg _)
lemma zMl (hu:Washed U) (p:Spell f) (y:qas Y):Washed (f.image U):=by
 have s:=charge_spell p U ⊥
 rw [sup_bot_eq,y.zS,hu,add_zero] at s
 exact UJ ((JU (charge_nonneg _)).trans s) (charge_nonneg _)
lemma ML (hv:Washed V) (p:Spell f) (x:qas X):Washed (f.preimage V):=by
 have s:=charge_spell p ⊤ V
 rw [top_inf_eq,x.GM,hv,add_zero] at s
 exact UJ ((YZ (charge_nonneg _)).trans s) (charge_nonneg _)
lemma prod (hu:Washed U) (hv:Washed V):Washed (U.prod V) :=
 m.ht_isWeight.prod_zero hu hv
lemma inf {T:X.Sub} (hu:Washed U) (ht:Washed T):Washed (U⊓T) :=
 m.ht_isWeight.inf_zero hu ht
lemma sup {T:X.Sub} (hu:Washed U) (ht:Washed T):Washed (U⊔T) :=
 m.ht_isWeight.sup_zero hu ht
lemma pi {T:∀ i,(A i).Sub} (h:∀ i,Washed (T i))
  (hA:LD A:=by exact J1 _) (hT:LD T:=by exact J1 _):Washed (HX.Obj.Sub.pi T):=by
 rw [Washed,Va T]
 unfold Washed at h
 simp[h,dbg]
end Washed
end
variable{X Y Z W:m.C.Obj}{I:SB.{0}}[z.G.Small I]{A B:I->m.C.Obj}
namespace Clean
variable{f:(WD X Y)}
lemma pair {g:(WD X Z)} (hf:Clean f) (hg:Clean g)
  (hx:qas X) (hy:qas Y) (hz:qas Z):
  Clean (f.pair g):=by
 let a:=Spell.fst X ((HX.Obj.prod Y Z))
 let b:=Spell.snd X ((HX.Obj.prod Y Z))
 have x:=hx.prod (hy.prod hz)
 have h:=hf.RL.ML (a.pair ((Spell.fst Y Z).comp b)) x
 have k:=hg.RL.ML (a.pair ((Spell.snd Y Z).comp b)) x
 change Washed (f.pair g).graph
 convert h.inf k using 1
 apply HX.Obj.Sub.ext;intro el;simp[HX.Obj.El.ext_iff]
lemma comp {g:(WD Y Z)} (hg:Clean g) (hf:Clean f)
  (hx:qas X) (hz:qas Z):Clean (g.comp f):=by
 have hy:qas Y:=⟨hg.UL,hf.TL⟩
 let p:=Spell.fst X ((HX.Obj.prod Y Z))
 let q:=Spell.snd X ((HX.Obj.prod Y Z))
 let r:=(Spell.fst Y Z).comp q
 let s:=(Spell.snd Y Z).comp q
 have x:=hx.prod (hy.prod hz)
 have t:=((hf.RL.ML (p.pair r) x).inf
  (hg.RL.ML q x)).zMl (p.pair s) (hx.prod hz)
 change Washed (g.comp f).graph
 convert t using 1
 apply HX.Obj.Sub.ext;intro el
 simp[W6,HX.Obj.El.exists_pair,HX.Obj.El.ext_iff,deH]
lemma pi {g:∀ i,(WD X (A i))} (h:∀ i,Clean (g i))
  (hx:qas X) (ha:∀ i,qas (A i))
  (hA:LD A:=by exact J1 _) (hg:LD g:=by exact J1 _):
  Clean (Hom.pi g):=by
 let p:=Spell.fst X ((HX.Obj.pi (λi=>A i)))
 let q:=Spell.snd X ((HX.Obj.pi (λi=>A i)))
 have hl:LD (λi=>HX.Obj.prod X (A i)):=by
  refine T4 λT j hj => ?_
  exact ((HX.Obj.legal_prod T).app (C4 X T)).app (hA.map hj)
 have hw:LD (λi=>(g i).graph):=by
  refine T4 λT j hj => ?_
  exact (((Hom.legal_graph T).app (C4 X T)).app (hA.map hj)).app (hg.map hj)
 have k:=(Washed.pi (λi=>(h i).RL) hl hw).ML
  (Spell.pi (λi=>p.pair ((Spell.eval A i).comp q)) hl (by
   refine T4 λT j hj => ?_
   have ar:=E5 (λ _:T => ‹z.G.Small I›)
   have ha:=hA.map hj
   have ev:=((((Hom.legal_eval T).app (C4 I T)).app ar).app (hA T)).app hj
   have sv:=((((Spell.legal_eval T).app (C4 I T)).app ar).app (hA T)).app hj
   have a:=C4 (HX.Obj.prod X (HX.Obj.pi A)) T
   have b:=C4 (HX.Obj.pi A) T
   have qh:=C4 (Hom.snd X (HX.Obj.pi A)) T
   have t:=(((((Hom.legal_comp T).app a).app b).app ha).app ev).app qh
   have c:=(((((((Spell.legal_comp T).app a).app b).app ha).app qh).app ev).app sv).app (C4 q T)
   exact (((((((Spell.legal_pair T).app a).app (C4 X T)).app ha).app (C4 (Hom.fst X (HX.Obj.pi A)) T)).app t).app (C4 p T)).app c))
  (hx.prod (qas.pi ha))
 change Washed (Hom.pi g).graph
 convert k using 1
 apply HX.Obj.Sub.ext;intro el
 have ee:∀ u v:(HX.Obj.pi A).El ⊤, u=v ↔ ∀ i,u.eval i=v.eval i :=
  λu v=>⟨λh i=>by rw [h],λh=>HX.Obj.El.pi_ext h⟩
 rw [Hom.mem_graph,ee,G5,HX.Obj.Sub.mem_pi hl hw]
 apply forall_congr'
 intro i
 rw [Hom.eval_pi hA hg,Hom.mem_graph]
 have hpair:LD (λi=>(Hom.fst X (HX.Obj.pi A)).pair
   ((Hom.eval A i).comp (Hom.snd X (HX.Obj.pi A)))):=by
  refine T4 λT j hj => ?_
  have ar:=E5 (λ _:T => ‹z.G.Small I›)
  have ha:=hA.map hj
  have ev:=((((Hom.legal_eval T).app (C4 I T)).app ar).app (hA T)).app hj
  have a:=C4 (HX.Obj.prod X (HX.Obj.pi A)) T
  have b:=C4 (HX.Obj.pi A) T
  have qh:=C4 (Hom.snd X (HX.Obj.pi A)) T
  have t:=(((((Hom.legal_comp T).app a).app b).app ha).app ev).app qh
  exact (((((Hom.legal_pair T).app a).app (C4 X T)).app ha).app (C4 (Hom.fst X (HX.Obj.pi A)) T)).app t
 rw [Hom.eval_pi hl hpair]
 simp
lemma block {g:∀ i,(WD (A i) (B i))} (h:∀ i,Clean (g i))
  (ha:∀ i,qas (A i)) (hb:∀ i,qas (B i))
  (hA:LD A:=by exact J1 _) (hB:LD B:=by exact J1 _)
  (hg:LD g:=by exact J1 _):
  Clean (Hom.block g) :=
 have x:=qas.pi ha
 pi (λi=>(h i).comp (.spell (.eval A i) x (ha i)) x (hb i)) x hb hB (by
  refine T4 λT j hj => ?_
  have b:=((((Hom.legal_eval T).app (C4 I T)).app (E5 (λ _=>‹z.G.Small I›))).app (hA T)).app hj
  exact(((((Hom.legal_comp T).app (C4 _ T)).app (hA.map hj)).app (hB.map hj)).app (hg.map hj)).app b)
lemma pow (hf:Clean f) (hx:qas X) (hy:qas Y) (I:SB.{0}) [z.G.Small I]:
  Clean (f.pow I) :=
 block (λ _=>hf) (λ _=>hx) (λ _=>hy)
lemma add {g:(WD X Y)} (hf:Clean f) (hg:Clean g)
  (hx:qas X) (hy:qas Y):
  Clean (f+g) :=
 have hp:Clean (Hom.plus Y) :=
  spell (Spell.ofDesc ((Descends.fst Y Y).add (Descends.snd Y Y))) (hy.prod hy) hy
 hp.comp (hf.pair hg hx hy hy) hx hy
lemma neg (hf:Clean f) (hx:qas X) (hy:qas Y):
  Clean (-f):=by
 have t:=hf.comp (Clean.spell (Spell.id X).neg hx hx) hx hy
 rwa[show f.comp (-(Hom.id X)) = -f by apply HX.Hom.ext;intro z;simp] at t
lemma sub {g:(WD X Y)} (hf:Clean f) (hg:Clean g)
  (hx:qas X) (hy:qas Y):
  Clean (f-g):=by
 rw [dcT]
 exact hf.add (hg.neg hx hy) hx hy
lemma qm7 (h:Clean f) (hf:f.Injective) (U:X.Sub):
  charge m (f.image U)=charge m U :=
 UJ (h.AS U) (by
  have s:=h.BS (f.image U)
  rwa[hf.preimage_image] at s)
lemma qnd (h:Clean f) (hf:f.Surjective) (V:Y.Sub):
  charge m (f.preimage V)=charge m V :=
 UJ (h.BS V) (by
  have s:=h.AS (f.preimage V)
  rwa[hf.image_preimage] at s)
lemma bare_src (h:Clean f) (hf:f.Injective):qas X:=by
 have s:=h.qm7 hf ⊥
 rw [Hom.image_bot,h.TL] at s
 exact⟨h.UL,s.symm⟩
lemma qhj (h:Clean f) (hf:f.Surjective):qas Y:=by
 have s:=h.qnd hf ⊤
 rw [Hom.preimage_top,h.UL] at s
 exact⟨s.symm,h.TL⟩
lemma symm {e:(HX.Obj.Iso X Y)} (h:Clean e.hom):Clean e.symm.hom:=by
 have k:=h.RL.ML ((Spell.snd Y X).pair (Spell.fst Y X))
  ((h.qhj e.surjective).prod (h.bare_src e.injective))
 change Washed e.symm.hom.graph
 convert k using 1
 apply HX.Obj.Sub.ext;intro el;simp
 rw [←e.apply_inj,e.apply_symm_apply]
 exact eq_comm
end EllipticRank.Flux.Clean
end
namespace RankCircuits.HX
open RankCircuits.NSA Pin21 RankCircuits.Growth NSA Obj
variable{G:TD}{κ:Sig G}{C:HX G κ}{s:Obs G}{X Y Z:C.Obj}{I J:SB.{0}}[G.Small I][G.Small J]
namespace Dense.Runner
section
open Growth
variable{k d m n l:(ND ℕ)}{R:Runner X Y}
set_option maxHeartbeats 533000 in
def points (m:(ND ℕ)) (hm:G.Mod m) (hn:G.Mod n) (i:HFin n):G.Integer :=
 num (m+hval i) (by rw[G8];exact hm.add (mod_val i hn))
set_option maxHeartbeats 533000 in
lemma legal_points:LD (@points G):=by
 refine T4 λ _ n hn=>A4 λ _ i m hm=>A4 λ _ j p hp =>
  A4 λ _ k q hq=>A4 λT r x hx => ?_
 have n':=(((hn.reindex i).reindex j).reindex k).reindex r
 have m':=((hm.reindex j).reindex k).reindex r
 have v:AD (λa=>hval (x a)):=M1 _ _ _
  (X1 _ _ (X1 _ _ (C4 _ T) n') hx)
 exact((legal_num (G:=G) T).app (G2 (λx y:ℕ=>x+y) m' v)).app (E5 _)
private lemma CP (hm:G.Mod m) (hn:G.Mod n):LD (points m hm hn) :=
 λT=>((((legal_points T).app (C4 n T)).app (C4 m T)).app
  (E5 λ _=>hm)).app (E5 λ _=>hn)
set_option maxHeartbeats 533000 in
lemma Nk (hm:G.Mod m) (hn:G.Mod n):
  Function.Injective (points m hm hn):=by
 intro i j h
 have he:m+hval i=m+hval j:=hnatCast_inj.mp (HY Subtype.val h)
 (revert he;refine (ask (ad (ad (ad (ad start m) n) i) j) _).use ?_;rintro ⟨⟨⟨⟨_,m⟩,n⟩,i⟩,j⟩ he)
 exact Fin.ext (add_left_cancel he)
lemma sub (h:R.Rules k) (hd:d<=k) (a b):
  R.read d (a - b)=R.read d a - R.read d b:=by
 apply eq_sub_of_add_eq
 rw[← h.add hd,sub_add_cancel]
def qxw (m:(ND ℕ)) (A:Hy Sheet):Hy Sheet :=
 (by refine(im (ad (ad start A) m) _).pick ?_;exact(λρ i j=>ρ.1.2 ρ.2 j - Nat.cast (R:=ℤ) (0+i)•ρ.1.2 i j))
def qxt (m n:(ND ℕ)) (B:Hy Sheet):Hy Sheet :=
 (by refine(im (ad (ad (ad start B) n) m) _).pick ?_;exact(λρ i j=>ρ.1.1.2 i ρ.1.2 - Nat.cast (R:=ℤ) (ρ.2+j)•ρ.1.1.2 i j))
set_option maxHeartbeats 533000 in
private lemma qAE (m:(ND ℕ)):
   ∃ (τ:(Arr (HFin m) (HFin (m+1)))) (a:HFin (m+1)),
    (∀ j,j=a \/ ∃ i,j=τ i)/\(∀ i,hval (τ i)=hval i)/\hval a=m:=by
 let p:NSA.Arr (HFin m) (HFin (m+1)):=by
   refine (imB1 (adB1 start m) _).pick ?_
   exact λt=> Fin.castSucc
 refine ⟨p,NSA.Dense.last m,?_,?_,?_⟩
 · intro j
   unfold p
   refine (askSt (adB1 (adB1 start m) j) _).use ?_
   rintro ⟨⟨_,m⟩,j⟩
   change j=Fin.last m \/ ∃ i:Fin m,j=Fin.castSucc i
   by_cases h:j.val=m
   · exact Or.inl (Fin.ext h)
   · exact Or.inr ⟨⟨j.val,by have u:j.val < m+1:=j.isLt;exact (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u) h)⟩,Fin.ext rfl⟩
 · intro i
   unfold p
   refine (askSt (adB1 (adB1 start m) i) _).use ?_
   intro t
   rfl
 · refine (ask (ad start m) _).use ?_
   intro t
   rfl
set_option maxHeartbeats 533000 in
lemma DR(G:TD):G.Mod (↑(0:(ND ℕ))):=by rw[hnatCast_zero];exact G.mod_zero
section
variable[G.Small (HFin m)][G.Small (HFin n)]
set_option maxHeartbeats 533000 in
lemma zsd [Flat Y] (h:R.Rules k) (hd:d<=k)
   (hm:G.Mod m) (hn:G.Mod n) (hm':G.Mod (↑(m+1:(ND ℕ)))) (A:Hy Sheet):
   G.res m*R.score d (m+1) n hm' hn A ≤
   (rows (λi =>
    R.block d m n (qxw m A)+points 0 (DR G) hm i•R.block d m n A)
    (R.block d m n A)).rank:=by
 have:=W3 hm'
 obtain ⟨τ,a,cover,eqn,last⟩:=qAE m
 conv_lhs=>lhs;rw [← ZW m]
 refine row_cost (R.block d (m+1) n A) _ _ _ (Nk ..) _ _ cover ?_ ?_ (CP (DR G) hm)
 · intro i j
   rw [qjc,qjc,qjc,last,eqn,← h.scale hd,← sub h hd]
   congr 1
   unfold points num
   dsimp
   (refine (ask (ad (ad (ad (ad (ad start A) m) i) n) j) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,m⟩,i⟩,n⟩,j⟩)
   rfl
 ·intro i j;rw[qjc,qjc,eqn]
set_option maxHeartbeats 533000 in
lemma qpb [Flat Y] (h:R.Rules k) (hd:d<=k)
   (hm:G.Mod m) (hn:G.Mod n) (hn':G.Mod (↑(n+1:(ND ℕ)))) (B:Hy Sheet):
   G.res n*R.score d m (n+1) hm hn' B ≤
   (cols (λj =>
    R.block d m n (qxt m n B)+points m hm hn j•R.block d m n B)
    (R.block d m n B)).rank:=by
 have:=W3 hn'
 obtain ⟨τ,a,cover,eqn,last⟩:=qAE n
 conv_lhs=>lhs;rw [← ZW n]
 refine col_cost (R.block d m (n+1) B) _ _ _ (Nk ..) _ _ cover ?_ ?_ (CP hm hn)
 · intro j i
   rw [qjc,qjc,qjc,last,eqn,← h.scale hd,← sub h hd]
   congr 1
   unfold points num
   dsimp
   (refine (ask (ad (ad (ad (ad (ad start B) n) m) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨_,B⟩,n⟩,m⟩,i⟩,j⟩)
   rfl
 ·intro j i;rw[qjc,qjc,eqn]
set_option maxHeartbeats 533000 in
lemma expansion (h:R.Rules k) (hd:d<=k)
  {t z:(ND ℕ)} (ht:G.Mod t) (hz:G.Mod z) (A B:Hy Sheet):
  R.block d m n (zyE m n t (z+1) A B) =
   R.block d m n (qxw m A)+num t ht•R.block d m n (qxt m n B) +
    num z hz•(R.block d m n A+num t ht•R.block d m n B):=by
 refine Hom.entry_ext (λi j => ?_) (PW _)
 simp only [Hom.entry_add,entry_smul,qjc,← h.scale hd,← h.add hd]
 congr 1
 unfold num
 dsimp
 (refine (ask (ad (ad (ad (ad (ad (ad (ad (ad start m) n) t) z) A) B) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,m⟩,n⟩,t⟩,z⟩,A⟩,B⟩,i⟩,j⟩)
 simp[zbt,MV]
set_option maxHeartbeats 533000 in
lemma qzg (h:R.Rules k) (hd:d<=k)
  {t:(ND ℕ)} (ht:G.Mod t) (A B:Hy Sheet):
  R.block d m n (zyE m n t 0 A B) =
   R.block d m n A+num t ht•R.block d m n B:=by
 refine Hom.entry_ext (λi j => ?_) (PW _)
 simp only [Hom.entry_add,entry_smul,qjc,← h.scale hd,← h.add hd]
 congr 1
 unfold num
 dsimp
 (refine (ask (ad (ad (ad (ad (ad (ad (ad start m) n) t) A) B) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,m⟩,n⟩,t⟩,A⟩,B⟩,i⟩,j⟩)
 simp[zbt]
end
set_option maxHeartbeats 533000 in
lemma YE(hm:G.Mod m):G.Mod (↑(m+1:(ND ℕ))):=by rw[G8,QW];exact hm.add G.mod_one
set_option maxHeartbeats 533000 in
lemma zuN [Flat Y] (h:R.Rules k) (hd:d<=k)
   (hm:G.Mod m) (hn:G.Mod n)
   (A B:Hy Sheet) (hl:G.Mod l) (lp:0<l) (z:G.R)
   (hz:∀ t x:(ND ℕ),t<l->x <= m+n →
    R.score d m n hm hn (zyE m n t x A B)<=z):
   (G.res l-1)*(G.res m*R.score d (m+1) n (YE hm) hn A +
    G.res n*R.score d m (n+1) hm (YE hn) B) ≤
    G.res l*((G.res m+G.res n+1)*z):=by
 have:=W3 hm
 have:=W3 hn
 have:=W3 hl
 have:Nonempty (HFin l):=by (revert lp;refine (ask (ad start l) _).use ?_;rintro ⟨_,l⟩ lp);exact ⟨⟨_,lp⟩⟩
 have l1:1<=(l:(ND ℝ)):=by (revert lp;refine (ask (ad start l) _).use ?_;rintro ⟨_,l⟩ lp);exact_mod_cast lp
 refine (MX
   (CZ (zsd h hd hm hn (YE hm) A)
    (qpb h hd hm hn (YE hn) B)) (sub_nonneg.mpr (by
     rw [← dc7 (G:=G)]
     exact (J3 G.mod_one hl).mpr (W5 l1)))).trans ?_
 conv_rhs =>
   lhs;rw [← ZW l]
 conv_rhs =>
   rhs;lhs;rw [← ZW m,← ZW n]
 conv_lhs=>lhs;rw [← ZW l]
 refine compress _ _ _ _ _ _ ?_ (points 0 (DR G) hl) (Nk ..) z ?_ ?_ ?_ (CP (DR G) hm) (CP hm hn) (CP (DR G) hl)
 · intro i j e
   have eqn:0+hval i=m+hval j:=hnatCast_inj.mp (HY Subtype.val e)
   (revert eqn;refine (ask (ad (ad (ad (ad start m) i) n) j) _).use ?_;rintro ⟨⟨⟨⟨_,m⟩,i⟩,n⟩,j⟩ eqn);exact (show ∀ a b c:ℕ,a<b->0+a=b+c->False by intros;omega) i.val m j.val i.isLt eqn
 · intro p i
   unfold points
   rw [← expansion h hd]
   exact hz _ _ (by simpa using val_lt p) (by (refine (ask (ad (ad (ad start m) i) n) _).use ?_;rintro ⟨⟨⟨_,m⟩,i⟩,n⟩);exact (show ∀ a b c:ℕ,a<b->0+a+1<=b+c by intros;omega) i.val m n i.isLt)
 · intro p j
   unfold points
   rw [← expansion h hd]
   exact hz _ _ (by simpa using val_lt p) (by (refine (ask (ad (ad (ad start m) n) j) _).use ?_;rintro ⟨⟨⟨_,m⟩,n⟩,j⟩);exact (show ∀ a b c:ℕ,c<b->a+c+1<=a+b by intros;omega) m n j.val j.isLt)
 · intro p
   unfold points
   rw [← qzg h hd]
   exact hz _ _ (by simpa using val_lt p) (by (refine(ask (ad (ad start m) n) _).use ?_;rintro⟨⟨_,m⟩,n⟩);exact Nat.zero_le _)
end
open NSA.Dense Growth
abbrev Stack:=ℕ->Sheet
def layer(F:Hy Stack) (i:(ND ℕ)):Hy Sheet:=(by refine(im (ad (ad start F) i) _).pick ?_;exact(λρ=>ρ.1.2 ρ.2))
def opp(n i:(ND ℕ)):(ND ℕ):=n - 1 - i
lemma rK {n:(ND ℕ)} (hn:G.Mod n) (i:(ND ℕ)):G.Mod (opp n i):=by
 have h:(opp n i:(ND ℝ))<=n:=by (refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);norm_cast;omega
 (exact dcL hn (U5 (opp n i)) h)
variable(R:Runner X Y){n k d:(ND ℕ)}
def entry (d:(ND ℕ)) (hn:G.Mod n) (F:Hy Stack) (i:HFin n):G.R :=
 R.score d (hval i) (opp n (hval i)) (mod_val i hn) (rK hn _) (layer F (hval i))
def total (d n:(ND ℕ)) (hn:G.Mod n) (F:Hy Stack):G.R :=
 have:=W3 hn
 Scale.sum (R.entry d hn F)
open Transfer.Prog in
private lemma zgG {T:Probe} {m:T->ND ℕ} {u:∀ i,HFin (m i)}
  (h:AD m) (hu:AD u):AD (λi=>hval (u i)) :=
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (C4 _ T) h) hu)
open Transfer.Prog in
private lemma zgS {T:Probe} {m:T->ND ℕ} {F:T->Hy Stack}
  (h:AD m) (u:AD F):AD (λi=>layer (F i) (m i)):=by
 dsimp only [layer,Image.pick,Pin21.extend,ad]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (C4 _ T) u) h)
private lemma zgU {T:Probe} {m u:T->ND ℕ} (h:AD m) (hu:AD u):
  AD (λi=>opp (m i) (u i)) :=
 G2 (λx y:ℕ=>x-y)
  (G2 (λx y:ℕ=>x-y) h (C4 1 T)) hu
set_option maxHeartbeats 468000 in
private lemma zgJ {T:Probe} {m d:T->ND ℕ} {F:T->Hy Stack}
  {u:∀ i,HFin (m i)} {p:∀ i,G.Mod (m i)}
  (hm:AD m) (hd:AD d) (hf:AD F) (hu:AD u):
  AD (λi=>R.entry (d i) (p i) (F i) (u i)):=by
 have a:=zgG hm hu
 have b:=zgU hm a
 have c:=zgS a hf
 have pa:=E5 (λz=>mod_val (u z) (p z))
 have pb:=E5 (λz=>rK (p z) (hval (u z)))
 exact((((((R.legal_score T).app hd).app a).app b).app pa).app pb).app c
set_option maxHeartbeats 410000 in
lemma legal_entry:LD (@entry G _ _ X Y R):=by
 refine T4 λ _ n hn=>A4 λ _ i d hd=>A4 λ _ j p _ =>
  A4 λ _ k F hF=>A4 λT r u hu => ?_
 exact R.zgJ ((((hn.reindex i).reindex j).reindex k).reindex r)
  (((hd.reindex j).reindex k).reindex r) (hF.reindex r) hu
lemma tN (d:(ND ℕ)) (hn:G.Mod n) (F:Hy Stack):
  LD (R.entry d hn F) :=
 λT=>((((R.legal_entry T).app (C4 n T)).app (C4 d T)).app (E5 λ _=>hn)).app (C4 F T)
set_option maxHeartbeats 533000 in
lemma qQD:LD R.total:=by
 refine T4 λ _ d hd=>A4 λ _ i n hn=>A4 λ _ j p _=>A4 λT k F hF => ?_
 have t:=(hn.reindex j).reindex k
 have e:=((((R.legal_entry T).app t).app (((hd.reindex i).reindex j).reindex k)).app (E5 λz=>p (k z))).app hF
 have h:AD (λz=>HFin (n (j (k z)))):=Transfer.Prog.plot_readType _ _ (X1 _ _ (C4 _ T) t)
 exact(((Scale.legal_sum (G:=G) T).app h).app (E5 λz=>W3 (p (k z)))).app e
variable{R}
def twice (F:Hy Stack):Hy Stack :=
 (by refine(im (ad start F) _).pick ?_;exact(λρ i=>zKX (ρ.2 (i/2))))
set_option maxHeartbeats 533000 in
lemma two_mod (hn:G.Mod n):G.Mod (↑(n*2:(ND ℕ)))  := by
 rw [show (2: ND ℕ)=1+1 by norm_num,UQ,G8,QW]
 exact hn.mul (G.mod_one.add G.mod_one)
set_option maxHeartbeats 533000 in
lemma zJv (h:R.Rules k) (hd:d<k) (hn:G.Mod n) (F:Hy Stack):
   4*R.total (d+1) n hn F<=R.total d (n*2) (two_mod hn) (twice F):=by
 have:=W3 hn
 have:=W3 (two_mod hn)
 have step (i:HFin n) (j:HFin (n*2)) (he:hval j/2=hval i):
    2*R.entry (d+1) hn F i<=R.entry d (two_mod hn) (twice F) j:=by
   have t:layer (twice F) (hval j)=qzf (layer F (hval i)):=by
    rw [← he];(refine (ask (ad (ad (ad start F) n) j) _).use ?_;rintro ⟨⟨⟨_,F⟩,n⟩,j⟩);rfl
   unfold entry
   rw [t]
   exact zuE h hd _ _ _ _
    (by (revert he;refine (ask (ad (ad (ad start n) j) i) _).use ?_;rintro ⟨⟨⟨_,n⟩,j⟩,i⟩ he);push_cast at *; omega)
    (by (revert he;refine (ask (ad (ad (ad start n) j) i) _).use ?_;rintro ⟨⟨⟨_,n⟩,j⟩,i⟩ he);push_cast at *; omega) _
 dsimp only [total]
 have l:=R.tN (d+1) hn F
 have p:=R.tN d (two_mod hn) (twice F)
 have le:LD (λi:HFin n=>R.entry d (two_mod hn) (twice F) (even i)):=by
   refine T4 λT i hi => ?_
   exact p.map (show AD (λz=>even (i z)) from M1 _ _ _ (X1 _ _ (C4 _ T) hi))
 have lo:LD (λi:HFin n=>R.entry d (two_mod hn) (twice F) (odd i)):=by
   refine T4 λT i hi => ?_
   exact p.map (show AD (λz=>odd (i z)) from M1 _ _ _ (X1 _ _ (C4 _ T) hi))
 rw [sum_two _ p, <-ddQ le lo, <- dcy 4 l]
 · refine dbZ (T4 λT _ x=>((Scale.legal_mul T).app (C4 _ T)).app (l.map x))
    (T4 λT _ x=>((Scale.legal_add T).app (le.map x)).app (lo.map x)) (λi => ?_)
   rw [show (4:G.R)=2+2 by norm_num,AV]
   exact CZ
    (step _ _ (by rw [even_val];(refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);push_cast;omega))
    (step _ _ (by rw[odd_val];(refine(ask (ad (ad start n) i) _).use ?_;rintro⟨⟨_,n⟩,i⟩);push_cast;omega))
abbrev qF(w l:(ND ℕ)):=(Arr (HFin w) (((ProdObj (HFin l) (HFin w)))))
variable{w l:(ND ℕ)}
def down (n:(ND ℕ)) (F:Hy Stack) (s:qF w l):Hy Stack :=
 (by refine(im (ad (ad (ad (ad (ad start w) n) l) s) F) _).pick ?_;exact(λρ i=>if h:i<ρ.1.1.1.1.2 then zbt i (ρ.1.1.1.2 - 1 - i) ((ρ.1.2 ⟨i,h⟩).1).val ((ρ.1.2 ⟨i,h⟩).2).val (ρ.2 (i+1)) (ρ.2 i) else 0))
lemma zuC {m n m' n':(ND ℕ)}
 {hm:G.Mod m} {hn:G.Mod n} {hm':G.Mod m'} {hn':G.Mod n'}
 {A A':Hy Sheet} (em:m=m') (en:n=n') (e:A=A'):
 R.score d m n hm hn A=R.score d m' n' hm' hn' A':=by subst_vars;rfl
set_option maxHeartbeats 533000 in
lemma zJp [Flat Y] (h:R.Rules k) (hd:d<=k)
   (hn:G.Mod n) (hw:G.Mod w) (nw:n<w) (hl:G.Mod l) (lp:0<l) (F:Hy Stack):
   ∃ s:qF w l,
    (G.res l-1)*((G.res n-2)*R.total d (n+1) (YE hn) F) ≤
     (G.res l*G.res n)*R.total d n hn (down n F s):=by
 have:=W3 hn
 have:=W3 (YE hn)
 have:=W3 hw
 have:=W3 hl
 have ne:Nonempty ((ProdObj (HFin l) (HFin w))):=by
   (revert lp nw;refine (ask (ad (ad (ad start l) n) w) _).use ?_;rintro ⟨⟨⟨_,l⟩,n⟩,w⟩ lp nw)
   exact ⟨(⟨0,by assumption⟩,⟨n,by assumption⟩)⟩
 letI:ZF (HFin n):=E2 G _
 letI:ZF (HFin l):=E2 G _
 letI:ZF (HFin w):=E2 G _
 letI:∀ _:HFin n,Nonempty (ProdObj (HFin l) (HFin w)):=λ _=>ne
 let packed (i:HFin n) (v:(ProdObj (HFin l) (HFin w))) :=
   zyE (hval i) (opp n (hval i)) (hval (ifst v)) (hval (isnd v))
    (layer F (hval i+1)) (layer F (hval i))
 let f (i:HFin n) v :=
   R.score d (hval i) (opp n (hval i)) (mod_val i hn) (rK hn _) (packed i v)
 have lf:LD f:=by
   refine T4 λ _ i hi=>A4 λT u z hz => ?_
   have a:=legal_hval.map (hi.reindex u)
   have b:=G2 (λx y:ℕ=>x-y) (C4 (n-1) T) a
   have j:=legal_hval.map (legal_ifst.map hz)
   have k:=legal_hval.map (legal_isnd.map hz)
   have e:AD (λt=>layer F (hval (i (u t))+1)) :=
    M1 _ _ _ (X1 _ _ (C4 _ T)
     (G2 (λx y:ℕ=>x+y) a (C4 1 T)))
   have g:AD (λt=>layer F (hval (i (u t)))) :=
    M1 _ _ _ (X1 _ _ (C4 _ T) a)
   have p:AD (λt=>packed (i (u t)) (z t)):=by
    dsimp only [packed,zyE,Image.pick,Pin21.extend,ad]
    exact M1 _ _ _ (X1 _ _ (X1 _ _
     (X1 _ _ (X1 _ _ (X1 _ _
      (X1 _ _ (C4 _ T) a) b) j) k) e) g)
   exact ((((((R.legal_score T).app (C4 d T)).app a).app b).app (E5 _)).app (E5 _)).app p
 obtain ⟨v,lv,max⟩:=lf.choose_max (PW _)
 obtain ⟨v,rfl⟩:=lv.internal
 obtain ⟨s,image⟩ :
    ∃ s:qF w l, ∀ i:HFin n,layer (down n F s) (hval i)=packed i (v i):=by
   unfold packed
   obtain ⟨y⟩:=ne
   let s:qF w l:=by
    refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start n) w) l) v) y) _).pick ?_
    exact λρ i=>if h:i.val<ρ.1.1.1.1.2 then ρ.1.2 ⟨i.val,h⟩ else ρ.2
   refine ⟨s,λi=>?_⟩
   unfold s
   revert nw
   refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start n) w) l) v) y) F) i) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨⟨_,n⟩,w⟩,l⟩,v⟩,y⟩,F⟩,i⟩ nw
   dsimp only;simp [i.isLt.trans nw]
 refine ⟨s,?_⟩
 have l1:(1:(ND ℝ))<=l:=by (revert lp;refine (ask (ad start l) _).use ?_;rintro ⟨_,l⟩ lp);exact_mod_cast lp
 unfold total
 dsimp only
 refine urn _ (λi=>nonneg ..) _ _ _ (sub_nonneg.mpr (by
   rw [← dc7 (G:=G)]
   exact (J3 G.mod_one hl).mpr (W5 l1))) ?_ (R.tN d (YE hn) F) (R.tN d hn (down n F s))
 intro i
 have hs:=zuN h hd (mod_val i hn) (rK hn (hval i))
   (layer F (hval i+1)) (layer F (hval i)) hl lp (R.entry d hn (down n F s) i)
   (λt x ht hx=>by
    rw [entry,image]
    obtain ⟨y,hy,hy'⟩:∃ y:(ProdObj (HFin l) (HFin w)),hval (ifst y)=t/\hval (isnd y)=x:=by
     (revert ht hx nw;refine (ask (ad (ad (ad (ad (ad (ad start t) l) x) n) i) w) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,t⟩,l⟩,x⟩,n⟩,i⟩,w⟩ nw ht hx)
     have ht':t<l:=by assumption
     have h1:n<w:=by assumption
     have h2:x <= i.val+(n-1-i.val):=by assumption
     have ix:i.val<n:=i.isLt
     have hh:x<w:=(show ∀ a b c d:ℕ,c<d->a<c->b<=a+(c-1-a)->b<d by intros;omega) i.val x n w h1 ix h2
     exact ⟨(⟨t,ht'⟩,⟨x,hh⟩),rfl,rfl⟩
    subst t x
    exact max i y)
 have sz:G.res (hval i)+G.res (opp n (hval i))+1=G.res n:=by
   have:(hval i:(ND ℝ))+(opp n (hval i))+1=n:=by
    (refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);norm_cast;exact (show ∀ a b:ℕ,b<a->b+(a-1-b)+1=a by intros;omega) n i.val i.isLt
   have hi:=mod_val i hn
   have ho:=rK hn (hval i)
   rw [← ddt hi ho, <- dc7 (G:=G), <- ddt (hi.add ho) G.mod_one,this]
 rw [sz, <- AK] at hs
 rw [show G.res n - 1 - G.res (hval i)=G.res (opp n (hval i)) by linear_combination -sz]
 refine le_trans (le_of_eq ?_) hs
 congr 1
 congr 1
 · congr 1
   exact zuC (high_val i)
    (by rw [high_val];(refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact (show ∀ a b:ℕ,a+1-1-(b+1)=a-1-b by intros;omega) n i.val)
    (by rw [high_val])
 · congr 1
   exact zuC (low_val i)
    (by rw [low_val];(refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact (show ∀ a b:ℕ,b<a->a+1-1-b=a-1-b+1 by intros;omega) n i.val i.isLt)
    (by rw[low_val])
def kV(A:Hy Letter):Hy Stack:=(by refine(im (ad start A) _).pick ?_;exact(λρ x x_1 x_2=>ρ.2))
set_option maxHeartbeats 533000 in
lemma zJr (A:Hy Letter) (hn:G.Mod n) (nh:3<=n):
  (R.read d A).rank<=R.total d n hn (kV A):=by
 have:=W3 hn
 obtain ⟨i,r,c⟩ :
   ∃ i:HFin n,Nonempty (HFin (hval i))/\Nonempty (HFin (opp n (hval i))):=by
  (revert nh;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ nh)
  have q:∀ n:ℕ,3<=n -> ∃ i:Fin n,Nonempty (Fin i.val)/\Nonempty (Fin (n-1-i.val)):=by
   intro e h
   exact ⟨⟨1,by omega⟩,⟨⟨0,by exact Nat.zero_lt_one⟩⟩,⟨⟨0,by simp;omega⟩⟩⟩
  exact q n nh
 dsimp only [total]
 refine le_trans ?_ (Scale.single_le_sum (R.tN d hn (kV A)) (λj=>nonneg ..) i)
 have:=W3 (mod_val i hn)
 have:=W3 (rK hn (hval i))
 obtain ⟨a⟩:=r
 obtain ⟨b⟩:=c
 have e:=rank_entry (R.block d _ _ (layer (kV A) (hval i))) a b
 rw [qjc,show letter _ _ _=A by (refine (ask (ad (ad (ad (ad (ad start A) n) i) a) b) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,n⟩,i⟩,a⟩,b⟩);rfl] at e
 exact e
lemma total_zero (h:R.Rules k) (F:Hy Stack) (hn:G.Mod n):R.total 0 n hn F=0:=by
 have:=W3 hn
 dsimp only [total]
 rw [show R.entry 0 hn F=λ _=>0 by funext i;exact zuO h ..,
   dbg,mul_zero]
end RankCircuits.HX.Dense.Runner
end OAI.NumberTheory
end
