import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D012
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B030
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
structure Mark (P:Setup K S) (A:Type) [AddCommGroup A] where
 check {α:Type}:Desk P α→(α→A)→Prop
 sub {α:Type} {x:Desk P α} {f g}:
  check x f→check x g→check x (f-g)
 carry {α β:Type} {x:Desk P α} {y:Desk P β} {f g}:
  check x f→x.Carries f y g→check y g
 vanish {α:Type} {x:Desk P α} {f}:x.Vanish f→check x f
 zero {α:Type} {x:Desk P α}:check x 0
variable [AddCommGroup A] [AddCommGroup B]
namespace Mark
variable (m:Mark P A)
def accepts (p:Flow.Packet P.flow A):Prop:=
 m.check p.desk.2 p.signal
variable {x:Desk P α} {f g:α→A}
lemma neg (h:m.check x f):m.check x (-f):=by
 simpa using m.sub m.zero h
lemma add (h:m.check x f) (k:m.check x g):m.check x (f+g):=by
 simpa using m.sub h (m.neg k)
lemma of_sub (h:m.check x g) (k:x.Vanish (f-g)):m.check x f:=by
 simpa using m.add (m.vanish k) h
variable {I:Type}
lemma sum (s:Finset I) (F:I→α→A) (h: ∀i,m.check x (F i)):
  m.check x (∑i∈ s,F i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (m.zero (x:=x))
 | @insert i s hi ih=>
   rw [Finset.sum_insert hi]
   exact m.add (h i) ih
def pull (l:B →+A):Mark P B where
 check x f:=m.check x (l∘f)
 sub hf hg:=by
  convert m.sub hf hg using 1
  ext
  simp
 carry h hc:=m.carry h (hc.comp _)
 vanish h:=m.vanish (h.comp _)
 zero {α} {x}:=by
  convert m.zero (x:=x) using 1
  ext
  simp
def all (M:I→Mark P A):Mark P A where
 check x f:= ∀i,(M i).check x f
 sub hf hg i:=(M i).sub (hf i) (hg i)
 carry hf hc i:=(M i).carry (hf i) hc
 vanish h i:=(M i).vanish h
 zero i:=(M i).zero
def both (m' :Mark P A):Mark P A where
 check x f:=m.check x f∧m'.check x f
 sub hf hg:=⟨m.sub hf.1 hg.1,m'.sub hf.2 hg.2⟩
 carry hf h:=⟨m.carry hf.1 h,m'.carry hf.2 h⟩
 vanish h:=⟨m.vanish h,m'.vanish h⟩
 zero:=⟨m.zero,m'.zero⟩
def Stronger (n:Mark P A):Prop:=
 ∀{α:Type} {x:Desk P α} {f:α→A},m.check x f→n.check x f
def any:Mark P A where
 check _ _:=True
 sub _ _:=trivial
 carry _ _:=trivial
 vanish _:=trivial
 zero:=trivial
end Mark
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
namespace Mesh
variable (g:Mesh p)
def At (I:Band) (i:g.Tile) (j:ℤ):=(g.layer i j).Inside I
variable {g} {I L:Band} {i:g.Tile} {j k:ℤ}
lemma At.left (h:g.At I i j):I.a<rho p j*(g.cell i).a:=
 Band.a_scale _ (rho_pos ..) ▸ h.1
lemma At.right (h:g.At I i j):rho p j*(g.cell i).b< I.b:=
 Band.b_scale _ (rho_pos ..) ▸ h.2
lemma At.sep (h:g.At I i j) (h' :g.At L i k) (b:I.b≤L.a):j<k:=by
 apply (rho_strict p).lt_iff_lt.mp
 apply lt_of_mul_lt_mul_right _ (g.cell i).pos.le
 exact lt_trans (mul_lt_mul_of_pos_left (g.cell i).lt (rho_pos ..))
  (h.right.trans (b.trans_lt h'.left))
lemma at_scale (g:Mesh p) (I i j k):
  g.At (I.scale (rho p k)) i (j+k)↔g.At I i j:=by
 rw [At,layer,add_comm,rho_add,Band.scale_mul _ (rho_pos ..) (rho_pos ..),
  Band.scale_inside_scale (rho_pos ..)]
 rfl
lemma At.unique (h:g.At I i j) (h' :g.At I i k) (s:Slim p I):j=k:=by
 have sep:I.b≤(I.scale (rho p 1)).a:=by rw [Band.a_scale _ (rho_pos ..),rho_one];exact s
 have:=h.sep ((g.at_scale ..).mpr h') sep
 have:=h'.sep ((g.at_scale ..).mpr h) sep
 omega
lemma At.mono (h:g.At I i j) (b:I⊆L):g.At L i j:=
 Band.Inside.trans_superset h b
lemma At.bound (h:g.At I i j) (b:I.b≤rho p k):j≤k:=
 (rho_strict p).le_iff_le.mp ((le_mul_of_one_le_right (rho_pos ..).le
  ((g.cell_a i).trans (g.cell i).lt.le)).trans (h.right.le.trans b))
variable (g)
open Classical in
def active (I:Band):Finset g.Tile:=
 Finset.univ.filter (fun i=> ∃j,g.At I i j)
lemma mem_active:i∈ g.active I↔ ∃j,g.At I i j:=by simp [active]
def lap (I:Band) (i:g.Tile):ℤ:=Classical.epsilon (g.At I i)
variable {g}
lemma lap_at (h:i∈ g.active I):g.At I i (g.lap I i):=
 Classical.epsilon_spec (g.mem_active.mp h)
lemma At.active (h:g.At I i j):i∈ g.active I:=g.mem_active.mpr ⟨_,h⟩
lemma At.lap (h:g.At I i j) (s:Slim p I):g.lap I i=j:=
 (lap_at h.active).unique h s
variable (g)
lemma active_mono (b:I⊆L):g.active I⊆ g.active L:=
 fun _ h=>((lap_at h).mono b).active
lemma active_scale (I k):g.active (I.scale (rho p k))= g.active I:=by
 ext i;rw [mem_active,mem_active]
 exact ⟨fun ⟨j,h⟩=>⟨j-k,(g.at_scale _ _ _ k).mp (by rwa [sub_add_cancel])⟩,
  fun ⟨_,h⟩=>⟨_,(g.at_scale ..).mpr h⟩⟩
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open DeskTheory Real Module NumberField Filter
open Flow (Test)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
 {S:Scene} {P:Setup F S}
 {α β N:Type}
structure Upgrade (x:Desk P α) (y:Desk P β) (prev:β→α) (cost:ℝ):Prop where
 dom:y.Dom prev x id
 carry:x.Carries id y prev
 liquid (t:Ticket F α):y.liquid (fun σ↦(t σ).pull prev)≤x.liquid t
 loss:x.e-y.e≤cost
 clear {γ:Type} (z:Desk P γ) (f:γ→β):
  y.Carries id z f→z.Vanish (prev∘f)→z.Vanish f
def Cube (w:ℝ) (y:𝓞 K):Prop:=
 ∀σ:Arch K, |har σ y| ≤exp w/2
structure Scale (m L:ℕ) (a:ℝ):Prop where
 pos:0< m
 dyadic: ∃k:ℕ,L=2^k
 lower:m≤L
 upper:L≤2*m
 freq:0<a
structure Fit (a:ℝ) (b:Band):Prop where
 lower:a/2≤b.a
 upper:b.b≤2*a
 ratio:b.b≤(17/10)*b.a
def Free {A:Type} (y:Desk P β) (t:Exact β) (Y:β→A) (d:ℝ):Prop:=
 ∀{γ:Type} (z:Desk P γ) (f:γ→β),y.Carries id z f→
  ∀u:Exact γ,t.pull f≤u→
   z.ctx.Q none 0 (u+Test.exact d (Y∘f))≤z.ctx.Q none 0 u
def rate (m L:ℕ) (a:ℝ) (b:Band):ℝ:=
 (m/(L:ℝ))*(a*b.mu)
def SeedGate (P:Setup F S) (ι:K →+* F) (D:ℝ):Prop:=
 ∀(m L:ℕ) (a:ℝ),Scale m L a→
  ∀(b c:Band),Fit a b→Fit a c→
   ∀ε:ℝ,0< ε→ε≤1→c.a+ ε*a≤b.a→b.b+ ε*a≤c.b→
    ∀{α N:Type} [Fintype N] (x:Desk P α)
     (X R:α→N→Fin L→𝓞 K),
     Function.Injective (fun s↦(X s,R s))→
     (∀l i,PowerTag ι c 1 x (fun s↦X s l i))→
     ∀w:ℝ,0≤w→
     (∀s l i,Cube w (X s l i))→(∀s l i,Cube w (R s l i))→
     ∃(β:Type) (y:Desk P β) (prev:β→α) (Y:β→N→𝓞 K),
      Upgrade x y prev (Fintype.card N*(L* ε))∧
      (∀l,PowerTag ι (b.scale L) m y (fun s↦Y s l))∧
      (∀s l,Cube (L*w+L*(D*log (2*L/ ε))) (Y s l))∧
      Free y
       (Test.exact (10-a*c.mu) (X∘prev)+Test.exact 10 (R∘prev))
       Y (10-(rate m L a c+ ε))∧
      (∀z:Desk P β,y.Carries id z id→
       z.Vanish ((X-R)∘prev)→z.Vanish Y→z.e=0)
structure Owners (K:Type) [Field K] where
 J:Type
 [fin:Fintype J]
 owner:Arch K→J
 pair j:Nat.card {σ // owner σ=j}=2
 M:Type
 [finite:Finite M]
 [ne:Nonempty M]
 Message:J→Type
 post: ∀j,M→Message j
 equiv:Function.Bijective (fun y j↦post j y)
instance cabLaunchInst0664x1:(fun {t:Sort _} (_:t)=>t) (@Owners.fin):= @Owners.fin
instance cabLaunchInst0664x2:(fun {t:Sort _} (_:t)=>t) (@Owners.finite):= @Owners.finite
instance cabLaunchInst0664x3:(fun {t:Sort _} (_:t)=>t) (@Owners.ne):= @Owners.ne
structure Design (K:Type) [Field K] extends Owners K where
 v:ℝ
 I:Type
 [finiteI:Fintype I]
 band:I→Band
 w:I→ℝ
 prec:I→Arch K→ℝ
 fee:ℝ
 center:I→M→𝓞 K
 goal:I→M→𝓞 K
 pad:Finset I
instance cabLaunchInst0664x4:(fun {t:Sort _} (_:t)=>t) (@Design.finiteI):= @Design.finiteI
namespace Design
variable (d:Design K)
open scoped Classical in
def unpad:=Finset.univ \ d.pad
structure Good (soft:Bool) (m L:ℕ) (a:ℝ) (b:Band) (g C D B:ℝ):Prop where
 entropy:
  finrank ℚ K*(d.v-rdLog K/2-L*exp (-g))-m*b.ell≤
  log (Nat.card d.M)-((∑i∈d.unpad,(d.band i).ell)+d.pad.card*log 2)
 count:(Fintype.card d.I:ℝ)≤B
 hard (h:soft= false):
  (Fintype.card d.I:ℝ)≤D*L*(g+log L)
 lower i:a/C≤(d.band i).a
 upper i:(d.band i).a≤C*a
 ratio i:(d.band i).b≤2*(d.band i).a
 gap i:1/B≤(d.band i).b-(d.band i).a
 lo i σ:10≤d.prec i σ
 hi i σ:d.prec i σ≤B
 symm i σ:d.prec i (star σ)=d.prec i σ
 errors:
  (∑i, ∑σ,exp (-d.prec i σ))≤ finrank ℚ K*L*exp (-g)
 fee_pos:0<d.fee
 fee_le:d.fee≤ if soft then exp (-g) else C*g^2
 forecast i σ:
  Coupon.Forecast (d.band i) (d.w i) (d.prec i σ)
   (fun m↦σ (d.center i m)) (d.fee/a) (d.post (d.owner σ))
 tiny (h:soft= true) i σ s:
  ‖σ (d.center i s)‖ ≤exp (d.w i-d.prec i σ)
 close i (σ:Arch K) s: ‖σ ((d.goal-d.center) i s)‖ ≤1
def sends (a D:ℝ) (msg:α→N→d.M) (X:d.I→α→N→𝓞 K):Exact α:=
 Test.exact D msg+ ∑i,Test.exact (D-a*(d.band i).mu) (X i)
variable {d}
structure Runs [Fintype N] (ι:K →+* F)
  (soft:Bool) (m L:ℕ) (a:ℝ) (b:Band) (g C:ℝ)
  (x:Desk P α) (msg:α→N→d.M) (X:d.I→α→N→𝓞 K)
  (y:Desk P β) (prev:β→α) (Y Z:β→N→𝓞 K):Prop where
 upgrade:Upgrade x y prev (Fintype.card N*(finrank ℚ K*L*exp (-g)))
 tag (l:N):PowerTag ι (b.scale L) m y (fun s↦Y s l)
 size s l:Cube (d.v+L*if soft then C*g else exp (-g)) (Y s l)
 slim s l:Cube (d.v+L*exp (-g)) (Z s l)
 free (h:soft= true):
  Free y ((d.sends a (C+10) msg X).pull prev) Y
   (C+10-(rate m L a b+exp (-g)))
 specialize (z:Desk P β) (hz:y.Carries id z id)
   (gone: ∀i,z.Vanish (fun s l↦X i (prev s) l-d.goal i (msg (prev s) l)))
   (installed: ∀i∈d.pad, ∀l:N,
    ∃c:Band,2*c.a<c.b∧PowerTag ι c 1 z (fun s↦d.goal i (msg (prev s) l))):
  z.Vanish (Y-Z)∧(z.Vanish Z→z.e=0)
def Works (d:Design K) (P:Setup F S) (ι:K →+* F)
  (soft:Bool) (m L:ℕ) (a:ℝ) (b:Band) (g C:ℝ):Prop:=
 ∀{α N:Type} [Fintype N] (x:Desk P α) (msg:α→N→d.M)
  (X:d.I→α→N→𝓞 K),
  Function.Injective (fun s↦(msg s,fun i↦X i s))→
  (∀i l,PowerTag ι (d.band i) 1 x (fun s↦X i s l))→
  (∀i s l (σ:Arch K),
   ‖σ (↑(X i s l-d.center i (msg s l)):K)‖ ≤exp (d.w i+d.prec i σ))→
   ∃β:Type, ∃(y:Desk P β), ∃prev Y Z,
    Runs ι soft m L a b g C x msg X y prev Y Z
end Design
structure Gates (P:Setup F S) (ι:K →+* F) (C D:ℝ):Prop where
 seed:SeedGate P ι D
 perturb (soft:Bool) (m L:ℕ) (a:ℝ) (hs:Scale m L a) (g:ℝ) (hg:C≤ g):
  ∃B:ℝ,1≤B∧
   ∀T:ℝ, ∀ᶠ v in atTop,
    ∀b:Band,Fit a b→
     ∃d:Design K,
      d.Good soft m L a b g C D B∧d.Works P ι soft m L a b g C∧
      v≤d.v∧d.v≤v+1∧(∀i,T≤d.w i)
def Engines (P:Setup F S) (C:ℝ):Prop:=
 ∀{K:Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  (ι:K →+* F), ∃D:ℝ,1≤D∧Gates P ι C D
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
namespace DeskTheory
variable {α β A:Type}
structure Reveal (x:Desk P α) (f:α→A) where
 k:Desk P α
 r:ℝ
 kernel:Kernel x f k r
 block: ∀(ε:ℝ),0< ε→Block x f r ε
namespace Desk
variable [Grading P] (x:Desk P α) (y:Desk P β)
def reveal (f:α→A):Reveal x f:=
 Classical.choice (show Nonempty _ from by
  obtain ⟨k,r,h,b⟩:=Grading.reveal x f
  exact ⟨⟨k,r,h,fun ε h=>Classical.choice (b ε h)⟩⟩)
section Pair
def pair:Desk P (α× β):=(Grading.merge (x.ctx.prod y.ctx)).choose
lemma merge_pair:Merge (x.ctx.prod y.ctx) (x.pair y):=
 (Grading.merge _).choose_spec
lemma carry_fst:x.Carries id (x.pair y) Prod.fst:=(x.merge_pair y).carry (.inl ())
lemma carry_snd:y.Carries id (x.pair y) Prod.snd:=(x.merge_pair y).carry (.inr ())
lemma e_pair:(x.pair y).e=x.e+y.e:=
 ((x.merge_pair y).H id).trans (x.ctx.ent_prod y.ctx id id)
lemma H_fst (f:α→A):(x.pair y).H (f∘Prod.fst)=x.H f:=
 ((x.merge_pair y).H _).trans (x.ctx.ent_prod_fst y.ctx f)
lemma H_snd (f:β→A):(x.pair y).H (f∘Prod.snd)=y.H f:=
 ((x.merge_pair y).H _).trans (x.ctx.ent_prod_snd y.ctx f)
lemma liquid_pair (t:Ticket F α) (u:Ticket F β):
  (x.pair y).liquid (fun w=>(t w).pull Prod.fst+(u w).pull Prod.snd)
   ≤x.liquid t+y.liquid u:=by
 have h:=(x.merge_pair y).liquid (fun
  | .inl _=>t
  | .inr _=>u)
 simp only [ctx,Flow.Ctx.prod,Flow.Ctx.single,Fintype.sum_sum_type,Fintype.sum_unique] at h
 exact h
lemma ht_pair:(x.pair y).ht≤x.ht+y.ht:=by
 simpa [ht] using! x.liquid_pair y 0 0
end Pair
section Pi
variable {I:Type} [Fintype I] {A:I→Type} (z: ∀i,Desk P (A i))
def pi:Desk P (∀i,A i):=
 (Grading.merge (.ofFamily fun i=>(z i).bundle)).choose
lemma merge_pi:Merge (.ofFamily fun i=>(z i).bundle) (pi z):=
 (Grading.merge _).choose_spec
lemma carry_pi (i:I):(z i).Carries id (pi z) (fun f=>f i):=
 (merge_pi z).carry i
lemma ht_pi:(pi z).ht≤ ∑i,(z i).ht:=
 (merge_pi z).ht
lemma e_pi:(pi z).e= ∑i,(z i).e:=
 ((merge_pi z).H id).trans (Flow.Ctx.ent_inj _ Function.injective_id)
end Pi
end Desk
end DeskTheory
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Real Module
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene}
open scoped Classical in
def discFactor (m:ℕ):ℝ:=
 if ∃k:ℕ,m=2^k then 1 else 4
structure Packets (P:Setup F S) (C:ℝ):Prop where
 branch
   (ι:F →+* F) (b:Band) (ratio:b.b≤2*b.a) (m:ℕ) (hm:0< m)
   (w:ℝ) (hw:HR.rad F≤exp w) (B:Finset (𝓞 F)) (hne:B.Nonempty)
   (size: ∀a∈B, ∀σ:Arch F, ‖σ a‖ ≤exp w)
   (g:ℝ) (hg:1≤ g):
  ∃x:Batch P F,x.Tagged ι b m∧(∀a i,x.signal a i∈B)∧
   log B.card-m*b.ell-finrank ℚ F*m*exp (-g)≤x.e∧
   x.h≤ m*b.mu*
     (w+m*(discFactor m*(rdLog F/2)+C*log (2/b.ell))+
      C*g^6/b.ell)
 allColors
   (b:Band) (ratio:b.b≤2*b.a) (m:ℕ) (hm:0< m)
   {I:Type} [Fintype I] (v:Basis I ℤ (𝓞 F))
   (w:ℝ) (hw:0≤w) (B:Finset ℤ) (hne:B.Nonempty)
   (size: ∀a∈B, |(a:ℝ)| ≤exp w)
   (g:ℝ) (hg:1≤ g):
  ∃x:Batch P F,(∀ι:F →+* F,x.Tagged ι b m)∧
   (∀a i j,v.repr (x.signal a i) j∈B)∧
   finrank ℚ F*(log B.card-m*b.ell-m*exp (-g))≤x.e∧
   x.h≤ finrank ℚ F*(m*b.mu)*
     (w+m*(C*log (2/b.ell))+C*g^6/b.ell)
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum.World
open Set Filter Topology W
open scoped Pointwise
variable {S:Scene} {p:Nat.Primes} {α:Type}
 {w w' :World S p α} {l:WLabel S} {j:ℤ} {h d e:ℝ}
lemma clears_accepts (hj:l.Ready p j h d) (f) (i):
   w.M.Clears l.F l.U 1 h d (D^[i] (w.proj l.F l.U f))↔l.Accepts w.N f j h d i:=by
 let t:=(p.val:ℝ)^j
 have ht:0< t:=Model.scale_pos _ _
 let x:=D^[i] (w.proj l.F l.U f)
 have val:w.x.eval ((WLabel.sensorWord p l.F l.U l.cell i j).map f)= ghost j x:=by
   have v:=WLabel.eval_word p (w.map f) l.F l.U l.cell i j
   rw [proj_map] at v
   rw [←w.x.eval_map]
   exact v
 simp only [WLabel.Accepts,WLabel.test,Meets,N,Model.Symbol.eval,val]
 have eq (V:Set l.F.M) (hv:IsCell V) (sub:V⊆l.U) (b:ℝ)
     (hb: ∀q∈V,b≤h+q.fst*d):
     Deep 1 b (w.M.wact.e l.F V x)↔
      ‖w.M.act.e l.F (t•V) (ghost j x)‖ ≤Real.exp (-(t*b)):=by
   rw [←w.M.ghost_e l.F hv]
   rcases V.eq_empty_or_nonempty with rfl|⟨q,hq⟩
   · simp [w.M.wact.empty,(Real.exp_pos _).le]
   have ht' :=(mul_le_mul_of_nonneg_left (hb q hq) ht.le).trans (hj _ (sub hq))
   simp [t,deep_succ,high_ghost ht']
 constructor
 · intro hx V sub hv b hb
   obtain ⟨V,rfl⟩: ∃W,t•W=V:=⟨t⁻¹•V,smul_inv_smul₀ ht.ne' _⟩
   change IsCell (t•V) at hv
   have hv' :IsCell V:=by simpa [inv_smul_smul₀ ht.ne'] using hv.smul (inv_pos.mpr ht)
   have sub' :V⊆l.U:=fun q hq=>
     (smul_mem_smul_set_iff₀ ht.ne' _ _).mp (sub (smul_mem_smul_set hq))
   have g: ∀q∈V,b/t≤h+q.fst*d:=by
     intro q hq
     rw [div_le_iff₀' ht,mul_add,←mul_assoc,mul_comm _ d]
     exact hb (t•q) (smul_mem_smul_set hq)
   rw [←mul_div_cancel₀ b ht.ne',←eq _ hv' sub' _ g]
   exact hx V hv' sub' _ g
 · intro hx V hv sub b hb
   refine (eq _ hv sub _ hb).mpr (hx _ (smul_set_mono sub) (hv.smul ht) _ ?_)
   rintro _ ⟨q,hq,rfl⟩
   have g:=mul_le_mul_of_nonneg_left (hb q hq) ht.le
   rw [mul_add,←mul_assoc,mul_comm _ d] at g
   exact g
lemma hit_accepts (hj:l.Ready p j h d) (f):
  w.Hit l h d f↔ ∀i<l.k,l.Accepts w.N f j h d i:=by
 rw [Hit,Model.clears_iff l.cell l.pos]
 simp only [←clears_accepts hj]
 rfl
lemma Shift.shear (hs:w.Shift w' e) {F:Frame S} {U:Set F.M} (hb:HBd U)
  {v:Word S (Cp p) α} {g:ℝ→ℝ} (hv:Meets w.N v F U g):
  Meets w'.N v F U (fun r=>g r-e*r):=by
 intro V sub hV b ht
 have cl:IsClosed {c:ℝ | w'.N (v.cut F V hV)≤Real.exp (-c)}:=
  isClosed_le continuous_const (by fun_prop)
 apply cl.mem_of_tendsto (f:=id) (b:=𝓝[<] b) nhdsWithin_le_nhds
 refine mem_of_superset self_mem_nhdsWithin ?_
 intro c (hc:c<b)
 obtain ⟨ε,hε,he⟩:=mul_cont e (show 0<(b-c)/2 by linarith)
 refine w'.M.act.mesh F hV (hb.mono sub) (w'.x.eval v) hε
  (fun z=> ‖z‖ ≤Real.exp (-c)) (by simp [(Real.exp_pos _).le])
  (fun _ _ h h'=>(IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')) ?_
 intro X hX sx _ a ha
 let r:=a*e+(b-c)/2
 have est:=hs F X hX (hb.mono (sx.trans sub)) r
  (fun q hq=>by dsimp [r];linarith [abs_lt.mp (he _ _ (ha q hq))]) v
 have ineq:=hv X (sx.trans sub) hX (c+r)
  (fun q hq=>by dsimp [r];linarith [abs_lt.mp (he _ _ (ha q hq)),ht q (sx hq)])
 refine est.trans ((mul_le_mul_of_nonneg_left ineq (Real.exp_pos _).le).trans ?_)
 rw [←Real.exp_add]
 exact Real.exp_le_exp.mpr (by linarith)
lemma Shift.carry_hit (hs:w.Shift w' e) {f} (hf:w.Hit l h d f):
  w'.Hit l h (d-e) f:=by
 obtain ⟨j,hj,hj'⟩:=((WLabel.eventually_ready p l h d).and
  (WLabel.eventually_ready p l h (d-e))).exists
 rw [hit_accepts hj] at hf
 rw [hit_accepts hj']
 intro i hi
 specialize hf i hi
 simp only [WLabel.Accepts,WLabel.test] at hf ⊢
 simpa only [sub_mul, ←add_sub_assoc] using
  hs.shear (l.pos.hBd.smul (Model.scale_pos p j)) hf
end OAI.NumberTheory.RankCircuits.Spectrum.World
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
abbrev μ:=stdGaussian Plane
lemma integ (x:Plane):Integrable (fun g=> ⟪x,g⟫) μ:=
 IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)
lemma marginal (x:Plane):
  μ.map (fun g=> ⟪x,g⟫)= gaussianReal 0 (‖x‖^2).toNNReal:=by
 simpa only [LinearIsometryEquiv.norm_map,variance_dual_stdGaussian,integral_strongDual_stdGaussian] using!
  (IsGaussian.map_eq_gaussianReal (μ:=stdGaussian Plane)
   (InnerProductSpace.toDual ℝ _ x))
lemma abs_projection (x:Plane):
  √(2*Real.pi)*(∫g, |⟪x,g⟫| ∂μ)=2* ‖x‖ :=by
 have h:μ.map (fun g=> ⟪x,g⟫)=(gaussianReal 0 1).map (fun t=> ‖x‖ *t):=by
  rw [marginal,gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  ext
  exact Real.coe_toNNReal _ (by positivity)
 rw [←integral_map (φ:=fun g=> ⟪x,g⟫) (f:=fun t=> |t|) (by fun_prop) (by fun_prop),h,
  integral_map (by fun_prop) (by fun_prop)]
 simp only [abs_mul,abs_norm,integral_const_mul]
 rw [mul_left_comm,normalized_integral_abs_gaussianReal,mul_comm]
lemma projection_ae {x:Plane} (hx:x≠0): ∀ᵐ g ∂μ, ⟪x,g⟫ ≠0:=by
 have h:(‖x‖^2).toNNReal≠0:=by positivity
 have:=nullSingletonClass_gaussianReal (μ:=0) h
 refine (ae_map_iff (f:=fun g=> ⟪x,g⟫) (p:=(· ≠0))
  (by fun_prop) (measurableSet_singleton _).compl).mp ?_
 rw [marginal,ae_iff]
 simp
variable {s:Finset Plane}
def support (s:Finset Plane) (g:Plane):=
 if h:s.Nonempty then s.sup' h (fun x=> ⟪x,g⟫) else 0
lemma width_eq (s:Finset Plane):
   width s= √(2*Real.pi)* ∫g,support s g ∂μ:=by
 by_cases h:s.Nonempty
 · simp only [width,support,dite_eq_left h]
   exact congrArg (_* ·) (integral_congr_ae (.of_forall fun g=>
    congrArg _ (funext (fun x=>real_inner_comm ..))))
 · simp [width,support,h]
lemma support_one (x g:Plane):support {x} g= ⟪x,g⟫ :=by simp [support]
lemma ins (hs:s.Nonempty) (x g:Plane):
  support (insert x s) g= max ⟪x,g⟫ (support s g):=by
 rw [support,dite_eq_left (Finset.insert_nonempty ..),Finset.sup'_insert hs,
  support,dite_eq_left hs]
lemma le_support {x:Plane} (hx:x∈ s) (g:Plane): ⟪x,g⟫ ≤ support s g:=by
 rw [support,dite_eq_left ⟨x,hx⟩]
 exact Finset.le_sup' (fun x=> ⟪x,g⟫) hx
lemma integrable (s:Finset Plane):Integrable (support s) μ:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · rw [show support ∅ =(fun _=>0) from funext (fun _=>by simp [support])]
   exact integrable_zero ..
 induction hs using Finset.Nonempty.cons_induction with
 | singleton x=>simp_rw [show support {x}=_ from funext (support_one x)];exact integ x
 | cons x s h hs ih=>
   rw [Finset.cons_eq_insert,funext (ins hs x)]
   exact (integ x).sup ih
lemma range_three (a b c:ℝ):
  max a (max b c)+max (-a) (max (-b) (-c))=
   (|a-b|+|b-c|+|c-a|)/2:=by
 grind [abs_eq_max_neg]
lemma width_triangle (a b c:Plane):
  width {a,b,c}= perim3 a b c:=by
 let s:Finset Plane:={a,b,c}
 have eq (g:Plane):support s g+support s (-g)=
    (|⟪a-b,g⟫| + |⟪b-c,g⟫| + |⟪c-a,g⟫|)/2:=by
  simp [s,ins (Finset.insert_nonempty ..),ins (Finset.singleton_nonempty _),
    support_one,inner_sub_left,range_three]
 have hμ:MeasurePreserving (fun g=> -g) μ μ:=
  ⟨by fun_prop,stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
 have hi:=(integrable s).aestronglyMeasurable
 have hn:Integrable (fun g=>support s (-g)) μ:=
  (hμ.integrable_comp hi).mpr (integrable s)
 have hm:(∫g,support s (-g) ∂μ)= ∫g,support s g ∂μ:=by
  rw [←integral_map hμ.measurable.aemeasurable (f:=support s)
    (by rwa [hμ.map_eq]),hμ.map_eq]
 have heq:=integral_congr_ae (μ:=μ) (.of_forall eq)
 have hab:Integrable (fun g=> |⟪a-b,g⟫| + |⟪b-c,g⟫|) μ:=
  (integ _).abs.add (integ _).abs
 rw [integral_add (integrable _) hn,hm,integral_div,
  integral_add hab (integ _).abs,
  integral_add (integ _).abs (integ _).abs] at heq
 have hlin:=congrArg (√(2*Real.pi)* ·) heq
 change width s=_
 rw [width_eq,perim3,dist_eq_norm,dist_eq_norm,dist_eq_norm]
 linarith only [hlin,abs_projection (a-b),abs_projection (b-c),abs_projection (c-a)]
lemma width_pair (a b:Plane):width {a,b}=dist a b:=by
 simpa [perim3,dist_comm b a] using width_triangle a b b
lemma far (hs:s.Nonempty) {ε:ℝ} (he:0< ε):
   ∃z:Plane,(∀x∈ s, ‖x‖ < ‖z‖)∧
     width (insert (-z) (insert z s))≤dist (-z) z+ ε:=by
 obtain ⟨u,hu⟩:=exists_ne (0:Plane)
 let z (r:ℝ):=r•u
 let D (r:ℝ) (g:Plane):=
   support (insert (-(z r)) (insert (z r) s)) g-support {-(z r),z r} g
 have hd (r:ℝ) (g:Plane):
     D r g= max 0 (support s g- |r* ⟪u,g⟫|):=by
   unfold D
   rw [ins (Finset.insert_nonempty ..),ins hs,ins (Finset.singleton_nonempty _),
     support_one,inner_neg_left,real_inner_smul_left]
   grind [abs_eq_max_neg]
 have lim:Tendsto (fun r=> ∫g,D r g ∂μ) atTop (𝓝 0):=by
   rw [←show (∫_g:Plane,(0:ℝ) ∂μ)=0 from integral_zero ..]
   refine tendsto_integral_filter_of_dominated_convergence (fun g=> |support s g|) ?_ ?_
     (integrable s).abs ?_
   · exact .of_forall (fun _=>((integrable _).sub (integrable _)).aestronglyMeasurable)
   · refine .of_forall fun r=> .of_forall fun g=> ?_
     rw [hd,Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
     exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
   · filter_upwards [projection_ae hu] with g hg
     refine tendsto_const_nhds.congr' ?_
     filter_upwards [eventually_ge_atTop (support s g/ |⟪u,g⟫|)] with r hr
     rw [hd,abs_mul,max_eq_left]
     exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
 have ev:=lim.const_mul (√(2*Real.pi))
 rw [mul_zero] at ev
 obtain ⟨r,hsmall,hr⟩:=((ev.eventually (ge_mem_nhds he)).and
   (eventually_gt_atTop (s.sup' hs norm/ ‖u‖))).exists
 refine ⟨z r,fun x hx=>(Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
 · rw [norm_smul,Real.norm_eq_abs]
   exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
 rw [←width_pair,width_eq,width_eq, ←sub_le_iff_le_add', ←mul_sub,
   ←integral_sub (integrable _) (integrable _)]
 exact hsmall
structure Frame (s:Finset Plane) where
 h:Plane→ℝ
 y:Plane→ℝ
 repr (g:Plane): ∃r q k:ℝ, ∀v:Plane, ⟪v,g⟫ =r*h v+q*y v+k
 x:ℝ→Plane
 hx (t):h (x t)= t
 yx (t):y (x t)=0
 start:ℝ
 contact:x start∈ s
 above (v):v∈ s→0≤y v
 nearest (v):v∈ s→y v=0→h v≤ start
def orth (z:Plane):Plane:= !₂[-(z 1),z 0]
lemma projection (v g z:Plane):
  ⟪v,g⟫ * ‖z‖^2= ⟪z,g⟫ * ⟪v,z⟫ + ⟪orth z,g⟫ * ⟪v,orth z⟫ :=by
 rw [←real_inner_self_eq_norm_sq]
 simp only [PiLp.inner_apply,orth,Fin.sum_univ_two,Real.inner_apply]
 simp
 ring
lemma frame {z:Plane} (hs:s.Nonempty) (hz:z∉ s)
   (hm: ∀v∈ s, ‖v‖ ≤ ‖z‖): ∃k:Frame s,k.start<0∧k.x 0=z:=by
 let h (v:Plane):= ⟪v-z,z⟫
 let j (v:Plane):= ⟪v-z,orth z⟫
 have hn (v) (hv:v∈ s):h v<0:=by
   have hne:v-z≠0:=fun g=>hz (sub_eq_zero.mp g ▸ hv)
   have hpos:0< ‖v-z‖^2:=by positivity
   unfold h
   rw [inner_sub_left,real_inner_self_eq_norm_sq]
   rw [norm_sub_sq_real] at hpos
   linarith only [hpos,pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
 obtain ⟨u,hu,hslope⟩:=Finset.exists_min_image s (fun v=>j v/ -h v) hs
 let m:=j u/ -h u
 let y (v):=j v-m*(-h v)
 have hu0:y u=0:=
   sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
 obtain ⟨a,ha,ha'⟩:=Finset.exists_max_image (s.filter (fun v=>y v=0)) h
   ⟨u,Finset.mem_filter.mpr ⟨hu,hu0⟩⟩
 obtain ⟨has,hya⟩:=Finset.mem_filter.mp ha
 have nz: ‖z‖ ≠0:=norm_ne_zero_iff.mpr (by intro e;simpa [h,e] using hn a has)
 let x (t:ℝ):=(t/h a)•(a-z)+z
 have hx (t):h (x t)= t:=by
   unfold h x
   rw [add_sub_cancel_right,real_inner_smul_left]
   exact div_mul_cancel₀ _ (hn a has).ne
 have x0:x 0=z:=by simp [x]
 refine ⟨⟨h,y, ?_,x,hx, ?_,h a, ?_, ?_, ?_⟩,hn a has,x0⟩
 · intro g
   refine ⟨(⟪z,g⟫ -m* ⟪orth z,g⟫)/ ‖z‖^2, ⟪orth z,g⟫ / ‖z‖^2, ⟪z,g⟫,fun v=> ?_⟩
   unfold y j h
   have e:=projection (v-z) g z
   rw [inner_sub_left] at e
   field_simp
   linarith only [e]
 · intro t
   have eq:y (x t)= t/h a*y a:=by
     unfold y j h x
     rw [add_sub_cancel_right,real_inner_smul_left,real_inner_smul_left]
     ring
   rw [eq,hya,mul_zero]
 · simpa [x,(hn a has).ne]
 · exact fun v hv=>sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
 · exact fun v hv e=>ha' v (Finset.mem_filter.mpr ⟨hv,e⟩)
namespace Frame
variable (k:Frame s)
def slope (b:Plane) (t:ℝ):=(k.h b-t)/k.y b
def win (b:Plane):Set ℝ:=
 {t | ∀c∈ s,0<k.y c→0<k.y b∧k.slope c t≤k.slope b t}
lemma closed_win (b:Plane):IsClosed (k.win b):=by
 unfold win
 simp only [Set.ofPred_forall]
 refine isClosed_iInter (fun c=>isClosed_iInter (fun _=>isClosed_iInter (fun _=> ?_)))
 by_cases h:0<k.y b
 · simp only [h,true_and]
   unfold slope
   exact isClosed_le (by fun_prop) (by fun_prop)
 · simp [h]
lemma cover (t:ℝ): ∃b∈ s,t∈k.win b:=by
 by_cases h:(s.filter (fun b=>0<k.y b)).Nonempty
 · obtain ⟨b,hb,hw⟩:=Finset.exists_max_image _ (fun b=>k.slope b t) h
   obtain ⟨hs,hp⟩:=Finset.mem_filter.mp hb
   exact ⟨b,hs,fun c hc hg=>⟨hp,hw _ (Finset.mem_filter.mpr ⟨hc,hg⟩)⟩⟩
 · exact ⟨_,k.contact,fun c hc hg=>(h ⟨c,Finset.mem_filter.mpr ⟨hc,hg⟩⟩).elim⟩
lemma max_diff {a b c m:ℝ} (hm:b≤ m) (hc:a≤ max c m)
 (h:a<c→b<c→m≤ max a b):
 max c m-max a m= max a (max b c)-max a b:=by grind
lemma increment {t u:ℝ} (ht:k.start≤ t) (hu:t<u)
   {b:Plane} (hb:b∈ s) (htb:t∈k.win b) (hub:u∈k.win b) (g:Plane):
   support (insert (k.x u) s) g-support (insert (k.x t) s) g=
     support {k.x t,b,k.x u} g-support {k.x t,b} g:=by
 have hs:s.Nonempty:=⟨_,hb⟩
 obtain ⟨r,q,p,hg⟩:=k.repr g
 have he (z): ⟪k.x z,g⟫ =r*z+p:=by rw [hg,k.hx,k.yx,mul_zero,add_zero]
 simp only [ins hs,ins (Finset.insert_nonempty ..),ins (Finset.singleton_nonempty _),
   support_one]
 refine max_diff (le_support hb g) ?_ ?_
 · rcases le_total 0 r with hr|hr
   · rw [he,he]
     exact le_max_of_le_left (by gcongr)
   · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
     rw [he,he]
     linarith only [mul_le_mul_of_nonpos_left ht hr]
 intro htu hbu
 have hr:0≤r:=by
   rw [he,he] at htu
   by_contra! hr
   linarith only [htu,mul_le_mul_of_nonpos_left hu.le hr.le]
 rw [support,dite_eq_left hs]
 refine Finset.sup'_le _ _ (fun c hc=> ?_)
 rcases (k.above c hc).eq_or_lt with hz|hp
 · refine le_max_of_le_left ?_
   rw [he,hg, ←hz]
   linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
 have hb' :=(htb _ hc hp).1
 have proj {z:ℝ} (hz:z∈k.win b):
     (⟪c,g⟫ - ⟪k.x z,g⟫)*k.y b≤(⟪b,g⟫ - ⟪k.x z,g⟫)*k.y c:=by
   rw [he,hg,hg]
   linarith only [mul_le_mul_of_nonneg_left
     ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
 rcases le_total ⟪b,g⟫ ⟪k.x t,g⟫ with h|h
 · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
   linarith only [proj htb,mul_le_mul_of_nonneg_right h hp.le]
 · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
   rcases le_total (k.y b) (k.y c) with h'|h'
   · linarith only [proj hub,mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
   · linarith only [proj htb,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
end Frame
structure Step (s t:Finset Plane) (a b c:Plane):Prop where
 left:a∈ s
 right:b∈ s
 fresh:c∉ s
 ne:t.Nonempty
 sub:t⊆ insert c s
 exact_gain:width t-width s= perim3 a b c-dist a b
inductive Chain:Finset Plane→Finset Plane→ℕ→Prop where
 | refl (s n):Chain s s n
 | cons {s t u a b c n}:Step s t a b c→Chain t u n→Chain s u (n+1)
namespace Frame
variable (k:Frame s)
def stage (t:ℝ):=insert (k.x t) s
lemma step {t u:ℝ} (ht:k.start≤ t) (hu:t<u)
  {b:Plane} (hb:b∈ s) (htb:t∈k.win b) (hub:u∈k.win b):
  Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
 left:=Finset.mem_insert_self ..
 right:=Finset.mem_insert_of_mem hb
 fresh:=by
  intro h
  rcases Finset.mem_insert.mp h with he|hm
  · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
  · have hn:=k.nearest _ hm (k.yx _)
    rw [k.hx] at hn
    exact hu.not_ge (hn.trans ht)
 ne:=Finset.insert_nonempty ..
 sub:=Finset.insert_subset_insert _ (Finset.subset_insert ..)
 exact_gain:=by
  rw [←width_triangle, ←width_pair]
  simp only [width_eq, ←mul_sub, ←integral_sub (integrable _) (integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))
lemma chain {t r:ℝ} (ht:k.start≤ t) (hr:t≤r)
  {F:Finset Plane} (hf:F⊆ s)
  (hc: ∀z∈ Set.Ioc t r, ∃b∈ F,z∈k.win b):
  Chain (k.stage t) (k.stage r) F.card:=by
 induction F using Finset.strongInductionOn generalizing t with
 | _ F ih=>
  rcases hr.eq_or_lt with rfl|hlt
  · exact .refl ..
  have hfreq: ∃ᶠ z in 𝓝[>] t, ∃b:F,z∈k.win b:=
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz=>by
      obtain ⟨b,hb,hz⟩:=hc z hz
      exact ⟨⟨b,hb⟩,hz⟩
  obtain ⟨⟨b,hb⟩,hfreq'⟩:=frequently_exists.mp hfreq
  have htb:t∈k.win b:=
    (k.closed_win b).mem_of_frequently_of_tendsto (f:=id) hfreq'
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨u,⟨hu,hub⟩,hmax⟩:=(isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
    ⟨t,⟨le_rfl,hr⟩,htb⟩
  obtain ⟨z,hz,hzr⟩:=(hfreq'.and_eventually
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
  have htu:=hzr.1.trans_le (hmax ⟨⟨hzr.1.le,hzr.2⟩,hz⟩)
  rw [←Finset.card_erase_add_one hb]
  refine .cons (k.step ht htu (hf hb) htb hub)
    (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
      ((Finset.erase_subset ..).trans hf) ?_)
  rintro y ⟨hy,hy'⟩
  obtain ⟨c,hc,hcy⟩:=hc y ⟨htu.trans hy,hy'⟩
  refine ⟨c,Finset.mem_erase.mpr ⟨?_,hc⟩,hcy⟩
  rintro rfl
  exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le,hy'⟩,hcy⟩)
end Frame
theorem chain {z:Plane} (hs:s.Nonempty) (hm: ∀v∈ s, ‖v‖ ≤ ‖z‖):
   Chain s (insert z s) s.card:=by
 by_cases hz:z∈ s
 · rw [Finset.insert_eq_of_mem hz]
   exact .refl ..
 obtain ⟨k,hk,e⟩:=frame hs hz hm
 simpa only [Frame.stage,Finset.insert_eq_of_mem k.contact,e] using
   k.chain le_rfl hk.le (F:=s) (by rfl) (fun u _=>k.cover u)
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A:Type} [Field A] {I:Type*} {F:I→Type} [∀i,Field (F i)]
structure Model (l:Filter I) (φ: ∀i,A→F i):Prop where
 zero: ∀ᶠ i in l,φ i 0=0
 one: ∀ᶠ i in l,φ i 1=1
 add (x y:A): ∀ᶠ i in l,φ i (x+y)= φ i x+ φ i y
 mul (x y:A): ∀ᶠ i in l,φ i (x*y)= φ i x* φ i y
variable {l:Filter I} {φ: ∀i,A→F i}
variable {S X Y:Type} {W:Finset S→ℝ}
namespace Model
variable (m:Model l φ)
include m
lemma sum {J:Type*} (s:Finset J) (f:J→A):
  ∀ᶠ i in l,φ i (∑j∈ s,f j)= ∑j∈ s,φ i (f j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using m.zero
 | insert a s ha ih=>
  filter_upwards [ih,m.add (f a) (∑j∈ s,f j)] with i hi h
  rw [Finset.sum_insert ha,Finset.sum_insert ha,h,hi]
lemma prod {J:Type*} (s:Finset J) (f:J→A):
  ∀ᶠ i in l,φ i (∏j∈ s,f j)= ∏j∈ s,φ i (f j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using m.one
 | insert a s ha ih=>
  filter_upwards [ih,m.mul (f a) (∏j∈ s,f j)] with i hi h
  rw [Finset.prod_insert ha,Finset.prod_insert ha,h,hi]
lemma eq_zero (x:A): ∀ᶠ i in l,φ i x=0↔x=0:=by
 rcases eq_or_ne x 0 with rfl | hx
 · simpa using m.zero
 filter_upwards [m.mul x x⁻¹,m.one] with i h h1
 rw [mul_inv_cancel₀ hx,h1] at h
 exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx
lemma comp_zero: ∀ᶠ i in l,φ i∘(0:X→A)=0:=
 m.zero.mono fun _ h=>funext fun _=>h
lemma pure [Finite X] {L:Layout S X} {T:X→A} (h:L.Pure T):
  ∀ᶠ i in l,L.Pure (φ i∘T):=by
 obtain ⟨s,c,f,hf,h⟩:=h
 have eqn (x:X): ∀ᶠ i in l,φ i (T x)= φ i c* ∏a∈ s,φ i (f a x):=by
  filter_upwards [m.mul c (∏a∈ s,f a x),m.prod s (fun a=>f a x)] with i h₁ h₂
  rw [h,h₁,h₂]
 filter_upwards [eventually_all.mpr eqn] with i hi
 exact ⟨s,φ i c,fun a x=>φ i (f a x),
  fun a x y e=>congrArg (φ i) (hf a x y e),hi⟩
lemma transfer [Fintype X] [Finite Y] {T:X→A} {U:Y→A} {f:X×Y→A}
  (h: ∀y,U y= ∑x,T x*f (x,y)):
  ∀ᶠ i in l, ∀y,φ i (U y)= ∑x,φ i (T x)* φ i (f (x,y)):=by
 rw [eventually_all]
 intro y
 filter_upwards [m.sum Finset.univ (fun x=>T x*f (x,y)),
  eventually_all.mpr fun x=>m.mul (T x) (f (x,y))] with i h₁ h₂
 simp only [h,h₁,h₂]
end Model
def Tracks (l:Filter I) (φ: ∀i,A→F i)
  (w: ∀i,AbsoluteValue (F i) ℝ) (v:AbsoluteValue A ℝ):Prop:=
 ∀x, ∀ᶠ i in l,w i (φ i x)=v x
variable {v:AbsoluteValue A ℝ} {w: ∀i,AbsoluteValue (F i) ℝ}
lemma Tracks.all (h:Tracks l φ w v) [Finite X] (T:X→A):
  ∀ᶠ i in l, ∀x,w i (φ i (T x))=v (T x):=
 eventually_all.mpr fun x=>h (T x)
namespace Model
lemma tracks_triv (m:Model l φ):
  Tracks l φ (fun _=>trivAV _) (trivAV A):=by
 intro x
 filter_upwards [m.eq_zero x] with i h
 rw [trivAV_apply,trivAV_apply]
 classical
 exact if_congr h rfl rfl
lemma track_of_stable [l.NeBot] (m:Model l φ)
   (h: ∀x, ∃a, ∀ᶠ i in l,w i (φ i x)=a):
   ∃v,Tracks l φ w v:=by
 choose f hf using h
 refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩,hf⟩
 · intro x y
   obtain ⟨i,hx,hy,hxy,e⟩:=((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
   rw [←hxy, ←hx, ←hy,e,map_mul]
 · intro x
   obtain ⟨i,hi⟩:=(hf x).exists
   change 0≤ f x
   rw [←hi]
   exact (w i).nonneg _
 · intro x
   obtain ⟨i,hi,e⟩:=((hf x).and (m.eq_zero x)).exists
   change f x=0↔_
   rw [←hi,(w i).eq_zero,e]
 · intro x y
   obtain ⟨i,hx,hy,hxy,e⟩:=((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
   change f (x+y)≤ f x+f y
   rw [←hxy, ←hx, ←hy,e]
   exact (w i).add_le _ _
def flexPrice [l.NeBot] (m:Model l φ) (tr:Tracks l φ w v)
  (P: ∀i,FlexPrice S (w i))
  (p: ∀{X:Type} [Finite X],Layout S X→(X→A)→WithBot ℝ)
  (hp: ∀{X:Type} [Finite X] (L:Layout S X) (T:X→A),
    Tendsto (fun i=>(P i).val L (φ i∘T)) l (𝓝 (p L T))):
  FlexPrice S v where
 val:=p
 ultra x y:=by
  obtain ⟨i,hx,hy,hxy,e⟩:=((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
  rw [←hxy, ←hx, ←hy,e]
  exact (P i).ultra _ _
 val_eq_bot:=by
  intro X _ L T
  constructor
  · intro hb
    funext x
    have h:logBot (v (T x))≤ p L T:=by
     refine ge_of_tendsto (hp L T) ?_
     filter_upwards [tr (T x)] with i hi
     rw [←hi]
     exact (P i).entry_le_val L (φ i∘T) x
    simpa [hb,logBot] using h
  · rintro rfl
    exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
     (m.comp_zero.mono fun i hi=>(P i).val_eq_bot.mpr hi)
 val_tmul:=by
  intro X Y _ _ L M T U
  refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
  filter_upwards [eventually_all.mpr fun z:X×Y=>m.mul (T z.1) (U z.2)] with i hi
  have he:φ i∘tmul T U= tmul (φ i∘T) (φ i∘U):=funext hi
  rw [he,(P i).val_tmul]
 val_smul L c T:=by
  refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
  filter_upwards [tr c,eventually_all.mpr fun x=>m.mul c (T x)] with i hi h
  have he:φ i∘(c•T)= φ i c•(φ i∘T):=funext h
  rw [he,(P i).val_smul,hi]
 mono_kernel:=by
  intro X Y _ _ L M T U f hf hv h
  refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
  filter_upwards [m.pure hf,tr.all f,m.transfer h] with i hi htr h'
  exact (P i).mono_kernel hi (fun z=>(htr z).le.trans (hv z)) h'
end Model
def Converges (l:Filter I) (φ: ∀i,A→F i)
  (P: ∀i,FlexPrice S (w i)) (Q:FlexPrice S v):Prop:=
 ∀{X:Type} [Finite X] (L:Layout S X) (T:X→A),
  Tendsto (fun i=>(P i).val L (φ i∘T)) l (𝓝 (Q.val L T))
lemma Converges.real {P: ∀i,FlexPrice S (w i)} {Q:FlexPrice S v}
   (h:Converges l φ P Q) (m:Model l φ)
   [Finite X] (L:Layout S X) (T:X→A):
   Tendsto (fun i=>(P i).real L (φ i∘T)) l (𝓝 (Q.real L T)):=by
 rcases eq_or_ne T 0 with rfl | hn
 · refine tendsto_const_nhds.congr' ((m.comp_zero (X:=X)).mono fun i hi=> ?_)
   simp [hi]
 rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ←Q.val_eq_real _ hn]
 obtain ⟨x,hx⟩:=Function.ne_iff.mp hn
 refine (h L T).congr' ((m.eq_zero (T x)).mono fun i hi=>(P i).val_eq_real _ ?_)
 exact Function.ne_iff.mpr ⟨x,hi.not.mpr hx⟩
namespace Model
theorem price_limit [Nonempty S] {u:Ultrafilter I} (m:Model u φ)
  (tr:Tracks u φ w v) (P: ∀i,Price W (w i)):
  ∃Q:Price W v,Converges u φ (fun i=>(P i).toFlexPrice) Q.toFlexPrice:=by
 classical
 let p {X:Type} [Finite X] (L:Layout S X) (T:X→A):=
  limUnder u fun i=>(P i).val L (φ i∘T)
 have hp {X:Type} [Finite X] (L:Layout S X) (T:X→A):
   Tendsto (fun i=>(P i).val L (φ i∘T)) u (𝓝 (p L T)):=by
  apply tendsto_nhds_limUnder
  let s:=insert (Classical.arbitrary S) L.finite_supp.toFinset
  have hs:s.Nonempty:=Finset.insert_nonempty ..
  have hL:L.supp⊆ s:=by simp [s]
  obtain ⟨b,hb⟩:=(Set.finite_range (fun x=>logBot (v (T x)))).bddAbove
  let B:=b+ ↑(W s*Real.log (Nat.card X))
  let g i:=(P i).val L (φ i∘T)
  have he: ∀ᶠ i in u,g i∈ Set.Icc ⊥ B:=by
   filter_upwards [tr.all T] with i hi
   exact ⟨bot_le,(P i).val_le_of_entry_le hs hL (fun x=>
    hb ⟨x,congrArg logBot (hi x).symm⟩)⟩
  obtain ⟨a,_,ha⟩:=isCompact_Icc.ultrafilter_le_nhds (u.map g)
   (le_principal_iff.mpr he)
  exact ⟨a,ha⟩
 obtain ⟨i₀,_⟩:=(u:Filter I).eventually_true.exists
 refine ⟨{
  toFlexPrice:=m.flexPrice tr (fun i=>(P i).toFlexPrice) p hp
  width_nonneg:=(P i₀).width_nonneg
  width_singleton:=(P i₀).width_singleton
  direct:= ?_
 },hp⟩
 intro X J _ _ s L T hs hL hT
 have hc:=continuous_soft (I:=J) ((P i₀).width_nonneg _ hs)
 refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑j,T j))
  ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j=>hp L (T j))) ?_
 filter_upwards [m.zero,eventually_all.mpr fun x=>m.sum Finset.univ (fun j=>T j x)]
  with i hi hsum
 have he:φ i∘(∑j,T j)= ∑j,φ i∘T j:=funext fun x=>by simp [hsum]
 rw [he]
 exact (P i).direct hs hL (fun a ha j k x y h hx hy=>
  hT a ha j k x y h (fun e=>hx (by simp [e,hi])) (fun e=>hy (by simp [e,hi])))
theorem cold_limit {u:Ultrafilter I} (m:Model u φ) (P: ∀i,ColdPrice (F i)):
  ∃Q:ColdPrice A,Converges u φ (fun i=>(P i).toFlexPrice) Q.toFlexPrice:=by
 obtain ⟨Q,hQ⟩:=m.price_limit m.tracks_triv fun i=>(P i).toPrice
 refine ⟨⟨Q, ?_⟩,hQ⟩
 intro X _ L T a ha
 exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
  (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
  (.of_forall fun i=>(P i).hom _ _ ha)
end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
lemma exists_split {S X:Type} [Finite X] [Nonempty X] (L:Layout S X) (i:S):
   ∃(A Y:Type) (_:Finite A) (_:Finite Y) (_:Nonempty A)
    (R:Layout S Y) (e:X≃A×Y),Nat.card (L.Leg i)=Nat.card A∧i∉R.supp∧
    L=((atom i A).prod R).comap e:=by
 classical
 let R:=pi fun j:{j // j≠i}=>atom j.val (L.Leg j)
 let e:=L.legEquiv.trans (Equiv.piSplitAt i _)
 refine ⟨_,_,inferInstance, ?_,inferInstance,R,e,rfl, ?_, ?_⟩
 · exact Finite.of_surjective (Prod.snd∘e) (Prod.snd_surjective.comp e.surjective)
 · rintro ⟨x,y,h⟩
   exact h fun j hij=>(j.property hij.symm).elim
 · apply (local_equiv_iff _).mp
   exact Local.prod (L.at_coord i).local_atom (local_pi fun j=>(L.at_coord j).local_atom)
lemma sum_log_card_leg {S X:Type} [Finite X] (L:Layout S X):
  ∑i∈L.finite_supp.toFinset,Real.log (Nat.card (L.Leg i))=Real.log (Nat.card X):=by
 cases isEmpty_or_nonempty X with
 | inl h=>
  have:L.finite_supp.toFinset= ∅ :=Finset.eq_empty_of_forall_notMem fun i hi=>
    let ⟨x,_⟩:=L.finite_supp.mem_toFinset.mp hi;isEmptyElim x
  simp [this]
 | inr h=>
  let e:=L.legEquivOn L.finite_supp.toFinset (by simp)
  rw [←Finset.sum_attach,Finset.attach_eq_univ,Nat.card_congr e,
    Nat.card_pi,Nat.cast_prod,Real.log_prod]
  · rfl
  intro i _
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
lemma map_const {S I X:Type} (L:Layout S X) (a:I):
  L.map (fun _=>a)=atom a X:=by
 apply Layout.ext;intro b x y
 exact ⟨fun h e=>L.separate fun s=>h s e.symm,
  fun h z e=>by rw [h e.symm];exact L.refl z y⟩
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)
variable {S I K X Y:Type} [Field K] [Finite X] [Finite Y]
 {W:Finset S→ℝ} {v:AbsoluteValue K ℝ} (p:Price W v)
private lemma via_wire (L:Layout S Y) (T:X×Y→K) (a b:S):
  p.val ((atom b X).prod L) T≤
   p.val ((atom a X).prod L) T+p.val (Layout.wire a b X) (wire X K):=by
 classical
 cases nonempty_fintype X
 rw [←p.val_tmul]
 exact p.val_le_of_pull_contract (atom a X)
  (fun q=>((q.2,q.1.2),(q.2,q.1.1))) (fun _=>1)
  (fun _ _ _ h=>⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
  (fun _=>by simp [wire])
lemma real_on_comap (L:Layout S X) (e:Y≃X) (T:Y→K):
  p.real (L.comap e) T= p.real L (T∘e.symm):=by
 simpa [Function.comp_def] using p.real_comap L (T∘e.symm) e
private lemma log_card_nonneg (X:Type):0≤Real.log (Nat.card X):=by
 by_cases h:Nat.card X=0
 · simp [h]
 exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
section general
variable [DecidableEq S]
lemma move_leg_left (L:Layout S Y) (T:X×Y→K) (a b:S):
   |p.real ((atom a X).prod L) T-p.real ((atom b X).prod L) T| ≤
    W {a,b}*Real.log (Nat.card X):=by
 by_cases hT:T=0
 · rw [hT,p.real_zero,p.real_zero,sub_self,abs_zero]
   exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
 have:Nonempty X:=⟨(Function.ne_iff.mp hT).choose.1⟩
 have h (c d:S):
    p.real ((atom d X).prod L) T-p.real ((atom c X).prod L) T≤
    W {c,d}*Real.log (Nat.card X):=by
   rw [sub_le_iff_le_add', ←WithBot.coe_le_coe,WithBot.coe_add, ←p.val_eq_real _ hT,
    ←p.val_eq_real _ hT, ←p.val_wire]
   exact p.via_wire L T c d
 exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm];exact h ..,h ..⟩
lemma move_leg (L:Layout S X) (T:X×Y→K) (a b:S):
  |p.real (L.prod (atom a Y)) T-p.real (L.prod (atom b Y)) T| ≤
   W {a,b}*Real.log (Nat.card Y):=by
 have h c:L.prod (atom c Y)=((atom c Y).prod L).comap (Equiv.prodComm ..):=by
  apply Layout.ext;intros;exact and_comm
 rw [h,p.real_on_comap,h,p.real_on_comap]
 exact p.move_leg_left ..
lemma move_one (L:Layout I X) (T:X→K) (f g:I→S) (i:I)
  (h: ∀j≠i,f j= g j):
  |p.real (L.map f) T-p.real (L.map g) T| ≤
   W {f i,g i}*Real.log (Nat.card (L.Leg i)):=by
 cases isEmpty_or_nonempty X with
 | inl hX=>
  rw [show T=0 from funext fun x=>isEmptyElim x,p.real_zero,p.real_zero,sub_self,abs_zero]
  exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
 | inr hX=>
  obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩:=L.exists_split i
  rw [hA,hL]
  have hfg:R.map f=R.map g:=
   R.map_congr fun j hj=>h j (ne_of_mem_of_not_mem hj hR)
  simp only [Layout.map_comap,Layout.map_prod,Layout.map_atom,p.real_on_comap,hfg]
  exact p.move_leg_left ..
lemma move_on (L:Layout I X) (T:X→K) (f g:I→S) (s:Finset I)
  (h: ∀i∈L.supp,i∉ s→f i= g i):
  |p.real (L.map f) T-p.real (L.map g) T| ≤
    ∑i∈ s,W {f i,g i}*Real.log (Nat.card (L.Leg i)):=by
 classical
 induction s using Finset.induction_on generalizing f with
 | empty=>
  rw [L.map_congr (fun i hi=>h i hi (by simp)),sub_self,abs_zero,Finset.sum_empty]
 | @insert i s hi ih=>
  let k:=Function.update f i (g i)
  have ki:k i= g i:=Function.update_self ..
  have ko: ∀j≠i,f j=k j:=fun _ h=>(Function.update_of_ne h ..).symm
  have h' : ∀j∈L.supp,j∉ s→k j= g j:=by
    intro j hj hn
    obtain rfl|hne:=eq_or_ne j i
    · exact ki
    rw [←ko _ hne]
    exact h _ hj (by simpa [hne])
  rw [Finset.sum_insert hi]
  refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
  · rw [←ki];exact p.move_one L T f k i ko
  · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj=>
      by rw [←ko _ (ne_of_mem_of_not_mem hj hi)])
lemma move (L:Layout I X) (T:X→K) (f g:I→S):
  |p.real (L.map f) T-p.real (L.map g) T| ≤
   ∑i∈L.finite_supp.toFinset,W {f i,g i}*Real.log (Nat.card (L.Leg i)):=
 p.move_on L T f g _ fun _ hi hn=>
  (hn (L.finite_supp.mem_toFinset.mpr hi)).elim
lemma move_le (L:Layout I X) (T:X→K) (f g:I→S)
  {d:ℝ} (hd: ∀i∈L.supp,W {f i,g i}≤d):
  |p.real (L.map f) T-p.real (L.map g) T| ≤d*Real.log (Nat.card X):=by
 rw [←L.sum_log_card_leg,Finset.mul_sum]
 exact (p.move ..).trans <| Finset.sum_le_sum fun i hi=>
  mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)
end general
lemma continuous_real_map (p:PlanePrice v) (L:Layout I X) (T:X→K):
  Continuous fun f=>p.real (L.map f) T:=by
 classical
 apply continuous_iff_continuousAt.mpr
 intro g
 apply tendsto_iff_dist_tendsto_zero.mpr
 simp only [Real.dist_eq]
 refine squeeze_zero (fun _=>abs_nonneg _) (fun f=>p.move L T f g) ?_
 simp only [Flat.Cap.width_pair]
 have h:Continuous fun f:I→Plane=>
   ∑i∈L.finite_supp.toFinset,dist (f i) (g i)*Real.log (Nat.card (L.Leg i)):=by
  fun_prop
 simpa using h.tendsto g
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Filter Set
open scoped Topology
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
lemma moments:FinMoments K:=by
 intro s hs;rw [moment_form K hs];exact ENNReal.ofReal_lt_top
lemma moment_pos {s:ℝ} (hs:1< s):0< moment K s:=by
 rw [moment_form K hs]
 exact ENNReal.ofReal_pos.mpr
  (mul_pos (infFactor_pos K (zero_lt_one.trans hs)) (Real.exp_pos _))
lemma moment_real {s:ℝ} (hs:1< s):
  (moment K s).toReal= infFactor K s*Real.exp (logits K s).re:=by
 rw [moment_form K hs,ENNReal.toReal_ofReal]
 exact mul_nonneg (infFactor_pos K (zero_lt_one.trans hs)).le (Real.exp_pos _).le
lemma pole_positive:0< pole K:=
 pole_pos K (moments K 2 (by norm_num)) (moment_pos K (by norm_num))
lemma xi_entire:Differentiable ℂ (xi K):=entire_xi K (moments K)
structure Jet (f:ℂ→ℂ) (v s:ℂ):Prop where
 nz:f s≠0
 hd:HasDerivAt f (f s*v) s
namespace Jet
variable {f g:ℂ→ℂ} {s a b:ℂ}
lemma mul (hf:Jet f a s) (hg:Jet g b s):Jet (fun z↦f z*g z) (a+b) s:=
 ⟨mul_ne_zero hf.nz hg.nz,(hf.hd.mul hg.hd).congr_deriv (by ring)⟩
lemma const (c:ℂ) (hc:c≠0):Jet (fun _↦c) 0 s:=
 ⟨hc,(hasDerivAt_const s c).congr_deriv (by simp)⟩
lemma pow (hf:Jet f a s) (n:ℕ):Jet (fun z↦f z^n) (n*a) s:=by
 induction n with
 | zero=>simpa using const (s:=s) _ one_ne_zero
 | succ n ih=>
  simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul hf
lemma of_exp (hf:HasDerivAt f a s):Jet (fun z↦exp (f z)) a s:=
 ⟨exp_ne_zero _,hf.cexp⟩
lemma of_deriv (hf:HasDerivAt f a s) (hne:f s≠0):Jet f (a/f s) s:=
 ⟨hne,hf.congr_deriv (by field_simp)⟩
lemma congr (hf:Jet f a s) (e:g=ᶠ[𝓝 s] f):Jet g a s:=
 ⟨e.self_of_nhds.trans_ne hf.nz,by rw [e.self_of_nhds];exact hf.hd.congr_of_eventuallyEq e⟩
lemma logDeriv_eq (hf:Jet f a s):logDeriv f s=a:=by
 rw [logDeriv_apply,hf.hd.deriv,div_eq_iff hf.nz,mul_comm]
end Jet
def regular (s:ℂ):=
 s*(exp (C K*s)*(Gamma (s/k K)/2)^copies K)
variable {s:ℂ}
lemma regular_jet (hs:0< s.re):
   Jet (regular K) (1/s+(C K+d K/2*digamma (s/k K))) s:=by
 have hsn:s≠0:=fun e↦(by simp [e] at hs)
 have hsk:0<(s/(k K:ℂ)).re:=by
   simp
   exact div_pos hs (OAI_S2Pin.NumberTheory.RankCircuits.Zeta.k_pos K)
 refine (Jet.of_deriv (hasDerivAt_id' s) hsn).mul (Jet.mul ?_ ?_)
 · exact Jet.of_exp (((hasDerivAt_id' s).const_mul _).congr_deriv (mul_one _))
 have hd:=differentiableAt_Gamma (s/k K) fun m e↦by
   rw [e,neg_re,natCast_re] at hsk
   exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hsk
 have hn:=Gamma_ne_zero_of_re_pos hsk
 have h:=hd.hasDerivAt.comp s ((hasDerivAt_id' s).div_const (k K:ℂ))
 have hk:(k K:ℂ)≠0:=by exact_mod_cast (OAI_S2Pin.NumberTheory.RankCircuits.Zeta.k_pos K).ne'
 have hc:=congrArg ofReal (copies_eq K)
 push_cast at hc
 convert! (Jet.of_deriv (h.div_const 2) (div_ne_zero hn (by norm_num))).pow (copies K) using 1
 rw [digamma_def,logDeriv_apply,hc]
 simp only [Function.comp_apply]
 field_simp
def form (s:ℂ):=
 regular K s*(s-1)*exp (logits K s)
def formGrad (s:ℂ):=
 1/s+(C K+d K/2*digamma (s/k K))+1/(s-1)-pitch K s
lemma form_jet (hs:1< s.re):
  Jet (form K) (formGrad K s) s:=by
 have hne:s≠1:=fun e↦(by simp [e] at hs)
 exact ((regular_jet K (zero_lt_one.trans hs)).mul (Jet.of_deriv
  ((hasDerivAt_id' s).sub_const 1) (sub_ne_zero.mpr hne))).mul (Jet.of_exp (deriv_logits K hs))
lemma axis_freq (P:ℂ→Prop) (x:ℝ) (h: ∀y:ℝ,x<y→P y):
  ∃ᶠ s in 𝓝[≠] (x:ℂ),P s:=by
 have ht:Tendsto ofReal (𝓝[>] x) (𝓝[≠] (x:ℂ)):=
  tendsto_nhdsWithin_iff.mpr
   ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
     (eventually_mem_nhdsWithin).mono (fun _ hy↦ofReal_injective.ne (ne_of_gt hy))⟩
 intro hn
 obtain ⟨y,hy,hny⟩:=((eventually_mem_nhdsWithin).and (ht.eventually hn)).exists
 exact hny (h y hy)
lemma formula (hs:1< s.re):xi K s= form K s:=by
 have hd:DifferentiableOn ℂ (form K) {z | 1<z.re}:=
  fun z hz↦(form_jet K hz).hd.differentiableAt.differentiableWithinAt
 have h2:1<((2:ℝ):ℂ).re:=by norm_num
 refine ((xi_entire K).differentiableOn.analyticOnNhd
  (DirSeries.half_open 1)).eqOn_of_preconnected_of_frequently_eq
   (hd.analyticOnNhd (DirSeries.half_open 1)) (DirSeries.half_conn 1)
   (z₀:=((2:ℝ):ℂ)) h2 (axis_freq _ 2 ?_) hs
 intro y hy
 have hy' :1<y:=by linarith only [hy]
 rw [OAI_S2Pin.NumberTheory.RankCircuits.Zeta.xi_real K (moments K) hy',moment_real K hy',infFactor,form,regular]
 push_cast
 rw [(sum_real_logits K hy').2, ←Gamma_ofReal]
 push_cast
 ac_rfl
lemma xi_jet (hs:1< s.re):Jet (xi K) (formGrad K s) s:=
 (form_jet K hs).congr (by
  filter_upwards [(DirSeries.half_open 1).mem_nhds hs] with z hz using formula K hz)
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Sharp
variable {K:Type} [Field K] [NumberField K] {S:Scene} {P:Setup K S} {c d:ℝ}
theorem toll_log (b:Band) (r:b.b≤2*b.a):0≤Real.log (2/b.ell):=by
 apply Real.log_nonneg
 rw [le_div_iff₀ b.ell_pos,one_mul]
 exact (Real.log_le_self (div_pos b.pos' b.pos).le).trans ((div_le_iff₀ b.pos).mpr r)
theorem toll (p:Packets P c) (h:c≤d):Packets P d where
 branch i b r m pm w pw B n s g pg:=by
  obtain ⟨x,u,v,t,k⟩:=p.branch i b r m pm w pw B n s g pg
  refine ⟨x,u,v,t,k.trans ?_⟩
  have:=b.mu_pos;have:=b.ell_pos
  gcongr;exact toll_log b r
 allColors b r m pm _ _ base w pw B n s g pg:=by
  obtain ⟨x,u,v,t,k⟩:=p.allColors b r m pm base w pw B n s g pg
  refine ⟨x,u,v,t,k.trans ?_⟩
  have:=b.mu_pos;have:=b.ell_pos
  gcongr;exact toll_log b r
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical
variable {S K A B R Y:Type} [Field K] {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
 (p:Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
 {T:A×Y→K} {U:(A×Y)×(R×R)→K}
lemma diagram (L:Layout S Y) (x z:S) {f g:A→R→B→K}
   (hf: ∀i s k,v (f i s k)≤1) (hg: ∀j t k,v (g j t k)≤1)
   (h: ∀i y s t,U ((i,y),s,t)= ∑j,T (j,y)*(∑k,f i s k*g j t k)):
   p.val (((atom x A).prod L).prod (Layout.wire x z R)) U≤
    p.val ((atom z A).prod L) T+p.val (Layout.wire x z B) (wire B K):=by
 rw [←p.val_tmul]
 refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
   (fun q=>((q.2.1,q.1.1.2),q.2.2))
   (fun q=>f q.1.1.1 q.1.2.1 q.2.2.1*g q.2.1 q.1.2.2 q.2.2.2)
   (fun _ _ _ h=>⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
   (Layout.Pure.mul (Layout.At.pure (s:=x) ?_) (Layout.At.pure (s:=z) ?_)) ?_ ?_
 · intro q q' e;dsimp only
   rw [e.1.1.1 rfl,e.1.2.1 rfl,e.2.2.1 rfl]
 · intro q q' e;dsimp only
   rw [e.2.1 rfl,e.1.2.2 rfl,e.2.2.2 rfl]
 · intro q
   rw [map_mul]
   exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
 · rintro ⟨⟨i,y⟩,s,t⟩
   simp [h,Fintype.sum_prod_type,wire,Finset.mul_sum]
variable {X:Type} [Finite X]
lemma val_flipWire (L:Layout S X) (a b:S) (V:X×R×R→K):
  p.val (L.prod (Layout.wire a b R)) (flipWire V)=
   p.val (L.prod (Layout.wire b a R)) V:=
 p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
  (fun _ _ _ h=>⟨h.1,h.2.2,h.2.1⟩) (fun _=>rfl)
lemma real_flipWire (L:Layout S X) (a b:S) (V:X×R×R→K):
  p.real (L.prod (Layout.wire a b R)) (flipWire V)=
   p.real (L.prod (Layout.wire b a R)) V:=by
 simp only [FlexPrice.real,val_flipWire]
variable [DecidableEq S]
include p in
private lemma self (a:S):W {a,a}=0:=by simpa using p.width_singleton a
lemma move_wire (L:Layout S X) (V:X×R×R→K) (a b x z:S):
  p.real (L.prod (Layout.wire a b R)) V≤
   p.real (L.prod (Layout.wire x z R)) V+(W {a,x}+W {z,b})*log (Nat.card R):=by
 have h (x z b:S) (V:X×R×R→K):
   p.real (L.prod (Layout.wire x b R)) V-p.real (L.prod (Layout.wire x z R)) V
   ≤W {b,z}*log (Nat.card R):=by
  have ha c:L.prod (Layout.wire x c R)=
    ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm:=by
   apply Layout.ext;intros;exact and_assoc.symm
  rw [ha,ha,p.real_on_comap,p.real_on_comap]
  exact (le_abs_self _).trans (p.move_leg ..)
 have h' :=h b x a (flipWire V)
 rw [real_flipWire,real_flipWire] at h'
 rw [Finset.pair_comm z b]
 linarith only [h',h x z b V]
variable {a b:S} {c:ℝ}
lemma HasCut.pull (L:Layout S Y) (hT:T≠0) (hU:U≠0)
   (hc:HasCut v T U (W {a,b}) c) {x:S} {t:ℝ} (ht:t≤1)
   (hx:Between (fun a b=>W {a,b}) a b x t):
   let bill:=p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
    -W {a,b}*log (Nat.card R)
   bill≤ p.real ((atom x A).prod L) T∧
    bill≤ p.real ((atom b A).prod L) T+(1-t)*c:=by
 obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩:=hc
 have key (z:S):
    p.real (((atom x A).prod L).prod (Layout.wire a b R)) U≤
     p.real ((atom z A).prod L) T+W {x,z}*log (Nat.card B)
      +(W {a,x}+W {z,b})*log (Nat.card R):=by
   refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
   rw [←WithBot.coe_le_coe,WithBot.coe_add, ←p.val_eq_real _ hU,
    ←p.val_eq_real _ hT, ←p.val_wire]
   exact diagram p _ _ _ hf hg h
 dsimp only
 dsimp [Between] at hx
 constructor
 · have:=key x
   rw [self p,hx.1,hx.2] at this
   linarith only [this]
 · have:=key b
   rw [hx.1,hx.2,self p] at this
   linarith only [this,mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]
variable {M:Type}
open Function
noncomputable def placed (L:Layout (S⊕M) X) (z:M→S):=
 L.map (Sum.elim id z)
def Billable (f:(M→S)→ℝ):Prop:=
 ∃(X:Type) (_:Finite X) (L:Layout (S⊕M) X) (T:X→K) (k r:ℝ),
  0<k∧ ∀z,p.val (placed L z) T= ↑(k*f z+r)
variable {f:(M→S)→ℝ} {i:M} {L:Layout (S⊕M) Y}
 {k r ε:ℝ} {z₀:M→S}
omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi:Sum.inr i∉L.supp) (z:M→S) (b:S):
   placed L (update z i b)= placed L z:=by
 refine L.map_congr ?_
 rintro (x|j) hj
 · rfl
 · exact update_of_ne (fun (h:j= i)=>hi (h ▸ hj)) ..
lemma HasCut.expensive (hk:0<k) (hT:T≠0) (hi:Sum.inr i∉L.supp)
   (hf: ∀z,p.real ((atom (z i) A).prod (placed L z)) T=k*f z+r)
   (hc:HasCut v T U (W {a,b}) (k*c))
   (he: ↑(k*(f z₀- ε)+r+W {a,b}*log (Nat.card R))≤
    p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U):
   ∃g,Billable p g∧f z₀≤ g z₀+ ε∧Pull (fun x y=>W {x,y}) i a b c f g:=by
 have hU:U≠0:=fun h=>(WithBot.bot_lt_coe _).not_ge
   (he.trans_eq (p.val_eq_bot.mpr h))
 let L' (z:M→S):=((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
 let r' :=r+W {a,b}*log (Nat.card R)
 let g z:=(p.real (L' z) U-r')/k
 have hg z:p.real (L' z) U=k*g z+r' :=
   (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
 refine ⟨g, ?_, ?_, ?_⟩
 · refine ⟨_,inferInstance,
    ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
    U,k,r',hk,fun z=> ?_⟩
   simp only [placed,Layout.wire,Layout.map_prod,Layout.map_atom]
   change p.val (L' z) U=_
   rw [p.val_eq_real _ hU,hg]
 · rw [p.val_eq_real _ hU,WithBot.coe_le_coe] at he
   apply (mul_le_mul_iff_right₀ hk).mp
   have:=hg z₀
   unfold L' r' at this
   linarith only [he,this]
 · intro z t ht hbt
   have h₁:=hc.pull p (placed L z) hT hU ht.2 hbt
   have h₂:=hf (update z i b)
   rw [placed_update hi,update_self] at h₂
   dsimp only at h₁
   rw [hf,h₂] at h₁
   have:=hg z
   unfold L' r' at this
   constructor<;>apply (mul_le_mul_iff_right₀ hk).mp<;>linarith only [h₁.1,h₁.2,this]
lemma pull_self (hk:0<k) (hi:Sum.inr i∉L.supp)
  (hf: ∀z,p.real ((atom (z i) A).prod (placed L z)) T=k*f z+r)
  (hc:W {a,b}*log (Nat.card A)≤k*c):
  Pull (fun x y=>W {x,y}) i a b c f f:=by
 intro z t ht hx
 dsimp [Between] at hx
 refine ⟨le_rfl,(mul_le_mul_iff_right₀ hk).mp ?_⟩
 have h₁:=(abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
 have h₂:=hf (update z i b)
 rw [placed_update hi,update_self] at h₂
 rw [hf,h₂,hx.2] at h₁
 linarith only [h₁,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]
lemma split_step [Nonempty A]
   (hb:Billable p f) (hε:0< ε)
   (hk:0<k) (hi:Sum.inr i∉L.supp)
   (hf: ∀z,p.val ((atom (z i) A).prod (placed L z)) T= ↑(k*f z+r))
   (s:Finset S) (ha:a∈ s) (hb' :b∈ s)
   (hs:((atom (z₀ i) A).prod (placed L z₀)).supp⊆ s)
   (hl:W s*log 2≤k* ε) (c:ℝ):
   ∃g,Billable p g∧f z₀≤ g z₀+ ε∧
    (Pull (fun x y=>W {x,y}) i a b c f g∨Pull (fun x y=>W {x,y}) i b a (-c) f g):=by
 have hT:T≠0:=fun h=>WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
 have hr z:p.real ((atom (z i) A).prod (placed L z)) T=k*f z+r:=by
   rw [←WithBot.coe_eq_coe, ←p.val_eq_real _ hT,hf]
 rcases le_or_gt (W {a,b}*log (Nat.card A)) (k*c) with hc | hc
 · exact ⟨f,hb,le_add_of_nonneg_right hε.le,Or.inl (pull_self p hk hi hr hc)⟩
 rcases le_or_gt (W {b,a}*log (Nat.card A)) (k*(-c)) with hc' | hc'
 · exact ⟨f,hb,le_add_of_nonneg_right hε.le,Or.inr (pull_self p hk hi hr hc')⟩
 rw [Finset.pair_comm,mul_neg,neg_lt] at hc'
 obtain ⟨R,_,_,U,V,he,hU,hV⟩:=cut v T (abs_lt.mpr ⟨hc',hc⟩)
 have hw:(Layout.wire a b R).supp⊆ s:=
   (Layout.supp_prod ..).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
 have h₁:=p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
    U (flipWire V)
 rw [he,p.val_tmul,hf,p.val_wire, ←WithBot.coe_add,val_flipWire] at h₁
 have h₂:=WithBot.coe_le_coe.mpr (show
    (k*(f z₀- ε)+r+W {a,b}*log (Nat.card R))+W s*log 2≤
    k*f z₀+r+W {a,b}*log (Nat.card R) from by linarith only [hl])
 rw [WithBot.coe_add] at h₂
 rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
   with h₃ | h₃
 · obtain ⟨g,hg,he,hp⟩:=hU.expensive p hk hT hi hr h₃
   exact ⟨_,hg,he,Or.inl hp⟩
 · rw [Finset.pair_comm a b] at h₃ hV
   rw [←mul_neg] at hV
   obtain ⟨g,hg,he,hp⟩:=hV.expensive p hk hT hi hr h₃
   exact ⟨_,hg,he,Or.inr hp⟩
theorem splits:Splits (fun a b=>W {a,b}) (Billable (M:=M) p):=by
 intro f hb i a b z₀ c ε hε
 obtain ⟨X,_,L,T,k,r,hk,hf⟩:=id hb
 have:Nonempty X:=by
   have hT:T≠0:=fun h=>WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
   exact ⟨(Function.ne_iff.mp hT).choose⟩
 let s:=insert a (insert b (placed L z₀).finite_supp.toFinset)
 have ha:a∈ s:=by simp [s]
 have hs:=p.width_nonneg s ⟨a,ha⟩
 obtain ⟨n,hn⟩:=exists_nat_gt (W s*log 2/(k* ε))
 have hn₀:(0:ℝ)<n:=lt_of_le_of_lt (by positivity) hn
 have hl:W s*log 2≤(n*k)* ε:=by
   rw [mul_assoc]
   exact ((div_lt_iff₀ (by positivity)).mp hn).le
 obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩:=(L.pow n).exists_split (.inr i)
 have he z:(placed L z).pow n=
    ((atom (z i) A).prod (placed L' z)).comap e:=by
   calc
    _= placed (L.pow n) z:=(Layout.map_pi ..).symm
    _=_:=by rw [hL];simp [placed]
 cases nonempty_fintype A
 apply split_step p (T:=tpow T n∘e.symm) (r:=n*r) hb hε (mul_pos hn₀ hk) hi
   _ s ha (by simp [s]) _ hl
 · intro z
   rw [←p.val_comap _ _ e, ←he,Function.comp_assoc,Equiv.symm_comp_self,
    Function.comp_id,p.val_tpow,hf, ←WithBot.coe_nsmul,nsmul_eq_mul,mul_add, ←mul_assoc]
 · rw [←Layout.supp_comap _ e, ←he]
   intro x hx
   have:=(placed L z₀).supp_pow n hx
   simp [s,this]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Joint
variable {S M K X:Type} [DecidableEq S] [Field K] [Finite X] {W:Finset S→ℝ}
 {v:AbsoluteValue K ℝ} (p:Price W v)
theorem real_between (L:Layout M X) (T:X→K) (a b z:M→S)
   {t:ℝ} (ht:t∈ Set.Icc (0:ℝ) 1)
   (h: ∀i∈L.supp,W {a i,z i}= t*W {a i,b i}∧W {z i,b i}=(1-t)*W {a i,b i}):
   p.real (L.map z) T≤(1-t)*p.real (L.map a) T+t*p.real (L.map b) T:=by
 classical
 by_cases hT:T=0
 · simp [hT]
 have hb:Billable p (fun x=>p.real (L.map x) T):=by
   refine ⟨X,inferInstance,L.map Sum.inr,T,1,0,one_pos,fun x=> ?_⟩
   rw [one_mul,add_zero,placed, ←Layout.map_comp]
   exact p.val_eq_real _ hT
 let modify (x:M→S) (i:M):=if i∈L.supp then x i else z i
 have he x:L.map (modify x)=L.map x:=L.map_congr (fun i hi=>ite_eq_left hi)
 rw [←he a, ←he b]
 refine (splits p).joint (self p) (fun _ _=>congrArg W (Finset.pair_comm ..))
   L.finite_supp.toFinset ht ?_ ?_ hb
 · intro i
   by_cases hi:i∈L.supp
   · simpa [Between,modify,hi] using h i hi
   · simp [Between,modify,hi,p.width_singleton]
 · intro i hi
   simp only [Set.Finite.mem_toFinset] at hi
   simp [modify,hi]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
variable {K:Type} [Field K] [NumberField K] {I α:Type}
abbrev coord:=
 (RingOfIntegers.basis K).equivFun
def high (q:ℕ) (x:𝓞 K):=
 coord.symm fun i=>coord x i/q
def low (q:ℕ) (x:𝓞 K):=
 coord.symm fun i=>coord x i % q
lemma high_low (q:ℕ) (x:𝓞 K):low q x+q•high q x=x:=by
 apply coord.injective
 rw [map_add,map_nsmul,high,low,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
 ext i
 exact Int.emod_add_mul_ediv ..
lemma mod_iff {x y:𝓞 K} {q:ℕ}:
  Local.mod q x=Local.mod q y↔ ∀i,coord x i≡coord y i [ZMOD q]:=
 funext_iff.trans (forall_congr' fun _=>ZMod.intCast_eq_intCast_iff ..)
lemma mod_mul {x y:𝓞 K} {q r:ℕ} (cp:q.Coprime r)
  (h:Local.mod q x=Local.mod q y)
  (k:Local.mod r x=Local.mod r y):
  Local.mod (q*r) x=Local.mod (q*r) y:=by
 rw [mod_iff] at*
 rw [Nat.cast_mul]
 exact fun i=>(Int.modEq_and_modEq_iff_modEq_mul (by simpa)).mp ⟨h i,k i⟩
lemma low_eq {x y:𝓞 K} {q:ℕ} (h:Local.mod q x=Local.mod q y):
  low q x=low q y:=
 congrArg coord.symm (funext (mod_iff.mp h))
lemma recover {x y:𝓞 K} {q:ℕ} (h:Local.mod q x=Local.mod q y)
  (g:high q x=high q y):x=y:=
 (high_low q x).symm.trans <| by rw [low_eq h,g,high_low]
lemma low_finite (q:ℕ) (hq:0<q):(Set.range (low (K:=K) q)).Finite:=by
 have:NeZero q:=⟨hq.ne'⟩
 have h:Function.FactorsThrough (low (K:=K) q) (Local.mod q):=
  fun _ _=>low_eq
 rw [←Function.FactorsThrough.extend_comp (fun _=>(0:𝓞 K)) h]
 exact (Set.finite_range _).subset (Set.range_comp_subset_range ..)
def Safe (K:Type) [Field K] [NumberField K] (q:ℕ) (T:ℝ):Prop:=
 0<q∧ ∀(σ:Arch K) x,2*(|har σ (low q x)| +q*HR.rad K)≤T
lemma safe_exists {q:ℕ} (hq:0<q): ∃T,Safe K q T:=by
 obtain ⟨T,hT⟩:=(((Set.finite_univ (α:=Arch K)).prod
  (low_finite (K:=K) q hq)).image
   (fun z=>2*(|har z.1 z.2| +q*HR.rad K))).bddAbove
 exact ⟨T,hq,fun σ x=>hT ⟨⟨σ,_⟩,⟨trivial,⟨x,rfl⟩⟩,rfl⟩⟩
variable {q:ℕ} {T:ℝ}
lemma Safe.nn (h:Safe K q T):0≤T:=by
 apply le_trans _ (h.2 Classical.ofNonempty 0)
 exact mul_nonneg zero_le_two (add_nonneg (abs_nonneg _)
  (mul_nonneg (Nat.cast_nonneg _) (HR.rad_pos K).le))
lemma scale_guard (w T:ℝ):exp w+T≤exp (w+T*exp (-w)):=by
 rw [exp_add]
 have:=add_one_le_exp (T*exp (-w))
 rw [exp_neg] at*
 refine le_trans ?_ (mul_le_mul_of_nonneg_left this (exp_pos w).le)
 exact le_of_eq (by field_simp<;>ring)
def highs (q:ℕ) (f:α→I→𝓞 K) (a:α) (i:I):=high q (f a i)
def mods (q:ℕ) (f:α→I→𝓞 K) (a:α) (i:I):=Local.mod q (f a i)
lemma recover_many {f:α→I→𝓞 K} {x y}
  (h:mods q f x= mods q f y) (g:highs q f x=highs q f y):
  f x= f y:=
 funext fun i=>recover (congrFun h i) (congrFun g i)
variable [Fintype I] [Nonempty I] [Finite α] [Nonempty α]
lemma Safe.box (h:Safe K q T) {B W:ℝ} (hw:B+T≤exp W)
  (f:α→I→𝓞 K) (hf: ∀a i σ, |har σ (f a i)| ≤B/2):
  Config.rangeLog (highs q f)≤
   Fintype.card I*(finrank ℚ K*(W-rdLog K/2-log q)):=by
 have hq:0<(q:ℝ):=by exact_mod_cast h.1
 let s:=exp (W-log q)-2*HR.rad K
 let box:=HR.box (fun _:Arch K=>0) (fun _=>s)
 have hin: ∀a i,highs q f a i∈box:=by
  intro a i
  refine HR.mem_box.mpr fun σ=> ?_
  rw [sub_zero,highs]
  have:=congrArg (har σ) (high_low q (f a i))
  rw [map_add,map_nsmul,nsmul_eq_mul] at this
  dsimp [s]
  rw [exp_sub,exp_log hq]
  rw [le_div_iff₀ (by norm_num:(0:ℝ)<2),le_sub_iff_add_le,le_div_iff₀ hq]
  have t:(q:ℝ)* |har σ (high q (f a i))| ≤
    |har σ (f a i)| + |har σ (low q (f a i))| :=by
   rw [←abs_of_pos hq,←abs_mul]
   rw [show (q:ℝ)*har σ (high q (f a i))=
    har σ (f a i)-har σ (low q (f a i)) by linarith only [this]]
   exact abs_sub ..
  linarith only [hf a i σ,h.2 σ (f a i),t,hw]
 have ne:box.Nonempty:=⟨_,hin Classical.ofNonempty Classical.ofNonempty⟩
 have hlog:=HR.box_upper _ _ (fun _=>W-log q) ne (by intro;exact (sub_add_cancel ..).le)
 rw [Finset.sum_const,Finset.card_univ,Embeddings.card,nsmul_eq_mul] at hlog
 change log box.card≤_ at hlog
 have le:=Nat.card_le_card_of_injective
  (fun (x:Set.range (highs q f)) i=>
   (⟨x.val i,by obtain ⟨_,a,rfl⟩:=x;exact hin a i⟩: ↥box))
  (fun x y e=>Subtype.ext (funext fun i=>congrArg Subtype.val (congrFun e i)))
 rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=I),Nat.card_eq_fintype_card (α:= ↥box),
  Fintype.card_coe] at le
 have le' :=log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)
 rw [Nat.cast_pow,log_pow] at le'
 (simp only [Config.rangeLog] at*; nlinarith)
lemma Safe.rms (h:Safe K q T) (w:Arch K→ℝ)
   (f:α→I→𝓞 K) (hf: ∀a σ,RMS (fun i=>har σ (f a i)) (exp (w σ))):
   Config.rangeLog (highs q f)≤ Fintype.card I*
     ((∑σ,(w σ+T*exp (-w σ)+HR.gaussianVol-rdLog K/2))-
      finrank ℚ K*log q):=by
 have hq:0<(q:ℝ):=by exact_mod_cast h.1
 have sr:0≤T-q*HR.rad K:=by
   let σ:Arch K:=Classical.ofNonempty
   linarith only [h.2 σ 0,h.nn,abs_nonneg (har σ (low q 0))]
 have hs:=Set.finite_range (highs q f)
 unfold Config.rangeLog
 rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ hs]
 refine (HR.rms_upper _ (hs.toFinset_nonempty.mpr (Set.range_nonempty _))
   (fun σ=>(q:ℝ)⁻¹*(exp (w σ)+(T-q*HR.rad K)))
   (fun σ=>(w σ+T*exp (-w σ))-log q) ?_ ?_).trans ?_
 · intro x hx σ
   obtain ⟨a,rfl⟩:=hs.mem_toFinset.mp hx
   refine RMS.of_le_mul ((hf a σ).close (y:=fun i=>q*har σ (high q (f a i))) sr ?_)
     (inv_nonneg.mpr hq.le) ?_
   swap
   · intro i
     rw [norm_mul,Real.norm_natCast,inv_mul_cancel_left₀ hq.ne']
     exact le_rfl
   intro i
   have:=congrArg (har σ) (high_low q (f a i))
   rw [map_add,map_nsmul,nsmul_eq_mul] at this
   rw [Real.norm_eq_abs]
   rw [show (q:ℝ)*har σ (high q (f a i))-har σ (f a i)=
     -har σ (low q (f a i)) by linarith only [this],abs_neg]
   linarith only [h.2 σ (f a i),h.nn]
 · intro σ
   rw [exp_sub,exp_log hq]
   refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (scale_guard (w σ) T) hq.le)
   field_simp<;>ring
 · simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
     Finset.sum_const,Finset.card_univ,Embeddings.card,nsmul_eq_mul]
   nlinarith
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Filter DirSeries
open scoped Topology
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
private def raw (s:ℂ):=exp (logits K s)
private lemma log_sum (s:ℂ) (hs:1< s.re):
  HasSum (fun q↦lc K q*Real.exp (-s.re*q.y)*Real.cos (s.im*q.y))
   (logits K s).re:=
 (Complex.hasSum_re (abs_lc K hs).hasSum).congr_fun (fun q↦by
  simp [term,Complex.exp_re,mul_assoc])
private lemma three (x:ℝ) (hx:0<x) (z:ℂ) (hz:z.re=1):
  1≤ ‖raw K (1+x)‖ ^3* ‖raw K (z+x)‖ ^4* ‖raw K (2*z-1+x)‖ :=by
 have hp:1<1+x:=by linarith only [hx]
 have hz' :(2*z-1).re=1:=by norm_num [hz]
 have h:=(((log_sum K (1+x) (by simpa)).mul_left 3).add
  ((log_sum K (z+x) (by simpa [hz])).mul_left 4)).add
  (log_sum K (2*z-1+x) (by rwa [add_re,hz',ofReal_re]))
 simp only [raw,norm_exp, ←Real.exp_nat_mul, ←Real.exp_add,
  Real.one_le_exp_iff,Nat.cast_ofNat]
 refine hasSum_le ?_ hasSum_zero h
 intro q
 simp only [add_re,hz',hz,one_re,ofReal_re]
 simp
 rw [mul_assoc (2:ℝ),Real.cos_two_mul]
 have e:=mul_nonneg (mul_nonneg (lc_nonneg K q) (Real.exp_pos ((-x+ -1)*q.y)).le)
  (sq_nonneg (1+Real.cos (z.im*q.y)))
 linarith only [e]
private def filled (s:ℂ):=xi K s/regular K s
private lemma filled_diff {s:ℂ} (hs:0< s.re):DifferentiableAt ℂ (filled K) s:=
 (xi_entire K s).div (regular_jet K hs).hd.differentiableAt (regular_jet K hs).nz
private lemma filled_val {s:ℂ} (hs:1< s.re):
  filled K s=(s-1)*raw K s:=by
 rw [filled,formula K hs,form,mul_assoc,
  mul_div_cancel_left₀ _ (regular_jet K (zero_lt_one.trans hs)).nz]
 rfl
lemma edge_nonzero {z:ℂ} (hz:z.re=1):xi K z≠0:=by
 intro hz0
 let w:=2*z-1
 have hw:w.re=1:=by norm_num [w,hz]
 have hn:z-1≠0:=by
  intro e
  rw [sub_eq_zero.mp e,xi_one] at hz0
  exact (pole_positive K).ne' (by exact_mod_cast hz0)
 have hn' :w-1≠0:=by
  rw [show w-1=2*(z-1) by unfold w;ring]
  exact mul_ne_zero (by norm_num) hn
 have ht:Tendsto (fun x:ℝ↦x) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 have ht' :Tendsto ofReal (𝓝[>] 0) (𝓝 0):=by simpa using ht.ofReal
 have ht'' :Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨ht', ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
  exact ofReal_ne_zero.mpr hx.ne'
 have ha (u:ℂ):Tendsto (fun x:ℝ↦u+x) (𝓝[>] 0) (𝓝 u):=
  by simpa using ht'.const_add u
 have slope:=hasDerivAt_iff_tendsto_slope_zero.mp
  (filled_diff K (s:=z) (by rw [hz];norm_num)).hasDerivAt
 simp only [show filled K z=0 by simp [filled,hz0],sub_zero,smul_eq_mul] at slope
 have left:=(((ha z).sub_const 1).norm.pow 4).mul ((ha w).sub_const 1).norm
 have hb (u:ℂ) (hu:0<u.re):=
  ((filled_diff K hu).continuousAt.tendsto.comp (ha u)).norm
 have right:=ht.mul ((((hb 1 (by simp)).pow 3).mul ((slope.comp ht'').norm.pow 4)).mul
  (hb w (by rw [hw];norm_num)))
 rw [zero_mul] at right
 have hp:0< ‖z-1‖ ^4* ‖w-1‖ :=by positivity
 refine hp.not_ge (le_of_tendsto_of_tendsto left right ?_)
 filter_upwards [self_mem_nhdsWithin] with x (hx:0<x)
 simp only [Function.comp_apply]
 have hv (u:ℂ) (hu:u.re=1):=
  filled_val K (s:=u+x) (by simpa [hu])
 rw [hv z hz,hv w hw,hv 1 one_re,add_sub_cancel_left]
 simp only [norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hx.le]
 exact (le_mul_of_one_le_right (by positivity) (three K x hx z hz)).trans
  (le_of_eq (by unfold w;field_simp))
lemma zeros_strip {z:ℂ} (hz:xi K z=0):z.re∈ Set.Ioo (0:ℝ) 1:=by
 have h {s:ℂ} (hs:xi K s=0):s.re<1:=by
  by_contra! hn
  rcases hn.eq_or_lt with he | hl
  · exact edge_nonzero K he.symm hs
  · exact (xi_jet K hl).nz hs
 have h' :=h ((xi_symm K z).trans hz)
 rw [sub_re,one_re] at h'
 exact ⟨by linarith only [h'],h hz⟩
local instance cabLaunchInst0347x1:(fun {t:Sort _} (_:t)=>t) (@ratGal):= @ratGal
lemma d_rat:d ℚ=1:=by simp [d]
lemma core_bound (s:ℂ) {x:ℝ} (hx:1<x) (hs:s.re≤x) (hs' :1-s.re≤x):
  ‖xi K s-pole K‖ ≤ ‖s‖ * ‖s-1‖ *((moment K x).toReal+(moment K x).toReal):=by
 rw [xi,add_sub_cancel_left,norm_mul,norm_mul]
 gcongr
 exact (norm_add_le ..).trans (add_le_add (ray_bound K hs (moments K x hx))
  (ray_bound K (by simpa using hs') (moments K x hx)))
lemma rdLog_rat:rdLog ℚ=0:=by simp [rdLog]
private lemma ratio:
  Real.pi*(moment ℚ 4).toReal≤(moment ℚ 2).toReal:=by
 rw [moment_real ℚ (s:=4) (by norm_num),moment_real ℚ (s:=2) (by norm_num),
  ←mul_assoc]
 apply mul_le_mul _ (Real.exp_le_exp.mpr (logits_anti ℚ (by norm_num) (by norm_num)))
  (Real.exp_pos _).le (infFactor_pos ℚ (by norm_num)).le
 have he:Real.pi*Real.exp (C ℚ*4)=Real.exp (C ℚ*2):=by
  nth_rw 1 [←Real.exp_log Real.pi_pos]
  rw [←Real.exp_add]
  congr 1
  simp [C,d_rat,k_rat,rdLog_rat]
  ring
 rw [infFactor,infFactor, ←mul_assoc,he]
 norm_num [k_rat,Real.Gamma_two]
lemma no_real_zero (s:ℝ):xi ℚ s≠0:=by
 intro h
 obtain ⟨hs:0< s,hs' :s<1⟩:=zeros_strip ℚ h
 have hx:(1:ℝ)<4:=by norm_num
 have h₁:=core_bound ℚ s hx (by rw [ofReal_re];linarith only [hs']) (by rw [ofReal_re];linarith only [hs])
 rw [h,zero_sub,norm_neg, ←ofReal_one, ←ofReal_sub] at h₁
 simp only [norm_real,Real.norm_eq_abs] at h₁
 have h₂:=core_bound ℚ ((2:ℝ):ℂ) hx (by norm_num) (by norm_num)
 rw [OAI_S2Pin.NumberTheory.RankCircuits.Zeta.xi_real ℚ (moments ℚ) (by norm_num), ←ofReal_one, ←ofReal_sub, ←ofReal_sub] at h₂
 simp only [norm_real,Real.norm_eq_abs] at h₂
 have: |s| * |s-1| ≤1:=by
  rw [abs_of_pos hs,abs_of_neg (sub_neg.mpr hs')]
  exact mul_le_one₀ hs'.le (by linarith only [hs']) (by linarith only [hs])
 have hpos:0<(moment ℚ 4).toReal:=
  ENNReal.toReal_pos (moment_pos ℚ hx).ne' (moments ℚ 4 hx).ne
 replace h₁:=h₁.trans (mul_le_mul_of_nonneg_right this (add_nonneg hpos.le hpos.le))
 norm_num at h₂
 have h3:=mul_lt_mul_of_pos_right Real.pi_gt_three hpos
 linarith only [h3,ratio,(abs_le.mp h₁).2,(abs_le.mp h₂).2]
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Flow (Deck Packet Ctx)
structure Sprig {F:Flow} (x y:Deck F A):Prop where
 under:x.Under y
 ent:x.ent=y.ent
variable [Grading P]
lemma sprig_merge {c:Ctx P.flow} {x:Desk P c.Ω} (h:Merge c x)
  (f:c.Ω→A) (s:c.I→ℝ):
  Sprig (Deck.mk x.ctx 0 f) (Deck.mk c s f) where
 under:=(Deck.under_mk ..).mpr (h.dom _)
 ent:=by rw [Deck.ent_mk,Deck.ent_mk];exact h.H _
def clasp (x:Desk P α) (f:α→A):Packet P.flow A:=
 ⟨(Grading.image x f).choose.bundle,Subtype.val,Subtype.val_injective⟩
namespace clasp
variable (x:Desk P α) (f:α→A)
lemma ht:(clasp x f).desk.2.ht≤x.ht:=
 (Grading.image x f).choose_spec.ht
lemma ent:(clasp x f).deck.ent=x.H f:=
 (clasp x f).ent_deck.trans (Grading.image x f).choose_spec.e
lemma carries:x.Carries f (clasp x f).desk.2 (clasp x f).signal:=
 (Grading.image x f).choose_spec.carry
lemma sprig:Sprig (clasp x f).deck (Deck.mk x.ctx 0 f) where
 under:=(Deck.under_mk ..).mpr (Grading.image x f).choose_spec.dom
 ent:=by rw [ent,Deck.ent_mk]
end clasp
variable (p:Packet P.flow A) (q:Packet P.flow B)
def meld:Packet P.flow (A×B) where
 desk:=(p.desk.2.pair q.desk.2).bundle
 signal a:=(p.signal a.1,q.signal a.2)
 inj _ _ h:=Prod.ext (p.inj (congrArg Prod.fst h)) (q.inj (congrArg Prod.snd h))
lemma sprig_meld:Sprig (meld p q).deck (p.deck.prod q.deck):=
 sprig_merge (p.desk.2.merge_pair _) _ _
variable [AddCommGroup A] [AddCommGroup B]
lemma meld_left (m:Mark P A) (h:m.accepts p):
  (m.pull (.fst ..)).accepts (meld p q):=
 m.carry h ((p.desk.2.carry_fst _).comp p.signal)
lemma meld_right (m:Mark P B) (h:m.accepts q):
  (m.pull (.snd ..)).accepts (meld p q):=
 m.carry h ((p.desk.2.carry_snd _).comp q.signal)
def route (f:A →+B):Packet P.flow B:=
 clasp p.desk.2 (f∘p.signal)
lemma sprig_route (f:A →+B):
  Sprig (route p f).deck (p.deck.map f):=
 clasp.sprig ..
lemma route_mark (f:A →+B) (m:Mark P B) (h:(m.pull f).accepts p):
  m.accepts (route p f):=
 m.carry h (clasp.carries _ _)
section
variable (f:A →+B)
def slice:Packet P.flow A:=
 ⟨(p.desk.2.reveal (f∘p.signal)).k.bundle,p.signal,p.inj⟩
lemma slice_vanish:
  (slice p f).desk.2.Vanish (f∘(slice p f).signal):=
 (p.desk.2.reveal _).kernel.vanish
lemma slice_under:(slice p f).deck.Under p.deck:=
 (Deck.under_mk ..).mpr
  ((p.desk.2.reveal (f∘p.signal)).kernel.dom.comp p.signal)
lemma slice_mark (m:Mark P A) (h:m.accepts p):m.accepts (slice p f):=
 m.carry h ((p.desk.2.reveal _).kernel.carry.comp _)
lemma slice_kernel:Deck.Kernel p.deck f (slice p f).deck where
 le:=(slice_under ..).le
 zero:=by
  apply (Deck.ent_mk ..).trans
  exact (p.desk.2.reveal _).kernel.trivial
 size:=by
  rw [p.ent_deck,(slice p f).ent_deck,Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
  let r:=p.desk.2.reveal (f∘p.signal)
  change p.desk.2.e≤r.k.e+p.desk.2.H (f∘p.signal)
  rw [r.kernel.e,sub_add_cancel]
end
section
variable {I:Type} [Fintype I] (r:I→Packet P.flow A)
abbrev foldContext:=Ctx.pi fun i=>(r i).desk.2.ctx
def foldPackets:Packet P.flow (I→A) where
 desk:=(Grading.merge (foldContext r)).choose.bundle
 signal a i:=(r i).signal (a i)
 inj _ _ h:=funext fun i=>(r i).inj (congrFun h i)
lemma sprig_foldPackets:
  Sprig (foldPackets r).deck (Deck.pi (fun i=>(r i).deck)):=by
 simp only [Flow.Packet.deck,Deck.pi_mk]
 exact sprig_merge (Grading.merge (foldContext r)).choose_spec _ _
lemma foldPackets_mark (i:I) (m:Mark P A) (h:m.accepts (r i)):
  (m.pull (Pi.evalAddMonoidHom (fun _:I=>A) i)).accepts (foldPackets r):=
 m.carry h (((Grading.merge (foldContext r)).choose_spec.carry ⟨i,()⟩).comp (r i).signal)
end
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open NumberField
structure Shade (P:Setup K S) extends Mark P K where
 smul {α:Type} {x:Desk P α} {f}:check x f→ ∀c:K,check x (fun a=>c*f a)
structure Dye (P:Setup K S) extends Mark P (𝓞 K) where
 mul {α:Type} {x:Desk P α} {f} {c:𝓞 K} (hc:c≠0):
  check x (fun a=>c*f a)↔check x f
section
variable {x:Desk P α}
def Clears (f:α→K) (d:𝓞 K) (g:α→𝓞 K):=
 d≠0∧ ∀i,g i=(d:K)*f i
open Classical in
def recast (d:𝓞 K) (v:K):𝓞 K:=
 if h: ∃u:𝓞 K,(u:K)=(d:K)*v then h.choose else 0
omit [NumberField K] in
lemma recast_some {d:𝓞 K} {v:K} (h: ∃u:𝓞 K,(u:K)=(d:K)*v):
  (recast d v:K)=(d:K)*v:=by
 rw [recast,dite_eq_left h];exact h.choose_spec
lemma exists_recast [Finite α] (f:α→K):
  ∃d,Clears f d (recast d∘f):=by
 obtain ⟨⟨d,hd⟩,h⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (𝓞 K)) f
 exact ⟨d,nonZeroDivisors.ne_zero hd,fun i=>recast_some (h i)⟩
lemma exists_recast₂ [Finite α] [Finite β] (f:α→K) (g:β→K):
  ∃d,Clears f d (recast d∘f)∧Clears g d (recast d∘g):=by
 obtain ⟨d,hd,h⟩:=exists_recast (Sum.elim f g)
 exact ⟨d,⟨hd,fun i=>h (.inl i)⟩,hd,fun i=>h (.inr i)⟩
lemma clears_one (g:α→𝓞 K):Clears (fun a=>(g a:K)) 1 g:=
 ⟨one_ne_zero,by simp⟩
end
namespace Dye
variable (m:Dye P)
def Pass (x:Desk P α) (f:α→K):=
 ∃d g,Clears f d g∧m.check x g
variable {x:Desk P α} {f g:α→K}
lemma pass_iff {d} {h:α→𝓞 K} (c:Clears f d h):
  m.Pass x f↔m.check x h:=by
 refine ⟨?_,fun a=>⟨_,_,c,a⟩⟩
 rintro ⟨e,k,C,H⟩
 have eq:(fun a=>e*h a)= fun a=>d*k a:=by
  ext a;simp [c.2,C.2,mul_left_comm]
 rw [←m.mul C.1,eq]
 exact (m.mul c.1).mpr H
lemma pass_zero:m.Pass x 0:=
 ⟨1,0,clears_one _,m.zero⟩
lemma pass_mul (p:m.Pass x f) (c:K):
   m.Pass x (fun a=>c*f a):=by
 by_cases hc:c=0
 · subst c
   simpa [Pi.zero_def] using (m.pass_zero (x:=x))
 obtain ⟨e,he,E⟩:=exists_recast (fun _:Unit=>c)
 have hC:(recast e c:K)=(e:K)*c:=E ()
 have ne:recast e c≠0:=by
   intro h
   rw [h] at hC
   simp [hc,he] at hC
 obtain ⟨d,F,D,H⟩:=p
 refine ⟨e*d,_,⟨mul_ne_zero he D.1,?_⟩,(m.mul ne).mpr H⟩
 intro i
 simp [D.2,hC];ring
def shade:Shade P where
 check:=m.Pass
 zero:=m.pass_zero
 sub {α} {x} {f} {g} p q:=by
  have:=x.finite
  obtain ⟨d,c₁,c₂⟩:=exists_recast₂ f g
  refine ⟨d,_,⟨c₁.1,?_⟩,m.sub ((m.pass_iff c₁).mp p) ((m.pass_iff c₂).mp q)⟩
  intro i
  rw [Pi.sub_apply,Pi.sub_apply,mul_sub, ←c₁.2 i, ←c₂.2 i];rfl
 carry {α} {β} {x} {y} {f} {g} p h:=by
  have:=x.finite;have:=y.finite
  obtain ⟨d,c₁,c₂⟩:=exists_recast₂ f g
  exact ⟨_,_,c₂,m.carry ((m.pass_iff c₁).mp p) (h.comp _)⟩
 vanish {α} {x} {f} h:=by
  have:=x.finite
  obtain ⟨_,c⟩:=exists_recast f
  exact ⟨_,_,c,m.vanish (h.comp _)⟩
 smul:=m.pass_mul
lemma shade_iff (f:α→𝓞 K):
  m.shade.check x (fun a=>(f a:K))↔m.check x f:=
 m.pass_iff (clears_one f)
end Dye
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical
variable {S T U K X:Type} [Field K] {v:AbsoluteValue K ℝ}
 {W:Finset S→ℝ}
variable (p:Price W v)
def d (_p:Price W v) (a b:S):ℝ:=W {a,b}
lemma d_nonneg (a b:S):0≤ p.d a b:=
 p.width_nonneg _ (by simp)
@[simp] lemma d_self (a:S):p.d a a=0:=by
 simp [d,p.width_singleton]
lemma d_comm (a b:S):p.d a b= p.d b a:=by
 unfold d
 rw [Finset.pair_comm]
lemma real_pair (a b:S) (X:Type) [Finite X] [Nonempty X]:
  p.real ((Layout.atom a X).prod (Layout.atom b X)) (wire X K)
   = p.d a b*Real.log (Nat.card X):=by
 exact congrArg (WithBot.unbotD 0) (p.val_wire a b X)
lemma d_triangle (a b c:S):p.d a c≤ p.d a b+p.d b c:=by
 have h:=le_of_abs_le (p.move_leg_left (Layout.atom c (Fin 2)) (wire _ _) a b)
 rw [p.real_pair,p.real_pair, ←sub_mul] at h
 exact sub_le_iff_le_add.mp <|
  le_of_mul_le_mul_right h (Real.log_pos (by simp))
lemma isPseudo:WireGeometry.IsPseudo p.d:=⟨p.d_self,p.d_comm,p.d_triangle⟩
def pull (f:T→S):Price (fun s=>W (s.image f)) v where
 val L t:=p.val (L.map f) t
 ultra:=p.ultra
 val_eq_bot:=p.val_eq_bot
 val_tmul L M t u:=by rw [Layout.map_prod,p.val_tmul]
 val_smul L c t:=p.val_smul _ c t
 mono_kernel hf:=p.mono_kernel (by rw [←Layout.map_prod];exact hf.map f)
 width_nonneg _ hs:=p.width_nonneg _ (hs.image f)
 width_singleton a:=by simp [p.width_singleton]
 direct:=by
  intro _ _ _ _ s L t hs hL ht
  refine p.direct (hs.image f) ?_ ?_
  · rw [Layout.supp_map,Finset.coe_image]
    exact Set.image_mono hL
  intro b hb i j x y h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
  exact ht a ha i j x y (h a rfl)
lemma pull_val (f:T→S) [Finite X] (L:Layout T X) (t:X→K):
 (p.pull f).val L t= p.val (L.map f) t:=rfl
@[simp] lemma pull_d (f:T→S) (a b:T):
  (p.pull f).d a b= p.d (f a) (f b):=by
 simp [d]
variable {p}
variable {W' :Finset T→ℝ} {W'' :Finset U→ℝ}
variable {q:Price W' v} {r:Price W'' v}
variable {f:S→T} {g:T→U}
def Extends (q:Price W' v) (f:S→T) (p:Price W v):Prop:=
 ∀{X:Type} [Finite X] (L:Layout S X) (t:X→K),
  q.val (L.map f) t= p.val L t
lemma Extends.width (h:q.Extends f p) {s:Finset S} (hs:s.Nonempty):
  W' (s.image f)=W s:=by
 have:=hs.to_subtype
 have hh:(q.pull f).val (Layout.shared ((↑):s→S) (Fin 2)) (shared s _ _)=_
  :=h _ _
 rw [val_shared,p.val_shared] at hh
 rw [show Finset.univ.image ((↑):s→S)= s by ext;simp] at hh
 exact (mul_left_inj' (Real.log_pos (by simp)).ne').mp (WithBot.coe_injective hh)
lemma Extends.d (h:q.Extends f p) (a b:S):
  q.d (f a) (f b)= p.d a b:=by
 simpa [Price.d] using h.width (s:={a,b}) (by simp)
lemma Extends.trans (h:r.Extends g q) (h' :q.Extends f p):
  r.Extends (g∘f) p:=
 fun L t=>by rw [Layout.map_comp,h _ _,h' _ _]
lemma Extends.refl (p:Price W v):p.Extends id p:=
 fun L _=>by rw [Layout.map_id]
lemma Extends.pull {a:U→T} {b:S→U}
  (h:q.Extends (a∘b) p):(q.pull a).Extends b p:=
 fun L t=>by rw [pull_val, ←Layout.map_comp];exact h L t
lemma Extends.congr (h:q.Extends f p) {f' :S→T} (he: ∀x,q.d (f' x) (f x)=0):
   q.Extends f' p:=by
 intro X _ L t
 rw [←h L t]
 rcases eq_or_ne t 0 with rfl|ht
 · simp
 rw [q.val_eq_real _ ht,q.val_eq_real _ ht]
 congr 1
 have hh:=q.move_le L t f' f (show ∀x∈L.supp,_≤(0:ℝ) from fun x _=>(he x).le)
 simpa [sub_eq_zero] using hh
lemma scale_soft {I:Type*} [Fintype I] {r:ℝ} (hr:0<r) (w:ℝ)
   (c:I→WithBot ℝ):
   scaleBot r (soft w c)= soft (r*w) (fun i=>scaleBot r (c i)):=by
 by_cases hw:w=0
 · subst w
   rw [mul_zero,soft_zero,soft_zero]
   exact Finset.apply_sup_eq_sup_comp_of_linearOrder _ (scaleBot_mono hr.le) rfl
 simp only [soft,ite_eq_right hw,ite_eq_right (mul_ne_zero hr.ne' hw),scaleBot_scaleBot]
 rw [show (r*w)⁻¹*r=w⁻¹ by field_simp]
private lemma powUltra (p:Price W v) {r:ℝ} (hr:0<r):
   IsNonarchimedean (fun x=>v x^r):=by
 intro x y
 rcases le_max_iff.mp (p.ultra x y) with h|h
 · exact le_max_of_le_left (Real.rpow_le_rpow (v.nonneg _) h hr.le)
 · exact le_max_of_le_right (Real.rpow_le_rpow (v.nonneg _) h hr.le)
lemma exists_powAV (p:Price W v) {r:ℝ} (hr:0<r):
   ∃v' :AbsoluteValue K ℝ, ∀x,v' x=v x^r:=
 ⟨{
   toFun x:=v x^r
   map_mul' x y:=by rw [map_mul,Real.mul_rpow (v.nonneg _) (v.nonneg _)]
   nonneg' x:=Real.rpow_nonneg (v.nonneg x) _
   eq_zero' x:=by simp [Real.rpow_eq_zero_iff_of_nonneg (v.nonneg _),hr.ne']
 , add_le' x y:=(powUltra p hr).add_le (fun _=>Real.rpow_nonneg (v.nonneg _) _)
 },fun _=>rfl⟩
def scalePow (p:Price W v) {r:ℝ} (hr:0<r) {v' :AbsoluteValue K ℝ}
  (hv: ∀x,v' x=v x^r):Price (r•W) v' where
 val L t:=scaleBot r (p.val L t)
 ultra x y:=by rw [hv,hv,hv];exact powUltra p hr x y
 val_eq_bot:=scaleBot_eq_bot.trans p.val_eq_bot
 val_tmul _ _ _ _:=by rw [p.val_tmul,scaleBot_add]
 val_smul L c t:=by
  rw [p.val_smul,scaleBot_add]
  congr 1
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  simp [logBot,hc]
  rw [scaleBot_coe,hv,Real.log_rpow (v.pos hc)]
 mono_kernel hf hi h:=scaleBot_mono hr.le (p.mono_kernel hf (by
  intro i
  apply (Real.rpow_le_rpow_iff (v.nonneg _) zero_le_one hr).mp
  rw [Real.one_rpow, ←hv]
  exact hi _) h)
 width_nonneg _ hs:=mul_nonneg hr.le (p.width_nonneg _ hs)
 width_singleton a:=by simp [p.width_singleton]
 direct hs hL ht:=by rw [p.direct hs hL ht,scale_soft hr];rfl
def scale_triv (p:Price W (trivAV K)) {r:ℝ} (hr:0<r):
  Price (r•W) (trivAV K):=
 scalePow p hr (by intro x;rw [trivAV_apply];split<;> simp [hr.ne'])
lemma scale_triv_val (p:Price W (trivAV K)) {r:ℝ} (hr:0<r)
 [Finite X] (L:Layout S X) (t:X→K):
 (p.scale_triv hr).val L t= scaleBot r (p.val L t):=rfl
@[simp] lemma scale_triv_d (p:Price W (trivAV K)) {r:ℝ} (hr:0<r) (a b:S):
 (p.scale_triv hr).d a b=r*p.d a b:=rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
namespace Mesh
variable (g:Mesh p)
private lemma cutpoints (I:Band): ∃a b:ℤ,
   (∀z,(g.atom z).Inside I↔z∈ Finset.Ico a b)∧
   I.a< g.pt a∧g.pt b< I.b∧g.pt (a-1)≤ I.a∧I.b≤ g.pt (b+1):=by
 let a:= ⌊log I.a/g.δ⌋ +1
 let b:= ⌈log I.b/g.δ⌉ -1
 have L (z):I.a< g.pt z↔a≤z:=by
   rw [←log_lt_log_iff I.pos (g.pt_pos _),g.log_pt, ←div_lt_iff₀ g.δ_pos,
    ←Int.floor_lt]
   omega
 have R (z):g.pt z< I.b↔z≤b:=by
   rw [←log_lt_log_iff (g.pt_pos _) I.pos',g.log_pt, ←lt_div_iff₀ g.δ_pos,
    ←Int.lt_ceil]
   omega
 refine ⟨a,b,fun z=> ?_,(L _).mpr le_rfl,(R _).mpr le_rfl, ?_, ?_⟩
 · change (I.a< g.pt z∧g.pt (z+1)< I.b)↔_
   rw [L,R,Finset.mem_Ico];omega
 · rw [←not_lt,L];omega
 · rw [←not_lt,R];omega
private lemma telescopes (f:ℤ→ℝ) {a b:ℤ} (h:a≤b):
  ∑z∈ Finset.Ico a b,(f (z+1)-f z)= f b-f a:=by
 induction b,h using Int.leInduction with
 | base=>simp
 | succ b h ih=>
  rw [←Order.succ_eq_add_one, ←Finset.insert_Ico_right_eq_Ico_succ h,
   Finset.sum_insert (by simp),ih,Order.succ_eq_add_one];ring
lemma clip {I} (s:Slim p I) (f:ℝ→ℝ) {e:ℝ}
   (mono: ∀{a b:ℝ},0<a→a≤b→f a≤ f b)
   (rate: ∀z,I.a≤ g.pt (z+1)→f (g.pt (z+1))-f (g.pt z)≤e)
   (cost:g.Tile→ℝ)
   (eq: ∀i∈ g.active I,cost i=
     f (g.layer i (g.lap I i)).b-f (g.layer i (g.lap I i)).a):
   f I.b-f I.a- ∑i∈ g.active I,cost i∈ Set.Icc 0 (2*e):=by
 obtain ⟨a,b,iff,l,r,k,m⟩:=g.cutpoints I
 have sum: ∑i∈ g.active I,cost i=
     ∑z∈ Finset.Ico a b,(f (g.pt (z+1))-f (g.pt z)):=by
   apply Finset.sum_bij (fun i _=>g.code i (g.lap I i))
   · intro i hi
     rw [←iff,g.atom_code];exact lap_at hi
   · intro i _ i' _ h
     have t:=congrArg (· % (g.N:ℤ)) h
     simp only [g.code_mod] at t
     exact Fin.ext (by exact_mod_cast t)
   · intro z hz
     obtain ⟨i,j,rfl⟩:=g.decode z
     rw [←iff,g.atom_code] at hz
     have h:g.At I i j:=hz
     exact ⟨i,h.active,by rw [h.lap s]⟩
   · intro i hi;rw [eq i hi, ←g.atom_code];rfl
 have upper:f I.b-f I.a-(f (g.pt b)-f (g.pt a))≤2*e:=by
   have A:=rate (a-1) (by simpa using l.le)
   rw [sub_add_cancel] at A
   linarith only [A,rate b (I.lt.le.trans m),mono (g.pt_pos _) k,mono I.pos' m]
 rw [sum]
 rcases le_total a b with h|h
 · rw [telescopes (fun z=>f (g.pt z)) h]
   exact ⟨sub_nonneg.mpr (sub_le_sub (mono (g.pt_pos _) r.le) (mono I.pos l.le)),upper⟩
 · rw [Finset.Ico_eq_empty (not_lt.mpr h),Finset.sum_empty,sub_zero]
   exact ⟨sub_nonneg.mpr (mono I.pos I.lt.le),by
      linarith only [upper,mono (g.pt_pos _) (g.pt_strict.monotone h)]⟩
lemma clip_ell {I} (s:Slim p I):
   I.ell- ∑i∈ g.active I,(g.cell i).ell∈ Set.Icc 0 (2*g.δ):=by
 rw [I.ell_eq]
 refine g.clip s log log_le_log ?_ _ ?_
 · intro z _
   simp [g.log_pt,add_mul]
 · intro i _
   rw [←Band.ell_eq,layer,Band.ell_scale _ (rho_pos ..)]
lemma atom_weight (z):(g.atom z).b*(g.atom z).mu= g.err:=by
 rw [Band.mu,mul_sub,mul_inv_cancel₀ (g.atom z).pos'.ne']
 simp only [atom,err]
 rw [g.pt_next,mul_assoc,mul_inv_cancel₀ (g.pt_pos _).ne',mul_one]
lemma clip_mu {I} (s:Slim p I):
   I.mu- ∑i∈ g.active I,(g.cell i).mu/rho p (g.lap I i)∈
    Set.Icc 0 (2*(g.err/I.a)):=by
 rw [Band.mu, ←neg_sub_neg I.b⁻¹ I.a⁻¹]
 refine g.clip s (fun r=> -r⁻¹) (fun a h=>neg_le_neg (inv_anti₀ a h)) ?_ _ ?_
 · intro z hz
   rw [neg_sub_neg,le_div_iff₀ I.pos,mul_comm]
   exact (mul_le_mul_of_nonneg_right hz (g.atom z).mu_pos.le).trans (g.atom_weight z).le
 · intro i _
   rw [neg_sub_neg, ←Band.mu,layer,Band.mu_scale _ (rho_pos ..)]
lemma cell_ell (i):(g.cell i).ell= g.δ:=g.atom_ell _
lemma cell_lower (i):(g.cell i).a*(g.cell i).mu≤(g.cell i).ell:=by
 let c:=g.cell i
 change c.a*c.mu≤log (c.b/c.a)
 rw [Band.mu,mul_sub,mul_inv_cancel₀ c.pos.ne', ←div_eq_mul_inv]
 simpa using one_sub_inv_le_log_of_pos (div_pos c.pos' c.pos)
lemma cell_upper (i):(g.cell i).ell≤(g.cell i).b*(g.cell i).mu:=
 (g.cell_ell i).le.trans (g.δ_err.trans (g.atom_weight _).ge)
lemma cell_over (i):(g.cell i).b*(g.cell i).mu≤(1+g.err)*(g.cell i).ell:=by
 rw [g.cell_step,mul_assoc,err,add_sub_cancel]
 exact mul_le_mul_of_nonneg_left (g.cell_lower _) g.step_pos.le
lemma shell_ell: ∑i,(g.cell i).ell=ell p:=by
 simp_rw [g.cell_ell]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,g.δ_all]
lemma shell_mu: ∑i,(g.cell i).mu≤1:=by
 let f (n:ℕ):=(g.pt n)⁻¹
 calc
  _= ∑i:Fin g.N,(f i-f (i.val+1)):=by simp [cell,Band.mu,atom,f,Tile]
  _= f 0-f g.N:=by
   rw [Fin.sum_univ_eq_sum_range (fun i=>f i-f (i+1)),Finset.sum_range_sub' f]
  _≤_:=by simpa [f,g.pt_zero] using sub_le_self (1:ℝ) (inv_nonneg.mpr (g.pt_pos g.N).le)
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory
def Flourish:Prop:=
 ∃S T:Scene,
  (∀(A:Type) [Finite A] [Nonempty A],Nonempty (S.Entropy A))∧
  (∀k,Nonempty (S.Ballast T k))∧
  ∃C:ℝ,1≤C∧ ∀(F:Type) [Field F] [NumberField F] [IsGalois ℚ F],
   (∃i:F,i^2= -1)→
    ∃P:Setup F T,Laws P∧Harvest P∧Packets P C
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def Supplies (soft:Bool) (a g:ℝ) (b:Band) (u:ℝ) (c:Band):Prop:=
 ∀w:ℝ,0<w→ |log w-log u| ≤exp (-4*g)→
  (b.scale w).Inside c∧
  (soft= true→w*(a*c.mu)≤a*b.mu+exp (-g))
def tokError (m:ℕ) (A t:ℝ) (thin:Bool):ℝ:=
 if thin then m*exp (-t)-t else A*m*t
def tint (ϖ:𝓞 K) (m:ℕ) {L:ℕ} (j:Fin L):𝓞 K:=
 if j.val< m then 1 else ϖ
structure Address (K:Type) [Field K] where
 focus:Arch K
 t:ℝ
 thin:Bool
 pool:Finset K
abbrev Responses (K:Type) [Field K]:=Address K→Finset K
structure Layout (L:ℕ) (d:Design K) where
 k:ℕ
 p:Fin L→d.M→𝓞 K
 z:ℝ
 r:d.M→𝓞 K
 T:Type
 [finite:Fintype T]
 atTok:T→Address K
 bit:T→d.M→ℤ
 coeff:T→K
instance cabLaunchInst0692x1:(fun {t:Sort _} (_:t)=>t) (@Layout.finite):= @Layout.finite
def Admissible (d:Design K) (i:d.I) (x:𝓞 K):Prop:=
 ∀σ:Arch K, ‖σ x‖ ≤exp (d.w i+d.prec i σ)
variable [NumberField K]
structure Feed (d:Design K) (A:ℝ) (addr:Address K)
  (bit:d.M→ℤ) (i:d.I) (c:K):Prop where
 half:Half c
 center s:c*d.center i s=bit s
 normal x:Admissible d i x→
  c*x∈addr.pool∧
   ‖addr.focus (c*x)‖ ≤exp (if addr.thin then-A*addr.t^2 else 100*addr.t)
 special s:
  let y:=c*(d.goal-d.center) i s
  y∈addr.pool∧ ‖addr.focus y‖ ≤exp (-A*addr.t^2)
namespace Layout
variable {m L:ℕ} {d:Design K}
def answer (l:Layout L d) (x:𝓞 K) (s:d.M) (e:l.T→K):K:=
 x+2^(l.k*L)*(l.r s+ ∑j,l.coeff j*e j)
structure Valid (l:Layout L d) (ϖ:𝓞 K) (soft:Bool) (m:ℕ)
  (a:ℝ) (b:Band) (g A B C:ℝ) (R:Responses K):Prop where
 bits j s:l.bit j s=0∨l.bit j s=1
 repr s: ∑j,l.coeff j*l.bit j s=(l.r s:K)
 injective:Injective (fun s↦(l.r s,(fun i↦l.p i s),fun i↦(d.goal-d.center) i s))
 gap i s:
  (d.goal-d.center) i s=0∨
   i∈d.pad∧(d.goal-d.center) i s=1
 divisible i:i∈d.pad→ ∀s,(ϖ∣d.center i s∨(2:𝓞 K)∣d.center i s)
 lift j s s' :(2:𝓞 K)^l.k∣l.p j s-l.p j s'→ l.p j s=l.p j s'
 nonneg:0≤l.z
 size j s (σ:Arch K): ‖σ (l.p j s)‖ ≤exp l.z
 pre j: ∃i:d.I,
  Supplies soft a g b 1 (d.band i)∧
  (∀s,d.center i s= tint ϖ m j*l.p j s)∧
  (∀s x,Admissible d i x→ ∀σ:Arch K, ‖σ ↑(d.center i s+x)‖ ≤exp l.z)
 tokens j:g≤(l.atTok j).t
 budget:
  ∑j,exp (-(l.atTok j).t)≤ finrank ℚ K*L*exp (-g)/2
 booster j u:1/A≤u→u≤A→
  ∃i:d.I,Supplies soft a g b u (d.band i)∧
   ∃c,Feed d A (l.atTok j) (l.bit j) i c
 output (x:𝓞 K)
   (hx: ∀σ:Arch K, ‖σ x‖ ≤exp (L*l.z+B*L*(g+log L)))
   (s:d.M) (special:Bool)
   (e:l.T→K)
   (he: ∀j,e j∈R (l.atTok j)∧Half (e j))
   (he' : ∀j, ‖(l.atTok j).focus (e j)‖ ≤
    exp (tokError m A (l.atTok j).t (special || (l.atTok j).thin))):
  ∃y:𝓞 K,(y:K)=l.answer x s e∧
   Cube (d.v+L*if soft && !special then C*g else exp (-g)) y
end Layout
def Layouts:Prop:=
 ∀A:ℝ,1≤A→ ∃C:ℝ,A≤C∧
  ∀(K:Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  (ϖ:𝓞 K) (B:ℝ),1≤B→
   ∃D:ℝ,B≤D∧
    ∀(soft:Bool) (m L:ℕ) (a:ℝ),Scale m L a→
     ∀g:ℝ,C≤ g→ ∀R:Responses K,
      ∃U:ℝ,1≤U∧
       ∀w₀:ℝ, ∀ᶠ v in atTop,
        ∀b:Band,Fit a b→
         ∃d:Design K,
          d.Good soft m L a b g C D U∧
          v≤d.v∧d.v≤v+1∧(∀i,w₀≤d.w i)∧
          ∃l:Layout L d,l.Valid ϖ soft m a b g A B C R
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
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
structure Holds (x:Desk P α) (y:Desk P β) (p:β→α):Prop where
 carry:x.Carries id y p
 bound {A:Type} (f:α→A):y.H (f∘p)≤x.H f
namespace Holds
variable {x:Desk P α} {y:Desk P β} {z:Desk P γ} {p:β→α} {q:γ→β}
theorem refl (x:Desk P α):Holds x x id:=⟨.refl x id,fun _=>le_rfl⟩
theorem comp (h:Holds x y p) (k:Holds y z q):Holds x z (p∘q):=
 ⟨h.carry.trans (k.carry.comp p),fun f=>(k.bound _).trans (h.bound f)⟩
theorem signal (h:Holds x y p) (f:α→A):x.Carries f y (f∘p):=h.carry.comp f
theorem gone (h:Holds x y p) {f:α→A} (a:x.Vanish f):
 y.Vanish (f∘p):=a.carry (h.signal f)
variable [Laws P]
theorem of_dom (c:x.Carries id y p) (d:y.Dom p x id):Holds x y p:=
 ⟨c,fun f=>(d.comp f).le_ent⟩
theorem fst (x:Desk P α) (y:Desk P β):
   Holds x (x.pair y) Prod.fst:=
 ⟨x.carry_fst y,fun f=>(x.H_fst y f).le⟩
theorem snd (x:Desk P α) (y:Desk P β):
   Holds y (x.pair y) Prod.snd:=
 ⟨x.carry_snd y,fun f=>(x.H_snd y f).le⟩
end Holds
end Sharp.Protocols
namespace DeskTheory.Reveal
open Sharp.Protocols
variable {α A:Type}
theorem holds [Laws P] {x:Desk P α} {f:α→A} (r:Reveal x f):
 Holds x r.k id:= .of_dom r.kernel.carry r.kernel.dom
end DeskTheory.Reveal
namespace DeskTheory.Desk.Vanish
variable {α A B:Type} {x:Desk P α}
theorem entails {f:α→A} {g:α→B} (h:x.Vanish f)
  (e: ∀a b,f a= f b→ g a= g b):
  x.Vanish g:=by
 have:=x.nonempty
 have k:g=(g∘Function.invFun f)∘f:=by
  funext a
  exact e _ _ (Function.invFun_eq ⟨a,rfl⟩).symm
 rw [k]
 exact h.comp _
theorem e_zero [Laws P] (h:x.Vanish id):x.e=0:=h.H_zero
end DeskTheory.Desk.Vanish
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Spectrum
open Sharp
variable {K L:Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {α β:Type}
variable {x:Desk P α} {y:Desk P β} {f g:α→𝓞 K}
variable {ι:K →+* F} {b c:Band} {m:ℕ}
namespace DeskTheory.Desk
lemma Vanish.powerTag (h:x.Vanish f):PowerTag ι b m x f:=by
 intro v G j _
 have hz:(x.world v).M.oe G (G.slab j) ((x.world v).signal f)=0:=by
  let basis:=Module.Free.chooseBasis ℤ (𝓞 K)
  apply Over.ext basis
  intro i
  rw [map_zero,Model.coord_oe,World.coord_signal]
  exact h v G _ (G.slab_cell _) ⟨_,_,j.pos,subset_rfl⟩
   (fun a=>(basis.repr a i:Ainf v.1))
 rw [World.Tag,hz]
 exact Ideal.zero_mem _
end DeskTheory.Desk
namespace Sharp.PowerTag
lemma carry [WAPI] [IsGalois ℚ K] (h:PowerTag ι b m x f) {g:β→𝓞 K}
  (hy:x.Carries f y g):PowerTag ι b m y g:=fun v G j hj=>
 World.TagRules.carries_tag (hy v) (G.slab_cell j) ⟨j.a,j.b,subset_rfl⟩ (h v G j hj)
lemma narrow (h:PowerTag ι b m x f) (s:c⊆b):PowerTag ι c m x f:=
 fun v G j hj=>h v G j (hj.trans_superset s)
lemma const (x:Desk P α) (a:𝓞 K):PowerTag ι b m x (fun _=>a):=
 (x.vanish_const a).powerTag
lemma add (hf:PowerTag ι b m x f) (hg:PowerTag ι b m x g):PowerTag ι b m x (f+g):=
 fun v G j hj=>(hf v G j hj).add (hg v G j hj)
lemma sub (hf:PowerTag ι b m x f) (hg:PowerTag ι b m x g):PowerTag ι b m x (f-g):=
 fun v G j hj=>(hf v G j hj).sub (hg v G j hj)
lemma of_vanish_sub (hf:PowerTag ι b m x f) (h:x.Vanish (g-f)):PowerTag ι b m x g:=by
 simpa only [sub_add_cancel] using h.powerTag.add hf
lemma mul_const (h:PowerTag ι b m x f) (c:𝓞 K):PowerTag ι b m x (fun a=>f a*c):=
 have:=x.finite
 fun v G j hj=>(h v G j hj).mul_const c
lemma sum {I:Type} {s:Finset I} {f:I→α→𝓞 K}
  (h: ∀i∈ s,PowerTag ι b m x (f i)):PowerTag ι b m x (fun a=> ∑i∈ s,f i a):=by
 classical
 induction s using Finset.induction with
 | empty=>simp only [Finset.sum_empty];exact const x 0
 | insert i s hi ih=>
  simp only [Finset.sum_insert hi]
  exact (h i (Finset.mem_insert_self ..)).add (ih fun k hk=>h k (Finset.mem_insert_of_mem hk))
lemma map (h:PowerTag ι b m x f) (j:K →+* L) (ι' :L →+* F) (hj:ι'.comp j= ι):
  PowerTag ι' b m x (NumberField.RingOfIntegers.mapRingHom j∘f):=by
 have:=x.finite
 subst ι
 intro v G k hk
 exact (h v G k hk).map _ _ rfl
lemma one_iff:PowerTag ι b 1 x f↔x.Tag b (NumberField.RingOfIntegers.mapRingHom ι∘f):=by
 unfold PowerTag Desk.Tag
 simp only [World.tag_one _ _ (Frame.slab_cell ..)]
 rfl
end Sharp.PowerTag
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW
open Window DirSeries MeasureTheory Set Filter
open scoped Topology
local instance: @IsGalois ℚ _ ℚ _ (DivisionRing.toRatAlgebra):=Zeta.ratGal
namespace Scalar
def one:Table where
 a _:=1
 bound _:=by norm_num
lemma tone (s:ℂ):one.tone s=Zeta.pitch ℚ (s+1/2):=by
 have h:diff one.coeff= fun q=>(Zeta.von ℚ q:ℂ):=by
  ext q:1
  rw [one.coeff_diff]
  simp [one,Zeta.von,Zeta.coeff_rat]
  rfl
 rw [Table.tone,h]
 rfl
def X (s:ℂ):=Zeta.xi ℚ (s+1/2)
def D (s:ℂ):=X s*(s-1/2)
def g (s:ℂ):=deriv (Zeta.regular ℚ) s/Zeta.regular ℚ s
def num (s:ℂ):=
 (X s*g (s+1/2)-deriv (Zeta.xi ℚ) (s+1/2))*(s-1/2)+X s
lemma X_diff:Differentiable ℂ X:=
 (Zeta.xi_entire ℚ).comp (differentiable_id.add_const _)
lemma D_diff:Differentiable ℂ D:=
 X_diff.mul (differentiable_id.sub_const _)
variable {s:ℂ}
set_option maxHeartbeats 600000 in
lemma num_diff (hs:0≤ s.re):DifferentiableAt ℂ num s:=by
 have hpos:0<(s+1/2).re:=by simp;linarith
 have hd:DifferentiableOn ℂ (Zeta.regular ℚ) {z | 0<z.re}:=
  fun z hz=>(Zeta.regular_jet ℚ hz).hd.differentiableAt.differentiableWithinAt
 have ha:=hd.analyticOnNhd (half_open 0) (s+1/2) hpos
 have hg:DifferentiableAt ℂ g (s+1/2):=
  (ha.deriv.div ha (Zeta.regular_jet ℚ hpos).nz).differentiableAt
 have hs₁:DifferentiableAt ℂ (fun z:ℂ=>z+1/2) s:=differentiableAt_id.add_const _
 have hs₂:DifferentiableAt ℂ (fun z:ℂ=>z-1/2) s:=differentiableAt_id.sub_const _
 have hx:DifferentiableAt ℂ (deriv (Zeta.xi ℚ)) (s+1/2):=(Zeta.xi_entire ℚ).deriv _
 have hh:DifferentiableAt ℂ (fun z:ℂ=>g (z+1/2)) s:=
  DifferentiableAt.comp (f:=fun z:ℂ=>z+1/2) s hg hs₁
 have ht:DifferentiableAt ℂ (fun z:ℂ=>deriv (Zeta.xi ℚ) (z+1/2)) s:=
  DifferentiableAt.comp (f:=fun z:ℂ=>z+1/2) s hx hs₁
 exact ((((X_diff s).mul hh).sub ht).mul hs₂).add (X_diff s)
lemma den_tone (hs:1/2< s.re):D s*one.tone s=num s:=by
 have h:1<(s+1/2).re:=by simp;linarith
 have hn:s-1/2≠0:=by
  rw [sub_ne_zero]
  intro he;rw [he] at hs;norm_num at hs
 rw [tone,D,num,X,g]
 have hr:=Zeta.regular_jet ℚ (lt_trans zero_lt_one h)
 rw [hr.hd.deriv,mul_div_cancel_left₀ _ hr.nz,(Zeta.xi_jet ℚ h).hd.deriv,
  Zeta.formGrad,show s+1/2-1= s-1/2 by ring]
 linear_combination Zeta.xi ℚ (s+1/2)*div_mul_cancel₀ (1:ℂ) hn
def a (S:Set Nat.Primes) (s:ℂ):=num s-D s*(one.hi S).tone s
def b (s:ℂ):=(tentMoment:ℂ)*(X s+D s/(s+1/2))
def rhs (S:Set Nat.Primes) (s:ℂ):=a S s*moment s-b s
variable {S:Set Nat.Primes}
lemma a_diff (hS:Sᶜ.Finite) (hs:0≤ s.re):DifferentiableAt ℂ (a S) s:=
 (num_diff hs).sub ((D_diff s).mul (one.hi_tone_diff S hS hs))
lemma b_diff (hs:0≤ s.re):DifferentiableAt ℂ b s:=by
 have hn:s+1/2≠0:=by
  intro e
  have:0<(s+1/2).re:=by simp;linarith
  rw [e] at this;exact lt_irrefl _ this
 exact (differentiableAt_const _).mul ((X_diff s).add
  ((D_diff s).div (differentiableAt_id.add_const _) hn))
def polar (s:ℂ) (x:ℝ):=
 (tentMoment:ℂ)*(Complex.exp ((-(s-1/2))*x)+Complex.exp ((-(s+1/2))*x))
lemma cleared_right (hz:polyBound (Z S)) (hs:1/2< s.re):
  D s*xlap (Z S) s=rhs S s:=by
 have hm:(-(s-1/2)).re<0:=by simp;linarith
 have hp:(-(s+1/2)).re<0:=by simp;linarith
 have im:=integrableOn_exp_mul_complex_Ioi hm 0
 have ip:=integrableOn_exp_mul_complex_Ioi hp 0
 have hii:IntegrableOn (polar s) (Ioi 0):=(im.add ip).const_mul _
 have hint:D s*(∫x in Ioi 0,polar s x)=b s:=by
  have hn:s-1/2≠0:=fun e=>by rw [e,neg_zero] at hm;exact lt_irrefl _ hm
  unfold polar
  rw [integral_const_mul,integral_add im ip,integral_exp_mul_complex_Ioi hm,
   integral_exp_mul_complex_Ioi hp,Complex.ofReal_zero,mul_zero,mul_zero,Complex.exp_zero,
   neg_div_neg_eq,neg_div_neg_eq,mul_left_comm,b,mul_add (D s),
   mul_one_div,mul_one_div,D,mul_div_cancel_right₀ _ hn]
 have he (x:ℝ):test (kernel S (fun _=>1)) s x= test (Z S) s x+polar s x:=by
  rw [test,test,Z,polar]
  push_cast
  rw [show-(s-1/2)*(x:ℂ)= -s*x+x/2 by ring,
   show-(s+1/2)*(x:ℂ)= -s*x+(-x)/2 by ring,
   Complex.exp_add,Complex.exp_add]
  ring
 have hlow:a S s=D s*(one.lo S).tone s:=by
  rw [a, ←den_tone hs, ←one.tone_split S hs,mul_add,add_sub_cancel_right]
 rw [rhs,hlow,mul_assoc, ←one.ker_lap S (fun _=>1) (fun _ _=>rfl) hs,xlap,xlap]
 simp_rw [he]
 rw [integral_add (test_integrable (continuous_Z S) hz (by linarith:0< s.re)) hii,mul_add,hint,add_sub_cancel_right]
lemma cleared (hS:Sᶜ.Finite) (hz:polyBound (Z S)) (hs:0< s.re):
  D s*xlap (Z S) s=rhs S s:=by
 let U:={z:ℂ | 0<z.re}
 have hl:DifferentiableOn ℂ (fun z=>D z*xlap (Z S) z) U:=
  fun z h=>((D_diff z).mul (xlap_diff (continuous_Z S) hz h)).differentiableWithinAt
 have hr:DifferentiableOn ℂ (rhs S) U:=
  fun z h=>(((a_diff hS (le_of_lt h)).mul (moment_regular h).2).sub (b_diff (le_of_lt h))).differentiableWithinAt
 refine (hl.analyticOnNhd (half_open 0)).eqOn_of_preconnected_of_eventuallyEq
  (hr.analyticOnNhd (half_open 0)) (half_conn 0) (by simp [U]:(1:ℂ)∈U) ?_ hs
 filter_upwards [(half_open (1/2)).eventually_mem (by norm_num)] with z h
 exact cleared_right hz h
theorem lap_bounded (hS:Sᶜ.Finite) (hz:polyBound (Z S)):
  ∃C,0<C∧ ∀ᶠ σ in 𝓝[>] 0, |lap (Z S) σ| ≤C:=by
 have hn:D 0≠0:=mul_ne_zero (by simpa [X] using Zeta.no_real_zero (1/2)) (by norm_num)
 have hd:=(D_diff 0).continuousAt
 have hc:ContinuousAt (rhs S) 0:=
  ((a_diff hS le_rfl).continuousAt.mul moment_cont.continuousAt).sub (b_diff le_rfl).continuousAt
 obtain ⟨C,hC⟩:=exists_gt ‖rhs S 0/D 0‖
 refine ⟨C,(norm_nonneg _).trans_lt hC, ?_⟩
 have ht:Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0):=by
  simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 filter_upwards [self_mem_nhdsWithin,ht.eventually (hd.eventually_ne hn),
  ht.eventually ((hc.div hd hn).norm.tendsto.eventually (gt_mem_nhds hC))] with σ h hne hb
 change ‖rhs S σ/D σ‖ <C at hb
 rw [←cleared (s:=σ) hS hz h,mul_div_cancel_left₀ _ hne,xlap_real,Complex.norm_real] at hb
 exact hb.le
end Scalar
theorem kernelFacts (hp:PNT.Effective) {S:Set Nat.Primes} (hS:Sᶜ.Finite):KernelFacts S:=
 ⟨patch_bound S hS hp,z_poly S hS hp,Scalar.lap_bounded hS (z_poly S hS hp)⟩
end OAI.NumberTheory.RankCircuits.HW
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
def bill (j:ℕ):ℝ:=(j+1:ℝ)*2^j
lemma le_bill (j:ℕ):(2:ℝ)^j≤bill j:=le_mul_of_one_le_left (by positivity) (by simp)
lemma one_le_bill (j:ℕ):1≤bill j:=
 (one_le_pow₀ (by norm_num)).trans (le_bill j)
private lemma fac (j:ℕ):
  Gamma (((2:ℝ)^(j+2))+1)≤exp (8*bill j):=by
 let n:=2^(j+2)
 have hn:(n:ℝ)=2^(j+2):=by simp [n]
 rw [←hn,Gamma_nat_eq_factorial]
 calc
  _≤(n:ℝ)^n:=by exact_mod_cast Nat.factorial_le_pow n
  _≤exp (j+2)^n:=by
   gcongr
   rw [hn, ←Nat.cast_ofNat (R:=ℝ) (n:=2)]
   simpa [←exp_nat_mul] using
    pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num)
     (show 2≤exp 1 by linarith only [Real.add_one_le_exp 1]) (j+2)
  _≤_:=by
   rw [←exp_nat_mul,hn,exp_le_exp,pow_add]
   unfold bill
   linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show (0:ℝ)≤2^j by positivity)]
private lemma moment_bound:
  ∃A:ℝ,0≤A∧ ∀j:ℕ, ∃x:ℝ,4*2^j+1≤x∧
   (moment K x).toReal≤exp (A*bill j):=by
 refine ⟨|C K| *10+copies K*8+ |(logits K 2).re|,by positivity,fun j↦ ?_⟩
 have hj:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
 let x:=((2:ℝ)^(j+2)+1)*k K
 have hlo:4*2^j+1≤x:=by
  unfold x
  rw [pow_add]
  rcases k_cases K with hh|hh<;>rw [hh]<;> push_cast<;>linarith only [hj]
 have hhi:x≤10*bill j:=by
  unfold x
  rw [pow_add]
  rcases k_cases K with hh|hh<;>rw [hh]<;> push_cast<;>linarith only [hj,le_bill j]
 refine ⟨x,hlo,?_⟩
 rw [moment_real K (by linarith only [hlo,hj]),infFactor,
  show x/k K=2^(j+2)+1 from mul_div_cancel_right₀ _ (OAI_S2Pin.NumberTheory.RankCircuits.Zeta.k_pos K).ne']
 have hp:0< Gamma (((2:ℝ)^(j+2))+1):=Gamma_pos_of_pos (by positivity)
 calc
  _≤exp (|C K| *(10*bill j))*exp (8*bill j)^copies K*
     exp (|(logits K 2).re| *bill j):=by
   gcongr
   · exact le_abs_self _
   · linarith only [fac j,hp]
   · have h:=logits_anti K (by norm_num) (show 2≤x by linarith only [hlo,hj])
     norm_num at h
     exact (h.trans (le_abs_self _)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_bill j))
  _≤_:=by rw [←exp_nat_mul, ←exp_add, ←exp_add,exp_le_exp];exact le_of_eq (by ring)
lemma growth: ∃C:ℝ,0<C∧ ∀(j:ℕ) (s:ℂ), ‖s‖ ≤4*2^j→
  ‖xi K s‖ ≤exp (C*bill j):=by
 obtain ⟨A,hA,h⟩:=moment_bound K
 have hp:=pole_positive K
 refine ⟨A+8+(pole K+2),by positivity,fun j s hs↦ ?_⟩
 obtain ⟨x,hx,hm⟩:=h j
 have hj:=one_le_bill j
 have hi:=le_bill j
 have hs' : ‖s-1‖ ≤ ‖s‖ +1:=by simpa using norm_sub_le s 1
 have hB:=Real.add_one_le_exp (4*bill j)
 have he:=core_bound K s (x:=x)
  (by linarith only [hx,show (0:ℝ)<2^j by positivity])
  (by linarith only [hs,hx,Complex.re_le_norm s])
  (by linarith only [hs,hx,(abs_le.mp (Complex.abs_re_le_norm s)).1])
 have he' : ‖xi K s-pole K‖ ≤2*exp ((A+8)*bill j):=by
  calc
   _≤exp (4*bill j)*exp (4*bill j)*(exp (A*bill j)+exp (A*bill j)):=
    he.trans (by
     have a: ‖s‖ ≤exp (4*bill j):=by linarith only [hs,hi,hB]
     have b: ‖s-1‖ ≤exp (4*bill j):=by linarith only [hs,hi,hB,hs']
     exact mul_le_mul (mul_le_mul a b (norm_nonneg _) (exp_pos _).le)
      (add_le_add hm hm) (by positivity) (by positivity))
   _=_:=by rw [←two_mul,mul_left_comm _ 2, ←exp_add, ←exp_add];ring_nf
 have h1:1≤exp ((A+8)*bill j):=Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (zero_le_one.trans hj))
 have h2:pole K+2≤exp ((pole K+2)*bill j):=by
  exact (le_mul_of_one_le_right (by positivity) hj).trans
   (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
 have ht:=norm_add_le (xi K s-pole K) (pole K)
 rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hp.le] at ht
 rw [add_mul,exp_add]
 refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (exp_pos _).le))
 linarith only [he',le_mul_of_one_le_left hp.le h1]
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical
variable {S T U K X:Type} [Field K] {v:AbsoluteValue K ℝ}
 {W:Finset S→ℝ}
variable {I:Type*}
lemma scaleBot_eq_pow {r:ℝ} (hr:r≠0) (x:WithBot ℝ):
  scaleBot r x=logBot (expBot x^r):=by
 induction x with
 | bot=>simp [hr]
 | coe x=>
  simp [Real.rpow_def_of_pos (Real.exp_pos _),mul_comm,scaleBot_coe]
lemma tendsto_scaleBot {l:Filter I} {r:ℝ} {x:WithBot ℝ}
  {s:I→ℝ} {y:I→WithBot ℝ}
  (hr:0<r) (hs:Tendsto s l (𝓝 r)) (hy:Tendsto y l (𝓝 x)):
  Tendsto (fun i=>scaleBot (s i) (y i)) l (𝓝 (scaleBot r x)):=by
 rw [scaleBot_eq_pow hr.ne']
 refine Tendsto.congr' ?_ ((continuous_logBot.tendsto _).comp
  (((continuous_expBot.tendsto _).comp hy).rpow hs (.inr hr)))
 filter_upwards [hs.eventually (eventually_gt_nhds hr)] with i hi
 exact (scaleBot_eq_pow hi.ne' _).symm
lemma tendsto_soft {J:Type*} [Fintype J] {l:Filter I} {r:ℝ}
   {x:J→WithBot ℝ} {s:I→ℝ} {y:I→J→WithBot ℝ}
   (hr:0≤r) (hs:Tendsto s l (𝓝 r)) (hn: ∀ᶠ i in l,0≤ s i)
   (hy: ∀j,Tendsto (fun i=>y i j) l (𝓝 (x j))):
   Tendsto (fun i=>soft (s i) (y i)) l (𝓝 (soft r x)):=by
 rcases eq_or_lt_of_le hr with rfl|hp
 · have h0:Tendsto (fun i=>soft 0 (y i)) l (𝓝 (soft 0 x)):=
     ((continuous_soft hr).tendsto _).comp (tendsto_pi_nhds.mpr hy)
   have h1:Tendsto (fun i=>soft 0 (y i)+ ↑(s i*Real.log (Fintype.card J))) l
      (𝓝 (soft 0 x)):=by
     simpa [Function.comp_def] using h0.add ((WithBot.isEmbedding_coe.continuous.tendsto _).comp
      (hs.mul_const (Real.log (Fintype.card J))))
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
   · filter_upwards [hn] with i hi
     rw [soft_zero]
     exact Finset.sup_le fun j _=>le_soft hi _ j
   · filter_upwards [hn] with i hi
     exact soft_le_add_log_card hi (fun j=>le_soft hr _ j)
 · simp only [soft,ite_eq_right hp.ne']
   refine Tendsto.congr' ?_ (tendsto_scaleBot hp hs ((continuous_logBot.tendsto _).comp
     (tendsto_finsetSum _ fun j _=>(continuous_expBot.tendsto _).comp
      (tendsto_scaleBot (inv_pos.mpr hp) (hs.inv₀ hp.ne') (hy j)))))
   filter_upwards [hs.eventually (eventually_gt_nhds hp)] with i hi
   rw [ite_eq_right hi.ne']
   rfl
lemma width_move (p:Price W v) [Fintype T] [Nonempty T]
  (f g:T→S) {D:ℝ} (h: ∀i,p.d (f i) (g i)≤D):
  |W (Finset.univ.image f)-W (Finset.univ.image g)| ≤ Fintype.card T*D:=by
 let L:=Layout.shared (@id T) (Fin 2)
 let t:=shared T (Fin 2) K
 have eqn (f:T→S):
   p.real (L.map f) t=W (Finset.univ.image f)*Real.log 2:=by
  have hh:=(p.pull f).val_shared (@id T) (Fin 2)
  simpa [FlexPrice.real,pull_val,L,t] using congrArg (WithBot.unbotD 0) hh
 have hh:=p.move_le L t f g (fun i _=>h i)
 rw [eqn,eqn, ←sub_mul,abs_mul,abs_of_pos (Real.log_pos (by norm_num:(1:ℝ)<2))]
  at hh
 rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,Nat.card_eq_fintype_card,
   ←mul_assoc,mul_comm D] at hh
 exact le_of_mul_le_mul_right (by simpa using hh) (Real.log_pos (by norm_num:(1:ℝ)<2))
lemma width_le (p:Price W v) (a:S) {s:Finset S} (hs:s.Nonempty)
  {D:ℝ} (h: ∀i∈ s,p.d i a≤D):
  W s≤ s.card*D:=by
 have:=hs.to_subtype
 have hh:=le_of_abs_le (p.width_move ((↑):s→S) (fun _=>a) (fun i=>h i i.2))
 rw [show Finset.univ.image ((↑):s→S)= s by ext;simp] at hh
 rw [show Finset.univ.image (fun _:s=>a)={a} by ext;simp [eq_comm]] at hh
 simpa [p.width_singleton] using hh
lemma eventually_width_le {Ws:I→Finset S→ℝ} (l:Filter I)
  (ps: ∀i,Price (Ws i) v)
  (hb: ∀a b, ∃C, ∀ᶠ i in l,(ps i).d a b≤C)
  {s:Finset S} (hs:s.Nonempty):
  ∃C, ∀ᶠ i in l,Ws i s≤C:=by
 let a:=hs.choose
 choose C hC using fun x=>hb x a
 refine ⟨s.card*s.sup' hs C, ?_⟩
 filter_upwards [eventually_all.mpr (fun x:s=>hC x)] with i hi
 exact (ps i).width_le a hs (fun x hx=>(hi ⟨x,hx⟩).trans (Finset.le_sup' _ hx))
lemma eventually_val_le {Ws:I→Finset S→ℝ} (l:Filter I)
   (ps: ∀i,Price (Ws i) v)
   (hb: ∀a b, ∃C, ∀ᶠ i in l,(ps i).d a b≤C)
   [Finite X] (L:Layout S X) (t:X→K):
   ∃C, ∀ᶠ i in l,(ps i).val L t≤C:=by
 cases isEmpty_or_nonempty X
 · have:t=0:=funext isEmptyElim
   exact ⟨⊥,Eventually.of_forall fun i=>by simp [this]⟩
 cases isEmpty_or_nonempty S
 · let x:=Classical.arbitrary X
   have:t=(fun _=>t x):=funext fun _=>congrArg t (L.separate isEmptyElim)
   rw [this]
   exact ⟨_,Eventually.of_forall fun i=>((ps i).val_const L _).le⟩
 let s:=insert (Classical.arbitrary S) L.finite_supp.toFinset
 have hs:s.Nonempty:=Finset.insert_nonempty ..
 obtain ⟨b,hb'⟩:=(Set.finite_range (fun x=>logBot (v (t x)))).bddAbove
 obtain ⟨C,hC⟩:=eventually_width_le l ps hb hs
 refine ⟨b+ ↑(C*Real.log (Nat.card X)), ?_⟩
 filter_upwards [hC] with i hi
 exact ((ps i).val_le_of_entry_le hs (by simp [s]) (fun x=>hb' ⟨x,rfl⟩)).trans
   (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi
    (Real.log_nonneg (by exact_mod_cast Nat.card_pos)))))
private lemma hasLim {Y:Type*} [TopologicalSpace Y] [Nonempty Y]
  {s:Set Y} (hs:IsCompact s)
  {u:Ultrafilter I} {f:I→Y} (h: ∀ᶠ i in u,f i∈ s):
  Tendsto f u (𝓝 (limUnder u f)):=by
 obtain ⟨a,_,ha⟩:=hs.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr h)
 exact tendsto_nhds_limUnder ⟨a,ha⟩
theorem compact {Ws:I→Finset S→ℝ} (u:Ultrafilter I)
  (ps: ∀i,Price (Ws i) v)
  (hb: ∀a b, ∃C, ∀ᶠ i in u,(ps i).d a b≤C):
  ∃W, ∃p:Price W v,
   (∀{X:Type} [Finite X] (L:Layout S X) (t:X→K),
    Tendsto (fun i=>(ps i).val L t) u (𝓝 (p.val L t)))∧
   (∀a b,Tendsto (fun i=>(ps i).d a b) u (𝓝 (p.d a b)))∧
   (∀s:Finset S,s.Nonempty→Tendsto (fun i=>Ws i s) u (𝓝 (W s))):=by
 let w s:=limUnder u (fun i=>Ws i s)
 have hw (s:Finset S) (hs:s.Nonempty):
   Tendsto (fun i=>Ws i s) u (𝓝 (w s)):=by
  obtain ⟨_,hh⟩:=eventually_width_le u ps hb hs
  exact hasLim isCompact_Icc (hh.mono fun i hi=>⟨(ps i).width_nonneg _ hs,hi⟩)
 have hn (s:Finset S) (hs:s.Nonempty):0≤w s:=
  ge_of_tendsto (hw s hs) (.of_forall fun i=>(ps i).width_nonneg _ hs)
 let f {X:Type} [Finite X] (L:Layout S X) (t:X→K):=
  limUnder u (fun i=>(ps i).val L t)
 have hf {X:Type} [Finite X] (L:Layout S X) (t:X→K):
   Tendsto (fun i=>(ps i).val L t) u (𝓝 (f L t)):=by
  obtain ⟨_,hh⟩:=eventually_val_le u ps hb L t
  exact hasLim isCompact_Icc (hh.mono fun _ hi=>⟨bot_le,hi⟩)
 have m:Model (F:=fun _:I=>K) u (fun _=>id):=by constructor<;> simp
 refine ⟨w,{
  toFlexPrice:=m.flexPrice (w:=fun _=>v) (fun _=> .of_forall fun _=>rfl)
   (fun i=>(ps i).toFlexPrice) f hf
  width_nonneg:=hn
  width_singleton a:=tendsto_nhds_unique_of_eventuallyEq (hw _ (by simp))
   tendsto_const_nhds (.of_forall fun i=>(ps i).width_singleton a)
  direct:= ?_
 },hf,fun a b=>hw _ (by simp),hw⟩
 intro X J _ _ s L t hs hL ht
 exact tendsto_nhds_unique_of_eventuallyEq (hf L _)
  (tendsto_soft (hn s hs) (hw s hs)
   (.of_forall fun i=>(ps i).width_nonneg s hs) (fun j=>hf L (t j)))
  (.of_forall fun i=>(ps i).direct hs hL ht)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Metric Filter Set
open scoped Topology
variable (K:Type*) [Field K] [NumberField K] [IsGalois ℚ K]
def normxi (s:ℂ):=xi K s/pole K
abbrev Spectrum:=Σ z:ℂ,Fin (analyticOrderNatAt (normxi K) z)
lemma pole_ne:(pole K:ℂ)≠0:=by exact_mod_cast (pole_positive K).ne'
lemma normxi_entire:Differentiable ℂ (normxi K):=
 (xi_entire K).div_const _
lemma normxi_zero:normxi K 0=1:=by
 rw [normxi, ←xi_symm,sub_zero,xi_one,div_self (pole_ne K)]
lemma order_cast (z:ℂ):
  (analyticOrderNatAt (normxi K) z:ℕ∞)=analyticOrderAt (normxi K) z:=by
 apply ENat.natCast_toNat
 intro h
 have h0:=(AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
  (normxi_entire K).analyticAt).mp h
 have h1:=normxi_zero K
 rw [h0] at h1
 simp at h1
variable {K}
namespace Spectrum
variable (w:Spectrum K)
abbrev z:=w.1
lemma root:xi K w.z=0:=by
 have h:analyticOrderAt (normxi K) w.z≠0:=by
  rw [←order_cast]
  exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) w.2.isLt).ne'
 have hz:=(analyticOrderAt_ne_zero.mp h).2
 exact (div_eq_zero_iff.mp hz).resolve_right (pole_ne K)
lemma strip:w.z.re∈ Ioo (0:ℝ) 1:=zeros_strip K w.root
lemma ne:w.z≠0:=fun e↦(by simpa [e] using w.strip.1)
def sheet (s:ℂ):=(s-w.z)/(-w.z)
omit [IsGalois ℚ K] in
lemma sheet_diff (s:ℂ):HasDerivAt w.sheet (1/ -w.z) s:=
 ((hasDerivAt_id' s).sub_const w.z).div_const _
omit [IsGalois ℚ K] in
lemma sheet_entire:Differentiable ℂ w.sheet:=fun s↦(w.sheet_diff s).differentiableAt
lemma sheet_nz {s:ℂ} (h:s≠w.z):w.sheet s≠0:=
 div_ne_zero (sub_ne_zero.mpr h) (neg_ne_zero.mpr w.ne)
lemma sheet_order (s:ℂ):analyticOrderAt w.sheet s= if s=w.z then 1 else 0:=by
 split
 · apply (w.sheet_entire.analyticAt s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
   · simp [sheet, *]
   · rw [(w.sheet_diff s).deriv]
     exact div_ne_zero one_ne_zero (neg_ne_zero.mpr w.ne)
 · exact analyticOrderAt_eq_zero.mpr (.inr (w.sheet_nz ‹_›))
end Spectrum
def missing (S:Finset (Spectrum K)) (s:ℂ):ℕ∞ :=
 ∑n,if (⟨s,n⟩:Spectrum K)∈ S then 0 else 1
omit [IsGalois ℚ K] in
lemma missing_step {S:Finset (Spectrum K)} {w:Spectrum K}
  (h:w∉ S) (s:ℂ):
  missing S s=(if s=w.z then 1 else 0)+missing (insert w S) s:=by
 have h1:(if s=w.z then 1 else 0:ℕ∞)= ∑n,if (⟨s,n⟩:Spectrum K)=w then 1 else 0:=by
  split
  · obtain ⟨z,n⟩:=w
    obtain rfl:s=z:= ‹_›
    simp
  · symm;exact Finset.sum_eq_zero fun _ _↦ite_eq_right (fun e↦ ‹¬s=w.z› (congrArg Sigma.fst e))
 rw [h1,missing,missing, ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun n _↦ ?_
 by_cases e:(⟨s,n⟩:Spectrum K)=w<;> simp [e,h]
structure Residual (S:Finset (Spectrum K)) (g:ℂ→ℂ):Prop where
 hd:Differentiable ℂ g
 factor (s):normxi K s=(∏w∈ S,w.sheet s)*g s
 ord (s):analyticOrderAt g s= missing S s
lemma peel (S:Finset (Spectrum K)): ∃g,Residual S g:=by
 induction S using Finset.induction_on with
 | empty=>
  exact ⟨normxi K,normxi_entire K,by simp,by simp [missing,order_cast]⟩
 | @insert w S hw ih=>
  obtain ⟨g,hg⟩:=ih
  have hz:g w.z=0:=by
    apply apply_eq_zero_of_analyticOrderAt_ne_zero
    rw [hg.ord,missing_step hw];simp
  let f (s):= -w.z*dslope g w.z s
  have hd:Differentiable ℂ f:=
    (differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
     hg.hd.differentiableOn)).const_mul _
  have he:g=w.sheet*f:=by
    funext s
    unfold f
    rw [Pi.mul_apply,Spectrum.sheet, ←mul_assoc,div_mul_cancel₀ _ (neg_ne_zero.mpr w.ne)]
    exact (show _ from (sub_smul_dslope g w.z s).trans (by rw [hz,sub_zero])).symm
  refine ⟨f,hd,fun s↦ ?_,fun s↦ ?_⟩
  · rw [hg.factor,Finset.prod_insert hw,he,Pi.mul_apply];ac_rfl
  · have h:=(hg.ord s).trans (missing_step hw s)
    rw [he,analyticOrderAt_mul (w.sheet_entire.analyticAt s) (hd.analyticAt s),w.sheet_order] at h
    split at h<;> simpa using h
variable {S:Finset (Spectrum K)} {g:ℂ→ℂ}
lemma Residual.zero (h:Residual S g):g 0=1:=by
 rw [←normxi_zero K,h.factor,Finset.prod_eq_one,one_mul]
 intro w _
 rw [Spectrum.sheet,zero_sub,div_self (neg_ne_zero.mpr w.ne)]
variable (K)
lemma peel_bound: ∃C:ℝ,0<C∧ ∀(j:ℕ) (S:Finset (Spectrum K)) (g:ℂ→ℂ),
   (∀w∈ S, ‖w.z‖ ≤2^j)→Residual S g→
   (S.card:ℝ)≤C*bill j∧
    ∀s, ‖s‖ ≤2^j→ ‖g s‖ ≤Real.exp (C*bill j):=by
 obtain ⟨A,hA,h⟩:=growth K
 let D:= |Real.log (pole K)|
 let C:=A+D
 have hp:=pole_positive K
 have hD:0≤D:=abs_nonneg _
 refine ⟨C,add_pos_of_pos_of_nonneg hA hD,fun j S g hS hg↦ ?_⟩
 have hj:=one_le_bill j
 have hx:0<(2:ℝ)^j:=by positivity
 have hnorm (z) (hz: ‖z‖ =4*2^j): ‖normxi K z‖ ≤Real.exp (C*bill j):=by
   rw [normxi,norm_div,norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
   refine (h j z hz.le).trans ?_
   rw [←Real.exp_log hp, ←Real.exp_add,Real.exp_le_exp]
   have a: -Real.log (pole K)≤D*bill j:=
    (neg_le_abs _).trans (le_mul_of_one_le_right hD hj)
   unfold C
   linarith only [a]
 have hb (s:ℂ) (hs: ‖s‖ ≤2^j):
    ‖g s‖ ≤Real.exp (C*bill j-S.card):=by
   refine norm_le_of_forall_mem_frontier_norm_le (U:=ball 0 (4*2^j)) isBounded_ball
    hg.hd.diffContOnCl ?_ (subset_closure (mem_ball_zero_iff.mpr (by linarith only [hs,hx])))
   rw [frontier_ball _ (by positivity)]
   intro z hz
   rw [mem_sphere_zero_iff_norm] at hz
   rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
   refine le_trans ?_ (hnorm z hz)
   rw [hg.factor,norm_mul,norm_prod]
   refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
   rw [←mul_one (S.card:ℝ),Real.exp_nat_mul, ←Finset.prod_const]
   refine Finset.prod_le_prod₀ (fun _ _↦(Real.exp_pos _).le) fun w hw↦ ?_
   refine Real.exp_one_lt_d9.le.trans ?_
   rw [Spectrum.sheet,norm_div,norm_neg,le_div_iff₀ (norm_pos_iff.mpr w.ne)]
   linarith only [norm_sub_norm_le z w.z,hS w hw,hz,norm_nonneg w.z]
 constructor
 · have h0:=hb 0 (by simp)
   rw [hg.zero,norm_one,Real.one_le_exp_iff] at h0
   exact sub_nonneg.mp h0
 · intro s hs
   exact (hb s hs).trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
lemma spectrum_finite (j:ℕ):{w:Spectrum K | ‖w.z‖ ≤2^j}.Finite:=by
 by_contra hinf
 obtain ⟨C,_,h⟩:=peel_bound K
 obtain ⟨n,hn⟩:=exists_nat_gt (C*bill j)
 obtain ⟨S,hS,rfl⟩:=Set.Infinite.exists_subset_card_eq hinf n
 obtain ⟨g,hg⟩:=peel S
 exact hn.not_ge (h j S g (fun _ hw↦hS hw) hg).1
def packet (j:ℕ):=(spectrum_finite K j).toFinset
variable {K}
@[simp] lemma mem_packet {j:ℕ} {w:Spectrum K}:
 w∈ packet K j↔ ‖w.z‖ ≤2^j:=Finite.mem_toFinset _
lemma Residual.nz {j:ℕ} (h:Residual (packet K j) g) (s:ℂ) (hs: ‖s‖ ≤2^j):
  g s≠0:=by
 intro he
 have ho:=analyticOrderAt_ne_zero.mpr ⟨h.hd.analyticAt s,he⟩
 rw [h.ord] at ho
 simp [missing,Spectrum.z,hs] at ho
variable (K)
lemma packet_mono:Monotone (packet K):=by
 intro i j h w hw
 exact mem_packet.mpr ((mem_packet.mp hw).trans (pow_le_pow_right₀ (by norm_num) h))
lemma packet_top:Tendsto (packet K) atTop atTop:=by
 refine tendsto_atTop.mpr fun S↦ ?_
 exact S.eventually_all.mpr fun w _↦by
  simp only [mem_packet]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_ge_atTop _)
lemma packet_card: ∃C:ℝ,0<C∧ ∀j,((packet K j).card:ℝ)≤C*bill j:=by
 obtain ⟨C,hC,h⟩:=peel_bound K
 refine ⟨C,hC,fun j↦ ?_⟩
 obtain ⟨g,hg⟩:=peel (packet K j)
 exact (h _ _ _ (fun _ hw↦mem_packet.mp hw) hg).1
lemma countable_spectrum:Countable (Spectrum K):=by
 have:(Set.univ:Set (Spectrum K)).Countable:=by
  refine (Set.countable_iUnion (fun j↦(spectrum_finite K j).countable)).mono ?_
  intro w _
  obtain ⟨j,h⟩:=pow_unbounded_of_one_lt ‖w.z‖ (show (1:ℝ)<2 by norm_num)
  exact mem_iUnion.mpr ⟨j,h.le⟩
 exact Set.countable_univ_iff.mp this
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical
open WireGeometry
class Geometry:Prop where
 laws {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
  (p:Price W v):WireLaws p.d
 cat {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
  (p:Price W v) {t:ℝ} (ht:t∈ Set.Icc 0 1) {a b m:S}
  (h:Between p.d a b m t) (z:S):
  p.d m z^2≤(1-t)*p.d a z^2+t*p.d b z^2-t*(1-t)*p.d a b^2
 insert_many {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
  (p:Price W v) {I:Type}
  (a b:I→S) (t:I→ℝ) (ht: ∀i,t i∈ Set.Icc 0 1):
  ∃W' :Finset (S⊕I)→ℝ, ∃q:Price W' v,q.Extends Sum.inl p∧
   ∀i,Between q.d (.inl (a i)) (.inl (b i)) (.inr i) (t i)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end
