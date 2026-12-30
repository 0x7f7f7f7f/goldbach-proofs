import Conjectures.Bsd.ClosureExportShaSeedMainMega.M01Statement
import Conjectures.CenterManuscripts.FieldSystemVerification
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P101
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square
namespace Archive
instance:Camp.main.G.Pocket:=by
  constructor
  have h:logHorizonCore≤hlog horizonH:=by
    have l:=horizonH_bounds
    (revert l;refine (ask (ad (ad start logHorizonCore) horizonH) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩ l)
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le l.1)).mpr l.1
  exact ((Slack_horizon_gap (i:=600000000) (by decide)).shrink (SlackS_cmp _).1).trans_grow
    (Grow.of_nonneg_le logHorizonCore_pos.le h)
end Archive
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory
namespace RFS.Cross.Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
variable (i:Fin r.grid.n)
abbrev block:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V (r.time i.succ)).obj) ((S.V (r.time i.castSucc)).obj)) :=
 S.send (D.pow q d) _ _
def insertMap:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((r.B i.succ).obj) ((r.B i.castSucc).obj)) :=
 (r.block i).subMap _ _ ((S.tape.module_sol R.hist).pow q r.pos.le (r.step_eq i).le)
def digit:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((r.B i.castSucc).obj) ((S.V d).obj)) :=
 (S.tape.digit q d _).comp (r.includeMap i.castSucc)
lemma incl_insert :
 (r.includeMap i.castSucc).comp (r.insertMap i) =
  (r.block i).comp (r.includeMap i.succ):=rfl
lemma inj_insert:Injective (r.insertMap i) :=
 λ _ _ h=>(r.X _).incl_injective
  (S.send_pow_inj q r.pos.le (r.step_eq i).le (congrArg (r.includeMap i.castSucc) h))
lemma range (j):(r.includeMap j).range=r.X j:=(r.X j).range_incl
lemma ker_digit:(r.digit i).ker=(r.insertMap i).range:=by
 have inj:Injective (r.includeMap i.castSucc):=(r.X _).incl_injective
 apply Hom.map_injective inj
 change (r.includeMap i.castSucc).map
  ((r.includeMap i.castSucc).comap (S.tape.digit q d (r.time i.castSucc)).ker)=_
 rw [Hom.map_comap,r.range, <- Hom.map_top (r.insertMap i), <- Hom.comp_map,
  r.incl_insert,Hom.comp_map,Hom.map_top,r.range]
 exact S.tape.ker_digit_sol r.away r.pos.le (r.step_eq i)
def path:Sweep (R.can s s.val.width).face (S.V d) r.B where
 ev:=r.ev
 digit:=r.digit
 insert:=r.insertMap
 inj:=r.inj_insert
 ker:=r.ker_digit
 start:=r.vol_last
 coat j:=(R.can s (r.time j)).coat
 neutral j:=(S.neutral _).sub (S.tape.neutral_sol R.hist _)
 neutral_target:=S.neutral d
 integral_ev j:=r.facts.eval _
 integral_insert i:=by
  have h:(S.V _).Integral (S.V _) (r.block i) :=
   S.send_integral (D.good_pow q r.pos.le) (D.wc_pow _ r.pos.le (r.step_eq i).le)
  exact h.subMap _ _ (S.tape.neutral_sol R.hist _).good (S.tape.neutral_sol R.hist _).good
   ((S.tape.module_sol R.hist).pow q r.pos.le (r.step_eq i).le)
 integral_digit i:=by
  have h:(S.V _).Integral (S.V d) (S.tape.digit q d (r.time i.castSucc)) :=
   S.tape.digit_integral ..
  exact h.comp ((S.V _).integral_incl _ (S.tape.neutral_sol R.hist _).good)
end OAI.NumberTheory.RFS.Cross.Run
end
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
lemma priceTheory:PriceTheory:=by
 let:=basicPriceTheory
 refine { diag:=λS _ hp _ hx=>S.price_const hp hx
          asymptote:=λS _ hp=>S.asymptote_price hp
          inc := ?_ }
 intro D S p hp I J hd c d hc kd
 let Q:=S.meter.eval ∘ c
 let R:=S.meter.eval ∘ d
 have hQ:∀ v,Lives S.cheapLattice (Q v):=λv=>S.cheap_eval _
 have hR:∀ v,Lives S.cheapLattice (R v):=λv=>S.cheap_eval _
 refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg ?_)) (S.increment hp hQ hR)
 intro v _
 apply mul_nonneg v.weight_pos.le
 rw [pair_comm]
 refine le_trans (Finset.sum_nonneg ?_) (S.support_lives hp Q (hR v))
 intro u _
 exact mul_nonneg u.weight_pos.le (S.meter.pair_eval_disjoint (hc u) (kd v) hd).ge
end OAI.NumberTheory.RFS
noncomputable section
namespace OAI.NumberTheory
namespace RFS.Cross.Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
def piece (Z:S.tape.Cut) (j) :=
 (r.includeMap j).comap (S.tape.sec R.hist Z (r.time j))
lemma map_piece (Z j) :
  (r.includeMap j).map (r.piece Z j)=S.tape.sec R.hist Z (r.time j):=by
 rw [piece,Hom.map_comap,r.range,inf_eq_right.mpr]
 exact S.tape.sec_le_sol ..
lemma len_piece (Z j):len (r.piece Z j)=len (S.tape.sec R.hist Z (r.time j)):=by
 rw [← r.map_piece,Hom.len_map_of_injective]
 exact (r.X _).incl_injective
lemma ev_piece (Z j) :
  (r.path.ev j).map (r.piece Z j)=(S.ev s _).map (S.tape.sec R.hist Z (r.time j)):=by
 rw [← r.map_piece, <- Hom.comp_map]
 rfl
lemma ev_piece_le {Z} (h:S.Fine Z) (j) :
  (r.path.ev j).map (r.piece Z j)<=S.view s Z:=by
 rw [r.ev_piece]
 exact ((S.ev s _).map_mono (S.tape.sec_le_sat ..)).trans (r.facts.ev_le h _)
lemma digit_piece (Z) (i:Fin r.grid.n) :
  (r.path.digit i).map (r.piece Z i.castSucc) =
   (S.tape.digit q d _).map (S.tape.sec R.hist Z (r.time i.castSucc)):=by
 rw [← r.map_piece, <- Hom.comp_map]
 rfl
lemma digit_piece_le {Z} (h:S.tape.Small Z) (i:Fin r.grid.n) :
  (r.path.digit i).map (r.piece Z i.castSucc)<=S.tape.read q d Z:=by
 rw [r.digit_piece]
 exact ((S.tape.digit _ _ _).map_mono (S.tape.sec_le_sat ..)).trans
  (S.tape.digit_sat_le_read q d _ h)
lemma comap_piece (Z) (i:Fin r.grid.n) :
  (r.path.insert i).comap (r.piece Z i.castSucc)=r.piece Z i.succ:=by
 change (r.insertMap i).comap _=_
 rw [piece,piece, <- Hom.comp_comap,r.incl_insert,Hom.comp_comap,block,
  S.tape.comap_sec_block r.away r.pos.le (r.step_eq i).le]
lemma piece_hn (j) :
  r.piece (S.tape.hn R.hist (r.time j)) j = ⊤ := by
 rw [piece,(S.tape.opt_hn _ _).sec_eq le_rfl]
 apply top_unique
 rw [← Hom.gc,Hom.map_top,r.range]
end Cross.Run
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Square
open NSA Growth ScaleSeq HX
open XTR
structure Album (z:Station) (p:Concert) where
 book:p.Book (z.V 1)
 side:Temp p.I->Lane p.I lanes->(fixed ℝ)->z.C.Zone z.w
 legal_side:Legal side
 good (v l a):GoodCut z.toPlates z.grid (side v l a)
 cut (v l a):z.restrict (side v l a) 1=(book.flag v l).cut a
end Square
end OAI.NumberTheory.RankCircuits
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA HX Growth ScaleSeq
open scoped OAI.NumberTheory.EllipticRank.FQ
namespace Showpiece
variable {z:Playhouse} (b:Showpiece z)
structure Imprint (z:Playhouse) (v:View) (k:(z.I0 v).U)
  (graph:∀ r,(z.gauge v).C.Zone (Knobs.prod (z.wire v r) (z.wire v r))):Prop where
 sharp:(z.I0 v).Sharp k
 solo:graph .solo=z.pins v k
 ear (j):(graph .big).image ((z.ear v j).prod (z.ear v j))<=graph .solo
structure Signed (t:Souvenirs z):Prop where
 sharp v {x}:(z.raw v).Width x->(z.I0 v).Sharp (t.cube x)
 solo v {x}:(z.raw v).Width x →
  (b.plates v .solo).v x=z.pin v (t.cube x)
 chorus v {x}:(z.raw v).Width x →
  (b.plates v .big).v x=Zone.pi (λ _:T0=>(b.plates v .solo).v x)
 ev v {s x}:((z.raw v).Live s\/(z.raw v).Extra s)->(z.raw v).Width x →
  Imprint z v (t.card s x 1) (λr=>((b.plates v r).ev s x).graph.zone)
 br v {s A}:(z.raw v).Live s->(z.raw v).CheapB A →
  Imprint z v (t.card s s.mu A) (λr=>((b.plates v r).br s A).graph.zone)
 mask {c f}:(z.raw .high).Client c->(z.raw .high).Filled c f →
  ((b.plates .high .solo).maskCols c.s c.x c.y f ⊥).zone =
   (z.NA .high (t.cart c f)).image t.out
end Showpiece
end OAI.NumberTheory.EllipticRank.Casting
end
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA HX Growth ScaleSeq
lemma Playhouse.mesh (z:Playhouse) (v:View):MeshParameters (z.raw v) :=
 ⟨le_trans (by norm_num) z.size.bound_K0.1,z.sound.finish.gaps.2.2.2.1.mono z.sound.finish.rG.le⟩
lemma Playhouse.rebate (z:Playhouse) (v:View) :
  letI:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
  (Much (Ej 12) ((z.gauge v).δ.val) 1):=by
 have:=(z.raw v).g_small
 rw [δ]
 have e:=(Ej_gap (show 12<15 by decide)).invTiny
 have b:v.level.Mod (Ej 15)⁻¹ :=
  Scale.Mod.of_between v.level.mod_one (inv_pos.mpr (castEj_pos 15)).le
   (inv_le_one_of_one_le₀ (one_le_two.trans (Ej_two_le 15)))
 have t:v.level.Mod (Ej 12) :=
  Scale.Mod.mono (show (EjS 12).Mod (Ej 12) from (EjS_cmp _).2)
   ((castEj_lt (show 12<17 by decide)).le.trans v.range.1)
 have u:=((Scale.res_approx b).symm.shrink t).trans (AlmostEq.ofTiny e)
 simpa only [AlmostEq,sub_zero] using u
structure Showpiece.Premiere {z:Playhouse} (b:Showpiece z):Prop
  extends b.Ready where
 souvenirs:∃ t,b.Signed t
 veto:Geo.Veto (Ej 20) (z.I0 .high).env (z.I0 .high).stock
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
structure Roller (P:Setup K S) (L J:Type) where
 I:Type
 [finite:Fintype I]
 [nonempty:Nonempty I]
 α:Type
 x:Desk P α
 rods:α->I->Letter K L J
 pads:α->I->(Gal(K/ℚ))->Rod K L
 inj:∀ a b,rods a=rods b->pads a=pads b->a=b
instance rinsta0a6aae2:rankInstanceType (@Roller.finite) := @Roller.finite
instance rinst91f20164:rankInstanceType (@Roller.nonempty) := @Roller.nonempty
variable [Fintype J]
structure Roller.Ready (r:Roller P L J) (k:Kit K) (s:Stamp) (n:ℕ)
  (c g:ℝ) (u:J->ℝ) (v w:ℝ):Prop where
 tag (i σ j):r.x.Tagged (entry n s σ) (λa=>r.pads a i σ j)
 pad (a i σ):Tin.Box (k.coord L) w (r.pads a i σ)
 bound (a i):Rect.bound k u v (r.rods a i)
 ent:((((finrank ℚ K:ℝ))*Nat.card L))*((∑ j,u j)+v+(((finrank ℚ K:ℝ))*w - bill s n g ((finrank ℚ K:ℝ))))<=r.x.e/Nat.card r.I
 ht:r.x.ht/Nat.card r.I<=((((finrank ℚ K:ℝ))*Nat.card L))*qwj k s n c g w
variable [Grading P] (k:Kit K) [Fintype L] [Nonempty L]
variable [PrismAPI] [IsGalois ℚ K]
lemma spin (s:Stamp) {n:ℕ} (hn:0<s.m n) {c:ℝ} (pack:Sharp.Packets P c)
   (u:J->ℝ) (v:ℝ) {w g:ℝ} (hw:10<=w) (hg:1<=g) :
   ∃ r:Roller P L J,r.Ready k s n c g u v w:=by
 classical
 choose a sw en ht using λσ=>qXy pack k s hn hw hg σ
 obtain ⟨I,fJ,nJ,b,copy⟩:=align L a
 have sw' (σ):=(sw σ).copy (copy σ)
 obtain ⟨α,x,l,il,bl,el,hl⟩:=fresh (P:=P) (I:=I) (L:=L) k u
 obtain ⟨β,y,r,ir,br,er,hr⟩:=zq6 (P:=P) (I:=I) (L:=L) k v
 let z σ:=(b σ).desk
 let X:=x.pair y
 let Y:=Desk.pi z
 let wheel:Roller P L J:={
   I:=I
   α:=_
   x:=X.pair Y
   rods:=λa i=>(l a.1.1 i,r a.1.2 i)
   pads:=λa i σ j=>(b σ).signal (a.2 σ) (i,j)
   inj:=λ _ _ e h=>Prod.ext (Prod.ext
    (il (funext λi=>congrArg Prod.fst (congrFun e i)))
    (ir (funext λi=>congrArg Prod.snd (congrFun e i))))
    (funext λσ=>(b σ).inj (funext λij =>
     congrFun (congrFun (congrFun h ij.1) σ) ij.2))
 }
 have tot (p:ℝ):((((finrank ℚ K:ℝ))*Nat.card L))*p = ∑ _:(Gal(K/ℚ)),Nat.card L*p:=by
   rw [Finset.sum_const,Finset.card_univ, <- Nat.card_eq_fintype_card (α:=(Gal(K/ℚ))),
    IsGalois.card_aut_eq_finrank,nsmul_eq_mul,mul_assoc]
 refine ⟨wheel,⟨?_,(λ _ i σ j=>(sw' σ).mem _ (i,j.1) _),
   (λ _ _=>⟨bl _ _,br _ _⟩), ?_,?_⟩⟩
 · intro i σ j
   let f a:=(b σ).signal a (i,j)
   let m:=hue P n s σ
   exact m.carry (m.carry ((sw' σ).tag (i,j)) ((Desk.carry_pi z σ).comp f))
    ((X.carry_snd Y).comp (λy=>f (y σ)))
 · change _<=((x.pair y).pair (Desk.pi z)).e/Nat.card I
   rw [Desk.e_pair,Desk.e_pair,add_div,add_div,mul_add,mul_add]
   refine add_le_add (add_le_add el er) ?_
   rw [Desk.e_pi,Finset.sum_div,tot]
   refine Finset.sum_le_sum λσ _ => ?_
   rw [qhI L (b σ)]
   exact mul_le_mul_of_nonneg_left ((en σ).trans_eq (copy σ).e.symm) (by positivity)
 · have high:(X.pair Y).ht <= ∑ σ,(z σ).ht :=
    (X.ht_pair Y).trans ((add_le_of_nonpos_left
     ((x.ht_pair y).trans (add_nonpos hl hr))).trans (Desk.ht_pi z))
   change (X.pair Y).ht/Nat.card I<=_
   apply (div_le_div_of_nonneg_right high (by positivity)).trans
   rw [Finset.sum_div,tot]
   refine Finset.sum_le_sum λσ _ => ?_
   rw [qhI L (b σ)]
   exact mul_le_mul_of_nonneg_left ((copy σ).h.trans (ht σ)) (by positivity)
end Rect
open Gate DeskTheory
lemma subadd {F:Flow} [Flow.Laws F] {I A:Type} [Finite I]
  (c:Flow.Ctx F) (f:c.Ω->I->A) :
  c.ent f <= ∑ᶠ i,c.ent (λa=>f a i):=by
 let:=Fintype.ofFinite I
 rw [finsum_eq_sum_of_fintype]
 exact Frost.subarray ..
namespace Scenery
variable {z:Scenery} {r:Shard}
lemma oX {F:Flow} [Flow.Laws F] {A:Type} (c:Flow.Ctx F) (f:c.Ω->z.Seat r->A)
  (x:ℝ) (h:∀ v,c.ent (λa=>f a v)<=(z.aperture v).mass*(z.par*x)) :
  c.ent f/z.stage.E r<=x:=by
 rw [div_le_iff₀' (z.stage.E_pos _), <- z.VR,mul_assoc,xF,finsum_mul]
 exact (subadd c f).trans (FSum.le h)
variable {I:Type} [Fintype I] {s:I->Stamp} {x:ℝ}
set_option maxRecDepth 8900 in
lemma Reach.quiet [PrismAPI] [Spectrum.WAPI] [Laws z.theater.P]
   (h:z.Reach s x) (extraA:z.kit.surcharge<=z.N)
   {α:Type} {d:Desk z.theater.P α} {f:α->z.Song r}
   (tag:∀ i v,z.qAo d (s i) (λa=>f a v))
   (soft:∀ a v,z.Soft x (f a v)) :
   d.H f/z.stage.E r<=1/z.n:=by
 refine oX d.ctx f _ (λv => ?_)
 apply (h.still extraA (λi=>tag i v) (λa=>soft a v)).trans
 rw [par,mul_assoc,mul_one_div_cancel (show (z.n:ℝ)≠0 from z.stage.n_pos.ne'),mul_one,
   mul_comm z.rods]
 refine mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ?_ ?_ (by decide)).trans
   (z.zu9 v)) z.mH.le
 · exact z.dial.eps_pos.le
 · (have u:=(one_le_pow₀ (show 1<=z.dial.M by linarith [z.dial.M_large])).trans z.dial.M_eps';exact (one_le_inv₀ z.dial.eps_pos).mp u)
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable [Fintype L] [Fintype J] (a:Cols K L J) (d:𝓞 K) (k:Kit K)
variable {s:Stamp} {n:ℕ} {c g v top:ℝ} {u:J->ℝ}
namespace Roller
variable (r:Roller P L J)
def output (t:r.α) (i:r.I) (σ:(Gal(K/ℚ))):Rod K L :=
 r.pads t i σ - form a d σ (r.rods t i)
abbrev coords:=r.I×(Gal(K/ℚ))×L×Arch K
def value (t:r.α) (j:r.coords):ℤ :=
 k.coord L (r.output a d t j.1 j.2.1) j.2.2
lemma zbj {t t'} (h:∀ j,r.value a d k t j=r.value a d k t' j) :
  r.output a d t=r.output a d t' :=
 funext λ _=>funext λ _=>(k.coord L).injective (funext λj=>h (_,_,j))
lemma ent_inj:Function.Injective (λt=>(r.rods t,r.output a d t)):=by
 intro t t' h
 obtain ⟨e,q⟩:=Prod.mk.inj h
 refine r.inj _ _ e (funext λi=>funext λσ => ?_)
 simpa [output,e] using congrFun (congrFun q i) σ
variable [IsGalois ℚ K]
omit [Fintype J] in
lemma qlC:(Nat.card r.coords:ℝ)=Nat.card r.I*(((((finrank ℚ K:ℝ))*Nat.card L))*((finrank ℚ K:ℝ))):=by
 simp only [coords,Nat.card_prod,IsGalois.card_aut_eq_finrank]
 simp [Arch,Embeddings.card,mul_assoc]
end Roller
structure Loom (P:Setup K S) (k:Kit K) (s:Stamp) (n:ℕ) (c g:ℝ) (u:J->ℝ) (v top:ℝ)
  (a:Cols K L J) (d:𝓞 K) extends Roller P L J where
 room:Room a d u v top
 ample:g<=curtain k J top g
 ready:toRoller.Ready k s n c g u v (curtain k J top g)
variable {a d k}
namespace Loom
variable (r:Loom P k s n c g u v top a d)
abbrev z:=r.toRoller.output a d
abbrev coord:=r.toRoller.value a d k
lemma qt9 (t t') (j:r.toRoller.coords) :
   |(r.coord t j:ℝ) - (r.coord t' j:ℝ)| < exp (((curtain k J top g))+exp (-g)):=by
 rcases j with ⟨i,σ,p⟩
 have hz (t) : |(k.coord L (form a d σ (r.rods t i)) p:ℝ)| <= exp (((curtain k J top g)) - g - 4) :=
   r.room.size (r.ready.bound t i) σ p
 have dp:=(r.ready.pad t i σ p).diam (r.ready.pad t' i σ p)
 simp only [coord,Roller.value,Roller.output,map_sub,Pi.sub_apply,Int.cast_sub]
 suffices exp ((curtain k J top g))+2*exp (((curtain k J top g))-g-4)<=exp (((curtain k J top g))+exp (-g)) by
   rw [abs_lt]
   constructor <;> linarith [abs_lt.mp dp,abs_le.mp (hz t),abs_le.mp (hz t')]
 rw [exp_add]
 apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
 rw [mul_add,mul_one,add_comm (exp ((curtain k J top g))), <- exp_add]
 gcongr
 apply le_trans (mul_le_mul_of_nonneg_right (show 2<=exp 4 by linarith [add_one_le_exp 4])
   (exp_pos _).le)
 rw [← exp_add]
 apply exp_le_exp.mpr
 linarith
def MQ (m:ℕ) t j :=
 chunk m (((curtain k J top g))+exp (-g)) (r.coord t j)
lemma det {m} (hm:0 < m) {t t'} (e:r.MQ m t=r.MQ m t')
  (h:∀ j,(r.coord t j:ZMod m)=r.coord t' j):r.z t=r.z t' :=
 r.toRoller.zbj a d k λj =>
  chunk_sep hm (r.qt9 t t' j) (congrFun e j) (h j)
variable [Grading P] [IsGalois ℚ K]
lemma supply (m:ℕ) (h:g<=((curtain k J top g)) - log m) :
  r.x.H (r.MQ m)<=Nat.card r.I*(((((finrank ℚ K:ℝ))*Nat.card L))*((finrank ℚ K:ℝ)))*(((curtain k J top g)) - log m+2*exp (-g)):=by
 rw [← r.toRoller.qlC]
 exact chunk_cost _ _ h _
def gap:ℝ :=
 ((((finrank ℚ K:ℝ))*Nat.card L))*((finrank ℚ K:ℝ))*(((curtain k J top g))+2*exp (-g)) - r.x.H r.z/Nat.card r.I
lemma gap_nonneg:0<=r.gap:=by
 rw [gap,sub_nonneg,div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos),← mul_assoc]
 apply (r.x.ctx.ent_mono (g:=r.MQ 1)
  (λ _ _ e=>r.det one_pos e (λ _=>Subsingleton.elim ..))).trans
 simpa using r.supply 1 (by simpa using r.ample)
variable [PrismAPI]
def readout:=r.x.reveal r.z
def load:Batch P k n s a d u v where
 I:=r.I
 α:=r.α
 x:=r.readout.k
 f:=r.rods
 tag i:=by
  intro σ j
  let m:=hue P n s σ
  have pad:=m.carry (show m.check _ _ from r.ready.tag i σ j)
   (r.readout.kernel.carry.comp (λt=>r.pads t i σ j))
  have erased:=r.readout.kernel.vanish.comp (λz=>z i σ j)
  have tag:=m.sub pad (m.vanish erased)
  change m.check r.readout.k (λt=>form a d σ (r.rods t i) j)
  convert tag using 1
  funext t
  simp [z,Roller.output]
 bound i t:=r.ready.bound t i
lemma qB5 :
  ((((finrank ℚ K:ℝ))*Nat.card L))*((∑ j,u j)+v - bill s n g ((finrank ℚ K:ℝ)) - ((finrank ℚ K:ℝ))*(2*exp (-g)))+r.gap<=r.load.floor:=by
 have size:r.readout.k.e<=r.readout.k.H r.rods:=by
  rw [← r.readout.k.H_inj (r.toRoller.ent_inj a d)]
  apply (r.readout.k.ctx.ent_pair_le _ r.z).trans_eq
  change r.readout.k.H _+r.readout.k.H r.z=_
  rw [r.readout.kernel.trivial,add_zero]
 change _<=r.readout.k.H _/Nat.card r.I
 apply le_trans _ (div_le_div_of_nonneg_right size (by positivity))
 rw [r.readout.kernel.e,sub_div,gap]
 linarith only [r.ready.ent]
lemma qB6 :
  ((((finrank ℚ K:ℝ))*Nat.card L))*((∑ j,u j)+v - bill s n g ((finrank ℚ K:ℝ)) - ((finrank ℚ K:ℝ))*(2*exp (-g)))<=r.load.floor :=
 (le_add_of_nonneg_right r.gap_nonneg).trans r.qB5
lemma rebate (q:Flow.Request P.flow) :
  r.load.price+q.rebate r.x.ctx r.z/Nat.card r.I<=((((finrank ℚ K:ℝ))*Nat.card L))*qwj k s n c g ((curtain k J top g)):=by
 apply le_trans _ r.ready.ht
 have l:=r.readout.kernel.ht q
 have p:=r.readout.kernel.nonneg
 rw [Load.price]
 change r.readout.k.ht/Nat.card r.I+_<=_
 rw [← add_div]
 exact div_le_div_of_nonneg_right (by linarith only [l,p]) (Nat.cast_nonneg _)
lemma price:r.load.price<=((((finrank ℚ K:ℝ))*Nat.card L))*qwj k s n c g ((curtain k J top g)):=by
 let q:Flow.Request P.flow:=⟨∅, λ _=>0,λ _ _=>le_rfl⟩
 simpa [Flow.Request.rebate,q] using r.rebate q
end Loom
lemma zCa [PrismAPI] [Grading P] [IsGalois ℚ K] [Nonempty L]
  (pack:Sharp.Packets P c) (hn:0<s.m n)
  (hg:1<=g) (hd:Room a d u v top) :
  Nonempty (Loom P k s n c g u v top a d):=by
 have:=hd.nn
 have l:top+g+10<=curtain k J top g:=Ty
 obtain ⟨r,ready⟩:=spin (L:=L) k s hn pack u v
  (show 10<=curtain k J top g by linarith) hg
 exact ⟨⟨r,hd,by linarith,ready⟩⟩
end Rect
open Gate DeskTheory DeskTheory.Proof ANG Real
namespace Scenery
variable (z:Scenery) {r:Shard}
abbrev E7:=Flow.Ctx z.theater.P.flow
def Timbre (c:z.E7) (f:c.Ω->z.Song r) :=
 ∀ v,Hue z.chart (rigSt c) (z.aperture v) (λa=>f a v)
def Range (w:ℝ) (x:z.Song r) :=
 ∀ v i, |(z.encode (x v) i:ℝ)| <= exp w
variable {z} {c d:z.E7} {f g:c.Ω->z.Song r} {x y:ℝ} {s t:z.Song r}
lemma Range.mono (h:z.Range x s) (le:x<=y):z.Range y s :=
 λv i=>(h v i).trans (exp_le_exp.mpr le)
lemma Range.neg (h:z.Range x s):z.Range x (-s):=by
 intro v i;simpa using h v i
lemma Range.qeb (h:z.Range x s) (k:z.Range x t):z.Range (x+1) (s+t):=by
 intro v i
 rw [Pi.add_apply,map_add,Pi.add_apply,Int.cast_add,exp_add]
 apply (abs_add_le ..).trans
 exact (add_le_add (h v i) (k v i)).trans (by nlinarith [exp_pos x,add_one_le_exp 1])
lemma Range.add (h:z.Range x s) (k:z.Range y t) :
  z.Range (max x y+1) (s+t) :=
 (h.mono (le_max_left ..)).qeb (k.mono (le_max_right ..))
lemma Range.zero (h:z.Range x s) (hx:x<0):s=0:=by
 funext v
 apply z.encode.injective
 rw [Pi.zero_apply,map_zero]
 funext i
 have u:=(h v i).trans_lt (exp_lt_one_iff.mpr hx)
 norm_cast at u
 rw [abs_lt] at u
 rw [Pi.zero_apply];omega
lemma Timbre.add (h:z.Timbre c f) (k:z.Timbre c g):z.Timbre c (f+g) :=
 λv=>(h v).add (k v)
lemma Timbre.neg (h:z.Timbre c f):z.Timbre c (-f) :=
 λv=>(h v).by_eq λ _ _=>congrArg Neg.neg
lemma Timbre.left (h:z.Timbre c f):z.Timbre (c.prod d) (f ∘ Prod.fst) :=
 λv=>(hue_prod ..).mpr ((hue_fst _ _ _ (λa=>f a v)).mpr (h v))
lemma Timbre.right (h:z.Timbre c f):z.Timbre (d.prod c) (f ∘ Prod.snd) :=
 λv=>(hue_prod ..).mpr ((hue_snd _ _ _ (λa=>f a v)).mpr (h v))
lemma zIb {i} {f:z.theater.P.flow.Sym (c.desk i)->z.Song r}
  (h:∀ v,Hue z.chart (Kit.item c i) (z.aperture v) (λa=>f a v)) :
  z.Timbre c (f ∘ c.sym i) :=
 λv=>(hue_sym _ _ _ (λa=>f a v)).mpr (h v)
variable [Laws z.theater.P]
lemma Timbre.cap (h:z.Timbre c f) (hx:0<=x) (l:∀ a,z.Range x (f a)) :
  c.ent f/z.stage.E r<=(x+2)/z.n:=by
 refine oX c f _ (λv => ?_)
 rw [Kit.ent_eq,par,mul_assoc z.rods,mul_div_cancel₀ _ (show (z.n:ℝ)≠0 from z.stage.n_pos.ne')]
 refine (h v).capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
 rw [← z.rows]
 apply Tin.log_card_le hx (z.encode.injective.comp Subtype.val_injective)
 rintro ⟨_,a,rfl⟩ i
 exact l a v i
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable [Fintype L] [Fintype J]
variable {s:Stamp} {n:ℕ} {c g v top:ℝ} {u:J->ℝ} {a:Cols K L J} {k:Kit K}
abbrev fP (K:Type) [Field K] [NumberField K] (L:Type) :
 Gal(K/ℚ)->Matrix L L K:=0
namespace Loom
variable (r:Loom P k s n c g u v top a 1)
def kX (i:r.I) (t:r.α) (σ:(Gal(K/ℚ))):Rod K L :=
 r.z t i σ - columns a 1 σ (r.rods t i).1
lemma masked (i:r.I) :
  Sale.Masked s.toBand (s.m n) (fP K L) r.x (r.kX i):=by
 refine ⟨0,λt=>(r.rods t i).2,λσ j => ?_⟩
 have e t:r.kX i t σ j+(r.rods t i).2 j -
   Track.act (fP K L σ) ((0:r.α->Rod K L) t) j=r.pads t i σ j:=by
  simp [kX,z,Roller.output,form]
  abel
 simp_rw [e]
 exact r.ready.tag i σ j
lemma zny {p:Nat.Primes} {m:ℕ}
  (blur:∀ j σ,Blurred (a j σ) (p.val^m)) (i:r.I) :
  Sale.read k p m ∘ r.kX i=Sale.read k p m ∘ (λt=>r.z t i):=by
 funext t σ j
 change ((k.coord L (_ - _) j:ℤ):ZMod (p.val^m))=_
 rw [map_sub,Pi.sub_apply,Int.cast_sub,blurred_coord blur,sub_zero]
 rfl
variable [Grading P] [IsGalois ℚ K]
open OAI.NumberTheory.RankCircuits.Flow (Test)
def refund (h:ℝ) (p:Nat.Primes) (j:FinEmb K p) :=
 h*r.x.H r.z - r.x.ctx.Q (some ⟨p,j⟩) 0 (Test.exact h r.z)
lemma zaI {p:Nat.Primes} {m:ℕ} {h save:ℝ}
  (sale:Sale.Discount P k s.toBand (s.m n) p (fP K L) h m save)
  (hh:0<=h) (fit:m*log p.val<=top)
  (blur:∀ j σ,Blurred (a j σ) (p.val^m)) :
  save - h*r.gap <= ∑ j,wt K*r.refund h p j/Nat.card r.I:=by
 obtain ⟨ex,lower,cost⟩:=sale
 have steps (j:FinEmb K p):ex j - h*r.gap<=r.refund h p j/Nat.card r.I:=by
  have unitCost :=
   exact_sequence r.x _ hh r.z (r.MQ (p.val^m))
    (λi=>Sale.read k p m ∘ λt=>r.z t i)
    (λ _ _ e reads=>r.det (pow_pos p.prop.pos _) e (λj =>
     congrFun (congrFun (reads j.1) j.2.1) j.2.2))
    (λi=>by rw [← r.zny blur i];exact cost j r.x _ (r.masked i))
  have rest:g<=((curtain k J top g)) - log ((p.val^m:ℕ):ℝ):=by
   rw [Nat.cast_pow,log_pow]
   linarith [show top+g+10<=((curtain k J top g)) from Ty]
  have cost':=unitCost.trans (add_le_add
   (mul_le_mul_of_nonneg_left (r.supply _ rest) hh) le_rfl)
  rw [Nat.cast_pow,log_pow, <- Nat.card_eq_fintype_card (α:=L)] at cost'
  have ci:(0:ℝ)<Nat.card r.I:=Nat.cast_pos.mpr Nat.card_pos
  rw [gap,refund,le_div_iff₀' ci,mul_sub h,mul_sub,mul_sub,
   mul_left_comm _ h (_/_),mul_div_cancel₀ _ ci.ne']
  linarith only [cost']
 have e (x:ℝ):x = ∑ _:FinEmb K p,wt K*x:=by
  simp [wt,FinEmb,Embeddings.card,Module.finrank_pos.ne']
 apply (sub_le_sub_right lower (h*r.gap)).trans
 rw [e (h*r.gap), <- Finset.sum_sub_distrib]
 refine Finset.sum_le_sum λj _ => ?_
 rw [← mul_sub,mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (steps j) (by unfold wt;positivity)
variable [PrismAPI]
lemma zo6 {primes:Finset Nat.Primes} {save:Nat.Primes->ℝ} {h:ℝ} (hh:0<=h)
  (sale:∀ p∈primes, ∃ m,
   Sale.Discount P k s.toBand (s.m n) p (fP K L) h m (save p)/\m*log p.val<=top ∧
   (∀ j σ,Blurred (a j σ) (p.val^m))) :
  r.load.price+(∑ p∈primes,save p)<=((((finrank ℚ K:ℝ))*Nat.card L))*qwj k s n c g ((curtain k J top g))+primes.card*(h*r.gap):=by
 let q:Flow.Request P.flow:=⟨primes.sigma (λp=>(Finset.univ:Finset (FinEmb K p))),
  λ _=>h,λ _ _=>hh⟩
 rw [← sub_le_iff_le_add,add_sub_assoc]
 refine le_trans (add_le_add le_rfl ?_) (r.rebate q)
 simp only [Flow.Request.rebate,q,Finset.sum_sigma,Finset.sum_div]
 rw [show primes.card*(h*r.gap) = ∑ _∈primes,h*r.gap by simp, <- Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro p hp
 obtain ⟨m,h1,h2,blur⟩:=sale p hp
 exact r.zaI h1 hh h2 blur
end Loom
end Rect
open Gate Gems DeskTheory DeskTheory.Proof ANG Real
namespace Scenery
variable (z:Scenery) {r:Shard}
abbrev Duo (r:Shard):=z.stage.Pair r
def record:z.Song r →+ (z.Raw r).Label where
 toFun f i:=(z.Raw r).coord.symm (λa=>z.encode (f (i,a.1)) a.2)
 map_zero':=by funext;simp;rfl
 map_add' _ _:=by funext;simp
lemma Am (f:z.Song r) (v:z.Seat r) (i) :
  (z.Raw r).coord (z.record f v.1) (v.2,i)=z.encode (f v) i :=
 congrFun ((z.Raw r).coord.apply_symm_apply _) _
def replay (b:(z.Raw r).Label):z.Song r :=
 λv=>z.decode (λi=>((z.Raw r).coord (b v.1) (v.2,i)).valMinAbs)
lemma Cm (b:(z.Raw r).Label) (v) (i) :
  z.encode (z.replay b v) i=((z.Raw r).coord (b v.1) (v.2,i)).valMinAbs :=
 congrFun (z.encode.apply_symm_apply _) _
@[simp] lemma record_replay (b:(z.Raw r).Label) :
  z.record (z.replay b)=b:=by
 funext i
 apply (z.Raw r).coord.injective
 funext j
 obtain ⟨l,j⟩:=j
 rw [z.Am _ (i,l) j,Cm,ZMod.coe_valMinAbs]
@[simp] lemma zpF:z.replay (0:(z.Raw r).Label)=0:=by
 funext v;apply z.encode.injective;funext i
 rw [Cm,Pi.zero_apply,map_zero,Pi.zero_apply,ZMod.valMinAbs_zero,
  Pi.zero_apply,map_zero,Pi.zero_apply]
def channel:z.Path->(z.Duo r).Hom (z.Raw r)
  | .inl j=>(z.pick r j).comp (LinearMap.fst ..)
  | .inr j=>(z.pick r j).comp (LinearMap.snd ..)
lemma Nw {b c:(z.Duo r).Sig}
  (h:∀ a,z.channel a b=z.channel a c):b=c :=
 Prod.ext
  ((z.pack r).injective (funext λj=>h (.inl j)))
  ((z.pack r).injective (funext λj=>h (.inr j)))
abbrev album (b:(z.Duo r).Label) (a) :=
 z.replay (λi=>z.channel a (b i))
lemma qeH:Function.Injective (@album z r) :=
 λ _ _ h=>funext λ _=>z.Nw λa =>
  congrFun (by simpa only [album,record_replay] using congrArg z.record (congrFun h a)) _
lemma yt (b:(z.Duo r).Label) (a v) :
  z.album b a v=z.unpack a (z.stage.lineLift r v.1 v.2 b):=by
 cases a <;> rfl
lemma ot (b:(z.Duo r).Label) (a v i) :
  z.encode (z.album b a v) i=z.stage.lineLift r v.1 v.2 b (z.walk a i):=by
 rw [yt];exact congrFun (z.encode.apply_symm_apply _) _
abbrev kC (r:Shard):=z.theater.Reg r (z.Duo r)
lemma qIR {p:z.kC r} (h:z.theater.Tone r _ p) (a v) :
  Hue z.chart (Kit.st p.desk.2) (z.aperture v) (λu=>z.album (p.signal u) a v):=by
 refine Hue.by_pi (λi u=>z.encode (z.album (p.signal u) a v) i)
  (λi => ?_) (λ _ _ e=>z.encode.injective (funext e))
 erw [show (λu=>z.encode (z.album (p.signal u) a v) i)=_ from funext λu=>z.ot (p.signal u) a v i]
 let s:=z.stage.line r v.2 (z.walk a i)
 have e:z.aperture v=z.stage.site v.1.2 ((z.Duo r).cell s):=by cases a <;> rfl
 rw [e]
 exact Hue.by_eq (h v.1 s) λ _ _=>congrArg ZMod.valMinAbs
end Scenery
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory DeskTheory.Proof ANG Real
namespace Scenery
variable (z:Scenery) {r:Shard}
lemma zIa {p:z.kC r} (h:z.theater.Tone r _ p) (a) :
  z.Timbre p.desk.2.ctx (λu=>z.album (p.signal u) a) :=
 zIb (c:=p.desk.2.ctx) (i:=())
  (f:=λu=>z.album (p.signal u) a) (z.qIR h a)
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField WPrism DeskTheory DeskTheory.Proof ANG
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Scenery
variable (z:Scenery) {p:Nat.Primes}
abbrev Port (p:Nat.Primes):=Atlas z.toStationField p z.n z.bar
abbrev I2:ℝ:=2*z.bar*z.n
abbrev Tape (I:Type):=I×Arch z.K->ℤ
variable (A:z.Port p) {I:Type}
def b4 (X:A.Land I) (v:FinEmb z.K p) :
  Scanner.Panel A.g (A.P v) (I×Arch z.K) :=
 λi=>flat z.kit.b ((A.P v).trace (X ⟨v,i⟩))
def charge (X Y:A.Land I) (v:FinEmb z.K p) :=
 ∑ i,(A.g.cell i).mu*(A.P v).len (X ⟨v,i⟩) (Y ⟨v,i⟩)
abbrev horn (v):=A.scanner v (Wind.frame z.chart)
lemma oW {X:A.Land I} (h:A.sea I<=X) (v) :
  (z.horn A v).floor (I×Arch z.K)<=z.b4 A X v:=by
 intro i
 let c:A.Chip:=⟨v,i⟩
 change c.D.floor _<=_
 rw [b4, <- c.D.flat_plinth z.kit.b,flat_le, <- c.P.trace_crate]
 exact λ _ hm=>h c hm
variable [Finite I] {T:Type} [Finite T] {α:Type}
def klaxon (X:A.Land I) (v:FinEmb z.K p) (d:ℝ) (x:α->T->z.Tape I) :
  Sheet z.scene p α :=
 letI:=Fintype.ofFinite I
 letI:=Fintype.ofFinite T
 ∑ j,(z.horn A v).scan d (λa=>x a j) (z.b4 A X v)
lemma Tf [Fintype I] [Fintype T] (X:A.Land I) (v:FinEmb z.K p) (d:ℝ)
  (x:α->T->z.Tape I) :
  z.klaxon A X v d x = ∑ j,(z.horn A v).scan d (λa=>x a j) (z.b4 A X v):=by
 unfold klaxon
 rw [Subsingleton.elim (Fintype.ofFinite I) ‹Fintype I›,
   Subsingleton.elim (Fintype.ofFinite T) ‹Fintype T›]
variable (X:A.Land I) (v:FinEmb z.K p) (d:ℝ) (x:α->T->z.Tape I)
lemma yU {β} (f:β->α) :
  (z.klaxon A X v d x).pull f=z.klaxon A X v d (x ∘ f):=by
 simp only [klaxon,Test.sum_pull,Scanner.scan_pull];rfl
lemma Wf (e) :
  (z.klaxon A X v d x).shift e=z.klaxon A X v (d+e) x:=by
 simp only [klaxon,Test.sum_shift,Scanner.scan_shift]
lemma qLR [AddCommGroup α] (g:α →+ (T->z.Tape I)) :
  (z.klaxon A X v d g).Additive:=by
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite T
 exact Test.additive_sum λj _ =>
  (z.horn A v).scan_additive d ((Pi.evalAddMonoidHom _ j).comp g) _
lemma qLS:(z.klaxon A X v d x).Bounded d:=by
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite T
 exact Test.bounded_sum.mpr (λ _ _=>Scanner.scan_bounded _ _ _ _)
def R9 (c:z.E7) (s:c.Ω->T->z.Tape I) :=
 rate c v (z.klaxon A X v z.I2 s)
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open DeskTheory Rect NumberField
namespace Scenery
variable (z:Scenery)
def depth:=2*z.bar*z.n
def sale (s:Stamp) (p:Nat.Primes) (m:ℕ) (save:ℝ) :=
 Sale.Discount z.theater.P z.kit s.toBand (s.m z.n) p
  (fP z.K z.L) z.depth m (save*z.rent)
end Scenery
namespace Flyer
variable {z:Scenery} (f:Flyer z)
def room (d:𝓞 z.K) (t:ℝ):Prop :=
 Room f.A d f.u f.v (z.n*t)
def saleCredit (p:Nat.Primes) (save:ℝ) :=
 ∃ m,z.sale f.s p m save/\m*Real.log p.val<=z.n*f.y ∧
  ∀ j σ,Blurred (f.A j σ) (p.val^m)
def entry :=
 (∑ j,f.u j)+f.v - Frost.bill f.s z.n z.N z.deg -
  z.deg*(2*Real.exp (-(z.N:ℝ)))
def due (t:ℝ) :=
 Frost.qwj z.kit f.s z.n z.coeff z.N
  (curtain z.kit z.Pad (z.n*t) z.N)
def boxOffice :=
 gR z.n f.s f.s.t (λj=>z.n*f.x j) (z.n*f.y) z.kit.surcharge
variable [PrismAPI] [Grading z.theater.P]
lemma qqP (a:f.A=0):f.Backed (z.rods * ∑ j,f.u j) 0:=by
 rcases f with ⟨x,y,s,A⟩
 change A=_ at a
 subst A
 let f:Flyer z:=⟨x,y,s,0⟩
 obtain ⟨B,l,h⟩:=qqV (P:=z.theater.P) (L:=z.L)
  z.kit z.n s f.u f.v
 exact f.parcel (B:=B) Eb l h
variable (pack:Sharp.Packets z.theater.P z.coeff)
 (m:0<f.s.m z.n) (g:1<=(z.N:ℝ))
include pack m g
lemma quU (a:f.A=0) (v:0<=f.v) :
  f.Backed
   (z.rods*((∑ j,f.u j)+(f.v - Frost.bill f.s z.n z.N 1)))
   (z.rods*Frost.qwi f.s z.n z.coeff z.N f.v 0):=by
 rcases f with ⟨x,y,s,A⟩
 change A=_ at a
 subst A
 let f:Flyer z:=⟨x,y,s,0⟩
 obtain ⟨B,l,h⟩:=quW (P:=z.theater.P) (L:=z.L) z.kit pack m v g f.u
 exact f.parcel (B:=B) Eb l h
end Flyer
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open DeskTheory Rect NumberField
namespace Flyer
variable {z:Scenery} (f:Flyer z)
variable [PrismAPI] [Grading z.theater.P]
variable (pack:Sharp.Packets z.theater.P z.coeff)
 (m:0<f.s.m z.n) (g:1<=(z.N:ℝ))
include pack m g
lemma qFc {d t} (hd:f.room d t) :
  f.Backed (z.rods*f.entry) (z.rods*f.due t):=by
 obtain ⟨r⟩:=zCa (P:=z.theater.P) (k:=z.kit) pack m g hd
 exact f.parcel hd.ok r.qB6 r.price
lemma zoo [Harvest z.theater.P] (hd:f.room 1 f.y)
  (x:∀ j,0<=f.x j) (y:0<=f.y)
  (pos:0<=z.depth)
  {save:Nat.Primes->ℝ} (discount:∀ p∈z.primes,f.saleCredit p (save p)) :
  f.Backed (z.rods*f.entry)
   (z.rods*(f.due f.y+z.primes.card*(z.depth*(f.boxOffice - f.entry))) -
    (∑ p∈z.primes,save p)*z.rent):=by
 obtain ⟨r⟩:=zCa (P:=z.theater.P) (k:=z.kit) pack m g hd
 refine f.parcel hd.ok r.qB6 ?_
 have short t:z.raw t<=z.n*t:=by
  unfold Scenery.raw
  gcongr
  apply sub_le_self;unfold Scenery.fold;positivity
 have le:z.rods*f.entry+r.gap<=z.rods*f.boxOffice :=
  r.qB5.trans <| qGn one_ne_zero
   (λj=>mul_nonneg (Nat.cast_nonneg _) (x j)) (mul_nonneg (Nat.cast_nonneg _) y)
   le_rfl (λ _=>short _) (short _) r.load
 rw [le_sub_iff_add_le,Finset.sum_mul]
 refine (r.zo6 pos discount).trans ?_
 change z.rods*f.due f.y+_<=_
 rw [mul_add]
 refine add_le_add le_rfl ?_
 rw [mul_left_comm z.rods,mul_left_comm z.rods]
 gcongr
 rw [mul_sub]
 exact le_sub_iff_add_le'.mpr le
end Flyer
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open Gate DeskTheory Frost
namespace Scenery
variable (z:Scenery) {r:Shard}
abbrev Chord (r:Shard):=z.Seat r->SpectrumWire z.K z.L
def sing:z.Song r →+ z.Chord r where
 toFun x v:=spray (x v)
 map_zero':=funext λ _=>map_zero _
 map_add' _ _:=funext λ _=>map_add _ _ _
def play (A:z.Col):z.Chord r →+ z.Chord r where
 toFun x v:=act A (x v)
 map_zero':=funext λ _=>map_zero _
 map_add' _ _:=funext λ _=>map_add _ _ _
lemma play_zero (x:z.Chord r):z.play 0 x=0 :=
 funext λ _=>funext λ _=>Matrix.zero_mulVec _
lemma zgp [DecidableEq z.L] (x:z.Chord r):z.play 1 x=x :=
 funext λ _=>funext λ _=>Matrix.one_mulVec _
lemma play_add (A B:z.Col) (x:z.Chord r) :
  z.play (A+B) x=z.play A x+z.play B x :=
 funext λ _=>funext λ _=>Matrix.add_mulVec ..
lemma zgo (A B:z.Col) (x:z.Chord r) :
  z.play (A*B) x=z.play A (z.play B x) :=
 funext λ _=>funext λ _=>(Matrix.mulVec_mulVec ..).symm
variable [PrismAPI]
set_option maxRecDepth 8900 in
def shade (s:Stamp):Mark z.theater.P (z.Chord r) :=
 Mark.all λv=>Mark.all λh:PLift (z.fgRings s) =>
  (crayon _ _ z.n (z.qAp s h.down)).pull (Pi.evalAddMonoidHom _ v)
set_option maxRecDepth 8900 in
lemma zxk {s t} (h:t <= s) :
  (z.shade (r:=r) s).Stronger (z.shade t) :=
 λa v k=>crayon_mono (P:=z.theater.P) _ (z.qAs (ht:=z.qAt h k.down) (hs:=k.down) h)
  (a v ⟨z.qAt h k.down⟩)
set_option maxRecDepth 8900 in
lemma zxn (s:Stamp) (A) :
  (z.shade (r:=r) s).Stronger ((z.shade s).pull (z.play A)) :=
 λa v k=>act_crayon _ _ _ (a v k)
set_option maxRecDepth 8900 in
lemma zxp {α} (s:Stamp) (d:Desk z.theater.P α) (x:α->z.Song r) :
   (z.shade s).check d (λa=>z.sing (x a)) ↔
   ∀ v,z.qAo d s (λa=>x a v) :=
 ⟨λh v k=>(spray_iff z.n (z.qAp s k) d (λa=>x a v)).mp (h v ⟨k⟩),
  λh v k=>(spray_iff z.n (z.qAp s k.down) d (λa=>x a v)).mpr (h v k.down)⟩
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField Classical
namespace Scenery
variable (z:Scenery) {p:Nat.Primes} {A:z.Port p}
set_option maxRecDepth 8900 in
def Safe (s:Stamp) (c:A.Chip) :=
 c.Lit s -> ∃ h,c.Lit (z.qAp s h)
variable (A)
private abbrev lamp (s:Stamp) (c:A.Chip):ℝ :=
 if c.Lit s then 1 else 0
private lemma envelope (s:Stamp) :
  s.ell<=A.measure.eval (lamp z A s)+2*A.g.err ∧
   A.measure.eval (lamp z A s) <= s.ell+A.g.err:=by
 have h:=A.fog_bounds (Atlas.Chip.slim p s)
 simp only [Atlas.Chip.fog_lit] at h
 refine ⟨h.1,h.2.trans ?_⟩
 gcongr
 exact mul_le_of_le_one_right A.g.err_pos.le (Frost.qw9 s)
set_option maxRecDepth 8900 in
lemma zs5 (s:Stamp) :
   A.measure.eval (λc=>if ¬ z.Safe s c then 1 else 0) ≤
     2*z.trim+3*A.g.err:=by
 have h:=(z.envelope A s).2
 by_cases r:z.fgRings s
 · have l:A.measure.eval (λc=>if ¬ z.Safe s c then 1 else 0) ≤
      A.measure.eval (lamp z A s) - A.measure.eval (lamp z A (z.qAp s r)):=by
     rw [← A.measure.eval_sub]
     refine A.measure.mono_on (λc _ => ?_)
     have b:c.Lit (z.qAp s r)->c.Lit s :=
      λlit=>A.g.active_mono (z.qAr r).1 lit
     have a:c.Lit (z.qAp s r)->z.Safe s c:=λlit _=>⟨r,lit⟩
     have d:¬ c.Lit s->z.Safe s c:=λno lit=>False.elim (no lit)
     change (if ¬ z.Safe s c then (1:ℝ) else 0)<=(if c.Lit s then 1 else 0) - (if c.Lit (z.qAp s r) then 1 else 0)
     by_cases hb:c.Lit (z.qAp s r)
     · rw [if_neg (not_not.mpr (a hb)),if_pos (b hb),if_pos hb];norm_num
     rw [if_neg hb]
     by_cases hh:c.Lit s
     · rw [if_pos hh];split <;> norm_num
     rw [if_neg hh,if_neg (not_not.mpr (d hh))];norm_num
   have k:=(z.envelope A (z.qAp s r)).1
   rw [qAq] at k;linarith
 · apply le_trans _ (le_trans h _)
   · refine A.measure.mono_on (λc _ => ?_)
     have d:¬ c.Lit s->z.Safe s c:=λno lit=>False.elim (no lit)
     dsimp [lamp]
     split_ifs <;> grind
   · have r:¬ 2*z.trim<s.ell:=λh=>r ⟨h⟩
     linarith [A.g.err_pos]
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField WPrism DeskTheory DeskTheory.Proof ANG
namespace Scenery
variable (z:Scenery) {T I:Type}
abbrev nC (T:Type):=T->Wind.Sector (Housing.Axis z.dial.d)
def stopMass (s:z.nC T) := ∑ᶠ j,(s j).mass
def taper (s:z.nC T) (I:Type):ℝ:=z.stopMass s*Nat.card (I×Arch z.K)
structure Focus (s:z.nC T) (w:ℝ) (c:z.E7) (x:c.Ω->T->z.Tape I):Prop where
 inj:Function.Injective x
 box (a j i) : |(x a j i:ℝ)| <= Real.exp w
 paint (j):Hue z.chart (rigSt c) (s j) (λa=>x a j)
end Scenery
def qcT [Spectrum.WAPI] :=
 ∀ (z:Scenery) [Laws z.theater.P],Estate z.desk →
  ∀ {T I:Type} [Finite T] [Finite I] {s:z.nC T} {w:ℝ},0<=w →
   ∀ {c x},z.Focus (I:=I) s w c x →
   ∀ {p} {A:z.Port p} {X:A.Land I},A.sea I<=X →
   ∀ v,
    z.R9 A X v c x ≤
      z.stopMass s*z.charge A X (A.earth I) v +
       z.I2*(8*z.taper s I) ∧
     z.R9 A (A.sea I) v c x<=z.R9 A X v c x +
      z.stopMass s*z.charge A (A.sea I) (X⊓A.earth I) v +
      z.I2*((w+8)*z.taper s I - c.ent x)
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open Gate DeskTheory Real NumberField
structure Scenery.Curtained (z:Scenery):Prop where
 height:z.kit.surcharge<=z.N
 fold:z.tix+(z.N:ℝ)^10<=z.n*z.fold
 trim:z.tix+z.dial.s^5<=z.trim
lemma Scenery.jJ (z:Scenery):0<z.fold:=by
 have:0<(z.N:ℝ):=lt_of_lt_of_le (by norm_num) z.dial.N_large
 unfold fold;positivity
namespace Flyer
variable {z:Scenery} (f:Flyer z) {r:Shard}
abbrev letter (b:(z.Duo r).Label) (v:z.Seat r):z.Letter :=
 (λj=>z.album b (.inl j) v,z.album b (.inr 0) v)
lemma qRt (b:(z.Duo r).Label) (v:z.Seat r) :
  letter b v=z.read (z.stage.lineLift r v.1 v.2 b):=by
 simp only [letter,Scenery.yt];rfl
set_option maxRecDepth 8900 in
structure Released (p:z.kC r):Prop where
 tone:z.theater.Tone r _ p
 span a u:z.Range (z.n*(f.span a - z.fold)) (z.album (p.signal u) a)
 tag:∃ d,Usher.Coherent f.A d ∧
  ∀ h v σ i,p.desk.2.Tagged (Frost.entry z.n (z.qAp f.s h) σ)
   (λu=>Usher.form f.A d σ (letter (p.signal u) v) i)
variable {f}
set_option maxRecDepth 8900 in
lemma release (covers:z.Curtained) {k:z.Item}
   (h:f.Print k.sku z.tix) {p:z.kC r} (t:z.theater.Tuned r k p) :
   f.Released p:=by
 refine ⟨t.1,?_,?_⟩
 · intro a u v i
   erw [z.ot]
   refine ((t.2 v.1 v.2).1 u (z.walk a i)).trans (exp_le_exp.mpr ?_)
   change k.sku.width _+(z.N:ℝ)^10<=_
   apply (add_le_add_left (h.width _) _).trans
   rw [widths_walk,Scenery.raw]
   linarith only [covers.fold]
 · obtain ⟨d,b,c,l,r',m⟩:=h.tag
   refine ⟨d,c,?_⟩
   intro s v σ i
   have et:(λu=>Usher.form f.A d σ (letter (p.signal u) v) i) =
      (λu=>Usher.form f.A d σ (z.read (z.stage.lineLift r v.1 v.2 (p.signal u))) i) :=
     funext λu=>congrArg (λe=>Usher.form f.A d σ e i) (qRt (p.signal u) v)
   erw [et]
   intro w F j hj
   apply (t.2 v.1 v.2).2 w _ (m σ i) F j
   constructor
   · change b.a*exp (z.dial.s^5)<j.a
     apply lt_of_le_of_lt _ (show f.s.a*exp z.trim<j.a from hj.1)
     rw [← log_le_log_iff (mul_pos b.pos (exp_pos _)) (mul_pos f.s.pos (exp_pos _)),
      log_mul b.pos.ne' (exp_pos _).ne',log_mul f.s.pos.ne' (exp_pos _).ne',log_exp,log_exp]
     linarith only [l,covers.trim]
   · apply lt_of_lt_of_le (show j.b<f.s.b/exp z.trim from hj.2)
     change _<=b.b
     rw [← log_le_log_iff (div_pos f.s.pos' (exp_pos _)) b.pos',
      log_div f.s.pos'.ne' (exp_pos _).ne',log_exp]
     have n:0<=z.dial.s^5:=pow_nonneg z.dial.s_pos.le _
     linarith only [r',covers.trim,n]
variable (f)
def flicker (b:(z.Duo r).Label):z.Chord r :=
 z.sing (z.album b (.inr 0)) -
 ∑ j,z.play (f.A j) (z.sing (z.album b (.inl j)))
lemma qBH {d} (h:Usher.Coherent f.A d) (b:(z.Duo r).Label) (v σ i) :
  (Usher.form f.A d σ (letter b v) i:z.K)=d*f.flicker b v σ i:=by
 rw [Usher.form_value _ h]
 simp only [flicker,Pi.sub_apply,Finset.sum_apply]
 rfl
variable {f} {p:z.kC r}
lemma Released.zero (h:f.Released p) {a} (s:f.span a=0) (u) :
  z.album (p.signal u) a=0:=by
 apply (h.span a u).zero
 rw [s]
 exact mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr z.jJ)
set_option maxRecDepth 8900 in
lemma Released.flicker [PrismAPI] (h:f.Released p) :
  (z.shade f.s).check p.desk.2 (λu=>f.flicker (p.signal u)):=by
 intro v k σ i
 obtain ⟨d,c,t⟩:=h.tag
 exact ⟨d,_,⟨c.1,λ _=>f.qBH c _ _ _ _⟩,t k.down v σ i⟩
end Flyer
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits
open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open OAI.NumberTheory.RankCircuits.Flow (Ctx)
namespace Scenery
variable {z:Scenery} {T I:Type}
open Earshot Square.Tin
variable [Fintype T] [Finite I] [Laws z.theater.P] [Spectrum.WAPI]
lemma qfi (E:Estate z.desk) (s:z.nC T) (w:ℝ) :
   ∃ (c:z.E7) (x:c.Ω->T->z.Tape I),
    z.Focus s w c x ∧
    w*z.taper s I<=c.ent x ∧
    ∀ {p} (v:FinEmb z.K p) j,Baffled c v z.chart (s j) (λa=>x a j):=by
 classical
 have mem (j) {f} (m:f∈(s j).faces):dual _ f∈(s j).normals:=Finset.mem_image_of_mem _ m
 let I':=I×Arch z.K
 let A:=I'→X w
 let g:A->z.Tape I:=λa i=>put (a i)
 let d (j:T):Desk z.theater.P A :=
   z.desk.box (sectorStation z.costs z.chart (s j) A)
 have chamber (j):Chamber (d j) (frame z.chart) (s j).normals :=
   sectorChamber _ _ _ E
 let c:z.E7:=Ctx.ofFamily (λj=>(d j).bundle)
 let x:c.Ω->T->z.Tape I:=λa j=>g (c.sym j a)
 have inj:Function.Injective x:=λ _ _ h=>funext λj=>funext λi =>
   inj_put _ (congrFun (congrFun h j) i)
 refine ⟨c,x,⟨inj,(λa j i=>(in_put _).abs.le),?_⟩,?_,?_⟩
 · intro j
   have hh:Hue z.chart (Kit.item c j) (s j) id :=
    Hue.of_faces λ _ m=>(chamber j).ray _ (mem j m)
   exact (hue_sym _ c j g).mpr (hh.by_eq λ _ _=>congrArg g)
 · rw [taper,stopMass,finsum_eq_sum_of_fintype,Finset.sum_mul,Finset.mul_sum,c.ent_inj inj]
   refine Finset.sum_le_sum (λj _ => ?_)
   change w*((s j).mass*Nat.card I')<=(d j).e
   erw [(chamber j).e,weight_eq_mass,show Nat.card A=side w^Nat.card I' by
    rw [show A=(I'→Fin (side w)) from rfl,Nat.card_fun,Nat.card_fin],
    Nat.cast_pow,Real.log_pow,mul_comm w,mul_assoc]
   refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
   exact mul_le_mul_of_nonneg_left (log_side_lo w) (by positivity)
 · intro p v j t r att U cu pos f m out u
   refine (att.carry j).zero (frame z.chart) U cu pos.hBd (u ∘ g) ?_
   refine (chamber j).wall _ (mem j m) ⟨p,v⟩ _ cu pos ?_ (u ∘ g)
   intro q hq
   exact (out q hq).le.trans_eq (dual_inner _ _).symm
end Scenery
end Casting
end OAI.NumberTheory.EllipticRank
end
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} [Deep H] {μ:HX.Sig H} {B:HX H μ} {D:Lab B}
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable [Cloudy Ω]
variable {I:NSA.Obj.{0}} [HFinite I] {k:Seats I} {m:Menu I}
variable {act:HPerm (Packet I)->HPerm Ω} {O:C.Obj} {P:Recipient B}
open Dither
namespace Deck
variable {d:Deck (room Ω pos)}
private lemma zgx (c:Carries O P) (store:Solid O V) (size:Seating k)
  (r:Sampling (λp=>every (tilt G).Col (act p)))
  (h:d.First) (ev:d.Even) (ac:d.Accent k m act) (p:d.Plays) (box:d.Box pathRad) :
  Show P m:=by
 obtain ⟨b⟩:=h.band p
 have big:(Much (peak G) ((tilt G).B⁻¹) b.slice.tray.share):=by
  have t:Much (peak G) 1 (tilt G).B:=by
   rw [zH4]
   have u:Grow (G.res (Q 509000000)) (peak G) 1 :=
    liftGrow ((QS_cmp 509000000).1.expand (U8 G (by decide:509000000<=510000000)))
   exact (l9 G (by decide:509000000<509800000)).shrink u
  have k:=(t.invTiny.mul_bounded b.slice.thick).mul_cancel_right b.slice.tray.share_pos.ne'
  rwa [mul_assoc,inv_mul_cancel₀ b.slice.tray.share_pos.ne',mul_one,one_mul] at k
 obtain ⟨A⟩:=screen b.slice.packed big
 have store':=store.project A big
 obtain ⟨e,ex,eb,ep,em⟩:=qrI p box b.slice A
 obtain ⟨W,ok,wt,z,recip,zb,zp,safe,zx,zm⟩ :=
  carry c store'.stack store'.mass Cloudy.fits eb ep
 have late:=h.late p ev b (ex.trans zx)
  ((progQ (by decide:0<=503000000)).mul accuracy.mod_one) zp
 have sh (g) (q:d.Rest g):d.Shadow z g (every (tilt G).Col g) :=
  λ _ _ _ y=>zm _ _ _ (em g (q.raw p) _ _ y)
 exact output late (ev.release (λg q=>⟨_,sh g q⟩)) zb recip safe size
  (ac.send (λ _ q=>sh _ q)) r
lemma play (fields:Fields O P) (store:Solid O V) (size:Seating k)
  (r:Sampling (λp=>every (tilt G).Col (act p)))
  (h:d.First) (ev:d.Even) (ac:d.Accent k m act) (box:d.Box rawRad) :
  Show P m:=by
 obtain ⟨e,eq,b,p⟩:=write store.stack fields.writes box
 have sh (g):d.Shadow e g g:=by unfold Shadow;rw [eq];intros;assumption
 exact zgx fields.carries store size r (h.copy eq) (ev.send (λ _=>⟨_,sh _⟩))
  (ac.send (λ _ _=>sh _)) p b
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
namespace Deck
variable {D:Lab C} {d:Deck E} {e:Deck D}
lemma Bs (g:Gain) (X Y:E.Ray) :
  (g.on X).pair (g.on Y)=g.qEa G^2*X.pair Y:=by
 rw [Gain.pair,X.pair_comm,Gain.pair,Y.pair_comm]
 ring
omit [Deep G] in
private lemma mixed {p:G.R} {F:Bay E p} {X Y Z}
  (x:F.Cal X) (y:F.Cal Y) (z:F.Span Z) :
  (AlmostEq p (X.d2 (Y+Z)) (X.energy+(Y.energy+Z.energy+2*Y.pair Z) - 2*(Y.pair X+Z.pair X))):=by
 rw [Ray.d2_formula,Ray.energy_add,X.pair_comm]
 exact ((AlmostEq.refl _).sub ((z.add_pair y x).mul_left (.twoBound _)))
lemma First.cast (h:d.First) (g:Glass E D (peak G))
   (w:d.Wed g.cable e) (cost:d.Expense e 1):e.First:=by
 have pair (r t):(AlmostEq (peak G) ((e.Y r plus).pair (e.Y t plus)) ((d.Y r plus).pair (d.Y t plus))):=by
   unfold Y base
   rw [Bs,Bs]
   have p (s t):=g.pair (w (ipair (readName s) plus)) (w (ipair (readName t) plus))
   have m:Grow (peak G) (cool.qEa G^2) 1:=(peakRes G cool.small).powOne _
   exact (p r t).mul_left m
 have py (r):(AlmostEq (peak G) ((e.Y r plus).energy) ((d.Y r plus).energy)):=pair r r
 have px (u):(AlmostEq (peak G) ((e.X u plus).energy) ((d.X u plus).energy)):=py {u}
 have burn_le u b:(AlmostLE polish.v ((y3 (e.X u plus) b).val) (1*(y3 (d.X u plus) b).val)):=cost.excess _ _ _
 have xy (r s t) :
    (AlmostEq (peak G) ((e.Y r plus).d2 (e.Y s plus+e.Y t plus)) ((d.Y r plus).d2 (d.Y s plus+d.Y t plus))):=by
   have a:=mixed (d.uF r plus).fst (d.uF s plus).fst (d.uF t plus).span
   have b:=mixed (e.uF r plus).fst (e.uF s plus).fst (e.uF t plus).span
   have c:=(py r).add (((py s).add (py t)).add ((pair s t).mul_left (.twoBound _)))
   exact (b.trans (c.sub (((pair s r).add (pair t r)).mul_left (.twoBound _)))).trans a.symm
 constructor
 · intro r u k
   have:(AlmostEq (peak G) ((e.Y (SO r u) plus).d2 (e.Y r plus+e.X u plus)) ((d.Y (SO r u) plus).d2 (d.Y r plus+d.X u plus))):=xy _ r {u}
   exact LA (this.symm.shrink (fD G (by decide:506000000<=509000000))) (h.add r u k)
 · rw [Ray.near_zero]
   exact LA ((py ∅).symm.shrink (fD G (by decide:506000000<=509000000))) (Ray.near_zero.mp h.zero)
 · intro u m;exact h.low u (LA ((px u).shrink (Fk G)) m)
 · intro u;exact ((px u).shrink (Fk G)).bounded (h.high u)
 · intro r
   have s:=h.short r
   rw [Ray.near_zero,Gain.energy] at s ⊢
   have k:Grow (jGoal G) (pool.qEa G) 1:=(VV G).grow
   exact LA (((py r).symm.shrink (e6 G)).mul_left (k.powOne _)) s
 · intro u;exact ZF (burn_le u clip) (tI ..)
    (qPay (by decide:503500000<=509000000))
    (U8 G (by decide:503500000<=510000000))
    (dD G (by decide:503500000<=510000000)) (Grow.refl _) (h.tail u)
 · intro u;exact ZF (burn_le u warm) (tI ..)
    (qPay (by decide:500000000<=509000000))
    (U8 G (by decide:500000000<=510000000))
    (dD G (by decide:500000000<=510000000)) (Grow.refl _) (h.warm_tail u)
end Deck
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {I:NSA.Obj.{0}} [HFinite I]
variable {s:Tray (room Ω pos)} {d:Deck s.lab}
variable {k:Seats I} {m:Menu I} {act:HPerm (Packet I)->HPerm Ω}
def Matches (k:Seats I) (r:Reads) (l:HFinset I) :=
 ∀ j i,ipair live (k (ipair j i))∈r↔i∈l
structure Marked (k:Seats I) (m:Menu I) (act:HPerm (Packet I)->HPerm Ω)
  (d:Deck s.lab):Prop where
 spin (p:HPerm Pairing):∃ g, ∀ u b,
  s.Follows (peak G) g (d.x (p u) b) (d.x u b)
 rotate (p:HPerm I) (u b) :
  s.Follows (peak G) (act (sew p)) (d.x (engage (bankSpin k p) u) b) (d.x u b)
 pos (p) (want:p∈m) (l) (ok:Preserves p l) (r) (hit:Matches k r l) :
  s.Follows (peak G) (act p) (d.base r plus) (d.base r plus)
 neg (p) (want:p∈m) (l) (ok:Preserves p (oppSet l)) (r) (hit:Matches k r l) :
  s.Follows (peak G) (act p) (d.base r minus) (d.base r minus)
omit [HFinite I] in
lemma ziO (p:HPerm (Packet I)):Preserves p ∅ := by
 intro x y
 have z (u:I) (e:u∈(∅ : HFinset I)):False:=by
  revert e;refine (ask (ad (ad start I) u) _).use ?_
  rintro ⟨⟨_,I⟩,u⟩ e;exact Finset.notMem_empty u e
 exact ⟨λ _ u h=>(z u h).elim,λ _ u h=>(z u h).elim⟩
lemma ziN (p:HPerm (Packet I)):Preserves p (oppSet ∅):=by
 intro x y
 have m (u:I):u∈oppSet (∅ : HFinset I):=by
   refine mem_oppSet.mpr ?_
   refine (ask (ad (ad start I) u) _).use ?_;rintro ⟨⟨_,I⟩,u⟩;simp
 constructor
 · intro h
   have e:p x=p y:=arr_ext (λu=>h u (m u))
   have:x=y:=(HEquiv.equiv p).injective e
   subst y;exact λ _ _=>rfl
 · intro h
   have:x=y:=arr_ext (λu=>h u (m u))
   subst y;exact λ _ _=>rfl
open Dither
lemma Marked.transfer [Cloudy Ω] (marked:Marked k m act d)
   (A:Projector (peak G) s (tilt G)) {e:Deck A.lab}
   (w:d.Wed A.glass.cable e) :
   e.Even/\e.Accent k m (λp=>every _ (act p)):=by
 have turn (g r r' b) (a:s.Follows (peak G) g (d.base r b) (d.base r' b)) :
    (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((e.base r b).pull (every _ g)) (e.base r' b)) :=
   A.follow (w _) (w _) a
 have spin (p u):e.Spot (every _ (act (sew p))) (engage (bankSpin k p) u) u :=
   λb=>turn _ _ _ _ (marked.rotate p u b)
 constructor
 · intro p
   obtain ⟨g,y⟩:=marked.spin p
   exact ⟨every _ g,λu b=>turn _ _ _ _ (y u b)⟩
 constructor
 · intro p i;rw [← qxB];exact spin _ _
 · intro p w l ok
   exact turn _ _ _ _ (marked.pos p w l ok _ (zxJ k l))
 · intro p w l ok
   exact turn _ _ _ _ (marked.neg p w l ok _ (zxJ k l))
 · intro p i;simpa [qxC] using spin p (ipair spare i)
 · intro p w i b
   have hit:Matches k {ipair spare i} ∅ := by
    intro j u
    have f (v:Bank):ipair live v∉({ipair spare i}:Reads):=by
     refine (ask (ad (ad (ad start Bank) i) v) _).use ?_
     rintro ⟨⟨⟨_,B⟩,i⟩,v⟩;simp
    have z:u∉(∅ : HFinset I):=by
     refine (ask (ad (ad start I) u) _).use ?_
     rintro ⟨⟨_,I⟩,u⟩;simp
    exact iff_of_false (f _) z
   rcases signs b with rfl|rfl
   · exact turn _ _ _ _ (marked.pos p w _ (ziO p) _ hit)
   · exact turn _ _ _ _ (marked.neg p w _ (ziN p) _ hit)
variable {H:Scale} [Deep H] {μ:HX.Sig H} {B:HX H μ} {D:Lab B}
lemma qAH [Cloudy Ω] {O:C.Obj} {P:Recipient B}
  (fields:Fields O P) (store:Solid O V) (size:Seating k)
  (pack:s.Packed (peak G)) (big:(Much (peak G) ((tilt G).B⁻¹) s.share))
  (box:d.Box rawRad) (first:d.First) (mark:Marked k m act d)
  (r:Sampling (λp=>every (tilt G).Col (every (tilt G).Col (act p)))) :
  Show P m:=by
 obtain ⟨A⟩:=screen pack big
 obtain ⟨e,w,b,cost⟩:=Deck.flash box (zradNN _)
  (zradMod (QS_strictMono.monotone (by decide:507100000<=509000000))) A.glass
 obtain ⟨ev,ac⟩:=mark.transfer A w
 exact Deck.play fields (store.project A big) size r
  (first.cast A.glass w cost) ev ac b
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open HX.Obj Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
 (X Y Z W:E.Ray)
def gap :=
 X.d2 Y+Y.d2 Z+Z.d2 W+W.d2 X - X.d2 Z - Y.d2 W
structure Thin (p:G.R) (X Y Z W:E.Ray):Prop where
 cheap:(Much p (gap X Y Z W) 1)
lemma qEy :
  (X+Z).d2 (Y+W)+2*(Y.pair (X+Z) - Y.pair X - Y.pair Z)
   <= gap X Y Z W:=by
 have a:=(X+Z).super Y W
 have b:=W.super X Z
 rw [Ray.pair_comm (X+Z) Y,(X+Z).pair_comm W] at a
 unfold gap
 simp only [Ray.d2_formula,Ray.energy_add,X.pair_comm Y,Z.pair_comm W]
 linarith only [a,b]
lemma qEz:(X+Z).d2 (Y+W)<=gap X Y Z W:=by
 linarith only [qEy X Y Z W,Y.super X Z]
variable {p:G.R} {X Y Z W:E.Ray}
lemma Thin.near (h:Thin p X Y Z W):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X+Z) (Y+W)):=by
 exact h.cheap.of_bound (Ray.d2_nonneg ..) (qEz X Y Z W)
lemma Thin.pair (h:Thin p X Y Z W) :
  (AlmostEq p (Y.pair (X+Z)) (Y.pair X+Y.pair Z)):=by
 exact h.cheap.of_bound (sub_nonneg.mpr (Y.super X Z))
  (by linarith only [qEy X Y Z W,Y.super X Z,(X+Z).d2_nonneg (Y+W)])
lemma gap_eq (X Y Z W:E.Ray) :
  gap X Y Z W=E.stat (λw=>(X w).quadGap (Y w) (Z w) (W w)) (legal_fun λQ _ hw =>
   ((((Flag.legal_quadGap.map (E.legal_V.map hw)).app (X.legal.map hw)).app
    (Y.legal.map hw)).app (Z.legal.map hw)).app (W.legal.map hw)):=by
 unfold gap;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (X.val w) (Y.val w)^2+Flag.d (Y.val w) (Z.val w)^2+Flag.d (Z.val w) (W.val w)^2+Flag.d (W.val w) (X.val w)^2 - Flag.d (X.val w) (Z.val w)^2 - Flag.d (Y.val w) (W.val w)^2=Flag.quadGap (X.val w) (Y.val w) (Z.val w) (W.val w) from (by have q1:=Stat.add (@Stat.add G κ C E _ _ _ _ (@Stat.add G κ C E _ _ _ _ (@Ray.stat_d2 G κ C E X Y) (@Ray.stat_d2 G κ C E Y Z)) (@Ray.stat_d2 G κ C E Z W)) (@Ray.stat_d2 G κ C E W X);have q2:=Stat.sub (Stat.sub q1 (@Ray.stat_d2 G κ C E X Z)) (@Ray.stat_d2 G κ C E Y W);have q20:=λ(q3:Probe)=>have q18:=(λ(q4:Probe) (q5:NSA.Obj.El (Arr q4.obj q3.obj)) (q6:NSA.Obj.El q4.obj->NSA.Obj.El E.Ω) (q7:Plot q6)=>have q8:=(Plot.app (@Flag.legal_quadGap G κ C q4) (Plot.app (@legal_V G κ C E q4) q7) :);have q9:=(@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q4 :);have q10:=(Plot.app (Plot.app (@Ray.legal_val G κ C E q4) q9) q7 :);have q11:=(@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Y q4 :);have q12:=(Plot.app (Plot.app (@Ray.legal_val G κ C E q4) q11) q7 :);have q13:=(@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q4 :);have q14:=(Plot.app (Plot.app (@Ray.legal_val G κ C E q4) q13) q7 :);have q15:=(@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) W q4 :);have q16:=(Plot.app (Plot.app (@Ray.legal_val G κ C E q4) q15) q7 :);(Plot.app (Plot.app (Plot.app (Plot.app q8 q10) q12) q14) q16 :) :);(@plot_fun q3 (λi=>NSA.Obj.El E.Ω) (λi x=>Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (λi=>instLawElInternalSpaceDyn E.Ω) (λi x=>Scale.instLawRWitnessInternalSpaceDyn G) (λi w=>Flag.quadGap (X.val w) (Y.val w) (Z.val w) (W.val w)) q18 :);exact Stat.same q2 (eval_stat q20) (id q0)));intro;rfl
def f4 (X:E.Ray) (b:(fixed ℝ)) :=
 E.stat (λw=>(X w).excess 0 (G.res b)) (legal_fun λQ _ hw =>
  have t:=E.legal_V.map hw
  (((Flag.legal_excess.map t).app (X.legal.map hw)).app (Flag.legal_zero.map t)).app
   (legal_auto (G.res b) Q))
lemma zAs (X:E.Ray) (b):0 <= f4 X b:=by
 unfold f4;(suffices q0:∀ (w:NSA.Obj.El E.Ω),0<=Flag.excess (X.val w) 0 (Scale.res G b) from (by have q13:=λ(q1:Probe)=>have q11:=(λ(q2:Probe) (q3:NSA.Obj.El (Arr q2.obj q1.obj)) (q4:NSA.Obj.El q2.obj->NSA.Obj.El E.Ω) (q5:Plot q4)=>have q6:=(Plot.app (@Flag.legal_excess G κ C q2) (Plot.app (@legal_V G κ C E q2) q5) :);have q7:=(@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q2 :);have q8:=(Plot.app (Plot.app (@Ray.legal_val G κ C E q2) q7) q5 :);have q9:=(Plot.app (@Flag.legal_zero G κ C q2) (Plot.app (@legal_V G κ C E q2) q5) :);have q10:=(@legal_auto _ _ _ (Scale.instAllLegalR G) (Scale.res G b) q2 :);(Plot.app (Plot.app (Plot.app q6 q8) q9) q10 :) :);(@plot_fun q1 (λi=>NSA.Obj.El E.Ω) (λi x=>Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (λi=>instLawElInternalSpaceDyn E.Ω) (λi x=>Scale.instLawRWitnessInternalSpaceDyn G) (λi w=>Flag.excess (X.val w) 0 (Scale.res G b)) q11 :);exact Stat.le (@stat_zero G κ C E) (eval_stat q13) (id q0)));intro;unfold Flag.excess;positivity
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {n:(fixed ℕ)}
lemma Ray.chain {f:(fixed ℕ)->E.Ray} (l:Legal f) (m:(Grow p.val ((n:(fixed ℝ))) 1))
   (h:∀ i:HFin n,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (f (hval i)) (f (hval i+1)))) :
   (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (f 0) (f n)):=by
 have:G.Small (HFin n):=Scale.small_hFin (m.expand p.mod)
 refine near_end (n:=n) (f:=λ _=>f 0) (g:=f) (by rw [hcard_hFin];exact liftGrow m)
   (legalK (f 0)) l (.refl _) ?_
 intro i
 refine ⟨0,?_,?_⟩
 · rw [Ray.plus_zero];exact Near.refl _
 · rw [Ray.plus_zero];exact (h i).symm
open Lookup
variable {U R I:NSA.Obj.{0}}
lemma kM (g:HPerm (Packet U)) (x:Tape U R) (r) :
 align g x r=g (x r):=by (refine (ask (ad (ad (ad (ad (ad start U) R) g) x) r) _).use ?_;rintro ⟨⟨⟨⟨⟨_,U⟩,R⟩,g⟩,x⟩,r⟩);rfl
lemma qeJ (g h:HPerm (Packet U)) :
 align (R:=R) (g*h)=align g*align h:=by (refine (ask (ad (ad (ad (ad start R) U) h) g) _).use ?_;rintro ⟨⟨⟨⟨_,R⟩,U⟩,h⟩,g⟩);rfl
lemma qeK:align (U:=U) (R:=R) 1=1:=by (refine (ask (ad (ad start R) U) _).use ?_;rintro ⟨⟨_,R⟩,U⟩);rfl
lemma qVQ {σ:HPerm U} {S u} :
 u∈himage σ S ↔ ∃ i∈S,σ i=u:=by (refine (ask (ad (ad (ad (ad start U) σ) S) u) _).use ?_;rintro ⟨⟨⟨⟨_,U⟩,σ⟩,S⟩,u⟩);exact Finset.mem_map
lemma zxd (σ:HPerm U) (x u):sew σ x (σ u)=x u:=by
 (refine (ask (ad (ad (ad (ad start U) σ) x) u) _).use ?_;rintro ⟨⟨⟨⟨_,U⟩,σ⟩,x⟩,u⟩)
 change x (σ.symm (σ u))=x u
 rw [σ.symm_apply_apply]
variable [HFinite U] [HFinite R] [Testable (Tape U R)] {V:C.Obj} {pos:0<V.dim}
structure Keyed (p:G.R) (menu:Menu U) (X:HFinset U->(room (Tape U R) pos).Ray):Prop where
 reads (S) (x y:Tape U R) (h:∀ r i,i∈S->x r i=y r i):X S x=X S y
 key (S) (g) (hg:g∈menu) (ok:Pure g S):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p ((X S).pull (align g)) (X S))
 perm (S) (σ:HPerm U):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p ((X (himage σ S)).pull (align (sew σ))) (X S))
private lemma zE1 {A:NSA.Obj.{0}} (w:Arr (HFin n) (HPerm A)):Legal (hsuffix w):=by
 refine legal_fun λQ _ hi => ?_
 let A:=(_:Unit)×Type
 let B:=(_:A)×ℕ
 let C:=(_:B)×ℕ
 let D:=(ρ:C)×(Fin ρ.2->ρ.1.1.2 ≃ ρ.1.1.2)
 exact Transfer.Prog.plot_read D (λρ=>ρ.1.1.1.2 ≃ ρ.1.1.1.2)
  (λρ=>(List.drop ρ.1.1.2 (List.ofFn ρ.2)).prod)
  (Transfer.Prog.plot_push C (λρ=>Fin ρ.2->ρ.1.1.2 ≃ ρ.1.1.2)
   (Transfer.Prog.plot_push B (λ _=>ℕ)
    (Transfer.Prog.plot_push A (λ _=>ℕ) (legal_auto _ Q) hi) (legal_auto n Q)) (legal_auto w Q))
private lemma zf0:Legal (λg:HPerm (Packet U)=>align (R:=R) g):=by
 refine legal_fun λQ _ hg => ?_
 let A:=(_:(_:Unit)×Type)×Type
 let B:=(ρ:A)×((ρ.1.2->Bool) ≃ (ρ.1.2->Bool))
 exact Transfer.Prog.plot_read B
  (λρ=>(ρ.1.2->ρ.1.1.2->Bool) ≃ (ρ.1.2->ρ.1.1.2->Bool))
  (λρ=>Equiv.arrowCongr (Equiv.refl ρ.1.2) ρ.2)
  (Transfer.Prog.plot_push A (λρ=>(ρ.1.2->Bool) ≃ (ρ.1.2->Bool)) (legal_auto _ Q) hg)
lemma Ray.word {X:(room (Tape U R) pos).Ray} {w:(Arr (HFin n) (HPerm (Packet U)))}
  (m:(Grow p.val ((n:(fixed ℝ))) 1)) (step:∀ i,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.pull (align (w i))) X)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.pull (align (hword w))) X):=by
 have e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.pull (align (hsuffix w 0))) (X.pull (align (hsuffix w n)))) :=
  chain (f:=λi=>X.pull (align (hsuffix w i))) (legal_fun λQ _ hi =>
   (Ray.legal_pull.map (zf0.map ((zE1 w).map hi))).app (legal_auto X Q)) m (λi=>by
   rw [hsuffix_mul,qeJ,pull_mul]
   exact (step i).pull _)
 rwa [hsuffix_zero,hsuffix_end,qeK,pull_self] at e
namespace Keyed
variable {source:Menu I} {menu:Menu U} {m:(fixed ℕ)}
variable {X:HFinset U->(room (Tape U R) pos).Ray}
 (k:Keyed p menu X) (scripts:Scripts source menu m)
 (short:(Grow p.val ((hlength m (hcard I):(fixed ℝ))) 1))
include k scripts short
lemma block {g} (req:g∈source) (e:Patch I U) (r:HFinset U) (s:HFinset I)
  (eq:∀ i,e i∈r↔i∈s)
  (large:m*(m+1)+hcard I<=HFinset.card r)
  (pres:Preserves g s) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p ((X r).pull (align (implant e g))) (X r)):=by
 obtain ⟨σ,w,wk,a⟩:=scripts.event req e r s eq large pres
 apply ((k.perm r σ).symm.pull _).trans
 have v:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p ((X (himage σ r)).pull (align (hword w))) (X (himage σ r))) :=
  Ray.word short (λi=>k.key _ _ (wk i).1 (wk i).2)
 refine Ray.Near.trans ?_ ((v.pull _).trans (k.perm r σ))
 have eq:((X (himage σ r)).pull (align (sew σ))).pull (align (implant e g)) =
   ((X (himage σ r)).pull (align (hword w))).pull (align (sew σ)):=by
  apply Ray.injective;funext x;simp only [Ray.pull_val]
  apply k.reads
  intro z u m
  obtain ⟨i,h,rfl⟩:=qVQ.mp m
  rw [kM,zxd,kM,kM,kM,a _ _ h]
 rw [eq];exact Ray.Near.refl _
lemma qwH {g} (req:g∈source) (e:FieldPatch n I U) (r:HFinset U) (s:HFinset I)
   (eq:∀ j i,slotAt e j i∈r↔i∈s) (pres:Preserves g s)
   (many:m*(m+1)+hcard I<=n) (small:(Grow p.val ((n:(fixed ℝ))) 1)) :
   (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p ((X r).pull (align (echo e g))) (X r)):=by
 by_cases nonempty:∃ i,i∈s
 · rw [echo_word]
   refine Ray.word small (λj=>by
    rw [echo_step]
    apply k.block scripts short req (slotAt e j) r s (eq j) _ pres
    apply many.trans
    obtain ⟨i,h⟩:=nonempty
    simp only [slotAt_apply] at eq
    have u (j):=(eq j i).mpr h
    revert u
    refine (ask (ad (ad (ad (ad (ad (ad start U) n) I) e) r) i) _).use ?_
    rintro ⟨⟨⟨⟨⟨⟨_,U⟩,n⟩,I⟩,e⟩,r⟩,i⟩ hit
    simpa using Fintype.card_le_of_injective (λj=>(⟨e (j,i),hit j⟩:r))
     (λ _ _ z=>congrArg Prod.fst (e.injective (congrArg Subtype.val z))))
 · have a:(X r).pull (align (echo e g))=X r:=by
    apply Ray.injective;funext x;simp only [Ray.pull_val]
    apply k.reads;intro z u m
    rw [kM,echo_off]
    rintro j i rfl
    exact nonempty ⟨i,(eq j i).mp m⟩
   rw [a];exact Ray.Near.refl _
end Keyed
end OAI.NumberTheory.RankCircuits.XTR.Lab
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open HX.Obj Tally
abbrev s7:=QN 509700000
abbrev Block:=HFin s7
abbrev Dot:=(ProdObj Block Pairing)
variable {G:Scale}
abbrev Q3 (G:Scale):=G.res locTier.v
abbrev y4 (G:Scale):=G.res (Q 509100000)
abbrev ruby (G:Scale):=G.res (Q 509300000)
abbrev spark:=Q 509300002
lemma zpH:0<s7:=QN_pos _
def first:Block:=by
 have h:=zpH
 have e:∃ i:Block,hval i=0:=by
  (revert h;refine (ask (ad start (QN 509700000)) _).use ?_;rintro ⟨_,n⟩ h)
  exact ⟨⟨0,h⟩,rfl⟩
 exact Classical.choose e
def dot (u:Pairing):Dot:=ipair first u
def qJK {A B:NSA.Obj.{0}} (k:A) (r:HFinset B):HFinset (ProdObj A B) :=
 (by refine (im (ad (ad (ad (ad start A) B) k) r) _).pick ?_
     exact (λρ=>ρ.2.map ⟨λu=>(ρ.1.2,u),λ _ _ e=>congrArg Prod.snd e⟩))
def ink (r:Reads):HFinset Dot:=qJK first r
def full:Reads:=oppSet ∅
@[simp] theorem qJO:ink ∅ = ∅ := by (refine (ask (ad (ad (ad start Block) Pairing) first) _).use ?_;rintro ⟨⟨⟨_,b₀⟩,n₀⟩,k₀⟩);simp
@[simp] theorem WO (u) (r:Reads):dot u∈ink r↔u∈r:=by
 (refine (ask (ad (ad (ad (ad (ad start Block) Pairing) first) u) r) _).use ?_;rintro ⟨⟨⟨⟨⟨_,b₀⟩,n₀⟩,k₀⟩,u⟩,r⟩);simp
 constructor
 · rintro ⟨a,ha,e⟩
   have hu:a=u:=congrArg Prod.snd e
   exact hu ▸ ha
 · exact λh=>⟨u,h,rfl⟩
@[simp] theorem qVP (u:Pairing):u∈full:=by
 apply mem_oppSet.mpr
 refine (ask (ad (ad start Pairing) u) _).use ?_
 rintro ⟨⟨_,I⟩,u⟩;simp
@[simp] theorem qJQ (u:Pairing):ink {u} = {dot u}:=by (refine (ask (ad (ad (ad (ad start Block) Pairing) first) u) _).use ?_;rintro ⟨⟨⟨⟨_,b₀⟩,n₀⟩,k₀⟩,u⟩);simp;rfl
lemma uO (r) :
 (HFinset.card (ink r):(fixed ℝ))=HFinset.card r:=by (refine (ask (ad (ad (ad (ad start Block) Pairing) first) r) _).use ?_;rintro ⟨⟨⟨⟨_,b₀⟩,n₀⟩,k₀⟩,r⟩);simp
lemma xW (r:Reads) :
  (HFinset.card r:(fixed ℝ))<=2*N:=by
 (refine (ask (ad (ad start (QN 506000000)) r) _).use ?_;rintro ⟨⟨_,cap0⟩,r⟩);simpa using (Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_univ r)
variable {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Stock (T:NSA.Obj.{0}) [HFinite T] [Testable T] [Nonempty T] (pos:0<V.dim) where
 pool:HFinset Dot->(room T pos).Ray
 legal_pool:Legal pool
 perm (p:HPerm Dot) (S) :
  ∃ g,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (Q3 G) ((pool (himage p S)).pull g) (pool S))
 none:pool ∅ = 0
 skew {a b c d} (h:Rect a b c d) :
  Thin (Q3 G) (pool a) (pool b) (pool c) (pool d)
 hot (u):¬ (Much (price G) ((pool {u}).energy) 1)
 rise (s):(Grow locPrice.v ((pool s).energy.val^2) (((HFinset.card s:(fixed ℝ))+1)^3))
 soot (s) {i:ℕ} (l:100 <= i) (h:i<=509999900)
   (k:(QS i).Mod (HFinset.card s)) :
  (Much (G.res (Q i)) (f4 (pool s) (Q (i+2))) 1)
lemma qJP {a b c d:Reads} (h:Rect a b c d) :
   Rect (ink a) (ink b) (ink c) (ink d):=by
 unfold Rect at *
 intro w
 by_cases e:ifst w=first
 · have u:w=dot (isnd w):=by
    unfold dot;rw [← e];symm;exact ipair_eta _
   rw [u,WO,WO,WO,WO];exact h _
 · have out (s:Reads):w∉ink s:=by
    revert e
    refine (ask (ad (ad (ad (ad (ad start Block) Pairing) first) w) s) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,b⟩,n⟩,k⟩,w⟩,s⟩ e m
    obtain ⟨y,_,hy⟩:=Finset.mem_map.mp m
    exact e (congrArg Prod.fst hy.symm)
   simp [out]
namespace Stock
variable {T:NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
def X (r:Reads):=z.pool (ink r)
lemma legal_X:Legal z.X:=by
 refine legal_fun λQ _ hr=>z.legal_pool.map ?_
 let A:=(ρ:(_:(_:Unit)×Type)×Type)×ρ.1.2
 let B:=(ρ:A)×Finset ρ.1.2
 exact Transfer.Prog.plot_read B (λρ=>Finset (ρ.1.1.1.2×ρ.1.1.2))
  (λρ=>ρ.2.map ⟨λu=>(ρ.1.2,u),λ _ _ e=>congrArg Prod.snd e⟩)
  (Transfer.Prog.plot_push A (λρ=>Finset ρ.1.2) (legal_auto _ Q) hr)
@[simp] theorem empty:z.X ∅ = 0:=by rw [X,qJO,z.none]
lemma thin {a b c d} (h:Rect a b c d) :
  Thin (Q3 G) (z.X a) (z.X b) (z.X c) (z.X d) :=
 z.skew (qJP h)
lemma growth (r):(Grow locPrice.v ((z.X r).energy.val^2) (((HFinset.card r:(fixed ℝ))+1)^3)):=by
 simpa only [uO,X] using z.rise (ink r)
lemma Po (r):(Much (ruby G) (f4 (z.X r) spark) 1) :=
 z.soot _ (i:=509300000) (by decide) (by decide) (by
   rw [uO]
   exact Grow.boundedBy (Scale.Mod.mul (Grow.twoBound _) (progQ (by decide:506000000<=509300000)))
     (trop_hnatCast _) (xW r))
variable [Deep G]
lemma mild (r):(z.X r).Mild (nGoal G):=by
 have c:Grow (nGoal G).val (HFinset.card r:fixed ℝ) 1 :=
  ((Grow.twoBound _).mulOne (U8 G (by decide:506000000<=510000000))).boundedBy
    (trop_hnatCast _) (xW r)
 have e:Grow (nGoal G).val locPrice.v 1 :=
  (QS_cmp 100).1.expand ((Grow.of_nonneg_le (Q_pos _).le
    (Q_strictMono.monotone (by decide:100<=506000000))).trans
    (U8 G (by decide:506000000<=510000000)))
 have u:=((z.growth r).expand e).trans ((c.add (.refl _)).powOne 3)
 exact u.sqrtBound (show 0<=(z.X r).energy.val from Ray.energy_nonneg _)
  (max_eq_left (sq_nonneg _)).symm
end Stock
variable [Deep G] {R:NSA.Obj.{0}} [HFinite R] [Testable (Tape Dot R)]
 {pos:0<V.dim}
lemma qS3 (G:Scale) [Deep G]:locTier<=G :=
 (QS_strictMono.monotone (by decide:509999900<=510000000)).trans Deep.high
lemma UP (G:Scale) [Deep G]:Grow (Q3 G).val locTier.v 1/\locTier.Mod (Q3 G).val :=
 scaleBridge (qS3 G)
lemma zqF (G:Scale) [Deep G] {i:ℕ} (m:i<=509999900) :
 Grow (Q3 G).val (Q i) 1:=Grow.expand (progQ m) (UP G).1
lemma KE (G:Scale) [Deep G] {i:ℕ} (m:i<=509999900) :
 Grow (Q3 G) (G.res (Q i)) 1:=liftGrow (zqF G m)
lemma farm {m:Menu Dot} {X:HFinset Dot->Tape Dot R->V.Flag}
   (l:Located ledgerD locPrice locTier LocStep V m X) :
   ∃ z:Stock (Tape Dot R) pos,Keyed (Q3 G) m z.pool:=by
 have ll:=l.legal_X
 let P s:(room (Tape Dot R) pos).Ray:=⟨X s,ll.app (legal_auto s)⟩
 have k:Keyed (Q3 G) m P:=by
   refine ⟨l.reads, ?_, ?_⟩
   · intro s g h ok
     rw [Ray.Near,Ray.d2_comm,Ray.d2,mean,room_mass]
     apply (not_congr (RTrop.grow ..)).mpr
     exact Much.shrink (l.gate s g h ok) (UP G).2
   · intro s p
     rw [Ray.Near,Ray.d2_comm,Ray.d2,mean,room_mass]
     apply (not_congr (RTrop.grow ..)).mpr
     exact Much.shrink (l.perm s p) (UP G).2
 refine ⟨⟨P,by exact ll,λp s=>⟨_,k.perm s p⟩, ?_,?_,?_,?_,?_⟩,k⟩
 · exact Ray.injective (funext l.zero)
 · intro a b c d h;constructor
   rw [gap_eq,stat,mean,room_mass]
   apply (not_congr (RTrop.grow ..)).mpr
   exact Much.shrink (l.flat h) (UP G).2
 · intro u
   rw [← Ray.d2_zero,Ray.d2,mean,room_mass]
   intro e
   apply l.signal u
   have p:locPrice<=G:=(QS_strictMono.monotone (by decide:100<=510000000)).trans Deep.high
   have w:=(not_congr (RTrop.grow (price G) 1 _)).mp e
   rw [Scale.R.val_one] at w
   exact Much.shrink w (scaleBridge p).1
 · intro s
   rw [← Ray.d2_zero,Ray.d2,mean,room_mass]
   exact l.growth s
 · intro s i a b t
   rw [f4,stat,mean,room_mass]
   have v:Grow (QS i).v (G.res (Q i)).val 1 :=
     (dD G (i:=i) (by omega)).expand (QS_cmp i).2
   apply (not_congr (RTrop.grow ..)).mpr
   exact Much.shrink (l.tails s (.two i a b) t) v
end OAI.NumberTheory.RankCircuits.XTR.Player
end
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
open FW Housing
variable {p:Stage}
abbrev iM (p:Stage):=Flash p->ℤ
abbrev Flash.col (y:Flash p):=y.pitch.1.2.val
abbrev Flash.row (y:Flash p):=y.pitch.1.1.val
namespace Step
variable (f:Step p) (s:iM p)
def solo:Recipe p:=λy i j =>
 if y.step=f/\i=y.col/\j=y.row then some (s y) else none
set_option maxRecDepth 4096 in
lemma zA4 {s t:iM p} (P:Flash p->Prop) (a:ℤ)
  (e:∀ y,P y->t y=s y+a) :
  (f.solo t).filter P=((f.solo s).filter P).offset a:=by
 funext y i j
 simp only [Recipe.filter,Recipe.offset,solo]
 split_ifs with h
 · simp [e y h,add_comm]
 all_goals rfl
set_option maxRecDepth 4096 in
lemma Qo (P:Flash p->Prop) {z x:Slot p} {v}
  (h:((f.solo s).filter P).table f z x v≠0) :
  (Seat f.input x/\Seat f.output z) ∧
  ∃ y:Flash p,v = .inr y/\Recipe.Path f x y z/\y.step=f/\P y:=by
 obtain ⟨y,rfl,k,a,j,-⟩:=Recipe.edge h
 simp only [Recipe.jump,Recipe.filter,solo] at j
 split_ifs at j with hp g
 rcases g with ⟨e,c,d⟩
 subst f
 exact ⟨⟨⟨k.src.1.false,k.src.2,c.trans_lt y.pitch.1.2.isLt⟩,
  k.dst.1.false,k.dst.2,d.trans_lt y.pitch.1.1.isLt⟩,y,rfl,k,rfl,hp⟩
end Step
def focus (B:Scope p) (U:Mask p):Scope p :=
 λx=>B x/\U (x.node.set 0)
set_option maxRecDepth 4096 in
lemma Rotates.focus {B:Scope p} (h:Rotates B) (U:Mask p) :
  Rotates (focus B U):=by
 rintro x a ⟨b,u⟩
 refine ⟨h x a b,?_⟩
 rw [Slot.roll,Slot.qY9]
 exact u
set_option maxRecDepth 4096 in
lemma Step.zA3 (f:Step p) (s:iM p)
   (P:Flash p->Prop) (U W:Mask p)
   (h:∀ a,U a -> ∀ y,P y -> ∀ b,
    (∀ i, |f.zh0 a i - (f.posZ b i+zh2 y i)| <= p.e.s^2)->W b) :
   Missing p.e p.stock
    (onGate (λz=>¬ focus (Seat f.output) W z)
     (((f.solo s).filter P).table f) (focus (Seat f.input) U)):=by
 intro z x v a ha q r hx hy hz one
 rw [onGate_eval]
 split
 · rename_i e
   by_contra ne
   obtain ⟨⟨_,out⟩,y,rfl,k,eq,g⟩:=f.Qo s P ne
   exact e.2 ⟨out,h _ e.1.2 _ g _ (k.speed eq ha hx hy hz one)⟩
 · rfl
end OAI.NumberTheory.EllipticRank.Geo
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open Dither
open HX.Obj Tally
abbrev height:=QN 509400000
abbrev o4:=height-1
abbrev breadth:=QN 509600000
abbrev F9:=(Q 509200000)⁻¹
abbrev depth:=o4*F9/2
abbrev skips:=QN 509050000
abbrev Throw:=HFin breadth
abbrev Level:=HFin (o4+1)
abbrev Jog:=HFin skips
abbrev aZ:=(ProdObj Throw ((ProdObj Level Jog)))
abbrev Samples (T:NSA.Obj.{0}):=(ProdObj T aZ)
lemma count:o4+1=height:=by
 have p:=QN_pos 509400000
 (revert p;refine (ask (ad start (QN 509400000)) _).use ?_;rintro ⟨_,n⟩ p)
 omega
lemma Qa :
  (o4:(fixed ℝ))=height - (1:(fixed ℝ)):=by
 apply eq_sub_iff_add_eq.mpr
 rw [← hnatCast_one,← hnatCast_add,count]
scoped instance:Nonempty Level:=by (refine (ask (ad start (QN 509400000)) _).use ?_;rintro ⟨_,cap0⟩);infer_instance
scoped instance:Nonempty Jog:=by
 have:0<skips:=QN_pos _
 (revert this;refine (ask (ad start (QN 509050000)) _).use ?_;rintro ⟨_,cap0⟩ this);exact Fin.pos_iff_nonempty.mp this
scoped instance:Nonempty Throw:=by
 have:0<breadth:=QN_pos _
 (revert this;refine (ask (ad start (QN 509600000)) _).use ?_;rintro ⟨_,cap0⟩ this);exact Fin.pos_iff_nonempty.mp this
variable (G:Scale) [Deep G]
scoped instance:G.Small Level:=Scale.small_hFin (by rw [count];exact qDeep G (by decide:509400000<=510000000))
scoped instance:G.Small Jog:=Scale.small_hFin (by exact qDeep G (by decide:509050000<=510000000))
scoped instance:G.Small Throw:=Scale.small_hFin (by exact qDeep G (by decide:509600000<=510000000))
scoped instance:Testable Level:=Fits.test (.of (by rw [hcard_hFin,count];exact poundQ (by decide:509400000<=509999999)))
scoped instance:Testable Jog:=Fits.test (.of (by rw [hcard_hFin];exact poundQ (by decide:509050000<=509999999)))
scoped instance:Testable Throw:=Fits.test (.of (by rw [hcard_hFin];exact poundQ (by decide:509600000<=509999999)))
lemma Iy:G.Mod (o4:fixed ℝ):=by
 rw [Qa]
 exact (qDeep G (by decide:509400000<=510000000)).sub G.mod_one
lemma eC {p:fixed ℝ}:Grow p F9 1:=Grow.invBound (Grow.notSmall (qOne _))
lemma qtn:G.Mod depth:=Grow.divOne (Scale.Mod.mul (Iy G) eC) (by norm_num)
abbrev bins:Bins G where
 n:=o4
 k:=breadth
 a := -depth
 h:=F9
 mn:=Iy G
 mk':=qDeep G (by decide:509600000<=510000000)
 ma:=(qtn G).neg
 mh:=eC
 pos:=QN_pos _
 nn:=(inv_pos.mpr (Q_pos _)).le
lemma zqI:(bins G).b=depth:=by simp only [Bins.b,depth];ring
lemma ht:(bins G).ht=G.res F9:=rfl
lemma err :
 (bins G).err=G.res (F9/breadth):=rfl
abbrev B3:=G.res height
lemma WA:0< B3 G :=
 zero_lt_one.trans_le (M6 G (by decide:509400000<=510000000))
variable {G} {T:NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
private lemma Lf {A B:NSA.Obj.{0}} [HFinite B] [Nonempty B] [Testable B]
  {f:(ProdObj A B)->G.R} (l:Legal f):Legal (λa=>ravg (λb=>f (ipair a b))) :=
 Current.curAvgLeg (A:=B) (B:=A) (f:=λa b=>f (ipair a b))
  (legal_fun λ _ _ ha=>plot_fun λQ u _ hb =>
   l.map ((legal_ipair.map (ha.reindex u)).app hb))
private lemma qLb {A B:NSA.Obj.{0}} {f:(ProdObj A B)->G.R}
  (l:Legal f) (a:A):Legal (λb=>f (ipair a b)) :=
 legal_fun λQ _ hb=>l.map ((legal_ipair.map (legal_auto a Q)).app hb)
lemma zei (f:Samples T->G.R) (l:Legal f:=by exact byPlot _) :
    B3 G*ravg f =
     ravg (λt=>ravg (λi:Throw=>Scale.sum (λj:Level =>
      ravg (λk:Jog=>f (ipair t (ipair i (ipair j k))))))):=by
  rw [ravg_prod l]
  rw [← ravg_mul _ (Lf l)]
  congr 1;funext t
  have lt:=qLb l t
  rw [ravg_prod lt]
  rw [← ravg_mul _ (Lf lt)]
  congr 1;funext i
  have li:=qLb lt i
  rw [ravg_prod li,ravg,rexpect_unif (Lf li)]
  rw [hcard_hFin,count]
  exact mul_div_cancel₀ _ (WA G).ne'
abbrev At (f:T->Throw->Level->Jog->G.R) (w:Samples T) :=
 f (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w))) (isnd (isnd (isnd w)))
lemma qfV {f:T->Throw->Level->Jog->G.R} (l:Legal f):Legal (At f):=by
 refine legal_fun λ _ _ hw => ?_
 have h1:=legal_isnd.map hw
 have h2:=legal_isnd.map h1
 exact (((l.map (legal_ifst.map hw)).app (legal_ifst.map h1)).app
  (legal_ifst.map h2)).app (legal_isnd.map h2)
lemma zeg (f:T->Throw->Level->Jog->G.R) (l:Legal f:=by exact byPlot _) :
    B3 G*ravg (At f) =
     ravg (λt=>ravg (λi=>Scale.sum (λj=>ravg (f t i j)))):=by
  rw [zei (At f) (qfV l)]
  simp only [At,ifst_ipair,isnd_ipair]
namespace Stock
variable {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
 {pos:0<V.dim} (z:Stock T pos)
abbrev part (t:T) (i:Throw) (j:Level):V.Sector :=
 (bins G).part i (z.X full t) j
lemma legal_part:Legal z.part:=by unfold part;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part (bins G) J_2) (legal_auto V J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Ray.legal_val J_2) (legal_auto (X z full) J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) ‹Plot x_2›
abbrev piece (w:Samples T) :=
 z.part (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w)))
lemma qPK:Legal z.piece:=by
 refine legal_fun λ _ _ hw => ?_
 have h:=legal_isnd.map hw
 exact ((z.legal_part.map (legal_ifst.map hw)).app (legal_ifst.map h)).app
  (legal_ifst.map (legal_isnd.map h))
lemma capacity:B3 G*ravg (λw=>(z.piece w).obj.dim)=V.dim:=by
 have lf:Legal (λt i j (_:Jog)=>(z.part t i j).obj.dim):=by
  refine legal_fun λ _ _ ht=>plot_fun λ _ u _ hi =>
   plot_fun λQ v _ hj => ?_
  have d:=HX.Obj.legal_dim.map ((Sector.legal_obj.map (legal_auto V Q)).app
   (((z.legal_part.map ((ht.reindex u).reindex v)).app (hi.reindex v)).app hj))
  exact plot_fun λ _ w _ _=>d.reindex w
 refine (zeg _ lf).trans ?_
 rw [← ravg_const (I:=T) V.dim]
 congr 1;funext t
 rw [← ravg_const (I:=Throw) V.dim]
 congr 1;funext i
 simp only [ravg_const]
 exact Slices.dim ((bins G).slices i (z.X full t))
abbrev tray:Tray (room (Samples T) pos) where
 box:=z.piece
 legal:=z.qPK
 pos:=by
  change 0<ravg (λw=>(z.piece w).obj.dim)
  exact pos_of_mul_pos_right (show 0< B3 G*ravg (λw=>(z.piece w).obj.dim)
   by rw [z.capacity];exact pos) (WA G).le
lemma share :
  z.tray.share=(B3 G)⁻¹:=by
 unfold Tray.share;rw [room_mass]
 change ravg (λw=>(z.piece w).obj.dim)/_=_
 rw [div_eq_iff pos.ne',← z.capacity,inv_mul_cancel_left₀ (WA G).ne']
lemma Kj (pos:0<V.dim) (f:T->Throw->Level->Jog->G.R)
  (l:Legal f:=by exact byPlot _) :
  B3 G*(room (Samples T) pos).mean (At f) =
   (room T pos).stat (λt=>ravg (λi=>Scale.sum (λj=>ravg (f t i j)))) (by have h:Legal f:=l;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Throw J)) (plot_proof λi=>instTestableThrow)) (plot_proof λi=>instHFiniteHFin breadth)) (plot_proof λi=>instNonemptyElThrow)) (plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto Level J_1)) (plot_proof λi=>instSmallLevel G)) (plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto Jog J_2)) (plot_proof λi=>instTestableJog)) (plot_proof λi=>instHFiniteHFin skips)) (plot_proof λi=>instNonemptyElJog)) (Plot.app (Plot.app (Plot.app (h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)))):=by
 unfold stat mean;rw [room_mass,room_mass,←mul_div_assoc,zeg f l]
lemma zek (f:T->Throw->Level->Jog->G.R) (l:Legal f:=by exact byPlot _) :
    z.tray.lab.mean (At f) =
     (room T pos).stat (λt=>ravg (λi=>Scale.sum (λj=>ravg (f t i j)))) (by have h:Legal f:=l;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Throw J)) (plot_proof λi=>instTestableThrow)) (plot_proof λi=>instHFiniteHFin breadth)) (plot_proof λi=>instNonemptyElThrow)) (plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto Level J_1)) (plot_proof λi=>instSmallLevel G)) (plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto Jog J_2)) (plot_proof λi=>instTestableJog)) (plot_proof λi=>instHFiniteHFin skips)) (plot_proof λi=>instNonemptyElJog)) (Plot.app (Plot.app (Plot.app (h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)))):=by
  have h:=z.tray.rebase (At f)
  rw [z.share] at h
  refine Eq.trans ?_ (Kj pos f l)
  rw [← h,mul_inv_cancel_left₀ (WA G).ne']
lemma zel (f:T->Throw->Level->G.R) (l:Legal f:=by exact byPlot _) :
    z.tray.lab.mean (At (λt i j _=>f t i j)) =
     (room T pos).stat (λt=>ravg (λi=>Scale.sum (f t i))) (by have h:Legal f:=l;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Throw J)) (plot_proof λi=>instTestableThrow)) (plot_proof λi=>instHFiniteHFin breadth)) (plot_proof λi=>instNonemptyElThrow)) (plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto Level J_1)) (plot_proof λi=>instSmallLevel G)) (Plot.app (Plot.app (h J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))):=by
  have u:Legal (λt i j (_:Jog)=>f t i j) :=
    legal_fun λ _ _ ht=>plot_fun λ _ u _ hi=>plot_fun λ _ v _ hj =>
     plot_fun λ _ w _ _=>(((l.map ((ht.reindex u).reindex v)).app (hi.reindex v)).app hj).reindex w
  rw [zek z _ u]
  simp only [ravg_const]
end Stock
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open HX.Obj Tally
namespace Stock
open Classical
abbrev Plane (d n:fixed ℕ):=ProdObj (HFin d) (ProdObj Bit (HFin n))
def MP (d n j:fixed ℕ):HFinset (Plane d n) :=
 (by refine (im (ad (ad (ad start d) n) j) _).pick ?_
     exact (λρ=>Finset.univ.filter
      (λw:Fin ρ.1.1.2×Bool×Fin ρ.1.2=>w.1.val<ρ.2)))
abbrev queue:=MP s7 N
lemma zkU (d n:fixed ℕ):Legal (MP d n):=by
 classical
 refine legal_fun λQ _ hj => ?_
 let A:=(_:(_:Unit)×ℕ)×ℕ
 let B:=(_:A)×ℕ
 exact Transfer.Prog.plot_read B (λρ=>Finset (Fin ρ.1.1.2×Bool×Fin ρ.1.2))
  (λρ=>Finset.univ.filter (λw:Fin ρ.1.1.2×Bool×Fin ρ.1.2=>w.1.val<ρ.2))
  (Transfer.Prog.plot_push A (λ _=>ℕ) (legal_auto _ Q) hj)
lemma zkT:Legal queue:=zkU s7 N
lemma zkV (d n:fixed ℕ):MP d n 0 = ∅ := by (refine (ask (ad (ad start d) n) _).use ?_;rintro ⟨⟨_,k⟩,n⟩);simp
@[simp] theorem zkW:queue 0 = ∅ := zkV s7 N
private lemma zoB (d n:ℕ) (k j:Fin d) (r:Finset (Bool×Fin n))
   (hr:∀ u,u∈r) (i:Fin d) (x:Bool×Fin n) :
 let E:(Bool×Fin n) ↪ Fin d×Bool×Fin n :=
   ⟨λx=>(k,x),λ _ _ e=>congrArg Prod.snd e⟩
 let P:=Equiv.prodCongr (Equiv.swap k j) (Equiv.refl (Bool×Fin n))
 let b (t:ℕ):=(i,x)∈Finset.univ.filter (λw:Fin d×Bool×Fin n=>w.1.val<t)
 ((b j.val↔b (j.val+1))/\((i,x)∈(r.map E).map P.toEmbedding↔(i,x)∈(∅ : Finset (Fin d×Bool×Fin n)))) ∨
   ((b j.val↔(i,x)∈(∅ : Finset (Fin d×Bool×Fin n)))/\((i,x)∈(r.map E).map P.toEmbedding↔b (j.val+1))):=by
 dsimp only
 let E:(Bool×Fin n) ↪ Fin d×Bool×Fin n :=
   ⟨λx=>(k,x),λ _ _ e=>congrArg Prod.snd e⟩
 let P:=Equiv.prodCongr (Equiv.swap k j) (Equiv.refl (Bool×Fin n))
 have em:(i,x)∈(r.map E).map P.toEmbedding↔i=j:=by
   constructor
   · intro t
     obtain ⟨y,hy,e⟩:=Finset.mem_map.mp t
     obtain ⟨z,_,rfl⟩:=Finset.mem_map.mp hy
     have eq:Equiv.swap k j k=i:=congrArg Prod.fst e
     exact eq.symm.trans (Equiv.swap_apply_left ..)
   · rintro rfl
     refine Finset.mem_map.mpr ⟨E x,Finset.mem_map.mpr ⟨x,hr x,rfl⟩,?_⟩
     change (Equiv.swap k i k,x)=(i,x)
     rw [Equiv.swap_apply_left]
 rw [em]
 by_cases eq:i=j
 · subst i;right;simp
 · left
   simp [eq]
   exact ⟨le_of_lt,λh=>lt_of_le_of_ne h eq⟩
lemma qfn (d n:fixed ℕ) (k j:HFin d)
  (r:HFinset (ProdObj Bit (HFin n))) (hr:∀ u,u∈r) :
  ∃ p,Rect (MP d n (hval j)) (MP d n (hval j+1))
    (himage p (qJK k r)) ∅ := by
 unfold Rect
 let p:HPerm (Plane d n) :=
  (by refine (im (ad (ad (ad (ad start d) n) k) j) _).pick ?_
      exact (λρ=>Equiv.prodCongr (Equiv.swap ρ.1.2 ρ.2)
       (Equiv.refl (Bool×Fin ρ.1.1.2))))
 refine ⟨p,?_⟩
 unfold p
 revert hr
 refine (ask (ad (ad (ad (ad (ad start d) n) k) j) r) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,d⟩,n⟩,k⟩,j⟩,r⟩ hr ⟨i,x⟩
 exact zoB d n k j r hr i x
lemma append (j:Block) :
  ∃ p,Rect (queue (hval j)) (queue (hval j+1))
   (himage p (ink full)) ∅ := by
 exact qfn s7 N first j full qVP
lemma zfX (d n:fixed ℕ) (s:HFinset (Plane d n)) :
  (HFinset.card s:(fixed ℝ))<=(d:fixed ℝ)*(2*(n:(fixed ℝ))):=by
 (refine (ask (ad (ad (ad start d) n) s) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,s⟩);simpa using (Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_univ s)
lemma qlA (s:HFinset Dot) :
  (HFinset.card s:(fixed ℝ))<= s7*(2*(N:(fixed ℝ))):=by
 exact zfX s7 N s
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C} {V:C.Obj}
variable {T:NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
 {pos:0<V.dim} (z:Stock T pos)
local instance:G.Small Block:=Scale.small_hFin (qDeep G (by decide:509700000<=510000000))
lemma qGa {p x r:G.R} (g:Grow p (x^4) (r^3)) (h:Much p 1 r) :
  Much p (x/r) 1:=by
 intro k
 have r₀:Grow p r x:=by
  simpa only [one_mul,div_mul_cancel₀ _ h.nonzero] using k.mul (Grow.refl r)
 have q:=(r₀.pow 4).trans g
 apply h.mul_cancel_right (pow_ne_zero 3 h.nonzero)
 simpa only [one_mul,← pow_succ'] using q
lemma qVF {S:HFinset Dot} {W:(room T pos).Ray}
  (z:Stock T pos) (m:W.Mild (nGoal G)) :
  Grow (ruby G) ((W.pair (z.pool S))^4) (G.res s7^3):=by
 let p:=ruby G
 let r:=G.res s7
 have nr:Grow p 1 r:=Grow.notSmall (M6 G (by decide:509700000<=510000000))
 have low:Grow p (nGoal G) 1:=N4 G (by decide:506000000<=509300000)
 have e:Grow p.val (Q 509700000) r.val:=by
  have h:Grow p.val 1 r.val:=nr
  have u:=(Scale.res_approx (qDeep G (by decide:509700000<=510000000))).shrink p.mod
  have a:Much p.val (Q 509700000 - r.val) 1:=u
  simpa only [sub_add_cancel] using (a.grow.trans h).add (Grow.refl r.val)
 have q:=U8 G (by decide:509300000<=510000000)
 have n:Grow p.val (N:fixed ℝ) 1:=(Grow.of_nonneg_le (Q_pos _).le
  (Q_strictMono.monotone (by decide:506000000<=509300000))).trans q
 have b:Grow p.val (HFinset.card S:fixed ℝ) r.val:=by
  refine (Grow.of_nonneg_le (trop_hnatCast _) (qlA S)).trans ?_
  simpa only [mul_one,s7,QN_cast] using e.mul ((Grow.twoBound _).mulOne n)
 have c:Grow p.val locPrice.v 1 :=
  (QS_cmp 100).1.expand ((Grow.of_nonneg_le (Q_pos _).le
   (Q_strictMono.monotone (by decide:100<=509300000))).trans q)
 have a:Grow p ((z.pool S).energy^2) (r^3) :=
  ((z.rise S).expand c).trans ((b.add (show Grow p.val 1 r.val from nr)).pow 3)
 have d:=(Grow.of_nonneg_le (sq_nonneg _) (W.cs (z.pool S)) (g:=p)).pow 2
 rw [← pow_mul,mul_pow] at d
 exact d.trans (((Grow.expand m low).powOne 2).leftOne _ |>.trans a)
private lemma qLZ {D:Scale} {p:D.R} {n:fixed ℕ} [D.Small (HFin n)]
  (f:fixed ℕ->D.R) (c:D.R)
  (sm:Grow p (D.res (hcard (HFin n))) 1) (lf:Legal f)
  (h:∀ i:HFin n,AlmostLE p c (f (hval i+1) - f (hval i))) :
  AlmostLE p (D.res (hcard (HFin n))*c) (f n - f 0):=by
 have w:=labLESum (p:=p) (I:=HFin n) (f:=λ _=>c)
  (g:=λi=>f (hval i+1) - f (hval i))
  sm (legalK c) (labStep (n:=n) (f:=f) lf) h
 rwa [Scale.sum_const,lf.sum_step] at w
variable (Z:(room T pos).Ray) (fixed:∀ p,Z.pull p=Z) (m:Z.Mild (nGoal G))
include fixed m
lemma zy1 (i:Block) :
  (AlmostLE (Q3 G) (Z.pair (z.X full)) (Z.pair (z.pool (queue (hval i+1))) -
   Z.pair (z.pool (queue (hval i))))):=by
 obtain ⟨p,r⟩:=append i
 have a:=(z.skew r).near
 rw [z.none,Ray.plus_zero] at a
 have h:Z.Mild (Q3 G):=Grow.expand m (KE G (by decide:506000000<=509999900))
 obtain ⟨g,b⟩:=z.perm p (ink full)
 have c:=b.pair_r h
 have d:=Z.pull_pair g (z.pool (himage p (ink full)))
 rw [fixed] at d;rw [d] at c
 unfold X
 (apply AlmostLE.absorb (AlmostEq.le (Ray.Near.pair_r a h)) (AlmostEq.le (AlmostEq.symm c));linarith only [Ray.super Z (z.pool (queue (hval i))) (z.pool (himage p (ink full)))])
lemma silent:(AlmostLE (ruby G) (Z.pair (z.X full)) 0):=by
 have h:(AlmostLE (Q3 G) (G.res (hcard Block)*Z.pair (z.X full)) (Z.pair (z.pool (queue s7)) - Z.pair (z.pool (queue 0)))):=by
   have lj:Legal (λj=>Z.pair (z.pool (queue j))) :=
    legal_fun λQ _ hj=>(Ray.legal_pair.map (legal_auto Z Q)).app (z.legal_pool.map (zkT.map hj))
   have sm:Grow (Q3 G) (G.res (hcard Block)) 1:=by
    rw [hcard_hFin];exact KE G (by decide:509700000<=509999900)
   exact qLZ (D:=G) (p:=Q3 G) (n:=s7)
    (λj=>Z.pair (z.pool (queue j))) (Z.pair (z.X full)) sm lj (z.zy1 Z fixed m)
 rw [zkW,z.none,Ray.pair_zero,sub_zero,hcard_hFin] at h
 have gap:=l9 G (by decide:509300000<509700000)
 have tiny:=qGa (qVF (S:=queue s7) z m) gap
 have p:=zero_lt_one.trans_le (M6 G (by decide:509700000<=510000000))
 have e:=(h.shrink (KE G (by decide:509300000<=509999900))).mul_left_nonneg
   (inv_pos.mpr p).le gap.invTiny.grow
 have ce:hnatCast s7=Q 509700000:=QN_cast _
 rw [ce,inv_mul_cancel_left₀ p.ne',← div_eq_inv_mul] at e
 rw [ce] at tiny
 exact e.trans (AlmostEq.ofTiny tiny).le
end Stock
namespace Notch
def K4 (x:(fixed ℝ)):(fixed ℝ):=min rawRad (max x (-rawRad))
lemma qOr:Legal K4 :=
 legal_fun λQ _ hx=>Lift.plot_map₂ (λx y:ℝ=>min x y)
  (legal_auto (rawRad:fixed ℝ) Q)
  (Lift.plot_map₂ (λx y:ℝ=>max x y) hx (legal_auto (-(rawRad:fixed ℝ)) Q))
lemma JM (x) : |K4 x| <= (rawRad:(fixed ℝ)):=by
 unfold K4;rw [abs_le]
 have p:0<=(rawRad:fixed ℝ):=by rw [hintCast_hnatCast];exact (Q_pos _).le
 exact ⟨le_min (by linarith) (le_max_right ..),min_le_left ..⟩
lemma KM {x y} (h:x<=y) :
 K4 x<= K4 y/\K4 y - K4 x<=y - x:=by unfold K4;(grind)
def run (x:(fixed ℝ)):(fixed ℝ) :=
 max (hfloor x) ((hfloor x+1:(fixed ℝ))+skips*(x - (hfloor x+1:(fixed ℝ))))
lemma qB1:Legal (λx:fixed ℝ=>(hfloor x:fixed ℝ)) :=
 legal_fun λQ _ hx=>Lift.plot_map (λt:ℤ=>(t:ℝ))
  (Transfer.Prog.plot_read ((_:Unit)×ℝ) (λ _=>ℤ) (λρ => ⌊ρ.2⌋)
   (Transfer.Prog.plot_push Unit (λ _=>ℝ) (legal_auto Transfer.Prog.empty Q) hx))
lemma legal_run:Legal run:=by
 refine legal_fun λQ _ hx => ?_
 have hf:=qB1.map hx
 have hu:=Lift.plot_map₂ (λx y:ℝ=>x+y) hf (legal_auto (1:fixed ℝ) Q)
 exact Lift.plot_map₂ (λx y:ℝ=>max x y) hf
  (Lift.plot_map₂ (λx y:ℝ=>x+y) hu
   (Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto (skips:fixed ℝ) Q)
    (Lift.plot_map₂ (λx y:ℝ=>x-y) hx hu)))
lemma pos (x:(fixed ℝ)):(hfloor x:(fixed ℝ))<=x/\x<(hfloor x:(fixed ℝ))+1:=by
 (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
lemma range (x:(fixed ℝ)):(hfloor x:(fixed ℝ))<=run x/\run x<=x:=by
 unfold run
 refine ⟨le_max_left .., max_le (pos x).1 ?_⟩
 have h:0<=((skips:(fixed ℝ))-1)*((hfloor x+1:(fixed ℝ))-x) :=
  mul_nonneg (sub_nonneg.mpr (qOne _)) (sub_nonneg.mpr (pos x).2.le)
 linarith only [h]
lemma qB2 {x y:fixed ℝ} (h:x<=y) (e:hfloor x≠hfloor y) :
  (hfloor x+1:fixed ℝ)<=hfloor y:=by
 (revert h e;refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ h e)
 change ⌊x⌋ ≠ ⌊y⌋ at e
 change ((⌊x⌋:ℤ):ℝ)+1<=(⌊y⌋:ℤ)
 exact_mod_cast Int.add_one_le_of_lt (lt_of_le_of_ne (Int.floor_mono h) e)
lemma slide {x y:(fixed ℝ)} (h:x<=y) :
   run x<=run y/\run y - run x <= skips*(y-x):=by
 by_cases e:hfloor x=hfloor y
 · unfold run
   rw [e]
   have m:(0:(fixed ℝ)) <= skips*(y-x):=by (nlinarith only [h,trop_hnatCast (QN 509050000)])
   constructor
   · exact max_le_max le_rfl (by linarith only [m])
   rw [sub_le_iff_le_add,add_max]
   exact max_le_max (by linarith only [m]) (by linarith only)
 have g:=qB2 h e
 constructor
 · (linarith only [(pos x).2,(range x).2,(range y).1,g])
 apply le_trans (sub_le_sub_right (range y).2 _)
 have t:(hfloor x+1:(fixed ℝ))+skips*(x - (hfloor x+1:(fixed ℝ)))<=run x :=
   le_max_right ..
 have m:0<=((skips:(fixed ℝ))-1)*(y - (hfloor x+1:(fixed ℝ))) :=
   mul_nonneg (sub_nonneg.mpr (qOne _)) (sub_nonneg.mpr (g.trans (pos y).1))
 linarith only [t,m]
lemma step {x y:(fixed ℝ)} (h:y=x+(skips:(fixed ℝ))⁻¹):run x<=hfloor y:=by
 by_cases e:hfloor x=hfloor y
 · subst y
   rw [← e,run,max_le_iff]
   refine ⟨le_rfl,?_⟩
   have t:=(pos (x+(skips:(fixed ℝ))⁻¹)).2
   rw [← e] at t
   rw [← le_sub_iff_add_le', <- le_div_iff₀' (by (exact (Q_large 509050000).left)),show (hfloor x:(fixed ℝ)) - (hfloor x+1:(fixed ℝ)) = -1 by ring,neg_div,one_div]
   (linarith only [t])
 have t:x<=y:=by rw [h];exact le_add_of_nonneg_right (inv_pos.mpr (Q_pos _)).le
 exact (range x).2.trans ((pos x).2.le.trans (qB2 t e))
lemma pay {x y:(fixed ℝ)} (h:K*y=K*x+(skips:(fixed ℝ))⁻¹) :
  (K4 (hfloor (K*x)) - K4 (run (K*x)))^2 ≤
   K4 (hfloor (K*y)) - K4 (hfloor (K*x)):=by
 obtain ⟨l,b⟩:=KM (range (K*x)).1
 rw [← neg_sq,neg_sub,sq]
 apply le_trans (mul_le_of_le_one_left (sub_nonneg.mpr l) (by (linarith only [(pos (K*x)).2,(range (K*x)).2,b])))
 exact sub_le_sub_right (KM (step h)).1 _
variable (G:Scale) [Deep G]
def soft:Curve G where
 run x:=K4 (run (K*x))
 mono:=by intro x y h;exact (KM (slide (by gcongr;(linarith only [(Q_large 507000000).1]))).1).1
 mod:=λ _ _=>Grow.boundedAbs (zradMod
  ((QS_strictMono.monotone (by decide:507100000<=510000000)).trans Deep.high)) (JM _)
 legal:=legal_fun λQ _ hx=>qOr.map (legal_run.map
  (Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto K Q) hx))
def hard:Curve G where
 run x:=K4 (hfloor (K*x))
 mono:=by
  intro x y h
  have a:K*x<=K*y:=by gcongr;(linarith only [(Q_large 507000000).1])
  have b:(hfloor (K*x):(fixed ℝ))<=hfloor (K*y):=by
   (revert a;refine (ask (ad (ad (ad start (Q 507000000)) x) y) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩ a);exact_mod_cast Int.floor_mono a
  exact (KM b).1
 mod:=λ _ _=>Grow.boundedAbs (zradMod
  ((QS_strictMono.monotone (by decide:507100000<=510000000)).trans Deep.high)) (JM _)
 legal:=legal_fun λQ _ hx=>qOr.map (qB1.map
  (Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto K Q) hx))
open Classical
def pose (s:Bit) (f:Curve G) :=
 if s=plus then f else f.flip
omit [Deep G] in
lemma qPQ:Legal (pose G):=by unfold pose;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto Bit J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto plus J_1)) ‹Plot x_1› (Plot.app (Curve.legal_flip J_1) ‹Plot x_1›)
abbrev wind (s):=pose G s (soft G)
abbrev dial (s):=pose G s (hard G)
lemma legal_dial:Legal (dial G):=by unfold dial;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (qPQ G J) ‹Plot x›) (legal_auto (hard G) J)
lemma zOb (s):(wind G s).flip=wind G (rev s):=by
 rcases signs s with rfl|rfl <;> simp [wind,pose]
 unfold Curve.flip;congr;funext;simp [soft]
lemma gentle:(soft G).Gentle (y4 G) (skips*K):=by
 constructor
 · intro x y h
   have d:=slide (show K*x<=K*y by gcongr;(linarith only [(Q_large 507000000).1]))
   simpa [soft,mul_assoc,mul_sub] using (KM d.1).2.trans d.2
 · have h:=U8 G (by decide:509100000<=510000000)
   exact ((Grow.of_nonneg_le (Q_pos _).le
    (Q_strictMono.monotone (by decide:509050000<=509100000))).trans h).mulOne
      ((Grow.of_nonneg_le (Q_pos _).le
       (Q_strictMono.monotone (by decide:507000000<=509100000))).trans h)
 · unfold soft;dsimp
   apply Grow.boundedAbs _ (JM _)
   rw [hintCast_hnatCast]
   exact (Grow.of_nonneg_le (Q_pos _).le
    (Q_strictMono.monotone (by decide:507100000<=509100000))).trans
      (U8 G (by decide:509100000<=510000000))
lemma zOd (s):(wind G s).Gentle (y4 G) (skips*K):=by
 unfold wind pose;split;exact gentle G;exact (gentle G).flip
lemma Zz (s x) :
  ↑(hfloor (dial G s x))=dial G s x /\ |dial G s x| <= rawRad:=by
 have t (n:(fixed ℤ)):(hfloor (K4 n):(fixed ℝ))=K4 n/\(hfloor (-K4 n):(fixed ℝ)) = -K4 n:=by
  unfold K4
  (refine (ask (ad (ad start (QN 507100000)) n) _).use ?_;rintro ⟨⟨_,cap0⟩,n⟩)
  let x:ℝ:=min (((cap0:ℕ):ℤ):ℝ) (max (n:ℝ) (-(((cap0:ℕ):ℤ):ℝ)))
  change (⌊x⌋:ℝ)=x/\(⌊-x⌋:ℝ) = -x
  unfold x;rw [← Int.cast_neg,← Int.cast_max,← Int.cast_min]
  simp only [← Int.cast_neg,Int.floor_intCast];exact ⟨by simp,by simp⟩
 unfold dial pose
 split
 · exact ⟨(t (hfloor (K*x))).1,JM _⟩
 · rw [Curve.flip_run,abs_neg];exact ⟨(t (hfloor (K*(-x)))).2,JM _⟩
end Notch
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
open FW Housing
variable {p:Stage}
abbrev rF (p:Stage):=ℕ->ℕ-> iM p
namespace Step
variable (f:Step p) (t:rF p)
def amp:Recipe p:=λy c r =>
 f.solo (t (r/f.r.R) (c/f.r.C)) y (c % f.r.C) (r % f.r.R)
set_option maxRecDepth 4096 in
lemma qfd {y:Flash p} (h:y.step≠f) (c r):f.amp t y c r=none :=
 ite_eq_right λe=>h e.1
set_option maxRecDepth 4096 in
private lemma qvk {k w:ℕ} (h:k<w) (i:ℕ):(i*w+k)/w=i :=
 qgX ⟨Nat.le_add_right ..,by simpa⟩
set_option maxRecDepth 4096 in
private lemma qWO {k w:ℕ} (h:k<w) (i:ℕ):(i*w+k) % w=k:=by
 simp [mul_comm i,Nat.mod_eq_of_lt h]
set_option maxRecDepth 4096 in
lemma qfe (y) (i j) {c r:ℕ} (hc:c<f.r.C) (hr:r<f.r.R) :
  f.amp t y (j*f.r.C+c) (i*f.r.R+r)=f.solo (t i j) y c r:=by
 rw [amp,qvk hc,qvk hr,qWO hc,qWO hr]
set_option maxRecDepth 4096 in
lemma plugX₁:qa2 f.s f.a 0 f.r.C :=
 ⟨_,_,f.source,(zero_add _).trans_le f.r.C_fit⟩
set_option maxRecDepth 4096 in
lemma plugX₂ (j:Fin f.r.cols):qa2 f.s f.a (j.val*f.r.C) f.r.C :=
 ⟨_,_,f.source,(qgU _ j).trans f.r.good_fit⟩
set_option maxRecDepth 4096 in
lemma plugZ₁:qa2 f.t f.a 0 f.r.R :=
 ⟨_,_,f.target,(zero_add _).trans_le f.r.R_fit⟩
set_option maxRecDepth 4096 in
lemma plugZ₂ (i:Fin p.rows):qa2 f.t f.a (i.val*f.r.R) f.r.R :=
 ⟨_,_,f.target,(qgU _ i).trans f.r.rows_fit⟩
def XC (j):=qAm f.plugX₁ (f.plugX₂ j)
def CK (i):=qAm f.plugZ₁ (f.plugZ₂ i)
set_option maxRecDepth 4096 in
lemma zhe (j):(f.XC j).src=Seat f.input:=zqA f ..
set_option maxRecDepth 4096 in
lemma zhh (i):(f.CK i).src=Seat f.output:=zqA f ..
set_option maxRecDepth 4096 in
lemma zhf (i j) (x) (h:(f.XC i).dst x) (g:(f.XC j).dst x):i=j :=
 Fin.ext ((qgX h.2).symm.trans (qgX g.2))
set_option maxRecDepth 4096 in
lemma zhd (i) (x) (h:(f.XC i).dst x):Seat f.head x:=by
 have b:=h.2
 refine ⟨h.1.1,h.1.2,(show f.a.read x.tape < i.val*f.r.C+f.r.C from ?_).trans_le
  (qgU _ i)⟩
 exact (Nat.sub_lt_iff_lt_add' b.1).mp b.2
set_option maxRecDepth 4096 in
lemma qG1:stake f.head=f.r.cols*stake f.input:=by
 rw [head,input,f.clip_stake f.source f.r.good_fit,f.clip_stake f.source f.r.C_fit,
  Rise.good,Nat.cast_mul];ring
open Band Recipe
set_option maxRecDepth 4096 in
private lemma qgT (i:Fin p.rows) (j:Fin f.r.cols) (x z:Slot p)
    (hx:ribbon f.s f.a 0 f.r.C x) (hz:ribbon f.t f.a 0 f.r.R z)
    (y:Label p) :
    (f.amp t).table f
      (go f.a 0 (i.val*f.r.R) z)
      (go f.a 0 (j.val*f.r.C) x) y =
    (f.solo (t i j)).table f z x y:=by
  cases y with
  | inl=>rfl
  | inr y =>
    have gx:=goes (f.plugX₂ j) hx
    have gz:=goes (f.plugZ₂ i) hz
    have char (x z):Path f x y z↔y.Valid f/\qcx y.1 f.s x/\qcx y.1 f.t z ∧
        f.a.wipe x.tape=f.a.wipe z.tape:=by
      constructor
      · rintro ⟨_,_,_,_⟩;exact ⟨‹_›,‹_›,‹_›,‹_›⟩
      · rintro ⟨_,_,_,_⟩;constructor <;> assumption
    have eq:Path f (go f.a 0 (j.val*f.r.C) x) y (go f.a 0 (i.val*f.r.R) z)↔Path f x y z:=by
      rw [char,char,gx.1,gz.1]
      simp [go]
    simp only [inr,eq,jump,gx.2,gz.2,key,Nat.sub_zero,
      f.qfe t y _ _ (band_zero.mp hx.2) (band_zero.mp hz.2)]
    simp [go]
set_option maxRecDepth 4096 in
lemma qjf (i j) :
  p.stock.post (f.CK i).rev.op
   (p.stock.pre ((f.amp t).table f) (f.XC j).op) =
  (f.solo (t i j)).table f:=by
 funext z x y
 rw [Switch.post,Switch.pre]
 have support (ne:(f.solo (t i j)).table f z x y≠0) :
   (f.XC j).src x/\(f.CK i).rev.dst z:=by
  change _/\(f.CK i).src z
  rw [zhe,zhh]
  rw [←Recipe.full (f.solo (t i j))] at ne
  exact (f.Qo _ _ ne).1
 split_ifs with hz hx
 · exact f.qgT t i j x z hx hz y
 · exact (not_ne_iff.mp (λne=>hx (support ne).1)).symm
 · exact (not_ne_iff.mp (λne=>hz (support ne).2)).symm
end Step
abbrev Ms (p:Stage):=Step p-> rF p
def qYe (t:Ms p):Recipe p :=
 λy=>y.step.amp (t y.step) y
set_option maxRecDepth 4096 in
lemma zzM (t:Ms p) (f:Step p) :
  (qYe t).slice f=f.amp (t f):=by
 funext y i j
 rw [Recipe.slice,Recipe.filter]
 split
 · subst f;rfl
 · exact (f.qfd _ ‹_› i j).symm
open Rise
namespace Step
variable (f:Step p)
variable (σ:Design p) (b:Batch p)
set_option maxRecDepth 4096 in
private lemma Dq (j):f.s.total j<=1 :=
 (f.s.totalHi j).trans ((div_le_one (pow_pos p.zPos _)).mpr (one_le_pow₀ p.z1))
set_option maxRecDepth 4096 in
lemma qht (l j i) : |f.qhs σ l j i - f.s.level l| <= 1:=by
 rw [qhs,add_sub_cancel_left]
 have cx : |f.r.cx σ j.1.1 j.2 i| <= 1/2:=(le_add_of_nonneg_right (half_pos f.r.side_pos).le).trans
  (f.r.cx_bound ..)
 rw [abs_mul,abs_of_pos (f.s.totalPos l)]
 exact (mul_le_of_le_one_left (abs_nonneg _) (f.Dq l)).trans (cx.trans (by norm_num))
set_option maxRecDepth 4096 in
lemma zBT (l u i) : |f.sparkCenter l u i - f.r.t*f.s.level l| <= 1 :=
 by
  have h:=(le_add_of_nonneg_right (half_pos (f.sparkPos l)).le).trans (f.spark_bound l u i)
  have r:f.bite l<=1:=by linarith only [f.total_bite l,f.Dq l,f.t.totalPos l]
  have q:=mul_le_mul_of_nonneg_right (sub_le_self 1 p.cut_pos.le) (show 0<=f.bite l by rw [f.bite_eq];exact (mul_pos f.r.u_pos (f.s.totalPos l)).le)
  exact h.trans (by linarith only [r,q])
lemma qZh (l):Continuous (f.qZg l):=by unfold qZg;fun_prop
lemma qZj (l):Continuous (f.qZi l):=by unfold qZi;fun_prop
lemma qZl (l):Continuous (f.qZk l):=by unfold qZk;fun_prop
set_option maxRecDepth 4096 in
lemma valid:(f.lamp σ b).Valid (f.beam σ b) where
 z_lo:=f.s.level_ge _
 z_hi:=(f.s.levelHi b.1.1).trans (p.zM (by decide))
 t_lo:=by
  have a:=p.sA (by decide:1<=10000) (by decide:0<1)
  rw [pow_one,pow_one] at a
  exact a.trans ((one_div_le_one_div_of_le (mul_pos (by norm_num) p.d_posR) (by linarith only [p.A_d,p.d_posR])).trans f.r.t_rule.1)
 t_hi:=f.r.t1.trans (by norm_num)
 tag_bdd:=f.s.paint_bound
 shift_bdd i:=by
  change |f.i.stripe i| <= _
  unfold Hue.stripe;split <;> norm_num <;> linarith only [p.d1000]
 shift_step:=by change |f.i.stripe f.i.tag| = 1;simp
 shift_zero:=f.i.stripe_zero
 w_lo _:=(p.invM (by decide:100+2<=100000)).trans (p.invMul (f.s.totalLo b.1.1) f.r.sideZ)
 w_hi _:=by
  have hr:f.r.row<=1:=(div_le_one p.K_pos).mpr (f.r.zone_le.trans (p.A1.trans p.AK))
  have ss:f.r.side<=1:=by linarith only [hr,f.r.row_split,f.r.span_pos]
  exact (mul_le_of_le_one_right (f.s.totalPos b.1.1).le ss).trans (f.Dq _)
 c_near:=f.qht σ _
 b_near:=f.zBT _
 cols u:=by
  change _<=_*(Nat.card (Fin f.r.C):ℝ)
  rw [Nat.card_fin]
  exact f.zHX σ b u
 rows:=by
  change (1 - p.e.s^2)*(Nat.card (Fin f.r.C):ℝ)*(1+f.r.t)^8<=Nat.card (Fin f.r.R)
  rw [Nat.card_fin,Nat.card_fin,mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (sub_le_self _ (sq_nonneg _))).trans f.r.palette_le
 room:=f.room σ b
 inside_x:=by intros;exact λ _ h=>f.zH3 h
 inside_z:=by intros;exact λ _ h=>f.zH2 h
 inside_y:=by rintro r i u y ⟨d,rfl⟩;exact ⟨_,rfl⟩
 full _ hx:=f.zNE hx
 interchange_x:=λ _ _ _ _ _ _ h g=>f.interchange_x h g
 interchange_y:=λ _ _ _ _ _ _ _ h g=>f.interchange_y h g
 interchange_z:=λ _ _ _ _ _ _ h g=>f.interchange_z h g
 match_edge:=λ _ _ _ _ _ _ h g=>f.qVn h g
 cover_x:=f.cover_x σ b
 cover_y:=f.cover_y σ b
 cover_z:=f.cover_z σ b
 fx_cont:=by intro j;exact ((f.r.xScore_cont σ j.1.1 j.2).comp (f.qZh b.1.1)).neg
 fy_cont:=by intro j;exact ((f.r.yScore_cont j).comp (f.qZj b.1.1))
 fz_cont:=by intro j;exact ((f.r.zScore_cont σ j.1.1 j.2).comp (f.qZl b.1.1)).neg
 score_eq:=f.score_add σ b
 select:=λh=>f.select h
def Gj:Parade p where
  X:=f.testX σ
  Z:=f.testZ σ
  balanced:=f.balanced σ
  star:=Piece.union (f.beam σ)
  packed:=Piece.Packed.union (λb=>Piece.packed (f.beam_good σ b) _ (f.valid σ b))
    (f.beam_split σ)
  xs x:=by
    constructor
    · intro h
      obtain ⟨_,o,w⟩:=Set.mem_iUnion.mp h
      exact ⟨o.false,w⟩
    · rintro ⟨e,w⟩
      rcases x with _ | ⟨k,x⟩
      · contradiction
      exact Set.mem_iUnion.mpr ⟨k,rfl,w⟩
  zs _ h:=by
    obtain ⟨_,o,w⟩:=Set.mem_iUnion.mp h
    exact ⟨o.false,w⟩
  dark y h:=by
    obtain ⟨_,v,e⟩:=Set.mem_iUnion.mp h
    cases e
end Step
namespace Step
variable (f:Step p)
variable (σ:Design p)
def bare:=(f.solo 0).table f
set_option maxRecDepth 4096 in
private lemma zdR {b x v z} (h:f.Passes σ b x v z):f.bare z x v=1:=by
 obtain ⟨u,rfl,i,j⟩:=h.address
 let y:Flash p:=(b,⟨f,u⟩)
 have a:=f.across h.left.2 h.right.2 h.shared
 have w:Recipe.Path f x y z :=
  ⟨rfl,⟨h.left.1,h.left.2.1.1⟩,⟨h.right.1,h.right.2.1.1⟩,a.1⟩
 have jump:(f.solo 0).jump f x y z=some 0 :=
  ite_eq_left (show y.step=f/\f.a.read x.tape=y.col/\f.a.read z.tape=y.row from ⟨rfl,i,j⟩)
 change (f.solo 0).table f z x (.inr y)=1
 rw [w.table,jump,show x.ph=z.ph from a.2]
 simp
set_option maxRecDepth 4096 in
private lemma qhk {z x:Slot p} {v} (hx:Seat (f.testX σ) x)
  (hz:Seat (f.testZ σ) z) (ne:f.bare z x v≠0) :
  ∃ b,f.Passes σ b x v z:=by
 obtain ⟨y,rfl,k,a,jump,phase⟩:=Recipe.edge ne
 unfold Recipe.jump solo at jump
 split at jump <;> try contradiction
 rename_i h
 obtain ⟨e,i,j⟩:=h
 have:a=0:=(Option.some.inj jump).symm
 subst a f
 rw [spin_zero] at phase
 exact ⟨_,⟨k.src.1,hx.2⟩,⟨k.dst.1,hz.2⟩,
  (y.step.strand_eq k.src.2 k.dst.2).mpr ⟨k.wipe,phase.symm⟩,
  y.pitch,rfl,i,j⟩
set_option maxRecDepth 4096 in
lemma zHb :
   ∃ g Q,Ready p.e p.stock p.L⁻¹ g ∧
     onGate Q f.bare (Seat (f.testX σ))=p.stock.pre g (diag (Seat (f.testX σ))):=by
 refine ⟨_,Seat (f.testZ σ),(f.Gj σ).ready,?_⟩
 funext z x v
 rw [onGate_eval,diag.pre]
 by_cases hx:Seat (f.testX σ) x
 · rw [ite_eq_left hx,(f.Gj σ).seat_table hx,Piece.table]
   by_cases h:(f.Gj σ).star.edge x v z
   · rw [ite_eq_left h]
     obtain ⟨b,pas⟩:∃ b,f.Passes σ b x v z:=h
     rw [ite_eq_left (And.intro hx (show Seat (f.testZ σ) z from
      ⟨pas.right.1.false,pas.right.2⟩))]
     exact f.zdR σ pas
   rw [ite_eq_right h]
   split
   · rename_i hz
     by_contra e
     exact h (f.qhk σ hx hz.2 e)
   rfl
 simp [hx]
def ok:Mask p :=
 λx=>f.r.Good f.suite (f.pass x.tape) (x.loc 1)
def theta (d:Fin p.tests):Mask p :=
 λx=>f.r.keepX (f.suite d) (f.pass x.tape) (x.loc 1)
def scan (d:Fin p.tests) (m:ℕ) (x:Node p) :=
 f.r.scan (f.suite d) m (f.pass x.tape) (x.loc 1)
set_option maxRecDepth 4096 in
lemma qCl (d) :
  focus (Seat f.input) (f.theta d)=Seat (f.testX (f.suite d)):=by
 funext x;exact propext and_assoc
set_option maxRecDepth 4096 in
lemma qCj :
  focus (Seat f.input) (λx=>¬ f.ok x)=Seat (f.lost f.suite):=by
 funext x;exact propext and_assoc
set_option maxRecDepth 4096 in
lemma coverage (x) (h:f.ok x) :
  f.r.beta<=(Nat.card {d // f.theta d x}:ℝ)/Nat.card (Fin p.tests):=by
 have g:f.r.beta<=freq (λd=>f.theta d x):=h.2.2
 rw [freq,Fintype.expect_eq_sum_div_card,sum_yn_card] at g
 rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
set_option maxRecDepth 4096 in
lemma start (d x y):f.scan d 0 x=f.scan d 0 y:=f.r.scan_start ..
set_option maxRecDepth 4096 in
lemma next (d) (i:Fin p.e.d) {x y} (hx:f.ok x) (hy:f.ok y)
 (e:f.scan d i x=f.scan d i y)
 (h : |f.zh0 x i - f.zh0 y i| <= p.precision⁻¹) :
 f.scan d (i.val+1) x=f.scan d (i.val+1) y:=f.r.scan_next hx hy e h
set_option maxRecDepth 4096 in
lemma final {d x}:f.theta d x↔f.scan d p.e.d x≠none:=f.r.scan_final
end Step
end OAI.NumberTheory.EllipticRank.Geo
namespace RationalRank
section
abbrev Input:=ℚ×ℚ×ℚ×ℚ×ℚ
def W (a:Input):WeierstrassCurve ℚ :=
 ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
abbrev Code:=List ℚ×List ℚ×List ℚ×List ℚ×List ℚ×List ℚ
def encode (a:Input):Code :=
 ([0,1], [a.1], [a.2.1], [a.2.2.1], [a.2.2.2.1], [a.2.2.2.2])
lemma qxo:Computable encode:=by
 have one:Computable (λq:ℚ=>[q]) :=
  Computable.list_cons.comp Computable.id (Computable.const [])
 have tail:=(Computable.snd:Computable (@Prod.snd ℚ (ℚ×ℚ×ℚ×ℚ)))
 have tail':=Computable.snd.comp tail
 have last:=Computable.snd.comp tail'
 exact (Computable.const ([0,1]:List ℚ)).pair
  ((one.comp Computable.fst).pair
   ((one.comp (Computable.fst.comp tail)).pair
    ((one.comp (Computable.fst.comp tail')).pair
     ((one.comp (Computable.fst.comp last)).pair (one.comp (Computable.snd.comp last))))))
def value (a:Input):ℕ :=
 if (W a).Δ=0 then 0 else Module.finrank ℤ (W a).toAffine.Point
lemma zLK (a:Input) [h:(W a).IsElliptic] :
  value a=Module.finrank ℤ (W a).toAffine.Point :=
 ite_eq_right (W a).isUnit_Δ.ne_zero
def singular (a:Input):=decide ((W a).Δ=0)
def guarded (F:Code →. ℕ) (a:Input):Part ℕ :=
 bif singular a then Part.some 0 else F (encode a)
lemma qGi (test:Computable singular) {F:Code →. ℕ} (hF:Partrec F) :
  Partrec (guarded F) :=
 Partrec.cond test (Computable.const 0).partrec (hF.comp qxo)
lemma qGh {F:Code →. ℕ} (a:Input)
   (h:∀ [_hE:(W a).IsElliptic],Module.finrank ℤ (W a).toAffine.Point∈F (encode a)) :
   value a∈guarded F a:=by
 by_cases hΔ:(W a).Δ=0
 · simp [guarded,singular,value,hΔ]
 · have he:(W a).IsElliptic:=(W a).isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
   simpa [guarded,singular,value,hΔ] using @h he
end
def Original:Prop:=by
 classical
 exact let W:=λa:ℚ×ℚ×ℚ×ℚ×ℚ=>(⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩:WeierstrassCurve ℚ); ∃ r:(ℚ×ℚ×ℚ×ℚ×ℚ)->ℕ,Computable r /\ ∀ a, ∀ [h:(W a).IsElliptic],r a=Module.finrank ℤ (W a).toAffine.Point
lemma of_computable (h:Computable value):Original:=by
 exact ⟨value,h,λa hE => @zLK a hE⟩
open FieldSysCommon
section
lemma qFb :
   minpoly ℚ (0:ℚ)=pol [0,1]/\Algebra.adjoin ℚ ({(0:ℚ)}:Set ℚ) = ⊤ := by
 constructor
 · simp [pol_cons,minpoly.zero,show pol []=0 by rfl]
 · exact eq_top_iff.mpr λq _ =>
    (Algebra.adjoin ℚ ({(0:ℚ)}:Set ℚ)).algebraMap_mem q
lemma qpO (x:ℚ):val (0:ℚ) [x]=x:=by
 simp [val_cons]
private lemma add {f g:Input->ℚ} (hf:Computable f) (hg:Computable g) :
 Computable (λx=>f x+g x):=qadd.comp hf hg
private lemma mul {f g:Input->ℚ} (hf:Computable f) (hg:Computable g) :
 Computable (λx=>f x*g x):=qmul.comp hf hg
private lemma neg {f:Input->ℚ} (hf:Computable f) :
  Computable (λx => - f x):=by
 simpa only [neg_one_mul] using mul (Computable.const (-1:ℚ)) hf
private lemma sub {f g:Input->ℚ} (hf:Computable f) (hg:Computable g) :
  Computable (λx=>f x - g x):=by
 simpa only [sub_eq_add_neg] using add hf (neg hg)
private lemma power {f:Input->ℚ} (hf:Computable f) (n:ℕ) :
    Computable (λx=>f x^n):=by
  induction n with
  | zero=>simpa only [pow_zero] using (Computable.const (α:=Input) (1:ℚ))
  | succ n ih=>simpa only [pow_succ] using mul ih hf
lemma qu2:Computable (λa=>(W a).Δ):=by
 have x:Computable (λa:Input=>a.1):=Computable.fst
 have t:=(Computable.snd:Computable (@Prod.snd ℚ (ℚ×ℚ×ℚ×ℚ)))
 have y:=Computable.fst.comp t
 have z:=Computable.fst.comp (Computable.snd.comp t)
 have tail:=Computable.snd.comp (Computable.snd.comp t)
 have u:=Computable.fst.comp tail
 have v:=Computable.snd.comp tail
 have b:Computable (λa=>(W a).b₂):=add (power x 2) (mul (.const 4) y)
 have c:Computable (λa=>(W a).b₄):=add (mul (.const 2) u) (mul x z)
 have d:Computable (λa=>(W a).b₆):=add (power z 2) (mul (.const 4) v)
 have e:Computable (λa=>(W a).b₈) :=
  sub (add (sub (add (mul (power x 2) v) (mul (mul (.const 4) y) v))
   (mul (mul x z) u)) (mul y (power z 2))) (power u 2)
 exact add (sub (sub (mul (neg (power b 2)) e) (mul (.const 8) (power c 3)))
  (mul (.const 27) (power d 2))) (mul (mul (mul (.const 9) b) c) d)
lemma zzn:Computable singular :=
 Primrec.eq.decide.to_comp.comp qu2 (Computable.const 0)
end
end RationalRank
namespace RationalRank
section
abbrev MY (E:WeierstrassCurve ℚ):=PRank.HasPrimary ℚ E
lemma rank_eq (E:WeierstrassCurve ℚ) :
  PRank.rk E=Module.finrank ℤ E.toAffine.Point:=by
 let R (d:DecidableEq ℚ):ℕ :=
  letI:DecidableEq ℚ:=d
  Module.finrank ℤ E.toAffine.Point
 exact congrArg R (Subsingleton.elim (Classical.typeDecidableEq ℚ) (inferInstance:DecidableEq ℚ))
lemma specialize :
  ∃ F:Code →. ℕ,Partrec F /\ ∀ a:Input, ∀ [_h:(W a).IsElliptic],
   MY (W a)->Module.finrank ℤ (W a).toAffine.Point∈F (encode a):=by
 have zjG:PRank.Target:=Conjectures.CenterManuscripts.qa1
 obtain ⟨F,hF,H⟩:=zjG
 refine ⟨F,hF,?_⟩
 intro a he hp
 have h := @H ℚ _ _ 0 [0,1] qFb [a.1] [a.2.1] [a.2.2.1] [a.2.2.2.1] [a.2.2.2.2]
 have eq:PRank.elliptic (0:ℚ) [a.1] [a.2.1] [a.2.2.1] [a.2.2.2.1] [a.2.2.2.2] =
   W a:=by simp only [PRank.elliptic,qpO,W]
 rw [eq] at h
 obtain ⟨k,hk,hkr⟩ := @h he hp
 rw [← rank_eq, <- hkr]
 exact hk
lemma zdD :
  ∃ f:Input →. ℕ,Partrec f /\ ∀ a:Input,
   ((W a).IsElliptic-> MY (W a))->value a∈f a:=by
 obtain ⟨F,hF,hs⟩:=specialize
 refine ⟨guarded F,qGi zzn hF, ?_⟩
 intro a h
 apply qGh
 intro he
 exact @hs a he (h he)
lemma qpL
  (hp:∀ E:WeierstrassCurve ℚ,E.IsElliptic-> MY E) :
  Computable value:=by
 obtain ⟨f,hf,h⟩:=zdD
 exact hf.of_eq_tot (λa=>h a (hp (W a)))
end
end RationalRank
section
section
namespace RankSha
open Conjectures.Bsd.ShaSeedMainMega
open Conjectures.Bsd.ShaSeedMainMega.Galois
open WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped Classical
variable (E:WeierstrassCurve ℚ)
abbrev G:=Gal(AlgebraicClosure ℚ/ℚ)
abbrev B:=(E.toAffine.baseChange (AlgebraicClosure ℚ)).Point
def lc (z:G->B E) (V:Type) [Field V] [Algebra ℚ V]:Prop :=
 ∀ i:AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V,
  ∃ P:(E.toAffine.baseChange (AlgebraicClosure V)).Point,
   ∀ (τ:Gal(AlgebraicClosure V/V)) (σ:G),(∀ x,τ (i x)=i (σ x)) →
    Point.map (W':=E.toAffine) i (z σ) =
     Point.map (W':=E.toAffine) τ.toAlgHom P - P
def Z (z:G->B E):Prop :=
 IsLocallyConstant z/\(∀ σ τ,z (σ*τ)=z σ+act E σ (z τ)) ∧
  (∀ v:InfinitePlace ℚ,lc E z v.Completion) ∧
  ∀ v:HeightOneSpectrum (𝓞 ℚ),lc E z (v.adicCompletion ℚ)
abbrev Rep (p:ℕ):={z:G->B E // Z E z ∧
 ∃ j:ℕ, ∃ P:B E, ∀ σ,(p^j)•z σ=act E σ P - P}
def Rel {p:ℕ} (z w:Rep E p):Prop :=
 ∃ T:B E, ∀ σ,z.val σ - w.val σ=act E σ T - T
def X (p:ℕ):=Quot (@Rel E p)
def crossed {p:ℕ} (z:Rep E p):cocycles E ℚ Qbar :=
 ⟨z.val,z.property.1.1,z.property.1.2.1⟩
section Local
variable {V M:Type} [Field V] [Algebra ℚ V] [Field M] [CharZero M]
def back (b:V ≃+* M) (τ:Gal(AlgebraicClosure M/M)):Gal(AlgebraicClosure V/V) :=
 let j:=IsAlgClosure.equivOfEquiv (AlgebraicClosure V) (AlgebraicClosure M) b
 { __:=j.trans (τ.toRingEquiv.trans j.symm)
   commutes':=λx=>by
    change j.symm (τ (j (algebraMap V _ x)))=_
    have hx:j (algebraMap V _ x)=algebraMap M _ (b x) :=
     IsAlgClosure.equivOfEquiv_algebraMap _ _ b x
    rw [hx,τ.commutes, <- hx,j.symm_apply_apply] }
set_option maxHeartbeats 1600000 in
lemma zqg {p:ℕ} (z:Rep E p) (b:V ≃+* M)
    (hz:lc E z.val V) :
    res E M (embedding M) (QuotientAddGroup.mk (crossed E z))=0:=by
  let j:=IsAlgClosure.equivOfEquiv (AlgebraicClosure V) (AlgebraicClosure M) b
  let i:AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V :=
    j.symm.toRatAlgEquiv.toAlgHom.comp (embedding M)
  let J:=Point.map (W':=E.toAffine) j.toRatAlgEquiv.toAlgHom
  obtain ⟨P,hP⟩:=hz i
  change (QuotientAddGroup.mk (resZ E M (embedding M) (crossed E z)):LocalH1 E M)=0
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨J P, ?_⟩
  apply Subtype.ext
  funext τ
  let σ:=resG M (embedding M) τ
  have square (x:AlgebraicClosure ℚ):back b τ (i x)=i (σ x):=by
    change j.symm (τ (j (j.symm (embedding M x))))=j.symm (embedding M (σ x))
    rw [j.apply_symm_apply]
    exact congrArg j.symm (resG_spec M (embedding M) τ x).symm
  have h₁ (Q:B E):J (Point.map (W':=E.toAffine) i Q)=incl E (embedding M) Q:=by
    cases Q with
    | zero=>rfl
    | some x y h=>exact (Point.some.injEq ..).mpr ⟨j.apply_symm_apply _,j.apply_symm_apply _⟩
  have h₂ (Q:(E.toAffine.baseChange (AlgebraicClosure V)).Point):J (Point.map (W':=E.toAffine) (back b τ).toAlgHom Q)=act E τ (J Q):=by
    cases Q with
    | zero=>rfl
    | some x y h=>exact (Point.some.injEq ..).mpr ⟨j.apply_symm_apply _,j.apply_symm_apply _⟩
  have hh:=congrArg J (hP (back b τ) σ square)
  change J (Point.map (W':=E.toAffine) i (z.val σ))=J (Point.map (W':=E.toAffine) (back b τ).toAlgHom P - P) at hh
  rw [h₁,map_sub,h₂] at hh
  exact hh.symm
end Local
set_option maxHeartbeats 1600000 in
def oq {p:ℕ} (z:Rep E p):Sha E:=by
 refine ⟨QuotientAddGroup.mk (crossed E z),AddMonoidHom.mem_ker.mpr ?_⟩
 apply Prod.ext
 · let v:InfinitePlace ℚ:=default
   exact zqg E z
    (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v))
    (z.property.1.2.2.1 v)
 · funext q
   let v:=(Rat.HeightOneSpectrum.primesEquiv (R:=𝓞 ℚ)).symm q
   let:Fact q.val.Prime:=⟨q.property⟩
   exact zqg E z
    (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm.toAlgEquiv.toRingEquiv
    (z.property.1.2.2.2 v)
set_option maxHeartbeats 1600000 in
lemma eq_iff {p:ℕ} (z w:Rep E p) :
   oq E z= oq E w↔Rel E z w:=by
 rw [Subtype.ext_iff]
 change (QuotientAddGroup.mk (crossed E z):H1 E ℚ Qbar) =
   QuotientAddGroup.mk (crossed E w)↔_
 rw [QuotientAddGroup.eq_iff_sub_mem]
 constructor
 · rintro ⟨T,hT⟩
   exact ⟨T,λσ=>congrArg (λa:cocycles E ℚ Qbar=>a.val σ) hT.symm⟩
 · rintro ⟨T,hT⟩
   exact ⟨T,Subtype.ext (funext λσ=>(hT σ).symm)⟩
set_option maxHeartbeats 1600000 in
def qKa (p:ℕ):X E p ↪ Sha E where
  toFun:=Quot.lift (oq E) λz w=>(eq_iff E z w).2
  inj':=by
    intro x y
    induction x using Quot.inductionOn with
    | _ z =>
      induction y using Quot.inductionOn with
      | _ w=>exact λh=>Quot.sound ((eq_iff E z w).1 h)
lemma qAP (p:ℕ) (h:Finite (Sha E)):Finite (X E p) :=
 Finite.of_injective (qKa E p) (qKa E p).injective
lemma qAQ (main:MainStatement) [h:E.IsElliptic] :
  ∃ p:ℕ,Nat.Prime p/\Finite (X E p) :=
 ⟨2,Nat.prime_two,qAP E 2 (main E h)⟩
end RankSha
end
lemma RationalRank.rank_from_sha
  (H:Conjectures.Bsd.ShaSeedMainMega.MainStatement) :
  Computable RationalRank.value :=
 RationalRank.qpL λE he => @RankSha.qAQ E H he
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.FQ.Plant
open Gems OAI.NumberTheory.RankCircuits NSA Growth HX Classical
variable {z:Input} (P:Plant z) (p:z.P)
 {I:Type} (τ:(Arr z.loc (fixed I)))
def Admits [Fintype I]:Prop :=
 Transfer.Prog.readProp ((ρ:(ρ:(_:PUnit.{1})×Frame)×((ρ.2).K.V->I))×((ρ.1).2).Label) (λρ=>∀ (i:I),(∑ v∈(((ρ.1).1).2).group (ρ.2) with ((ρ.1).2) v=i,(((ρ.1).1).2).K.wt v)*Nat.cast (Fintype.card I)=1) (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Frame)×((ρ.2).K.V->I)) (λρ=>((ρ.1).2).Label) (Input.P z) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>(ρ.2).K.V->I) (Arr (Input.loc z) (fixed I)) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2)) τ) p)
structure Fits [Fintype I] (c:Palette P.H I):Prop where
 dim {a} (U:P.C.Zone a) (i:I) :
  (c.pick {i} (P.red p U)).dim*Fintype.card I=(P.red p U).dim
 veil (s:Set I) {a} {x:z.Ore a} {r:z.Voices a}
  (h:z.Clear x r) (m:IPred z.loc)
  (e:(Transfer.Prog.readProp ((ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×(ρ.2).Label)×(((ρ.1).2).K.V->Prop))×((((ρ.1).1).2).K.V->I)) (λρ=>∀ v∈((((ρ.1).1).1).2).group (((ρ.1).1).2),((ρ.1).2) v↔(ρ.2) v∉s) (Transfer.Prog.push ((ρ:(ρ:(_:PUnit.{1})×Frame)×(ρ.2).Label)×(((ρ.1).2).K.V->Prop)) (λρ=>(((ρ.1).1).2).K.V->I) (Arr (Input.loc z) (fixed I)) (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Frame)×(ρ.2).Label) (λρ=>((ρ.1).2).K.V->Prop) (IPred (Input.loc z)) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>(ρ.2).Label) (Input.P z) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2)) p) m) τ))) :
  c.pick s (P.red p (P.ingot x))=P.mute p x (z.blind r m)
def B7:Prop :=
 ∀ p∈z.marks, ∀ {I:Type} [Fintype I] (τ:(Arr z.loc (fixed I))),
  Admits p τ -> ∃ c,P.Fits p τ c
end OAI.NumberTheory.EllipticRank.FQ.Plant
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21 OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.ShelfModel
lemma Ae {Γ:Type} {C:Context Γ} {I:Obj} {a:Γ->Type}
  {P:IPred I} {q:∀ t,a t->Prop} {x:I} {f:∀ t,a t}
  (h:Val C I a) (hp:Val C P (a:=λt=>a t->Prop) q) (hx:Val C x f) :
  Rel C (x∈P) (λt=>q t (f t)) :=
 ⟨λg=>rep_truth (rep_ieval (h.get g) (rep_std _ Prop) (hp.get g) (hx.get g))⟩
lemma qFi {Γ:Type} {C:Context Γ} {p:Prop} {q:Γ->Prop}
  (h:Rel C p q) (a:p):pred C q :=
 (Claim.use (C:=C) ⟨_,impV h (propV selfModelFast)⟩ (λ _ v=>v)) a
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
universe u
abbrev ZT {Γ:Type u} (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | apply backV | (intro;apply laterV)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift NSA.Tiny
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev V6 (p:(fixed Stage)):Type:=(obj (ad start p) (λρ=>Mask ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev M8 (p:(fixed Stage)):Type:=(obj (ad start p) (λρ=>Basket ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qMt (x:G.R):∃ n:(fixed ℕ),G.Mod n/\x<=G.res n:=by
 obtain ⟨n,ha,hb⟩:∃ n:(fixed ℕ),x.val<=n/\(n:(fixed ℝ)) <= |x.val| + 1:=by
  obtain ⟨j,y,h⟩:=exists_rep_hy x.val
  have hab:Rep j |x.val| (λi => |y i|):=by
   rw [internal_abs]
   exact Lift.rep_map (λz:ℝ => |z|) h
  apply (zw (j:=j) (q:=λi (m:ℕ)=>y i <= m/\(m:ℝ) <= |y i| + 1)
   (zs ℕ) (λ _ r _ e =>
    za (ple (h.reidx r) (phnat (α:=ℝ) e))
     (ple (phnat (α:=ℝ) e) (pa (hab.reidx r) (po r.stage))))).mpr
  exact Filter.Eventually.of_forall (λi =>
   ⟨_,(le_abs_self _).trans (Nat.le_ceil _),(Nat.ceil_lt_add_one (abs_nonneg _)).le⟩)
 have hn:G.Mod n:=Scale.Mod.of_between (x.mod.abs.add G.mod_one) (trop_hnatCast n) hb
 exact ⟨n,hn,by rw [← Scale.res_val x,Scale.res_le_iff x.mod hn];exact AlmostLE.of_le ha⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qjR (f:(fixed ℕ)->G.R) (hf:Legal f) (bd:∀ i, |f i| <= 1)
  (c:G.R) (step:∀ i,f (i+1) - f i=c):c=0:=by
 by_contra ne
 obtain ⟨n,hn,ge⟩:=qMt (3/|c|)
 have:=Scale.small_hFin hn
 have e:=hf.sum_step n
 simp_rw [step] at e
 rw [Scale.sum_const,hcard_hFin] at e
 have:3 <= |f n - f 0| := by
  rw [←e,abs_mul]
  exact (div_le_iff₀ (abs_pos.mpr ne)).mp (ge.trans (le_abs_self _))
 linarith [abs_sub (f n) (f 0),bd 0,bd n]
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def TK (M:V6 p):=a.view (by refine (im (ad (ad start p) M) _).pick ?_;exact (λρ=>Seat ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def Q7 (s:M8 p):=(a.view (by refine (im (ad (ad start p) s) _).pick ?_;exact (λρ=>Basket.roof ρ.2))).dim
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma zMH {P Q:Window p}
  (h:(pred (ad (ad (ad start p) P) Q) (λ(ρ:(ρ:(ρ:(_:Unit)×Stage)×Scope ρ.2)×Scope ρ.1.2)=>∀ (z x:Slot ρ.1.1.2),Slot.node x=Slot.node z->Slot.house x≠Slot.house z->ρ.1.2 x->ρ.2 z))) :
  (a.view P).dim<=(a.view Q).dim:=by
 have ready:(a.play (by refine (im (ad start p) _).pick ?_;exact (λρ=>Stage.walk ρ.2))).ker = ⊥ := a.ready _ (by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact p.walk_ready)
 rw [← Hom.dim_inf_ker_add_image (a.play (by refine (im (ad start p) _).pick ?_;exact (λρ=>Stage.walk ρ.2))),ready,inf_bot_eq,Sub.dim_bot,zero_add]
 apply Sub.dim_mono
 apply a.play_sends
 (revert h;refine (ask (ad (ad (ad start p) P) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,Q⟩ h)
 exact ⟨p.walk_ready.gate,λ _ _ _ e=>h _ _ (Stage.walk_edge e).1 (Stage.walk_edge e).2⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qS1 (M:V6 p) :
  (a.TK M).dim=a.Q7 (by refine (im (ad (ad start p) M) _).pick ?_;exact (λρ=>Basket.load ρ.2)):=by
 unfold TK Q7
 apply le_antisymm <;> apply a.zMH <;> (refine (ask (ad (ad start p) M) _).use ?_;rintro ⟨⟨_,p⟩,M⟩) <;>
  intro z x eq ne <;> dsimp only at * <;> simp only [Seat,Basket.roof_load,eq] <;>
  cases h₁:x.house <;> cases h₂:z.house <;> simp_all only [h₁,h₂,ne_eq,not_true_eq_false,false_implies,true_and,false_and,imp_self,Bool.false_eq_true,Bool.true_eq_false] <;> exact λ _=>True.intro
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qIQ :
   a.Q7 (by refine (im (ad start p) _).pick ?_;exact (λρ=>Finset.univ))=1/2:=by
 let P:Window p:=(by refine (im (ad start p) _).pick ?_;exact (λρ x=>Slot.house x=false))
 let Q:Window p:=(by refine (im (ad start p) _).pick ?_;exact (λρ=>Basket.roof Finset.univ))
 have eq:(a.view P).dim=(a.view Q).dim:=by
   apply le_antisymm <;> apply a.zMH <;> unfold P Q <;> (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩) <;>
    intro z x _ ne <;> dsimp only at ne ⊢ <;> simp only [Basket.roof_all] <;>
    cases h₁:x.house <;> cases h₂:z.house <;> simp_all only [h₁,h₂,ne_eq,not_true_eq_false,false_implies,imp_self,Bool.false_eq_true,Bool.true_eq_false]
 have g:1=(a.view P).dim+(a.view Q).dim:=by
   rw [←a.length, <-Sub.dim_top, <-a.view_top (P:=(by refine (im (ad start p) _).pick ?_;exact (λρ x=>True))) (by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);simp)]
   apply a.dim_add <;> unfold P Q <;> (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩) <;> intro x <;> simp only [Basket.roof_all] <;> cases x.house <;> simp
 have same:a.Q7 (by refine (im (ad start p) _).pick ?_;exact (λρ=>Finset.univ))=(a.view Q).dim:=by
   unfold Q7 Q
   congr 2
   (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);rfl
 rw [same]
 linarith
end Console
end Geo
end EllipticRank
end NumberTheory
end OAI
end
end
