import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P073
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P075
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
open OAI.NumberTheory.RankCircuits.NSA
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open Classical
def UniversalOrder {L J:Type} [Finite L] (A B:Matrix L L ℤ) (label:L→J)
    (k:L→ℤ) (h:ℕ):Prop :=
  letI:=Fintype.ofFinite L
  ∀ (R:Type) [CommRing R] (I:Ideal R) (ξ:J→Rˣ),(∀ j,(ξ j - 1:R)∈I) →
    ∀ i j,(A.map (Int.castRingHom R) *
      Matrix.diagonal (fun l=>((ξ (label l)^k l:Rˣ):R)) *
      B.map (Int.castRingHom R)) i j∈I^h
def TensorUnit {K:Type} [Field K] [NumberField K] (p:Nat.Primes) (f:Gal(K/ℚ)→K):Prop :=
  TensorLift p f ∧ ∀ σ (v:FinEmb K p), ‖v (f σ)‖ = 1
namespace NF
def TensorUnit (k:NF) (p:HPrime) (f:(Arr k.Gal k.K)):=(pred (adLand (adLand (adLand start k) p) f) (fun ρ=>Square.TensorUnit ρ.1.2 ρ.2))
end NF
namespace Params
variable (z:Params)
def intSquare:NSA.Obj:=(obj (adLand start z.toSettings.12) (fun ρ=>Matrix ρ.2 ρ.2 ℤ))
def fromInt (A:z.intSquare):z.mat :=
  (by refine (imLand (adLand (adLand (adLand start z.toSettings.12) z.toAmbient.1) A) _).pick ?_;exact (fun ρ=>Matrix.map ρ.2 (DFunLike.coe (Int.castRingHom ρ.1.2.K))))
lemma ok_fromInt (A:z.intSquare):z.OK (z.fromInt A):=by
  (refine (askLand (adLand (adLand (adLand start z.k) z.L) A) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,A⟩);exact fun _ _=>isIntegral_intCast _
variable {J:NSA.Obj.{0}}
def HasOrder (A B:z.intSquare) (label:(Arr z.L J))
    (k:(Arr z.L (fixed ℤ))) (h:(fixed ℕ)) :=
  (by refine (pred (hold (adLand (adLand (adLand (adLand (adLand (adLand (adLand start z.L) J) A) B) label) k) h) z.finite) ?_);exact (fun t=>letI:=t.2;UniversalOrder t.1.1.1.1.1.2 t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2))
def spin (f:(Arr J ((Arr z.k.Gal z.k.K))))
    (label:(Arr z.L J)) (k:(Arr z.L (fixed ℤ))):z.branch :=
  (by refine (imLand (adLand (adLand (adLand (adLand (adLand (adLand start z.toAmbient.1) z.toSettings.12) J) f) label) k) _).pick ?_;exact (fun ρ σ=>Matrix.diagonal fun l=>ρ.1.1.2 (ρ.1.2 l) σ^ρ.2 l))
end Params
open HX
structure Gauges (z:Plates true):Prop where
  correct {s:Slot} {p:HPrime} {J:NSA.Obj.{0}}
      (f:(Arr J ((Arr z.k.Gal z.k.K))))
      (label:(Arr z.L J)) (k:(Arr z.L (fixed ℤ))) :
    z.Live s→z.Has p→(∀ j,z.k.TensorUnit p (f j)) →
    ∃ U:(z.Y s p .sep).Aut,
      U.hom.image (z.changeY s p .canon .sep).range =
        (z.changeY s p .canon .sep).range ∧
      ∀ {A B h},z.HasOrder A B label k h → ∀ i,
      ((z.verY s p .sep .sep (z.fromInt A)).comp
        (U.hom.comp
        ((z.brY s p .sep .sep (z.spin f label k)).comp
        (z.verY s p .sep .sep (z.fromInt B))))).image
          (z.tailY s p .sep i)≤z.tailY s p .sep (i+h)
  sep_surj {s t p} :
    z.Live s→z.Has p→t ≤ s→(z.resY s t p .sep).Surjective
end OAI.NumberTheory.RankCircuits.Square
end
end
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D}
namespace Tape
variable (t:Tape S) [t.Register]
variable {T U:S.Sections} {f:D.R} {c:ℝ}
lemma generic_prefix (h:S.Module T) (hc:0≤c) :
    t.generic (S.forward 1 c T)=t.generic T:=by
  apply eq_of_len_eq
  · exact t.generic_mono fun _=>h.one (sub_le_self _ hc)
  · apply t.len_generic_of_slope
    have e:(fun w=>len (S.forward 1 c T w))=fun w=>len (T (w-c)) :=
      funext fun _=>Hom.len_map_of_injective (S.send_one_inj (sub_le_self _ hc)) _
    rw [e]
    exact (t.slope_generic h).shift c
lemma generic_forward (h:S.Module T) (hf:f.Good D.n) (hc:f.cost D.n≤c) :
    t.generic (S.forward f c T)=(t.act f).map (t.generic T):=by
  have hn:=hf.cost_nonneg.trans hc
  rw [← t.generic_prefix h hn]
  unfold generic
  rw [← t.take_act hf.rat]
  refine congrArg t.take (funext fun n => ?_)
  simp only [Square.evalLong,Square.forward]
  rw [← Hom.comp_map,S.ev_send _ hf (by linarith),Hom.comp_map]
  congr 1
  rw [← Hom.comp_map,S.ev_send_one _ (sub_le_self _ hn)]
lemma generic_map_le' (hf:f.Good D.n) (h:S.Module T) (hc:f.cost D.n≤c)
    (k:∀ w,(S.send f w (w+c)).map (T w)≤U (w+c)) :
    (t.act f).map (t.generic T)≤t.generic U:=by
  rw [← t.generic_forward h hf hc]
  exact t.generic_mono ((S.forward_le_iff ..).mpr k)
lemma sat_backward (hf:f.Good D.n) (hc:f.cost D.n≤c) (Y) :
    t.sat ((t.act f).comap Y)=S.backward f c (t.sat Y):=by
  apply le_antisymm
  · rw [← S.forward_gc]
    refine t.le_sat_of_neutral ((t.sat_module _).forward hf hc) ((t.neutral_sat _).forward hf hc) ?_
    rw [t.generic_forward (t.sat_module _) hf hc,Hom.gc]
    exact t.generic_sat_le' _
  · have hm:=(t.sat_module Y).backward hf hc
    refine t.le_sat_of_neutral hm ((t.neutral_sat _).backward hf hc) ?_
    rw [← Hom.gc, ← t.generic_forward hm hf hc]
    exact (t.generic_mono ((S.forward_gc ..).mpr le_rfl)).trans (t.generic_sat_le' _)
lemma sat_act' (hf:f.Good D.n) {w w'} (hw:w+f.cost D.n≤w') (Y) :
    t.sat ((t.act f).comap Y) w=(S.send f w w').comap (t.sat Y w'):=by
  rw [t.sat_backward hf (show _≤w'-w by linarith),Square.backward,add_sub_cancel w w']
lemma stable_generic_good (h:S.Module T) (hf:f.Good D.n) (hsc:f.Scalar) :
    t.Stable f (t.generic T) :=
  t.generic_map_le' hf h le_rfl (fun _=>h hf hsc le_rfl)
lemma stable_generic (h:S.Module T) (hf:f.Rat D.n) (hsc:f.Scalar) :
    t.Stable f (t.generic T):=by
  obtain ⟨x,hx,hg,hgf⟩:=id hf
  have ine:(Op.scalar x:D.R)≠0:=Op.scalar_ne_zero hx
  have hgsc:(Op.scalar x:D.R).Scalar:=⟨_,rfl⟩
  have hinj:=(t.act_scalar_bijective hg.rat hgsc ine).1
  have s:=t.stable_generic_good h hgf (hgsc.mul hsc)
  rw [Stable,t.act_mul hg.rat hf,Hom.mul_map] at s
  have u:=(t.act (Op.scalar x)).comap_mono (s.trans
    ((t.stable_generic_good h hg hgsc).hom.map_eq hinj).ge)
  rwa [Hom.comap_map_of_injective hinj,Hom.comap_map_of_injective hinj] at u
lemma stable_scalar' (hf:f.Rat D.n) (hsc:f.Scalar) {X} (hX:t.Adm X) :
    t.Stable f X:=by
  refine closure_minimal ?_ (t.isClosed_stable f) hX
  intro Y hY
  rw [← t.generic_sat' hY]
  exact t.stable_generic (t.sat_module _) hf hsc
lemma comap_sat_scalar' (hf:f.Good D.n) (hsc:f.Scalar) (hne:f≠0)
    {w w'} (hw:w+f.cost D.n≤w') (Y) :
    (S.send f w w').comap (t.sat Y w')=t.sat Y w:=by
  refine le_antisymm ?_ ((Hom.gc ..).mp (t.sat_module Y hf hsc hw))
  rw [← t.sat_act' hf hw]
  refine t.le_sat_of_neutral (t.sat_module _) (t.neutral_sat _) ?_ w
  have hinj:=(t.act_scalar_bijective hf.rat hsc hne).1
  rw [← (t.stable_generic_good (t.sat_module _) hf hsc).hom.map_eq hinj,Hom.gc]
  exact t.generic_sat_le' _
lemma map_sat_le' (hf:f.Good D.n) {w w'} (hw:w+f.cost D.n≤w') {X Y}
    (h:(t.act f).map X≤Y) :
    (S.send f w w').map (t.sat X w)≤t.sat Y w':=by
  rw [Hom.gc,← t.sat_act' hf hw]
  exact t.sat_mono ((Hom.gc ..).mp h) w
end Tape
end OAI.NumberTheory.RFS
end
section
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u
variable {Γ:Type u}
abbrev askBooking (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply evalAt | apply typeV | apply dataD | apply mapV | apply mapV₂
       | apply evalAt
       | apply ltAt | apply leAt | apply finiteAt | apply truthAt
       | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV) | (intro)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here))
     all_goals try rfl):=d
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum
abbrev Valid.plate {S:FinSum D} {B} (H:S.Valid B) (s:S.menu):Plate D S.W s.val :=
  H.current.plate s
lemma good_charged (S:FinSum D) (B s w) {X} :
    (S.charged B s w).Good X↔(S.slot s).Good X :=
  S.toSquare.good_charged S.view B s w
lemma good_apart (S:FinSum D) (B s w) {X} :
    (S.apart B s w).Good X↔(S.slot s).Good X :=
  S.toSquare.good_apart S.view B s w
end FinSum
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable [TapeTheory] [FlagTheory.{1}]
namespace FinSum
structure Pricing {D:Script} (S:FinSum D) (p:Nat.Primes):Prop where
  grid {g:Levels} {Q:VPlace D.K p→S.State} (h:∀ v,g.Supports (Q v)) :
    S.price Q=S.gridPrice g Q
  gain {g:Levels} {Q:VPlace D.K p→S.State} (h:∀ v,g.Supports (Q v))
      (B:S.tape.Hist) (X:S.states) :
    S.tape.deg B X + ∑ v,v.weight*pair (Q v) (indic X) ≤
      S.tape.deg (S.charges g Q ++ B) X+g.hi*len X
  law:Ops.CashLaw VPlace.weight Set.univ (S.price (p:=p))
  act (Q:VPlace D.K p→S.State) (k:Gate) :
    S.price (fun v=>gateAct S.motion k (Q v))=gateAct S.motion k (S.price Q)
  zero:S.price (p:=p) 0=0
end FinSum
class BasicPriceTheory:Prop where
  has {D:Script} (S:FinSum D) {p} (hp:Unram D.K p):S.Pricing p
namespace FinSum
variable [BasicPriceTheory] {D:Script} (S:FinSum D) {p:Nat.Primes}
variable (hp:Unram D.K p)
include hp
lemma pricing:S.Pricing p:=BasicPriceTheory.has S hp
lemma price_zero:S.price (p:=p) 0=0:=(S.pricing hp).zero
lemma price_mono:Monotone (S.price (p:=p)) :=
  fun _ _=>(S.pricing hp).law.mono (fun _=>trivial) (fun _=>trivial)
variable (Q R:VPlace D.K p→S.State)
lemma price_act (k):S.price (fun v=>gateAct S.motion k (Q v)) =
    gateAct S.motion k (S.price Q) :=
  (S.pricing hp).act Q k
lemma len_price:len (S.price Q) = ∑ v,v.weight*len (Q v) :=
  (S.pricing hp).law.trace (fun _=>trivial)
lemma price_shift (r:VPlace D.K p→ℝ) :
    S.price (fun v=>shift (Q v) (r v))=shift (S.price Q) (∑ v,v.weight*r v) :=
  (S.pricing hp).law.cash (fun _=>trivial) r
lemma dist_price_le:dist (S.price Q) (S.price R) ≤ ∑ v,v.weight*dist (Q v) (R v) :=
  (S.pricing hp).law.dist_le (fun _=>trivial) (fun _=>trivial)
lemma size_price_le:size (S.price Q) ≤ ∑ v,v.weight*size (Q v):=by
  simpa [S.price_zero hp,dist_origin] using S.dist_price_le hp Q 0
lemma size_price_const_le (x:S.State):size (S.price (p:=p) fun _=>x) ≤ size x :=
  (S.size_price_le hp _).trans_eq (by rw [← Finset.sum_mul,VPlace.sum_weight,one_mul])
lemma lipschitz_price:LipschitzWith 1 (S.price (p:=p)) :=
  fun _ _=>(S.pricing hp).law.lipschitzOn (fun _=>trivial) (fun _=>trivial)
lemma continuous_price:Continuous (S.price (p:=p)) :=
  (S.lipschitz_price hp).continuous
variable {Q} {g:Levels} (h:∀ v,g.Supports (Q v))
include h
lemma price_grid:S.price Q=S.gridPrice g Q:=(S.pricing hp).grid h
lemma raw_price :
    S.rawFlag (S.price Q)=shift (S.tape.price (S.charges g Q)) g.hi:=by
  rw [S.price_grid hp h]
  exact S.raw_gridPrice _ _ hp
lemma cut_price' (t) :
    (cut (S.price Q) t:S.states).val=S.tape.hn (S.charges g Q) (g.hi - t):=by
  rw [← S.cut_rawFlag,S.raw_price hp h,cut_shift,S.tape.cut_price,neg_sub]
lemma nice_cut_price (t):S.Nice (cut (S.price Q) t:S.states).val:=by
  rw [S.cut_price' hp h]
  exact (S.stored_charges g Q hp).nice_hn _
lemma deg_charges_top' :
    S.tape.deg (S.charges g Q) ⊤ + g.hi=len (S.price Q):=by
  rw [← S.len_rawFlag,S.raw_price hp h,len_shift,S.tape.len_price,S.rate_raw,one_mul]
lemma le_deg_charges (X:S.states) :
    (∑ v,v.weight*pair (Q v) (indic X)) - S.tape.ht X ≤
      S.tape.deg (S.charges g Q) X+g.hi*len X:=by
  simpa only [S.tape.deg_nil,neg_add_eq_sub,List.append_nil] using
    (S.pricing hp).gain h [] X
variable (hz:g.hi=0)
include hz
lemma cut_price (t) :
    (cut (S.price Q) t:S.states).val=S.tape.hn (S.charges g Q) (-t):=by
  rw [S.cut_price' hp h,hz,zero_sub]
lemma deg_charges_top :
    S.tape.deg (S.charges g Q) ⊤ = len (S.price Q):=by
  simpa only [hz,add_zero] using S.deg_charges_top' hp h
lemma pair_le_deg_charge {X:S.states} (hX:S.Cheap X) :
    ∑ v,v.weight*pair (Q v) (indic X)≤S.tape.deg (S.charges g Q) X:=by
  simpa only [hz,zero_mul,add_zero,hX.raw.ht,sub_zero] using S.le_deg_charges hp h X
end FinSum
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
lemma AllVPlace.sum_above {K:Type} [Field K] [NumberField K]
    (p:Nat.Primes) {f:AllVPlace K→ℝ} (h:∀ v,v.1≠p→f v=0) :
    ∑ᶠ v,f v = ∑ v,f ⟨p,v⟩:=by
  let e:VPlace K p ↪ AllVPlace K:=⟨fun v=>⟨p,v⟩,fun _ _ h=>by simpa using h⟩
  rw [finsum_eq_sum_of_support_subset (s:=Finset.univ.map e),Finset.sum_map]
  · rfl
  · rintro ⟨q,v⟩ hv
    have:q=p:=by_contradiction fun ne=>hv (h _ ne)
    subst q
    exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
namespace Tape
variable {D:Script} {S:Square D} (t:Tape S)
  (g:Levels) {p:Nat.Primes}
  (f:VPlace D.K p→Fin g.n→t.Cut)
lemma lat_burst (i B) (v:VPlace D.K p) :
    t.lat (g.burst f i ++ B) ⟨p,v⟩ =
      (t.red ⟨p,v⟩ (f v i)).move (g.jump i) (t.lat B ⟨p,v⟩):=by
  classical
  obtain ⟨_,_,he,ha,hb⟩:=g.burst_split f i v
  rw [he,List.append_assoc,t.lat_append _ ha,List.cons_append,
    t.lat_cons,ite_eq_left (g.step_v f v i),t.lat_append _ hb,Levels.step_X,Levels.step_d]
end Tape
namespace FinSum
variable {D:Script} [TapeTheory] [FlagTheory.{1}] (S:FinSum D)
def heater (v:AllVPlace D.K):Heater S.State (S.tape.vert v) where
  red X:=S.tape.red v (X:S.states).val
  mono X Y:=S.tape.red_mono v (S.adm X) (S.adm Y)
  rank X:=S.tape.rank_red v (S.adm X)
  top:=S.tape.red_top v
  bot:=S.tape.red_bot v
variable {p:Nat.Primes} {g:Levels}
variable {Q R:VPlace D.K p→S.State}
lemma lat_charges (h:∀ v,g.Supports (Q v)) (B) (v:VPlace D.K p) :
    S.tape.lat (S.charges g Q ++ B) ⟨p,v⟩ =
      ((S.heater ⟨p,v⟩).heat (Q v) (S.tape.lat B ⟨p,v⟩)).down g.hi:=by
  rw [charges_eq,Levels.rounds, ← (S.heater _).run_eq (h v)]
  generalize Fin.last g.n=i
  induction i using Fin.induction with
  | zero=>rw [Levels.rush_zero,List.nil_append,Heater.run_zero]
  | succ i ih =>
    rw [Levels.rush_succ,List.append_assoc,S.tape.lat_burst,ih,Heater.run_succ]
    rfl
lemma lat_charges_else (g:Levels) (Q:VPlace D.K p→S.State) (B) {v}
    (hv:v.1≠p) :
    S.tape.lat (S.charges g Q ++ B) v=S.tape.lat B v :=
  S.tape.lat_append _ ((S.charges_at g Q).imp fun _ hw h=>hv (h ▸ hw))
def rise (Q:VPlace D.K p→S.State) (B:S.tape.Hist) (X:S.tape.Cut)
    (v:VPlace D.K p):ℝ :=
  (S.tape.red ⟨p,v⟩ X).idx
    ((S.heater ⟨p,v⟩).heat (Q v) (S.tape.lat B ⟨p,v⟩)) (S.tape.lat B ⟨p,v⟩)
def gain (Q:VPlace D.K p→S.State) (B:S.tape.Hist) (X:S.tape.Cut):ℝ :=
  ∑ v,v.weight*S.rise Q B X v
def bid (Q:VPlace D.K p→S.State) (X:S.tape.Cut):ℝ :=
  S.tape.deg [] X+S.gain Q [] X
variable {X Y:S.tape.Cut}
omit [FlagTheory] in
private lemma idx_dip (hX:S.tape.Adm X) (v K L s) :
    (S.tape.red v X).idx (K.down s) L =
      (S.tape.red v X).idx K L - s*len X:=by
  rw [← (S.tape.red v X).idx_add K (K.down s) L,
    Tower.Sub.idx_down,S.tape.rank_red _ hX,mul_comm]
  ring
lemma gain_eq (h:∀ v,g.Supports (Q v)) (B) (hX:S.tape.Adm X) :
    S.tape.deg B X+S.gain Q B X =
      S.tape.deg (S.charges g Q ++ B) X+g.hi*len X:=by
  have hh:=S.tape.deg_sub (S.charges g Q ++ B) B X
  rw [AllVPlace.sum_above p] at hh
  · simp only [S.lat_charges h,S.idx_dip hX,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,VPlace.sum_weight,one_mul] at hh
    unfold gain rise
    linarith
  · intro v hv
    rw [S.lat_charges_else _ _ _ hv,Tower.Sub.idx_self,mul_zero]
lemma bid_eq (h:∀ v,g.Supports (Q v)) (hX:S.tape.Adm X) :
    S.bid Q X=S.tape.deg (S.charges g Q) X+g.hi*len X:=by
  rw [bid,S.gain_eq h _ hX,List.append_nil]
lemma le_gain (h:∀ v,Simple (Q v)) (B) (X:S.states) :
    ∑ v,v.weight*pair (Q v) (indic X)≤S.gain Q B X :=
  Finset.sum_le_sum fun v _=>mul_le_mul_of_nonneg_left
    ((S.heater ⟨p,v⟩).le_idx (h v) _ _) v.weight_pos.le
lemma gain_top (h:∀ v,Simple (Q v)) (B) :
    S.gain Q B ⊤ = ∑ v,v.weight*len (Q v):=by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rise,S.tape.red_top,Tower.Sub.idx_top,Heater.idx_heat _ (h v)]
lemma bid_top (h:∀ v,Simple (Q v)) :
    S.bid Q ⊤ = ∑ v,v.weight*len (Q v):=by
  rw [bid,S.tape.deg_nil,S.tape.ht_top,neg_zero,zero_add,S.gain_top h]
lemma bid_zero:S.bid (p:=p) 0 X=S.tape.deg [] X:=by
  simp [bid,gain,rise,Heater.heat_zero]
lemma gain_shift (h:∀ v,Simple (Q v)) (r:VPlace D.K p→ℝ)
    (B) (hX:S.tape.Adm X) :
    S.gain (fun v=>shift (Q v) (r v)) B X =
      S.gain Q B X+(∑ v,v.weight*r v)*len X:=by
  rw [gain,gain,Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rise,rise,Heater.heat_shift _ (h v),S.idx_dip hX]
  ring
lemma bid_shift (h:∀ v,Simple (Q v)) (r:VPlace D.K p→ℝ) (hX:S.tape.Adm X) :
    S.bid (fun v=>shift (Q v) (r v)) X =
      S.bid Q X+(∑ v,v.weight*r v)*len X:=by
  rw [bid,bid,S.gain_shift h r _ hX,add_assoc]
lemma rel_gain_le (h:∀ v,Simple (Q v)) (k:∀ v,Simple (R v)) (le:Q≤R)
    (B) (hX:S.tape.Adm X) (hY:S.tape.Adm Y) (hxy:X≤Y) :
    S.gain Q B Y - S.gain Q B X≤S.gain R B Y - S.gain R B X:=by
  suffices S.gain R B X - S.gain Q B X≤S.gain R B Y - S.gain Q B Y by linarith
  unfold gain
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ v.weight_pos.le
  have sub (X) :
      S.rise R B X v - S.rise Q B X v =
      (S.tape.red ⟨p,v⟩ X).idx
        ((S.heater ⟨p,v⟩).heat (R v) (S.tape.lat B ⟨p,v⟩))
        ((S.heater ⟨p,v⟩).heat (Q v) (S.tape.lat B ⟨p,v⟩)) :=
    (sub_eq_iff_eq_add).mpr (Tower.Sub.idx_add ..).symm
  rw [sub,sub]
  exact Tower.Sub.idx_mono (S.tape.red_mono _ hX hY hxy)
    (Heater.heat_mono _ (h v) (k v) (le v) le_rfl)
lemma rel_bid_le (h:∀ v,Simple (Q v)) (k:∀ v,Simple (R v)) (le:Q≤R)
    (hX:S.tape.Adm X) (hY:S.tape.Adm Y) (hxy:X≤Y) :
    S.bid Q Y - S.bid Q X≤S.bid R Y - S.bid R X:=by
  unfold bid
  linarith [S.rel_gain_le h k le [] hX hY hxy]
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA NumberField Stage Obj
variable {D:Script} {S:Square D} {t:Tape S}
    {ι:Type}
def Tape.tiles (t:Tape S) [t.Register] [Fintype ι] (b:(Arr D.S (fixed ι))) :
    Tiles t.Reg ι where
  e i:=t.act (Op.block b i)
  ortho:=t.specAction.ortho b
  sum_one:=t.specAction.sum_block b
namespace Arch
namespace Paint
open Classical
def spot (v:InfinitePlace D.K):Paint D :=
  fun z=>if v=z then 1 else 0
lemma rate_spot (v:InfinitePlace D.K):Rate (spot v) 0:=by
  intro z;unfold spot
  split
  · exact Rate.one z
  · exact Rate.zero z
lemma wet_commute_spot (v:InfinitePlace D.K) (M:Paint D):Commute (spot v) M:=by
  unfold Commute SemiconjBy
  funext z
  simp only [Pi.mul_apply,spot]
  split <;> simp
end Paint
open Paint
variable {n:ℕ} {w:ℝ} (c:Canvas t n w)
    [t.Register] [IsTotallyComplex D.K]
namespace Canvas
def prism:Tiles t.Reg (InfinitePlace D.K) where
  e v:=c.bracket (spot v)
  ortho:=by
    classical
    constructor
    · intro v
      rw [← c.bracket_mul (rate_spot v) (rate_spot v)]
      congr 1;funext z;by_cases h:v=z <;> simp [spot,h]
    · intro v v' h
      rw [← c.bracket_mul (rate_spot v) (rate_spot v'), ← c.bracket_zero]
      congr 1;funext z
      by_cases hz:v'=z
      · subst z;simp [spot,h]
      · simp [spot,hz]
  sum_one:=by
    rw [← c.bracket_sum (fun _ _=>rate_spot _), ← c.bracket_one]
    congr 1;funext z;rw [Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [spot]
    · intro x _ h;simp [spot,h]
lemma commute_prism {M:Paint D} (h:Rate M 0) (v) :
    Commute (c.prism.e v) (c.bracket M) :=
  c.commute_bracket (rate_spot _) h (wet_commute_spot ..)
lemma act_commute_prism {f:D.R} (hf:f.Good D.n) (hp:f.Pure) (hc:f.cost D.n≤0) (v) :
    Commute (t.act f) (c.prism.e v):=by
  rw [← c.bracket_wet hf hp hc]
  exact (c.commute_prism ((rate_of_good D hf).mono hc) v).symm
lemma gate_commute_prism (g v) :
    Commute (t.act (Op.gate g)) (c.prism.e v) :=
  c.commute_gate ..
lemma stable_prism {X:t.Cut} (hx:t.Cheap X) (hs:t.Sp X) (v) :
    (c.prism.e v).Stable X:=c.stable_bracket hx hs _
variable [Fintype ι] (b:(Arr D.S (fixed ι)))
lemma prism_commute_block (v i):Commute (c.prism.e v) ((t.tiles b).e i) :=
  (c.act_commute_prism (Op.good_block ..) (Op.pure_block ..) (Op.cost_block ..).le v).symm
def mesh:=c.prism.joint (t.tiles b) (c.prism_commute_block b)
lemma gate_commute_mesh (g:Gate) (z) :
    Commute (t.act (Op.gate g)) ((c.mesh b).e z) :=
  (c.gate_commute_prism g z.1).mul_right
    (t.act_commute (Op.rat_gate _) (Op.rat_block ..) ((Op.pure_block ..).commute g).symm)
lemma stable_mesh {X:t.Cut}
    (hx:t.Cheap X) (hs:t.Sp X) (z) :
    ((c.mesh b).e z).Stable X :=
  (c.stable_prism hx hs z.1).mul (hs (Op.good_block ..) (Op.pure_block ..))
end Canvas
end Arch
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Arch.Canvas
open Conjectures.Bsd.SeedC03.HeckeWeil.AR NumberField Stage Obj Paint
variable {D:Script} {S:Square D} {n:ℕ} {w:ℝ} {t:Tape S}
    (c:Canvas t n w)
    {p q m:ℕ} {f:D.R}
def retreat (p:ℕ):=D.pow c.q (-(c.span p))
lemma retreat_rat (p):(c.retreat p).Rat D.n:=D.rat_pow ..
lemma retreat_pure (p):(c.retreat p).Pure:=Op.pure_qpow ..
lemma retreat_add (p q):c.retreat (p+q)=c.retreat p*c.retreat q:=by
  rw [retreat,span_add,neg_add,D.pow_add]
  rfl
lemma retreat_rate (p):Rate (wet D (c.retreat p)) 0 :=
  (rate_pow D _ _).mono (neg_nonpos.mpr (c.span_nonneg p))
lemma rate_scaled (hf:f.Good D.n) (hp:f.Pure) (hc:f.cost D.n≤c.span p) :
    Rate (wet D (c.retreat p*f)) 0 :=
  (Ticket.slow c.wide.le hf hp hc).rate
def back (p:ℕ):=c.bracket (wet D (c.retreat p))
def front (m p:ℕ):=(c.tiles.screen (Stripe.low n (n-m+p))).range
def taper (m p:ℕ) (X:t.Cut) :=
  c.front m p⊓(c.back p).comap X
lemma len_screen (s):len (c.tiles.screen s).range=s.card/(4*n:ℝ):=by
  have e (i):len (c.tiles.e i).range=1/((4*n:ℕ):ℝ):=c.palette.rank i
  simp [Tiles.len_screen,e,div_eq_mul_inv]
lemma len_front (hm:m≤n) (hp:p ≤ m) :
    len (c.front m p)=1 - (m-p:ℝ)/n:=by
  rw [front,c.len_screen,Stripe.card_low (by omega)]
  have:=c.many
  push_cast [hm]
  field_simp
  ring
variable [t.Register] {X Y:t.Cut}
lemma back_eq (hp:p≤n) :
    c.back p=c.compress (t.act (c.retreat p)):=by
  have e:=c.bracket_slow Op.good_one Op.pure_one (by simpa using c.span_nonneg p)
    ((c.span_le hp).trans (le_add_of_nonneg_right c.wide.le))
  rwa [mul_one] at e
lemma back_zero:c.back 0=1:=by
  rw [back,retreat,span_zero,neg_zero,D.pow_zero,wet_one,bracket_one]
lemma commute_back (hp:p≤n) (hf:f.Good D.n) (hc:f.cost D.n≤0) :
    Commute (t.act f) (c.back p):=by
  rw [back_eq _ hp]
  exact c.tiles.commute_keep (fun i=>c.palette.commute i hf hc)
    (t.act_commute hf.rat (c.retreat_rat p) (Op.qpow_commute ..).symm) _
lemma ker_back (hp:p≤n):len (c.back p).ker≤(p:ℝ)/n:=by
  let s:=(Stripe.low n p)ᶜ
  have hs:len (c.tiles.screen s).range=1 - (p:ℝ)/n:=by
    rw [c.len_screen,Finset.card_compl,Stripe.card_low hp,Fintype.card_fin]
    push_cast [show 4*p≤4*n by omega]
    have:=c.many
    field_simp
  have e:c.back p*c.tiles.screen s=t.act (c.retreat p)*c.tiles.screen s:=by
    rw [c.back_eq hp]
    refine c.tiles.keep_self_screen fun i j hj h => ?_
    have ht:=c.shift_ne (c.retreat_rat p) p h
    rw [retreat, ← D.pow_add,add_neg_cancel,D.pow_zero,t.act_one] at ht
    exact Stripe.backward (c.tiles.cell_diag (fun _ => .one_left _) ht)
      (by simpa [s,Stripe.mem_low] using hj)
  have h:=len_mono ((c.back p).map_mono (le_top (a:=(c.tiles.screen s).range)))
  rw [← Hom.map_top (c.tiles.screen s), ← Hom.mul_map,e,Hom.mul_map,
    Hom.map_top (c.tiles.screen s),
    Hom.len_map_of_injective (t.act_scalar_bijective (c.retreat_rat p)
      (D.scalar_pow ..) (D.pow_ne_zero _ _)).1,hs] at h
  have ht:=(c.back p).rank ⊤
  rw [t.len_top,top_inf_eq] at ht
  linarith only [h,ht]
lemma dist_taper (hm:m≤n) (hp:p ≤ m) (hx:(c.back p).Stable X) :
    dist (c.taper m p X) X≤(m:ℝ)/n:=by
  have hk:=((c.back p).gc ..).mp hx
  rw [dist_eq_d1,d1,taper]
  nth_rw 1 [show (m:ℝ)/n=(p:ℝ)/n+(m-p:ℝ)/n by ring]
  apply add_le_add
  · refine (gap_mono_left inf_le_right _).trans (le_trans ?_ (c.ker_back (hp.trans hm)))
    have h:=(c.back p).rank ((c.back p).comap X)
    rw [inf_eq_right.mpr (Hom.ker_le_comap ..),Hom.map_comap] at h
    rw [gap_of_ge hk, ← h,add_sub_right_comm]
    exact add_le_of_nonpos_left (sub_nonpos.mpr (len_mono inf_le_right))
  · simpa [gap_of_ge le_top,t.len_top,c.len_front hm hp,gap_of_le hk] using
      gap_inf_le ⊤ X (c.front m p) ((c.back p).comap X)
omit [t.Register] in
lemma stable_front (hf:f.Good D.n) (hc:f.cost D.n≤0) (m p) :
    (t.act f).Stable (c.front m p) :=
  c.tiles.map_screen fun i j hj h=>by
    rw [c.tiles.cell_diag (fun i=>c.palette.commute i hf hc) h];exact hj
lemma stable_taper (hf:f.Good D.n) (hc:f.cost D.n≤0) (hp:p≤n)
    (hx:(t.act f).Stable X):(t.act f).Stable (c.taper m p X) :=
  (c.stable_front hf hc m p).inf (hx.comap (c.commute_back hp hf hc).eq)
lemma map_taper (hf:f.Good D.n) (hc:f.cost D.n≤0) (hi:Function.Bijective (t.act f))
    (hp:p≤n) (X:t.Cut) :
    (t.act f).map (c.taper m p X)=c.taper m p ((t.act f).map X):=by
  rw [taper,Hom.map_inf_of_injective hi.1,(c.stable_front hf hc m p).map_eq hi.1,
    Hom.map_comap_eq hi.2 hi.1 (c.commute_back hp hf hc).symm.eq]
  rfl
variable [IsTotallyComplex D.K]
lemma back_add (p q):c.back (p+q)=c.back p*c.back q:=by
  rw [back,retreat_add,wet_mul D (c.retreat_pure p) (c.retreat_pure q),
    c.bracket_mul (c.retreat_rate _) (c.retreat_rate _)]
  rfl
lemma taper_mono (hxy:X≤Y) (hp:p≤q)
    (hy:(c.back (q-p)).Stable Y) :
    c.taper m p X≤c.taper m q Y:=by
  apply inf_le_inf
  · exact c.tiles.screen_mono (fun _ hi =>
      Stripe.mem_low.mpr ((Stripe.mem_low.mp hi).trans_le (by omega)))
  · rw [← Nat.sub_add_cancel hp,c.back_add,Hom.mul_comap]
    exact Hom.comap_mono _ (hxy.trans ((Hom.gc ..).mp hy))
omit [IsTotallyComplex D.K] in
lemma gap_taper (hm:m≤n) (hp:p≤q) (hq:q ≤ m)
    (hf:f.Good D.n) (hu:f.Pure) (hc:f.cost D.n≤c.span (q-p)) (X Y:t.Cut) :
    gap ((t.act f).map (c.taper m p X)) (c.taper m q Y) ≤
      gap ((c.bracket (wet D (c.retreat (q-p)*f))).map X) Y:=by
  let L (k:ℕ):=Stripe.low n (n-m+k)
  have hcell (i j) (hj:j∈L p) (h:c.tiles.cell (t.act f) i j≠0) :
      i.stripe=j.stripe∧i∈L q:=by
    obtain ⟨a,ha,e⟩:=c.speed hf hc h
    have hj':=Stripe.mem_low.mp hj
    obtain ⟨he,hk⟩:=Stripe.forward e (by omega)
    exact ⟨he.symm,Stripe.mem_low.mpr (by omega)⟩
  have hle:(t.act f).map (c.taper m p X)≤c.front m q :=
    ((t.act f).map_mono inf_le_left).trans
      (c.tiles.map_screen fun i j hj h=>(hcell i j hj h).2)
  nth_rw 2 [taper]
  rw [gap_eq, ← inf_assoc,inf_eq_left.mpr hle, ← gap_eq, ← Hom.gap_map,
    ← Hom.mul_map]
  refine gap_mono_left ?_ _
  let B:=c.bracket (wet D (c.retreat (q-p)*f))
  have hb:B*c.back p=c.compress (t.act (c.retreat q)*t.act f):=by
    have h₁:=(Ticket.slow (q:=c.q) c.wide.le hf hu hc).pad
      (c.span_le (show q-p≤n by omega))
    have h₂:=(Ticket.slow (D:=D) (q:=c.q) c.wide.le Op.good_one Op.pure_one
      (by simpa using c.span_nonneg p)).pad (c.span_le (show p≤n by omega))
    rw [mul_one] at h₂
    rw [← retreat] at h₁ h₂
    dsimp only [B]
    rw [back,c.bracket_eq h₁ (le_add_of_nonneg_right c.wide.le),
      c.bracket_eq h₂ (le_add_of_nonneg_right c.wide.le),
      ← c.compress_mul h₁ h₂]
    have hcom:Commute (c.retreat p) f:=Op.qpow_commute ..
    rw [mul_assoc,hcom.symm.eq, ← mul_assoc, ← retreat_add,Nat.sub_add_cancel hp,
      t.act_mul (c.retreat_rat q) hf.rat]
  have he:B*c.back p*c.tiles.screen (L p) =
      c.back q*t.act f*c.tiles.screen (L p):=by
    rw [hb,c.back_eq (hq.trans hm)]
    exact c.tiles.keep_restr_mul _ fun i j hj h=>(hcell i j hj h).1
  refine Hom.map_le.mpr fun x hx => ?_
  obtain ⟨y,hy⟩:=Hom.mem_range.mp hx.1
  rw [← hy, ← Hom.mul_apply, ← he,Hom.mul_apply,hy,Hom.mul_apply]
  exact Hom.map_mem B hx.2
end OAI.NumberTheory.RFS.Arch.Canvas
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj MeasureTheory Filter Topology
lemma spread_restr {L:Type*} [RankLat L] [FlagTheory] (b:L) (x:F L) :
    spread (fun U=>len (b⊓U)) x=len (restr b x):=by
  rw [← spread_len]
  simp only [spread,layer,cut_restr,inf_top_eq]
  rfl
section
variable {X:Type*} [Flags X] [CutTheory X] {x y:X} {f:Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X→ℝ}
lemma Simple.spread_le_of_le (hx:Simple x) (hy:Simple y) (hf:f ⊥ = 0)
    {a b c:ℝ} (hab:a≤b) (cx:InCap a b x) (cy:InCap a b y)
    (hle:∀ r,f (cut x r)≤f (cut y r)+c) :
    spread f x - spread f y≤(b - a)*c:=by
  rw [hx.spread_eq hf cx,hy.spread_eq hf cy,add_sub_add_left_eq_sub,
    ← integral_sub (hx.integrableOn _) (hy.integrableOn _)]
  refine (integral_mono ((hx.integrableOn _).sub (hy.integrableOn _))
    (integrable_const c) (fun r=>sub_le_iff_le_add'.mpr (hle r))).trans ?_
  simp [Real.volume_real_Ioc,hab]
lemma Simple.tendsto_spread [ScoreTheory X] (hx:Simple x)
    {ι:Type*} {F:ι → Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X→ℝ} {l:Filter ι}
    (hF:∀ i,F i ⊥ = 0) (hf:f ⊥ = 0)
    (ht:Tendsto (fun i=>F i ⊤) l (𝓝 (f ⊤)))
    (h:∀ r,Tendsto (fun i=>F i (cut x r)) l (𝓝 (f (cut x r)))) :
    Tendsto (fun i=>spread (F i) x) l (𝓝 (spread f x)):=by
  obtain ⟨g,hg⟩:=hx.levels
  simp_rw [hg.spread_eq (hF _),hg.spread_eq hf]
  exact (ht.const_mul _).add (tendsto_finsetSum _ fun _ _=>(h _).const_mul _)
end
namespace Tape
variable {D:Script} {S:Square D} (t:Tape S) [t.Valid]
    {ι:Type} [Fintype ι] (b:(Arr D.S (fixed ι)))
    {s:ι→ℝ} {σ e:ℝ}
private lemma tendsto_surcharge_block {i} (hi:σ*s i≤e)
    {X} (hx:t.Small X) (hb:X≤(t.blocks b).block i) :
    Tendsto (fun r=>t.surcharge b r (r+e) (fun j=>r+σ*s j) X)
      atTop (𝓝 (t.ht X + -(σ*s i)*len X)):=by
  have h:=((t.sec_growth [] hx).comp
    (tendsto_atTop_add_const_right _ (σ*s i) tendsto_id)).neg
  simp only [t.sec_nil,Function.comp_def,t.deg_nil,neg_neg,id_eq] at h
  refine (h.add_const _).congr (fun r => ?_)
  rw [t.surcharge_block b r hb (by simpa)]
  ring
variable [FlagTheory.{1}] {x:F t.Cut}
lemma tendsto_spread_surcharge (he:∀ i,σ*s i≤e)
    (hx:SimpleOn {X | t.Small X} x) (fx:(t.blocks b).Fits x) :
    Tendsto (fun r=>spread (t.surcharge b r (r+e) (fun j=>r+σ*s j)) x)
      atTop (𝓝 (spread t.ht x - σ*pair x ((t.blocks b).flag s))):=by
  simp_rw [(t.surcharge_separates ..).spread_eq_sum hx fx,
    (t.ht_separates b).spread_eq_sum hx fx]
  rw [fx.pair_eq ((t.blocks b).fits_flag _),Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [Blocks.restr_flag,pair_anchor, ← mul_assoc,sub_eq_add_neg, ← neg_mul,
    ← spread_restr, ← spread_mul, ← hx.simple.spread_add (by simp;exact t.ht_bot) (by simp)]
  have h {X} (hX:t.Small X) :=
    t.tendsto_surcharge_block b (he i) ((t.cheap_block b i).small.inf hX) inf_le_left
  exact hx.simple.tendsto_spread (fun r=>by rw [inf_bot_eq];exact t.surcharge_bot ..)
    (by simp;exact t.ht_bot)
    (h t.small_top) (fun r=>h (hx.mem r))
lemma spread_ht_step [LinearOrder ι] {f:D.R} {a c δ:ℝ}
    (hg:f.Good D.n) (hi:Function.Bijective (t.act f))
    (hs:∀ i,σ*s i≤0) (hδ:0≤δ)
    (hf:∀ i j,let y:=Op.block b i*f*Op.block b j;
                 y≠0→y.cost D.n≤σ*(s i - s j)+δ)
    (hx:SimpleOn {X | t.Small X} x) (fx:(t.blocks b).Fits x)
    (ha:a≤c) (hcap:InCap a c ((t.blocks b).add x s)) :
    let z:=(t.blocks b).step s (warp (t.act f)) x
    let R:=(t.blocks b).flag s
    spread t.ht z ≤ spread t.ht x+σ*(pair z R - pair x R)+(c-a)*δ/2:=by
  have hb:=(t.ht_separates b).block_mem
  have hT (x:F t.Cut) (hx:SimpleOn {U:t.Cut | t.Small U} x) :
      SimpleOn {U:t.Cut | t.Small U} (warp (t.act f) x) :=
    hx.warp (f:=t.act f) (by intro U h;exact t.small_map hg h)
  have hz:=(t.blocks b).simpleOn_step t.basis_small hb s hT hx
  have hy:=(t.blocks b).simpleOn_add t.basis_small hb hx s
  have he i:=(hs i).trans hg.cost_nonneg
  intro z R
  suffices spread t.ht z - σ*pair z R ≤
    spread t.ht x - σ*pair x R+(c-a)*δ/2 by linarith only [this]
  refine le_of_tendsto_of_tendsto'
    (t.tendsto_spread_surcharge b he hz (Blocks.fits_step _ _ _ _))
    ((t.tendsto_spread_surcharge b he hx fx).add_const _) fun r => ?_
  refine ((t.surcharge_separates ..).spread_step_le hx fx (hT _ hy)).trans ?_
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (hT _ hy).simple.spread_le_of_le hy.simple (t.surcharge_bot ..) ha
    (hcap.warp _) hcap fun u => ?_
  rw [cut_warp hi]
  have hw i:r+σ*s i≤r:=by simpa using hs i
  have hv:r≤r+f.cost D.n:=by simpa using hg.cost_nonneg
  refine le_trans ?_ (t.surcharge_diff b r hw hv hδ (hy.mem u) (Blocks.fits_add ..))
  refine t.surcharge_map b r hg hi.1 (fun i=>(sub_le_self _ hδ).trans (hw i))
    (fun i=>(hw i).trans hv) le_rfl ?_ _
  intro i j y hy
  linarith only [hf i j hy]
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} {S:Square D} [TapeTheory]
variable {s:S.menu} {X Y:S.tape.Cut} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
variable (S)
def shoot (u s w r) (X:(S.V w).obj.Cut) :=
  (S.beam u s w r).map ((S.V w).trace u r X)
omit [TapeTheory] in
lemma shoot_mono (u s w r):Monotone (S.shoot u s w r) :=
  fun _ _ h=>Obj.Hom.map_mono _ ((S.V w).trace_mono u r h)
omit [TapeTheory] in
lemma continuous_shoot (u s w r):Continuous (S.shoot u s w r) :=
  (S.beam u s w r).continuous_map.comp ((S.V w).continuous_cut_red u ..)
lemma shoot_digit (hd:0≤d) (hr:0≤r) (hlo:r ≤ s.val.lo u.1 d)
    {X} (hx:(S.V w).Neutral X) :
    S.shoot u s d r ((S.tape.digit u.1 d w).map X)=S.shoot u s w r X:=by
  rw [shoot,S.tick_image _ _ hx hr, ← Obj.Hom.comp_map,S.beam_tick hd hr hlo]
  rfl
lemma shoot_le_read (hd:0≤d) (hr:0≤r) (hlo:r ≤ s.val.lo u.1 d)
    (hx:S.tape.Small X) (w) :
    S.shoot u s w r (S.tape.sat X w)≤S.shoot u s d r (S.tape.read u.1 d X):=by
  rw [← S.shoot_digit hd hr hlo (S.tape.neutral_sat X w),S.tape.read_sat u.1 d hx]
  exact S.shoot_mono _ _ _ _ (le_iSup (fun v=>(S.tape.digit _ d v).map (S.tape.sat X v)) w)
lemma shoot_map_read (hd:0≤d) (hr:0≤r) (hlo:r ≤ s.val.lo u.1 d)
    (hx:S.tape.Small X) (hf:f.Good D.n) :
    S.shoot u s d r ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X)) ≤
      (S.still s).trace u r (((S.slot s).vert f).map (S.pic s X)):=by
  refine le_of_tendsto ((S.continuous_shoot ..).continuousAt.tendsto.comp
    ((S.tape.digAct u.1 d f).continuous_map.continuousAt.tendsto.comp
      (S.tendsto_digit u.1 d hx))) (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply]
  rw [← Obj.Hom.comp_map, ← S.tape.digit_act _ _ hf le_rfl,Obj.Hom.comp_map,
    S.shoot_digit hd hr hlo
      ((S.neutral w).map (S.neutral _) (S.integral_send hf le_rfl) (S.tape.neutral_sat ..))]
  refine (S.still_spec s (w+f.cost D.n) u).bar_map_le _ ?_
  rw [← Obj.Hom.comp_map,S.ev_send s hf le_rfl,Obj.Hom.comp_map]
  exact Obj.Hom.map_mono _ (S.ev_le_pic ..)
lemma shoot_read (hd:0≤d) (hr:0≤r) (hlo:r ≤ s.val.lo u.1 d)
    (hx:S.tape.Small X) :
    S.shoot u s d r (S.tape.read u.1 d X)≤(S.still s).trace u r (S.pic s X):=by
  simpa using S.shoot_map_read hd hr hlo hx Op.good_one
omit [TapeTheory] in
lemma shoot_sup (u s) (hr:0≤r) {X Y} (hx:(S.V w).Neutral X)
    (hy:(S.V w).Neutral Y) :
    S.shoot u s w r (X⊔Y)=S.shoot u s w r X⊔S.shoot u s w r Y:=by
  have e:=((S.neutral w).trace_grade (S.neutral w) (S.V w).integral_id
    ((S.V w).spec_id u) hx hy hr).2
  rw [Obj.Hom.id_map,Bundle.bar_id,Obj.Hom.id_map] at e
  unfold shoot
  rw [e,Obj.Hom.map_sup]
omit [TapeTheory] in
lemma gap_shoot (u s w) (hr:0≤r) (X Y) :
    gap (S.shoot u s w r X) (S.shoot u s w r Y)≤gap X Y*r :=
  (Obj.Hom.gap_map_le_map ..).trans ((S.V w).gap_trace_le u hr X Y)
lemma gap_shoot_image (hd:0≤d) (hr:0≤r) (hlo:r ≤ s.val.lo u.1 d)
    (hx:S.tape.Small X) (hy:S.tape.Small Y) (hf:f.Good D.n) (w) :
    let I:=(S.tape.act f).map X⊔Y
    gap (S.shoot u s w r (S.tape.sat I w))
        ((S.still s).trace u r (((S.slot s).vert f).map (S.pic s X)⊔S.pic s Y)) ≤
      gap (S.tape.read u.1 d I)
          ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X)⊔S.tape.read u.1 d Y)*r:=by
  intro I
  have hi:S.tape.Small I:=(hx.map hf).sup hy
  refine le_trans ?_ (S.gap_shoot u s d hr _ _)
  refine gap_mono (S.shoot_le_read hd hr hlo hi w) ?_
  rw [S.shoot_sup _ _ hr
    ((S.neutral d).map (S.neutral d) (S.tape.digAct_integral _ _ hf)
      (S.tape.neutral_read _ _ hx.adm))
    (S.tape.neutral_read _ _ hy.adm)]
  exact sup_le
    ((S.shoot_map_read hd hr hlo hx hf).trans ((S.still s).trace_mono _ _ le_sup_left))
    ((S.shoot_read hd hr hlo hy).trans ((S.still s).trace_mono _ _ le_sup_right))
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D}
open Trains
variable (t:Tape S) [t.Register] (q:Nat.Primes) (p:ℝ) {d d':ℝ}
def train (U:(S.V d).obj.Cut):t.Cut :=
  t.take fun n=>pile q p (S.long n) U ⌊(n+1:ℝ)/p⌋₊
lemma train_sup (U V:(S.V d).obj.Cut) :
    t.train q p (U⊔V)=t.train q p U⊔t.train q p V:=by
  simp_rw [train,pile_sup]
  exact t.take_sup ..
@[simp] lemma train_bot (d):t.train q p (d:=d) ⊥ = ⊥ := by
  simp_rw [train,pile_bot]
  exact t.take_bot
lemma train_mono:Monotone (t.train q p (d:=d)) :=
  fun _ _ h=>sup_eq_right.mp ((t.train_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))
lemma train_send (U:(S.V d).obj.Cut) {f:D.R} (hf:f.Good D.n)
    (hw:d+f.cost D.n≤d') :
    t.train q p ((S.send f d d').map U)=(t.act f).map (t.train q p U):=by
  simp_rw [train,pile_send _ _ _ _ hf hw]
  exact t.take_act hf.rat _
private lemma long_tends:Tendsto (fun n:ℕ=>(n+1:ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
lemma take_constant (U:(S.V d).obj.Cut) :
    t.take (fun n=>(S.ev (S.long n) d).map U) = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [Stage.Obj.Cut.len_bot]
  symm;apply t.len_take
  refine (tendsto_const_nhds.div_atTop long_tends (a:=len U)).congr' ?_
  filter_upwards [long_tends.eventually (eventually_ge_atTop d)] with n hn
  rw [Hom.len_map_of_injective (S.inj _ (by rwa [S.long_width]))]
lemma len_act_pow (X:t.Cut) :
    len ((t.act (D.pow q p)).map X)=len X :=
  Hom.len_map_of_injective (t.act_scalar_bijective (D.rat_pow ..)
    (D.scalar_pow ..) (D.pow_ne_zero _ _)).1 X
lemma train_shift (U:(S.V d).obj.Cut) :
    (t.act (D.pow q p)).map (t.train q p U)=t.train q p U:=by
  symm
  refine eq_of_len_eq ?_ (t.len_act_pow ..).symm
  rw [← bot_sup_eq ((t.act _).map _), ← t.take_constant U,train,
    ← t.take_act (D.rat_pow ..), ← t.take_sup]
  exact t.take_mono fun n=>pile_mono q p (S.long n) U (Nat.le_succ _)
variable {p}
private lemma fit (hp:0<p) (n:ℕ) :
    ↑⌊(n+1:ℝ)/p⌋₊ * p≤n+1 :=
  (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
lemma train_le_generic (hp:0<p) (hd:d≤p) {U:(S.V d).obj.Cut}
    {T} (hT:S.Module T) (hU:U≤T d) :
    t.train q p U≤t.generic T:=by
  refine t.take_mono fun n => ?_
  obtain ⟨V,hV,e,-⟩:=pile_model q (S.long n) hp.le hd hT hU ⌊(n+1:ℝ)/p⌋₊
  rw [← e, ← S.ev_send_one _ (fit hp n),Hom.comp_map]
  exact Hom.map_mono _ ((Hom.map_mono _ hV).trans (hT.one (fit hp n)))
lemma len_train (hp:0<p) (hd:d≤p) (U:(S.V d).obj.Cut) :
    len (t.train q p U)=len U/p:=by
  apply t.len_take
  have h:=(tendsto_nat_floor_div_atTop.comp
    (long_tends.atTop_div_const hp)).mul_const (len U/p)
  rw [one_mul] at h
  refine h.congr fun n => ?_
  obtain ⟨V,-,e,l⟩:=pile_model q (S.long n) hp.le hd
    (U:=U) S.module_top le_top ⌊(n+1:ℝ)/p⌋₊
  rw [← e,Hom.len_map_of_injective (S.inj _ (by rw [S.long_width];exact fit hp n)),
    l,Function.comp_apply]
  field_simp
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable {D:Script} {S:Square D} {T U:S.Sections}
namespace Square
variable (S) (q:Nat.Primes) (d:ℝ)
def sample (T:S.Sections) := ⨆ w,(S.low q d w).map (T w)
lemma low_le_sample (T w):(S.low q d w).map (T w)≤S.sample q d T :=
  le_iSup (fun v=>(S.low q d v).map (T v)) w
lemma le_sample (T):T d≤S.sample q d T:=by simpa using S.low_le_sample q d T d
lemma sample_mono:Monotone (S.sample q d) :=
  fun _ _ h=>iSup_mono fun w=>Hom.map_mono _ (h w)
lemma low_sample {e} (h:e≤d) (T) :
    (S.low q e d).map (S.sample q d T)=S.sample q e T:=by
  simp only [sample,Hom.map_iSup,← Hom.comp_map,S.low_low q h]
lemma lowAct_sample {f:D.R} (hf:f.Good D.n) {c} (hc:f.cost D.n≤c)
    (h:∀ w,(S.send f w (w+c)).map (T w)≤U (w+c)) :
    (S.lowAct q d f).map (S.sample q d T)≤S.sample q d U:=by
  rw [sample,Hom.map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map,← S.low_send q d hf (add_le_add_right hc w),Hom.comp_map]
  exact (Hom.map_mono _ (h w)).trans (S.low_le_sample ..)
variable {S}
lemma Module.stable_sample {f:D.R} (h:S.Module T) (hf:f.Good D.n) (hsc:f.Scalar) :
    (S.lowAct q d f).Stable (S.sample q d T) :=
  S.lowAct_sample q d hf le_rfl (fun _=>h hf hsc le_rfl)
lemma Neutral.sample (h:S.Neutral T):(S.V d).Neutral (S.sample q d T) :=
  (S.neutral d).iSup fun w=>(S.neutral w).map (S.neutral d) (S.low_integral q d w) (h w)
lemma Module.mono_low (h:S.Module T) :
    Monotone fun w=>(S.low q d w).map (T w):=by
  intro v w hw
  dsimp only
  rw [← S.low_prefix q d hw,Hom.comp_map]
  exact Hom.map_mono _ (h.one hw)
variable {d}
variable (S)
lemma len_low (hd:0≤d) (T:S.Sections) {v w} (hw:v+d=w) :
    len ((S.low q d w).map (T w)) =
      len (T w) - len ((S.send (D.pow q d) v w).comap (T w)):=by
  rw [Hom.len_map,gap_eq,S.low_ker q hd,show w-d=v by linarith,inf_comm,
    ← Hom.map_comap,Hom.len_map_of_injective (S.send_pow_inj q hd hw.le)]
end Square
namespace Tape
variable (t:Tape S) [t.Register] (q:Nat.Primes) {d:ℝ}
lemma len_sample_le (hd:0≤d) (h:S.Module T) :
    len (S.sample q d T)≤d*len (t.generic T):=by
  refine rank_iSup_le (h.mono_low q d) (fun w=>(t.slope_generic h).lower hd ?_)
  filter_upwards [eventually_ge_atTop w] with v hv
  rw [add_comm, ← le_sub_iff_add_le]
  refine (len_mono (h.mono_low q d (show w≤v+d by linarith))).trans ?_
  rw [S.len_low q hd T rfl]
  exact sub_le_sub_left (len_mono ((Hom.gc ..).mp (h.pow q hd le_rfl))) _
lemma len_low_sat (hd:0≤d) (X v) :
    len ((S.low q d (v+d)).map (t.sat X (v+d)))=len (t.sat X (v+d)) - len (t.sat X v):=by
  rw [S.len_low q hd _ rfl,t.comap_sat_scalar' (D.good_pow q hd) (D.scalar_pow ..)
    (D.pow_ne_zero q d) (D.wc_pow q hd le_rfl)]
lemma len_sample_sat (hd:0≤d) (X) :
    len (S.sample q d (t.sat X))=d*len (t.generic (t.sat X)):=by
  refine (t.len_sample_le q hd (t.sat_module X)).antisymm
    ((t.slope_generic (t.sat_module X)).upper hd (.of_forall fun v => ?_))
  rw [add_comm (len _), ← sub_le_iff_le_add, ← t.len_low_sat q hd]
  exact len_mono (S.low_le_sample ..)
lemma lowAct_sample_sat (d) {f:D.R} (hf:f.Good D.n) {X Y}
    (h:(t.act f).map X≤Y) :
    (S.lowAct q d f).map (S.sample q d (t.sat X))≤S.sample q d (t.sat Y) :=
  S.lowAct_sample q d hf le_rfl fun _=>t.map_sat_le' hf le_rfl h
omit [t.Register] in
lemma sample_sat_mono (d):Monotone (fun X=>S.sample q d (t.sat X)) :=
  (S.sample_mono q d).comp t.sat_mono
lemma len_sat_increment {a b} (h:a≤b) (X) :
    len (t.sat X b)≤len (t.sat X a)+(b - a)*len X:=by
  obtain ⟨d,hd,rfl⟩:=exists_nonneg_add_of_le h
  let q:Nat.Primes:=⟨2,Nat.prime_two⟩
  rw [add_sub_cancel_left,add_comm (len _), ← sub_le_iff_le_add, ← t.len_low_sat q hd]
  refine (len_mono (S.low_le_sample ..)).trans ?_
  rw [t.len_sample_sat q hd]
  exact mul_le_mul_of_nonneg_left (len_mono (t.generic_sat_le' _)) hd
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum
variable {S:FinSum D} {B:S.tape.Hist} {X:S.tape.Cut} {a w:ℝ}
open Topology
lemma heavy (H:S.Valid B) (hx:S.Fine X) :
    ∃ (m:ℕ→Move D.K S.tape.Cut) (a:ℕ→ℝ) (Y:ℕ→S.tape.Cut) (d:ℕ→ℝ),
      Tendsto Y atTop (𝓝 X)∧Tendsto a atTop atTop∧Tendsto d atTop (𝓝 (S.tape.deg B X)) ∧
      ∀ i,(m i).X=X∧S.Valid (m i :: B)∧S.Fine (Y i) ∧
        Y i=S.tape.hn (m i :: B) (a i)∧d i≤S.tape.deg (m i :: B) (Y i):=by
  let a:=fun i:ℕ=>(i:ℝ)+1
  have ha:Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose m e k c using fun i =>
    D.exists_active X (c:=a i+a i*a i) (by unfold a;positivity)
  let Y:=fun i=>S.tape.hn (m i :: B) (a i)
  have h (i):=Tape.heavy (show S.tape.Small (m i).X from (e i).symm ▸ hx.small)
    (S.tape.opt_hn (m i :: B) (a i)) (by simp [a]) (c i).ge
  simp only [e] at h
  have hd:Tendsto (fun i => -S.tape.deg B X/a i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha
  refine ⟨m,a,Y,(fun i=>S.tape.deg B X - (-S.tape.deg B X/a i)),?_,ha,?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _=>dist_nonneg) (fun i=>(h i).1) ?_
    simpa using hd.const_mul 2
  · simpa using hd.const_sub (S.tape.deg B X)
  · intro i
    have j:=H.cons (m:=m i) (k i) ((e i).symm ▸ hx)
    exact ⟨e i,j,j.fine_hn _,rfl,(h i).2⟩
lemma Fine.ev_sat (hx:S.Fine X) (s w) :
    (S.ev s w).map (S.tape.sat X w)≤S.view s X:=by
  obtain ⟨m,a,Y,_,hY,ha,_,h⟩:=S.heavy S.valid_nil hx
  refine ge_of_tendsto ((S.tie.continuousOn s _ hx.good).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hY,Eventually.of_forall fun i=>(h i).2.2.1.good⟩)) ?_
  filter_upwards [ha.eventually (eventually_ge_atTop w)] with i hi
  obtain ⟨e,H,_,k,-⟩:=h i
  change _≤S.view s (Y i)
  rw [k,← e,← S.tape.sec_nil]
  exact ((S.ev s w).map_mono (S.tape.sol_cons H.small.head [] w)).trans
    ((S.tie.ev_le H.active H.good s w).trans
      ((S.tie.view_le_view s (H.fine_hn w).good (H.fine_hn (a i)).good).mpr
        (S.tape.hn_mono _ hi)))
lemma Fine.ev_sec (hx:S.Fine X) (B s w) :
    (S.ev s w).map (S.tape.sec B X w)≤S.view s X :=
  ((S.ev s w).map_mono (S.tape.sec_le_sat B X w)).trans (hx.ev_sat s w)
lemma Valid.sec_kernel (H:S.Valid B) (hx:S.Fine X) (s w) :
    len (S.tape.sec B X w⊓(S.ev s w).ker)=len (S.tape.sec B X (w - s.val.width)):=by
  obtain ⟨m,a,Y,_,hY,ha,_,h⟩:=S.heavy H hx
  have k (w):Tendsto (fun i=>S.tape.sol (m i :: B) w) atTop (𝓝 (S.tape.sec B X w)):=by
    have k:=S.tape.tendsto_sec_gap B w hY
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg) ?_ k)
    filter_upwards [ha.eventually (eventually_ge_atTop w)] with i hi
    obtain ⟨e,H,_,he,-⟩:=h i
    have lo:S.tape.sec B X w≤S.tape.sol (m i :: B) w :=
      e ▸ S.tape.sol_cons H.small.head B w
    have up:S.tape.sol (m i :: B) w≤S.tape.sec B (Y i) w:=by
      rw [he]
      exact le_inf (S.tape.sol_anti _ B w) ((S.tape.opt_hn ..).sol_le_sat hi)
    rw [dist_eq_d1,d1_eq,gap_eq_zero.mpr lo,add_zero]
    exact gap_mono_left up _
  exact tendsto_nhds_unique_of_eventuallyEq ((k w).inf_nhds tendsto_const_nhds).len (k _).len
    (Eventually.of_forall fun i=>S.tie.ev_kernel (h i).2.1.active (h i).2.1.good s w)
lemma Valid.len_ev_sec (H:S.Valid B) (hx:S.Fine X) (s w) :
    len ((S.ev s w).map (S.tape.sec B X w)) =
      len (S.tape.sec B X w) - len (S.tape.sec B X (w - s.val.width)):=by
  rw [← H.sec_kernel hx,eq_sub_iff_add_eq]
  exact (S.ev s w).rank _
lemma Valid.ev_sec_opt (H:S.Valid B) (hx:S.Fine X)
    (h:S.tape.Opt B a X) (s:S.menu) (hw:a+s.val.width≤w) :
    (S.ev s w).map (S.tape.sec B X w)=S.view s X:=by
  refine eq_of_len_eq (hx.ev_sec B s w) ?_
  rw [H.len_ev_sec hx,h.len_sec (by linarith [s.val.width_pos]:a≤w),
    h.len_sec (le_sub_iff_add_le.mpr hw),S.tie.len_view s hx.good]
  ring
lemma Valid.tendsto_ev_sec (H:S.Valid B) (hx:S.Fine X) (s) :
    Tendsto (fun w=>(S.ev s w).map (S.tape.sec B X w)) atTop (𝓝 (S.view s X)):=by
  have k:=S.tape.sec_growth B hx.small
  have l:=(k.comp (tendsto_atTop_add_const_right _ (-s.val.width) tendsto_id)).sub k
  rw [sub_self] at l
  refine tendsto_iff_dist_tendsto_zero.mpr (l.congr (fun w => ?_))
  rw [dist_rank_of_le (hx.ev_sec B s w),H.len_ev_sec hx,S.tie.len_view s hx.good]
  simp only [Function.comp_apply,id_eq,← sub_eq_add_neg];ring
lemma Valid.iSup_ev_sec (H:S.Valid B) (hx:S.Fine X) (s) :
    (⨆ w,(S.ev s w).map (S.tape.sec B X w))=S.view s X :=
  le_antisymm (iSup_le (hx.ev_sec B s)) (le_of_tendsto' (H.tendsto_ev_sec hx s) (le_iSup _))
lemma Fine.iSup_ev_sat (hx:S.Fine X) (s) :
    (⨆ w,(S.ev s w).map (S.tape.sat X w))=S.view s X:=by
  simpa using S.valid_nil.iSup_ev_sec hx s
lemma Fine.res_view (hx:S.Fine X) {s t:S.menu} (h:t.val.Thin s.val) :
    (S.res s t).map (S.view s X)=S.view t X:=by
  rw [← hx.iSup_ev_sat, ← hx.iSup_ev_sat,Stage.Obj.Hom.map_iSup]
  simp only [← Stage.Obj.Hom.comp_map,S.res_ev h]
lemma Good.res_view (hx:S.Good X) {s t:S.menu} (h:t.val.Thin s.val) :
    (S.res s t).map (S.view s X)=S.view t X:=by
  obtain ⟨F,hF,kF⟩:=mem_closure_iff_seq_limit.mp hx.dense
  have k s:=(S.tie.continuousOn s _ hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨kF,Eventually.of_forall fun i=>(hF i).good⟩)
  exact tendsto_nhds_unique_of_eventuallyEq (((S.res s t).continuous_map.tendsto _).comp (k s))
    (k t) (Eventually.of_forall fun i=>(hF i).res_view h)
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
@[simp] theorem score_lo (B):b.score B b.lo=0:=by simp [score]
lemma score_hi_nil : -(b.δ*b.mass)≤b.score [] b.hi:=by
  simp only [score,mass,wt,List.nil_append]
  linear_combination b.opt_hi.bound b.fine_lo.small
variable {b} {X Y:S.tape.Cut} {B:S.tape.Hist} {m:Move D.K S.tape.Cut}
lemma Fine.score_nil_nonpos (hx:b.Fine X):b.score [] X≤0:=by
  simp only [score,wt,List.nil_append]
  linear_combination b.opt_lo.bound hx.cut.small
lemma Good.score_le (hx:b.Good X) (B):b.score B X≤b.score [] X:=add_le_add (S.tape.rel_deg_append_le b.fine_lo.adm hx.cut.adm hx.lo B b.H) le_rfl
lemma Fine.score_nonpos (hx:b.Fine X) (B):b.score B X≤0 :=
  (hx.good.score_le B).trans hx.score_nil_nonpos
lemma Good.score_lower (hx:b.Good X) (B:S.tape.Hist) :
    b.score [] X - B.cost*b.wt X≤b.score B X:=by
  simp only [score,wt,List.nil_append]
  linear_combination S.tape.le_rel_deg_append b.fine_lo.adm hx.cut.adm hx.lo B b.H
lemma score_hi_cons (hm:b.Good m.X) (B) :
    b.score (m :: B) b.hi=b.score B b.hi - m.cost*(b.mass - b.wt m.X):=by
  unfold score mass wt
  rw [List.cons_append,S.tape.deg_cons_of_le b.fine_lo.adm hm.cut.adm hm.lo,
      S.tape.deg_cons_of_ge b.fine_hi.adm hm.cut.adm hm.hi]
  ring
lemma count_nonneg (hx:b.lo≤X) (B w):0≤b.count B X w :=
  sub_nonneg.mpr (len_mono (S.tape.sec_mono _ hx _))
lemma count_le_value (hx:X≤b.hi) (B w):b.count B X w≤b.value B w :=
  sub_le_sub (len_mono (S.tape.sec_mono _ hx _)) le_rfl
variable (b) in
lemma value_nonneg (B w):0≤b.value B w:=count_nonneg b.le B w
namespace Valid
variable (k:b.Valid B) {v w:ℝ}
include k
lemma opt_lo:S.tape.Opt (B ++ b.H) b.a b.lo:=by
  induction B with
  | nil=>exact b.opt_lo
  | cons m B ih =>
    rw [List.cons_append]
    exact (ih k.tail).cons_le k.head.cut.adm k.head.lo
lemma opt_hi:S.tape.Opt (B ++ b.H) (b.a+b.δ+B.cost) b.hi:=by
  induction B with
  | nil=>simpa using b.opt_hi
  | cons m B ih =>
    rw [List.cons_append,History.cost_cons,add_comm m.cost,← add_assoc]
    exact (ih k.tail).cons_ge k.head.cut.adm k.head.hi
lemma sec_lo:S.tape.sec (B ++ b.H) b.lo=S.tape.sec b.H b.lo:=by
  induction B with
  | nil=>rfl
  | cons m B ih =>
    rw [List.cons_append,S.tape.sec_cons_of_le k.head.cut.small k.head.lo,ih k.tail]
lemma count_zero (hx:b.lo≤X) (hw:w≤0):b.count B X w=0:=by
  refine le_antisymm ?_ (count_nonneg hx B w)
  rw [count,k.opt_lo.sec_eq (by linarith:b.a+w≤b.a)]
  exact sub_nonpos.mpr (len_mono (S.tape.sec_le_sol ..))
lemma count_slope (hx:b.Fine X) (hv:0≤v) (h:v≤w) :
    b.count B X w≤b.count B X v+(w - v)*b.wt X:=by
  rw [count,count,wt,k.opt_lo.len_sec (w:=b.a+w) (by linarith),
    k.opt_lo.len_sec (w:=b.a+v) (by linarith)]
  linear_combination S.tape.len_sec_le (B ++ b.H) hx.cut.small (add_le_add le_rfl h :
    b.a+v≤b.a+w)
lemma count_upper (hx:b.Fine X) (w):b.count B X w ≤ max w 0*b.wt X:=by
  rcases le_total 0 w with h|h
  · simpa [max_eq_left h,k.count_zero hx.lo le_rfl] using k.count_slope hx le_rfl h
  · rw [k.count_zero hx.lo h,max_eq_right h,zero_mul]
lemma count_lower (hx:b.Fine X) (w) :
    b.score B X+max w 0*b.wt X≤b.count B X w:=by
  rcases le_total 0 w with h|h
  · unfold score wt
    rw [max_eq_left h,count,k.opt_lo.len_sec (w:=b.a+w) (by linarith)]
    linear_combination S.tape.le_len_sec (B ++ b.H) hx.cut.small (b.a+w)
  · rw [max_eq_right h,zero_mul,add_zero]
    exact (hx.score_nonpos B).trans (count_nonneg hx.lo B w)
lemma value_upper (w):b.value B w ≤ max w 0*b.mass :=
  k.count_upper b.fine_high w
lemma value_final (hw:b.δ+B.cost≤w) :
    b.value B w=b.score B b.hi+w*b.mass:=by
  have:0≤w:=(add_nonneg b.δ_nonneg B.cost_nonneg).trans hw
  unfold value count score mass wt
  rw [k.opt_hi.len_sec (w:=b.a+w) (by linarith),k.opt_lo.len_sec (w:=b.a+w) (by linarith)]
  ring
lemma hit (hw:0≤w) :
    ∃ X,b.Fine X∧b.value B w=b.score B X+w*b.wt X ∧
      S.tape.sec (B ++ b.H) X (b.a+w)=S.tape.sec (B ++ b.H) b.hi (b.a+w):=by
  rcases le_or_gt (b.δ+B.cost) w with h|h
  · exact ⟨_,b.fine_high,k.value_final h,rfl⟩
  · have l:b.a≤b.a+w:=by linarith
    have u:b.a+w<b.a+b.δ+B.cost:=by linarith
    refine ⟨_,⟨k.opt_lo.le_hn.trans (S.tape.hn_mono _ l),k.opt_hi.hn_le u,
      k.append.fine_hn _⟩,?_,?_⟩
    · rw [value,count,k.opt_hi.sec_eq u.le,k.opt_lo.len_sec l,
        ← (S.tape.opt_hn _ _).eq,score,wt]
      ring
    · rw [k.opt_hi.sec_eq u.le,(S.tape.opt_hn _ _).sec_eq le_rfl]
end Valid
variable (b) in
lemma value_nil_lower (w) :
    max w 0*b.mass - b.δ*b.mass≤b.value [] w:=by
  rw [sub_eq_neg_add]
  exact (add_le_add b.score_hi_nil le_rfl).trans (b.valid_nil.count_lower b.fine_high w)
end FinSum.Bin
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.Tape
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
variable {D:Script} {S:Square D} (t:Tape S) {T:S.Sections}
lemma span_mono' [t.Register] (h:S.Module T):Monotone (t.span T):=by
  intro u v huv
  obtain ⟨c,hc,rfl⟩:=exists_nonneg_add_of_le huv
  unfold span
  rw [← t.generic_prefix (S.module_gen T u) hc]
  refine t.generic_mono ((S.forward_gc ..).mpr ?_)
  rw [((S.module_gen T (u+c)).backward Op.good_one (show _≤c by simpa)).gen_le_iff,
    Square.backward,h.gen_self, ← Hom.gc]
  exact h.one huv
variable [t.Digits] {s d w:ℝ}
include t in
lemma gen_overlap (h:S.Module T) (hp:S.PrefixClosed T)
    (q) (hd:0≤d) (hw:s≤w) :
    (S.send 1 (s+d) (w+d)).map (S.gen T s (s+d)) ⊓
      (S.send (D.pow q d) w (w+d)).map (S.gen T s w) =
    (S.send (D.pow q d) s (w+d)).map (T s):=by
  rw [t.overlap q hd rfl hw le_rfl]
  congr 1
  apply le_antisymm
  · exact inf_le_right.trans ((Hom.comap_mono _ (h.gen_le s w)).trans_eq (hp hw))
  · rw [le_inf_iff,← Hom.gc,← Hom.gc]
    exact ⟨S.map_le_gen T (D.good_pow q hd) (D.scalar_pow ..) (D.wc_pow q hd le_rfl),
      S.map_le_gen T Op.good_one Op.scalar_one' (D.wc_one hw)⟩
include t in
lemma len_gen_add (h:S.Module T) (hp:S.PrefixClosed T)
    (hd:0≤d) (hw:s≤w) :
    len (T s)+len (S.gen T s (w+d))=len (S.gen T s (s+d))+len (S.gen T s w):=by
  obtain ⟨e,he,rfl⟩:=exists_nonneg_add_of_le hw
  let q:Nat.Primes:=⟨2,Nat.prime_two⟩
  have l:=len_val ((S.send 1 (s+d) (s+e+d)).map (S.gen T s (s+d)))
    ((S.send (D.pow q d) (s+e) (s+e+d)).map (S.gen T s (s+e)))
  have hw':s+d ≤ s+e+d:=add_le_add_left hw d
  rw [t.gen_overlap h hp q hd hw,
    Hom.len_map_of_injective (S.send_pow_inj q hd hw'),
    ← S.gen_radix T q hd he (show s+e+d=s+d+e by ring),
    Hom.len_map_of_injective (S.send_one_inj hw'),
    Hom.len_map_of_injective (S.send_pow_inj q hd le_rfl)] at l
  exact l
variable [t.Register]
lemma len_gen' (h:S.Module T) (hp:S.PrefixClosed T) (hw:s≤w) :
    len (S.gen T s w)=len (T s)+(w - s)*len (t.span T s):=by
  obtain ⟨d,hd,rfl⟩:=exists_nonneg_add_of_le hw
  rw [add_sub_cancel_left,← sub_eq_iff_eq_add']
  have k:=t.slope_generic (S.module_gen T s)
  apply le_antisymm
  · exact k.lower hd ((eventually_ge_atTop s).mono fun x hx=>by
      linarith [t.len_gen_add h hp hd hx])
  · exact k.upper hd ((eventually_ge_atTop s).mono fun x hx=>by
      linarith [t.len_gen_add h hp hd hx])
lemma len_support' (h:S.Module T) (hp:S.PrefixClosed T) (s w) :
    len (T s)+(w-s)*len (t.span T s)≤len (T w):=by
  rcases le_total s w with hw|hw
  · rw [← t.len_gen' h hp hw]
    exact len_mono (h.gen_le s w)
  let d:=s-w
  have hd:0≤d:=sub_nonneg.mpr hw
  have hs:s ≤ s+d:=by simpa
  let q:Nat.Primes:=⟨2,Nat.prime_two⟩
  have l:=len_val ((S.send 1 s (s+d)).map (T s))
    ((S.send (D.pow q d) s (s+d)).map (T s))
  rw [t.len_overlap_sections q h hp hd (add_sub_cancel w s) hw le_rfl,
    Hom.len_map_of_injective (S.send_one_inj hs),
    Hom.len_map_of_injective (S.send_pow_inj q hd le_rfl)] at l
  have m:=len_mono (sup_le
    (S.map_le_gen T Op.good_one Op.scalar_one' (D.wc_one hs))
    (S.map_le_gen T (D.good_pow q hd) (D.scalar_pow ..) (D.wc_pow q hd le_rfl)))
  rw [t.len_gen' h hp hs] at m
  dsimp only [d] at l m
  linarith
namespace Proof
scoped instance generation:t.Generation where
  module_gen:=S.module_gen
  gen_le h:=h.gen_le
  gen_self h:=h.gen_self
  len_gen h hp:=t.len_gen' h hp
  len_support h hp:=t.len_support' h hp
  span_mono:=t.span_mono'
  gen_cover h _ _ hp _ _ _ hd:=S.gen_cover h hp hd
end Proof
end OAI.NumberTheory.RFS.Tape
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script}
variable [TapeTheory]
namespace Square
variable {S:Square D} {Good:S.tape.Cut→Prop}
  {view:∀ s,S.tape.Cut→(S.slot s).obj.Cut}
open Topology Filter
namespace Core
variable (H:S.Core Good view)
def widen (_:S.Core Good view) (s) (X) :=
  (Filter.map (view s) (𝓝[{X | Good X}] X)).lim
include H
lemma tendsto_widen (s) {F:ℕ→S.tape.Cut} {X}
    (h:∀ i,Good (F i)) (k:Tendsto F atTop (𝓝 X)) :
    Tendsto (fun i=>view s (F i)) atTop (𝓝 (H.widen s X)):=by
  have hn:Tendsto F atTop (𝓝[{X | Good X}] X) :=
    tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall h⟩
  have:=hn.neBot
  exact Tendsto.comp ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
    (H.lipschitzOn s).uniformContinuousOn inf_le_right).le_nhds_lim hn
lemma widen_eq (s) {X} (h:Good X):H.widen s X=view s X :=
  tendsto_nhds_unique (H.tendsto_widen s (fun _=>h) tendsto_const_nhds) tendsto_const_nhds
lemma wideCore :
    S.Core (fun X=>X∈closure {Y | Good Y}) H.widen where
  adm:=fun h=>closure_minimal (fun _=>H.adm) S.tape.isClosed_adm h
  bot:=subset_closure H.bot
  top:=subset_closure H.top
  grade hx hy T h:=by
    obtain ⟨F,hF,kF⟩:=mem_closure_iff_seq_limit.mp hx
    obtain ⟨G,hG,kG⟩:=mem_closure_iff_seq_limit.mp hy
    have k i:=H.grade (hF i) (hG i) h
    exact ⟨mem_closure_iff_seq_limit.mpr ⟨_,fun i=>(k i).1,
      kF.inf_nhds (((S.tape.act T).continuous_comap.tendsto _).comp kG)⟩,
      mem_closure_iff_seq_limit.mpr ⟨_,fun i=>(k i).2,
      (((S.tape.act T).continuous_map.tendsto _).comp kF).sup_nhds kG⟩⟩
  show_grade s _ _ hx hy T h:=by
    obtain ⟨F,hF,kF⟩:=mem_closure_iff_seq_limit.mp hx
    obtain ⟨G,hG,kG⟩:=mem_closure_iff_seq_limit.mp hy
    have k i:=H.grade (hF i) (hG i) h
    have e i:=H.show_grade s (hF i) (hG i) h
    have fx:=H.tendsto_widen s hF kF
    have gy:=H.tendsto_widen s hG kG
    constructor
    · exact tendsto_nhds_unique_of_eventuallyEq (H.tendsto_widen s (fun i=>(k i).1)
        (kF.inf_nhds (((S.tape.act T).continuous_comap.tendsto _).comp kG)))
        (fx.inf_nhds ((((S.slot s).vert T).continuous_comap.tendsto _).comp gy))
        (Eventually.of_forall fun i=>(e i).1)
    · exact tendsto_nhds_unique_of_eventuallyEq (H.tendsto_widen s (fun i=>(k i).2)
        ((((S.tape.act T).continuous_map.tendsto _).comp kF).sup_nhds kG))
        (((((S.slot s).vert T).continuous_map.tendsto _).comp fx).sup_nhds gy)
        (Eventually.of_forall fun i=>(e i).2)
  split s _ hx:=by
    obtain ⟨F,hF,kF⟩:=mem_closure_iff_seq_limit.mp hx
    exact (S.slot s).closed_split.mem_of_tendsto (H.tendsto_widen s hF kF)
      (Eventually.of_forall fun i=>H.split s (hF i))
  len_branch s σ _ hx:=by
    obtain ⟨F,hF,kF⟩:=mem_closure_iff_seq_limit.mp hx
    exact tendsto_nhds_unique_of_eventuallyEq
      ((((S.slot s).continuous_branch σ).tendsto _).comp (H.tendsto_widen s hF kF)).len
      (kF.len.const_mul _) (Eventually.of_forall fun i=>H.len_branch s σ (hF i))
  cal_branch s σ _ hx:=by
    obtain ⟨F,hF,kF⟩:=mem_closure_iff_seq_limit.mp hx
    exact (S.slot s).closed_cal.mem_of_tendsto
      ((((S.slot s).continuous_branch σ).tendsto _).comp (H.tendsto_widen s hF kF))
      (Eventually.of_forall fun i=>H.cal_branch s σ (hF i))
end Core
namespace Dense
variable (H:S.Dense Good view)
include H
private lemma regular {B:S.tape.Hist} (ha:B.Active)
    (hb:B.On fun X=>X∈closure {Y | Good Y})
    {w} (hw:0≤w) (hr:S.tape.Regular B w) :
    S.tape.hn B w∈closure {Y | Good Y} ∧
      ∀ s,(S.ev s w).map (S.tape.sol B w)≤H.widen s (S.tape.hn B w):=by
  obtain ⟨f,hf,kf⟩:=S.tape.exists_approx (fun _=>H.adm) hb
  choose F hF kF e using fun i =>
    H.hits ((History.at_instCut ..).mpr ha) (kf i) w hw
  have k:=hf.tendsto_opt hr (Eventually.of_forall kF)
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨F,hF,k⟩,fun s => ?_⟩
  exact le_of_tendsto_of_tendsto'
    (((S.ev s w).continuous_map.tendsto _).comp (hf.tendsto_sol w))
    (H.tendsto_widen s hF k) (fun i=>e i s)
private lemma all_delays {B:S.tape.Hist} (ha:B.Active)
    (hb:B.On fun X=>X∈closure {Y | Good Y}) (w) :
    S.tape.hn B w∈closure {Y | Good Y} ∧
      ∀ s,(S.ev s w).map (S.tape.sol B w)≤H.widen s (S.tape.hn B w):=by
  rcases lt_or_ge w 0 with hw | hw
  · rw [S.tape.hn_bot B hw,S.bot_V hw.le (S.tape.sol B w)]
    exact ⟨subset_closure H.bot,by simp⟩
  obtain ⟨v,hv,kv,hr⟩:=S.tape.exists_regular_chain B w
  have h i:=H.regular ha hb (hw.trans (kv i).le) (hr i)
  have k:=(S.tape.hn_right B w).comp hv
  have hx:=isClosed_closure.mem_of_tendsto k (Eventually.of_forall fun i=>(h i).1)
  refine ⟨hx,fun s=>ge_of_tendsto ((H.wideCore.continuousOn s _ hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨k,Eventually.of_forall fun i=>(h i).1⟩)) ?_⟩
  refine Eventually.of_forall fun i=>le_trans ?_ ((h i).2 s)
  rw [← S.ev_send_one s (kv i).le,Obj.Hom.comp_map]
  exact (S.ev s _).map_mono ((S.tape.module_sol B).one (kv i).le)
lemma tie:S.Tie (fun X=>X∈closure {Y | Good Y}) H.widen where
  toCore:=H.wideCore
  ev_kernel ha hb s w:=by
    obtain ⟨f,hf,kf⟩:=S.tape.exists_approx (fun _=>H.adm) hb
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hf.tendsto_sol w).inf_nhds tendsto_const_nhds).len (hf.tendsto_sol _).len
      (Eventually.of_forall fun i=>H.ev_kernel ((History.at_instCut ..).mpr ha) (kf i) s w)
  closed:=isClosed_closure
  dense:=fun h=>by
    refine closure_mono ?_ h
    exact fun _ k=>⟨subset_closure k,H.small k⟩
  good_hn ha hb w:=(H.all_delays ha hb w).1
  ev_le ha hb s w:=(H.all_delays ha hb w).2 s
abbrev fold:FinSum D where
  toSquare:=S
  Good X:=X∈closure {Y | Good Y}
  view:=H.widen
  tie:=H.tie
lemma fine {X} (h:Good X):H.fold.Fine X :=
  ⟨subset_closure h,H.small h⟩
lemma view_eq (s) {X} (h:Good X):H.fold.view s X=view s X :=
  H.widen_eq s h
end Dense
end Square
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
lemma price_motion {D:Script} {S:Square D} (t:Tape S) [t.Valid] [FlagTheory.{1}]
    (g:Gate) (B:t.Hist) :
    t.price (B.instCut (t.motion g))=gateAct t.motion g (t.price B):=by
  refine cut_ext fun _ => ?_
  rw [cut_gateAct,cut_price,cut_price,t.hn_motion]
end OAI.NumberTheory.RFS.Tape
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
lemma good_lo:P.Good P.lo:=fun i=>(P.b i).good_lo
lemma good_hi:P.Good P.hi:=fun i=>(P.b i).good_hi
@[simp] theorem valid_nil:P.Valid []:=⟨History.at_nil _,History.on_nil _⟩
@[simp] theorem cost_run (B i):(P.run B i).cost=B.cost :=
  History.cost_instCut ..
variable {P} {X Y:P.Cuts} {B:P.Hist} {m:Move D.K P.Cuts}
lemma Bounded.good (h:P.Bounded X):P.Good X:=fun i=>(h.fine i).good
lemma Good.inf (h:P.Good X) (k:P.Good Y):P.Good (X⊓Y) :=
  fun i=>(h i).inf (k i)
lemma Good.sup (h:P.Good X) (k:P.Good Y):P.Good (X⊔Y) :=
  fun i=>(h i).sup (k i)
namespace Valid
lemma head (h:P.Valid (m :: B)):P.Bounded m.X:=h.bounded.head
lemma tail (h:P.Valid (m :: B)):P.Valid B :=
  ⟨h.active.tail,h.bounded.tail⟩
lemma run (h:P.Valid B) (i):(P.b i).Valid (P.run B i) :=
  ⟨(History.at_instCut ..).mpr h.active,
    (History.on_instCut ..).mpr (h.bounded.imp fun _ hx=>hx.fine i)⟩
end Valid
end Pack
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
structure Lift (S:Square D) where
  lift:P.Cuts→S.tape.Cut
  len_lift {X} (h:P.Good X):Tendsto (P.wt X) ultra (𝓝 (P.m*len (lift X)))
  lift_lo:lift P.lo = ⊥
  lift_hi:lift P.hi = ⊤
  lift_inf {X Y} (h:P.Good X) (k:P.Good Y):lift (X⊓Y)=lift X⊓lift Y
  lift_sup {X Y} (h:P.Good X) (k:P.Good Y):lift (X⊔Y)=lift X⊔lift Y
  lift_gate {X} (h:P.Good X) (g) :
    lift (fun i=>((P.S i.1).tape.act (Op.gate (P.e g))).map (X i)) =
      (S.tape.act (Op.gate g)).map (lift X)
  sp {X} (h:P.Good X) (k:∀ i,(P.S i.1).tape.Sp (X i)):S.tape.Sp (lift X)
  deg {X} (h:P.Bounded X) {B} (k:P.Valid B) :
    ∃ c,Tendsto (P.score B X) ultra (𝓝 c) ∧
      c≤P.m*S.tape.deg (B.instCut lift) (lift X)
  value {B} (k:P.Valid B) (w) :
    Tendsto (P.value B w) ultra (𝓝 (P.m*len (S.tape.sol (B.instCut lift) w)))
structure Transfer (S:FinSum D) extends P.Lift S.toSquare where
  fine {X} (h:P.Bounded X):S.Fine (lift X)
  fee {f:Fee D} (h:f.Valid S.menu) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ n in ultra,P.m*S.fee f≤P.credits f n+ε
end Pack
class RebuildTheory:Prop where
  rebuild {D:Script} (P:Pack D) {M:Menu} (h:P.Fits M) :
    ∃ S:FinSum D,S.menu=M∧Nonempty (P.Transfer S)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
namespace WC.Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} (A:W.Bundle)
def drop (L:A.Bases) (X:A.obj.Cut) :=
  ∑ᶠ u,wt u*(A.red u X).idx (A.base u) (L u)
lemma deg_drop (L:A.Bases) (h:∀ᶠ u in cofinite,L u=A.base u) (X) :
    A.deg X=(A.modify L h).deg X + ↑(A.drop L X) :=
  ((A.modify L h).deg_modify A.base (h.mono (fun _ h=>h.symm)) X)
lemma price_drop (L:A.Bases) (h:∀ᶠ u in cofinite,L u=A.base u)
    {X} (hx:A.Good X) :
    A.price X=(A.modify L h).price X+A.drop L X:=by
  have h':(A.modify L h).Good X:=A.good_modify.mpr hx
  apply price_eq
  rw [deg_drop A L h,h'.price,WithBot.coe_add]
@[simp] theorem drop_base (X):A.drop A.base X=0:=by simp [drop]
lemma drop_finite (L:A.Bases) (h:∀ᶠ u in cofinite,L u=A.base u) (X) :
    Function.HasFiniteSupport (fun u=>wt u*(A.red u X).idx (A.base u) (L u)) :=
  show ∀ᶠ u in cofinite,_=0 from h.mono fun u hu=>by rw [hu,Sub.idx_self,mul_zero]
lemma drop_add (L K:A.Bases)
    (h:∀ᶠ u in cofinite,L u=A.base u)
    (k:∀ᶠ u in cofinite,K u=A.base u) (X) :
    A.drop L X+(A.modify L h).drop K X=A.drop K X:=by
  rw [drop,drop,drop, ← finsum_add_distrib (A.drop_finite L h X)
    ((A.modify L h).drop_finite K ((k.and h).mono (fun _ h=>h.1.trans h.2.symm)) X)]
  refine finsum_congr (fun u => ?_)
  rw [← mul_add];exact congrArg _ ((A.red u X).idx_add ..)
lemma drop_sum (L:A.Bases) (s:Finset V) (h:∀ u∉s,L u=A.base u) (X) :
    A.drop L X = ∑ u∈s,wt u*(A.red u X).idx (A.base u) (L u):=by
  refine finsum_eq_sum_of_support_subset _ (fun u hu => ?_)
  by_contra hn
  exact hu (by simp [h u hn])
lemma drop_nonneg {L} (h:L≤A.base) (X):0≤A.drop L X :=
  finsum_nonneg fun u=>mul_nonneg (W.pos u).le (Sub.idx_nonneg _ (h u))
end WC.Bundle
variable {D:Script} [TapeTheory]
namespace Square
variable (S:Square D)
  (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut)
  (B:S.tape.Hist) (s:S.menu)
def paid:=((S.slot s).can 0).drop (S.basesWith view B s)
lemma price_paid (w) {X} (hx:(S.slot s).Good X) :
    ((S.slot s).can w).price X =
      (S.chargedWith view B s w).price X+S.paid view B s X :=
  ((S.slot s).can w).price_drop _ (S.bases_fin view B s) (hx.can w)
@[simp] theorem paid_nil (X):S.paid view [] s X=0 :=
  ((S.slot s).can 0).drop_base X
variable (m:Move D.K S.tape.Cut)
lemma bases_cons (u) :
    S.basesWith view (m :: B) s u =
      if u.1=m.v.1 then
        ((S.slot s).red u (S.guard view s m u)).part (S.basesWith view B s u)
          ((S.slot s).shift u m.d (S.basesWith view B s u))
      else S.basesWith view B s u:=rfl
def bite :=
  (S.chargedWith view B s 0).drop (S.basesWith view (m :: B) s)
lemma paid_cons (X) :
    S.paid view (m :: B) s X=S.paid view B s X+S.bite view B s m X :=
  (((S.slot s).can 0).drop_add _ _ (S.bases_fin view B s) (S.bases_fin view (m :: B) s) X).symm
lemma bite_eq (X) :
    S.bite view B s m X =
      ∑ u∈D.fiber m.v.1,D.wt u*((S.slot s).red u X).idx
        (S.basesWith view B s u) (S.basesWith view (m :: B) s u) :=
  (S.chargedWith view B s 0).drop_sum (S.basesWith view (m :: B) s)
    (D.fiber m.v.1) (fun u hu=>by
      rw [S.bases_cons,ite_eq_right ((D.mem_fiber _ _).not.mp hu)]) X
lemma price_bite (w) {X} (hx:(S.slot s).Good X) :
    (S.chargedWith view B s w).price X =
      (S.chargedWith view (m :: B) s w).price X+S.bite view B s m X:=by
  have h:=(S.price_paid view B s w hx).symm.trans (S.price_paid view (m :: B) s w hx)
  rw [paid_cons] at h
  linarith only [h]
namespace Current
variable {Good:S.tape.Cut→Prop}
variable {S view B} (H:S.Current Good view B)
include H
lemma bases_cons_le:S.basesWith view (m :: B) s≤S.basesWith view B s:=by
  intro u
  rw [S.bases_cons]
  split
  · exact Sub.part_le _ (H.shift_pos s u m.nonneg)
  · exact le_rfl
lemma bases_le:S.basesWith view B s≤(S.slot s).base:=by
  induction B with
  | nil=>exact le_rfl
  | cons m B ih=>exact (H.tail.bases_cons_le s m).trans (ih H.tail)
lemma bite_nonneg (X):0≤S.bite view B s m X :=
  (S.chargedWith view B s 0).drop_nonneg (H.bases_cons_le s m) X
lemma restore (w) :
    (S.chargedWith view B s w).Integral ((S.slot s).can w) (S.slot s).obj.id :=
  ((S.slot s).can w).integral_shrink _ (S.bases_fin view B s) (H.bases_le s)
lemma drop_eq_paid (w) (L K:(S.slot s).Bases)
    (h:∀ᶠ u in cofinite,L u=(S.slot s).base u)
    (ha:∀ u:FinPlace D.K,Unram D.K u.1 →
      L u=(S.slot s).base u∧K u=S.basesWith view B s u)
    (hr:∀ u:FinPlace D.K, ¬ Unram D.K u.1→K u=L u) (X) :
    (((S.slot s).can w).modify L h).drop K X=S.paid view B s X:=by
  refine finsum_congr (fun u=>congrArg (D.wt u * ·) ?_)
  change ((S.slot s).red u X).idx (L u) (K u) =
    ((S.slot s).red u X).idx ((S.slot s).base u) (S.basesWith view B s u)
  by_cases hu:Unram D.K u.1
  · rw [(ha u hu).1,(ha u hu).2]
  · rw [hr u hu,H.bases_ram s hu,Sub.idx_self,Sub.idx_self]
end Current
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] [FlagTheory.{1}] (S:FinSum D)
structure Dose (p:Nat.Primes) where
  active:Unram D.K p
  g:Levels
  Q:VPlace D.K p→S.State
  supports (v):g.Supports (Q v)
  hi:g.hi=0
  cheap (v):Lives S.cheapLattice (Q v)
namespace Dose
variable {S} {p:Nat.Primes} (R:S.Dose p)
def hist:S.tape.Hist:=S.charges R.g R.Q
def price:S.State:=S.price R.Q
def quoteOn (s:S.menu):F (S.slot s).obj.Cut:=push (S.realize s) R.price
def Fixed (k:Gate):Prop:=∀ v,gateAct S.motion k (R.Q v)=R.Q v
lemma stored:S.Stored R.hist:=S.stored_charges R.g R.Q R.active
lemma valid:S.Valid R.hist where
  active:=R.stored.active
  fine:=(S.on_charges ..).mpr fun v _ =>
    (S.mem_cheapLattice.mp (R.cheap v _)).nice.toFine
lemma hist_at:R.hist.At (fun v=>v.1=p):=S.charges_at R.g R.Q
variable [BasicPriceTheory]
lemma cut_price (a:ℝ) :
    (cut R.price a:S.states).val=S.tape.hn R.hist (-a) :=
  S.cut_price R.active R.supports R.hi _
lemma nice_cut_price (a:ℝ):S.Nice (cut R.price a:S.states).val :=
  S.nice_cut_price R.active R.supports _
lemma cut_quoteOn (s:S.menu) (a:ℝ) :
    cut (R.quoteOn s) a=S.view s (S.tape.hn R.hist (-a)):=by
  rw [← R.cut_price]
  exact (S.embed_realize s).toPush.cut_push ..
lemma len_price:len R.price = ∑ v,v.weight*len (R.Q v) :=
  S.len_price R.active R.Q
lemma deg_top:S.tape.deg R.hist ⊤ = len R.price :=
  S.deg_charges_top R.active R.supports R.hi
end Dose
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology
namespace Script
variable (D:Script)
lemma exists_active_ne (p:Nat.Primes) :
    ∃ q,Unram D.K q∧q≠p :=
  ((cofinite_unram D.K).and (eventually_cofinite_ne p)).exists
def otherPrime (p:Nat.Primes):=(D.exists_active_ne p).choose
lemma unram_otherPrime (p):Unram D.K (D.otherPrime p) :=
  (D.exists_active_ne p).choose_spec.1
lemma otherPrime_ne (p):D.otherPrime p≠p :=
  (D.exists_active_ne p).choose_spec.2
end Script
variable [TapeTheory] [FlagTheory.{1}]
class PriceTheory:Prop extends BasicPriceTheory where
  diag {D:Script} (S:FinSum D) {p} (hp:Unram D.K p)
      {x:S.State} (hx:Lives S.cheapLattice x) :
    S.price (p:=p) (fun _=>x)=x
  asymptote {D:Script} (S:FinSum D) {p} (hp:Unram D.K p) (x:S.State) :
    Tendsto (fun t:ℝ=>dil t⁻¹ (S.price (p:=p) (fun _=>dil t x))) atTop (𝓝 x)
  inc {D:Script} (S:Model D) {p} (hp:Unram D.K p)
      {I J:Set ℕ} (h:Disjoint I J) (c d:VPlace D.K p→Chamber)
      (hc:∀ v,(c v).On I) (hd:∀ v,(d v).On J) :
    size (S.price (S.meter.eval ∘ c))^2 ≤
      pair (S.price (fun v=>cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (S.price (S.meter.eval ∘ c))
namespace Model
variable {D:Script} (S:Model D)
open Classical in
def budget (M:Menu) (b:Fee D):ℝ :=
  if b.Valid M then S.fee b else 0
lemma budget_valid {M} {b:Fee D} (h:b.Valid M):S.budget M b=S.fee b :=
  ite_eq_left h
lemma budget_invalid {M} {b:Fee D} (h:¬ b.Valid M):S.budget M b=0 :=
  ite_eq_right h
lemma budget_nonneg (M b):0≤S.budget M b:=by
  rw [budget]
  split
  · exact S.fee_nonneg b
  · exact le_rfl
variable [PriceTheory] {p:Nat.Primes}
lemma price_law (hp:Unram D.K p) :
    Ops.PriceLaw VPlace.weight S.meter (S.price (p:=p)) where
  zero:=S.price_zero hp
  lip:=S.dist_price_le hp
  mono:=S.price_mono hp
  cash:=S.price_shift hp
  trace:=S.len_price hp
  act Q g:=by
    unfold Meter.act
    rw [S.action]
    exact S.price_act hp Q g
  diag z:=PriceTheory.diag S.toFinSum hp (S.cheap_eval z)
def site (hp:Unram D.K p) (M:Menu) :
    Ops.Site (V:=VPlace D.K p) VPlace.weight (Fee D) where
  w_pos:=VPlace.weight_pos
  w_sum:=VPlace.sum_weight
  budget:=S.budget M
  budget_nonneg:=S.budget_nonneg M
  L:=S.states
  total_one:=S.total_states
  meter:=S.meter
  price:=S.price
  law:=S.price_law hp
  price_inc:=PriceTheory.inc S hp
  aux x:=S.price (p:=D.otherPrime p) fun _=>x
  aux_act x g:=(S.price_law (D.unram_otherPrime p)).act (fun _=>x) g
  aux_size:=S.size_price_const_le (D.unram_otherPrime p)
  aux_asymptote:=PriceTheory.asymptote S.toFinSum (D.unram_otherPrime p)
end Model
class OpsTheory:Prop extends PriceTheory where
  space {D:Script} {p} (hp:Unram D.K p) {M:Menu} (hc:Countable M) :
    Ops.Space (fun w:Requested D M=>w.val.site hp M)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} [TapeTheory] [FlagTheory.{1}] (S:FinSum D)
    {p:Nat.Primes} {g:Levels} {Q R:VPlace D.K p→S.State}
def pay (Q:VPlace D.K p→S.State) (x:S.State):ℝ :=
  ∑ v,v.weight*pair (Q v) x
lemma rel_charge_le (h:∀ v,g.Supports (Q v)) (k:∀ v,g.Supports (R v))
    (le:Q≤R) (H) {A B:S.states} (hAB:A≤B) :
    S.tape.deg (S.charges g Q ++ H) B - S.tape.deg (S.charges g Q ++ H) A ≤
      S.tape.deg (S.charges g R ++ H) B - S.tape.deg (S.charges g R ++ H) A:=by
  have hi:=S.rel_gain_le (fun v=>(h v).simple) (fun v=>(k v).simple)
    le H (S.adm A) (S.adm B) hAB
  linarith [S.gain_eq h H (S.adm A),S.gain_eq h H (S.adm B),
    S.gain_eq k H (S.adm A),S.gain_eq k H (S.adm B)]
lemma rel_clamp (h:∀ v,g.Supports (Q v)) {H} {A B X:S.states}
    (sat:S.gain Q H B≤S.pay Q (indic B))
    (ha:A≤X) (hb:X≤B) :
    let H':=(g.moves Q).instCut (fun W:S.states=>((W⊓B)⊔A).val) ++ H
    S.tape.deg (S.charges g Q ++ H) X - S.tape.deg (S.charges g Q ++ H) A ≤
      S.tape.deg H' X - S.tape.deg H' A:=by
  let l v (i:Fin g.n):S.states:=cut (Q v) (g i.succ)
  have anti v:Antitone (l v):=fun _ _ le =>
    antitone_cut _ (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr le))
  let q v:S.State:=g.flag (fun i=>l v i⊓B)
  let r v:S.State:=g.flag (fun i=>(l v i⊓B)⊔A)
  have cq v (i:Fin g.n):cut (q v) (g i.succ)=l v i⊓B :=
    g.cut_flag (fun _ _ e=>inf_le_inf (anti v e) le_rfl) _
  have cr v (i:Fin g.n):cut (r v) (g i.succ)=(l v i⊓B)⊔A :=
    g.cut_flag (fun _ _ e=>sup_le_sup (inf_le_inf (anti v e) le_rfl) le_rfl) _
  have sq v:g.Supports (q v):=g.supports_flag _
  have sr v:g.Supports (r v):=g.supports_flag _
  have qQ:q≤Q:=fun v=>(sq v).le (h v) (fun i=>by rw [cq];exact inf_le_left)
  have qr:q≤r:=fun v=>(sq v).le (sr v) (fun i=>by rw [cq,cr];exact le_sup_left)
  have e:S.pay Q (indic B)=S.pay q (indic B):=by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold indic
    rw [(h v).pair_ind_eq,(sq v).pair_ind_eq]
    simp only [cq,l,inf_assoc,inf_idem]
  have b:S.gain Q H B≤S.gain q H B :=
    sat.trans (e.trans_le (S.le_gain (fun v=>(sq v).simple) _ _))
  intro H'
  have he:H'=S.charges g r ++ H:=by
    unfold H'
    rw [g.instCut_moves Q (fun W:S.states=>((W⊓B)⊔A).val)]
    simp only [charges_eq,cr,l]
  rw [he]
  refine le_trans ?_ (S.rel_charge_le sq sr qr H ha)
  have k:=S.rel_charge_le sq h qQ H (bot_le (a:=A))
  simp only [CompleteSublattice.coe_bot,Tape.deg_bot] at k
  linarith [S.gain_eq h H (S.adm B),S.gain_eq sq H (S.adm B),
    S.rel_charge_le sq h qQ H hb]
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
abbrev depth:=QN 508500000
abbrev step:=(Q 508500000)⁻¹
abbrev limit:=Q 502950000
abbrev price:=Q 502925000
class Big (G:Scale):Prop where
  bound:receipt≤G
lemma tall {G:Scale} [Big G]:(Grow G.v (Slack 600000000) 1):=by (exact Grow.expand (SlackS_cmp 600000000).right Big.bound)
instance:Big receipt:=⟨le_rfl⟩
lemma precAcc:precision≤accuracy :=
  QS_strictMono.monotone (by decide:502900000≤503000000)
lemma accRec:accuracy≤receipt:=Player.lowSlack (by decide:503000000≤509999999) _
lemma precRec:precision≤receipt:=precAcc.trans accRec
lemma recQ {i:ℕ} (h:i≤509999999):receipt.Mod (Q i) :=
  Scale.Mod.mono (QS_cmp _).2 (Player.lowSlack h _)
lemma underQ {i j:ℕ} (h:i<j):Much (QS i).v 1 (Q j) :=
  (Q_gap h).shrink (QS_cmp _).1
lemma stepPos:0<step:=inv_pos.mpr (Q_pos _)
lemma stepSmall:accuracy.Tiny step :=
  (underQ (by decide:503000000<508500000)).invTiny
lemma stepMod {G:Scale} [Big G]:G.Mod step:=stepSmall.mod.mono (accRec.trans Big.bound)
lemma certMod {G:Scale} [Big G]:G.Mod certRadius :=
  (recQ (by decide:508000000≤509999999)).mono Big.bound
lemma limitMod:accuracy.Mod limit:=Scale.Mod.mono (QS_cmp _).2
  (QS_strictMono.monotone (by decide:502950000≤503000000))
lemma priceMod:accuracy.Mod price:=Scale.Mod.mono (QS_cmp _).2
  (QS_strictMono.monotone (by decide:502925000≤503000000))
lemma precPrice:Much precision.v 1 price :=
  underQ (by decide:502900000<502925000)
abbrev Track (p:Concert):=Lane p.I lanes
scoped instance (p:Concert):Testable (Track p) :=
  Player.laneTest (p.size.mono precAcc)
abbrev halfGrid:=QN 508000000*depth
def grid (G:Scale) [Big G] :=
  Grain.line G (-certRadius) step (halfGrid+halfGrid)
    certMod.neg stepMod (by
      have m:G.Mod depth:=(recQ (by decide:508500000≤509999999)).mono Big.bound
      have u:=(certMod (G:=G)).mul m
      rw [hnatCast_add,halfGrid,hnatCast_mul]
      exact u.add u)
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
private lemma odd:(halfGrid:(fixed ℝ))*step=certRadius:=by
  unfold halfGrid depth step certRadius
  rw [hnatCast_mul]
  rw [QN_cast,QN_cast,mul_assoc,mul_inv_cancel₀ (by (linarith only [(Q_large 508500000).left])),mul_one]
lemma mesh:(grid G).HasMesh (-certRadius) certRadius step step:=by
  unfold grid
  have e : -certRadius+((halfGrid+halfGrid:(fixed ℕ)):(fixed ℝ))*step=certRadius:=by
    rw [hnatCast_add,add_mul,odd];ring
  conv=>arg 3;rw [← e]
  exact Grain.line_mesh stepPos.le
lemma grid_zero:0∈grid G:=by
  unfold grid
  refine Grain.line_mem.mpr ⟨halfGrid, ?_,by rw [odd,neg_add_cancel]⟩
  exact le_add_of_nonneg_right (show (0:fixed ℕ)≤halfGrid by
    generalize halfGrid=n
    refine (askSt (adB1 start n) _).use ?_
    rintro ⟨_,n⟩
    exact Nat.zero_le _)
abbrev width:=QN 502950000*depth
abbrev count:=width+width
abbrev Key:=HFin (count+1)
def note (i:Key):(fixed ℝ) := -limit+hval i*step
private def pinGrid (m:fixed ℕ) (x:fixed ℝ):HFin (m+1) :=
  (by refine (imB1 (adB1 (adB1 start m) x) _).pick ?_
      exact fun ρ=>⟨min ρ.1.2 ⌊ρ.2⌋₊,Nat.lt_succ_of_le (min_le_left ..)⟩)
def find (x:fixed ℝ):Key:=pinGrid count ((x+limit)/step)
private lemma root:(width:(fixed ℝ))*step=limit:=by
  unfold width depth step limit
  rw [hnatCast_mul]
  rw [QN_cast,QN_cast,mul_assoc,mul_inv_cancel₀ (by (linarith only [(Q_large 508500000).left])),mul_one]
private lemma span:(count:(fixed ℝ))*step=limit+limit:=by
  unfold count;rw [hnatCast_add,add_mul,root]
lemma note_range (i:Key) : |note i| ≤ limit:=by
  have pos:=stepPos
  have t:=span
  have v:(hval i:(fixed ℝ))≤count:=by
    (refine (ask (ad (ad start count) i) _).use ?_;rintro ⟨⟨_,count⟩,i⟩)
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold note
  (simp only [abs_le,abs_lt] at *; constructor <;> nlinarith [mul_le_mul_of_nonneg_right v pos.le,show (0:(fixed ℝ))≤hval i from trop_hnatCast _])
lemma finds {x} (m:precision.Mod x) : |x - note (find x)| ≤ step:=by
  have pos:=stepPos
  have t:=span
  have b : -limit≤x∧x≤limit:=abs_le.mp
    (((underQ (by decide:502900000<502950000)).lt_of_mod m.abs (Q_pos _).le).le)
  have y:0≤(x+limit)/step∧(x+limit)/step≤count :=
    ⟨div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩
  have aux (x:ℝ) (n:ℕ) (h:0≤x∧x≤n) :
      (min n ⌊x⌋₊ : ℕ)≤x∧x≤(min n ⌊x⌋₊ : ℕ)+(1:ℝ):=by
    have l:=Nat.floor_le h.1
    rw [min_eq_right (by exact_mod_cast l.trans h.2)]
    exact ⟨l,(Nat.lt_floor_add_one _).le⟩
  have z:(hval (find x):(fixed ℝ))≤(x+limit)/step ∧
      (x+limit)/step≤hval (find x)+1:=by
    suffices ∀ n:fixed ℕ, ∀ u:fixed ℝ,0≤u∧u≤n →
        (hval (pinGrid n u):fixed ℝ)≤u∧u≤hval (pinGrid n u)+1 from this _ _ y
    intro n u m
    revert m
    refine (askSt (adB1 (adB1 start n) u) _).use ?_
    rintro ⟨⟨_,n⟩,u⟩ m
    exact aux u n m
  unfold note
  rw [le_div_iff₀ pos,div_le_iff₀ pos] at z
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith )
lemma found {x} (h:x=0∨x=1∨x = -1):note (find x)=x:=by
  have r:(depth:(fixed ℝ))*step=1:=by
    unfold depth step;rw [QN_cast,mul_inv_cancel₀ (by (linarith only [(Q_large 508500000).left]))]
  have pos:=stepPos
  have k:=root
  have w:(depth:(fixed ℝ))≤width:=by
    rw [width,hnatCast_mul];exact le_mul_of_one_le_left (trop_hnatCast _)
      ((Q_large 502950000).2.le_one (Q_pos _))
  have:∃ n:(fixed ℕ),(x+limit)/step=n:=by
    rcases h with rfl|rfl|rfl
    · exact ⟨width,by rw [zero_add,div_eq_iff pos.ne',k]⟩
    · exact ⟨depth+width,by rw [hnatCast_add,div_eq_iff pos.ne',add_mul,k,r]⟩
    · have t:((width-depth:(fixed ℕ)):(fixed ℝ))=width-depth:=by
        suffices ∀ m n:fixed ℕ,(m:fixed ℝ)≤n→((n-m:fixed ℕ):fixed ℝ)=n-m from this _ _ w
        intro m n h
        revert h;refine (askSt (adB1 (adB1 start m) n) _).use ?_
        rintro ⟨⟨_,m⟩,n⟩ h
        exact Nat.cast_sub (by exact_mod_cast h)
      exact ⟨width-depth,by rw [t,div_eq_iff pos.ne',sub_mul,r,k];ring⟩
  obtain ⟨n,en⟩:=this
  have v:(n:(fixed ℝ))≤count:=by
    rw [← en,div_le_iff₀ pos,span]
    have u:1≤limit:=(Q_large _).2.le_one (Q_pos _)
    rcases h with rfl|rfl|rfl <;> linarith
  have e:hval (find x)=n:=by
    unfold find
    rw [en]
    suffices ∀ m n:fixed ℕ,(n:fixed ℝ) ≤ m→hval (pinGrid m n)=n from this _ _ v
    intro m n le;revert le
    refine (askSt (adB1 (adB1 start m) n) _).use ?_
    rintro ⟨⟨_,m⟩,n⟩ le
    dsimp only
    simp only [Nat.floor_natCast,min_eq_right (show n ≤ m by exact_mod_cast le)]
  unfold note
  rw [e, ← en,div_mul_cancel₀ _ pos.ne'];ring
lemma countMod:receipt.Mod count:=by
  have a:=((limitMod.mono accRec).mul (recQ (by decide:508500000≤509999999)))
  rw [count,hnatCast_add,width,hnatCast_mul];exact a.add a
lemma noteMod (a:Key):accuracy.Mod (note a) :=
  Grow.boundedAbs limitMod (note_range a)
scoped instance:Testable Key:=by
  have e:hcard Key=count+1:=hcard_hFin _
  apply Scale.testable_of_bound;rw [e,hnatCast_add,hnatCast_one]
  exact (Much.lt_of_mod receipt.below (countMod.add receipt.mod_one) horizon_inf.1.le).le
lemma test_of_exp (I:NSA.Obj.{0}) [HFinite I] (x:(fixed ℝ))
    (e:(hcard I:(fixed ℝ))≤hexp x) (m:receipt.Mod x) :
    Testable I:=by
  have b:hexp x≤Cloud 590000000:=by
    have u:x≤Slack 590000000:=((Slack_gap (by decide:590000000<600000000)).lt_of_mod
      (Grow.expand m (SlackS_cmp _).1) (Slack_positive _).le).le
    unfold Cloud
    (revert u;refine (ask (ad (ad start x) (Slack 590000000)) _).use ?_;rintro ⟨⟨_,x⟩,cap1⟩ u);exact Real.exp_le_exp.mpr u
  exact Player.cloudBound (by decide:0<590000000) (e.trans b)
abbrev Pad (p:Concert):=(Arr p.I Key)
scoped instance:Testable (Pad p):=by
  apply test_of_exp _ (hcard p.I*(count+(1:(fixed ℝ))))
  · have h:HFinite p.I:=inferInstance
    suffices ∀ (I:NSA.Obj.{0}) (m:fixed ℕ),IsHFinite I →
        (hcard (Arr I (HFin (m+1))):fixed ℝ)≤hexp (hcard I*(m+(1:fixed ℝ))) from this _ _ h.out
    intro I m f;revert f
    refine (askSt (adB1 (adB1 start I) m) _).use ?_
    rintro ⟨⟨_,cap0⟩,cap2⟩ h
    rw [Nat.card_fun,Nat.card_fin,Real.exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  · exact (p.size.mono precRec).mul (countMod.add receipt.mod_one)
scoped instance:Testable p.I:=by
  exact Scale.testable_of_bound (Much.lt_of_mod precision.below p.size horizon_inf.1.le).le
def play (v:Pad p):Temp p.I:=opack fun i=>note (v i)
def round (v:Temp p.I):Pad p:=opack fun i=>find (v i)
lemma play_eq (v:Pad p) (i):play v i=note (v i):=by
  unfold play;apply opack_apply _ i
  refine legal_fun fun J x h => ?_
  have k:=(legal_ieval_const v J).app h
  have q:Plot (fun j=>hval (v (x j))):=Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) k)
  exact Lift.plot_map₂ (fun a b:ℝ=>a+b) (legal_auto (-limit) J)
    (Lift.plot_map₂ (fun a b:ℝ=>a*b) (Lift.plot_map (fun n:ℕ=>(n:ℝ)) q) (legal_auto step J))
lemma play_mod (v:Pad p) (i):accuracy.Mod (play v i):=by rw [play_eq];exact noteMod _
lemma round_eq (v:Temp p.I) i:round v i=find (v i):=by
  unfold round;apply opack_apply _ i
  refine legal_fun fun J x h => ?_
  have z:=Lift.plot_map₂ (fun a b:ℝ=>a/b)
    (Lift.plot_map₂ (fun a b:ℝ=>a+b) ((legal_ieval_const v J).app h) (legal_auto limit J)) (legal_auto step J)
  exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) z)
private lemma spinAtM {I:NSA.Obj.{0}} (g:HPerm I) (i:I) :
    ∃ j:I, ∀ v:Temp I,spin g v i=v j:=by
  refine ⟨hsymm g i,fun v => ?_⟩
  refine (askSt (adB1 (adB1 (adB1 (adB1 start I) g) i) v) _).use ?_
  rintro ⟨⟨⟨⟨_,I⟩,g⟩,i⟩,v⟩
  rfl
lemma spin_eq (v:Temp p.I) g :
    play (round (spin g v))=spin g (play (round v)):=by
  apply arr_ext;intro i
  obtain ⟨j,hj⟩:=spinAtM g i
  rw [hj,play_eq,round_eq,hj,play_eq,round_eq]
lemma round_play (v:Temp p.I) (m:∀ i,precision.Mod (v i)) (i) :
    (AlmostEq precision.v (v i) (play (round v) i)):=by
  rw [play_eq,round_eq];exact Much.of_abs_bound (stepSmall.mono precAcc) (finds (m i))
lemma exact_play (v:Temp p.I) (h:∀ i,v i=0∨v i=1∨v i = -1) :
    play (round v)=v:=by
  have t (i):play (round v) i=v i:=by rw [play_eq,round_eq];exact found (h i)
  exact arr_ext t
lemma play_zero:play (round (tempZero p.I))=tempZero p.I :=
  exact_play _ (by (refine (ask (ad start p.I) _).use ?_;rintro ⟨_,cap0⟩);simp)
lemma play_indicator (s:HFinset p.I) {a} (h:a=1∨a = -1) :
    play (round (indicator s a))=indicator s a:=by
  apply exact_play
  (revert h;refine (ask (ad (ad (ad start a) p.I) s) _).use ?_;rintro ⟨⟨⟨_,a⟩,cap2⟩,s⟩ h)
  intro;dsimp only;split
  · right;exact h
  · left;rfl
scoped instance:Nonempty Key:=⟨find 0⟩
scoped instance:Nonempty (Pad p):=⟨round (tempZero _)⟩
end Music
end Desk
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
abbrev Pitch:=(grid receipt).index
abbrev weight:=(grid receipt).weight
scoped instance:G.Small Pitch :=
  inferInstanceAs (G.Small (grid G).index)
def off:Bit:=std false
def onBit:Bit:=std true
lemma off_ne:onBit≠off:=by
  refine (ask start _).use ?_
  intro
  change true≠false
  decide
abbrev Slot:=(ProdObj Pitch Bit)
open Classical in
def level (s:Slot) :=
  if isnd s=off then weight (ifst s) else certRadius+1
abbrev Note (p:Concert):=(ProdObj (((ProdObj (Pad p) (Track p)))) Slot)
scoped instance:Testable Pitch:=Scale.Small.testable receipt Pitch
def set (t:(fixed ℝ)):Slot :=
  if h:t≤(grid receipt).hi then
    ipair (isub _ (HFinset.mem_pred.mpr (Grain.ceil_mem h))) off
  else ipair Classical.ofNonempty onBit
open Transfer.Prog in
lemma legal_set:Legal set:=by
  classical
  refine legal_fun fun I t h => ?_
  unfold set
  have c:=legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) h (legal_auto (grid receipt).hi I))
  refine plot_dite c (plot_fun fun J r q _ => ?_) (plot_fun fun J r q _=>legal_auto _ J)
  refine (legal_ipair.map ?_).app (legal_auto off J)
  exact plot_read _ _ _ (plot_assumeProof _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty J)
      (legal_auto (fixed ℝ) J)) (legal_auto (HFinset.pred (grid receipt).points) J))
      ((Grain.legal_ceil.map (legal_auto (grid receipt) J)).app (h.reindex r))))
lemma level_set {X:V.Flag} (g:X.On (grid G)) (t) :
    X.cut (level (set t))=X.cut t:=by
  unfold set
  split
  next h =>
    have lev (j:Pitch):level (ipair j off)=weight j:=by
      rw [level,isnd_ipair j off,ite_eq_left rfl,ifst_ipair j off]
    let j:Pitch:=isub _ (HFinset.mem_pred.mpr (Grain.ceil_mem h))
    have q:weight j=(grid receipt).ceil t:=ival_isub _ _
    exact (congrArg X.cut ((lev j).trans q)).trans (g.ceil h)
  next h =>
    rw [level,isnd_ipair _ onBit,ite_eq_right off_ne]
    rw [g.high (by rw [mesh.hi];exact lt_add_one _),g.high (not_le.mp h)]
open Classical in
def ink (u:Note p→V.Sub) (v:Pad p) (l:Track p) (t:(fixed ℝ)):V.Sub :=
  if play v=tempZero p.I then (0:V.Flag).cut t
  else if t ≤ -certRadius then ⊤
  else (HX.Obj.Sub.join (fun i:Pitch=>(if t≤weight i then u (ipair (ipair v l) (ipair i off)) else ⊥)))
set_option synthInstance.maxSize 2048 in
lemma musicNote:Legal note:=by
  refine legal_fun fun J x h => ?_
  have q:Plot (fun j=>hval (x j)):=Transfer.Prog.plot_read _ _ _
    (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J)
      (legal_auto _ J)) h)
  exact Lift.plot_map₂ (fun a b:ℝ=>a+b) (legal_auto (-limit) J)
    (Lift.plot_map₂ (fun a b:ℝ=>a*b) (Lift.plot_map (fun n:ℕ=>(n:ℝ)) q) (legal_auto step J))
lemma musicPlay:Legal (@play p):=by
  refine legal_fun fun I _ h=>plot_opack (legal_auto p.I I) (legal_auto (fixed ℝ) I)
    (plot_fun fun J r _ b => ?_)
  exact musicNote.map ((((legal_ieval.map (legal_auto p.I J)).app
    (legal_auto Key J)).app (h.reindex r)).app b)
open Classical in
def inkLine (u:Note p→V.Sub) (v:Pad p) (l:Track p) (t:fixed ℝ) (i:Pitch) :=
  if t≤weight i then u (ipair (ipair v l) (ipair i off)) else ⊥
omit [Big G] in
lemma legal_inkLine:Legal (@inkLine p G k C):=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ s _ c =>
    plot_fun fun _ t _ d=>plot_fun fun _ m _ e=>plot_fun fun I n _ f => ?_
  have V₀:=((((a.reindex r).reindex s).reindex t).reindex m).reindex n
  have U:=(((b.reindex s).reindex t).reindex m).reindex n
  have j:=(legal_ipair.map (((c.reindex t).reindex m).reindex n)).app ((d.reindex m).reindex n)
  have q:=(legal_ipair.map j).app ((legal_ipair.map f).app (legal_auto off I))
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y)
    (e.reindex n) ((Grain.legal_weight (grid receipt)).map f))) (U.app q) (Sub.legal_bot.map V₀)
private lemma inkLaw {u:Note p→V.Sub} (lu:Legal u) (v l t):Legal (inkLine u v l t) :=
  legal_fun fun I _ h=>(((((legal_inkLine.map (legal_auto V I)).app (lu I)).app
    (legal_auto v I)).app (legal_auto l I)).app (legal_auto t I)).app h
lemma legal_ink:Legal (@ink p G _ k C):=by
  classical
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ s _ c =>
    plot_fun fun _ t _ d=>plot_fun fun I m _ e => ?_
  have V₀:=(((a.reindex r).reindex s).reindex t).reindex m
  have U:=((b.reindex s).reindex t).reindex m
  have v:=(c.reindex t).reindex m
  have l:=d.reindex m
  have line:=((((legal_inkLine.map V₀).app U).app v).app l).app e
  have z:=((legal_internal_eq.map (legal_auto (Arr p.I (fixed ℝ)) I)).app
    (musicPlay.map v)).app (legal_auto (tempZero p.I) I)
  exact plot_ite z (((HX.Obj.Flag.legal_cut.map V₀).app (HX.Obj.Flag.legal_zero.map V₀)).app e)
    (plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) e (legal_auto (-certRadius) I)))
      (Sub.legal_top.map V₀) ((((Sub.legal_join.map (legal_auto Pitch I)).app
        (plot_proof fun _=>inferInstanceAs (G.Small Pitch))).app V₀).app line))
private lemma legal_ink_at {u:Note p→V.Sub} (lu:Legal u) (v l):Legal (ink u v l) :=
  legal_fun fun I _ h=>((((legal_ink.map (legal_auto V I)).app (lu I)).app
    (legal_auto v I)).app (legal_auto l I)).app h
variable {u:Note p→V.Sub}
lemma grained_ink (lu:Legal u) (v l) :
    Grained (ink u v l) (grid G):=by
  have bm : -certRadius∈grid G:=(mesh (G:=G)).lo ▸ (grid G).lo_mem
  unfold ink
  by_cases z:play v=tempZero p.I
  · simp only [z,ite_true];exact Flag.on_zero grid_zero
  simp only [ite_eq_right z]
  constructor
  · intro t s k
    split
    next h=>rw [ite_eq_left (k _ bm h)]
    split
    · exact le_top
    refine Sub.join_mono ?_ (inkLaw lu v l _)
    intro i
    split
    next h=>rw [ite_eq_left (k (weight i) (Grain.weight_mem (s:=grid G) i) h)]
    exact bot_le
  · intro t k;exact ite_eq_left (k _ bm)
  · intro t k
    rw [ite_eq_right (not_le.mpr (k _ bm)),eq_bot_iff]
    refine Sub.join_le ?_ (inkLaw lu v l _)
    intro i
    rw [ite_eq_right (not_le.mpr (k (weight i) (Grain.weight_mem (s:=grid G) i)))]
open Classical in
def decode (w:Note p→V.Sub) (v:Pad p) (l:Track p):V.Flag :=
  if h:Legal w then Flag.make _ _ (grained_ink h v l) (legal_ink_at h v l)
  else 0
lemma legal_decode:Legal (@decode p G _ k C):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun _ bR2 bX2 bH2=>plot_fun fun J bR3 t lt => ?_;let W:=fun j=>bX0 (bR1 (bR2 (bR3 j)));have lw:Plot W:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let x:=fun j=>bX1 (bR2 (bR3 j));have lx:Plot x:=((bH1.reindex bR2).reindex bR3);let v:=fun j=>bX2 (bR3 j);have lv:Plot v:=(bH2.reindex bR3)
  change Plot (fun i=>decode (x i) (v i) (t i))
  have fix (i:J):decode (x i) (v i) (t i) =
      HX.Obj.Flag.make (grid G) _ (grained_ink (lx.legal i) (v i) (t i))
        (legal_ink_at (lx.legal i) (v i) (t i)):=by
    rw [decode,dite_eq_left (lx.legal i)]
  rw [funext fix]
  exact ((((HX.Obj.Flag.legal_make.map lw).app (legal_auto (grid G) J)).app
    ((((legal_ink.map lw).app lx).app lv).app lt)).app
      (plot_proof fun i=>grained_ink (lx.legal i) (v i) (t i))).app
      (plot_proof fun i=>legal_ink_at (lx.legal i) (v i) (t i))
lemma decode_grid (lu:Legal u) (v l):(decode u v l).On (grid G):=by
  rw [decode,dite_eq_left lu];exact Flag.make_on ..
lemma decode_cut (lu:Legal u) (v l t) :
    (decode u v l).cut t=ink u v l t:=by rw [decode,dite_eq_left lu];rfl
lemma decode_zero (lu:Legal u) {v} (z:play v=tempZero p.I) (l) :
    decode u v l=0:=by
  apply HX.Obj.Flag.ext;intro t;rw [decode_cut lu,ink,ite_eq_left z]
abbrev Sheet (p:Concert) (V:C.Obj):=Pad p→Track p→V.Flag
def encode (X:Sheet p V) (j:Note p):V.Sub :=
  (X (ifst (ifst j)) (isnd (ifst j))).cut (level (isnd j))
omit [Big G] in
private lemma legal_level:Legal level:=by
  refine legal_fun fun I _ h => ?_
  have c:=((legal_internal_eq.map (legal_auto (fixed Bool) I)).app (legal_isnd.map h)).app (legal_auto off I)
  exact plot_ite c ((Grain.legal_weight (grid receipt)).map (legal_ifst.map h)) (legal_auto (certRadius+1) I)
omit [Big G] in
lemma legal_encode:Legal (@encode p G k C):=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun I s _ c => ?_
  have i:=legal_ifst.map c
  have v:=((b.reindex s).app (legal_ifst.map i)).app (legal_isnd.map i)
  exact ((HX.Obj.Flag.legal_cut.map ((a.reindex r).reindex s)).app v).app (legal_level.map (legal_isnd.map c))
def emit (w:Note p→V.Sub):=encode (decode w)
lemma legal_emit:Legal (@emit p G _ k C):=by
  refine legal_fun fun _ _ a=>plot_fun fun I r _ b => ?_
  exact (legal_encode.map (a.reindex r)).app ((legal_decode.map (a.reindex r)).app b)
lemma id_decode {X:Sheet p V}
    (on_grid:∀ v l,(X v l).On (grid G))
    (zero:∀ v l,play v=tempZero p.I→X v l=0) (lx:Legal X) :
    decode (encode X)=X:=by
  funext v l
  by_cases z:play v=tempZero p.I
  · rw [decode_zero (by exact fun I=>Plot.app (Plot.app (legal_encode I) (legal_auto V I)) (lx I)) z,zero v l z]
  have lu:Legal (encode X):=by exact fun I=>Plot.app (Plot.app (legal_encode I) (legal_auto V I)) (lx I)
  suffices h:∀ a∈grid G,(decode (encode X) v l).cut a=(X v l).cut a from
    le_antisymm ((decode_grid lu v l).le_of (fun a ha=>(h a ha).le))
      ((on_grid v l).le_of (fun a ha=>(h a ha).ge))
  intro a ha
  rw [decode_cut lu,ink,ite_eq_right z]
  split
  next h=>rw [(on_grid v l).low (by rw [mesh.lo];exact h)]
  have law:=inkLaw lu v l a
  unfold inkLine at law
  simp only [encode,ifst_ipair,isnd_ipair,level,↓reduceIte] at law ⊢
  apply le_antisymm
  · refine Sub.join_le ?_ law
    intro i;split
    next h=>exact (X v l).antitone h
    exact bot_le
  · obtain ⟨i,e⟩:=Grain.exists_weight_eq ha
    refine le_trans ?_ (Sub.le_join _ (i:Pitch))
    rw [show weight i=a from e,ite_eq_left le_rfl]
def choose (v:Pad p) (l:Track p) (a:(fixed ℝ)):Note p :=
  ipair (ipair v l) (set a)
lemma legal_choose:Legal (@choose p):=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun I s _ c => ?_
  exact (legal_ipair.map ((legal_ipair.map ((a.reindex r).reindex s)).app (b.reindex s))).app (legal_set.map c)
lemma key_emit (lu:Legal u) (v l a) :
    emit u (choose v l a)=(decode u v l).cut a:=by
  simp only [emit,encode,choose,ifst_ipair,isnd_ipair]
  exact level_set (decode_grid lu v l) _
end Music
end Desk
end EllipticRank
end NumberTheory
end OAI
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA
variable {S A B:Obj.{0}} {m:(fixed ℕ)}
def Fits (P:zMat S) (f g:(Arr S B)):Prop :=
  ∀ i j,P i j≠0→f j=g i
section
variable {x:HP S A} {P:zMat S} {f g:(Arr S (fixed ℤ))}
end
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Matrix
abbrev Swatch (S:Obj.{0}):Obj:=(Arr S (fixed Bool))
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
variable {S A:Obj.{0}}
def toggle (c:Swatch S):Swatch S:=(by refine (im (ad (ad start S) c) _).pick ?_;exact (fun ρ s => !ρ.2 s))
variable [HIdx S]
def zMask (c:Swatch S):zMat S :=
  (by refine (im (ad (ad (ad start S) (idxDec (I:=S))) c) _).pick ?_;exact (fun ρ => @diagonal ρ.1.1.2 ℤ ρ.1.2 _ (fun s=>if ρ.2 s=true then 1 else 0)))
def zRot (σ:HPerm S):zMat S :=
  (by refine (im (ad (ad (ad start S) σ) (idxDec (I:=S))) _).pick ?_;exact (fun ρ => @DFunLike.coe ((ρ.1.1.2→ρ.1.1.2→ℤ) ≃ Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (ρ.1.1.2→ρ.1.1.2→ℤ) (fun x=>Matrix ρ.1.1.2 ρ.1.1.2 ℤ) _ of (fun (s:ρ.1.1.2)=>fun (t:ρ.1.1.2) => @ite ℤ (DFunLike.coe ρ.1.2 s=t) (ρ.2 (DFunLike.coe ρ.1.2 s) t) 1 0)))
lemma zHt_mask (c:Swatch S):zHt (zMask c)=0:=by
  have h:=(inferInstance:HFinite S).out
  (revert h;refine (ask (ad (ad (ad start S) (idxDec (I:=S))) c) _).use ?_;rintro ⟨⟨⟨_,S⟩,cap2⟩,c⟩ h;letI:=h;letI:=cap2)
  let:=Fintype.ofFinite S
  change zHeight (diagonal (fun i=>if c i then (1:ℤ) else 0))=0
  apply le_antisymm _ (zHeight_nonneg _)
  refine zHeight_le.mpr ⟨le_rfl,fun s => ?_⟩
  rw [Finset.sum_eq_single s]
  · rw [diagonal_apply_eq];split <;> simp
  · intro t _ h;simp [h.symm]
  · simp
lemma zHt_rot (σ:HPerm S):zHt (zRot σ)=0:=by
  have h:=(inferInstance:HFinite S).out
  (revert h;refine (ask (ad (ad (ad start S) σ) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨_,S⟩,σ⟩,cap3⟩ h;letI:=h;letI:=cap3)
  let:=Fintype.ofFinite S
  apply le_antisymm _ (zHeight_nonneg _)
  refine zHeight_le.mpr ⟨le_rfl,fun s => ?_⟩
  rw [Finset.sum_eq_single (σ s)]
  · simp
  · intro t _ h;simp [h.symm]
  · simp
omit [HIdx S] in
lemma toggle_toggle (c:Swatch S):toggle (toggle c)=c:=by
  (refine (ask (ad (ad start S) c) _).use ?_;rintro ⟨⟨_,S⟩,c⟩);simp
lemma fits_mask {c:Swatch S} {f g:(Arr S A)}
    (h:∀ s,c s=std true→f s=g s):Fits (zMask c) f g:=by
  intro i j a
  have e:i=j∧c i=std true:=by
    revert a
    refine (ask (ad (ad (ad (ad (ad start S) (idxDec (I:=S))) c) i) j) _).use ?_
    rintro ⟨⟨⟨⟨⟨_,S⟩,dec⟩,c⟩,i⟩,j⟩ a
    letI:=dec
    change diagonal (fun s=>if c s then (1:ℤ) else 0) i j≠0 at a
    change i=j∧c i=true
    rw [diagonal_apply] at a
    split at a
    · rename_i w
      exact ⟨w,by by_contra v;simp [v] at a⟩
    · contradiction
  rw [← e.1];exact h i e.2
lemma zRot_mul_inv (σ:HPerm S):zRot σ*zRot σ⁻¹=1:=by
  (refine (ask (ad (ad (ad (ad start S) (idxFin (I:=S))) σ) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,cap1⟩,σ⟩,cap3⟩;letI:=cap1;letI:=cap3);ext i j
  simp only [Matrix.mul_apply,Matrix.one_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul];simp
namespace Board
def mask (b:Board S X) (c:Swatch S):X.End :=
  b.seat (zMask c)
def rot (b:Board S X) (σ:HPerm S):X.Aut :=
  b.mount (zRot σ) (zRot σ⁻¹)
set_option maxHeartbeats 450000 in
lemma legal_mask (b:Board S X):Legal b.mask:=by
  refine legal_fun fun J c hc=>b.seat_legal.map ?_
  exact Transfer.Prog.plot_read _ _ _
    (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
      (Transfer.Prog.plot_push _ _ (legal_auto _ J) (legal_auto S J))
      (legal_auto (idxDec (I:=S)) J)) hc)
namespace Covers
variable {b:Board S X} {ok} (h:b.Covers ok)
include h
lemma ok_mask (c:Swatch S):ok (zMask c):=h.cheap (by rw [zHt_mask];(exact Grow.zero _))
lemma ok_rot (σ:HPerm S):ok (zRot σ):=h.cheap (by rw [zHt_rot];(exact Grow.zero _))
lemma rot_hom (σ:HPerm S) :
    (b.rot σ).hom=b.seat (zRot σ) :=
  h.mount (h.ok_rot _) (h.ok_rot _) (zRot_mul_inv σ)
    (by simpa only [inv_inv] using zRot_mul_inv σ⁻¹)
lemma mask_false:b.mask (iconst S (std false))=0:=by
  unfold mask
  refine (congrArg _ ?_).trans h.zero
  (refine (ask (ad (ad start S) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨_,S⟩,cap1⟩;letI:=cap1);simp
lemma mask_true:b.mask (iconst S (std true))=1:=by
  unfold mask
  refine (congrArg _ ?_).trans h.one
  (refine (ask (ad (ad start S) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨_,S⟩,cap1⟩;letI:=cap1);rfl
lemma mask_add_toggle (c:Swatch S) :
    b.mask c+b.mask (toggle c)=1:=by
  unfold mask
  rw [← h.add (h.ok_mask _) (h.ok_mask _), ← h.one]
  congr 1
  (refine (ask (ad (ad (ad start S) (idxDec (I:=S))) c) _).use ?_;rintro ⟨⟨⟨_,S⟩,cap1⟩,c⟩;letI:=cap1)
  ext i j;simp only [Matrix.add_apply,diagonal_apply,Matrix.one_apply]
  by_cases e:c i=true <;> simp [e]
lemma mask_idem (c:Swatch S):b.mask c*b.mask c=b.mask c:=by
  unfold mask
  rw [← h.mul (h.ok_mask _) (h.ok_mask _)]
  congr 1;(refine (ask (ad (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) c) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,cap1⟩,cap2⟩,c⟩;letI:=cap1;letI:=cap2)
  simp
lemma mask_toggle (c:Swatch S) :
    b.mask c*b.mask (toggle c)=0:=by
  apply add_left_cancel (a:=b.mask c*b.mask c)
  rw [← mul_add,h.mask_add_toggle,mul_one,add_zero,h.mask_idem]
lemma toggle_mask (c:Swatch S) :
    b.mask (toggle c)*b.mask c=0:=by
  simpa only [toggle_toggle] using h.mask_toggle (toggle c)
lemma slide_mask {P:zMat S} (hp:ok P)
    {c d:Swatch S} (hf:Fits P c d) :
    b.seat P*b.mask c=b.mask d*b.seat P:=by
  unfold mask
  rw [← h.mul hp (h.ok_mask _), ← h.mul (h.ok_mask _) hp]
  congr 1
  apply HMatrix.ext
  intro i j
  specialize hf i j
  revert hf
  refine (ask (ad (ad (ad (ad (ad (ad (ad (ad start S) P) c) d)
    (idxFin (I:=S))) (idxDec (I:=S))) i) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,P⟩,c⟩,d⟩,ft⟩,dec⟩,i⟩,j⟩ hf
  letI:=ft
  letI:=dec
  change P i j≠0→c j=d i at hf
  change (P*diagonal (fun i=>if c i then (1:ℤ) else 0)) i j =
    (diagonal (fun i=>if d i then (1:ℤ) else 0)*P) i j
  rw [mul_diagonal,diagonal_mul]
  by_cases e:P i j=0
  · rw [e,mul_zero,zero_mul]
  rw [hf e,mul_comm]
end Covers
end Board
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
end
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth
variable {U R:Obj.{0}} {G:Scale} {κ:HX.Sig G} {C:HX G κ} [HFinite U] [HFinite R]
structure Located (D L T:Scale) (steps:Scale→(fixed ℝ)→Prop)
    (W:C.Obj) (menu:Menu U) (X:HFinset U→Tape U R→W.Flag) :
    Prop where
  mass:D.Mod W.dim.val
  large:¬ D.Tiny W.dim.val
  legal_X:Legal X
  reads (S) (x y) (h:∀ r i,i∈S→x r i=y r i):X S x=X S y
  zero (x):X ∅ x=0
  gate (S) (g) (hg:g∈menu) (ok:Pure g S) :
    T.Tiny (ravg (fun x=>(X S x).d (X S (align g x))^2)/W.dim).val
  perm (S) (p:HPerm U) :
    T.Tiny (ravg (fun x=>(X S x).d (X (himage p S) (align (sew p) x))^2)/W.dim).val
  flat:Flat T W.dim X
  signal (i:U):¬ L.Tiny (ravg (fun x=>(X {i} x).d 0^2)/W.dim).val
  growth (S):(Grow L.v (((ravg (fun x=>(X S x).d 0^2)/W.dim).val)^2) (((HFinset.card S:(fixed ℝ))+1)^3))
  tails (S) {A b} (step:steps A b) (small:A.Mod (HFinset.card S)) :
    A.Tiny (ravg (fun x=>(X S x).excess 0 (G.res b))/W.dim).val
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace SignalLab
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma eval_iff (i:Node K J) (r:P.T) (x:K) :
  P.eval i r=v (i.2 x) ↔
   P.atX (P.β i) (P.ι r)=P.atX (P.β i) (P.κ x):=by
 obtain ⟨⟨a,b⟩,e⟩:=IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
 change x*(b.val:K)=(a:K) at e
 have hb:(b.val:K)≠0:=by exact_mod_cast nonZeroDivisors.ne_zero b.property
 have ne:v (i.2 (b.val:K))≠0:=by simp
 have hu:=((isUnit_iff_ne_zero.mpr hb).map P.κ).map (P.atX (P.β i))
 rw [← mul_left_inj' ne,← hu.mul_left_inj,
  <- map_mul v (i.2 x),← map_mul,e,← P.eval_ofR,← P.eval_ofR,
  <- map_mul,← sub_eq_zero,← map_sub,← P.beta_dvd,
  <- map_mul (P.atX _),← map_mul (P.atX _),← map_mul P.κ,e,
  P.κ_of,P.κ_of,← map_mul,P.atX_ι (P.clean_beta i)]
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma unit_of_code (j:Shift J) (r:P.T)
  (h:∀ σ, ‖P.eval (j,σ) r‖ = 1):IsUnit r:=by
 by_contra ne
 obtain ⟨M,hM,l⟩:=Ideal.exists_le_maximal (Ideal.span {r})
  (mt Ideal.span_singleton_eq_top.mp ne)
 have xi:P.X j∈M:=by
  change P.Xi j∈M.under P.R
  rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under P.R M),P.maximal]
  obtain ⟨a,b,_,_,e⟩:=P.Xi_eq j
  rw [e]
  exact sub_mem
   (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
   (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (dvd_pow_self _ (P.e_pos j).ne')
    (Ideal.subset_span (by simp))))
 have c:IsCoprime (P.X j) r:=by
  rw [P.X_prod]
  exact IsCoprime.prod_left (λσ _=>P.cop_beta_unit (h σ))
 obtain ⟨a,b,e⟩:=c
 exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (e ▸
  M.add_mem (M.mul_mem_left a xi) (M.mul_mem_left b (l (Ideal.subset_span (by simp))))))
variable (j:Shift J)
def cable:Subring (Gal(K/ℚ)->K):={
  carrier:={f | ∃ r:P.T, ∀ σ,P.eval (j,σ) r=v (σ (f σ))}
  zero_mem':=⟨0,by simp⟩
  one_mem':=⟨1,by simp⟩
  , add_mem':=by
    rintro _ _ ⟨a,h⟩ ⟨b,k⟩;exact ⟨a+b,by simp [h,k]⟩
  mul_mem':=by
    rintro _ _ ⟨a,h⟩ ⟨b,k⟩;exact ⟨a*b,by simp [h,k]⟩
  neg_mem':=by
    rintro _ ⟨a,h⟩;exact ⟨-a,by simp [h]⟩
}
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma cable_lift [PrismAPI] {f:Gal(K/ℚ)->K} (h:TensorLift p f) :
   f∈cable P j:=by
 apply h;intro x hx
 constructor
 · obtain ⟨r,e⟩:=P.interpolate (s:=Finset.univ) (g:=λσ=>(j,σ)) (y:=λ _=>x)
    (λ _ _ _ _ e=>congrArg Prod.snd e) (λσ _=>hx (PrismRaw.changeColor v σ))
    (λ _ _ _ _ _=>rfl) (λ _=>1)
   refine ⟨r,λσ=>(eval_iff ..).mpr ?_⟩
   have:=e σ (by simp)
   rwa [pow_one] at this
 · obtain ⟨r,e⟩:=P.ζ_lifts j x (hx v)
   exact ⟨Over.ofL K r,by simp [e]⟩
def liftUnit (f:Gal(K/ℚ)->K):P.Tˣ :=
 Classical.epsilon (λu=>∀ σ,P.eval (j,σ) u=v (σ (f σ)))
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma lift_at [PrismAPI] {f:Gal(K/ℚ)->K} (h:TensorUnit p f) (σ) :
  P.atX (P.β (j,σ)) (P.ι (liftUnit P j f))=P.atX (P.β (j,σ)) (P.κ (f σ)):=by
 rw [← eval_iff]
 apply Classical.epsilon_spec (p:=λu:P.Tˣ=>∀ σ,P.eval (j,σ) u=v (σ (f σ)))
 obtain ⟨r,e⟩:=cable_lift P j h.1
 obtain ⟨u,rfl⟩:=unit_of_code P j r (λτ=>by
  rw [e];exact h.2 _ (PrismRaw.changeColor v τ))
 exact ⟨u,e⟩
end SignalLab
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
namespace Stage
def precision (p:Stage):=(p.A:ℝ)^4000
set_option maxRecDepth 4096 in
lemma precision_eq (p:Stage) :
 p.precision=(p.A:ℝ)^4000:=rfl
set_option maxRecDepth 4096 in
lemma Apay (p:Stage) {c:ℝ} {a b:ℕ} (hc:c<=2^40) (h:a<b) :
    c*(p.A:ℝ)^a<=(p.A:ℝ)^b:=calc
  _<=(p.A:ℝ)*(p.A:ℝ)^a:=mul_le_mul_of_nonneg_right (hc.trans p.A_big) (pow_pos p.A_pos' _).le
  _=(p.A:ℝ)^(a+1):=(pow_succ' _ _).symm
  _<=_:=pow_le_pow_right₀ p.A1 h
set_option maxRecDepth 4096 in
lemma precision1 (p:Stage):1<=p.precision:=one_le_pow₀ p.A1
set_option maxRecDepth 4096 in
lemma apow_pos (p:Stage) (m:ℕ):0<(p.A:ℝ)^m:=pow_pos p.A_pos' _
set_option maxRecDepth 4096 in
lemma invApow (p:Stage) {m n:ℕ} (hm:m<=n) (hn:(p.A:ℝ)^n<=p.L) :
 1/p.L<=1/(p.A:ℝ)^m:=one_div_le_one_div_of_le (p.apow_pos m) ((pow_le_pow_right₀ p.A1 hm).trans hn)
set_option maxRecDepth 4096 in
lemma precision_inv (p:Stage):p.precision⁻¹<=1:=inv_le_one_of_one_le₀ p.precision1
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth NSA.Lift
set_option maxRecDepth 4096 in
def Nbar (p:(fixed Stage)):(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℝ) (λρ=>ρ.2.N) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℝ)))))))))
set_option maxRecDepth 4096 in
def Abar (p:(fixed Stage)):(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℝ) (λρ => ↑ρ.2.A) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℝ)))))))))
set_option maxRecDepth 4096 in
def reso (p:(fixed Stage)):(fixed ℝ):=(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℝ) (λρ=>ρ.2.precision) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℝ)))))))))
set_option maxRecDepth 4096 in
class Track (p:(fixed Stage)) (G:Scale) where
 dial:SAM.Clock G
 rate:Nbar p=(dial.q:(fixed ℝ))^128
 turn:(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℕ) (λρ=>2*ρ.2.half) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℕ)))))))))=dial.N
 tolerance:(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℝ) (λρ=>ρ.2.e.s^2) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℝ)))))))))<=(dial.M:(fixed ℝ))⁻¹
set_option maxRecDepth 4096 in
abbrev meter (p:(fixed Stage)) (G:Scale) [Track p G]:=Track.dial p (G:=G)
set_option maxRecDepth 4096 in
abbrev Steps (p:(fixed Stage)):NSA.Obj:=(readType ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p))
set_option maxRecDepth 4096 in
def Rows (p:(fixed Stage)):(fixed ℕ):=(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℕ) (λρ=>ρ.2.rows) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℕ)))))))))
set_option maxRecDepth 4096 in
def tests (p:(fixed Stage)):(fixed ℕ):=(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℕ) (λρ=>ρ.2.tests) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℕ)))))))))
set_option maxRecDepth 4096 in
def bands (p:(fixed Stage)):(fixed ℕ):=(Prog.read ((_:PUnit.{1})×Stage) (λρ=>ℕ) (λρ=>ρ.2.e.d) (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2) (zs (ℕ)))))))))
set_option maxRecDepth 4096 in
def cols {p:(fixed Stage)} (f:Steps p):(fixed ℕ):=(Prog.read ((ρ:(_:PUnit.{1})×Stage)×Step ρ.2) (λρ=>ℕ) (λρ=>ρ.2.r.cols) (push _ (λρ=>Step ρ.2) _ (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) (f)) _ (zc (λw0=>(zx (p) (zs (Stage)) (λw1 w2=>(zd (f) (zt (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk w2)) (λw3 w4 w5=>(zb (zg (zm (Γ:=(_:PUnit.{1})×Stage) (α:=λρ=>Step ρ.2) (zm (Γ:=PUnit.{1}) (α:=λρ=>Stage) zk (w2.reidx w3)) w5) (zs (ℕ)))))))))))
namespace Track
variable (p:fixed Stage)
set_option maxRecDepth 4096 in
private lemma rpNbar {j:ShelfModel.Stage} {P:Sample->Stage} (hp:Rep j p P) :
  Rep j (Nbar p) (λi=>(P i).N):=by
 unfold Nbar
 exact rep_read ((_:PUnit.{1})×Stage) (λ _=>ℝ) (λρ=>ρ.2.N)
  (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) (fixed ℝ) _ (λi=>⟨(),P i⟩)
  (zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) zk hp)
set_option maxRecDepth 4096 in
private lemma rpAbar {j:ShelfModel.Stage} {P:Sample->Stage} (hp:Rep j p P) :
  Rep j (Abar p) (λi=>((P i).A:ℝ)):=by
 unfold Abar
 exact rep_read ((_:PUnit.{1})×Stage) (λ _=>ℝ) (λρ=>(ρ.2.A:ℝ))
  (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) (fixed ℝ) _ (λi=>⟨(),P i⟩)
  (zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) zk hp)
set_option maxRecDepth 4096 in
private lemma rpreso {j:ShelfModel.Stage} {P:Sample->Stage} (hp:Rep j p P) :
  Rep j (reso p) (λi=>(P i).precision):=by
 unfold reso
 exact rep_read ((_:PUnit.{1})×Stage) (λ _=>ℝ) (λρ=>ρ.2.precision)
  (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) (fixed ℝ) _ (λi=>⟨(),P i⟩)
  (zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) zk hp)
set_option maxRecDepth 4096 in
private lemma rpRows {j:ShelfModel.Stage} {P:Sample->Stage} (hp:Rep j p P) :
  Rep j (Rows p) (λi=>(P i).rows):=by
 unfold Rows
 exact rep_read ((_:PUnit.{1})×Stage) (λ _=>ℕ) (λρ=>ρ.2.rows)
  (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) (fixed ℕ) _ (λi=>⟨(),P i⟩)
  (zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) zk hp)
set_option maxRecDepth 4096 in
private lemma rptests {j:ShelfModel.Stage} {P:Sample->Stage} (hp:Rep j p P) :
  Rep j (tests p) (λi=>(P i).tests):=by
 unfold tests
 exact rep_read ((_:PUnit.{1})×Stage) (λ _=>ℕ) (λρ=>ρ.2.tests)
  (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) (fixed ℕ) _ (λi=>⟨(),P i⟩)
  (zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) zk hp)
set_option maxRecDepth 4096 in
private lemma rpbands {j:ShelfModel.Stage} {P:Sample->Stage} (hp:Rep j p P) :
  Rep j (bands p) (λi=>(P i).e.d):=by
 unfold bands
 exact rep_read ((_:PUnit.{1})×Stage) (λ _=>ℕ) (λρ=>ρ.2.e.d)
  (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) (fixed ℕ) _ (λi=>⟨(),P i⟩)
  (zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) zk hp)
set_option maxRecDepth 4096 in
private lemma rpSteps {j:ShelfModel.Stage} {P:Sample->Stage} (hp:Rep j p P) :
  Rep j (Steps p) (λi=>Step (P i)) :=
 rep_readType ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) _ _ (zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) zk hp)
set_option maxRecDepth 4096 in
lemma A_rule:(Abar p:Hy ℝ)=Nbar p^500:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 exact ((rpAbar p hp).eq_iff (pnp 500 (rpNbar p hp))).mpr (Filter.Eventually.of_forall (λi=>(P i).cast_A))
set_option maxRecDepth 4096 in
lemma rows_rule:(Rows p:Hy ℝ)=Abar p^64:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 exact ((phnat (α:=ℝ) (rpRows p hp)).eq_iff (pnp 64 (rpAbar p hp))).mpr (Filter.Eventually.of_forall (λi=>(P i).cast_rows))
set_option maxRecDepth 4096 in
lemma reso_rule:(reso p:Hy ℝ)=Abar p^4000:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 exact ((rpreso p hp).eq_iff (pnp 4000 (rpAbar p hp))).mpr (Filter.Eventually.of_forall (λi=>(P i).precision_eq))
set_option maxRecDepth 4096 in
lemma tests_rule:(tests p:Hy ℝ)=Abar p^400:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 exact ((phnat (α:=ℝ) (rptests p hp)).eq_iff (pnp 400 (rpAbar p hp))).mpr (Filter.Eventually.of_forall (λi=>(P i).cast_tests))
set_option maxRecDepth 4096 in
lemma bands_rule:(bands p:Hy ℝ)=Nbar p^200:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 exact ((phnat (α:=ℝ) (rpbands p hp)).eq_iff (pnp 200 (rpNbar p hp))).mpr (Filter.Eventually.of_forall (λi=>(P i).cast_d))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma cols_rule {p:fixed Stage} (f:Steps p):(cols f:Hy ℝ)<=Rows p:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 obtain ⟨r,F,hf⟩:=(rpSteps p hp).exists_rep f
 have g:Rep r.stage (cols f) (λi=>(F i).r.cols):=by
  have tp:=zm (Γ:=PUnit.{1}) (α:=λ _=>Stage) (I:=fixed Stage)
   (j:=r.stage) (e:=Prog.empty) (x:=p) (s:=λ _=>()) (y:=λi=>P (r i))
   zk (hp.reidx r)
  have tf:=zm (Γ:=(_:PUnit.{1})×Stage) (α:=λρ=>Step ρ.2)
   (j:=r.stage) (I:=Steps p) (x:=f)
   (e:=push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p)
   (s:=λi=>⟨(),P (r i)⟩) (y:=F) tp hf
  exact rep_read (j:=r.stage)
   ((ρ:(_:PUnit.{1})×Stage)×Step ρ.2) (λ _=>ℕ) (λρ=>ρ.2.r.cols)
   (push ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) (Steps p)
    (push PUnit.{1} (λ _=>Stage) (fixed Stage) Prog.empty p) f)
   (fixed ℕ) (zg (α:=λ _=>ℕ) (f:=λρ=>ρ.2.r.cols) tf (zs ℕ))
   (λi=>⟨⟨(),P (r i)⟩,F i⟩) tf
 apply (ple (phnat (α:=ℝ) g) (phnat (α:=ℝ) (rpRows p (hp.reidx r)))).mpr
 exact Filter.Eventually.of_forall (λi=>(F i).r.cols_le.trans (mul_le_of_le_one_left (by positivity) (F i).r.beta_rule.2))
set_option maxRecDepth 4096 in
instance:HFinite (Steps p):=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 exact ⟨(rep_finite (rpSteps p hp)).mpr (Filter.Eventually.of_forall λ _=>inferInstance)⟩
set_option maxRecDepth 4096 in
lemma step_rule:(hcard (Steps p):Hy ℝ)<=Abar p^3:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 apply (ple (phnat (α:=ℝ) (rep_hcard (rpSteps p hp))) (pnp 3 (rpAbar p hp))).mpr
 exact Filter.Eventually.of_forall (λi=>by rw [Nat.card_eq_fintype_card];exact (P i).card_step)
set_option maxRecDepth 4096 in
lemma bands_dyadic:∃ k:Hy ℕ,bands p=2^k:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 apply (zw (q:=λi (k:ℕ)=>(P i).e.d=2^k) (zs ℕ) (λ _ r _ h =>
  ze ((rpbands p hp).reidx r) (ppow (zs (2:ℕ)) h))).mpr
 exact Filter.Eventually.of_forall (λi=>by
  obtain ⟨k,hk⟩:=(P i).dyadic
  exact ⟨k*200,show (P i).n^200=_ by rw [hk,pow_mul]⟩)
set_option maxRecDepth 4096 in
lemma tests_dyadic:∃ k:Hy ℕ,tests p=2^k:=by
 obtain ⟨j,P,hp⟩:=exists_rep_hy p
 apply (zw (q:=λi (k:ℕ)=>(P i).tests=2^k) (zs ℕ) (λ _ r _ h =>
  ze ((rptests p hp).reidx r) (ppow (zs (2:ℕ)) h))).mpr
 exact Filter.Eventually.of_forall (λi=>by
  obtain ⟨k,hk⟩:=(P i).dyadic
  exact ⟨k*500*400,by unfold Stage.tests Stage.A;rw [hk,pow_mul,pow_mul]⟩)
variable (G:Scale) [Track p G]
set_option maxRecDepth 4096 in
lemma link:Nbar p=((meter p G).q:Hy ℝ)^128:=rate
set_option maxRecDepth 4096 in
lemma A_mod:G.Mod (Abar p):=by
 rw [A_rule,link p G]
 have h:G.Mod ((meter p G).q:Hy ℝ):=Grow.of_not_flip (meter p G).q_trigger.1
 exact (h.pow _).pow _
set_option maxRecDepth 4096 in
lemma rows_mod:G.Mod (Rows p):=by rw [rows_rule];exact (A_mod p G).pow _
set_option maxRecDepth 4096 in
instance:G.Small (Steps p) :=
 ⟨inferInstance,Scale.Mod.of_between ((A_mod p G).pow _) (trop_hnatCast _) (step_rule p)⟩
set_option maxRecDepth 4096 in
instance:G.Small (HFin (Rows p)):=Scale.small_hFin (rows_mod p G)
set_option maxRecDepth 4096 in
instance {p:fixed Stage} (G:Scale) [Track p G] (f:Steps p):G.Small (HFin (cols f)) :=
 Scale.small_hFin (Scale.Mod.of_between (rows_mod p G) (trop_hnatCast _) (cols_rule f))
set_option maxRecDepth 4096 in
lemma rows_pow:Rows p=(meter p G).q^(4096000:ℕ):=by
 apply hnatCast_inj (α:=ℝ) |>.mp
 rw [rows_rule,A_rule,link p G,hnatCast_pow,←pow_mul,←pow_mul]
end Track
end Geo
namespace Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank.Housing
variable {G:Scale} {kx:Sig G} {C:HX G kx}
set_option maxRecDepth 4096 in
def Active (L:(fixed ℝ)) {e:(fixed Housing.Env)} {S:(readType ((_:PUnit.{1})×Housing.Env) (λρ=>Stock ρ.2.d) (push _ (λρ=>Housing.Env) _ Prog.empty (e)))} {V:C.Obj}
  (a:Action e S V):Prop :=
 ∀ (g:(readType ((ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d) (λρ=>ρ.2.Table) (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S)))),(readProp ((ρ:(_:(ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d)×ℝ)×ρ.1.2.Table) (λρ=>Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2⁻¹ ρ.2) (push _ (λρ=>ρ.1.2.Table) _ (push _ (λρ=>ℝ) _ (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S)) (L)) (g)))->(a.gate g).ker = ⊥
set_option maxRecDepth 4096 in
def Veto (L:(fixed ℝ)) (e:(fixed Housing.Env)) (S:(readType ((_:PUnit.{1})×Housing.Env) (λρ=>Stock ρ.2.d) (push _ (λρ=>Housing.Env) _ Prog.empty (e)))):Prop :=
 ∀ {G:Scale} {kx:Sig G} {C:HX G kx} (h:EjS 2<=G) (V:C.Obj),
  V.dim=1->(Hom.id V+Hom.id V).ker = ⊥ →
  ∀ a:Action e S V,Active L a -> ¬ SAM.Port (clock h) V
set_option maxRecDepth 4096 in
def Can (L:(fixed ℝ)) (e:(fixed Housing.Env)):Prop :=
 ∃ S:(readType ((_:PUnit.{1})×Housing.Env) (λρ=>Stock ρ.2.d) (push _ (λρ=>Housing.Env) _ Prog.empty (e))),(readProp ((ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d) (λρ=>Housing.Fits ρ.1.2 ρ.2) (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S)))/\Veto L e S
set_option maxRecDepth 4096 in
def Goal:Prop :=
 ∀ L:(fixed ℝ),Large L->Can L (env L)
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
variable {ι α:Type} [Fintype ι]
open Classical SignalLab
variable (f:α->Gal(K/ℚ)->K) (l:ι->α) (k:ι->ℤ)
def outer:Matrix ι ι P.F :=
 Matrix.diagonal (λi=>P.ι ((liftUnit P X.j (f (l i)))⁻¹^k i:P.Tˣ))
def whirl (σ:Gal(K/ℚ)):Matrix ι ι K:=Matrix.diagonal (λi=>f (l i) σ^k i)
def trimNib:=penNib (X.outer f l k)
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma trim_cancel :
  (X.trimNib f l k).comp (X.trimNib f l (-k)) = .id:=by
 have e:X.outer f l k*X.outer f l (-k)=1:=by
  rw [outer,outer,Matrix.diagonal_mul_diagonal]
  ext i j;obtain rfl|ne:=eq_or_ne i j
  · rw [Matrix.diagonal_apply_eq,← map_mul,← Units.val_mul,Pi.neg_apply,zpow_neg,
     mul_inv_cancel];simp
  · simp [ne]
 rw [trimNib,trimNib,← penNib_mul,e,penNib_one]
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma trim_preserves (L:P.Lattice) :
   lanes ι L<=(lanes ι L).comap (X.trimNib f l k):=by
 rw [trimNib,penNib_le]
 intro i j
 obtain rfl|ne:=eq_or_ne i j
 · rw [outer,Matrix.diagonal_apply_eq]
   exact scale_ι ..
 · rw [outer,Matrix.diagonal_apply_ne _ ne,← map_zero P.ι];exact scale_ι ..
variable {f}
variable (u:∀ a,TensorUnit p (f a))
omit [Fintype ι] in
include u in
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma whirl_ok (σ:Gal(K/ℚ)) (i j) (v:FinEmb K p) :
   ‖v (σ (whirl f l k σ i j))‖ <= 1:=by
 unfold whirl
 obtain rfl|ne:=eq_or_ne i j
 · have h : ‖v (σ (f (l i) σ))‖ = 1:=(u (l i)).2 σ (PrismRaw.changeColor v σ)
   rw [Matrix.diagonal_apply_eq,map_zpow₀,map_zpow₀,norm_zpow,h,one_zpow]
 · simp [ne]
include u
variable [PrismAPI]
set_option maxHeartbeats 470000 in
set_option maxRecDepth 4096 in
lemma outer_ratio (σ:Gal(K/ℚ)) :
   ∃ ξ:α->P.Fˣ,
     (∀ a,P.ι (P.β (X.j,σ)) ∣ (ξ a:P.F) - 1) ∧
     X.outer f l k*P.float (whirl f l k σ) =
      Matrix.diagonal (λi=>((ξ (l i)^k i:P.Fˣ):P.F)):=by
 have fu (a):IsUnit (f a σ):=by
   rw [isUnit_iff_ne_zero];intro h
   have:=(u a).2 σ v;simp [h] at this
 let g a:=liftUnit P X.j (f a)
 let ξ a:=(Units.map P.ι.toMonoidHom ((g a)⁻¹)) *
   Units.map P.κ.toMonoidHom (fu a).unit
 refine ⟨ξ,λa=>P.atX_eq.mp ?_,?_⟩
 · change P.atX _ (P.ι ↑((g a)⁻¹)*P.κ (f a σ))=_
   have e:=lift_at P X.j (u a) σ
   rw [map_mul,← e,← map_mul,← map_mul,← Units.val_mul]
   simp [g]
 · ext i j;rw [outer,Matrix.diagonal_mul,whirl,float,Matrix.map_apply]
   obtain rfl|ne:=eq_or_ne i j
   · rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
     unfold ξ
     rw [mul_zpow,← map_zpow,← map_zpow,Units.val_mul]
     congr 1
     change _=P.κ (↑((fu _).unit^k i))
     simp
   · simp [ne]
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
