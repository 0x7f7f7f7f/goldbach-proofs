import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P088
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory
namespace RFS.FinSum.Bin.Respects
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 (h:b.Respects e) (s:S.menu)
private lemma shift_le (u d) (L:((S.slot s).loc u).Lat) :
  (h.board s).shift u d (b.ind s u L)<=b.ind s u ((S.slot s).shift u d L) :=
 ((h.board s).shift_le _).mpr
  (h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
   (by rw [D.rename_pow];exact (S.slot s).sends_shift ..))
private lemma shift (u d) (L:((S.slot s).loc u).Lat) :
  (h.board s).shift u d (b.ind s u L)=b.ind s u ((S.slot s).shift u d L):=by
 refine le_antisymm (h.shift_le ..) ?_
 have k:=(h.board s).shift_mono u d (h.shift_le s u (-d) ((S.slot s).shift u d L))
 rwa [← Board.shift_add,← Board.shift_add,add_neg_cancel,neg_add_cancel,
  Board.shift_zero,Board.shift_zero] at k
lemma stable_board {X} (k:(S.slot s).Stable (b.pre s X)) :
  (h.board s).Stable X:=by
 intro q d
 have r:=D.rat_lift (D.rat_pow q d)
 change (b.patch s s _).Stable X
 rw [patch,Hom.patch_eq (h.stable_vLo s r) (h.stable_vHi s r),
  Hom.Stable]
 refine (Hom.interval_map_le _ _ _ _ _ _ _ _ _).mpr ?_
 rw [D.rename_pow]
 exact k _ _
lemma cal_board {X} (k:(S.slot s).Cal (b.pre s X)) :
  (h.board s).Cal X:=by
 refine ⟨h.stable_board s k.stable,λu => ?_⟩
 have k₀:(S.slot s).Cal (b.vLo s):=S.tie.cal_view s b.fine_lo.good
 let L:=(S.slot s).base u
 rw [← (h.board s).idx_shift_one u (h.stable_board s k.stable) (b.ind s u L),h.shift]
 change ((b.span s 0).red u X).idx _ _=_
 unfold span
 erw [Bundle.red_interval]
 unfold ind
 erw [Tower.Sub.idx_intervalSub]
 change ((S.slot s).red u (b.pre s X)).idx _ _ -
  ((S.slot s).red u (b.vLo s)).idx _ _=_
 rw [(S.slot s).idx_shift_one u k.stable,(S.slot s).idx_shift_one u k₀.stable,
  k.eq,k₀.eq,b.len_pre,mul_add]
 exact add_sub_cancel_right ..
lemma integral_vert {T:D.R} (k:T.Good D.n) {w w'} (hw:w+T.cost D.n<=w') :
  (b.span s w).Integral (b.span s w') ((h.board s).vert T):=by
 apply b.integral_patch s (h.stable_vLo_vert s k.rat) (h.stable_vHi_vert s k.rat)
 apply b.valid.current.integral_vert s (k.rename h.inj) (h.stable_rename k.rat)
 rw [Op.cost_rename h.inj,add_assoc]
 exact add_le_add_right hw _
abbrev slot:Plate D S.W s.val where
 toBoard:=h.board s
 calibrated:=h.cal_board s (by rw [pre,Cut.pre_top];exact S.tie.cal_view s b.fine_hi.good)
 fee_id:=b.fee_span_id s
 fee_pow q w w' d hd hw:=h.integral_vert s (D.good_pow q hd)
  (by rw [D.cost_pow q hd];exact hw)
 pow_other u q hq d:=h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
  (by rw [D.rename_pow];exact (b.valid.plate s).pow_other u hq d)
 le_enf u:=Tower.Sub.intervalLat_mono _ _ _ ((b.valid.plate s).le_enf u)
 ram u:=by
  change ((b.ind s u _).down _)<=_
  rw [ind,← Tower.Sub.intervalLat_down]
  exact Tower.Sub.intervalLat_mono _ _ _ ((b.valid.plate s).ram u)
lemma slot_vol:(h.slot s).obj.vol=s.val.width*b.mass:=b.span_vol s
lemma slot_pr (A) :
  (h.slot s).pr A=b.patch s s ((S.slot s).pr A):=by
 change b.patch s s ((S.slot s).act (D.rename e _))=_
 rw [D.rename_proj]
lemma slot_vert_intervalMap {T:D.R} (k:T.Rat D.n) :
  (h.slot s).vert T=((S.slot s).vert (Op.rename e T)).intervalMap _ _ _ _
   (h.stable_vLo_vert s k) (h.stable_vHi_vert s k) :=
 Hom.patch_eq _ _
lemma slot_cal {U} (k:(S.slot s).Cal (b.pre s U)):(h.slot s).Cal U :=
 h.cal_board s k
end Bin.Respects
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Pas
structure Layer (D:Script) (s:Stamp) (ι:Type) where
 block:(Arr D.S (fixed ι))
 t:ι->Option Stamp
 thin (i v):t i=some v->v.Thin s
variable {D:Script} {s:Stamp} {ι:Type}
def depth (D:Script):(Arr (fixed (Option Stamp)) (fixed ℕ)) :=
 (by refine (im (ad start D.6) _).pick ?_;exact (λρ v=>Option.elim v 0 λt=>Stamp.m t ρ.2))
def Layer.level (A:Layer D s ι):(Arr D.S (fixed ℕ)) :=
 (by refine (im (ad (ad (ad start D.5) (depth D)) A.1) _).pick ?_;exact (λρ=>ρ.1.2 ∘ A.t ∘ ρ.2))
def Gauge.index (g:Gauge D):(Arr D.S (fixed ℕ)):=(by refine (im (ad (ad (ad start D.5) g.4) g.5) _).pick ?_;exact (λρ i=>(ρ.2.get i).val))
def Slides (g:Gauge D) (lo hi:Layer D s ι):Prop :=
 ∀ i j,lo.level i<=hi.level j+(g.index i - g.index j)
namespace Square
variable (S:Square D)
def curtain (s:S.menu) [Fintype ι] (A:Layer D s.val ι) :=
 S.web s A.block A.t
def LeakLaw:Prop :=
 ∀ (s:S.menu) {ι:Type} [Fintype ι] (g:Gauge D) (lo hi:Layer D s.val ι),Slides g lo hi →
  (S.slot s).gain (S.slot s).base (((S.slot s).act (g.G 0)).map (S.curtain s hi)) ≤
   (S.slot s).gain (S.slot s).base (S.curtain s lo)
end Square
namespace Layer
variable (A:Layer D s ι)
lemma hit (i:ι) (x) (e:A.block x=std i) :
  A.level x=depth D (std (A.t i)):=by
 unfold level;(revert e;refine (ask (ad (ad (ad (ad start D.S) A.block) x) (depth D)) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,x⟩,cap4⟩ e);exact congrArg (λz=>cap4 (A.t z)) e
lemma bound (x):A.level x<=Slot.m (std s) D.n:=by
  unfold level depth
  (refine (ask (ad (ad (ad (ad start D.S) D.n) A.block) x) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,x⟩)
  suffices ∀ i,(A.t i).elim 0 (λt=>t.m _)<=_ from this _
  intro i
  cases h:A.t i with
  | none=>exact Nat.zero_le _
  | some t =>
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (A.thin i t h).2 (by positivity))
end Layer
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
lemma kayak_card (K:NSA.Obj.{0}) (k:HFinite K) (n:Nonempty K) :
  (1:fixed ℝ)<=hcard K:=by
 revert k n
 refine (ask (ad start K) _).use ?_
 rintro ⟨_,K⟩ k n
 exact_mod_cast Nat.card_pos
lemma freeze (coarse:ledgerD<=G) (dim:V.dim=1)
   {J I:NSA.Obj.{0}} [Air I] [Testable J] [Nonempty J]
   (F:I->J->V.Flag) (lf:Legal F) (wf:∀ i j,(F i j).Within 0 1)
   (δ:G.R) (p:0<δ) (m:ledgerD.Mod δ.val⁻¹) :
   ∃ (W:C.Obj) (Y:I->W.Flag),
    Stack V W/\1<=W.dim/\ledgerD.Mod W.dim.val ∧
    Legal Y/\(∀ i,(Y i).Within 0 1) ∧
    (∀ i i',F i=F i'→Y i=Y i') ∧
    ∀ i i', |e (Y i) (Y i')/W.dim - ravg (λj=>e (F i j) (F i' j))| <= δ:=by
 let c (z:(ProdObj I I)) (j:J):=e (F (ifst z) j) (F (isnd z) j)
 have small z j:ledgerD.Mod (c z j).val:=by
   have u:c z j<=1:=e_unit dim (wf ..) (wf ..)
   have n:0<=c z j:=e_nonneg ..
   (exact Grow.of_nonneg_le n u)
 have lc:Legal c:=by
   refine legal_fun λ _ _ hz=>plot_fun λQ u _ hj => ?_
   exact ((legal_e.map (legal_auto V Q)).app ((lf.map (legal_ifst.map (hz.reindex u))).app hj)).app
    ((lf.map (legal_isnd.map (hz.reindex u))).app hj)
 obtain ⟨K,d,g,k,n,x,a⟩:=Scale.empirical coarse ((Air.log _).mono root_le_ledger)
   (HDist.unif J) c lc small δ p m
 let W:=(HX.Obj.pi (λ _:K=>V))
 have eq:W.dim=G.res (hcard K):=by
   unfold W;rw [dim_pi _,dim,Scale.sum_const,mul_one];exact legalK V
 have low:=kayak_card K k n
 have:=Scale.Small.testable G K
 have cm:=ledgerD.small_mod K
 have lv:Legal (λ _:K=>V):=legalK V
 have lx (i:I):Legal (λb=>F i (x b)) :=
   legal_fun λQ _ hb=>(lf.map (legal_auto i Q)).app ((legal_ieval_const x).map hb)
 let Y (i:I):W.Flag:=Flag.pi (λb=>F i (x b)) lv (lx i)
 have lY:Legal Y:=by
   refine legal_fun λQ _ hi=>Flag.plot_pi (J:=λ _:Q=>K)
    (d:=λ _=>g) (legal_auto K Q) (lv Q) (plot_fun λ _ t _ hb => ?_)
    (λ _=>lv) (λ _=>lx _)
   exact (lf.map (hi.reindex t)).app ((legal_ieval_const x).map hb)
 have nd:1<=W.dim:=by
   rw [eq,← G.res_one]
   exact (Scale.res_le_iff G.mod_one (cm.mono coarse)).mpr (.of_le low)
 have md:ledgerD.Mod W.dim.val:=by
   rw [eq]
   exact ((Scale.res_approx (cm.mono coarse)).symm.shrink coarse).bounded cm
 refine ⟨W,Y,(Stack.refl V).power K,nd,md,lY,
   λ _=>Flag.within_pi (λ _=>wf ..), ?_, ?_⟩
 · intro i j h;unfold Y;simp [h]
 · intro i j
   unfold e Y
   have le:Legal (λb=>(F i (x b)).d (F j (x b))^2) :=
    legal_fun λQ _ hb=>((legal_e.map (legal_auto V Q)).app ((lx i).map hb)).app
     ((lx j).map hb)
   rw [Flag.d_sq_pi,eq, <- rexpect_unif le]
   simpa [c,e] using a (ipair i j)
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open ShelfModel Transfer Transfer.Prog
universe u v w
variable {Γ:Type u} {C:Context Γ}
abbrev askWire (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (with_reducible apply selfModelB1)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply constV | apply emptyV | apply pushV
       | apply packInterD | apply typeV | apply dataD | apply mapV | apply mapV₂
       | apply evalAt
       | apply ltAt | apply leAt | apply finiteAt | apply truthAt
       | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV) | (intro)
       | (dsimp +instances only [im,imB1,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
end
end OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
namespace Input
variable (z:Input) {I:NSA.Obj.{0}}
lemma packs [sm:z.G.Small I] (w:I->z.Reg) (hw:Legal w:=by first | assumption | exact legal_fun λP _ _=>legal_auto _ P) :
    (readProp ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Frame)×Shape ρ.2.g)×(ρ.1.1.2->Shape ρ.1.2.g)) (λρ=>∃ (x:Finite ρ.1.1.1.2),ρ.1.2=Shape.pi ρ.2) (push _ (λρ=>ρ.1.1.2->Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ (push _ (λρ=>Type) _ Prog.empty (I)) (z.2)) ((z.many w).1)) (z.skeleton w))):=by
  classical
  have f:IsHFinite I:=sm.finite.out
  have e:=z.many_base w hw
  revert f e
  refine (askWire (adB1 (adB1 (adB1 (adB1 start I) z.f) (z.many w).val) (z.skeleton w)) _).use ?_
  rintro ⟨⟨⟨⟨_,I⟩,F⟩,W⟩,A⟩ fin e
  change Finite I at fin
  change W=(if h:Finite I then Shape.pi A else Shape.empty F.g) at e
  exact ⟨fin,e.trans (dite_eq_left fin)⟩
private lemma toSmall [a:z.knobs.Ar I]:z.G.Small I:=a.size
instance [z.G.Small I]:z.knobs.Ar I:=⟨inferInstance⟩
local instance rinsteb66ccd6:rankInstanceType (@toSmall) := @toSmall
private lemma wireR_legal_zero:Legal (λA B=>(0:z.knobs.Arr A B)):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 _ w8=>(Plot.app (Plot.app (legal_zero z w5) (w4.reindex w6)) w8))))))
private lemma wireR_legal_hadd:Legal (λA B (f g:z.knobs.Arr A B)=>f+g):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λw13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_add z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) w16))))))))))
private lemma wireR_legal_neg:Legal (λA B (f:z.knobs.Arr A B) => -f):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λw9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (legal_neg z w9) ((w4.reindex w6).reindex w10)) (w8.reindex w10)) w12))))))))
private lemma wireR_legal_hsub:Legal (λA B (f g:z.knobs.Arr A B)=>f-g):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λw13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_sub z w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) w16))))))))))
private lemma wireR_legal_prod:Legal (@HX.Knobs.prod z.knobs):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 _ w8=>(plot_subtype_mk (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8)))))))))
private lemma wireR_legal_id:Legal (@HX.Knobs.id z.knobs):=by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (plot_val w4))))))
private lemma wireR_legal_comp:Legal (@HX.Knobs.Arr.comp z.knobs):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λ _ w14 _ w16=>(plot_fun (λw17 w18 _ w20=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) (plot_val ((((w4.reindex w6).reindex w10).reindex w14).reindex w18))) (plot_val (((w8.reindex w10).reindex w14).reindex w18))) (plot_val ((w12.reindex w14).reindex w18))) (w16.reindex w18)) w20)))))))))))))
private lemma wireR_legal_pair:Legal (@HX.Knobs.Arr.pair z.knobs):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λ _ w14 _ w16=>(plot_fun (λw17 w18 _ w20=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) (plot_val ((w12.reindex w14).reindex w18))) (plot_val ((((w4.reindex w6).reindex w10).reindex w14).reindex w18))) (plot_val (((w8.reindex w10).reindex w14).reindex w18))) (w16.reindex w18)) w20)))))))))))))
private lemma wireR_legal_fst:Legal (@HX.Knobs.fst z.knobs):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 _ w8=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8))))))))
private lemma wireR_legal_snd:Legal (@HX.Knobs.snd z.knobs):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 _ w8=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8))))))))
private lemma wireR_legal_inl:Legal (@HX.Knobs.inl z.knobs):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 _ w8=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8))))))))
private lemma wireR_legal_inr:Legal (@HX.Knobs.inr z.knobs):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 _ w8=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8))))))))
private lemma wireR_legal_pi:Legal (λI [z.knobs.Ar I] => @HX.Knobs.pi z.knobs I):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 ai _=>(Plot.app (Plot.app (legal_many z w5) (w4.reindex w6)) (plot_proof λj=>(ai j).size)))))))
private lemma wireR_legal_tuple:Legal (λA I [z.knobs.Ar I] => @HX.Knobs.tuple z.knobs A I):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λ _ w6 _ w8=>(plot_fun (λ _ w10 ai _=>(plot_fun (λw13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_tuple z w13) ((w8.reindex w10).reindex w14)) (plot_proof λj=>(ai (w14 j)).size)) (((w4.reindex w6).reindex w10).reindex w14)) w16))))))))))
private lemma wireR_legal_eval:Legal (λI [z.knobs.Ar I] => @HX.Knobs.eval z.knobs I):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 ai _=>(Plot.app (Plot.app (legal_eval z w5) (w4.reindex w6)) (plot_proof λj=>(ai j).size)))))))
private lemma wireR_legal_diag:Legal (λI [z.knobs.Ar I] => @HX.Knobs.diag z.knobs I):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 ai _=>(Plot.app (Plot.app (legal_diag z w5) (w4.reindex w6)) (plot_proof λj=>(ai j).size)))))))
private lemma wireR_legal_single:Legal (λI [z.knobs.Ar I] => @HX.Knobs.single z.knobs I):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 ai _=>(Plot.app (Plot.app (legal_single z w5) (w4.reindex w6)) (plot_proof λj=>(ai j).size)))))))
private lemma wireR_legal_subtotal:Legal (λI [z.knobs.Ar I] => @HX.Knobs.subtotal z.knobs I):=by exact (λ _=>(plot_fun (λ _ _ _ w4=>(plot_fun (λw5 w6 ai _=>(Plot.app (Plot.app (legal_subtotal z w5) (w4.reindex w6)) (plot_proof λj=>(ai j).size)))))))
private lemma wireR_fst_inl:∀ (A B:z.knobs.Wire),(HX.Knobs.fst A B).comp (HX.Knobs.inl ..)=HX.Knobs.id A:=by intro A B;refine (askWire (adB1 (adB1 (adB1 start z.f) A.val) B.val) _).use ?_;intro;rfl
private lemma wireR_fst_inr:∀ (A B:z.knobs.Wire),(HX.Knobs.fst A B).comp (HX.Knobs.inr ..)=0:=by intro A B;refine (askWire (adB1 (adB1 (adB1 start z.f) A.val) B.val) _).use ?_;intro;rfl
private lemma wireR_snd_inl:∀ (A B:z.knobs.Wire),(HX.Knobs.snd A B).comp (HX.Knobs.inl ..)=0:=by intro A B;refine (askWire (adB1 (adB1 (adB1 start z.f) A.val) B.val) _).use ?_;intro;rfl
private lemma wireR_snd_inr:∀ (A B:z.knobs.Wire),(HX.Knobs.snd A B).comp (HX.Knobs.inr ..)=HX.Knobs.id B:=by intro A B;refine (askWire (adB1 (adB1 (adB1 start z.f) A.val) B.val) _).use ?_;intro;rfl
private lemma wireR_sum_id:∀ (A B:z.knobs.Wire),(HX.Knobs.inl A B).comp (HX.Knobs.fst ..)+(HX.Knobs.inr A B).comp (HX.Knobs.snd ..)=HX.Knobs.id _:=by
 intro a b
 refine (askWire (adB1 (adB1 (adB1 start z.f) a.val) b.val) _).use ?_
 rintro ⟨⟨⟨_,F⟩,a⟩,b⟩
 apply LinearMap.ext
 rintro ⟨x,y⟩
 simp
private lemma wireR_fst_pair:∀ {A B D:z.knobs.Wire} (f:z.knobs.Arr D A) (g:z.knobs.Arr D B),(HX.Knobs.fst ..).comp (f.pair g)=f:=by intro A B D f g;refine (askWire (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) D.val) A.val) B.val) f) g) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,F⟩,D⟩,A⟩,B⟩,f⟩,g⟩;apply LinearMap.ext;intro x;simp
private lemma wireR_snd_pair:∀ {A B D:z.knobs.Wire} (f:z.knobs.Arr D A) (g:z.knobs.Arr D B),(HX.Knobs.snd ..).comp (f.pair g)=g:=by intro A B D f g;refine (askWire (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) D.val) A.val) B.val) f) g) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,F⟩,D⟩,A⟩,B⟩,f⟩,g⟩;apply LinearMap.ext;intro x;simp
private lemma wireR_eval_diag:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] (A:z.knobs.Wire) (i:I),(HX.Knobs.eval (λ _=>A) i).comp (HX.Knobs.diag _ _)=HX.Knobs.id A:=by
 intro I ai a i
 have sm:z.G.Small I:=ai.size
 obtain ⟨a,h⟩:=a
 have pw:=z.packs (λ _:I=>⟨a,h⟩)
 (revert pw;refine (askWire (adB1 (adB1 (adB1 (adB1 (adB1 start I) z.f) (z.many (λ _:I=>⟨a,h⟩)).val) a) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,a⟩,i⟩ pw)
 change Shape F0.g at a
 change ∃ t:Finite I,W=Shape.pi (λ _:I=>a) at pw
 rcases pw with ⟨fin,rfl⟩
 simp
private lemma wireR_subtotal_empty:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] {A:z.knobs.Wire},HX.Knobs.subtotal (I:=I) A IPred.emptyP=0:=by
 intro I ai a
 have sm:z.G.Small I:=ai.size
 obtain ⟨a,h⟩:=a
 have pw:=z.packs (λ _:I=>⟨a,h⟩)
 (revert pw;refine (askWire (adB1 (adB1 (adB1 (adB1 start I) z.f) (z.many (λ _:I=>⟨a,h⟩)).val) a) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,a⟩ pw)
 change Shape F0.g at a
 change ∃ t:Finite I,W=Shape.pi (λ _:I=>a) at pw
 rcases pw with ⟨fin,rfl⟩
 simp
open Classical in
private lemma wirePlusCalc {I:Type} [Finite I] {M:Type} [AddCommMonoid M]
  (p:I->Prop) (i:I) (φ:I->M) (hi:¬ p i) :
  (∑ᶠ j, @ite M (j=i\/p j) (Classical.propDecidable _) (φ j) 0) =
  φ i+(∑ᶠ j,if p j then φ j else 0):=by
 let:=Fintype.ofFinite I
 simp only [finsum_eq_sum_of_fintype]
 rw [← Finset.add_sum_erase Finset.univ (λj => @ite M (j=i\/p j) (Classical.propDecidable _) (φ j) 0) (Finset.mem_univ i)]
 rw [← Finset.add_sum_erase Finset.univ (λj=>if p j then φ j else 0) (Finset.mem_univ i)]
 have hd : @ite M (i=i\/p i) (Classical.propDecidable _) (φ i) 0=φ i:=by
  apply ite_eq_left
  exact Or.inl rfl
 rw [hd,ite_eq_right hi,zero_add]
 congr 1
 refine Finset.sum_congr rfl λj hj => ?_
 simp [(Finset.mem_erase.mp hj).1]
set_option maxHeartbeats 190000 in
private lemma wireR_subtotal_plus:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] (A:z.knobs.Wire) {p:IPred I} {i:I} (hi:i∉p),HX.Knobs.subtotal A (IPred.plus i p)=HX.Knobs.eval (λ _=>A) i+HX.Knobs.subtotal A p:=by
 intro I ai a p i hi
 have sm:z.G.Small I:=ai.size
 obtain ⟨a,h⟩:=a
 have pw:=z.packs (λ _:I=>⟨a,h⟩)
 let d1:=Pin21.extend start I constV
 let d2:=Pin21.extend d1 z.f constV
 let d3:=Pin21.extend d2 (z.many (λ _:I=>⟨a,h⟩)).val (typeV (pushV emptyV here))
 let d4:=Pin21.extend d3 a (typeV (pushV emptyV (prev here)))
 let d5:=Pin21.extend d4 p (typeV (pushV (pushV emptyV (prev (prev (prev here)))) constV))
 let d6:=Pin21.extend d5 i (prev (prev (prev (prev here))))
 revert hi
 revert pw
 refine (askWire d6 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev here));rfl;rfl));rfl;rfl));(apply impV;(apply negV;(apply truthAt;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);apply constV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl)));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply hereD <;> rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev here));rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl))))
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,a⟩,p⟩,i⟩ pw hi
 change Shape F0.g at a
 change ∃ t:Finite I,W=Shape.pi (λ _:I=>a) at pw
 rcases pw with ⟨fin,rfl⟩
 simp
 change ¬ p i at hi
 exact wirePlusCalc p i (λj=>LinearMap.proj (R:=F0.g.𝕜) (φ:=λ _:I=>a.Sig) j) hi
set_option maxHeartbeats 190000 in
private lemma wireR_eval_tuple:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] {A:z.knobs.Wire} {W:I->z.knobs.Wire} {f:∀ i,z.knobs.Arr A (W i)} {i:I} (hW:Legal W) (hf:Legal f),(HX.Knobs.eval W i).comp (HX.Knobs.tuple f)=f i:=by
 intro I ai a w f i hw hf
 have sm:z.G.Small I:=ai.size
 letI:Testable I:=Scale.Small.testable z.G I
 obtain ⟨w,h,rfl⟩:=z.unpack hw
 have he:(opack λj=>ibox (f j)) i=ibox (f i):=opack_apply hf.boxed i
 have pw:=z.packs (z.reg w h) hw
 let d1:=Pin21.extend start I constV
 let d2:=Pin21.extend d1 z.f constV
 let d3:=Pin21.extend d2 (z.many (z.reg w h)).val (typeV (pushV emptyV here))
 let d4:=Pin21.extend d3 w (typeV (pushV (pushV emptyV (prev (prev here))) (typeV (pushV emptyV (prev here)))))
 let d5:=Pin21.extend d4 a.val (typeV (pushV emptyV (prev (prev here))))
 let d6:=Pin21.extend d5 (opack λj=>ibox (f j)) (typeV (pushV (pushV emptyV (prev (prev (prev (prev here))))) constV))
 let d7:=Pin21.extend d6 i (prev (prev (prev (prev (prev here)))))
 have hyS:Val d7 (ieval w i) (a:=λt=>Shape t.1.1.1.1.1.2.g) (λt=>t.1.1.1.2 t.2):=by
   apply dataD
   · apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV
     · exact prev (prev (prev (prev (prev (prev here)))))
     · exact typeV (pushV emptyV (prev (prev (prev (prev (prev here))))))
     · exact prev (prev (prev here))
     · exact here
   · rfl
   · rfl
 let d8:=Pin21.extend d7 (f i) (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here)))))) (prev (prev here))) hyS))
 revert he
 revert pw
 refine (askWire d8 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev (prev here)))))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl));(apply impV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);apply constV;(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl));(apply hereD <;> rfl);rfl;rfl));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev (prev here)))))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev (prev here)))))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl))))
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,w⟩,a⟩,F⟩,i⟩,y⟩ pw he
 change I->Shape F0.g at w
 change ∃ t:Finite I,W=Shape.pi w at pw
 rcases pw with ⟨fin,rfl⟩
 change F i=GermKit.D.mk (a.Hom (w i)) y at he
 have hbox:∀ d:GermKit.D.{0},d=GermKit.D.mk (a.Hom (w i)) y →
     want (a.Hom (w i)) d.val=y:=by
   rintro _ rfl
   exact want_self _ _
 simp
 exact hbox (F i) he
set_option maxHeartbeats 190000 in
private lemma wireR_eval_single_self:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] {W:I->z.knobs.Wire} {i:I} (hW:Legal W),(HX.Knobs.eval W i).comp (HX.Knobs.single W i)=HX.Knobs.id _:=by
 intro I ai w i hw
 have sm:z.G.Small I:=ai.size
 letI:Testable I:=Scale.Small.testable z.G I
 obtain ⟨w,h,rfl⟩:=z.unpack hw
 have pw:=z.packs (z.reg w h) hw
 let d1:=Pin21.extend start I constV
 let d2:=Pin21.extend d1 z.f constV
 let d3:=Pin21.extend d2 (z.many (z.reg w h)).val (typeV (pushV emptyV here))
 let d4:=Pin21.extend d3 w (typeV (pushV (pushV emptyV (prev (prev here))) (typeV (pushV emptyV (prev here)))))
 let d5:=Pin21.extend d4 i (prev (prev (prev here)))
 revert pw
 refine (askWire d5 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev here)));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev here)));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev here)));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl));(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl)))
 rintro ⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,w⟩,i⟩ pw
 change I->Shape F0.g at w
 change ∃ t:Finite I,W=Shape.pi w at pw
 rcases pw with ⟨fin,rfl⟩
 ext;simp
set_option maxHeartbeats 190000 in
private lemma wireR_eval_single_of_ne:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] {W:I->z.knobs.Wire} {i j:I} (h:j≠i) (hW:Legal W),(HX.Knobs.eval W j).comp (HX.Knobs.single W i)=0:=by
 intro I ai w i j ne hw
 have sm:z.G.Small I:=ai.size
 letI:Testable I:=Scale.Small.testable z.G I
 obtain ⟨w,h,rfl⟩:=z.unpack hw
 have pw:=z.packs (z.reg w h) hw
 let d1:=Pin21.extend start I constV
 let d2:=Pin21.extend d1 z.f constV
 let d3:=Pin21.extend d2 (z.many (z.reg w h)).val (typeV (pushV emptyV here))
 let d4:=Pin21.extend d3 w (typeV (pushV (pushV emptyV (prev (prev here))) (typeV (pushV emptyV (prev here)))))
 let d5:=Pin21.extend d4 j (prev (prev (prev here)))
 let d6:=Pin21.extend d5 i (prev (prev (prev (prev here))))
 revert ne
 revert pw
 refine (askWire d6 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl));(apply impV;(apply negV;(apply eqV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl)));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl))))
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,w⟩,j⟩,i⟩ pw ne
 change I->Shape F0.g at w
 change ∃ t:Finite I,W=Shape.pi w at pw
 rcases pw with ⟨fin,rfl⟩
 ext;simp [ne]
private lemma wireR_codiag_single:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] (A:z.knobs.Wire) (i:I),(HX.Knobs.codiag I A).comp (HX.Knobs.single (λ _=>A) i)=HX.Knobs.id _:=by
 intro I ai a i
 have sm:z.G.Small I:=ai.size
 obtain ⟨a,h⟩:=a
 have pw:=z.packs (λ _:I=>⟨a,h⟩)
 (revert pw;refine (askWire (adB1 (adB1 (adB1 (adB1 (adB1 start I) z.f) (z.many (λ _:I=>⟨a,h⟩)).val) a) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,a⟩,i⟩ pw)
 change Shape F0.g at a
 change ∃ t:Finite I,W=Shape.pi (λ _:I=>a) at pw
 rcases pw with ⟨fin,rfl⟩
 let:=Fintype.ofFinite I
 ext;simp [finsum_eq_sum_of_fintype]
set_option maxHeartbeats 190000 in
private lemma wireR_comp_eval:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] {A B:z.knobs.Wire} (f:z.knobs.Arr A B) (g:z.knobs.Arr (HX.Knobs.pi (λ _:I=>A)) (HX.Knobs.pi (λ _:I=>B)))
 (h:∀ i,(HX.Knobs.eval (λ _:I=>B) i).comp g=f.comp (HX.Knobs.eval (λ _:I=>A) i)),f.comp (HX.Knobs.codiag I A)=(HX.Knobs.codiag I B).comp g:=by
 intro I ai a b f g hg
 have sm:z.G.Small I:=ai.size
 obtain ⟨a,h⟩:=a
 obtain ⟨b,k⟩:=b
 have pa:=z.packs (λ _:I=>⟨a,h⟩);have pb:=z.packs (λ _:I=>⟨b,k⟩)
 let d1:=Pin21.extend start I constV
 let d2:=Pin21.extend d1 z.f constV
 let d3:=Pin21.extend d2 (z.many (λ _:I=>⟨a,h⟩)).val (typeV (pushV emptyV here))
 let d4:=Pin21.extend d3 a (typeV (pushV emptyV (prev here)))
 let d5:=Pin21.extend d4 (z.many (λ _:I=>⟨b,k⟩)).val (typeV (pushV emptyV (prev (prev here))))
 let d6:=Pin21.extend d5 b (typeV (pushV emptyV (prev (prev (prev here)))))
 let d7:=Pin21.extend d6 f (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev here))) here))
 let d8:=Pin21.extend d7 g (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here)))))) (prev (prev (prev (prev here))))) (prev (prev here))))
 revert hg
 revert pb
 revert pa
 refine (askWire d8 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev here));rfl;rfl));rfl;rfl));(apply impV;(apply everyV;(case h=>(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl));(case k=>intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev (prev (prev here)))))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev (prev (prev here)))))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev (prev here)));rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev (prev (prev here)))))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev (prev (prev here)))))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl));rfl));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);rfl;rfl);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl)))))
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,F0⟩,A⟩,a⟩,B⟩,b⟩,f⟩,g⟩ pa pb hg
 change Shape F0.g at a b
 change ∃ t:Finite I,A=Shape.pi (λ _:I=>a) at pa
 rcases pa with ⟨fin,rfl⟩
 change ∃ t:Finite I,B=Shape.pi (λ _:I=>b) at pb
 rcases pb with ⟨_,rfl⟩
 let:=Fintype.ofFinite I
 apply LinearMap.ext
 intro x
 simp [finsum_eq_sum_of_fintype]
 refine Finset.sum_congr rfl λj hj => ?_
 simpa using (LinearMap.congr_fun (hg j) x).symm
set_option maxHeartbeats 190000 in
private lemma wireR_comp_codiag:∀ {I:NSA.Obj.{0}} [z.knobs.Ar I] {A B:z.knobs.Wire} (f:z.knobs.Arr A B),f.comp (HX.Knobs.codiag I A)=(HX.Knobs.codiag I B).comp (HX.Knobs.block (λ _=>f)):=by
 intro I hi A B f
 have ha:Legal (λ _:I=>A):=λJ=>plot_fun λM _ _ _=>legal_auto A M
 refine wireR_comp_eval z (I:=I) f _ ?_
 intro i
 apply wireR_eval_tuple z (W:=λ _:I=>B) (f:=λj=>f.comp (HX.Knobs.eval (λ _:I=>A) j))
 · exact λJ=>plot_fun λM _ _ _=>legal_auto B M
 · exact λJ=>plot_fun λM r x a =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (wireR_legal_comp z M)
     (legal_auto (HX.Knobs.pi (λ _:I=>A)) M)) (legal_auto A M)) (legal_auto B M)) (legal_auto f M))
     (Plot.app (Plot.app (Plot.app (Plot.app (wireR_legal_eval z M)
      (legal_auto I M)) (plot_proof (λ _=>hi))) (ha M)) a)
instance:z.knobs.Coherent where
 legal_zero := @wireR_legal_zero z
 legal_hadd := @wireR_legal_hadd z
 legal_neg := @wireR_legal_neg z
 legal_hsub := @wireR_legal_hsub z
 legal_prod := @wireR_legal_prod z
 legal_id := @wireR_legal_id z
 legal_comp := @wireR_legal_comp z
 legal_pair := @wireR_legal_pair z
 legal_fst := @wireR_legal_fst z
 legal_snd := @wireR_legal_snd z
 legal_inl := @wireR_legal_inl z
 legal_inr := @wireR_legal_inr z
 legal_pi := @wireR_legal_pi z
 legal_tuple := @wireR_legal_tuple z
 legal_eval := @wireR_legal_eval z
 legal_diag := @wireR_legal_diag z
 legal_single := @wireR_legal_single z
 legal_subtotal := @wireR_legal_subtotal z
 fst_inl := @wireR_fst_inl z
 fst_inr := @wireR_fst_inr z
 snd_inl := @wireR_snd_inl z
 snd_inr := @wireR_snd_inr z
 sum_id := @wireR_sum_id z
 fst_pair := @wireR_fst_pair z
 snd_pair := @wireR_snd_pair z
 eval_diag := @wireR_eval_diag z
 subtotal_empty := @wireR_subtotal_empty z
 subtotal_plus := @wireR_subtotal_plus z
 eval_tuple := @wireR_eval_tuple z
 eval_single_self := @wireR_eval_single_self z
 eval_single_of_ne := @wireR_eval_single_of_ne z
 codiag_single := @wireR_codiag_single z
 comp_codiag := @wireR_comp_codiag z
abbrev sig:HX.Sig z.G where
 toKnobs:=z.knobs
 arity:=inferInstance
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
variable {g:Grid} {C:Catalog g} {a b:Shape g}
def Projects (x:Bundle C a) (y:Bundle C b) (f:a.Hom b):Prop :=
 ∃ i:y.l.I ↪ x.l.I,
  ∃ h:∀ j,x.l.slot (i j)=y.l.slot j,
   ∀ v j,cast (congrArg (λk=>(C.shape k).Sig) (h j)) (x.coords v (i j)) =
    y.coords (f v) j
variable (F:Frame)
namespace Frame
def normOre {a:Shape F.g} (x:Bundle F.C a) :=
 x.l.total (λk=>F.rate (.key k))
def feeOre {a:Shape F.g} (x:Bundle F.C a) :=
 x.l.total (λk=>F.cost (.key k))
def feeMap {a b:Shape F.g} (x:Bundle F.C a) (f:a.Hom b):Oracle.Reader :=
 F.reader.fresh ⟨x.ctx,none,0,Flow.Test.exact 1 (λz i=>f (z i))⟩
end Frame
namespace Input
variable (z:Input)
def Ore (a:z.Reg):NSA.Obj.{1} :=
 (readType ((ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g) (λρ=>Bundle ρ.1.2.C ρ.2) (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (a.1)))
variable {a b:z.Reg}
def countOre (x:z.Ore a):(fixed ℝ):=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C ρ.2) (λρ=>ℝ) (λρ => ↑ρ.2.l.size) (push _ (λρ=>Bundle ρ.1.2.C ρ.2) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (a.1)) (x)) _ (zc (λw0=>(zx (z.2) (zs (Frame)) (λw1 w2=>(zd (a.1) (zt (zm zk w2)) (λw3 w4 w5=>(zd (x) (zt (zm (zm zk (w2.reidx w3)) w5)) (λw6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zs (ℝ)))))))))))))
def Fine (x:z.Ore a):=z.G.Mod (z.countOre x)
def prodOre (x:z.Ore a) (y:z.Ore b):z.Ore (z.pair a b) :=
 by
  let d1:=Pin21.extend start z.f constV
  let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
  let d3:=Pin21.extend d2 b.val (typeV (pushV emptyV (prev here)))
  let d4:=Pin21.extend d3 x (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
  let d5:=Pin21.extend d4 y (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))
  refine (im d5 (z.Ore (z.pair a b)) (d := ?_)).pick ?_
  · constructor
    (apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl))
  exact λρ=>ρ.1.2.prod ρ.2
lemma fine_prodOre {x:z.Ore a} {y:z.Ore b}
  (hx:z.Fine x) (hy:z.Fine y):z.Fine (z.prodOre x y):=by
 have:z.countOre (z.prodOre x y)=z.countOre x+z.countOre y:=by
  let d1:=Pin21.extend start z.f constV
  let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
  let d3:=Pin21.extend d2 b.val (typeV (pushV emptyV (prev here)))
  let d4:=Pin21.extend d3 x (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
  let d5:=Pin21.extend d4 y (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))
  refine (askWire d5 _ (d := ?_)).use ?_
  · constructor
    (apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl);(apply mapV₂;(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl)))
  rintro ⟨⟨⟨⟨⟨_,F⟩,a⟩,b⟩,x⟩,y⟩
  simp [SlotList.size,Bundle.prod,SlotList.prod,SlotList.ofFamily]
 unfold Fine
 rw [this]
 exact Scale.Mod.add hx hy
def normOre (x:z.Ore a):(fixed ℝ) :=
 (Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C ρ.2) (λρ=>ℝ) (λρ=>ρ.1.1.2.normOre ρ.2) (push _ (λρ=>Bundle ρ.1.2.C ρ.2) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (a.1)) (x)) _ (zc (λw0=>(zx (z.2) (zs (Frame)) (λw1 w2=>(zd (a.1) (zt (zm zk w2)) (λw3 w4 w5=>(zd (x) (zt (zm (zm zk (w2.reidx w3)) w5)) (λw6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zs (ℝ)))))))))))))
def feeOre (x:z.Ore a):(fixed ℝ) :=
 (Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C ρ.2) (λρ=>ℝ) (λρ=>ρ.1.1.2.feeOre ρ.2) (push _ (λρ=>Bundle ρ.1.2.C ρ.2) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (a.1)) (x)) _ (zc (λw0=>(zx (z.2) (zs (Frame)) (λw1 w2=>(zd (a.1) (zt (zm zk w2)) (λw3 w4 w5=>(zd (x) (zt (zm (zm zk (w2.reidx w3)) w5)) (λw6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zs (ℝ)))))))))))))
def feeMap (x:z.Ore a) (f:z.Map a b):Oracle.Read :=
 (Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Bundle ρ.1.1.2.C ρ.1.2)×ρ.1.1.2.Hom ρ.1.2) (λρ=>Oracle.Reader) (λρ=>ρ.1.1.1.1.2.feeMap ρ.1.2 ρ.2) (push _ (λρ=>ρ.1.1.2.Hom ρ.1.2) _ (push _ (λρ=>Bundle ρ.1.1.2.C ρ.1.2) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (a.1)) (b.1)) (x)) (f)) _ (zc (λw0=>(zx (z.2) (zs (Frame)) (λw1 w2=>(zd (a.1) (zt (zm zk w2)) (λw3 w4 w5=>(zd (x) (zt (zm (zm zk (w2.reidx w3)) w5)) (λw6 w7 w8=>(zd (b.1) (zt (zm zk ((w2.reidx w3).reidx w6))) (λw9 w10 w11=>(zd (f) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) w11)) (λw12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) (w11.reidx w12)) ((w8.reidx w9).reidx w12)) w14) (rep_arr (zs (Oracle.World)) (zs (ℝ))))))))))))))))))
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
open Flow
structure Voice {g:Grid} (a:Shape g) where
 Band:Type
 [group:AddCommGroup Band]
 code:a.Label->Band
 cast:Band →+ a.Label
 cast_code (v):cast (code v)=v
instance rinst8f14702b:rankInstanceType (@Voice.group) := @Voice.group
variable {g:Grid} {a b:Shape g}
namespace Voice
abbrev std (a:Shape g):Voice a where
 Band:=a.Label
 code v:=v
 cast := .id _
 cast_code _:=rfl
abbrev prod (r:Voice a) (s:Voice b):Voice (a.prod b) where
 Band:=r.Band×s.Band
 code v:=(r.code (λj=>(v j).1),s.code (λj=>(v j).2))
 cast:={
  toFun x j:=(r.cast x.1 j,s.cast x.2 j)
  map_zero':=by funext j;simp
  map_add' x y:=by funext j;simp }
 cast_code v:=by funext j;simp [cast_code]
end Voice
namespace Frame
variable (F:Frame) {a b:Shape F.g}
def joint (x:Bundle F.C a) (r:Voice a):Oracle.Reader :=
 F.reader.fresh ⟨x.ctx.prod x.ctx,none,0,Test.exact 1 (λu=>r.code u.1 - r.code u.2)⟩
abbrev Cmd (r:Voice a):=(v:F.K.V)->Test (F.K.hot v) r.Band
def Valid {r:Voice a} (t:F.Cmd r) :=
 ∀ v,(t v).Additive/\(t v).Bounded 0/\Qualified (F.book v) (t v)
def tap (r:Voice a) (f:a.Hom b):F.Cmd r :=
 λ _=>Test.exact 0 (λx j=>f (r.cast x j))
open Classical in
def blind (r:Voice a) (mask:F.K.V->Prop):F.Cmd r :=
 λv=>if mask v then Test.exact 0 r.cast else 0
def stereo {r:Voice a} {s:Voice b} (t:F.Cmd r) (u:F.Cmd s):F.Cmd (r.prod s) :=
 λv=>(t v).pull (X:=(r.prod s).Band) Prod.fst+(u v).pull (X:=(r.prod s).Band) Prod.snd
def beam (x:Bundle F.C a) {r:Voice a} (t:F.Cmd r) (v:F.K.V) :
  Query F.C.Sym F.K :=
 ⟨x.ctx,some v,0,((t v).shift F.depth).pull r.code⟩
def meter (p:F.Label) (x:Bundle F.C a) {r:Voice a} (t:F.Cmd r):Oracle.Reader :=
 λw => ∑ v∈F.group p,F.K.wt v*F.reader.fresh (F.beam x t v) w
end Frame
namespace Input
variable (z:Input) {a b:z.Reg}
def Voices (a:z.Reg):NSA.Obj.{1}:=(obj (adB1 (adB1 start z.2) a.1) (λρ=>Voice ρ.2))
def prodVoice (r:z.Voices a) (s:z.Voices b):z.Voices (z.pair a b) :=
 by
  let d1:=Pin21.extend start z.f constV
  let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
  let d3:=Pin21.extend d2 b.val (typeV (pushV emptyV (prev here)))
  let d4:=Pin21.extend d3 r (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
  let d5:=Pin21.extend d4 s (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))
  refine (im d5 (z.Voices (z.pair a b)) (d := ?_)).pick ?_
  · constructor
    (apply typeV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl))
  exact λρ=>Voice.prod ρ.1.2 ρ.2
def Cmd (r:z.Voices a):NSA.Obj.{1}:=(obj (adB1 (adB1 (adB1 start z.2) a.1) r) (λρ=>Frame.Cmd ρ.1.1.2 ρ.2))
variable {r:z.Voices a}
instance:Zero (z.Cmd r):=⟨(by refine (imB1 (adB1 (adB1 (adB1 start z.2) a.1) r) _).pick ?_;exact (λρ=>0))⟩
instance:Add (z.Cmd r):=⟨λt u=>(by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.2) a.1) r) t) u) _).pick ?_;exact (λρ=>ρ.1.2+ρ.2))⟩
def Valid (t:z.Cmd r):=(pred (adB1 (adB1 (adB1 (adB1 start z.2) a.1) r) t) (λρ=>Frame.Valid ρ.1.1.1.2 ρ.2))
def waitCmd (t:z.Cmd r) (d:(fixed ℝ)):z.Cmd r :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.2) a.1) r) t) d) _).pick ?_;exact (λρ v=>Test.shift (ρ.1.2 v) (-ρ.2)))
def stereo {s:z.Voices b} (t:z.Cmd r) (u:z.Cmd s) :
  z.Cmd (z.prodVoice r s) :=
 by
  let d1:=Pin21.extend start z.f constV
  let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
  let d3:=Pin21.extend d2 b.val (typeV (pushV emptyV (prev here)))
  let d4:=Pin21.extend d3 r (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
  let d5:=Pin21.extend d4 s (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))
  let d6:=Pin21.extend d5 t (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev (prev here)))) (prev here)))
  let d7:=Pin21.extend d6 u (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here)))))) (prev (prev (prev here)))) (prev here)))
  refine (im d7 (z.Cmd (z.prodVoice r s)) (d := ?_)).pick ?_
  · constructor
    (apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl))
  exact λρ=>Frame.stereo ρ.1.1.1.1.1.1.2 ρ.1.2 ρ.2
def tap (r:z.Voices a) (f:z.Map a b):z.Cmd r:=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.2) a.1) b.1) r) f) _).pick ?_;exact (λρ=>Frame.tap ρ.1.1.1.1.2 ρ.1.2 ρ.2))
def blind (r:z.Voices a) (mask:IPred z.loc):z.Cmd r :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 start z.2) a.1) r) mask) _).pick ?_;exact (λρ=>Frame.blind ρ.1.1.1.2 ρ.1.2 ρ.2))
def flip (mask:IPred z.loc):IPred z.loc:=(by refine (imB1 (adB1 (adB1 start z.2) mask) _).pick ?_;exact (λρ v=>¬ρ.2 v))
def meter (p:z.P) (x:z.Ore a) (t:z.Cmd r):Oracle.Read :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.2) a.1) p) x) r) t) _).pick ?_;exact (λρ=>Frame.meter ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.2))
def joint (x:z.Ore a) (r:z.Voices a):Oracle.Read :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 start z.2) a.1) x) r) _).pick ?_;exact (λρ=>Frame.joint ρ.1.1.1.2 ρ.1.2 ρ.2))
def Clear (x:z.Ore a) (r:z.Voices a) :=
 z.Fine x /\ ∀ ω:Oracle.Eye,(AlmostLE z.G.v (ω.eval (z.joint x r)) (z.normOre x))
end Input
end FQ
namespace FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
open Flow
def Capped (f:Oracle.Reader):=∃ b, ∀ w, |f w| <= b
open ShelfModel Transfer Lift in
lemma boundedWire {Γ:Type*} {C:Context Γ} {f:Oracle.Read}
  {F:Γ->Oracle.Reader} (u:Val C f (a:=λ _=>Oracle.Reader) F) :
  Pin21.Rel C (Oracle.Bounded f) (λt=>Capped (F t)):=by
 constructor
 intro j s g
 refine tr_ex (fixed ℝ) (λ _=>ℝ) (λb=>∀ w, |f w| <= b)
  (λi b=>∀ w, |F (s i) w| <= b) (rep_std j ℝ) ?_
 intro b r B e
 refine tr_all Oracle.Worlds (λ _=>Oracle.World) (λw => |f w| <= b)
  (λi w => |F (s (r i)) w| <= B i) (rep_std _ Oracle.World) ?_
 intro w k W h
 have v:=rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ) (((u.get g).reidx r).reidx k) h
 simpa only [abs_eq_max_neg] using ple (pmax v (pn v)) (e.reidx k)
lemma Capped.zero:Capped λ _=>0:=⟨0,by simp⟩
lemma Capped.const_mul {f} (h:Capped f) (a:ℝ):Capped λw=>a*f w :=
 let ⟨_,h⟩:=h
 ⟨_,λw=>(abs_mul _ _).le.trans
  (mul_le_mul_of_nonneg_left (h w) (abs_nonneg a))⟩
lemma Capped.sum {ι:Type*} {f:ι->Oracle.Reader} (h:∀ i,Capped (f i))
  (s:Finset ι):Capped λw => ∑ i∈s,f i w:=by
 choose b h using h
 exact ⟨_,λw=>(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum λi _=>h i w)⟩
namespace Reader
variable {P:Inv.Palette} {E:P.Extra} {b:Book P.K} (r:Reader P E b)
private lemma clamp_bound {ports:Ports}
  (B:Block P.C.tokens.Sym ports):∃ d,0<=d/\B.Clamp d:=by
 classical
 obtain ⟨s,u⟩:=(Set.finite_range (λi => |B.s i|)).bddAbove
 obtain ⟨t,v⟩:=((Finset.finite_toSet B.t.reads.toFinset).image Read.depth).bddAbove
 exact ⟨max (max s t) 0,le_max_right _ _,
  λi=>(u ⟨i,rfl⟩).trans (le_max_of_le_left (le_max_left _ _)),
  λx h=>(v ⟨x,Multiset.mem_toFinset.mpr h,rfl⟩).trans (by simp)⟩
lemma quote_capped (q):Capped (r.quote q):=by
 let B:=Block.mk q.c q.s q.t
 obtain ⟨d,hd,c⟩:=clamp_bound (P:=P) B
 exact ⟨_,λw=>(r.blanket w).bound q.v B hd c⟩
lemma fresh_capped (q):Capped (r.fresh q):=r.quote_capped _
lemma spend_capped (t):Capped (r.spend t) :=
 ⟨_,λw=>by rw [spend,abs_of_nonneg ((r.cap w).nn t)];exact (r.cap w).le t⟩
end Reader
end OAI.NumberTheory.EllipticRank.FQ
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
namespace EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
namespace Input
variable (z:Input)
abbrev Gauge:=QGauge z.G z.P z.marks (z.G.res z.D) z.sig
def meanRoll [z.G.Small z.Ω] (f:z.Ω->z.G.R) :=
 Scale.sum f/z.G.res (hcard z.Ω)
def Accept {src fog dst:z.Reg} (x:z.Ore fog)
  (test:(Arr z.Ω (z.Map (z.pair src fog) dst))) (S:(fixed ℝ)):Prop :=
 by
  let d1:=Pin21.extend start z.f constV
  let d2:=Pin21.extend d1 src.val (typeV (pushV emptyV here))
  let d3:=Pin21.extend d2 fog.val (typeV (pushV emptyV (prev here)))
  let d4:=Pin21.extend d3 x (typeV (pushV (pushV emptyV (prev (prev here))) here))
  let d5:=Pin21.extend d4 dst.val (typeV (pushV emptyV (prev (prev (prev here)))))
  let ht:Pin21.Image d5 (Arr z.Ω (z.Map (z.pair src fog) dst)):=by
   constructor
   (apply typeV;apply pushV;apply pushV;apply emptyV;(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl));(apply typeV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl)))
  let d6:=Pin21.extend d5 test ht.val
  let d7:=Pin21.extend d6 S constV
  exact pred d7 (λρ=>(ρ.1.1.1.1.1.1.2:Frame).toPalette.accept { src:=ρ.1.1.1.1.1.2,fog:=ρ.1.1.1.1.2,noise:=ρ.1.1.1.2,dst:=λx=>ρ.1.1.2,test:=ρ.1.2,S:=ρ.2 })
def gaugeAsk (q:z.Gauge) [z.G.Small z.Ω] {src fog dst:z.Reg}
  (U:q.C.Zone src) (N:q.C.Zone fog)
  (test:z.Ω->z.Map (z.pair src fog) dst):z.G.R :=
 z.meanRoll λw=>((U.prod N).image (test w)).dim
abbrev oreProjects {a b:z.Reg} (x:z.Ore a) (y:z.Ore b) (f:z.Map a b):Prop :=
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 b.val (typeV (pushV emptyV (prev here)))
 let d4:=Pin21.extend d3 x (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
 let d5:=Pin21.extend d4 y (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))
 let d6:=Pin21.extend d5 f (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev (prev here)))) (prev (prev here))))
 pred d6 (λρ=>Projects ρ.1.1.2 ρ.1.2 ρ.2)
end Input
set_option maxHeartbeats 470000 in
structure Mill (z:Input) extends QGauge z.G z.P z.marks (z.G.res z.D) z.sig where
 δ_eq:δ=z.G.res z.d
 lip_eq:lip=z.G.res z.L
 idc (V:C.Obj) (N:(fixed ℕ)) (lt:(Grow 2 ((N:(fixed ℝ))) z.A)):V.IDC N
 browse (n:ℕ) (a:z.Reg):(fixed ℕ)->C.Zone a
 legal_browse (n:ℕ):Legal (browse n)
 enum_all {P:Probe} {a:P->z.Reg} (ha:Legal a)
   {U:∀ p,C.Zone (a p)} (hu:Legal U) :
  ∃ N:ℕ, ∀ n≥N, ∃ i:(Arr P (fixed ℕ)), ∀ p,browse n (a p) (i p)=U p
 vol_bound {a:z.Reg} (U:C.Zone a):U.dim<=z.G.res (z.sz a)
 ingot {a:z.Reg}:z.Ore a->C.Zone a
 legal_ingot:Legal (λ(a:z.Reg) (x:z.Ore a) (_:z.Fine x)=>ingot x)
 proj_ingot {a b} {x:z.Ore a} {y:z.Ore b} (hx:z.Fine x)
  (f:z.Map a b) (h:z.oreProjects x y f) :
  (ingot x).image f=ingot y
 prod_ingot {a b} {x:z.Ore a} {y:z.Ore b} (hx:z.Fine x) (hy:z.Fine y) :
  ingot (z.prodOre x y)=(ingot x).prod (ingot y)
 dim_ingot {a} {x:z.Ore a} (hx:z.Fine x) :
  (AlmostEq z.G.v (z.normOre x) ((ingot x).dim.val))
 ht_ingot {a} {x:z.Ore a} (hx:z.Fine x) :
  (AlmostLE z.G.v ((ht (ingot x)).val) (z.feeOre x))
 fee_ingot {a} {x:z.Ore a} (hx:z.Fine x) {b} (f:z.Map a b) :
  (AlmostEq z.G.v (Oracle.master.eval (z.feeMap x f)) (((ingot x).image f).dim.val))
 cash [z.G.Small z.Ω] {src fog dst} {x:z.Ore fog} (hx:z.Fine x)
   {test:(Arr z.Ω (z.Map (z.pair src fog) dst))} {S} (accept:z.Accept x test S)
   (U:C.Zone src) :
  let y:z.G.R:=z.gaugeAsk toQGauge U (ingot x) test
  (AlmostLE z.G.v ((lip*U.dim - 2*lip*y - (1+δ)*ht U).val) S)
namespace Mill
variable {z:Input} (m:Mill z)
abbrev useOre {a} (x:z.Ore a) (_:z.Fine x):=m.ingot x
lemma legal_useOre:Legal (@useOre z m):=m.legal_ingot
end Mill
end FQ
end EllipticRank
end NumberTheory
end OAI
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
def sumObj (I J:Obj):Obj:=(by refine obj (Pin21.extend (Pin21.extend start I constV) J constV) ?_;exact (λρ=>ρ.1.2 ⊕ ρ.2))
lemma small_sum {I J:Obj} {G:Scale} (hi:G.Small I) (hj:G.Small J) :
   G.Small (sumObj I J):=by
 have a:=hi.finite
 have b:=hj.finite
 constructor
 · (revert b;revert a;refine (ask (Pin21.extend (Pin21.extend start I constV) J constV) _).use ?_;rintro ⟨⟨_,I⟩,J⟩ a b);infer_instance
 · have:(hcard (sumObj I J):(fixed ℝ))=(hcard I:(fixed ℝ))+hcard J:=by
    (revert b;revert a;refine (ask (Pin21.extend (Pin21.extend start I constV) J constV) _).use ?_;rintro ⟨⟨_,I⟩,J⟩ a b);simp
   rw [this]
   exact hi.mod.add hj.mod
variable (z:Input)
def toks:Obj.{0}:=(by refine obj (Pin21.extend start z.2 constV) ?_;exact (λρ=>Catalog.Tok ρ.2.C))
abbrev Tok:Type:=toks z
def slots:Obj.{0}:=(by refine obj (Pin21.extend start z.2 constV) ?_;exact (λρ=>Catalog.Slot (Catalog.tokens ρ.2.C)))
abbrev Slot:Type:=slots z
def modes:Obj.{0}:=(by refine obj (Pin21.extend start z.2 constV) ?_;exact (λρ=>Option ρ.2.K.V))
abbrev Mode:Type:=modes z
def cold:Mode z:=(by refine (im (Pin21.extend start z.2 constV) _).pick ?_;exact (λρ=>none))
def hot (v:z.loc):Mode z:=(by refine (im (Pin21.extend (Pin21.extend start z.2 constV) v (typeV (pushV emptyV here))) _).pick ?_;exact (λρ=>some ρ.2))
def contexts:Obj.{1}:=(by refine obj (Pin21.extend start z.2 constV) ?_;exact (λρ=>Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))))
abbrev Stage:Type 1:=contexts z
variable {z}
def Tok.depth (t:Tok z):(fixed ℝ):=(by refine (im (Pin21.extend (Pin21.extend start z.2 constV) t (typeV (pushV emptyV here))) _).pick ?_;exact (λρ=>Nat.cast (Catalog.Tok.depth ρ.2)))
def Tok.size (t:Tok z):(fixed ℝ):=(by refine (im (Pin21.extend (Pin21.extend start z.2 constV) t (typeV (pushV emptyV here))) _).pick ?_;exact (λρ=>Shape.vol (Catalog.Tok.shape ρ.2)))
def Tok.Fits (t:Tok z):=(show Prop from by refine pred (Pin21.extend (Pin21.extend start z.2 constV) t (typeV (pushV emptyV here))) ?_;exact (λρ=>Catalog.Tok.Fits ρ.1.2.s.M ρ.2))
def Tok.Good (t:Tok z):=(show Prop from by refine pred (Pin21.extend (Pin21.extend start z.2 constV) t (typeV (pushV emptyV here))) ?_;exact (λρ=>Inv.Palette.Good ρ.1.2.toPalette ρ.2))
def Tok.slot (t:Tok z):Slot z:=(by refine (im (Pin21.extend (Pin21.extend start z.2 constV) t (typeV (pushV emptyV here))) _).pick ?_;exact (λρ=>Catalog.Slot.key ρ.2))
structure Tok.Active (t:Tok z):Prop where
 depth:(Grow 2 t.depth z.A)
 size:z.G.Mod t.size
 fits:t.Fits
lemma Tok.Active.good {t:Tok z} (h:t.Active):t.Good:=by
 have l:t.depth<=z.J:=by (exact (Much.lt_of_mod ((Input.age_size z).2) h.depth ((Input.j_size z).2.1)).le)
 have s:=h.fits
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 t (typeV (pushV emptyV here))
 revert l
 revert s
 refine (askWire d2 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply impV;(apply leAt;(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);rfl;rfl));(apply propV;apply pushV;apply pushV;apply emptyV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl))))
 rintro ⟨⟨_,F⟩,t⟩ s l
 exact ⟨s,by exact_mod_cast l⟩
def Slot.Awake (s:Slot z):=∃ t:Tok z,t.Active/\s=t.slot
namespace Stage
def idx (c:Stage z):Obj.{0}:=(by refine obj (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) ?_;exact (λρ=>ρ.2.I))
instance (c:Stage z):HFinite c.idx:=by (refine (ask (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) _).use ?_;rintro ⟨⟨_,cap0⟩,c⟩);infer_instance
def alphabet (c:Stage z):Obj.{0}:=(by refine obj (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) ?_;exact (λρ=>ρ.2.Ω))
def atSlot (c:Stage z) (i:c.idx):Slot z:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) i (typeV (pushV (pushV emptyV (prev here)) here))) _).pick ?_;exact (λρ=>ρ.1.2.slot ρ.2))
structure Sound (c:Stage z):Prop where
 small:z.G.Small c.idx
 awake:∀ i,(c.atSlot i).Awake
variable {I:Obj.{0}}
def single (s:Slot z):Stage z:=(by refine (im (Pin21.extend (Pin21.extend start z.2 constV) s (typeV (pushV emptyV here))) _).pick ?_;exact (λρ=>Ctx.single (Catalog.Sym (Catalog.tokens ρ.1.2.C)) ρ.2))
def prod (c d:Stage z):Stage z:=(by refine (im (Pin21.extend (Pin21.extend (Pin21.extend start z.2 constV) c (typeV (pushV emptyV here))) d (typeV (pushV emptyV (prev here)))) _).pick ?_;exact (λρ=>Ctx.prod ρ.1.2 ρ.2))
def pi [h:HFinite I] (c:(Arr I (contexts z))):Stage z :=
 by
  classical
  let _:=h
  refine (im (Pin21.extend (Pin21.extend (Pin21.extend start I constV) z.f constV) c (typeV (pushV (pushV emptyV (prev here)) (typeV (pushV emptyV here))))) _).pick ?_
  exact λρ=>if hI:Finite ρ.1.1.2 then
   letI := @Fintype.ofFinite ρ.1.1.2 hI
   Ctx.pi ρ.2
  else Ctx.pi (λi:Empty=>i.elim)
lemma Sound.prod {c d:Stage z} (hc:c.Sound) (hd:d.Sound) :
    (c.prod d).Sound:=by
  constructor
  · rw [show (c.prod d).idx=sumObj c.idx d.idx from by (refine (ask (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) d (typeV (pushV emptyV (prev here)))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,c⟩,d⟩);rfl]
    exact small_sum hc.small hd.small
  · intro i
    have:(∃ j,(c.prod d).atSlot i=c.atSlot j) ∨
        (∃ j,(c.prod d).atSlot i=d.atSlot j):=by
      (refine (ask (adB1 (Pin21.extend (Pin21.extend (Pin21.extend start z.f constV) c (typeV (pushV emptyV here))) d (typeV (pushV emptyV (prev here)))) i) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,c⟩,d⟩,i⟩)
      cases i
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨_,rfl⟩
    rcases this with ⟨j,e⟩ | ⟨j,e⟩
    · rw [e];exact hc.awake _
    · rw [e];exact hd.awake _
lemma sound_single {s:Slot z} (h:s.Awake):(single s).Sound:=by
 constructor
 · rw [show (single s).idx=fixed Unit from by (refine (ask (Pin21.extend (Pin21.extend start z.f constV) s (typeV (pushV emptyV here))) _).use ?_;rintro ⟨⟨_,cap0⟩,s⟩);rfl]
   infer_instance
 · intro i
   rwa [show (single s).atSlot i=s from by (refine (ask (adB1 (Pin21.extend (Pin21.extend start z.f constV) s (typeV (pushV emptyV here))) i) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,s⟩,i⟩);rfl]
def stageStd (F:Frame) {I:Type} (q:I->Gems.Ctx F.C.tokens.Sym) :
  Gems.Ctx F.C.tokens.Sym:=by
 classical
 exact if h:Finite I then
  letI := @Fintype.ofFinite I h
  Gems.Ctx.pi q
 else Gems.Ctx.pi (λi:Empty=>i.elim)
lemma stageStd_eq (F:Frame) {I:Type} (q:I->Gems.Ctx F.C.tokens.Sym)
  (h:Finite I):stageStd F q=(letI := @Fintype.ofFinite I h;Gems.Ctx.pi q):=by
 unfold stageStd
 split
 · rfl
 · contradiction
lemma stageSlot (F:Frame) {I:Type} (q:I->Gems.Ctx F.C.tokens.Sym)
  (h:Finite I):∀ i, ∃ j k,(stageStd F q).slot i=(q j).slot k:=by
 rw [stageStd_eq F q h]
 intro l
 exact ⟨l.1,l.2,rfl⟩
end Stage
end Press
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace Venue
abbrev panel (V:Venue K R) (v:FinPlace K) (X:H.Obj) :=
 (V.panels v.1).proj v.2 X
def leak (V:Venue K R) (v:FinPlace K) (X:H.Obj) (S T:X.Sub):G.R :=
 Module.finrank ℚ K*((V.panel v X).image S).leak ((V.panel v X).image T)
end Venue
structure RC.Fits {X X'} (a:R.Bundle X X'):Prop where
 dim:(Grow 2 X.dim 1)
 vol:(Grow 2 a.vol 1)
 upper:∃ c:G.R,(Grow 2 c 1) /\ ∀ U,(AlmostLE 2 (a.d U) c)
variable [H.Rolls]
namespace RCPortal
structure Deck (V:Venue K R) (D:Stage) {hotStage:FinPlace K->Stage}
  (M:∀ v,(hotStage v).Motion) where
 cold:RC.Cold C D
 hot (v:FinPlace K):Heat H (G.res t.bar) (V.leak v) (M v)
 panel (v) {X x} (l:(hot v).Link X x):l.map l (V.panel v X)=x.id
 deep:(Much 2 1 (G.res t.bar))
 deep_pos:0<G.res t.bar
 pays (p:Nat.Primes):(std p)∈t.pays
section
variable {V:Venue K R} {D:Stage} {hotStage:FinPlace K->Stage}
 {M:∀ v,(hotStage v).Motion}
structure Deck.Seed (P:Deck V D M) {X X'} (a:R.Bundle X X') (F:Contour D M) where
 cold:P.cold.Link X F.obj
 hot (v):(P.hot v).Link (X' (std v.1)) (F.loc v)
 fits:RC.Fits a
 base (v):(hot v).base=F.base v
 red (v U):(hot v).Models (a.red (std v.1) U) (F.red v (cold.cut U))
structure Deck.ContourLaw (P:Deck V D M):Prop where
 exists_red {X X'} (a:R.Bundle X X') (h:RC.Fits a)
  {obj:D.Obj} {loc:∀ v,Tower (M v)}
  (l:P.cold.Link X obj)
  (k:∀ v,(P.hot v).Link (X' (std v.1)) (loc v)) :
  ∃ red:∀ v,obj.Cut->(loc v).Sub,(∀ v,Monotone (red v)) ∧
   ∀ v U,(k v).Models (a.red (std v.1) U) (red v (l.cut U))
end
end RCPortal
open RCPortal in
structure RCPortal (V:Venue K R) (W:WC wt) extends Deck V W.C W.motion where
 weight (v):wt v=(Module.finrank ℚ K:ℝ)⁻¹
 contourLaw:toDeck.ContourLaw
 coat {X X'} {a:R.Bundle X X'} {F}:toDeck.Seed a F->W.Coat F
 bias₀ {X X'} {a:R.Bundle X X'} {F}:toDeck.Seed a F->ℝ
 lower₀ {X X'} {a:R.Bundle X X'} {F} (s:toDeck.Seed a F)
  (U) {r:ℝ} (h:(AlmostLE 2 (G.ofReal r) (a.d U))) :
  ↑(r - bias₀ s)<=(coat s).bundle.deg (s.cold.cut U)
 attain₀ {X X'} {a:R.Bundle X X'} {F} (s:toDeck.Seed a F)
  {U:F.obj.Cut} {r:ℝ} (h:(coat s).bundle.deg U = ↑r) :
  ∃ S,s.cold.cut S=U/\HasSt (a.d S) (r+bias₀ s)
 fee₀ {X X' Y Y' F J} {a:R.Bundle X X'} {b:R.Bundle Y Y'}
  (s:toDeck.Seed a F) (z:toDeck.Seed b J)
  (f:(HX.Hom X Y)) {k:ℝ} (h:(AlmostLE 2 (a.pole b f) (G.ofReal k))) :
  (coat s).bundle.Fee (coat z).bundle (s.cold.map z.cold f) k
 sync₀ {X X' Y Y' F J} {a:R.Bundle X X'} {b:R.Bundle Y Y'}
  (s:toDeck.Seed a F) (z:toDeck.Seed b J)
  (v:FinPlace K) {f g} (h:a.Spec b (std v.1) f g) :
  (coat s).bundle.Sync (coat z).bundle (s.cold.map z.cold f) v
   ((s.hot v).map (z.hot v) g)
end RFS
end NumberTheory
end OAI
end
noncomputable section
namespace OAI
namespace NumberTheory
namespace RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
variable [H.Rolls]
namespace RCPortal
variable {V:Venue K R} {W:WC wt} (P:RCPortal V W)
structure Link {X X'} (a:R.Bundle X X') (A:W.Bundle)
  extends Deck.Seed P.toDeck a A.face where
 matchCoat:A.coat.Matches (P.coat toSeed)
end RCPortal
class RCPortalTheory:Prop where
 create {G:Scale} {κ:HX.Sig G} {C:HX G κ} {κH:HX.Sig G} {H:HX G κH}
  [H.Rolls] {t:Roof G} {R:Curve C H t} [C.Compact] [R.Graded] [R.IsFree]
  {K:Type} [Field K] [NumberField K]
  (V:Venue K R) (wt:FinPlace K->ℝ)
  (weight:∀ v,wt v=(Module.finrank ℚ K:ℝ)⁻¹)
  (deep:(Much 2 1 t.bar)) (pays:∀ p:Nat.Primes,(std p)∈t.pays)
  (any:∃ X X', ∃ a:R.Bundle X X',RC.Fits a) :
  ∃ W:WC wt,W.Sound/\Nonempty (RCPortal V W)
end RFS
namespace RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
open scoped Proof
variable [t.HasCharts] (v:AllVPlace D.K) {X Y:t.Cut}
private def Displays (X:t.Cut) (U:(t.vert v).Sub):Prop :=
 ∀ d:ℝ,0<=d -> ∀ x:t.vert v,
  (∃ y∈t.base v,y∈U/\x-y∈(t.base v).down d) ↔
  ∃ z∈t.read v.1 d X,x - t.put v d z∈(t.base v).down d
private lemma qu3 (X) (U) :
   t.Displays v X U ↔ ∀ d:ℝ,0<=d →
     U.cut (t.base v) ((t.base v).down d)=(t.win v d).map (t.read v.1 d X):=by
 unfold Displays
 refine forall_congr' λd=>forall_congr' λ _ => ?_
 constructor
 · intro h
   apply le_antisymm
   · rintro _ ⟨x,hx,rfl⟩
     obtain ⟨z,hz,e⟩:=(h x).mp ⟨_,x.property,hx,by simp⟩
     exact Obj.Hom.mem_map.mpr ⟨z,hz,by
      rw [win_eq]
      exact ((Lat.cls_eq_cls ..).mpr e).symm⟩
   · intro _ hx
     obtain ⟨z,hz,rfl⟩:=Obj.Hom.mem_map.mp hx
     obtain ⟨y,hy,k,e⟩:=(h (t.put v d z)).mpr ⟨z,hz,by simp⟩
     exact Sub.mem_cut.mpr ⟨⟨y,hy⟩,k,by
      rw [win_eq]
      exact ((Lat.cls_eq_cls ..).mpr e).symm⟩
 · intro h x
   constructor
   · rintro ⟨y,hy,ky,e⟩
     obtain ⟨z,hz,l⟩:=Obj.Hom.mem_map.mp
      (h.le (Sub.mem_cut.mpr ⟨⟨y,hy⟩,ky,rfl⟩))
     refine ⟨z,hz,?_⟩
     rw [win_eq] at l
     rw [← sub_add_sub_cancel x y]
     exact Lat.add_mem _ e ((Lat.cls_eq_cls ..).mp l.symm)
   · rintro ⟨z,hz,e⟩
     obtain ⟨y,hy,l⟩:=Sub.mem_cut.mp (h.ge ((t.win v d).map_mem hz))
     refine ⟨_,y.property,hy,?_⟩
     rw [win_eq] at l
     rw [← sub_add_sub_cancel x (t.put v d z)]
     exact Lat.add_mem _ e ((Lat.cls_eq_cls ..).mp l.symm)
variable [t.Register] [t.Low]
omit [t.HasCharts] in
lemma zE2 {q d s} (hd:0<=d) (hs:0 <= s) (h:t.Adm X) :
  (S.send (D.pow q s) d (d+s)).map (t.read q d X)<=t.read q (d+s) X:=by
 rw [← t.low_read q (d+s) (by linarith) h, <- Obj.Hom.comp_map, <- S.lowAct_pow q hd hs rfl]
 exact t.lowAct_read q _ (D.good_pow q hs) h h
  (stable_scalar (D.good_pow q hs).rat (D.scalar_pow ..) h)
private def qhq (h:t.Adm X):BaseProfile (t.base v) where
 C d:=(t.win v d).map (t.read v.1 d X)
 slope:=v.2.weight*len X
 len_C hd:=by
  rw [len_win_map,t.len_spot_read _ hd h]
  ring
 right le:=by rw [← Obj.Hom.comp_map,t.trim_win _ le,Obj.Hom.comp_map,t.low_read _ _ le h]
 suffix_mem {d s} hd hs x hx:=by
  obtain ⟨y,hy,e⟩:=Obj.Hom.mem_map.mp hx
  refine Obj.Hom.mem_map.mpr ⟨_,t.zE2 hd hs h (Obj.Hom.map_mem _ hy), ?_⟩
  rw [win_eq,Lat.cls_eq_cls] at e ⊢
  simpa only [inlay_val,t.put_pow v hs le_rfl,← map_sub, <- Lat.down_down,Lat.roll_mem_down]
lemma qry (h:t.Adm X) {d} (hd:0<=d) :
  (t.red v X).cut (t.base v) ((t.base v).down d)=(t.win v d).map (t.read v.1 d X):=by
 obtain ⟨U,k⟩:=(t.qhq v h).exists_sub
 have e:∃ U,t.Displays v X U:=⟨U,(t.qu3 ..).mpr λd _=>k d⟩
 rw [red,ite_eq_left h]
 exact (t.qu3 ..).mp (Classical.epsilon_spec e) d hd
lemma mem_red (h:t.Adm X) (x:(t.base v).sg) :
   x.val∈t.red v X ↔ ∀ d:ℝ,0<=d →
    (t.base v).cls ((t.base v).down d) x∈(t.win v d).map (t.read v.1 d X):=by
 constructor
 · intro hx d hd
   rw [← t.qry v h hd]
   exact Sub.mem_cut.mpr ⟨x,hx,rfl⟩
 · intro hx
   refine Rigid.mem_of_cuts (U:=(t.red v X).rigid) x (t.base v) ?_
   filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd
   exact (t.qry v h hd).ge (hx d hd)
lemma zky (h:t.Small X) {w x} (hx:x∈t.sat X w):t.put v w x∈t.red v X:=by
 refine (t.mem_red v h.adm (t.inlay v w x)).mpr λd hd => ?_
 rw [← win_low]
 exact Obj.Hom.map_mem _ (t.low_sat_le_read _ _ h w (Obj.Hom.map_mem _ hx))
lemma red_mono' (h:t.Adm X) (k:t.Adm Y) (l:X<=Y) :
  t.red v X<=t.red v Y:=by
 intro x hx
 obtain ⟨d,hd⟩:=((t.base v).ev_mem_down x).exists
 obtain ⟨y,hy,rfl⟩:=Lat.mem_down.mp hd
 rw [Sub.roll_mem] at hx ⊢
 refine (t.mem_red v k ⟨y,hy⟩).mpr λs hs => ?_
 exact Obj.Hom.map_mono _ (t.read_mono' _ _ h k l) ((t.mem_red v h _).mp hx s hs)
lemma zaO {f:D.R} (hf:f.Good D.n)
   (l:t.Adm X->t.Adm Y/\(t.act f).map X<=Y) :
   (t.op v f).Carries (t.red v X) (t.red v Y):=by
 by_cases h:t.Adm X
 · intro x hx
   obtain ⟨k,l⟩:=l h
   obtain ⟨a,ha⟩:=((t.base v).ev_mem_down x).exists
   obtain ⟨y,hy,rfl⟩:=Lat.mem_down.mp ha
   rw [Tower.Hom.map_roll,Sub.roll_mem]
   rw [Sub.roll_mem] at hx
   refine (t.mem_red v k ⟨_,t.op_sends v hf hy⟩).mpr λd hd => ?_
   have m:=(t.mem_red v h ⟨y,hy⟩).mp hx d hd
   have m':=((t.op v f).win (t.op_sends v hf) ((t.op_sends v hf).down d)).map_mem m
   rw [Tower.Hom.win_cls,← Obj.Hom.comp_map,t.op_win v hf,Obj.Hom.comp_map] at m'
   exact Obj.Hom.map_mono _ (t.lowAct_read _ _ hf h k l) m'
 · rw [show t.red v X = ⊥ by rw [red,ite_eq_right h]]
   intro x hx
   rw [Sub.mem_bot] at hx
   rw [hx,map_zero]
   exact Sub.zero_mem _
namespace Proof
scoped instance vertical:t.Vertical where
 vert_rank v:=by
  have h:=t.len_win_map v 1 ⊤
  rw [Obj.Hom.map_top,Obj.Hom.range_eq_top.mpr (t.win_surjective v 1),Obj.Hom.map_top,
   S.len_spot_range _ zero_le_one] at h
  rw [show len (⊤ : ((t.base v).window ((t.base v).down 1)).Cut) =
   ((t.base v).window ((t.base v).down 1)).vol from rfl,Lat.vol_down _ zero_le_one,
   mul_one] at h
  exact mul_left_cancel₀ v.2.weight_pos.ne' h
 rank_red v X h:=by
  have k:=(t.red v X).len_cut_down (t.base v) zero_le_one
  rw [t.qry v h zero_le_one,len_win_map,t.len_spot_read _ zero_le_one h,mul_one,mul_one] at k
  exact mul_left_cancel₀ v.2.weight_pos.ne' k.symm
 red_mono v _ _:=t.red_mono' v
 red_cheap v X Y hx hy:=by
  have h:=(t.cheap_sup' hx hy).1.adm
  refine Sub.sg_eq_sup (t.base v) (t.red_mono' v hx.1.adm h le_sup_left)
   (t.red_mono' v hy.1.adm h le_sup_right) ?_
  rw [t.qry v h zero_le_one,t.qry v hx.1.adm zero_le_one,t.qry v hy.1.adm zero_le_one,
   t.read_sup_cheap' _ _ hx hy,Obj.Hom.map_sup]
end Proof
end OAI.NumberTheory.RFS.Tape
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RCPortal.Deck
variable [H.Rolls] {V:Venue K R}
 {D:Stage} {hotStage:FinPlace K->Stage}
 {M:∀ v,(hotStage v).Motion}
 {d:Deck V D M}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
 {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable [R.IsFree]
section
variable {v:FinPlace K} {obj:D.Obj} {loc:Tower (M v)}
 (a:R.Bundle X X') (l:d.cold.Link X obj)
 (k:(d.hot v).Link (X' (std v.1)) loc)
include l in
lemma qy9 (U:X.Sub):∃ r,k.Models (a.red (std v.1) U) r :=
 k.exists_models _ ⟨_,HX.Obj.Sub.free_obj.mpr (a.free_red (V.has v.1) U),(l.st_len U).bdd⟩
variable [R.Sound]
lemma qW4 {U:X.Sub} {r} (h:k.Models (a.red (std v.1) U) r) :
  r.rank=len (l.cut U):=by
 rw [r.rank_eq_idx k.base]
 apply HasSt.unique _ (l.st_len U)
 have eq:=h.base_idx (brief_rollIm _ (HasSt.ofReal G 1).bdd)
 rw [k.base_down zero_le_one] at eq
 have nz:(Module.finrank ℚ K:G.R)≠0:=by
  exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
 have fu:=a.free_red (V.has v.1) U
 have fv:((V.panel v _).image (a.red (std v.1) U)).Free (G.res t.bar)
   (U.dim/Module.finrank ℚ K):=by
  refine (V.panels v.1).free_image v.2 fu ?_
  rw [← mul_div_assoc,eq_div_iff nz]
  exact V.red a v.1 v.2 U
 have deep:1<=G.res t.bar:=by (exact Much.le_one d.deep d.deep_pos)
 rw [Venue.leak,Venue.panel,St.cast_one,HX.Hom.image_sup,
  HX.Obj.Sub.leak_eq,sup_assoc,sup_idem, <- HX.Obj.Sub.leak_eq,
  Panels.leak_image] at eq
 erw [fv.leak_rollIm (a.free (V.has v.1)),max_eq_left zero_le_one,
  min_eq_left deep,one_mul,mul_div_cancel₀ _ nz] at eq
 exact eq
variable [(hotStage v).Strict]
lemma qW3 {U W:X.Sub} {r s}
  (h:k.Models (a.red (std v.1) U) r)
  (i:k.Models (a.red (std v.1) W) s)
  (le:l.cut U<=l.cut W):r <= s:=by
 obtain ⟨q,e⟩:=qy9 a l k (U⊓W)
 have qr:q<=r:=e.mono h (a.red_mono (V.has v.1) inf_le_left)
 have qs:q <= s:=e.mono i (a.red_mono (V.has v.1) inf_le_right)
 rwa [← Tower.Sub.eq_of_rank qr (by
  rw [qW4 a l k h,qW4 a l k e,l.cut_inf,inf_eq_left.mpr le])]
lemma zoH :
  ∃ red:obj.Cut->loc.Sub,Monotone red ∧
   ∀ U,k.Models (a.red (std v.1) U) (red (l.cut U)):=by
 choose m hm using l.cut_surj
 choose r e using λu=>qy9 a l k (m u)
 refine ⟨r,λu w le=>qW3 a l k (e u) (e w) (by simpa only [hm]),?_⟩
 intro U
 obtain ⟨s,g⟩:=qy9 a l k U
 rwa [le_antisymm
  (qW3 a l k (e (l.cut U)) g (hm _).le)
  (qW3 a l k g (e _) (hm _).ge)]
end
variable [R.Sound]
lemma contourLaw [∀ v,(hotStage v).Strict] (d:Deck V D M):d.ContourLaw where
 exists_red a _ _ _ l k:=by
  choose r h e using λv=>zoH a l (k v)
  exact ⟨r,h,e⟩
namespace Seed
variable {F:Contour D M} (s:d.Seed a F) (v:FinPlace K)
include s
lemma rank_red (u):(F.red v u).rank=len u:=by
 obtain ⟨U,rfl⟩:=s.cold.cut_surj u
 exact qW4 a s.cold (s.hot v) (s.red v U)
omit [R.IsFree] in
lemma red_top:F.red v ⊤ = ⊤ := by
 rw [← s.cold.cut_top]
 refine Heat.Link.Models.unique (s.red v _) ?_
 rw [a.red_top (V.has v.1)]
 exact Heat.Link.models_top _
omit [R.IsFree] in
lemma red_bot:F.red v ⊥ = ⊥ := by
 rw [← s.cold.cut_bot]
 refine Heat.Link.Models.unique (s.red v _) ?_
 rw [a.red_bot (V.has v.1)]
 exact Heat.Link.models_bot _
end OAI.NumberTheory.RFS.RCPortal.Deck.Seed
end
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RCPortal
variable [H.Rolls] {V:Venue K R} {W:WC wt} {P:RCPortal V W}
variable {X Y:C.Obj} {X' Y':HPrime->H.Obj} {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable {A B:W.Bundle}
namespace Link
variable [W.Sound] (l:P.Link a A) (m:P.Link b B)
lemma fee (f:(HX.Hom X Y)) {k:ℝ} (h:(AlmostLE 2 (a.pole b f) (G.ofReal k))) :
  A.Fee B (l.cold.map m.cold f) k :=
 without_expected_type m.matchCoat.inv.comp_fee <|
  (P.fee₀ l.toSeed m.toSeed f h).comp_integral l.matchCoat.integral
lemma integral (f:(HX.Hom X Y)) (h:(AlmostLE 2 (a.pole b f) ((0:G.R)))) :
  A.Integral B (l.cold.map m.cold f) :=
 l.fee m f <| by simpa
lemma sync (v:FinPlace K) {f g} (h:a.Spec b (std v.1) f g) :
  A.Sync B (l.cold.map m.cold f) v ((l.hot v).map (m.hot v) g) :=
 without_expected_type (m.matchCoat.symm.sync v).comp <|
  (P.sync₀ l.toSeed m.toSeed v h).comp (l.matchCoat.sync v)
end RCPortal.Link
namespace RCPortal
variable [H.Rolls] {V:Venue K R} {W:WC wt} {P:RCPortal V W}
variable {X Y:C.Obj} {X' Y':HPrime->H.Obj} {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable {A B:W.Bundle}
variable (P)
section
variable {obj:W.C.Obj} {loc:∀ v,Tower (W.motion v)}
 (a:R.Bundle X X') (h:RC.Fits a)
 (c:P.cold.Link X obj)
 (k:∀ v,(P.hot v).Link (X' (std v.1)) (loc v))
abbrev face (a:R.Bundle X X') (h:RC.Fits a)
  (c:P.cold.Link X obj)
  (k:∀ v,(P.hot v).Link (X' (std v.1)) (loc v)):W.Face :=
 let o:=P.contourLaw.exists_red a h c k
 ⟨⟨obj,loc,o.choose,o.choose_spec.1⟩,λv=>(k v).base⟩
def seed:P.Seed a (P.face a h c k) :=
 ⟨c,k,h,λ _=>rfl,(P.contourLaw.exists_red a h c k).choose_spec.2⟩
end
def link [W.Sound] {F} (s:P.Seed a F):P.Link a (P.coat s).bundle :=
 ⟨s,.refl _⟩
variable [R.Sound] [R.IsFree]
lemma bar (_:RCPortal V W) (a:R.Bundle X X') (h:RC.Fits a) (v:FinPlace K) :
  Bar (G.res t.bar) (X' (std v.1)) :=
 ⟨X.dim,a.free (V.has v.1),h.dim⟩
def origin (a:R.Bundle X X') (h:RC.Fits a) :=
 P.seed a h (P.cold.root _ h.dim)
  (λv=>(P.hot v).root _ (P.bar a h v))
lemma has [W.Sound] (a:R.Bundle X X') (h:RC.Fits a) :
  ∃ A,Nonempty (P.Link a A) :=
 ⟨_,⟨P.link (P.origin a h)⟩⟩
end RFS.RCPortal
namespace RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
open scoped Proof
variable [t.HasCharts] (v:AllVPlace D.K) {f:D.R}
def qto (hf:f.Good D.n) (d:ℝ) :=
 (t.op v f).win (t.op_sends v hf) ((t.op_sends v hf).down d)
lemma qtC (hf:f.Good D.n) (d x) :
  t.qto v hf d (t.win v d x)=t.win v d (S.lowAct v.1 d f x) :=
 congrArg (λg=>g x) (t.op_win v hf d)
lemma qts (hf:f.Good D.n) (d x) :
  t.qto v hf d ((t.base v).cls ((t.base v).down d) x) =
   (t.base v).cls ((t.base v).down d) ⟨_,t.op_sends v hf x.property⟩ :=
 Tower.Hom.win_cls ..
lemma zaP (hf:f.Good D.n) {d} (h:f.DivAt D.n v.2.rep d) :
  (t.op v f).Sends (t.base v) ((t.base v).down d):=by
 intro x hx
 apply ((t.base v).cls_eq_zero _ ⟨_,t.op_sends v hf hx⟩).mp
 rw [← t.qts v hf d ⟨x,hx⟩]
 obtain ⟨y,k⟩:=t.win_surjective v d ((t.base v).cls _ ⟨x,hx⟩)
 rw [← k,qtC,← Obj.Hom.mem_ker,win_ker,Obj.Hom.mem_ker,
  <- Obj.Hom.mul_apply,S.spot_zero _ hf h]
 rfl
variable [t.Register] [t.Low]
lemma zwJ (hf:f.Good D.n) {d}
    (hd:(t.op v f).Sends (t.base v) ((t.base v).down d))
    {B:t.Hist} {F:t.Cut->t.Cut}
    (hB:B.On (λX=>t.Adm X->t.Adm (F X)/\(t.act f).map X<=F X)) :
    (t.op v f).Sends (t.lat B v) ((t.lat (B.instCut F) v).down d):=by
  classical
  induction B with
  | nil=>exact hd
  | cons m B ih =>
    rw [History.instCut_cons,lat_cons,lat_cons,Move.map_v]
    specialize ih hB.tail
    split
    · rw [Move.map_X,Move.map_d,← Sub.move_down]
      exact (t.zaO v hf hB.head).move _ ih
    · exact ih
lemma sends_lat (hf:f.Good D.n) {B:t.Hist} {F:t.Cut->t.Cut}
  (hB:B.On (λX=>t.Adm X->t.Adm (F X)/\(t.act f).map X<=F X)) :
  (t.op v f).Sends (t.lat B v) (t.lat (B.instCut F) v):=by
 rw [← Lat.down_zero (t.lat (B.instCut F) v)]
 exact t.zwJ v hf (by rw [Lat.down_zero];exact t.op_sends v hf) hB
lemma zwK (hf:f.Good D.n) (hsc:f.Scalar) (B:t.Hist) :
  (t.op v f).Sends (t.lat B v) (t.lat B v):=by
 simpa using t.sends_lat v hf (B:=B) (F:=id)
  (λ _ _ h=>⟨h,stable_scalar hf.rat hsc h⟩)
lemma zwL (hf:f.Good D.n) (hsc:f.Scalar) (B:t.Hist) {d}
  (h:f.DivAt D.n v.2.rep d) :
  (t.op v f).Sends (t.lat B v) ((t.lat B v).down d):=by
 simpa using t.zwJ v hf (t.zaP v hf h) (B:=B) (F:=id)
  (λ _ _ k=>⟨k,stable_scalar hf.rat hsc k⟩)
lemma zoO (B:t.Hist) {q} (hq:v.1≠q) {d} (hd:0<=d)
  (x:(t.base v).sg)
  (h:t.op v (D.pow q d) x∈t.lat B v) :
  x.val∈t.lat B v:=by
 obtain ⟨e,he⟩:=((t.base v).ev_down_le (t.lat B v)).exists
 obtain ⟨g,hg,hsc,hg'⟩:=S.low_pow_inverse hq e hd
 have hf:=D.good_pow q hd
 have i:Function.LeftInverse (t.qto v hg e) (t.qto v hf e):=by
  intro z
  obtain ⟨y,rfl⟩:=t.win_surjective v e z
  rw [qtC,qtC,← Obj.Hom.mul_apply,← S.lowAct_mul _ _ hg hf,
   hsc.commute _ |>.eq,hg',Obj.Hom.one_apply]
 have k:=(i ((t.base v).cls ((t.base v).down e) x)).symm
 rw [qts,qts,Lat.cls_eq_cls] at k
 have hk:x.val - t.op v g (t.op v (D.pow q d) x)∈t.lat B v:=he k
 simpa using (t.lat B v).add_mem hk (t.zwK v hg hsc B h)
end RFS.Tape
namespace RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square Module
variable {L:Type}
def qdc (k:Kit K) (w:ℝ) (f:α->L->𝓞 K):Prop :=
 ∀ a i, |(k.coord L (f a) i:ℝ)| <= exp w
variable {k:Kit K} {f:α->L->𝓞 K} {w:ℝ}
set_option maxHeartbeats 540000 in
set_option maxRecDepth 4096 in
lemma qdc.width (h:qdc k w f) (i:L):Width (λa=>f a i) (k.surcharge+w) :=
 by
  intro σ a
  refine k.size_fwd (x:=f a i) ?_ σ
  intro j
  have e:k.coord L (f a) (i,j)=k.b.repr (f a i) j :=
   congrFun (Basis.equivFun_apply k.b (f a i)) j
  rw [← e]
  exact h a (i,j)
section
variable {I:Type} (s:I->Stamp) (n:ℕ)
def profiles (ij:I×Gal(K/ℚ)):=entry n (s ij.1) ij.2
lemma zw2 (h:∀ i j,i≠j->(s i).b<=(s j).a\/(s j).b<=(s i).a) :
  Separate (profiles (K:=K) s n):=by
 rintro ⟨i,a⟩ ⟨j,b⟩ h' (e:a=b)
 subst b
 rw [Set.disjoint_left]
 intro x (hx:(s i).a<x/\x<(s i).b) (hy:(s j).a<x/\x<(s j).b)
 rcases h i j (λe=>h' (by rw [e])) with l|l <;> linarith
lemma qw9 (s:Stamp):s.ell<=1 :=
 (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)).trans
  (by linarith [((div_le_iff₀ s.pos).mpr s.b_le)])
variable [Fintype I] [IsGalois ℚ K]
lemma zFa (g:I->ℝ):wt K * ∑ i:I×Gal(K/ℚ),g i.1 = ∑ i,g i:=by
 have pos:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 simp [wt,Fintype.sum_prod_type, <- Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
  <- Finset.mul_sum,pos.ne']
lemma qxb :
  ell (profiles (K:=K) s n) = ∑ i,(s i).m n*(s i).ell :=
 zFa (K:=K) (λi=>(s i).m n*(s i).ell)
lemma qkm :
  breadth (profiles (K:=K) s n) = ∑ i,((s i).m n:ℝ) :=
 zFa (K:=K) (λi=>(s i).m n)
lemma zGr :
  n*(∑ i,(s i).t*(s i).ell)<=ell (profiles (K:=K) s n):=by
 rw [Finset.mul_sum,qxb]
 apply Finset.sum_le_sum
 intro i _
 rw [← mul_assoc]
 exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (s i).ell_pos.le
lemma qxa :
  ell (profiles (K:=K) s n)<=breadth (profiles (K:=K) s n):=by
 rw [qxb,qkm]
 exact Finset.sum_le_sum λi _=>mul_le_of_le_one_right (by positivity) (qw9 _)
lemma qkl {b:ℝ} (bound:∀ i,(s i).t<=b) :
  breadth (profiles (K:=K) s n)<=Nat.card I*(n*b+1):=by
 rw [qkm,show Nat.card I*(n*b+1) = ∑ _i:I,(n*b+1) by simp [mul_add]]
 refine Finset.sum_le_sum λi _ => ?_
 apply le_trans (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (s i).t_pos.le)).le
 gcongr
 exact bound i
variable [Fintype L] [Harvest P]
def zz9 (n b d w extra:ℝ) :=
 extra+100*log (4+(extra+w)+2*(d*(n*b+1)))
lemma ceiling (x:Desk P α)
   (sep:∀ i j,i≠j->(s i).b<=(s j).a\/(s j).b<=(s i).a)
   {b:ℝ} (bound:∀ i,(s i).t<=b)
   (hw:0<=w) (trim:qdc k w f)
   (tag:∀ i σ j,x.Tagged (entry n (s i) σ) (λa=>f a j)) :
   x.H f<=finrank ℚ K*(Nat.card L:ℝ) *
    (max 0 (w - n * ∑ i,(s i).t*(s i).ell)+zz9 n b (Nat.card I) w k.surcharge):=by
 rw [mul_assoc,Nat.card_eq_fintype_card (α:=L),
   <- inv_mul_le_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K)))]
 apply (Harvest.low x _ (zw2 s n sep) f (λ _=>tag _ _) _
   (add_nonneg k.surcharge_nonneg hw) trim.width).trans
 gcongr 1
 have surv:=k.surcharge_nonneg
 have low:=zGr (K:=K) s n
 have e:=qxa (K:=K) s n
 have r:=qkl (K:=K) s n bound
 have nn:0<=ell (profiles (K:=K) s n):=by
   rw [qxb]
   exact Finset.sum_nonneg λi _=>mul_nonneg (by positivity) (s i).ell_pos.le
 rw [zz9,← add_assoc (max _ _) k.surcharge]
 apply add_le_add
 · rw [← max_add_add_right]
   gcongr 1 <;> linarith
 · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
end
end RankCircuits.Frost
namespace RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
open scoped Proof
lemma qAR {ι:Type*} {P:ι->Prop} (h:∀ᶠ i in cofinite,P i) :
  ∃ s:Finset ι, ∀ i∉s,P i :=
 ⟨(mem_cofinite.mp h).toFinset,by simp⟩
variable [t.HasCharts]
def tests (B w) (s:Finset (AllVPlace D.K)) :=
 s.inf (λv=>(t.probe v (t.lat B v) w).ker)
lemma qWa (B w x s) :
    x∈t.tests B w s ↔ ∀ v∈s,t.put v w x∈t.lat B v:=by
  classical
  unfold tests
  induction s using Finset.induction_on with
  | empty=>simp
  | insert _ _ _ ih=>rw [Finset.inf_insert,Obj.Cut.mem_inf,mem_probe_ker,ih,Finset.forall_mem_insert]
lemma qWb {B:t.Hist} {s:Finset (AllVPlace D.K)}
   (hs:∀ v∉s,t.lat B v=0) (w x) :
   x∈t.tests B w s ↔ ∀ v,t.put v w x∈t.lat B v:=by
 rw [qWa]
 refine ⟨λh v => ?_,λh v _=>h v⟩
 by_cases e:v∈s
 · exact h v e
 · rw [hs v e]
   exact t.put_mem v w x
lemma zAQ {B:t.Hist} {s:Finset (AllVPlace D.K)}
  (hs:∀ v∉s,t.lat B v=0) (w) :
  t.sol B w=t.tests B w s :=
 le_antisymm (sSup_le λ _ h x hx=>(t.qWb hs w x).mpr (h x hx))
  (le_sSup (λx=>(t.qWb hs w x).mp))
lemma mem_sol {B w x} :
  x∈t.sol B w ↔ ∀ v,t.put v w x∈t.lat B v:=by
 obtain ⟨s,hs⟩:=qAR (t.lat_eventually B)
 rw [t.zAQ hs,t.qWb hs]
lemma zAH {A B} (h:∀ v,t.lat A v<=t.lat B v) :
  t.sol A<=t.sol B :=
 λ _ _ hx=>t.mem_sol.mpr λv=>h v (t.mem_sol.mp hx v)
lemma sol_nil':t.sol [] = ⊤ :=
 top_unique λw x _=>t.mem_sol.mpr λv=>t.put_mem v w x
lemma prefixClosed_sol' (B):S.PrefixClosed (t.sol B):=by
 intro w w' hw
 apply Stage.Obj.Cut.ext;intro x
 simp only [Obj.Hom.mem_comap,mem_sol,t.put_prefix _ hw]
lemma sol_anti' (m B):t.sol (m :: B)<=t.sol B :=
 t.zAH (t.lat_cons_le m B)
lemma zAO {A B} {f:D.R} (hf:f.Good D.n)
  (h:∀ v,(t.op v f).Sends (t.lat A v) (t.lat B v))
  {w w'} (hw:w+f.cost D.n<=w') :
  (S.send f w w').map (t.sol A w)<=t.sol B w':=by
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Obj.Hom.mem_map.mp hy
 refine t.mem_sol.mpr λv => ?_
 rw [t.put_send v hf hw]
 exact h v (t.mem_sol.mp hx v)
variable [t.Register] [t.Low]
lemma sol_cons' {m:Move D.K t.Cut} (h:t.Small m.X) (B) :
   t.sec B m.X<=t.sol (m :: B):=by
 rintro w x ⟨hx,kx⟩
 refine t.mem_sol.mpr λv => ?_
 have hv:=t.mem_sol.mp hx v
 by_cases e:m.v=v
 · subst v
   rw [lat_cons_self]
   exact Sub.mem_move_of_mem hv (t.zky _ h kx)
 rwa [t.lat_cons_of_ne e]
lemma module_sol' (B):S.Module (t.sol B) :=
 λ _ hf hsc _ _=>t.zAO hf (λv=>t.zwK v hf hsc B)
lemma sol_shift' (m:Move D.K t.Cut) (B) {f:D.R} (hf:f.Good D.n) (hsc:f.Scalar)
   (hdiv:f.DivAt D.n m.v.2.rep m.d) {w w'} (hw:w+f.cost D.n<=w') :
   (S.send f w w').map (t.sol B w)<=t.sol (m :: B) w':=by
 refine t.zAO hf (λv => ?_) hw
 by_cases e:m.v=v
 · subst v
   rw [lat_cons_self]
   intro x hx
   exact (Sub.down_le_move _ _ _) (t.zwL m.v hf hsc B hdiv hx)
 rw [t.lat_cons_of_ne e]
 exact t.zwK v hf hsc B
lemma sol_act' {f:D.R} (hf:f.Good D.n) {B:t.Hist} (hB:B.On (t.Stable f))
  {w w'} (hw:w+f.cost D.n<=w') :
  (S.send f w w').map (t.sol B w)<=t.sol B w':=by
 refine t.zAO hf (λv => ?_) hw
 simpa using t.sends_lat v hf (F:=id) (hB.imp λ _ k h=>⟨h,k⟩)
lemma comap_sol_block' {q} {B:t.Hist} (hq:B.At (λv=>v.1≠q)) {d w w'}
   (hd:0<=d) (hw:w+d<=w') :
   (S.send (D.pow q d) w w').comap (t.sol B w')=t.sol B w:=by
 have hf:=D.good_pow q hd
 rw [← D.cost_pow q hd] at hw
 refine le_antisymm ?_ ((Obj.Hom.gc _ _ _).mp
   (t.module_sol' B hf (D.scalar_pow ..) hw))
 intro x hx
 refine t.mem_sol.mpr λv => ?_
 by_cases e:v.1=q
 · rw [t.lat_eq_zero (hq.imp λ _ h k=>h (k ▸ e))]
   exact t.put_mem v w x
 have k:=t.mem_sol.mp (Obj.Hom.mem_comap.mp hx) v
 rw [t.put_send v hf hw] at k
 exact t.zoO v B e hd (t.inlay v w x) k
lemma zAF (g:Gate) (B:t.Hist) (w) :
    (S.send (Op.gate g) w w).map (t.sol B w) ≤
      t.sol (B.instCut (t.act (Op.gate g)).map) w:=by
  have hf:(Op.gate g:D.R).Good D.n:=Op.good_gate _
  have h:Set.MapsTo (t.act (Op.gate g)).map {X | t.Small X} {X | t.Small X} :=
    λ _=>t.small_map' hf
  exact t.zAO hf (λv=>t.sends_lat v hf
    (λ _ _ k=>⟨h.closure (Obj.Hom.continuous_map _) k,le_rfl⟩)) (D.wc_gate _ le_rfl)
lemma sol_gate' (g:Gate) (B:t.Hist) (w) :
  t.sol (B.instCut (t.act (Op.gate g)).map) w =
   (S.send (Op.gate g) w w).map (t.sol B w):=by
 refine le_antisymm ?_ (t.zAF g B w)
 have h:=(S.send (Op.gate g) w w).map_mono
  (t.zAF g⁻¹ (B.instCut (t.act (Op.gate g)).map) w)
 rw [← Obj.Hom.mul_map,← S.send_gate_mul,mul_inv_cancel,S.send_gate_one,Obj.Hom.one_map,
  History.instCut_instCut] at h
 have e:(t.act (Op.gate g⁻¹)).map ∘ (t.act (Op.gate g)).map=(λx=>x):=by
  funext
  rw [Function.comp_apply,← Obj.Hom.mul_map,← act_gate_mul,inv_mul_cancel,
   act_gate_one,Obj.Hom.one_map]
 have ei:B.instCut (λx=>x)=B:=History.instCut_id B
 rwa [e,ei] at h
end RFS.Tape
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RC
lemma zeM {x y:G.R} {g:fixed ℝ} (p:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g x.val y.val) :
 AlmostLE 2 x y:=Much.toWeaker (g:=g) (x:=max (x.val-y.val) 0) (y:=1) p
lemma zeL {x y:G.R} {g:fixed ℝ} (p:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq g x.val y.val) :
 AlmostEq 2 x y:=Much.toWeaker (g:=g) (x:=x.val-y.val) (y:=1) p
lemma qjQ {a x b:G.R} (h:AlmostLE 2 a x) (k:AlmostLE 2 x b)
  (u:Grow 2 a 1) (v:Grow 2 b 1):Grow 2 x 1:=by
 rcases le_total 0 x with p|p
 · exact k.upperGrow p v
 have t:AlmostLE 2 (-x) (-a):=h.balance (by linarith only [])
 simpa only [neg_neg] using (t.upperGrow (neg_nonneg.mpr p) u.negLeft).negLeft
lemma ztS [C.FullStock] (X:C.Obj) (f:X.Sub->G.R)
  (hf:Legal f)
  (h:∀ e:ℝ,0<e -> ∃ U,(AlmostLE 2 (f U) (G.ofReal e))) :
  ∃ U,(AlmostLE 2 (f U) 0):=by
 let r (n:ℕ):ℝ:=1/(n+1)
 obtain ⟨U,k⟩:=diagonal X (λn U=>f U - G.ofReal (r n))
  (λn I=>plot_fun λJ _ x hx=>Plot.app (Plot.app (Scale.legal_sub J) ((hf J).app hx)) (legal_auto (G.ofReal (r n)) J))
  (λn=>by
   obtain ⟨U,hu⟩:=h (r n) (by unfold r;positivity)
   refine ⟨U,λi hi => ?_⟩
   have he:G.ofReal (r n)<=G.ofReal (r i) :=
    (St.cast_le ..).mpr (one_div_le_one_div_of_le (by positivity) (by gcongr))
   (apply AlmostLE.balance hu;linarith only [he]))
 refine ⟨U,tiny_of_le_real (λe he => ?_)⟩
 obtain ⟨i,hj⟩:∃ i,r i<e:=exists_nat_one_div_lt he
 have q:AlmostLE 2 (f U) (G.ofReal (r i)) :=
  (k i).balance (by linarith only [])
 have p:=((HasSt.ofReal G _).lt (HasSt.of_up _)).mp hj
 rw [abs_of_nonneg (le_max_right ..),sub_zero]
 refine max_le (le_of_not_gt λh=>p ((AlmostLE.of_le h.le).trans q)) ?_
 exact le_of_not_gt λh=>p ((AlmostLE.of_le h.le).trans
  ((HasSt.zero.le (HasSt.ofReal G _)).mp (show 0<=r i by unfold r;positivity)))
lemma Cold.Link.closed {D:Stage} [D.Strict] {P:Cold C D} {X:C.Obj} {x}
    [C.FullStock] (l:P.Link X x) (f:X.Sub->G.R) (hf:Legal f) :
    IsClosed {z:x.Cut×ℝ | ∃ U,l.cut U=z.1/\HasSt (f U) z.2}:=by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨v,r⟩ hz
  obtain ⟨V,rfl⟩:=l.cut_surj v
  have hd U:HasSt (V.delta U) (dist (l.cut V) (l.cut U)) :=
    (l.st_gap V U).add (l.st_gap U V)
  obtain ⟨U,h⟩:=ztS X (λU=>max (V.delta U) (|G.ofReal r - f U|))
    (λI=>plot_fun λJ _ x hx=>Plot.app (Plot.app (Scale.legal_max J)
      (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_delta J) (legal_auto X J)) (legal_auto V J)) hx))
      (Plot.app (Scale.legal_abs J) (Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (G.ofReal r) J)) ((hf J).app hx))))
    (λe he=>by
      obtain ⟨⟨w,s⟩,⟨U,hw,hs⟩,hk⟩:=Metric.mem_closure_iff.mp hz e he
      obtain rfl:w=_:=hw.symm
      change HasSt (f U) s at hs
      rw [Prod.dist_eq,Real.dist_eq] at hk
      exact ⟨U,(((hd U).max ((HasSt.ofReal G r).sub hs).abs).le
        (HasSt.ofReal G e)).mp hk.le⟩)
  refine ⟨U,(dist_le_zero.mp (((hd U).le HasSt.zero).mpr ?_)).symm,
    (HasSt.ofReal G r).of_approx ?_⟩
  · exact (AlmostLE.of_le (le_max_left _ _)).trans h
  · apply Much.of_abs_bound h
    rw [abs_sub_comm,sub_zero]
    exact (le_max_right _ _).trans (le_max_left _ _)
end RC
namespace RCPortal.Deck
variable [H.Rolls] {V:Venue K R}
 {D:Stage} {hotStage:FinPlace K->Stage}
 {M:∀ v,(hotStage v).Motion}
 {d:Deck V D M}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
 {a:R.Bundle X X'} {b:R.Bundle Y Y'}
namespace Seed
variable {F J:Contour D M} (s:d.Seed a F) (z:d.Seed b J)
def cap (u:F.obj.Cut) (r:ℝ) :=
 ∃ U,s.cold.cut U=u/\HasSt (a.d U) r
def deg:=Relax.deg s.cap
lemma deg_bot:s.deg ⊥ = 0:=Relax.deg_bot ⟨⊥, s.cold.cut_bot,by rw [a.d_bot];exact .zero⟩
lemma bdd:∃ r, ∀ u e,s.cap u e->e<=r:=by
 obtain ⟨c,b,k⟩:=s.fits.upper
 exact ⟨sts c,λ _ _ ⟨_,_,h⟩=>(h.le (has_sts b)).mpr (k _)⟩
variable [C.Compact] [D.Strict]
lemma qll:IsClosed {p:F.obj.Cut×ℝ | s.cap p.1 p.2}:=by
  have:Legal X':=a.legal_hot
  exact s.cold.closed (λU=>a.d U) (λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Curve.Bundle.legal_d J) (legal_auto X J)) (this J)) (legal_auto a J)) ‹Plot x›) (legal_auto (Roof.fast t) J))
lemma relax:Relax s.cap s.deg (Relax.bias s.cap):=Relax.relax_deg s.qll s.bdd
lemma usc (r:ℝ):IsClosed {u | ↑r <= s.deg u}:=s.relax.usc s.qll s.bdd r
lemma deg_bdd:∃ r:ℝ, ∀ u,s.deg u <= ↑r:=by
 obtain ⟨_,k⟩:=s.bdd
 exact ⟨_,λu=>s.relax.bound (k u)⟩
lemma good_top:s.deg ⊤ ≠ ⊥ := ne_bot_of_le_ne_bot WithBot.coe_ne_bot
 (s.relax.lower ⟨⊤,s.cold.cut_top,has_sts s.fits.vol⟩)
lemma lower (U) {r:ℝ} (h:(AlmostLE 2 (G.ofReal r) (a.d U))) :
  ↑(r - Relax.bias s.cap) <= s.deg (s.cold.cut U):=by
 obtain ⟨c,b,k⟩:=s.fits.upper
 have st:=has_sts (show (Grow 2 (a.d U) 1) from qjQ h (k U) (HasSt.ofReal G r).bdd b)
 exact (WithBot.coe_le_coe.mpr (sub_le_sub_right
  (((HasSt.ofReal G r).le st).mpr h) _)).trans (s.relax.lower ⟨U,rfl,st⟩)
lemma two (f:(HX.Hom X Y)) (u v) (reb fee:ℝ)
  (step:∀ {U T},s.cold.cut U=u->z.cold.cut T=v →
    (Grow 2 (a.d U) 1)->(Grow 2 (b.d T) 1) →
    (AlmostLE 2 (a.d U+b.d T+G.ofReal reb) (a.d (f.stop U T)+b.d (f.pass U T)+G.ofReal fee))) :
  s.deg u+z.deg v + ↑reb ≤
    s.deg (u⊓(s.cold.map z.cold f).comap v) +
     z.deg ((s.cold.map z.cold f).map u⊔v) + ↑fee:=by
 apply s.relax.two z.relax
 rintro _ _ ⟨U,rfl,p⟩ ⟨T,rfl,q⟩
 have le:=step rfl rfl p.bdd q.bdd
 have bd:(Grow 2 (a.d (f.stop U T)) 1)/\(Grow 2 (b.d (f.pass U T)) 1):=by
  obtain ⟨x,hx,k⟩:=s.fits.upper
  obtain ⟨y,hy,w⟩:=z.fits.upper
  have b:=((p.bdd.add q.bdd).add (HasSt.ofReal G reb).bdd).subOne (HasSt.ofReal G fee).bdd
  exact ⟨qjQ (le.absorb (w (f.pass U T)) (by linarith only []))
    (k (f.stop U T)) (b.subOne hy) hx,
    qjQ (le.absorb (k (f.stop U T)) (by linarith only []))
    (w (f.pass U T)) (b.subOne hx) hy⟩
 rw [← s.cold.cut_image z.cold,← s.cold.cut_preimage z.cold,
  <- s.cold.cut_inf, <- z.cold.cut_sup]
 exact ⟨_,_,⟨_,rfl,has_sts bd.1⟩,⟨_,rfl,has_sts bd.2⟩,
  (((p.add q).add (HasSt.ofReal G reb)).le
    (((has_sts bd.1).add (has_sts bd.2)).add (HasSt.ofReal G fee))).mpr le⟩
lemma grade [R.Graded] (f:(HX.Hom X Y)) (u v) {r:ℝ} (h:(AlmostLE 2 (a.pole b f) (G.ofReal r))) :
  s.deg u+z.deg v ≤
   s.deg (u⊓(s.cold.map z.cold f).comap v) +
    z.deg ((s.cold.map z.cold f).map u⊔v) + ↑r:=by
 simpa using s.two z f u v 0 r (λ{U T} _ _ _ _=>by
  rw [St.cast_zero,add_zero]
  exact (zeM (G:=G) (x:=a.d U+b.d T) (y:=a.d (f.stop U T)+b.d (f.pass U T)+a.pole b f) (a.grade b f U T)).absorb h (by linarith only []))
end OAI.NumberTheory.RFS.RCPortal.Deck.Seed
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RC
def branches (K:Type) [Field K] [NumberField K] (s:Finset Nat.Primes) :
 Finset (FinPlace K):=s.sigma (λ _=>Finset.univ)
@[simp] theorem qVM (s:Finset Nat.Primes) (v:FinPlace K) :
  v∈branches K s↔v.1∈s:=by
 simp [branches]
end RC
namespace Venue
variable (V:Venue K R) (weight:∀ v,wt v=(Module.finrank ℚ K:ℝ)⁻¹)
def share (v:FinPlace K) {X:H.Obj} (U T:X.Sub):G.R :=
 ((V.panel v X).image U).leak ((V.panel v X).image T)
include weight in
lemma zDc (v:FinPlace K) {X:H.Obj} {U T:X.Sub} {r:ℝ}
  (h:HasSt (V.leak v X U T) r):HasSt (V.share v U T) (wt v*r):=by
 have g:=(HasSt.ofReal G (wt v)).mul h
 rw [leak,← mul_assoc,weight] at g
 have z:(Module.finrank ℚ K:G.R)≠0:=by
  exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
 rw [St.cast_inv,St.cast_natCast,inv_mul_cancel₀ z,one_mul,← weight v] at g
 exact g
variable {X:Nat.Primes->H.Obj}
lemma zFh (s:Finset Nat.Primes) (U T:∀ p,(X p).Sub) :
  ∑ v∈branches K s,V.share v (U v.1) (T v.1) =
  ∑ p∈s,(U p).leak (T p):=by
 rw [branches,Finset.sum_sigma]
 exact Finset.sum_congr rfl λp _=>(V.panels p).sum_leak (U p) (T p)
include weight in
lemma zDd (s:Finset Nat.Primes) (U T:∀ p,(X p).Sub) {r:FinPlace K->ℝ}
  (h:∀ v∈branches K s,HasSt (V.leak v (X v.1) (U v.1) (T v.1)) (r v)) :
  HasSt (∑ p∈s,(U p).leak (T p)) (∑ v∈branches K s,wt v*r v):=by
 rw [← V.zFh s]
 exact st_sum _ λv hv=>V.zDc weight v (h v hv)
lemma qM4 (s:Finset (FinPlace K)) (U T:∀ p,(X p).Sub)
  {r:FinPlace K->ℝ}
  (h:∀ v∈s, ∃ x:G.R,x<=V.share v (U v.1) (T v.1)/\HasSt x (wt v*r v)) :
  ∃ F:Finset Nat.Primes,(AlmostLE 2 (G.ofReal (∑ v∈s,wt v*r v)) (∑ p∈F,(U p).leak (T p))):=by
 classical
 refine ⟨s.image Sigma.fst, ?_⟩
 choose! x le st using h
 have hx : ∑ v∈s,x v <= ∑ p∈s.image Sigma.fst,(U p).leak (T p):=by
  rw [← V.zFh]
  refine (Finset.sum_le_sum le).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
   (λ _ _ _=>HX.Obj.Sub.leak_nonneg ..))
  intro v hv
  exact (qVM ..).mpr (Finset.mem_image_of_mem _ hv)
 exact ((HasSt.eq (HasSt.ofReal G _) (st_sum s st)).mp rfl).le.trans (AlmostLE.of_le hx)
end Venue
namespace RCPortal
variable [H.Rolls] {V:Venue K R} {W:WC wt} {P:RCPortal V W}
variable {X Y:C.Obj} {X' Y':HPrime->H.Obj} {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable {A B:W.Bundle}
namespace Link
variable (l:P.Link a A) [W.Sound]
def bias (l:P.Link a A):ℝ:=P.bias₀ l.toSeed
lemma lower (U) {r:ℝ} (h:(AlmostLE 2 (G.ofReal r) (a.d U))) :
  ↑(r - l.bias)<=A.deg (l.cold.cut U):=by
 erw [l.matchCoat.degree]
 exact P.lower₀ l.toSeed U h
lemma attain {u:A.obj.Cut} {r:ℝ} (h:A.deg u = ↑r) :
  ∃ U,l.cold.cut U=u/\HasSt (a.d U) (r+l.bias):=by
 apply P.attain₀ l.toSeed
 exact (l.matchCoat.degree u).symm.trans h
lemma bias_nonneg:0<=l.bias:=by
 have h:=l.lower ⊥ (r:=0) (by rw [St.cast_zero,a.d_bot];exact AlmostLE.refl _)
 simpa [WC.Sound.deg_bot] using h
lemma bound (U) {r:ℝ} (h:A.deg (l.cold.cut U) <= ↑r) :
  (AlmostLE 2 (a.d U) (G.ofReal (r+l.bias))):=by
 by_contra he
 obtain ⟨c,hc,k⟩:=l.fits.upper
 have hx:(Grow 2 (a.d U) 1):=by
  have:=(HasSt.ofReal G (r+l.bias)).bdd
  exact qjQ (AlmostLE.of_le (AlmostLE.false_lt he).le) (k U) this hc
 have hs:=has_sts hx
 have e:=WithBot.coe_le_coe.mp ((l.lower U ((HasSt.le (HasSt.ofReal G _) hs).mp le_rfl)).trans h)
 exact he ((hs.le (HasSt.ofReal G _)).mp (sub_le_iff_le_add.mp e))
lemma bias_zero (h:∀ U,(AlmostLE 2 (a.d U) ((0:G.R)))):l.bias=0:=by
 obtain ⟨U,_,k⟩:=l.attain (u:=⊥) (r:=0) (by simp [WC.Sound.deg_bot])
 rw [zero_add] at k
 exact le_antisymm ((k.le HasSt.zero).mpr (h U)) l.bias_nonneg
include l in
lemma deg_nonpos (h:∀ U,(AlmostLE 2 (a.d U) ((0:G.R)))) (u):A.deg u<=0:=by
 by_contra! hp
 lift (A.deg u) to ℝ using (bot_le.trans_lt hp).ne' with r e
 obtain ⟨U,_,k⟩:=l.attain e.symm
 rw [l.bias_zero h,add_zero] at k
 exact hp.not_ge (WithBot.coe_le_coe.mpr ((k.le HasSt.zero).mpr (h U)))
lemma neutral (h:∀ U,(AlmostLE 2 (a.d U) ((0:G.R)))) {U} (k:(AlmostLE 2 ((0:G.R)) (a.d U))) :
  A.Neutral (l.cold.cut U) :=
 le_antisymm (l.deg_nonpos h _) (by
  simpa [l.bias_zero h] using l.lower U (r:=0) (by simpa))
include l in
lemma semistable (h:∀ U,(AlmostLE 2 (a.d U) ((0:G.R)))) (k:(AlmostLE 2 ((0:G.R)) a.vol)) :
  A.Semistable :=
 ⟨by simpa only [l.cold.cut_top] using l.neutral h (U:=⊤) k,l.deg_nonpos h⟩
end OAI.NumberTheory.RFS.RCPortal.Link
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RCPortal.Deck
variable [H.Rolls] {V:Venue K R}
 {D:Stage} {hotStage:FinPlace K->Stage}
 {M:∀ v,(hotStage v).Motion}
 {d:Deck V D M}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
 {a:R.Bundle X X'} {b:R.Bundle Y Y'}
namespace Seed
variable {F J:Contour D M} (s:d.Seed a F) (z:d.Seed b J)
lemma sends (v:FinPlace K) (g) :
  ((s.hot v).map (z.hot v) g).Sends (F.base v) (J.base v):=by
 rw [← s.base, <- z.base]
 exact Heat.Link.sends ..
variable {f:(HX.Hom X Y)}
lemma carries [R.Sound] (v:FinPlace K) {g} (h:a.Spec b (std v.1) f g)
  {u y} (le:(s.cold.map z.cold f).map u<=y) :
  ((s.hot v).map (z.hot v) g).Carries (F.red v u) (J.red v y):=by
 obtain ⟨U,rfl⟩:=s.cold.cut_surj u
 obtain ⟨T,rfl⟩:=z.cold.cut_surj y
 have e:z.cold.cut (f.image U⊔T)=z.cold.cut T:=by
  rw [z.cold.cut_sup,s.cold.cut_image z.cold,sup_eq_right.mpr le]
 rw [← e]
 exact Heat.Link.Models.carries (s.red v _) (z.red v _) (h.red_maps le_sup_left)
variable [R.Graded]
 (unit:∀ v,(M v).unit=1)
 (weight:∀ v,wt v=(Module.finrank ℚ K:ℝ)⁻¹)
include unit weight
private lemma defect (v:FinPlace K) {g} (h:a.Spec b (std v.1) f g)
   (U T) (r:ℝ) :
   ∃ x≤V.share v (b.red (std v.1) (f.pass U T))
     (g.pass (a.red (std v.1) U) (b.red (std v.1) T)),
    HasSt x (wt v*F.defect J (s.cold.map z.cold f) (s.sends z v g)
     (s.cold.cut U) (z.cold.cut T) r):=by
 unfold Contour.defect
 rcases le_total r 0 with hr|hr
 · have k (w:(J.bar v r).Cut):len w=0:=by
    apply le_antisymm _ w.len_nonneg
    refine w.len_le_vol.trans ?_
    have e:=(J.base v).down_anti hr
    rw [Lat.down_zero] at e
    rw [Contour.bar,Lat.vol_window,gap,inf_eq_left.mpr e,sub_self,mul_zero]
   rw [k,k,sub_self,mul_zero]
   exact ⟨0,HX.Obj.Sub.leak_nonneg ..,HasSt.zero⟩
 have j:=Heat.Link.Models.defect (unit v) (s.base v) (z.base v)
   (((s.hot v).base_down hr).trans (congrArg (λL=>L.down r) (s.base v)))
   (((z.hot v).base_down hr).trans (congrArg (λL=>L.down r) (z.base v)))
   (brief_rollIm _ (HasSt.ofReal G r).bdd)
   (brief_rollIm _ (HasSt.ofReal G r).bdd)
   (s.red v U) (z.red v T) (z.red v (f.pass U T))
   (HX.Hom.image_le.mpr (λ _ _ hx =>
    HX.Hom.mem_preimage.mpr (g.apply_mem_rollIm hx)))
   (h.pass_le U T)
   (s.sends z v g) ((s.sends z v g).down r)
 rw [← s.cold.cut_image z.cold, <- z.cold.cut_sup]
 refine ⟨_, ?_,V.zDc weight v j⟩
 rw [Venue.share,HX.Hom.image_sup]
 rw [HX.Hom.image_sup _ ((g.image _)⊔_) _]
 refine (HX.Obj.Sub.leak_sup_le ..).trans ?_
 rw [HX.Obj.Sub.leak_self,add_zero]
 exact le_rfl
variable {g:∀ p,(HX.Hom (X' p) (Y' p))}
lemma zFd (h:a.Arrow b f g) (U T) (S:Finset (FinPlace K)) (r:FinPlace K->ℝ) :
  (AlmostLE 2 (G.ofReal (∑ v∈S,wt v*F.defect J (s.cold.map z.cold f) (s.sends z v (g (std v.1)))
   (s.cold.cut U) (z.cold.cut T) (r v))) (a.rebate b f U T)):=by
 obtain ⟨N,k⟩:=V.qM4 S
  (λp=>b.red (std p) (f.pass U T))
  (λp=>(g (std p)).pass (a.red (std p) U) (b.red (std p) T))
  (λv _=>s.defect z unit weight v (h.spec (V.has v.1)) U T (r v))
 apply k.trans
 simp_rw [← (h.spec (V.has _)).refund_eq U T]
 exact AlmostLE.of_le <| sum_le_sumOn (a.legal_refund_p b f U T) std_injective N
  (λp _=>d.pays p) (λ _ _=>a.refund_nonneg ..)
lemma rebate [C.Compact] [D.Strict] (h:a.Arrow b f g)
   (u y) (S:Finset (FinPlace K)) (r:FinPlace K->ℝ) :
   s.deg u+z.deg y +
    ↑(∑ v∈S,wt v*F.defect J (s.cold.map z.cold f) (s.sends z v (g (std v.1))) u y (r v)) ≤
    s.deg (u⊓(s.cold.map z.cold f).comap y) +
     z.deg ((s.cold.map z.cold f).map u⊔y):=by
 apply le_trans (s.two z f u y _ 0 ?_)
 · rw [WithBot.coe_zero,add_zero]
 · rintro U T rfl rfl bu bt
   rw [St.cast_zero,add_zero]
   exact (s.zFd z unit weight h U T S r).absorb
    (zeM (G:=G) (x:=a.d U+b.d T+a.rebate b f U T) (y:=a.d (f.stop U T)+b.d (f.pass U T)) (h.grade_rebate U T (Grow.weaken bu) (Grow.weaken bt))) (by linarith only [])
end RCPortal.Deck.Seed
variable [H.Rolls] {V:Venue K R} {W:WC wt} {P:RCPortal V W}
variable {X:C.Obj} {X' X₀:HPrime->H.Obj}
variable {a:R.Bundle X X'} {a₀:R.Bundle X X₀}
variable {i:∀ p,(HX.Hom (X₀ p) (X' p))} {s:Scale}
namespace RC
structure ShortShrink (a:R.Bundle X X') (a₀:R.Bundle X X₀)
  (i:∀ p,(HX.Hom (X₀ p) (X' p))):Prop extends a.Shrink a₀ i ⊥ where
 brief (p:Nat.Primes):Brief (i (std p)).range
 support:∃ ps:Finset Nat.Primes,
  ∀ p∈t.pays,(∀ q∈ps,p≠(std q))->(i p).range = ⊤
namespace ShortShrink
lemma mk' (h:a.Shrink a₀ i s)
  (br:∀ p:Nat.Primes,Brief (i (std p)).range)
  (ps:Finset Nat.Primes)
  (supp:∀ p∈t.pays,(∀ q∈ps,p≠(std q))->(i p).range = ⊤) :
  ShortShrink a a₀ i :=
 ⟨h.mono bot_le,br,ps,supp⟩
variable (h:ShortShrink a a₀ i)
include h
def ps (h:ShortShrink a a₀ i):=h.support.choose
lemma off {p:Nat.Primes} (pay:(std p)∈t.pays) (hp:p∉h.ps) :
  (i (std p)).range = ⊤ :=
 h.support.choose_spec _ pay λ _ hq e=>hp ((std_injective e).symm ▸ hq)
lemma pole:(AlmostLE 2 (a₀.pole a (HX.Hom.id X)) ((0:G.R))):=by
 exact (zeL (G:=G) (x:=a₀.pole a (HX.Hom.id X)) (y:=0) h.pole_zero).le
section
variable [C.Compact] [R.Graded]
lemma d_le (U:X.Sub):(AlmostLE 2 (a₀.d U) (a.d U)):=by
 have t:=a₀.grade a (HX.Hom.id X) U ⊥
 rw [HX.Hom.id_stop,HX.Hom.id_pass,inf_bot_eq,sup_bot_eq,a.d_bot,a₀.d_bot] at t
 exact (zeM (G:=G) (x:=a₀.d U+0) (y:=0+a.d U+a₀.pole a (HX.Hom.id X)) t).absorb h.pole (by linarith only [])
lemma qMS (U:X.Sub):(AlmostLE 2 (a.d U - a.fee i ⊤) (a₀.d U)):=by
 have t:=a₀.grade a (HX.Hom.id X) ⊤ U
 rw [HX.Hom.id_stop,HX.Hom.id_pass,top_inf_eq,top_sup_eq,a.d_top,a₀.d_top] at t
 have k:AlmostLE 2 (a₀.vol+a.d U) (a₀.d U+a.vol) :=
  (zeM (G:=G) (x:=a₀.vol+a.d U) (y:=a₀.d U+a.vol+a₀.pole a (HX.Hom.id X)) t).absorb h.pole (by linarith only [])
 exact k.absorb (zeL (G:=G) (x:=a₀.vol) (y:=a.vol - a.fee i ⊤) h.volume).symm.le (by linarith only [])
end
variable [R.Sound]
lemma zC9 {loc:∀ v,Tower (W.motion v)}
  (k:∀ v,(P.hot v).Link (X' (std v.1)) (loc v)) :
  HasSt (a.fee i ⊤)
   (∑ v∈branches K h.ps,
    wt v*gap (k v).base ((k v).lat (i (std v.1)).range)):=by
 have e:a.fee i ⊤ =
   ∑ p∈h.ps,(a.red (std p) ⊤).leak (i (std p)).range:=by
  refine sumOn_eq (h.toShrink.legal_wear_p ⊤) std_injective h.ps (λp _=>P.pays p) ?_
  intro p hp hs
  rw [Curve.Bundle.wear,h.support.choose_spec p hp hs]
  exact HX.Obj.Sub.leak_eq_zero.mpr le_top
 rw [e]
 refine V.zDd P.weight h.ps (λp=>a.red (std p) ⊤) (λp=>(i (std p)).range) ?_
 intro v _
 rw [a.red_top (V.has v.1)]
 exact (k v).lat_st brief_top (h.brief v.1)
lemma fee_bound [R.IsFree] (P:RCPortal V W) (d:(Grow 2 X.dim 1)) :
  (Grow 2 (a.fee i ⊤) 1):=by
 have bar (p:Nat.Primes):Bar (G.res t.bar) (X' (std p)) :=
  ⟨_,a.free (V.has p),d⟩
 exact (h.zC9 (λv=>(P.hot v).root _ (bar v.1))).bdd
end ShortShrink
variable [C.Compact] [R.Graded] [R.IsFree]
lemma Fits.larger (hf:Fits a₀) (P:RCPortal V W) (h:ShortShrink a a₀ i):Fits a:=by
 obtain ⟨c,hc,k⟩:=hf.upper
 have b:=h.fee_bound P hf.dim
 refine ⟨hf.dim,?_,c+a.fee i ⊤,by (exact Grow.add hc b),λU => ?_⟩
 · simpa only [sub_add_cancel] using ((zeL (G:=G) (x:=a₀.vol) (y:=a.vol - a.fee i ⊤) h.volume).grow hf.vol).add b
 (apply AlmostLE.absorb (ShortShrink.qMS h U) (k U);linarith only [])
lemma Fits.smaller (hf:Fits a) (P:RCPortal V W) (h:ShortShrink a a₀ i):Fits a₀:=by
 obtain ⟨c,hc,k⟩:=hf.upper
 refine ⟨hf.dim,?_,c,hc,λU=>(h.d_le U).trans (k U)⟩
 exact (zeL (G:=G) (x:=a₀.vol) (y:=a.vol - a.fee i ⊤) h.volume).symm.grow (hf.vol.subOne (h.fee_bound P hf.dim))
end OAI.NumberTheory.RFS.RC
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RCPortal
variable [H.Rolls]
lemma qy5 [StagePortalTheory] [C.FullStock] (X:C.Obj) (Y:H.Obj)
  (V:Venue K R)
  (deep:(Much 2 1 t.bar)) (pays:∀ p:Nat.Primes,(std p)∈t.pays) :
  ∃ (D F:Stage) (m:F.Motion),
   D.Full/\D.Bounded/\F.Full/\F.Bounded/\m.unit=1 ∧
   Nonempty (Deck V D (λ _=>m)):=by
 have m:G.Mod t.bar:=t.bar_bounds.2.mono (t.gaps.2.1.le.trans t.gaps.2.2.le)
 have h:Much 2 1 (G.res t.bar):=λk=>deep ((Scale.res_approx m).symm.transferGrow k)
 have pos:0<G.res t.bar:=m.posRes (deep.le_one t.bar_bounds.1)
 obtain ⟨D,df,db,⟨c⟩⟩:=exists_cold C X
 obtain ⟨F,ff,fb,m,e,⟨q⟩⟩:=exists_heat H Y (G.res t.bar)
  (Module.finrank ℚ K) pos h
  (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))
  (HasSt.natCast _).bdd
 exact ⟨D,F,m,df,db,ff,fb,e,⟨c,
  λv=>q.mask (V.panels v.1) v.2 pos,λv=>q.mask_proj (V.panels v.1) v.2 pos,
  h,pos,pays⟩⟩
end OAI.NumberTheory.RFS.RCPortal
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj Curve
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 [C.Compact] [R.Graded]
 {X Y:C.Obj} {X' Y':HPrime->H.Obj} {a:R.Bundle X X'} {b:R.Bundle Y Y'}
lemma Fits.prod (h:Fits a) (k:Fits b):Fits (a.prod b) where
 dim:=by rw [dim_prod];(exact Grow.add h.dim k.dim)
 vol:=(zeL (G:=G) (x:=(a.prod b).vol) (y:=a.vol+b.vol) (a.vol_prod b)).symm.grow (h.vol.add k.vol)
 upper:=by
  obtain ⟨c,hc,u⟩:=h.upper
  obtain ⟨d,hd,v⟩:=k.upper
  refine ⟨c+d,by (exact Grow.add hc hd),λU => ?_⟩
  have l:=(a.arrow_fst b).push_d U
  have r:=(a.arrow_snd b).push_d (U⊓(Hom.fst X Y).ker)
  have e:U⊓(Hom.fst X Y).ker⊓(Hom.snd X Y).ker = ⊥ := by
   refine le_bot_iff.mp ?_
   intro p x hx
   simp [El.ext_iff] at hx ⊢
   exact ⟨hx.1.2,hx.2⟩
  rw [e,(a.prod b).d_bot] at r
  have q:=(zeM (G:=G) (x:=(a.prod b).d U) (y:=(a.prod b).d (U⊓(Hom.fst X Y).ker)+a.d ((Hom.fst X Y).image U)) l).trans ((zeM (G:=G) (x:=(a.prod b).d (U⊓(Hom.fst X Y).ker)) (y:=0+b.d ((Hom.snd X Y).image (U⊓(Hom.fst X Y).ker))) r).add (u ((Hom.fst X Y).image U)))
  exact q.absorb (v ((Hom.snd X Y).image (U⊓(Hom.fst X Y).ker))) (by linarith only [])
end OAI.NumberTheory.RFS.RC
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RCPortal.Deck
variable [H.Rolls] {V:Venue K R}
 {D:Stage} {hotStage:FinPlace K->Stage}
 {M:∀ v,(hotStage v).Motion}
 {d:Deck V D M}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
 {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable {F J:Contour D M}
structure Stamp (d:Deck V D M) (F:Contour D M):Type 2 where
 X:C.Obj
 X':HPrime->H.Obj
 a:R.Bundle X X'
 s:d.Seed a F
def Arrow (x:d.Stamp F) (y:d.Stamp J)
  (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj J.obj)) (g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (J.loc v))):Prop :=
 ∃ r w,x.a.Arrow y.a r w/\x.s.cold.map y.s.cold r=f ∧
  (λv=>(x.s.hot v).map (y.s.hot v) (w (std v.1)))=g
lemma Arrow.sends {x:d.Stamp F} {y:d.Stamp J} {f g} (h:Arrow x y f g) (v) :
  (g v).Sends (F.base v) (J.base v):=by
 obtain ⟨_,_,_,rfl,rfl⟩:=h
 exact x.s.sends ..
variable [C.Compact] [R.Graded] [R.IsFree]
 [D.Full] [D.Bounded] [∀ v,(hotStage v).Full] [∀ v,(hotStage v).Bounded]
abbrev ink (a:R.Bundle X X') (h:RC.Fits a)
  {obj:D.Obj} {loc:∀ v,Tower (M v)} {base:∀ v,(loc v).Lat}
  (l:d.cold.Link X obj) (k:∀ v,(d.hot v).Link (X' (std v.1)) (loc v))
  (e:∀ v,(k v).base=base v):Ink d.Stamp obj loc base :=
 let o:=d.contourLaw.exists_red a h l k
 ⟨o.choose,o.choose_spec.1,_,_,a,l,k,h,e,o.choose_spec.2⟩
abbrev Stamp.prod (x:d.Stamp F) (y:d.Stamp J) :
  Ink d.Stamp ((OAI.NumberTheory.RFS.Stage.Obj.prod F.obj J.obj)) (λv=>(OAI.NumberTheory.RFS.Tower.prod (F.loc v) (J.loc v)))
   (λv=>(F.base v).prod (J.base v)) :=
 ink (x.a.prod y.a) (x.s.fits.prod y.s.fits) (x.s.cold.prod y.s.cold)
  (λv=>(x.s.hot v).prod (y.s.hot v))
  (λv=>by rw [Heat.Link.base_prod,x.s.base,y.s.base])
end Deck
end RCPortal
end RFS
end NumberTheory
end OAI
end
end
