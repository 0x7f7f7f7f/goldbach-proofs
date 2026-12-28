import Conjectures.Goldbach.Bsd386Dispersion.Volume073
import Conjectures.Goldbach.Bsd386Dispersion.Volume076
import Conjectures.Goldbach.Bsd386Dispersion.Volume077
import Conjectures.Goldbach.Bsd386Dispersion.Volume079
import Conjectures.Goldbach.Bsd386Dispersion.Volume083
import Mathlib.MeasureTheory.Integral.Layercake
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open SharedCat P2 P2.H
open Filter Topology MeasureTheory
open CategoryTheory CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open scoped Score
section
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
private lemma copyScore
  {K:Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
  {u:ℝ → K} (hu:Antitone u) (f:Score L)
  (hs : ∀ a,size (u a)=size (f.level a)) (ht:size (⊤:K)=size (⊤:L)):
  ∃ g:Score K,g.level=u∧g.law=f.law:=by
 have valid:Score.Valid u:=by
  refine Score.valid_of_limits hu (fun a ↦ ?_) ?_ ?_
  · refine tendsto_iff_dist_tendsto_zero.mpr
     ((tendsto_iff_dist_tendsto_zero.mp (f.tendsto_level_left a)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with b (h:b<a)
    rw [dist_eq_size_sub (hu h.le),hs,hs,dist_eq_size_sub (f.antitone h.le)]
  · refine tendsto_iff_dist_tendsto_zero.mpr
     ((tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atBot).congr fun b ↦ ?_)
    rw [dist_comm (u b),dist_comm (f.level b),dist_eq_size_sub le_top,
     dist_eq_size_sub le_top,hs,ht]
  · refine tendsto_iff_dist_tendsto_zero.mpr
     ((tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atTop).congr fun b ↦ ?_)
    rw [dist_eq_size_sub bot_le,dist_eq_size_sub bot_le,hs,size_bot,size_bot]
 exact ⟨Score.ofValid u valid,rfl,Score.ext_real_Ici fun a ↦ by rw [Score.law_Ici,Score.law_Ici]; exact hs a⟩
end
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
 [CountablyIncomplete u] [∀ i,FrameCompat (A i)]
 (r:Receipt A u)
namespace DeckLim
section
variable (X:Fam A u)
private def Tracks (f:Score (Cut (r.F.obj X))) (g : ∀ i,Score (Cut (X.rep i))):Prop:=
 ∀ a,f.level a=r.cut X (fun i ↦ (g i).level a)
private lemma exists_tracks [Neutral (r.F.obj X)] {μ:Measure ℝ}
  (g : ∀ i,Score (Cut (X.rep i))) (hg : ∀ i,(g i).law=μ)
  (hc : ∀ i,(g i).Hyaline):
  ∃ f,Tracks r X f g∧f.law=μ∧f.Hyaline:=by
 obtain ⟨i,_⟩:=(show ∀ᶠ _i in (u:Filter I),True from .of_forall (fun _ ↦ trivial)).exists
 rw [← hg i]
 suffices ∃ f:Score (Cut (r.F.obj X)),
   (f.level=fun a ↦ r.cut X (fun j ↦ (g j).level a))∧f.law=(g i).law by
  obtain ⟨f,level,law⟩:=this
  refine ⟨f,congrFun level,law, ?_⟩
  intro a
  rw [level]
  exact r.clear X _ (.of_forall fun j ↦ hc j a)
 apply copyScore
 · intro a b h; exact r.cut_le X (.of_forall fun j ↦ (g j).antitone h)
 · intro a
   apply tendsto_nhds_unique (r.tendsto_size X _)
   apply tendsto_const_nhds.congr
   intro j
   rw [← Score.law_Ici, ← Score.law_Ici,hg,hg]
 · rw [← r.cut_top X]
   apply tendsto_nhds_unique (r.tendsto_size X _)
   apply tendsto_const_nhds.congr
   intro j
   rw [← Score.law_univ (g i), ← Score.law_univ (g j),hg,hg]
private lemma tracks_zero:Tracks r X 0 (fun _ ↦ 0):=by
 intro a
 by_cases h:a≤0 <;> simp only [Score.level_zero,h, ↓reduceIte,r.cut_top,r.cut_bot]
variable {r X}
variable {f:Score (Cut (r.F.obj X))} {f' : ∀ i,Score (Cut (X.rep i))}
private lemma add {g k:Score (Cut (r.F.obj X))} {g' k' : ∀ i,Score (Cut (X.rep i))}
  (hf:Tracks r X f f') (hg:Tracks r X g g') (hk:Tracks r X k k')
  (h : ∀ i,f' i+g' i=k' i):f+g=k:=by
 rw [Score.add_eq_iff']
 intro a b
 rw [hf,hg,hk, ← r.cut_inf, ← r.cut_sup]
 have eq i:=Score.add_eq_iff'.mp (h i) a b
 exact ⟨r.cut_le X (.of_forall fun i ↦ (eq i).1),r.cut_le X (.of_forall fun i ↦ (eq i).2)⟩
variable {Y:Fam A u} {g:Score (Cut (r.F.obj Y))} {g' : ∀ i,Score (Cut (Y.rep i))}
private lemma slide (e : ∀ i,X.rep i ≅ Y.rep i) (hf:Tracks r X f f'):
  Tracks r Y ((BSD.P2.Score.slideIso (r.F.mapIso (Fam.iso X Y e)) f)) (fun i ↦ (BSD.P2.Score.slideIso (e i) (f' i))):=by
 intro a
 rw [Score.level_slideIso,Functor.mapIso_hom,hf, ← r.cut_pushCut]
 rfl
private lemma move (e : ∀ i,X.rep i ≅ Y.rep i) (hf:Tracks r X f f') (hg:Tracks r Y g g')
  (h : ∀ i,(BSD.P2.Score.slideIso (e i) (f' i))=g' i):
  (BSD.P2.Score.slideIso (r.F.mapIso (Fam.iso X Y e)) f)=g:=by
 refine Score.ext fun a ↦ ?_
 rw [slide e hf,hg]
 simp only [h]
private lemma left (Y:Fam A u) (hf:Tracks r X f f'):
  Tracks r (X ⊗ Y) ((BSD.P2.Score.slideIso (μIso r.F X Y) (f.leftCy (r.F.obj Y))))
   (fun i ↦ (f' i).leftCy (Y.rep i)):=by
 intro a
 rw [Score.level_slideIso,μIso_hom,Score.level_leftCy,hf, ← r.cut_top Y,r.cut_tensor]
 rfl
private lemma right (X:Fam A u) (hg:Tracks r Y g g'):
  Tracks r (X ⊗ Y) ((BSD.P2.Score.slideIso (μIso r.F X Y) (g.rightCy (r.F.obj X))))
   (fun i ↦ (g' i).rightCy (X.rep i)):=by
 intro a
 rw [Score.level_slideIso,μIso_hom,Score.level_rightCy,hg, ← r.cut_top X,r.cut_tensor]
 rfl
private lemma pair {Z:Fam A u} {k:Score (Cut (r.F.obj Z))} {k' : ∀ i,Score (Cut (Z.rep i))}
  (e : ∀ i,X.rep i ⊗ Y.rep i ≅ Z.rep i)
  (hf:Tracks r X f f') (hg:Tracks r Y g g') (hk:Tracks r Z k k')
  (h : ∀ i,(BSD.P2.Score.slideIso (e i) (((BSD.P2.Score.boxtimes (f' i) (g' i)))))=k' i):
  (BSD.P2.Score.slideIso ((μIso r.F X Y ≪≫ r.F.mapIso (Fam.iso (X ⊗ Y) Z e))) (((BSD.P2.Score.boxtimes f g))))=k:=by
 rewrite [Score.slideIso_trans,Score.boxtimes,Score.slideIso_add,Score.slideIso_add]
 refine add (slide (X:=X ⊗ Y) (Y:=Z) e (left Y hf))
  (slide (X:=X ⊗ Y) (Y:=Z) e (right X hg)) hk fun i ↦ ?_
 rw [← Score.slideIso_add]
 exact h i
end
section
variable {C D:Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
 [BraidedCategory C] [BraidedCategory D] (F:C ⥤ D) [F.Braided]
variable {X Y Z U V W:C}
private def joinIso (p:X ⊗ Y ≅ Z):=μIso F X Y ≪≫ F.mapIso p
private lemma natural {p:X ⊗ Y ≅ Z} {q:U ⊗ V ≅ W}
  {a:X ≅ U} {b:Y ≅ V} {c:Z ≅ W}
  (h:p.hom ≫ c.hom=(a.hom ⊗ₘ b.hom) ≫ q.hom):
  joinIso F p ≪≫ F.mapIso c=(F.mapIso a ⊗ᵢ F.mapIso b) ≪≫ joinIso F q:=by
 apply Iso.ext
 simp only [Iso.trans_hom,joinIso,μIso_hom,Functor.mapIso_hom,tensorIso_hom,Category.assoc]
 rw [μ_natural_assoc, ← F.map_comp,h,F.map_comp]
private lemma comm {p:X ⊗ Y ≅ Z} {q:Y ⊗ X ≅ W} {c:Z ≅ W}
  (h:p.hom ≫ c.hom=(β_ X Y).hom ≫ q.hom):
  joinIso F p ≪≫ F.mapIso c=β_ _ _ ≪≫ joinIso F q:=by
 apply Iso.ext
 simp only [Iso.trans_hom,joinIso,μIso_hom,Functor.mapIso_hom,Category.assoc]
 rw [← F.map_comp,h,F.map_comp,Functor.LaxBraided.braided_assoc]
private lemma assoc {W':C} {p:X ⊗ Y ≅ U} {q:U ⊗ Z ≅ W} {p':Y ⊗ Z ≅ V}
  {q':X ⊗ V ≅ W'} {c:W ≅ W'}
  (h:p.hom ▷ Z ≫ q.hom ≫ c.hom=(α_ _ _ _).hom ≫ X ◁ p'.hom ≫ q'.hom):
  joinIso F p ▷ᵢ F.obj Z ≪≫ joinIso F q ≪≫ F.mapIso c =
   α_ _ _ _ ≪≫ F.obj X ◁ᵢ joinIso F p' ≪≫ joinIso F q':=by
 apply Iso.ext
 simp only [Iso.trans_hom,joinIso,μIso_hom,Functor.mapIso_hom,whiskerLeftIso_hom,
  whiskerRightIso_hom,comp_whiskerRight,whiskerLeft_comp,Category.assoc]
 rw [μ_natural_left_assoc,μ_natural_right_assoc, ← F.map_comp, ← F.map_comp,
  h,F.map_comp,F.map_comp,associativity_assoc]
private lemma lunit {u:𝟙_ C ≅ U} {p:U ⊗ X ≅ W} {c:W ≅ X}
  (h:u.hom ▷ X ≫ p.hom ≫ c.hom=(λ_ X).hom):
  (εIso F ≪≫ F.mapIso u) ▷ᵢ F.obj X ≪≫ joinIso F p ≪≫ F.mapIso c=λ_ _:=by
 apply Iso.ext
 simp only [Iso.trans_hom,joinIso,μIso_hom,εIso_hom,Functor.mapIso_hom,
  whiskerRightIso_hom,comp_whiskerRight,Category.assoc]
 rw [μ_natural_left_assoc, ← F.map_comp, ← F.map_comp,h, ← left_unitality]
private lemma runit {u:𝟙_ C ≅ U} {p:X ⊗ U ≅ W} {c:W ≅ X}
  (h:X ◁ u.hom ≫ p.hom ≫ c.hom=(ρ_ X).hom):
  F.obj X ◁ᵢ (εIso F ≪≫ F.mapIso u) ≪≫ joinIso F p ≪≫ F.mapIso c=ρ_ _:=by
 apply Iso.ext
 simp only [Iso.trans_hom,joinIso,μIso_hom,εIso_hom,Functor.mapIso_hom,
  whiskerLeftIso_hom,whiskerLeft_comp,Category.assoc]
 rw [μ_natural_right_assoc, ← F.map_comp, ← F.map_comp,h, ← right_unitality]
end
open CurveBSD.BSD.Obs
variable (D : ∀ i,BitDeck (A i))
variable (u) in
private abbrev row (α:Type) [FinAlphabet α]:Fam A u:=
 Fam.ofNeutral (fun i ↦ (D i).obj α) ⟨1, .of_forall fun i ↦ ((D i).mass_obj α).le⟩
private lemma clearRow (α:Type) [FinAlphabet α]:Neutral (r.F.obj (row u D α)):=
 r.neutral _ (.of_forall fun i ↦ (D i).neutral α)
private abbrev rack:BitRack r.arith where
 obj α:=r.F.obj (row u D α)
 mass_obj α:=tendsto_nhds_unique (r.tendsto_mass _) (tendsto_const_nhds.congr
  (fun i ↦ ((D i).mass_obj α).symm))
 neutral α:=clearRow r D α
 move e:=r.F.mapIso (Fam.iso _ _ (fun i ↦ (D i).move e))
 unit:=εIso r.F ≪≫ r.F.mapIso (Fam.iso _ _ (fun i ↦ (D i).unit))
 pair α β:=joinIso r.F (Fam.iso _ _ (fun i ↦ (D i).pair α β))
 move_refl α _:=by
  rewrite [← r.F.mapIso_refl]
  refine congrArg _ (Iso.ext (Fam.hom_ext fun i ↦ ?_))
  exact congrArg Iso.hom ((D i).move_refl α)
 move_trans e d:=by
  rewrite [← r.F.mapIso_trans]
  refine congrArg _ (Iso.ext (Fam.hom_ext fun i ↦ ?_))
  exact congrArg Iso.hom ((D i).move_trans e d)
 pair_nat e d:=natural _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_nat e d))
 pair_assoc α β γ:=assoc _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_assoc α β γ))
 pair_comm α β:=DeckLim.comm _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_comm α β))
 pair_left α:=lunit _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_left α))
 pair_right α:=runit _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_right α))
noncomputable local instance projection2567L232p1:BsdAux.TypeOf (@clearRow) := @clearRow
include D in
private lemma result:Nonempty (BitDeck r.arith):=by
 choose read rt rl rh using fun α [FinAlphabet α] (o:CurveBSD.BSD.Obs α) ↦
  exists_tracks r (row u D α) (fun i ↦ (D i).read o)
   (fun i ↦ (D i).read_law o) (fun i ↦ (D i).read_hyaline o)
 choose minus mt ml mh using fun α [FinAlphabet α] ↦
  exists_tracks r (row u D α) (fun i ↦ (D i).minus α)
   (fun i ↦ (D i).minus_law α) (fun i ↦ (D i).minus_hyaline α)
 exact ⟨{
  toBitRack:=rack r D
  read o:=read _ o
  read_law o:=rl _ o
  read_hyaline o:=rh _ o
  minus:=minus
  minus_law:=ml
  minus_hyaline:=mh
  move_read e o:=move _ (rt _ o) (rt _ _) (fun i ↦ (D i).move_read e o)
  move_minus e:=move _ (mt _) (mt _) (fun i ↦ (D i).move_minus e)
  pair_read o p:=pair _ (rt _ o) (rt _ p) (rt _ _) (fun i ↦ (D i).pair_read o p)
  pair_minus α β:=pair _ (mt _) (mt _) (mt _) (fun i ↦ (D i).pair_minus α β)
  full_add_minus α:=add (rt α _) (mt α) (tracks_zero _ _) (fun i ↦ (D i).full_add_minus α)
 }⟩
end DeckLim
lemma Receipt.nonempty_bitDeck (h : ∀ i,Nonempty (BitDeck (A i))):
  Nonempty (BitDeck r.arith):=
 DeckLim.result r (fun i ↦ (h i).some)
end CurveBSD.BSD.H.Bundles.ALimit
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
section Shifts
variable {A:Arith.{u}} {F:Level} {d:Pole → Depth A}
def Data.ray (h:Data d F) {p} (hp:Effective F p) (hw:0<p.width):P2.H.Shift A where
 weight:=p.width
 weight_pos:=hw
 toFun s:=d (max s 0•p)
 map_add' _ _ hs ht:=by
  rw [max_eq_left (add_nonneg hs ht),max_eq_left hs,max_eq_left ht,add_smul]
  exact h.add (hp.smul hs) (hp.smul ht)
 of_nonpos' _ hs:=by rw [max_eq_right hs,zero_smul,h.zero]
 cost_apply' _:=by rw [h.cost (hp.smul (le_max_right _ _)),Pole.width_smul,mul_comm]
lemma Data.ray_apply (h:Data d F) {p} (hp:Effective F p) (hw:0<p.width)
  {s : ℝ} (hs : 0 ≤ s) :
  h.ray hp hw s=d (s•p):=by
 change d (max s 0•_)=_
 rw [max_eq_left hs]
lemma Effective.base (F:Level) (v:Place ℚ):Effective F (Pole.atBase v):=
 ⟨⟨Pole.isPin_atBase v,Pole.atLevel_atBase _ _⟩,Pole.atBase_nonneg _⟩
lemma eventually_effective {p:Pole} (a:0≤p) (b:p.IsPin):
  ∀ᶠ F in atTop,Effective F p:=
 p.eventually_atLevel.mono fun _ i => ⟨⟨b,i⟩,a⟩
section
abbrev shifts (d:Pole → Depth A) (h : ∀ F,Data d F):Shifts A where
 depthFn:=d
 depth_zero':=(h (Classical.ofNonempty (α:=Level))).zero
 depth_cost' a b:=
  let ⟨F,c⟩:=(eventually_effective a b).exists
  (h F).cost c
 depth_add' a b c e:=
  let ⟨F,x,y⟩:=((eventually_effective a b).and (eventually_effective c e)).exists
  (h F).add x y
 depth_inf' a b c e:=
  let ⟨F,x,y⟩:=((eventually_effective a b).and (eventually_effective c e)).exists
  ((h F).lattice x y).1
 depth_sup' a b c e:=
  let ⟨F,x,y⟩:=((eventually_effective a b).and (eventually_effective c e)).exists
  ((h F).lattice x y).2
 shiftAtFn F v:=(h F).ray (.place F v) (by simp [Level.mass_pos])
 weight_shiftAt' _ _:=by simp [Data.ray]
 depth_place' _ _ {_} hs:=by rw [Data.ray_apply _ _ _ hs]
 shiftBaseFn v:=(h (Classical.ofNonempty (α:=Level))).ray (.base _ v) (by simp)
 weight_shiftBase' _:=by simp [Data.ray]
 depth_base' _ {_} hs:=by rw [Data.ray_apply _ _ _ hs]
end
lemma world (d:Pole → Depth A) (h : ∀ F,Data d F):
  @World A (shifts d h):=fun F => (h F).action
end Shifts
end BSD.H.Mat
namespace BSD.H.Bundles.ALimit
open P2 P2.H Mat SharedCat Topology
universe v
variable {I:Type v} {A:I → Arith.{v}} {l:Ultrafilter I} {F:Level}
private lemma pick {B:Arith.{v}} (d:Pole → Depth B) (K:Level) (r:Rate):
  ∃ (X:B.C) (g:Box r → GenHom X X),Neutral X∧P2.H.mass X=1∧(Data d K →
   g 1=𝟙 _∧g 0=0 ∧
   (∀ M N,Allowed K M → Allowed K N → g (M+N)=g M+g N∧g (M*N)=g N ≫ g M) ∧
   (∀ M N,Allowed K M → (∀ᶠ n in atTop,M n=N n) → g M=g N) ∧
   (∀ M p q,Effective K p → Effective K q → Budget K (p-q) M →
    Carries (d p) (d q) (g M))):=by
 by_cases h:Data d K
 · obtain ⟨a⟩:=h.action r
   exact ⟨a.obj,a.act,a.neutral,a.rank,fun _ =>
    ⟨a.one,a.zero,fun _ _ u w => ⟨a.add u w,a.mul u w⟩,fun _ _ => a.congr,
     fun _ _ _ => a.carries⟩⟩
 · exact ⟨𝟙_ _,fun _ => 0,inferInstance,by simp,fun b => False.elim (h b)⟩
lemma Receipt.matData [CountablyIncomplete l] [∀ i,FrameCompat (A i)] (r:Receipt A l)
  (d : ∀ i,Pole → Depth (A i)) (h : ∀ᶠ i in l,Data (d i) F):
  Data (fun p => r.depth (fun i => d i p)) F:=by
 have t {p} (hp:Effective F p):
   Tendsto (fun i => (d i p).cost) l (𝓝 p.width):=
  tendsto_const_nhds.congr' (h.mono fun _ hi => (hi.cost hp).symm)
 have b {p} (hp:Effective F p):CostBound l (fun i => d i p) := .of_tendsto (t hp)
 refine {
  zero:=(r.depth_congr (e:=fun _ => 0) (h.mono fun _ hi => hi.zero)).trans r.depth_zero
  add hp hq:=Eq.trans (r.depth_congr ?_) (r.depth_add (b hp) (b hq))
  cost hp:=tendsto_nhds_unique (r.tendsto_cost (b hp)) (t hp)
  coprm hp hq v:=r.coprm (b hp) (b hq) (h.mono fun _ hi => hi.coprm hp hq v)
  action := ?_
 }
 · exact h.mono fun _ hi => hi.add hp hq
 intro k
 choose x g nx mx s using fun i => pick (d i) F k
 let X:Fam A l:=Fam.ofNeutral x ⟨1,.of_forall (fun i => (mx i).le)⟩
 refine ⟨{
  obj:=r.F.obj X
  neutral:=r.neutral X (.of_forall nx)
  rank:=tendsto_nhds_unique (r.tendsto_mass X)
   (tendsto_const_nhds.congr' (.of_forall fun i => (mx i).symm))
  act M:=r.arrow X X (fun i => g i M)
  one:=Eq.trans (r.arrow_congr X X ?_) (r.arrow_id X)
  zero:=Eq.trans (r.arrow_congr X X ?_) (r.arrow_zero X X)
  add u w:=Eq.trans (r.arrow_congr X X ?_) (r.arrow_add ..)
  mul u w:=Eq.trans (r.arrow_congr X X ?_) (r.arrow_comp ..).symm
  congr u w:=r.arrow_congr X X (h.mono fun i hi => (s i hi).2.2.2.1 _ _ u w)
  carries hp hq v:=r.carries X X (b hp) (b hq) _
   (h.mono fun i hi => (s i hi).2.2.2.2 _ _ _ hp hq v)
 }⟩
 · exact h.mono fun i hi => (s i hi).1
 · exact h.mono fun i hi => (s i hi).2.1
 · exact h.mono fun i hi => ((s i hi).2.2.1 _ _ u w).1
 · exact h.mono fun i hi => ((s i hi).2.2.1 _ _ u w).2
end BSD.H.Bundles.ALimit
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp.Boost
open CurveBSD.BSD.P2.H hiding Cut
open SharedCat
open BSD.H.Bundles ALimit
universe v
abbrev Idx:=ULift.{v} ℕ
def uf:Ultrafilter Idx:=(hyperfilter ℕ).map ULift.up
lemma tendsto_uf {α} {f:Idx → α} {l:Filter α}:
  Tendsto f uf l ↔ Tendsto (fun n => f (.up n)) ultra l:=tendsto_map'_iff
instance:CountablyIncomplete uf:=
 ⟨ULift.down,tendsto_uf.mpr (tendsto_id.mono_right ultra_le)⟩
abbrev Batch (A:Arith.{v}):=Fam (fun _ => A) uf
abbrev Stock (A:Arith.{v}) [FrameCompat A]:=Receipt (fun _ => A) uf
variable {A:Arith.{v}}
abbrev fixed (X:A.C) [Bundle X]:Batch A where
 rep _:=X
 bundle _:=inferInstance
 bound:=⟨P2.H.mass X, .of_forall fun _ => le_rfl⟩
 h0 _ h:=((lim_H0 X).eventually (gt_mem_nhds h)).exists.imp
  fun _ ha => .of_forall fun _ => ha
 h1 _ h:=((lim_H1 X).eventually (gt_mem_nhds h)).exists.imp
  fun _ ha => .of_forall fun _ => ha
variable [FrameCompat A] {r:Stock A}
structure Cooler (r:Stock A) where
 cold:Batch A
 cool:Neutral (r.F.obj cold)
 unit:P2.H.mass (r.F.obj cold)=1
namespace Cooler
variable (K:Cooler r)
abbrev fam (X:A.C) [Bundle X]:Batch A:=fixed X ⊗ K.cold
abbrev out (X:A.C) [Bundle X]:r.arith.C:=r.F.obj (K.fam X)
def iso (X:A.C) [Bundle X]:(r.F.obj K.cold) ⊗ r.F.obj (fixed X) ≅ K.out X:=
 (β_ _ _) ≪≫ Functor.Monoidal.μIso r.F (fixed X) K.cold
lemma degree (X:A.C) [Bundle X]:deg (K.out X)=deg X:=by
 have:=K.cool
 rw [← deg_iso (K.iso X),deg_tensor,K.unit,K.cool.deg_zero,zero_mul,one_mul,add_zero]
 exact tendsto_nhds_unique (r.tendsto_deg (fixed X)) tendsto_const_nhds
lemma calls (X:A.C) [Bundle X]:H0 (K.out X)=H0 X:=by
 have:=K.cool
 have:=FrameCompat.tensorSlope r.arith
 ext b
 rw [← H0_iso (K.iso X),(semistable_zero _).H0_tensor (r.F.obj (fixed X)),
  K.unit,one_mul,zero_add]
 exact tendsto_nhds_unique (r.tendsto_H0 (fixed X) b) tendsto_const_nhds
instance (X:A.C) [Neutral X]:Neutral (K.out X):=by
 have:=K.cool
 have:=r.neutral (fixed X) (.of_forall fun _ => inferInstanceAs (Neutral X))
 exact Neutral.of_iso (K.iso X).symm (neutral_iff.mpr (r.arith.tensor_neutral _ _ (neutral_iff.mp K.cool) (neutral_iff.mp this)))
section
variable {X Y Z:A.C} [Bundle X] [Bundle Y] [Bundle Z]
def mf (f:X ⟶ Y):K.fam X ⟶ K.fam Y:=⟨fun i => f ▷ K.cold.rep i⟩
def map (f:X ⟶ Y):K.out X ⟶ K.out Y:=r.F.map (K.mf f)
lemma comp (f:X ⟶ Y) (g:Y ⟶ Z):K.map (f ≫ g)=K.map f ≫ K.map g:=
 (congrArg _ (Fam.hom_ext fun _ => comp_whiskerRight ..)).trans (r.F.map_comp ..)
lemma ses {f:X ⟶ Y} {g:Y ⟶ Z} (h:IsSES f g):IsSES (K.map f) (K.map g):=
 r.isSES_map _ _ (.of_forall fun i => h.map (tensorRight (K.cold.rep i)))
instance (f:X ⟶ Y) [Mono f]:Mono (K.map f):=
 r.mono_map _ (.of_forall fun i => inferInstanceAs (Mono (f ▷ K.cold.rep i)))
def cut (x:H.Cut X):H.Cut (K.out X):=
 r.cut (K.fam X) (fun _ => (BSD.P2.H.tensorCut x ⊤))
lemma top:K.cut (⊤:H.Cut X)=⊤:=
 (r.cut_congr _ (.of_forall fun i => tensorCut_top_top X (K.cold.rep i))).trans (r.cut_top _)
lemma bot:K.cut (⊥:H.Cut X)=⊥:=
 (r.cut_congr _ (.of_forall fun _ => bot_tensorCut X _)).trans (r.cut_bot _)
lemma push (f:X ⟶ Y) (x:H.Cut X):
  K.cut (pushCut f x)=pushCut (K.map f) (K.cut x):=
 (r.cut_congr _ (.of_forall fun _ => (pushCut_whiskerRight f x ⊤).symm)).trans
  (r.cut_pushCut _ _)
lemma dr (x y:H.Cut X):dirDist (K.cut x) (K.cut y)=dirDist x y:=by
 refine tendsto_nhds_unique (r.tendsto_dirDist _ _ _) ?_
 have h:=(r.tendsto_mass K.cold).const_mul (dirDist x y)
 rw [K.unit,mul_one] at h
 exact h.congr fun i => by
  simpa only [size_top] using!
   (dirDist_tensorCut_right x y (⊤:H.Cut (K.cold.rep i))).symm
variable {x y:H.Cut X}
lemma rep (hx:Rational x):
  K.cut x=liftCut (imageSubobject (K.map (sat x).arrow)):=by
 rw [liftCut_image,← Subobject.push_top]
 change _=pushCut _ _
 rw [← K.top, ← K.push,pushCut,Subobject.push_top,← liftCut_image,
  imageSubobject_mono,Subobject.mk_arrow,hx.liftCut_sat]
lemma rational (hx:Rational x):Rational (K.cut x):=by
 rw [K.rep hx]
 exact rational_liftCut _
instance:Bundle (K.out X):=inferInstanceAs (Bundle (r.F.obj (K.fam X)))
lemma saturate (hx:Rational x):sat (K.cut x)=Subobject.mk (K.map (sat x).arrow):=by
 rw [K.rep hx,← imageSubobject_mono]
 have h:=K.ses (IsSES.cokernel (sat x).arrow)
 rw [imker.mp h.toExactPair]
 exact (saturated_kernel _).sat_liftCut
lemma cutDeg_eq (hx:Rational x):cutDeg (K.cut x)=cutDeg x:=by
 rw [← subdeg_sat,K.saturate hx,subdeg_mk,K.degree]
 exact subdeg_sat _
end
abbrev room (U:Glass A):Glass r.arith:=⟨K.out U.obj⟩
def view (U:Glass A):Lens U (K.room U) where
 app x:=du _ (K.cut (pr x))
 dr x y:=by rw [dirDist_pr,dirDist_pr x]; exact K.dr (pr y) (pr x)
 top:=K.bot
private lemma graded {C:Type*} [Category* C] [Abelian C]
  {W X Y Z:C} {s t:Subobject W} {i:X ⟶ W} {j:Y ⟶ W}
  [Mono i] [Mono j] (si:s=Subobject.mk i) (tj:t=Subobject.mk j)
  (st:s≤t) {f:X ⟶ Y} {g:Y ⟶ Z}
  (h:IsSES f g) (eq:f ≫ j=i):Nonempty (Z ≅ s.grade t):=by
 let a:=Subobject.isoOfMkEqMk i s.arrow (by rw [Subobject.mk_arrow,si])
 let b:=Subobject.isoOfMkEqMk j t.arrow (by rw [Subobject.mk_arrow,tj])
 have h':IsSES (Subobject.ofLE s t st) (s.gradeπ t):=
  (Subobject.gradeSC_shortExact st).ses
 exact ⟨(h.isCokernel.coconePointUniqueUpToIso (cokernelIsCokernel _)) ≪≫
  cokernel.mapIso _ _ a b (by rw [← cancel_mono t.arrow]; simp [a,b,eq]) ≪≫
  (cokernelIsCokernel _).coconePointUniqueUpToIso h'.isCokernel⟩
lemma pure (U:Glass A):(K.view U).Pure where
 rat h:=K.rational h.primal
 pay h:=congrArg _ (K.cutDeg_eq h.primal)
 grade {x y} h:=by
  have h':Band (K.view U x) (K.view U y):=
   ⟨K.rational h.lo.primal,K.rational h.hi.primal,(K.view U).mono h.le⟩
  have le:=h.hi.primal.sat_mono h.lo.primal h.le
  have ses:IsSES (Subobject.ofLE _ _ le) ((sat (pr y)).gradeπ (sat (pr x))):=
   (Subobject.gradeSC_shortExact le).ses
  have:=h.bundle
  obtain ⟨e⟩:Nonempty (K.out (layer x y) ≅ layer (K.view U x) (K.view U y)):=
   graded (K.saturate h.hi.primal) (K.saturate h.lo.primal)
    (h'.hi.primal.sat_mono h'.lo.primal h'.le)
    (K.ses ses) (by rw [← K.comp,Subobject.ofLE_arrow])
  rw [← h.calls, ← h'.calls, ← K.calls]
  exact funext (H0_iso e.symm)
def amp (U:Glass A):Amp U r.arith:=
 ⟨K.room U,K.view U,K.top,K.pure U⟩
end Cooler
end BSD.P2.Edges.Opp.Boost
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
namespace BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
open Cell
structure StableSeries (X:A.C) where
 E:ℕ → Env A
 x:Series X E
 stable:Stable x
instance:Preorder (StableSeries X) where
 le p q:=Almost p.x q.x
 le_refl p:=p.stable.self
 le_trans _ _ _:=Almost.trans
end Realm
open Realm
variable {A:Arith.{u}} {X Y:A.C}
def Realm (X:A.C):Type u:=Antisymmetrization (StableSeries X) (· ≤ ·)
namespace Realm
instance:PartialOrder (Realm X):=
 inferInstanceAs (PartialOrder (Antisymmetrization ..))
open Cell
variable {E F G:ℕ → Env A} {x x':Series X E} {y:Series X F} {z:Series X G}
variable {a b:Realm X}
def Stable.cls (h:Stable x):Realm X:=
 toAntisymmetrization (α:=StableSeries X) (· ≤ ·) ⟨E,x,h⟩
def Rep (a:Realm X) (x:Series X E) := ∃ h:Stable x,h.cls=a
lemma Stable.rep (h:Stable x):Rep h.cls x:=⟨h,rfl⟩
lemma exists_rep (a:Realm X) : ∃ E x, @Rep _ _ E a x:=by
 induction a using Quotient.inductionOn with
 | _ s => exact ⟨s.E,s.x,s.stable.rep⟩
namespace Rep
lemma unique (hx:Rep a x) (hx':Rep b x):a=b:=by
 rcases hx with ⟨_,rfl⟩
 rcases hx' with ⟨_,rfl⟩
 rfl
lemma stable (hx:Rep a x):Stable x:=hx.choose
lemma self (hx:Rep a x):Almost x x:=hx.stable.self
lemma le_iff (hx:Rep a x) (hy:Rep b y):a≤b ↔ Almost x y:=by
 rcases hx with ⟨_,rfl⟩
 rcases hy with ⟨_,rfl⟩
 rfl
lemma le_iff_internal (hx:Rep a x) (hx':Rep b x'):
  a≤b ↔ ∀ ε>0, ∀ᶠ i in atTop,ILE (x i) (x' i) ε:=
 (hx.le_iff hx').trans (almost_internal hx'.self)
lemma le (hx:Rep a x) (hx':Rep b x') (h : ∀ i,x i≤x' i):a≤b:=
 (hx.le_iff_internal hx').mpr fun _ he => Eventually.of_forall fun i =>
  (ILE.of_le (h i)).weaken he.le
lemma transfer (hx:Rep a x) (h:Almost x y) (k:Almost y x):Rep a y:=
 let sy:=hx.stable.transfer h k
 ⟨sy,le_antisymm ((sy.rep.le_iff hx).mpr k) ((hx.le_iff sy.rep).mpr h)⟩
lemma subseq (hx:Rep a x) {u:ℕ → ℕ} (hu:Tendsto u atTop atTop):
  Rep a (fun i => x (u i)):=
 hx.transfer (hx.stable tendsto_id hu) (hx.stable hu tendsto_id)
lemma congr (hx:Rep a x) (h : ∀ i,x i=x' i):Rep a x':=(funext h:x=x') ▸ hx
lemma turn (hx:Rep a x) (f : ∀ i,Rewire (E i) (F i)):
  Rep a (fun i => turn (x i) (f i)):=by
 apply hx.transfer
 · simpa only [Almost,xle_turn_right] using hx.self
 · simpa only [Almost,xle_turn_left] using hx.self
lemma upL (hx:Rep a x) (F:ℕ → Env A):Rep a (fun i => upL (x i) (F i)):=by
 apply hx.transfer
 · simpa only [Almost,xle_upL_right] using hx.self
 · simpa only [Almost,xle_upL_left] using hx.self
lemma upR (hy:Rep b y) (E:ℕ → Env A):Rep b (fun i => upR (E i) (y i)):=
 (hy.upL E).turn _
end Rep
lemma rep_upR (E:ℕ → Env A):Rep b (fun i => upR (E i) (y i)) ↔ Rep b y:=by
 refine ⟨fun h => h.transfer ?_ ?_,(·.upR E)⟩
 · simpa only [Almost,xle_upR_right] using h.self
 · simpa only [Almost,xle_upR_left] using h.self
lemma pair_rep (a b:Realm X):
  ∃ E, ∃ x y:Series X E,Rep a x∧Rep b y:=by
 obtain ⟨E,x,hx⟩:=a.exists_rep
 obtain ⟨F,y,hy⟩:=b.exists_rep
 exact ⟨_,_,_,hx.upL F,hy.upR E⟩
private lemma exists_sup_rep (hx:Rep a x) (hx':Rep b x'):
  ∃ c,IsLUB {a,b} c∧Rep c (fun i => x i⊔x' i):=by
 have h:Stable (fun i => x i⊔x' i):=
  fun _ _ hu hv => (hx.stable hu hv).sup (hx'.stable hu hv)
 refine ⟨_, ?_,h.rep⟩
 rw [IsLUB,upperBounds_insert,upperBounds_singleton]
 refine ⟨⟨hx.le h.rep (fun _ => le_sup_left),hx'.le h.rep (fun _ => le_sup_right)⟩, ?_⟩
 rintro d ⟨ha,hb⟩
 obtain ⟨_,y,hy⟩:=d.exists_rep
 apply (h.rep.le_iff hy).mpr
 simpa only [sup_idem] using ((hx.le_iff hy).mp ha).sup ((hx'.le_iff hy).mp hb)
private lemma exists_inf_rep (hx:Rep a x) (hx':Rep b x'):
  ∃ c,IsGLB {a,b} c∧Rep c (fun i => x i⊓x' i):=by
 have h:Stable (fun i => x i⊓x' i):=
  fun _ _ hu hv => (hx.stable hu hv).inf (hx'.stable hu hv)
 refine ⟨_, ?_,h.rep⟩
 rw [IsGLB,lowerBounds_insert,lowerBounds_singleton]
 refine ⟨⟨h.rep.le hx (fun _ => inf_le_left),h.rep.le hx' (fun _ => inf_le_right)⟩, ?_⟩
 rintro d ⟨ha,hb⟩
 obtain ⟨_,y,hy⟩:=d.exists_rep
 apply (hy.le_iff h.rep).mpr
 simpa only [inf_idem] using ((hy.le_iff hx).mp ha).inf ((hy.le_iff hx').mp hb)
lemma has_sup (a b:Realm X) : ∃ c,IsLUB {a,b} c:=by
 obtain ⟨_,_,_,hx,hx'⟩:=pair_rep a b
 exact (exists_sup_rep hx hx').imp fun _ => And.left
lemma has_inf (a b:Realm X) : ∃ c,IsGLB {a,b} c:=by
 obtain ⟨_,_,_,hx,hx'⟩:=pair_rep a b
 exact (exists_inf_rep hx hx').imp fun _ => And.left
instance:Lattice (Realm X):=Lattice.ofIsLUBofIsGLB _ _
 (fun a b => (has_sup a b).choose_spec) (fun a b => (has_inf a b).choose_spec)
lemma Rep.sup (hx:Rep a x) (hx':Rep b x'):Rep (a⊔b) (fun i => x i⊔x' i):=by
 obtain ⟨_,hc,hr⟩:=exists_sup_rep hx hx'
 rwa [← hc.unique isLUB_pair]
lemma Rep.inf (hx:Rep a x) (hx':Rep b x'):Rep (a⊓b) (fun i => x i⊓x' i):=by
 obtain ⟨_,hc,hr⟩:=exists_inf_rep hx hx'
 rwa [← hc.unique isGLB_pair]
lemma nested_rep (h:a≤b):
  ∃ E, ∃ x y:Series X E,Rep a x∧Rep b y ∧ ∀ i,x i≤y i:=by
 obtain ⟨E,x,y,hx,hy⟩:=pair_rep a b
 exact ⟨E,_,_,inf_eq_left.mpr h ▸ hx.inf hy,hy,fun _ => inf_le_right⟩
instance:IsModularLattice (Realm X):=by
 refine ⟨fun {a} b {c} h => ?_⟩
 obtain ⟨E,x,z,hx,hz,hle⟩:=nested_rep h
 obtain ⟨F,y,hy⟩:=b.exists_rep
 have f:=hx.upL F
 have g:=hy.upR E
 have k:=hz.upL F
 apply ((f.sup g).inf k).le (f.sup (g.inf k))
 intro i
 apply (sup_inf_assoc_of_le _ _).le
 rw [← sup_eq_right, ← upL_sup,sup_eq_right.mpr (hle _)]
lemma stable_base (p:Subobject X) (E:ℕ → Env A):
  Stable (fun i => base p (E i)):=
 fun _ _ _ _ => (almost_base ..).mpr le_rfl
def orig (p:Subobject X):Realm X:=(stable_base p (fun _ => Env.unit A)).cls
lemma rep_orig (p:Subobject X) (E:ℕ → Env A):
  Rep (orig p) (fun i => base p (E i)):=
 (stable_base p _).rep.transfer ((almost_base ..).mpr le_rfl) ((almost_base ..).mpr le_rfl)
@[simp] theorem orig_le {p q:Subobject X}:orig p≤orig q ↔ p≤q:=
 ((stable_base p _).rep.le_iff (stable_base q _).rep).trans (almost_base ..)
lemma orig_mono:Monotone (orig (X:=X)):=fun _ _ h => orig_le.mpr h
@[simp] theorem orig_sup (p q:Subobject X):orig (p⊔q)=orig p⊔orig q:=
 Rep.unique ((rep_orig _ (fun _ => Env.unit A)).congr (fun _ => base_sup ..))
  ((rep_orig p _).sup (rep_orig q _))
@[simp] theorem orig_inf (p q:Subobject X):orig (p⊓q)=orig p⊓orig q:=
 Rep.unique ((rep_orig _ (fun _ => Env.unit A)).congr (fun _ => base_inf ..))
  ((rep_orig p _).inf (rep_orig q _))
instance:BoundedOrder (Realm X) where
 top:=orig ⊤
 bot:=orig ⊥
 le_top a:=by
  obtain ⟨E,x,hx⟩:=a.exists_rep
  exact hx.le (rep_orig _ E) (fun _ => (base_top ..).ge.trans' le_top)
 bot_le a:=by
  obtain ⟨E,x,hx⟩:=a.exists_rep
  exact (rep_orig _ E).le hx (fun _ => (base_bot ..).le.trans bot_le)
@[simp] theorem orig_top:orig (⊤:Subobject X)=⊤:=rfl
@[simp] theorem orig_bot:orig (⊥:Subobject X)=⊥:=rfl
end Realm
end BSD.P2.Wild
namespace BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
open Cell
variable {E F:ℕ → Env A} {x x':Series X E} {y:Series X F}
variable {a b c:Realm X} {r s:ℝ}
lemma exists_wt (a:Realm X) : ∃ r, ∀ {E} {x:Series X E},Rep a x →
  ∀ᶠ i in atTop,μ (x i)=r:=by
 obtain ⟨F,y,hy⟩:=a.exists_rep
 obtain ⟨n,hn⟩:=stable_iff.mp hy.stable 1 one_pos
 refine ⟨μ (y n),fun {E} {x} hx => ?_⟩
 filter_upwards [eventually_ge_atTop n,(hx.le_iff hy).mp le_rfl 1 one_pos,
  (hy.le_iff hx).mp le_rfl 1 one_pos] with i hi hxy hyx
 exact le_antisymm (hxy.trans (hn i hi n le_rfl)).μ_le ((hn n le_rfl i hi).trans hyx).μ_le
lemma XLE.dist_le {E F:Env A} {x:Cell X E} {y:Cell X F}
  (h:XLE x y r) (k:XLE y x r):dist (δ x) (δ y)≤r:=by
 have e:=le_antisymm h.μ_le k.μ_le
 rw [Real.dist_eq,abs_sub_le_iff]
 exact ⟨h.δ_le e,k.δ_le e.symm⟩
lemma Stable.δ_cauchy (hx:Stable x):CauchySeq (fun i => δ (x i)):=by
 rw [Metric.cauchySeq_iff]
 intro ε he
 obtain ⟨n,hn⟩:=stable_iff.mp hx _ (half_pos he)
 exact ⟨n,fun i hi j hj => ((hn i hi j hj).dist_le (hn j hj i hi)).trans_lt (half_lt_self he)⟩
lemma exists_valn (a:Realm X) : ∃ r, ∀ {E} {x:Series X E},Rep a x →
  Tendsto (fun i => δ (x i)) atTop (𝓝 r):=by
 obtain ⟨F,y,hy⟩:=a.exists_rep
 obtain ⟨r,hr⟩:=cauchySeq_tendsto_of_complete hy.stable.δ_cauchy
 refine ⟨r,fun {E} {x} hx => Metric.tendsto_nhds.mpr (fun ε he => ?_)⟩
 filter_upwards [(hx.le_iff hy).mp le_rfl _ (half_pos he),
  (hy.le_iff hx).mp le_rfl _ (half_pos he),Metric.tendsto_nhds.mp hr _ (half_pos he)]
  with i hxy hyx hir
 exact (dist_triangle _ _ _).trans_lt <|
  (add_lt_add_of_le_of_lt (hxy.dist_le hyx) hir).trans_eq (add_halves _)
def wt (a:Realm X):=(exists_wt a).choose
def valn (a:Realm X):=(exists_valn a).choose
lemma Rep.eventually_wt (hx:Rep a x) : ∀ᶠ i in atTop,μ (x i)=wt a:=
 (exists_wt a).choose_spec hx
lemma Rep.tendsto_valn (hx:Rep a x):Tendsto (fun i => δ (x i)) atTop (𝓝 (valn a)):=
 (exists_valn a).choose_spec hx
lemma wt_modular (a b:Realm X):wt (a⊔b)+wt (a⊓b)=wt a+wt b:=by
 obtain ⟨_,_,_,ha,hb⟩:=pair_rep a b
 obtain ⟨_,hu,hi,hm,hn⟩:=((ha.sup hb).eventually_wt.and ((ha.inf hb).eventually_wt.and
  (ha.eventually_wt.and hb.eventually_wt))).exists
 rw [← hu, ← hi,μ_modular,hm,hn]
lemma valn_modular (a b:Realm X):
  valn (a⊔b)+valn (a⊓b)=valn a+valn b:=by
 obtain ⟨_,_,_,ha,hb⟩:=pair_rep a b
 have h:=(ha.sup hb).tendsto_valn.add (ha.inf hb).tendsto_valn
 simp only [δ_modular] at h
 exact tendsto_nhds_unique h (ha.tendsto_valn.add hb.tendsto_valn)
@[simp] lemma wt_orig (p:Subobject X):wt (orig p)=vol p:=by
 obtain ⟨_,h⟩:=(rep_orig p (fun _ => Env.unit A)).eventually_wt.exists
 rw [← h,μ_base]
@[simp] lemma valn_orig (p:Subobject X):valn (orig p)=subdeg p:=by
 have h:=(rep_orig p (fun _ => Env.unit A)).tendsto_valn
 simp only [δ_base] at h
 exact tendsto_nhds_unique h tendsto_const_nhds
@[simp] lemma wt_top:wt (⊤:Realm X)=P2.H.mass X:=by rw [← orig_top,wt_orig,vol_top]
@[simp] lemma valn_top:valn (⊤:Realm X)=deg X:=by rw [← orig_top,valn_orig,subdeg_top]
@[simp] lemma wt_bot:wt (⊥:Realm X)=0:=by rw [← orig_bot,wt_orig,vol,mass_bot]
@[simp] lemma valn_bot:valn (⊥:Realm X)=0:=by rw [← orig_bot,valn_orig,subdeg_bot]
lemma wt_mono:Monotone (wt (X:=X)):=by
 intro a b h
 obtain ⟨_,_,_,ha,hb,hab⟩:=nested_rep h
 obtain ⟨_,hx,hy⟩:=(ha.eventually_wt.and hb.eventually_wt).exists
 rw [← hx, ← hy]
 exact μ_mono (hab _)
lemma wt_nonneg (a:Realm X):0≤wt a:=wt_bot (X:=X) ▸ wt_mono bot_le
lemma wt_le (a : Realm X) : wt a ≤ P2.H.mass X := wt_top ▸ wt_mono le_top
def gap (a b:Realm X):=valn (a⊔b)-valn b
structure GLE (a b:Realm X) (r:ℝ):Prop where
 fin:wt (a⊔b)=wt b
 le:gap a b≤r
lemma gle_def:GLE a b r ↔ wt (a⊔b)=wt b∧gap a b≤r:=
 ⟨fun h => ⟨h.fin,h.le⟩,fun h => ⟨h.1,h.2⟩⟩
lemma gap_orig (p q:Subobject X):gap (orig p) (orig q)=dgap p q:=by
 rw [gap, ← orig_sup,valn_orig,valn_orig]; rfl
lemma gle_orig (p q:Subobject X):GLE (orig p) (orig q) r ↔ GapLE p q r:=by
 rw [gle_def,gap_orig, ← orig_sup,wt_orig,wt_orig,vol_sup_iff,gapLE_def]
lemma Rep.gle_internal (hx:Rep a x) (hy:Rep b x'):
  GLE a b r ↔ ∀ s>r, ∀ᶠ i in atTop,ILE (x i) (x' i) s:=by
 have t:Tendsto (fun i => δ (x i⊔x' i)-δ (x' i)) atTop (𝓝 (gap a b)):=
  (hx.sup hy).tendsto_valn.sub hy.tendsto_valn
 simp only [ile_iff]
 constructor
 · intro h s hs
   filter_upwards [(hx.sup hy).eventually_wt,hy.eventually_wt,
    t.eventually (gt_mem_nhds (h.le.trans_lt hs))] with i h1 h2 h3
   exact ⟨h1.trans (h.fin.trans h2.symm),h3.le⟩
 · intro h
   constructor
   · obtain ⟨_,hm,hn,he,_⟩:=((hx.sup hy).eventually_wt.and <|
      hy.eventually_wt.and (h _ (lt_add_one r))).exists
     exact hm.symm.trans (he.trans hn)
   · exact le_of_forall_gt_imp_ge_of_dense fun s hs =>
      le_of_tendsto t ((h s hs).mono fun _ hi => hi.2)
lemma Rep.gle (hx:Rep a x) (hy:Rep b y):
  GLE a b r ↔ ∀ s>r, ∀ᶠ i in atTop,XLE (x i) (y i) s:=
 (hx.upL _).gle_internal (hy.upR _)
@[simp] lemma gle_zero:GLE a b 0 ↔ a≤b:=by
 obtain ⟨_,_,_,ha,hb⟩:=pair_rep a b
 exact (ha.gle hb).trans (ha.le_iff hb).symm
lemma gle_of_forall (h : ∀ s>r,GLE a b s):GLE a b r:=
 ⟨(h _ (lt_add_one _)).fin,le_of_forall_gt_imp_ge_of_dense fun _ hs => (h _ hs).le⟩
lemma le_of_gle (h : ∀ s>0,GLE a b s):a≤b:=gle_zero.mp (gle_of_forall h)
namespace GLE
lemma of_le (h:a≤b):GLE a b 0:=gle_zero.mpr h
lemma nonneg (h:GLE a b r):0≤r:=by
 obtain ⟨_,_,_,ha,hb⟩:=pair_rep a b
 exact le_of_forall_gt_imp_ge_of_dense fun _ hs =>
  ((ha.gle hb).mp h _ hs).exists.choose_spec.nonneg
lemma weaken (h : GLE a b r) (h' : r ≤ s) : GLE a b s := ⟨h.fin,h.le.trans h'⟩
lemma trans (h:GLE a b r) (k:GLE b c s):GLE a c (r+s):=by
 obtain ⟨_,_,ha⟩:=a.exists_rep
 obtain ⟨_,_,hb⟩:=b.exists_rep
 obtain ⟨_,_,hc⟩:=c.exists_rep
 rw [ha.gle hc]
 intro t ht
 obtain ⟨r',hr,hr'⟩:=exists_between (lt_sub_iff_add_lt.mpr ht)
 filter_upwards [(ha.gle hb).mp h _ hr,(hb.gle hc).mp k _ (lt_sub_comm.mp hr')]
  with i hi ki
 exact (hi.trans ki).weaken (add_sub_cancel _ _).le
variable {a' b':Realm X}
lemma mono (h:GLE a b r) (ha:a'≤a) (hb:b≤b'):GLE a' b' r:=by
 simpa using ((of_le ha).trans h).trans (of_le hb)
lemma sup (h:GLE a b r) (k:GLE a' b' s):GLE (a⊔a') (b⊔b') (r+s):=by
 obtain ⟨_,_,_,ha,ha'⟩:=pair_rep a a'
 obtain ⟨_,_,_,hb,hb'⟩:=pair_rep b b'
 rw [(ha.sup ha').gle (hb.sup hb')]
 intro t ht
 obtain ⟨r',hr,hr'⟩:=exists_between (lt_sub_iff_add_lt.mpr ht)
 filter_upwards [(ha.gle hb).mp h _ hr,(ha'.gle hb').mp k _ (lt_sub_comm.mp hr')]
  with i hi ki
 exact (hi.sup ki).weaken (add_sub_cancel _ _).le
lemma sup_right (h:GLE a b r) (c:Realm X):GLE (a⊔c) (b⊔c) r:=by
 simpa using h.sup (of_le (le_refl c))
lemma sup_left (h:GLE a b r) (c:Realm X):GLE (c⊔a) (c⊔b) r:=by
 simpa using (of_le (le_refl c)).sup h
lemma inf (h:GLE a b r) (k:GLE a' b' s):GLE (a⊓a') (b⊓b') (r+s):=by
 obtain ⟨_,_,_,ha,ha'⟩:=pair_rep a a'
 obtain ⟨_,_,_,hb,hb'⟩:=pair_rep b b'
 rw [(ha.inf ha').gle (hb.inf hb')]
 intro t ht
 obtain ⟨r',hr,hr'⟩:=exists_between (lt_sub_iff_add_lt.mpr ht)
 filter_upwards [(ha.gle hb).mp h _ hr,(ha'.gle hb').mp k _ (lt_sub_comm.mp hr')]
  with i hi ki
 exact (hi.inf ki).weaken (add_sub_cancel _ _).le
lemma inf_right (h:GLE a b r) (c:Realm X):GLE (a⊓c) (b⊓c) r:=by
 simpa using h.inf (of_le (le_refl c))
lemma inf_left (h:GLE a b r) (c:Realm X):GLE (c⊓a) (c⊓b) r:=by
 simpa using (of_le (le_refl c)).inf h
end GLE
lemma gle_nested (h:a≤b):GLE b a r ↔ wt a=wt b∧valn b-valn a≤r:=by
 rw [gle_def,gap,sup_eq_left.mpr h,eq_comm (a:=wt b)]
lemma valn_mono (h:a≤b) (he:wt a=wt b):valn a≤valn b:=
 sub_nonneg.mp ((gle_nested h).mpr ⟨he,le_rfl⟩).nonneg
lemma eq_of_valn (h:a≤b) (he:wt a=wt b) (hd:valn b≤valn a):a=b:=
 le_antisymm h (gle_zero.mp ((gle_nested h).mpr ⟨he,sub_nonpos.mpr hd⟩))
lemma complete (f:ℕ → Realm X)
  (h : ∀ ε>0, ∃ n, ∀ i≥n, ∀ j≥n,GLE (f i) (f j) ε):
  ∃ a, ∀ ε>0, ∀ᶠ i in atTop,GLE (f i) a ε∧GLE a (f i) ε:=by
 obtain ⟨u,_,up,ut⟩:=exists_seq_strictAnti_tendsto (0:ℝ)
 choose F x hx using (fun i => (f i).exists_rep)
 choose k hk using (fun i => stable_iff.mp (hx i).stable (u i) (up i))
 let y:Series X (fun i => F i (k i)):=fun i => x i (k i)
 have sy:Stable y:=by
  rw [stable_iff]
  intro ε he
  obtain ⟨n,hn⟩:=h (ε/4) (by positivity)
  obtain ⟨m,hm⟩:=eventually_atTop.mp
   (ut.eventually (ge_mem_nhds (show 0<ε/4 by positivity)))
  refine ⟨max n m,fun i hi j hj => ?_⟩
  rw [ge_iff_le,max_le_iff] at hi hj
  have gp:=((hx i).gle (hx j)).mp (hn i hi.1 j hj.1) (ε/2) (by linarith)
  obtain ⟨l,h₁,h₂,h₃⟩:=(gp.and ((eventually_ge_atTop (k i)).and
   (eventually_ge_atTop (k j)))).exists
  apply ((hk i _ le_rfl l h₂).trans (h₁.trans (hk j l h₃ _ le_rfl))).weaken
  linarith [hm i hi.2,hm j hj.2]
 refine ⟨sy.cls,fun ε he => ?_⟩
 obtain ⟨n,hn⟩:=stable_iff.mp sy _ (half_pos he)
 filter_upwards [eventually_ge_atTop n,ut.eventually (ge_mem_nhds (half_pos he))]
  with i hi hu
 rw [(hx i).gle sy.rep,sy.rep.gle (hx i)]
 constructor
 · intro s hs
   filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (k i)] with j hj hj'
   apply ((hk i j hj' _ le_rfl).trans (hn i hi j hj)).weaken
   linarith
 · intro s hs
   filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (k i)] with j hj hj'
   apply ((hn j hj i hi).trans (hk i _ le_rfl j hj')).weaken
   linarith
end Realm
end BSD.P2.Wild
end CurveBSD
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Wild
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
open Cell
structure Stride (A:Arith.{u}) where
 sub:Realm (𝟙_ A.C)
 full:wt sub=1
namespace Stride
variable {s t:Stride A}
lemma sub_inj:Function.Injective (sub (A:=A)):=by
 rintro ⟨s,_⟩ ⟨t,_⟩ h
 cases h; rfl
lemma full_sup (s t:Stride A):wt (s.sub⊔t.sub)=1:=
 le_antisymm ((wt_le _).trans_eq mass_unit) (s.full ▸ wt_mono le_sup_left)
lemma full_inf (s t:Stride A):wt (s.sub⊓t.sub)=1:=by
 have e:=wt_modular s.sub t.sub
 rw [full_sup,s.full,t.full] at e
 exact add_left_cancel e
instance:PartialOrder (Stride A):=PartialOrder.lift (fun s => OrderDual.toDual s.sub) sub_inj
instance:Max (Stride A):=⟨fun s t => ⟨_,full_inf s t⟩⟩
instance:Min (Stride A):=⟨fun s t => ⟨_,full_sup s t⟩⟩
instance:Lattice (Stride A):=
 Function.Injective.lattice (fun s => OrderDual.toDual s.sub) sub_inj .rfl .rfl
  (fun _ _ => rfl) (fun _ _ => rfl)
lemma le_def : s ≤ t ↔ t.sub ≤ s.sub := .rfl
lemma sub_sup (s t : Stride A) : (s ⊔ t).sub = s.sub ⊓ t.sub := rfl
lemma sub_inf (s t:Stride A):(s⊓t).sub=s.sub⊔t.sub:=rfl
instance:Zero (Stride A):=⟨⟨⊤,by simp⟩⟩
lemma sub_zero:(0:Stride A).sub=⊤:=rfl
lemma nonneg (s : Stride A) : 0 ≤ s := by rw [le_def, sub_zero]; exact le_top
def charge (s:Stride A) := -valn s.sub
@[simp] lemma charge_zero:charge (0:Stride A)=0:=by
 rw [charge,sub_zero,valn_top,Neutral.deg_zero,neg_zero]
lemma charge_mono:Monotone (charge (A:=A)):=
 fun s t h => neg_le_neg (valn_mono (le_def.mp h) (t.full.trans s.full.symm))
lemma charge_nonneg (s:Stride A):0≤charge s:=charge_zero ▸ charge_mono s.nonneg
lemma eq_of_charge (h:s≤t) (k:charge t≤charge s):s=t:=
 sub_inj (eq_of_valn (le_def.mp h) (t.full.trans s.full.symm) (neg_le_neg_iff.mp k)).symm
lemma charge_modular (s t:Stride A):
  charge (s⊔t)+charge (s⊓t)=charge s+charge t:=by
 rw [add_comm]
 simp only [charge,sub_sup,sub_inf, ← neg_add,valn_modular]
end Stride
variable {s t:Stride A}
variable {E F:ℕ → Env A} {d : ∀ i,Alter (E i)} {c : ∀ i,Alter (F i)}
def SRep (s:Stride A) (d : ∀ i,Alter (E i)):=Rep s.sub (fun i => front (d i))
lemma SRep.rep (h:SRep s d):Rep s.sub (fun i => front (d i)):=h
lemma SRep.unique (h:SRep s d) (k:SRep t d):s=t:=
 Stride.sub_inj (h.rep.unique k.rep)
lemma SRep.eventually_μ (h:SRep s d) : ∀ᶠ i in atTop,μ (front (d i))=1:=
 h.rep.eventually_wt.mono fun _ hi => hi.trans s.full
lemma SRep.eventually_vol (h:SRep s d) : ∀ᶠ i in atTop,vol (d i)=P2.H.mass (E i).obj:=
 h.eventually_μ.mono fun _ hi => (μ_front_one _).mp hi
lemma SRep.subseq (h:SRep s d) {u:ℕ → ℕ} (hu:Tendsto u atTop atTop):
  SRep s (fun i => d (u i)):=h.rep.subseq hu
lemma SRep.congr {d' : ∀ i,Alter (E i)} (h:SRep s d) (he : ∀ i,d i=d' i):
  SRep s d':=(funext he:d=d') ▸ h
lemma SRep.reroute (h:SRep s d) (f : ∀ i,Rewire (E i) (F i)):
  SRep s (fun i => reroute (d i) (f i)):=
 (h.rep.turn f).congr fun _ => turn_front ..
lemma srep_back {x:Series (𝟙_ A.C) E} (hx:Rep s.sub x):
  SRep s (fun i => back (x i)):=hx.congr fun _ => (front_back _).symm
lemma Stride.pair_srep (s t:Stride A):
  ∃ E:ℕ → Env A, ∃ d c : ∀ i,Alter (E i),SRep s d∧SRep t c:=by
 obtain ⟨_,_,_,hs,ht⟩:=pair_rep s.sub t.sub
 exact ⟨_,_,_,srep_back hs,srep_back ht⟩
lemma Stride.exists_srep (s:Stride A) : ∃ E:ℕ → Env A, ∃ d : ∀ i,Alter (E i),SRep s d:=by
 obtain ⟨_,_,_,hs,_⟩:=s.pair_srep s
 exact ⟨_,_,hs⟩
lemma exists_srep_of_stable (h:Stable (fun i => front (d i)))
  (hd : ∀ i,vol (d i)=P2.H.mass (E i).obj) : ∃ s:Stride A,SRep s d:=by
 obtain ⟨i,hi⟩:=h.rep.eventually_wt.exists
 exact ⟨⟨h.cls,hi.symm.trans ((μ_front_one _).mpr (hd i))⟩,h.rep⟩
lemma srep_zero (E:ℕ → Env A):SRep (0:Stride A) (fun i => (⊤:Alter (E i))):=
 rep_orig ⊤ E
lemma SRep.sup {d' : ∀ i,Alter (E i)} (h:SRep s d) (k:SRep t d'):
  SRep (s⊔t) (fun i => d i⊓d' i):=
 (h.rep.inf k.rep).congr fun _ => (front_inf ..).symm
lemma SRep.inf {d' : ∀ i,Alter (E i)} (h:SRep s d) (k:SRep t d'):
  SRep (s⊓t) (fun i => d i⊔d' i):=
 (h.rep.sup k.rep).congr fun _ => (front_sup ..).symm
section Action
variable [Bundle X] {a b:Realm X} {x:Series X E}
lemma exists_act (s:Stride A) (a:Realm X):
  ∃ b:Realm X, ∀ {E F:ℕ → Env A} {x:Series X E} {d : ∀ i,Alter (F i)},Rep a x → SRep s d →
   Rep b (fun i => plug (x i) (d i)):=by
 obtain ⟨_,_,hy⟩:=a.exists_rep
 obtain ⟨_,_,hc⟩:=s.exists_srep
 refine ⟨_,fun hx hd => (hy.stable.plug hc.rep.stable).rep.transfer ?_ ?_⟩
 · exact ((hy.le_iff hx).mp le_rfl).plug ((hc.rep.le_iff hd.rep).mp le_rfl)
 · exact ((hx.le_iff hy).mp le_rfl).plug ((hd.rep.le_iff hc.rep).mp le_rfl)
def act (s:Stride A) (a:Realm X):=(exists_act s a).choose
lemma Rep.act (hx:Rep a x) (hc:SRep s c):
  Rep (act s a) (fun i => plug (x i) (c i)):=(exists_act s a).choose_spec hx hc
lemma SRep.act_orig (h:SRep s d) (p:Subobject X):
  Rep (act s (orig p)) (fun i => box p (d i)):=
 (rep_upR (fun _ => Env.unit A)).mp (((rep_orig p _).act h).congr fun _ => plug_base ..)
@[simp] lemma wt_act (s:Stride A) (a:Realm X):wt (act s a)=wt a:=by
 obtain ⟨_,_,hx⟩:=a.exists_rep
 obtain ⟨_,_,hd⟩:=s.exists_srep
 obtain ⟨_,hi,hj,hk⟩:=((hx.act hd).eventually_wt.and
  (hd.eventually_μ.and hx.eventually_wt)).exists
 rw [← hi,μ_plug _ _ hj,hk]
lemma valn_act (s:Stride A) (a:Realm X):
  valn (act s a)=valn a-wt a*s.charge:=by
 obtain ⟨_,_,hx⟩:=a.exists_rep
 obtain ⟨_,_,hd⟩:=s.exists_srep
 rw [Stride.charge,mul_neg,sub_neg_eq_add]
 apply tendsto_nhds_unique (hx.act hd).tendsto_valn
 apply (hx.tendsto_valn.add (hd.rep.tendsto_valn.const_mul (wt a))).congr'
 filter_upwards [hd.eventually_μ,hx.eventually_wt] with i hi hj
 rw [δ_plug _ _ hi,hj]
lemma act_zero (a:Realm X):act 0 a=a:=by
 obtain ⟨_,_,hx⟩:=a.exists_rep
 exact (hx.act (srep_zero (fun _ => Env.unit A))).unique (hx.upL _)
lemma act_sup (s:Stride A) (a b:Realm X):
  act s (a⊔b)=act s a⊔act s b:=by
 obtain ⟨_,_,_,ha,hb⟩:=pair_rep a b
 obtain ⟨_,_,hd⟩:=s.exists_srep
 exact (((ha.sup hb).act hd).congr (fun _ => sup_plug ..)).unique
  ((ha.act hd).sup (hb.act hd))
lemma act_inf (s:Stride A) (a b:Realm X):
  act s (a⊓b)=act s a⊓act s b:=by
 obtain ⟨_,_,_,ha,hb⟩:=pair_rep a b
 obtain ⟨_,_,hd⟩:=s.exists_srep
 exact (((ha.inf hb).act hd).congr (fun _ => inf_plug ..)).unique
  ((ha.act hd).inf (hb.act hd))
lemma sup_act (s t:Stride A) (a:Realm X):
  act (s⊔t) a=act s a⊓act t a:=by
 obtain ⟨_,_,hx⟩:=a.exists_rep
 obtain ⟨_,_,_,hs,ht⟩:=s.pair_srep t
 exact ((hx.act (hs.sup ht)).congr (fun _ => plug_inf ..)).unique
  ((hx.act hs).inf (hx.act ht))
lemma inf_act (s t:Stride A) (a:Realm X):
  act (s⊓t) a=act s a⊔act t a:=by
 obtain ⟨_,_,hx⟩:=a.exists_rep
 obtain ⟨_,_,_,hs,ht⟩:=s.pair_srep t
 exact ((hx.act (hs.inf ht)).congr (fun _ => plug_sup ..)).unique
  ((hx.act hs).sup (hx.act ht))
lemma act_mono (s:Stride A):Monotone (act (X:=X) s):=by
 intro a b h
 rw [← sup_eq_right, ← act_sup,sup_eq_right.mpr h]
lemma act_anti (a:Realm X) (h:s≤t):act t a≤act s a:=by
 rw [← inf_eq_right, ← sup_act,sup_eq_right.mpr h]
lemma act_le (s:Stride A) (a:Realm X):act s a≤a:=
 (act_anti a s.nonneg).trans_eq (act_zero a)
lemma gle_act (s:Stride A) {r:ℝ}:GLE (act s a) (act s b) r ↔ GLE a b r:=by
 rw [gle_def,gle_def,gap, ← act_sup,wt_act,wt_act,and_congr_right_iff]
 intro he
 rw [valn_act,valn_act,he,sub_sub_sub_cancel_right]
 rfl
@[simp] lemma act_le_act (s:Stride A):act s a≤act s b ↔ a≤b:=by
 rw [← gle_zero,gle_act,gle_zero]
lemma act_sat {p:Subobject X} (hp:Saturated p) (s:Stride A):
  act s (orig p)=orig p⊓act s ⊤:=by
 obtain ⟨E,_,hd⟩:=s.exists_srep
 exact ((hd.act_orig p).congr (fun _ => hp.tensor_eq_inf _)).unique
  ((rep_orig p E).inf (hd.act_orig ⊤))
end Action
instance:Add (Stride A) where
 add s t:=⟨act t s.sub,by rw [wt_act,s.full]⟩
lemma Stride.sub_add (s t:Stride A):(s+t).sub=act t s.sub:=rfl
lemma SRep.add (h:SRep s d) (k:SRep t c):
  SRep (s+t) (fun i => cross (d i) (c i)):=
 (h.rep.act k).congr fun _ => plug_front ..
protected lemma Stride.comm (s t:Stride A):s+t=t+s:=by
 obtain ⟨_,_,hs⟩:=s.exists_srep
 obtain ⟨_,_,ht⟩:=t.exists_srep
 exact (((hs.add ht).reroute (fun _ => Rewire.braid ..)).congr (fun _ => reroute_braid ..)).unique
  (ht.add hs)
lemma add_act [Bundle X] (s t:Stride A) (a:Realm X):
  act (s+t) a=act t (act s a):=by
 obtain ⟨_,_,hx⟩:=a.exists_rep
 obtain ⟨_,_,hs⟩:=s.exists_srep
 obtain ⟨_,_,ht⟩:=t.exists_srep
 exact (hx.act (hs.add ht)).unique
  ((((hx.act hs).act ht).turn (fun _ => Rewire.associ ..)).congr (fun _ => plug_associ ..))
namespace Stride
instance:AddCommMonoid (Stride A) :=
 { add_assoc s t r:=sub_inj (add_act t r s.sub).symm
 , add_zero s:=sub_inj (act_zero s.sub)
 , zero_add s:=(Stride.comm ..).trans (sub_inj (act_zero s.sub))
 , add_comm:=Stride.comm
 , nsmul:=nsmulRec }
instance:IsOrderedCancelAddMonoid (Stride A) :=
 { add_le_add_left s t h r:=act_mono r (le_def.mp h)
 , le_of_add_le_add_left r s t:=by
    rw [add_comm r,add_comm r,le_def,sub_add,sub_add,act_le_act]
    exact le_def.mpr }
@[simp] lemma charge_add (s t:Stride A):charge (s+t)=charge s+charge t:=by
 rw [charge,sub_add,valn_act,s.full,one_mul,neg_sub,sub_eq_add_neg,add_comm]
 rfl
end Stride
lemma SRep.le_iff {d' : ∀ i,Alter (E i)} (h:SRep s d) (k:SRep t d'):
  s≤t ↔ ∀ ε>0, ∀ᶠ i in atTop,GapLE (d' i) (d i) (ε*P2.H.mass (E i).obj):=by
 simp only [Stride.le_def,k.rep.le_iff_internal h.rep,ile_front]
lemma SRep.le_push {d' : ∀ i,Alter (E i)} {c' : ∀ i,Alter (F i)} {s₂ t₂:Stride A}
  (h:SRep s d) (k:SRep t d') (h₂:SRep s₂ c) (k₂:SRep t₂ c')
  (f : ∀ i,(E i).obj ⟶ (F i).obj) [∀ i,Mono (f i)]
  (hm : ∀ i,P2.H.mass (E i).obj=P2.H.mass (F i).obj)
  (hpush : ∀ i,(d i).push (f i)=c i) (hpush' : ∀ i,(d' i).push (f i)=c' i):
  s≤t ↔ s₂≤t₂:=by
 simp only [h.le_iff k,h₂.le_iff k₂, ← hpush, ← hpush',gapLE_push_mono_iff,hm]
private lemma rel_stable {q : ∀ i,Alter (E i)} (h:SRep s d) (k:SRep t q)
  (f : ∀ i,(F i).obj ⟶ (E i).obj) [∀ i,Mono (f i)]
  (hm : ∀ i,P2.H.mass (F i).obj=P2.H.mass (E i).obj)
  (hi : ∀ i,Subobject.push (f i) ⊤=d i)
  (hj : ∀ i,(c i).push (f i)=q i):
  Stable (fun i => front (c i)):=by
 intro a b ha hb ε he
 have g:=(((h.subseq ha).add (k.subseq hb)).le_iff ((k.subseq ha).add (h.subseq hb))).mp
  (add_comm s t).le ε he
 filter_upwards [g] with i hi'
 rw [xle_front, ← gapLE_push_mono_iff (f (a i) ⊗ₘ f (b i)),Subobject.push_tensor,
  Subobject.push_tensor,hi,hi,hj,hj,hm,hm, ← mass_tensor]
 exact hi'
private lemma add_rel {q : ∀ i,Alter (E i)} (h:SRep s d) (k:SRep t q)
  {r:Stride A} (hc:SRep r c)
  (f : ∀ i,(F i).obj ⟶ (E i).obj) [∀ i,Mono (f i)]
  (hm : ∀ i,P2.H.mass (F i).obj=P2.H.mass (E i).obj)
  (hi : ∀ i,Subobject.push (f i) ⊤=d i)
  (hj : ∀ i,(c i).push (f i)=q i):
  s+r=t:=by
 have hm' (i):P2.H.mass ((Env.prod (E i) (F i))).obj=P2.H.mass ((Env.prod (E i) (E i))).obj:=by
  simp only [mass_tensor,hm]
 let g (i):((Env.prod (E i) (F i))).obj ⟶ ((Env.prod (E i) (E i))).obj:=(E i).obj ◁ f i
 have mg (i):Mono (g i):=by unfold g; infer_instance
 have u (i):(cross (d i) (c i)).push (g i)=cross (d i) (q i):=by
  simp only [g,cross,Subobject.push_tensor_whiskerLeft,hj]
 have v (i):(cross (q i) (⊤:Alter (F i))).push (g i)=cross (q i) (d i):=by
  simp only [g,cross,Subobject.push_tensor_whiskerLeft,hi]
 have k':=k.add (srep_zero F)
 rw [add_zero] at k'
 exact le_antisymm
  (((h.add hc).le_push k' (h.add k) (k.add h) g hm' u v).mpr (add_comm ..).le)
  ((k'.le_push (h.add hc) (k.add h) (h.add k) g hm' v u).mpr (add_comm ..).le)
lemma Stride.nested_srep (h:s≤t):
  ∃ E:ℕ → Env A, ∃ d q : ∀ i,Alter (E i),SRep s d∧SRep t q∧(∀ i,q i≤d i) ∧
   (∀ i,vol (d i)=P2.H.mass (E i).obj)∧(∀ i,vol (q i)=P2.H.mass (E i).obj):=by
 obtain ⟨E,d,c,hd,hc⟩:=s.pair_srep t
 have hq:=hd.sup hc
 rw [sup_eq_right.mpr h] at hq
 obtain ⟨n,hn⟩:=eventually_atTop.mp (hd.eventually_vol.and hq.eventually_vol)
 have hu:Tendsto (fun i => max i n) atTop atTop:=
  tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
 exact ⟨_,_,_,hd.subseq hu,hq.subseq hu,fun _ => inf_le_left,
  fun _ => (hn _ (le_max_right ..)).1,fun _ => (hn _ (le_max_right ..)).2⟩
instance:ExistsAddOfLE (Stride A) where
 exists_add_of_le {s t} h:=by
  obtain ⟨E,d,q,hd,hq,hle,hdm,hqm⟩:=Stride.nested_srep h
  let F (i:ℕ):Env A:=⟨d i,(E i).pos.trans_eq (hdm i).symm⟩
  let f (i:ℕ):(F i).obj ⟶ (E i).obj:=(d i).arrow
  have mf (i):Mono (f i):=by unfold f; infer_instance
  let c (i:ℕ):Alter (F i):=(q i).pull (f i)
  have hi (i):Subobject.push (f i) ⊤=d i:=Subobject.push_arrow_top _
  have hj (i):(c i).push (f i)=q i:=by
   unfold c
   rw [Subobject.push_pull, ← Subobject.push_top,hi,
    inf_eq_right.mpr (hle i)]
  have hv (i):vol (c i)=P2.H.mass (F i).obj:=by
   rw [← vol_push (f i),hj,hqm]; exact (hdm i).symm
  obtain ⟨r,hc⟩:=exists_srep_of_stable (rel_stable hd hq f hdm hi hj) hv
  exact ⟨r,(add_rel hd hq hc f hdm hi hj).symm⟩
instance:CanonicallyOrderedAdd (Stride A) where
 le_add_self _ t:=le_add_of_nonneg_left t.nonneg
 le_self_add _ t:=le_add_of_nonneg_right t.nonneg
end Realm
end CurveBSD.BSD.P2.Wild
end
namespace CurveBSD.BSD.H.Restrict
section
open Real SharedCat P2 Primary
variable {ι:Type} [Fintype ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {V:Type}
namespace Round
variable (r:Round ι)
def overhead:=r.L^((32*(r.D+1):ℕ):ℝ)
def fee:=r.δ/(1000*r.overhead)
def tiny:=Showcase.tiny ι r.N
structure Ready:Prop extends r.Ok where
 depth:1000*r.D*r.ε≤1
 asym:1 / √r.N≤r.fee^2
end Round
namespace Move
structure Bank (X:Type) [CompleteLattice X] where
 set:Finset (Score X)
 target:ℝ
namespace Bank
def reserve (P:Bank X) (s:Stage r):=(P.set.card+1)*(s.q*r.L)
structure Good (P:Bank X) (s:Stage r):Prop where
 pos:0<P.target
 std ⦃F⦄:F∈P.set → s.Standard F
 card:P.reserve s≤r.overhead*P.target
variable (P:Bank X) (s:Stage r) (G:Score X → Score Y)
def join (j:ℝ):Y := ⨆ F∈P.set,s.hi G F j
def profile (f:Score X):Profile where
 m z:=size (P.join s G z)/P.target
 gap u z:=dirDist (P.join s G z) ((s.zoom G f).level u)/P.target
end Bank
def Offer (r:Round ι) (e:Effects X V) (target:ℝ)
  (R:Score X → Score X → Prop):Prop:=
 ∃ (S:Finset V) (α:V → ℝ),target ≤ ∑ v∈S,e.weight v*α v ∧
 ∀ v∈S,0<α v ∧ ∃ f g,R f g ∧
  (e.similar f g v (α v) r.tiny∨e.similar g f v (α v) r.tiny)
structure Ledger (s:Stage r) (e:Effects X V)
  (G:Score X → Score Y) (M:ℝ) where
 finite:Y → Prop
 cost:Y → ℝ
 bot:finite ⊥
 sup {x y}:finite x → finite y → finite (x⊔y)
 inf {x y}:finite x → finite y → finite (x⊓y)
 nonneg {x}:finite x → 0≤cost x
 zero:cost ⊥=0
 submod {x y}:finite x → finite y →
  cost (x⊔y)+cost (x⊓y)≤cost x+cost y
 rebate {x y}:finite x → finite y →
  ∀ ⦃q R⦄,Offer r e (M*q) R → 0≤q →
  ∀ (l:ℝ) ⦃h⦄,0<h → ∀ b,
  (∀ f g,R f g →
   dirDist ((s.zoom G f).level l) x +
   (∫ t in (0:ℝ)..1,dirDist y ((s.zoom G g).level (l+h*t)))≤b) →
  cost (x⊔y)+cost (x⊓y) ≤
   cost x+cost y-q*(h*(dirDist y x-b)-r.tiny)
 cheap {f}:0≤f → f≤Score.const 1 → e.cheap f (M*r.tiny) →
  ∀ l,finite ((s.zoom G f).level l)∧cost ((s.zoom G f).level l)≤r.tiny
 high {F} (hF:s.Standard F) (h:e.cheap F (M*(1+r.fee))) {j:ℝ} (hj : |j| ≤ log r.L):
  finite (s.hi G F j) ∧
  cost (s.hi G F j)≤(1+2*r.fee)*size (s.hi G F j)+2*s.τ
structure Trusted (s:Stage r) (e:Effects X V)
  (G:Score X → Score Y):Prop where
 tails:s.Tails G
 add ⦃f g:Score X⦄:f.Bounded → g.Bounded → s.zoom G (f+g)=s.zoom G f+s.zoom G g
 ledgers : ∀ M:ℝ,0<M → Nonempty (Ledger s e G M)
structure Switch (s:Stage r) (e:Effects X V) (M:ℝ)
  (i:WithBot ι) (d:ℝ) (P Q:Bank X) (f g:Score X):Prop where
 pos:0<M
 ratio:P.target=s.K i*Q.target
 old:P.Good s
 new:Q.Good s
 old_price : ∀ F∈P.set,e.cheap F (M*r.tiny)
 new_price : ∀ F∈Q.set,e.cheap F (M*(1+r.fee))
 raise : ∀ F∈P.set,Offer r e (M*((1-4*r.ε)*s.v i)) fun a b =>
  b=F∧s.Standard a ∧
  ∃ F'∈Q.set,r.W*s.σ^2*(1-r.spacing)≤a.inner F'
 aux : ∃ a:Score X,0≤a∧a≤Score.const 1∧e.cheap a (M*r.tiny) ∧
  (∀ F∈Q.set,s.pred F a≤0) ∧
  Offer r e (M*(1-r.fee)) (fun a' b =>
   a' = a ∧ 0 ≤ b ∧ b ≤ Score.const 1 ∧ ∀ F ∈ Q.set, 1-r.fee ≤ s.pred F b)
 d_lo:1/r.N≤d
 old_test:0≤f∧f≤Score.const 1∧e.cheap f (M*r.tiny)
 nonneg:0≤g
 comp : ∀ t,IsComplemented (g.strict t)
 test:Offer r e (M*((1-r.fee)/d)) fun a b =>
  a=f∧g≤b∧b≤Score.const 1
end Move
end
section
open Real SharedCat P2
variable {ι:Type} [Fintype ι] {r:Round ι}
namespace Round
private lemma discount_pos {x y:ℝ} (hx:x≤(1000:ℝ)⁻¹) (hy:0≤y) (hy':y<1000):
  0<1-y*x:=
 sub_pos.mpr <| (mul_le_mul_of_nonneg_left hx hy).trans_lt <| by
  rw [← div_eq_mul_inv,div_lt_one (by norm_num:(0:ℝ)<1000)]
  exact hy'
omit [Fintype ι] in
lemma tiny_pos (r:Round ι):0<r.tiny:=by
 unfold tiny
 exact exp_pos _
namespace Ready
variable (hr:r.Ready)
include hr
lemma overhead_one:1≤r.overhead:=by
 rw [overhead,Real.rpow_natCast]; exact one_le_pow₀ hr.one_le_L
lemma fee_pos:0<r.fee:=by
 rw [fee]
 exact div_pos hr.δ_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hr.overhead_one))
lemma fee_overhead:r.fee*r.overhead≤r.ε/1000:=by
 rw [fee,div_mul_eq_mul_div,mul_div_mul_right _ _ (zero_lt_one.trans_le hr.overhead_one).ne']
 exact div_le_div_of_nonneg_right hr.δ_le (by norm_num)
lemma fee_small:r.fee≤r.ε/1000:=
 (le_mul_of_one_le_right hr.fee_pos.le hr.overhead_one).trans hr.fee_overhead
lemma fee_le:r.fee≤r.ε:=
 hr.fee_small.trans (div_le_self r.ε_pos.le (by norm_num))
lemma ε_small:r.ε≤(1000:ℝ)⁻¹:=by
 have hD:(1:ℝ)≤r.D:=by exact_mod_cast hr.D_lo
 have:=r.ε_pos
 linear_combination hr.depth/1000+r.ε*hD
lemma ε4:0<1-4*r.ε:=
 discount_pos hr.ε_small (by norm_num) (by norm_num)
lemma ε5:0<1-5*r.ε:=
 discount_pos hr.ε_small (by norm_num) (by norm_num)
lemma less_fee:0<1-r.fee:=sub_pos.mpr (hr.fee_le.trans_lt r.ε_lt)
lemma tol_pos:0<r.tol:=by
 rw [tol]
 exact one_div_pos.mpr <| pow_pos hr.N_pos _
lemma thousand_L:1000≤r.L:=by
 apply le_trans _ hr.k_L
 have h:=hr.ε_small
 rw [ε, ← one_div,one_div_le_one_div (by exact_mod_cast r.k_pos:(0:ℝ)<r.k)
  (by norm_num:(0:ℝ)<1000)] at h
 exact h
lemma L_N':r.L≤(r.N:ℝ):=(le_self_pow₀ hr.one_le_L (by decide)).trans hr.L_N
lemma thousand_N:1000≤(r.N:ℝ):=hr.thousand_L.trans hr.L_N'
lemma fee_n:1000*r.L/(r.N:ℝ)≤r.fee:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.toOk.positiveRound
 have:=hr.fee_pos
 have a:=hr.asym
 have b:=hr.L_N
 have c:=hr.thousand_L
 have d:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linear_combination a/2+3*b/4+c+73*d
lemma one_div_fee:1/(r.N:ℝ)≤r.fee:=by
 refine (div_le_div_of_nonneg_right ?_ hr.N_pos.le).trans hr.fee_n
 exact one_le_mul_of_one_le_of_one_le (by norm_num) hr.one_le_L
lemma tol_mul_N:(r.N:ℝ)*r.tol=1/r.N:=by
 rw [tol,sq, ← div_div,mul_div_cancel₀ _ hr.N_pos.ne']
lemma tol_fee:r.tol≤r.fee:=
 (le_mul_of_one_le_left hr.tol_pos.le hr.one_le_N).trans
  (hr.tol_mul_N.le.trans hr.one_div_fee)
variable (s:Stage r)
lemma N_T : (r.N:ℝ) ≤ s.T :=
 (le_self_pow₀ hr.one_le_N (by decide)).trans (hr.T_ten s)
lemma thousand_T : 1000 ≤ s.T := hr.thousand_N.trans (hr.N_T s)
lemma fee_T : 1 ≤ s.T * r.fee := by
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr.N_T s) hr.fee_pos.le)
 rw [mul_comm]
 exact (div_le_iff₀ hr.N_pos).mp hr.one_div_fee
lemma K_cube (i) : s.K i ≤ s.T^3 := by
 rw [hr.K_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:=hr.v_pos s i
 have b:=hr.v_min s i
 have c:=hr.T_ten s
 have d:=hr.D_up
 have e:=hr.L_N'
 have f:=hr.one_le_N
 have h2:(1:ℝ)≤2:=by norm_num
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 have f:=Real.log_le_log (by with_reducible_and_instances positivity) f
 have h2:=Real.log_le_log (by with_reducible_and_instances positivity) h2
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at b c d e f h2 ⊢
 linear_combination b+c+d+3*e+2*f+h2
lemma T_sq_fee (i) : s.T^2 ≤ s.K i * r.fee := by
 rw [hr.K_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:=hr.v_pos s i
 have:=hr.fee_pos
 have a:=hr.fee_n
 have b:=hr.v_max s i
 have c:(2:ℝ)≤r.D+2:=le_add_of_nonneg_left (by positivity)
 have d:(1:ℝ)≤1000:=by norm_num
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linear_combination a+b+c+d
lemma tax_lo:s.T^7≤r.fee*s.T^8:=by
 rw [pow_succ _ 7,mul_left_comm,mul_comm r.fee]
 exact le_mul_of_one_le_right (pow_nonneg (hr.T_pos s).le _) (hr.fee_T s)
lemma tax_one:1≤r.fee*s.T^8:=
 (one_le_pow₀ (hr.T_one s)).trans (hr.tax_lo s)
lemma tax_qty (i) {n : ℕ} (hn : (n:ℝ) ≤ s.T) : 4 * s.K i * n ≤ r.fee * s.T^8 := calc
 _ ≤ s.T^2 * s.T^3 * s.T^2 := by
  have:=hr.K_pos s i
  have h4 : (4:ℝ) ≤ s.T := le_trans (by norm_num) (hr.thousand_T s)
  gcongr
  · exact h4.trans (le_self_pow₀ (hr.T_one s) (by decide))
  · exact hr.K_cube s i
  · exact hn.trans (le_self_pow₀ (hr.T_one s) (by decide))
 _=s.T^7:=by ring
 _≤_:=hr.tax_lo s
lemma tax_N:10*r.N≤r.fee*s.T^8:=calc
 _ ≤ s.T * s.T := mul_le_mul (le_trans (by norm_num) (hr.thousand_T s)) (hr.N_T s)
   hr.N_pos.le (hr.T_pos s).le
 _≤_:=by rw [← sq]; exact (pow_le_pow_right₀ (hr.T_one s) (by decide)).trans (hr.tax_lo s)
lemma v_one (i):s.v i≤1:=
 (hr.v_le s i).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)
lemma K_raise (i) (j k):
  s.K i*s.v i*(s.threshold k-s.raised j) =
   k-j-r.δ^2:=by
 unfold Stage.K Stage.threshold Stage.raised Stage.cut
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:=hr.v_pos s i
 field_simp
 ring
lemma raised_lt {j k} (h:r.ε≤k-j):s.raised j<s.threshold k:=by
 rw [← sub_pos,
   ← mul_pos_iff_of_pos_left (mul_pos (hr.K_pos s ⊥) (hr.v_pos s ⊥)),hr.K_raise]
 rw [sq]
 exact sub_pos.mpr <| (mul_lt_of_lt_one_right hr.δ_pos (hr.δ_le.trans_lt r.ε_lt)).trans_le
  (hr.δ_le.trans h)
lemma rebate_raise (i) {j k} (h:r.ε≤k-j):
  (1-5*r.ε)*(k-j) ≤
   s.K i*((1-4*r.ε)*s.v i)*(s.threshold k-s.raised j):=by
 rw [mul_left_comm (s.K i),mul_assoc,hr.K_raise]
 have hsq:r.δ^2≤r.ε*(k-j):=by
  rw [sq]; exact mul_le_mul hr.δ_le (hr.δ_le.trans h) hr.δ_pos.le r.ε_pos.le
 linear_combination hsq+4*r.δ^2*r.ε_pos.le
lemma fee_raise (i) {j k} (h : k - j ≤ s.T^2) : s.v i * (s.threshold k - s.raised j) ≤ 1 := by
 rw [← mul_le_mul_iff_right₀ (hr.K_pos s i), ← mul_assoc,hr.K_raise,mul_one]
 apply (sub_le_self _ (sq_nonneg _)).trans
 exact h.trans (hr.K_ge_sq s i)
lemma window_T : log r.L ≤ s.T :=
 (log_le_self hr.L_pos.le).trans (hr.L_N'.trans (hr.N_T s))
lemma threshold_mono:StrictMono s.threshold:=by
 intro _ _ h
 unfold Stage.threshold Stage.cut
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 gcongr
lemma log_q:log s.q = -(s.T^2)/2-log s.T:=by
 rw [Stage.q,log_div (exp_pos _).ne' (hr.T_pos s).ne',log_exp,neg_div]
lemma τ_pos:0<s.τ:=by rw [Stage.τ]; have:=hr.q_pos s; have:=hr.T_pos s; positivity
lemma τ_nn:0≤s.τ:=by rw [Stage.τ]; have:=hr.q_pos s; have:=hr.T_pos s; positivity
lemma log_tiny:log r.tiny = -(s.T^3):=by
 rw [tiny,Primary.Showcase.tiny,show Primary.dimAxes ι=r.D from rfl,log_exp,hr.T_eq,
  show 300*r.D=(100*r.D)*3 by omega,pow_mul]
lemma tiny_τ : r.tiny ≤ s.τ := by
 rw [Stage.τ,← Real.rpow_natCast, ← log_le_log_iff r.tiny_pos (div_pos (hr.q_pos s) (Real.rpow_pos_of_pos (hr.T_pos s) _)),hr.log_tiny s, Real.rpow_natCast,
  log_div (hr.q_pos s).ne' (pow_pos (hr.T_pos s) _).ne',hr.log_q,log_pow]
 have a:=mul_le_mul_of_nonneg_right (hr.thousand_T s) (sq_nonneg s.T)
 have b:=le_self_pow₀ (hr.T_one s) (by decide:2≠0)
 push_cast
 linarith only [a,b,log_le_sub_one_of_pos (hr.T_pos s),hr.T_one s]
lemma tax_τ : s.T^8 * s.τ ≤ s.q * r.L := by
 rw [Stage.τ,mul_comm,div_mul_eq_mul_div,
  div_le_iff₀ (pow_pos (hr.T_pos s) _),mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (hr.q_pos s).le
 exact (pow_le_pow_right₀ (hr.T_one s) (by decide:8≤100)).trans
  (le_mul_of_one_le_left (pow_nonneg (hr.T_pos s).le _) hr.one_le_L)
end Ready
end Round
end
end CurveBSD.BSD.H.Restrict
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Real SharedCat P2
variable {ι:Type} [Fintype ι] {r:Round ι}
open Filter Topology
namespace Move.Bank
variable {X:Type} [CompleteLattice X]
variable {Y:Type} [CompleteLattice Y]
variable (P:Bank X) (s:Stage r) (G:Score X → Score Y)
def dust:ℝ:=(P.set.card+1)*s.τ
lemma dust_nonneg (hr:r.Ready):0≤P.dust s:=
 mul_nonneg (by positivity) (hr.τ_nn s)
lemma τ_le_dust (hr:r.Ready):s.τ≤P.dust s:=
 le_mul_of_one_le_left (hr.τ_nn s) (le_add_of_nonneg_left (by positivity))
lemma sum_τ (hr:r.Ready) : ∑ _F∈P.set,s.τ≤P.dust s:=by
 simpa only [Finset.sum_const,nsmul_eq_mul,dust] using
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one:(P.set.card:ℝ)≤_)
   (hr.τ_nn s)
lemma hi_le_join {F} (h:F∈P.set) (j):s.hi G F j≤P.join s G j:=by
 rw [join]; exact le_iSup₂_of_le F h le_rfl
lemma join_anti (hr:r.Ready):Antitone (P.join s G):=by
 intro _ _ h
 rw [join,join]
 exact iSup₂_mono fun _ _ =>
  (s.zoom G _).antitone ((hr.threshold_mono s).monotone h)
lemma join_sum (j) (f:Y → ℝ) (hf:f ⊥≤0) (hs : ∀ x y,f (x⊔y)≤f x+f y):
  f (P.join s G j) ≤ ∑ F∈P.set,f (s.hi G F j):=by
 classical
 rw [join]
 induction P.set using Finset.induction_on with
 | empty => simpa using hf
 | @insert F t h ih =>
   rw [Finset.sum_insert h,Finset.iSup_insert]
   exact (hs _ _).trans (add_le_add le_rfl ih)
variable [MetricSpace Y] [LengthLattice Y]
lemma gap_sum (j) (x:Y):
  dirDist (P.join s G j) x ≤ ∑ F∈P.set,dirDist (s.hi G F j) x:=by
 apply P.join_sum s G j (fun y => dirDist y x)
 · simp
 · intro y z; simpa using dirDist_sup_le y z x x
lemma gap_dust (hr:r.Ready) (j) (x:Y)
  (h : ∀ F ∈ P.set, dirDist (s.hi G F j) x ≤ s.τ) :
  dirDist (P.join s G j) x≤P.dust s:=
 (P.gap_sum s G j x).trans ((Finset.sum_le_sum h).trans (P.sum_τ s hr))
section
variable (hr:r.Ready)
include hr
lemma reserve_nn:0≤P.reserve s:=by
 rw [reserve]; exact mul_nonneg (by positivity) (mul_nonneg (hr.q_pos s).le hr.L_pos.le)
lemma pay_dust {a} (h:a≤r.fee*s.T^8):
  a*P.dust s≤r.fee*P.reserve s:=by
 apply (mul_le_mul_of_nonneg_right h (P.dust_nonneg s hr)).trans
 rw [mul_assoc]
 rw [reserve,dust,mul_left_comm (s.T^8)]
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr.tax_τ s) (by positivity)) hr.fee_pos.le
lemma pay_one:P.dust s≤r.fee*P.reserve s:=
 (one_mul _).ge.trans (P.pay_dust s hr (hr.tax_one s))
lemma pay_N:10*r.N*P.dust s≤r.fee*P.reserve s:=
 P.pay_dust s hr (hr.tax_N s)
end
lemma hit_eq (G:Score X → Score Y) (f t z):
  (P.profile s G f).m z-(P.profile s G f).gap t z =
   size (P.join s G z⊓(s.zoom G f).level t)/P.target:=by
 simp only [profile,dirDist,← sub_div,sub_sub_cancel]
variable [MetricSpace X] [LengthLattice X]
namespace Good
variable {P s G} (hp:P.Good s)
include hp
lemma sound (hr:r.Ready) (G:Score X → Score Y) (f):
  (P.profile s G f).Sound:=by
 have mono:Monotone (fun a => a/P.target):=
  fun _ _ h => div_le_div_of_nonneg_right h hp.pos.le
 have j:=P.join_anti s G hr
 exact {
  mass:=mono.comp_antitone (size_mono.comp_antitone j)
  anti:=fun _ _ _ h => mono (dirDist_mono (j h) le_rfl)
  nn:=fun _ _ => div_nonneg (dirDist_nonneg ..) hp.pos.le
  le:=fun _ _ => mono (dirDist_le_size ..)
  mono:=fun h _ => mono (dirDist_mono le_rfl ((s.zoom G f).antitone h))
  hit:=fun _ _ _ h => by
   dsimp only
   rw [hit_eq,hit_eq]
   exact mono (size_mono (inf_le_inf (j h) le_rfl))
 }
lemma charge (hr:r.Ready) {k:ℝ} (hk:k≤1000):
  k*r.fee*P.reserve s≤r.ε*P.target:=by
 have:=hp.pos
 have:=P.reserve_nn s hr
 have:=hr.fee_pos
 linear_combination r.fee*P.reserve s*hk+1000*r.fee*hp.card +
  1000*P.target*hr.fee_overhead
variable [CompleteSpace Y]
lemma sum_le (hr:r.Ready) (ht:s.Tails G) {j:ℝ} (hj : |j| ≤ log r.L):
  ∑ F∈P.set,size (s.hi G F j)≤P.reserve s:=by
 apply (Finset.sum_le_sum (fun _ hF => ht.mass (hp.std hF) hj)).trans
 rw [Finset.sum_const,nsmul_eq_mul,reserve]
 exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
  (mul_nonneg (hr.q_pos s).le hr.L_pos.le)
lemma size_le (hr:r.Ready) (ht:s.Tails G) {j:ℝ} (hj : |j| ≤ log r.L):
  size (P.join s G j)≤P.reserve s:=by
 apply le_trans _ (hp.sum_le hr ht hj)
 simpa using P.gap_sum s G j ⊥
lemma predict_gap (hr:r.Ready) (ht:s.Tails G) {j:ℝ} (hj : |j| ≤ log r.L) {f:Score X}
  (lo:Score.const (- (r.N:ℝ))≤f) (hi:f≤Score.const r.N) {u:ℝ}
  (h : ∀ F ∈ P.set, u ≤ s.pred F f - r.tol) :
  dirDist (P.join s G j) ((s.zoom G f).level u)≤P.dust s:=by
 apply P.gap_dust s G hr
 intro F hF
 exact (dirDist_mono le_rfl ((s.zoom G f).antitone (h F hF))).trans
  (ht.prediction (hp.std hF) lo hi hj).1
lemma terminal (hr:r.Ready) (ht:s.Tails G) {f:Score X}
  (lo : 0 ≤ f) (hi : f ≤ Score.const 1) (h : ∀ F ∈ P.set, 1-r.fee ≤ s.pred F f)
  (j:ℝ) (hj : |j| ≤ log r.L) (u:ℝ) (hu:u+r.ε≤1):
  (P.profile s G f).gap u j≤r.ε:=by
 simp only [profile,div_le_iff₀ hp.pos]
 apply le_trans _ (hp.charge hr (by norm_num:(1:ℝ)≤1000))
 rw [one_mul]
 refine (hp.predict_gap hr ht hj
  ((Score.const_mono (neg_nonpos.mpr hr.N_pos.le)).trans lo)
  (hi.trans (Score.const_mono hr.one_le_N)) ?_).trans (P.pay_one s hr)
 intro F hF
 linarith only [h F hF,hu,r.ε_pos,hr.fee_small,hr.tol_fee]
end Good
end Move.Bank
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {s:Stage r}
omit [CompleteSpace X] in
lemma Stage.Standard.bounded {F:Score X} (hF:s.Standard F):
  F.Bounded:=⟨0,1,hF.lo,hF.hi⟩
lemma Stage.Standard.pred_lb (hr:r.Ready) {F:Score X} (hF:s.Standard F)
  {f : Score X} (hf : f.Bounded) {a : ℝ} (ha : Score.const a ≤ f) : a ≤ s.pred F f := by
 rw [Stage.pred,le_div_iff₀ (mul_pos hr.W_pos (hr.m_pos s)), ← hF.trace,
  ← Score.const_inner,Score.inner_comm F]
 exact Score.inner_mono (Score.Bounded.const _).l2 hf.l2 hF.bounded.l2 ha hF.lo
namespace Move.Bank.Good
variable {G:Score X → Score Y} {P:Bank X}
variable {V:Type} {e:Primary.Effects X V}
private lemma order_step (hr:r.Ready) (ht:Trusted s e G) (hp:P.Good s)
  {j:ℝ} (hj : |j| ≤ log r.L) (f p:Score X) (hf:f.Bounded) {a:ℝ}
  (ha : - (r.N:ℝ)≤a) (lo:Score.const a≤p) (hi:p≤Score.const r.N)
  (t u:ℝ) (h:t≤u+(a-r.tol)):
  dirDist (P.join s G j) ((s.zoom G (f+p)).level t) ≤
   dirDist (P.join s G j) ((s.zoom G f).level u)+P.dust s:=by
 have hb:p.Bounded:=⟨_,_,lo,hi⟩
 rw [ht.add hf hb]
 apply (dirDist_mono le_rfl (Score.inf_le_level_add h)).trans
 rw [dirDist_inf]
 refine add_le_add le_rfl ((dirDist_mono inf_le_left le_rfl).trans ?_)
 exact hp.predict_gap hr ht.tails hj ((Score.const_mono ha).trans lo) hi
  (fun F hF => sub_le_sub_right ((hp.std hF).pred_lb hr hb lo) _)
lemma order (hr:r.Ready) (ht:Trusted s e G) (hp:P.Good s)
  {j:ℝ} (hj : |j| ≤ log r.L) {f g:Score X} (lo:0≤f) (hi:g≤Score.const 1)
  (h:f≤g) (hc : ∀ t,IsComplemented (f.strict t)) (t:ℝ):
  dirDist (P.join s G j) ((s.zoom G g).level t) ≤
   dirDist (P.join s G j) ((s.zoom G f).level (t+r.ε))+2*r.N*P.dust s:=by
 obtain ⟨k,p,h0,hN,hk,hstep⟩:=Score.exists_path
  ((Score.hasOpp_iff_strict f).mpr hc) h (r.N+1) (a:=0) lo hi
  (one_div_pos.mpr hr.N_pos).le (by
   push_cast
   rw [add_mul,mul_one_div_cancel hr.N_pos.ne']; simp)
 have h1:1/(r.N:ℝ)≤(r.N:ℝ):=
  hr.one_div_fee.trans <| hr.fee_le.trans <| r.ε_lt.le.trans hr.one_le_N
 have hg:g.Bounded:=⟨0,_,lo.trans h,hi⟩
 have kb (i):(k i).Bounded:=
  let ⟨_,a,_,ha⟩:=hg.shift (1/(r.N:ℝ))
  ⟨0,a,lo.trans (hk i).1,(hk i).2.trans ha⟩
 let u (i:ℕ):=t+r.ε-i*r.tol
 have ind (i:ℕ):
   dirDist (P.join s G j) ((s.zoom G (k i)).level (u i)) ≤
    dirDist (P.join s G j) ((s.zoom G f).level (t+r.ε))+i*P.dust s:=by
  induction i with
  | zero => simp [u,h0]
  | succ i ih =>
    rw [← (hstep i).2.2]
    refine (hp.order_step hr ht hj (k i) (p i) (kb i) (a:=0)
     (neg_nonpos.mpr hr.N_pos.le) (hstep i).1
     ((hstep i).2.1.trans (Score.const_mono h1)) _ (u i) ?_).trans ?_
    · dsimp [u]; push_cast; exact le_of_eq (by ring)
    · rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc]
      exact add_le_add ih le_rfl
 have he:g=k (r.N+1)+Score.const (-(1/(r.N:ℝ))):=by
  rw [hN,Score.add_const]
  apply Score.ext; intro a
  simp
 rw [he]
 refine (hp.order_step hr ht hj _ _ (kb _) (neg_le_neg h1) le_rfl
  (Score.const_mono ?_) t (u (r.N+1)) ?_).trans <| (add_le_add (ind _) le_rfl).trans ?_
 · exact le_trans (neg_nonpos.mpr (one_div_pos.mpr hr.N_pos).le) hr.N_pos.le
 · dsimp [u]
   push_cast
   linarith only [hr.tol_mul_N,hr.tol_fee,hr.fee_small,hr.one_div_fee,r.ε_pos]
 · rw [add_assoc, ← add_one_mul]
   push_cast
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hr.thousand_N])
    (P.dust_nonneg s hr))
open MeasureTheory
private lemma int_loss {f:Score Y} (hf:f.L2) (y:Y) (a:ℝ):
  Integrable (fun x => (max (a-x) 0)^2) (f.restrict y).law:=by
 have h:=((memLp_const a).sub (hf.restrict y)).sup (memLp_const 0)
 simp_rw [sq]; exact h.integrable_mul h
private lemma area {μ:Measure ℝ} {a:ℝ} (h:Integrable (fun x => (max (a-x) 0)^2) μ):
  ENNReal.ofReal (∫ x,(max (a-x) 0)^2 ∂μ) =
   ∫⁻ t:ℝ in Set.Ioi 0,μ {x | t<(max (a-x) 0)^2}:=by
 have n:=Eventually.of_forall (f:=ae μ) (fun x => sq_nonneg (max (a-x) 0))
 exact (ofReal_integral_eq_lintegral_ofReal h n).trans
  (lintegral_eq_lintegral_meas_lt μ n h.aestronglyMeasurable.aemeasurable)
private lemma deficit (f:Score Y) (y:Y) (b:ℝ):
  ((f.restrict y).law (Set.Iio b)).toReal=dirDist y (f.level b):=by
 rw [← Measure.real,← Set.compl_Ici,measureReal_compl measurableSet_Ici,
  Score.law_univ,Score.law_Ici,Score.level_restrict,dirDist,inf_comm]
 rfl
omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma loss_join (P:Bank X) (s:Stage r) (G:Score X → Score Y)
  {f:Score Y} (hf:f.L2) (j a:ℝ):
  ∫ x,(max (a-x) 0)^2 ∂(f.restrict (P.join s G j)).law ≤
   ∑ F∈P.set, ∫ x,(max (a-x) 0)^2 ∂(f.restrict (s.hi G F j)).law:=by
 have h:=fun F (_:F∈P.set) => int_loss hf (s.hi G F j) a
 rw [← integral_finsetSum_measure h]
 apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun x => sq_nonneg _))).mp
 rw [area (int_loss hf _ _),area (integrable_finsetSum_measure.mpr h)]
 apply setLIntegral_mono' measurableSet_Ioi
 intro t ht
 have e:{x | t<(max (a-x) 0)^2}=Set.Iio (a - √t):=by
  ext x; rw [Set.mem_ofPred, ← sqrt_lt (le_of_lt ht) (le_max_right ..),
   lt_max_iff,or_iff_left (not_lt_of_ge (sqrt_nonneg _)),lt_sub_comm]; rfl
 rw [e,Measure.finsetSum_apply, ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
  (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)),
  ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
 simp_rw [deficit]
 exact P.gap_sum ..
lemma loss (hr:r.Ready) (ht:s.Tails G) (hp:P.Good s)
  {j:ℝ} (hj : |j| ≤ log r.L) {f:Score X} {a:ℝ}
  (ha : -(r.N:ℝ)≤a) (lo:Score.const a≤f) (hi:f≤Score.const r.N)
  (hl:(s.zoom G f).L2):
  ∫ x,(max (a-x) 0)^2 ∂((s.zoom G f).restrict (P.join s G j)).law≤r.ε*P.target:=by
 apply (loss_join P s G hl j a).trans
 have pred:=fun F hF => ht.prediction (hp.std (F:=F) hF)
  ((Score.const_mono ha).trans lo) hi hj
 apply le_trans _ (hp.charge hr (by norm_num:(2:ℝ)≤1000))
 calc
  _ ≤ ∑ F∈P.set,(s.τ+r.tol*size (s.hi G F j)):=by
   refine Finset.sum_le_sum fun F hF => le_trans ?_ (pred F hF).2.2
   refine integral_mono (int_loss hl _ _) (int_loss hl _ _) fun _ => ?_
   gcongr
   exact (hp.std hF).pred_lb hr (show f.Bounded from ⟨_,_,lo,hi⟩) lo
  _≤_:=by
   rw [Finset.sum_add_distrib, ← Finset.mul_sum,mul_assoc,two_mul]
   exact add_le_add ((P.sum_τ s hr).trans (P.pay_one s hr)) (mul_le_mul hr.tol_fee
    (hp.sum_le hr ht hj) (Finset.sum_nonneg fun _ _ => size_nonneg _) hr.fee_pos.le)
end Move.Bank.Good
end CurveBSD.BSD.H.Restrict
end
namespace CurveBSD.BSD.H.Restrict
section
open Real SharedCat P2 Primary
variable {ι:Type} [Fintype ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V:Type}
namespace Move
open MeasureTheory
variable {s:Stage r} {e:Effects X V} {G:Score X → Score Y}
variable {M:ℝ} {i:WithBot ι} {d:ℝ} {P Q:Bank X} {f g:Score X}
namespace Ledger
variable (A:Ledger s e G M)
lemma finite_join (j)
  (h : ∀ F∈Q.set,A.finite (s.hi G F j)):A.finite (Q.join s G j):=by
 classical
 rw [Bank.join]
 generalize Q.set=u at *
 induction u using Finset.induction_on with
 | empty => simpa using A.bot
 | @insert F u _ ih =>
   rw [Finset.iSup_insert]
   exact A.sup (h F (Finset.mem_insert_self ..)) (ih (fun _ hg =>
    h _ (Finset.mem_insert_of_mem hg)))
lemma telescope (j) (x:Y) (hx:A.finite x)
  (K d:ℝ) (b:Score X → ℝ)
  (hf : ∀ F∈Q.set,A.finite (s.hi G F j))
  (h : ∀ F∈Q.set, ∀ y,A.finite y → x≤y →
   K * (A.cost (y⊔s.hi G F j)-A.cost y)≤d*dirDist (s.hi G F j) y+b F):
  K * (A.cost (x⊔Q.join s G j)-A.cost x) ≤
   d*dirDist (Q.join s G j) x + ∑ F∈Q.set,b F:=by
 classical
 rw [Bank.join]
 generalize Q.set=u at *
 induction u using Finset.induction_on with
 | empty => simp
 | @insert F u hF ih =>
   rw [Finset.iSup_insert,Finset.sum_insert hF,dirDist_sup,sup_comm (s.hi G F j),
    ← sup_assoc]
   have hf':=fun g hg => hf g (Finset.mem_insert_of_mem hg)
   have hu:=A.finite_join (Q:=⟨u,0⟩) j hf'
   rw [Bank.join] at hu
   dsimp only at hu
   have a:=ih hf' (fun g hg => h g (Finset.mem_insert_of_mem hg))
   have c:=h F (Finset.mem_insert_self ..) _ (A.sup hx hu) le_sup_left
   linear_combination a+c
lemma cheap_join (hQ:Q.Good s)
  (h : ∀ F∈Q.set,e.cheap F (M*r.tiny)) (j):
  A.finite (Q.join s G j)∧A.cost (Q.join s G j)≤(Q.set.card:ℝ)*r.tiny:=by
 have hh:=fun F hF => A.cheap (hQ.std hF).lo (hQ.std hF).hi (h F hF) (s.threshold j)
 have hf:=fun F hF => (hh F hF).1
 refine ⟨A.finite_join j hf, ?_⟩
 have hz:=A.telescope j ⊥ A.bot 1 0 (fun _ => r.tiny) (Q:=Q) hf (by
  intro F hF y hy _
  simp only [zero_mul,zero_add,one_mul]
  rw [sub_le_iff_le_add']
  exact (le_add_of_nonneg_right (A.nonneg (A.inf hy (hf F hF)))).trans <|
   (A.submod hy (hf F hF)).trans (add_le_add le_rfl (hh F hF).2))
 simpa [A.zero] using hz
end Ledger
lemma mean_le_const {f:ℝ → ℝ} (hf:IntervalIntegrable f volume 0 1) {b:ℝ}
  (h : ∀ t∈Set.Icc 0 1,f t≤b):
  (∫ t in (0:ℝ)..1,f t)≤b:=by
 simpa using intervalIntegral.integral_mono_on zero_le_one hf intervalIntegrable_const h
lemma gap_integrable (y:Y) (g:Score Y) {p:ℝ → ℝ} (hp:Monotone p):
  IntervalIntegrable (fun t => dirDist y (g.level (p t))) volume 0 1:=
 Monotone.intervalIntegrable (fun _ _ h => dirDist_mono le_rfl (g.antitone (hp h)))
lemma ramp_mono (a:ℝ) {d:ℝ} (h:0<d):Monotone (fun t => a+d*t):=
 fun _ _ h' => add_le_add le_rfl (mul_le_mul_of_nonneg_left h' h.le)
namespace Switch
variable (hw:Switch s e M i d P Q f g)
include hw
variable (A:Ledger s e G M)
lemma d_pos (hr:r.Ready):0<d:=
 (one_div_pos.mpr hr.N_pos).trans_le hw.d_lo
lemma rate_test (hr:r.Ready):(1-r.fee)/d≤r.N:=by
 rw [div_le_iff₀ (hw.d_pos hr),mul_comm]
 exact (sub_le_self _ hr.fee_pos.le).trans ((div_le_iff₀ hr.N_pos).mp hw.d_lo)
lemma new_one_finite {F} (hF:F∈Q.set) {j:ℝ} (hj : |j| ≤ log r.L):
  A.finite (s.hi G F j):=
 (A.high (hw.new.std hF) (hw.new_price F hF) hj).1
lemma new_finite {j:ℝ} (hj : |j| ≤ log r.L):A.finite (Q.join s G j):=
 A.finite_join j fun _ hF => hw.new_one_finite A hF hj
lemma test_cheap (u):
  A.finite ((s.zoom G f).level u)∧A.cost ((s.zoom G f).level u)≤r.tiny:=
 A.cheap hw.old_test.1 hw.old_test.2.1 hw.old_test.2.2 u
variable [CompleteSpace X] [CompleteSpace Y]
variable (hr:r.Ready) (ht:Trusted s e G)
include hr ht
lemma new_lower {F} (hF:F∈Q.set) {j:ℝ} (hj : |j| ≤ log r.L) {y:Y}
  (hy : A.finite y) (hy' : y ≤ s.hi G F j) :
  (1-4*r.fee)*size y-4*s.τ≤A.cost y:=by
 obtain ⟨a,ha0,ha1,ha,ha',off⟩:=hw.aux
 let x:=(s.zoom G a).level r.fee
 obtain ⟨hx,cx⟩:A.finite x∧A.cost x≤r.tiny:=A.cheap ha0 ha1 ha r.fee
 have hp {b:Score X} (lo:0≤b) (hi:b≤Score.const 1):=
  ht.tails.prediction (hw.new.std hF)
   ((Score.const_mono (neg_nonpos.mpr hr.N_pos.le)).trans lo)
   (hi.trans (Score.const_mono hr.one_le_N)) hj
 have dist:size y-s.τ≤dirDist y x:=by
  rw [dirDist,sub_le_sub_iff_left]
  refine (size_mono (inf_le_inf hy' ((s.zoom G a).antitone ?_))).trans (hp ha0 ha1).2.1
  linarith only [ha' F hF,hr.tol_fee]
 have q0:=hr.less_fee
 let q:=1-r.fee
 let h:=1-3*r.fee
 have h0:0<h:=by dsimp [h]; linarith only [hr.ε4,hr.fee_le,r.ε_pos]
 have reb:=A.rebate hx hy off q0.le r.fee h0 s.τ (by
  rintro a' b ⟨rfl,lo,hi,hb⟩
  rw [dirDist_self,zero_add]
  refine mean_le_const (gap_integrable _ _ (ramp_mono _ h0)) ?_
  intro t ht'
  refine (dirDist_mono hy' ((s.zoom G b).antitone ?_)).trans (hp lo hi).1
  apply (add_le_add le_rfl (mul_le_of_le_one_right h0.le ht'.2)).trans
  dsimp [h]; linarith only [hb F hF,hr.tol_fee])
 have q1:q≤1:=sub_le_self _ hr.fee_pos.le
 have qh1:q*h≤1:=
  (mul_le_of_le_one_left h0.le q1).trans (sub_le_self _ (mul_nonneg (by norm_num) hr.fee_pos.le))
 have qh0:1-4*r.fee≤q*h:=by
  dsimp [q,h]; linear_combination 3*(sq_nonneg r.fee)
 change _≤_-q*_ at reb
 have:0<q:=q0
 have tn : 0 ≤ s.τ := hr.τ_nn s
 have:=size_nonneg y
 have d:=A.nonneg (A.sup hx hy)
 have e':=A.nonneg (A.inf hx hy)
 have b:=hr.tiny_τ s
 linear_combination reb+d+e'+cx+q*h*dist+size y*qh0 +
  2*s.τ*qh1+q*b+b+s.τ*q1
lemma new_one_increment {F} (hF:F∈Q.set) {j:ℝ} (hj : |j| ≤ log r.L) {x:Y} (hx:A.finite x):
  A.cost (x⊔s.hi G F j)-A.cost x ≤
   dirDist (s.hi G F j) x+(6*r.fee*size (s.hi G F j)+6*s.τ):=by
 obtain ⟨hf,upper⟩:=A.high (hw.new.std hF) (hw.new_price F hF) hj
 have sub:=A.submod hx hf
 have lower:=hw.new_lower A hr ht hF hj (A.inf hx hf) inf_le_right
 have hs:size (x⊓s.hi G F j)≤_:=size_mono inf_le_right
 have:=hr.fee_pos
 rw [dirDist,inf_comm]
 linear_combination upper+sub+lower+4*r.fee*hs
lemma new_increment {j:ℝ} (hj : |j| ≤ log r.L) {x:Y} (hx:A.finite x):
  A.cost (x⊔Q.join s G j)-A.cost x ≤
   dirDist (Q.join s G j) x+12*r.fee*Q.reserve s:=by
 have hd:=A.telescope j x hx 1 1 (fun F => 6*r.fee*size (s.hi G F j)+6*s.τ)
  (fun _ hF => hw.new_one_finite A hF hj) (by
   intros F hF y hy _
   rw [one_mul,one_mul]
   exact hw.new_one_increment A hr ht hF hj hy)
 rw [one_mul,one_mul,Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hd
 have hs:=hw.new.sum_le hr ht.tails hj
 have hb:=(Q.sum_τ s hr).trans (Q.pay_one s hr)
 have:=hr.fee_pos
 linear_combination hd+6*r.fee*hs+6*hb
lemma after_price {j:ℝ} (hj : |j| ≤ log r.L) (u):
  A.cost ((s.zoom G f).level u⊔Q.join s G j) ≤
   (∫ t in (0:ℝ)..1,dirDist (Q.join s G j) ((s.zoom G g).level (u+d*t+r.ε))) +
   20*r.fee*Q.reserve s:=by
 let x:=(s.zoom G f).level u
 let y:=Q.join s G j
 let m := ∫ t in (0:ℝ)..1,dirDist y ((s.zoom G g).level (u+d*t+r.ε))
 have m0 : 0 ≤ m := intervalIntegral.integral_nonneg zero_le_one fun _ _ => dirDist_nonneg ..
 change A.cost (x ⊔ y) ≤ m + _
 obtain ⟨hx,cx⟩:A.finite x∧A.cost x≤r.tiny:=hw.test_cheap A u
 have hy:A.finite y:=hw.new_finite A hj
 have hd:=hw.d_pos hr
 have reb:=A.rebate hx hy hw.test (div_pos hr.less_fee hd).le u hd
  (m+2*r.N*Q.dust s) (by
   rintro a b ⟨rfl,hle,hi⟩
   rw [dirDist_self,zero_add]
   have h1:=gap_integrable y (s.zoom G b) (ramp_mono u hd)
   have h2:=gap_integrable y (s.zoom G g) ((ramp_mono u hd).add_const r.ε)
   have h3:=intervalIntegral.integral_mono_on zero_le_one h1
    (h2.add intervalIntegrable_const) (fun t _ =>
     hw.new.order hr ht hj hw.nonneg hi hle hw.comp _)
   rw [intervalIntegral.integral_add h2 intervalIntegrable_const] at h3
   simpa using h3)
 rw [mul_sub, ← mul_assoc,div_mul_cancel₀ _ hd.ne'] at reb
 have inc:=hw.new_increment A hr ht hj (A.inf hx hy)
 change A.cost (x⊓y⊔y)-_≤dirDist y _+_ at inc
 rw [sup_eq_right.mpr inf_le_right,show dirDist y (x⊓y)=dirDist y x from
  (inf_comm x y).symm ▸ dirDist_inf_of_le x (le_refl y)] at inc
 have hs:=(dirDist_le_size y x).trans (hw.new.size_le hr ht.tails hj)
 have hb:=(hr.tiny_τ s).trans (Q.τ_le_dust s hr)
 have h1:=cx.trans (hb.trans (Q.pay_one s hr))
 have h2:=mul_le_mul (hw.rate_test hr) hb r.tiny_pos.le hr.N_pos.le
 have h3:=Q.pay_N s hr
 have nn:=mul_nonneg hr.N_pos.le (Q.dust_nonneg s hr)
 have:=hr.fee_pos
 linear_combination reb+inc+r.fee*hs+r.fee*m0+2*r.fee*nn +
  h1+h2+6*h3+57*nn
end Switch
end Move
end
section
open Real SharedCat P2 Primary
variable {ι:Type} [Fintype ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V:Type}
namespace Move
open MeasureTheory
variable {s:Stage r} {e:Effects X V} {G:Score X → Score Y}
variable {M:ℝ} {i:WithBot ι} {d:ℝ} {P Q:Bank X} {f g:Score X}
namespace Switch
variable (hw:Switch s e M i d P Q f g)
include hw
variable (A:Ledger s e G M)
lemma old_one {F} (hF:F∈P.set) (k):
  A.finite (s.hi G F k)∧A.cost (s.hi G F k)≤r.tiny:=
 A.cheap (hw.old.std hF).lo (hw.old.std hF).hi (hw.old_price F hF) (s.threshold k)
lemma old_finite (k):A.finite (P.join s G k):=
 A.finite_join k fun _ hF => (hw.old_one A hF k).1
variable [CompleteSpace X] [CompleteSpace Y]
variable (hr:r.Ready) (ht:Trusted s e G)
include hr ht
lemma sale_one {j k : ℝ} (hj : |j| ≤ log r.L) (hjk : r.ε ≤ k - j) (hk : k - j ≤ s.T^2)
  {x:Y} (hx:A.finite x) (hx':Q.join s G j≤x) {F} (hF:F∈P.set):
  s.K i*(A.cost (x⊔s.hi G F k)-A.cost x) ≤
   -((1-5*r.ε)*(k-j))*dirDist (s.hi G F k) x+4*s.K i*s.τ:=by
 let y:=s.hi G F k
 obtain ⟨hy,cy⟩:A.finite y∧A.cost y≤r.tiny:=hw.old_one A hF k
 let h:=s.threshold k-s.raised j
 let q:=(1-4*r.ε)*s.v i
 have h0:0<h:=sub_pos.mpr (hr.raised_lt s hjk)
 have q0:0<q:=mul_pos hr.ε4 (hr.v_pos s i)
 have reb:=A.rebate hx hy (hw.raise F hF) q0.le (s.raised j) h0 s.τ (by
  rintro a b ⟨rfl,ha,F',hF',hc⟩
  conv_rhs => rw [← add_zero s.τ]
  apply add_le_add
  · exact (dirDist_mono le_rfl ((Q.hi_le_join s G hF' j).trans hx')).trans
     (ht.tails.cover ha (hw.new.std hF') hc hj)
  · refine mean_le_const (gap_integrable _ _ (ramp_mono _ h0)) ?_
    intro t ht'
    apply le_of_eq
    apply dirDist_of_le
    apply (s.zoom G _).antitone
    exact (add_le_add le_rfl (mul_le_of_le_one_right h0.le ht'.2)).trans
     (add_sub_cancel ..).le)
 change _≤_-q*_ at reb
 have hv : q ≤ s.v i :=
  mul_le_of_le_one_left (hr.v_pos s i).le (sub_le_self _ (mul_nonneg (by norm_num) r.ε_pos.le))
 have q1:=hv.trans (hr.v_one s i)
 have qh:q*h≤1:=
  (mul_le_mul_of_nonneg_right hv h0.le).trans (hr.fee_raise s i hk)
 have t:=hr.tiny_τ s
 have qt:=mul_le_mul q1 t r.tiny_pos.le zero_le_one
 have tn : 0 ≤ s.τ := hr.τ_nn s
 have sale:A.cost (x⊔y)-A.cost x ≤
   -(q*h)*dirDist y x+4*s.τ:=by
  have cn:=A.nonneg (A.inf hx hy)
  linear_combination reb+cn+cy+t+qt+s.τ*qh+tn
 have rate:=hr.rebate_raise s i hjk
 change _≤_*q*h at rate
 have:=hr.K_pos s i
 have:=dirDist_nonneg y x
 linear_combination s.K i*sale+dirDist y x*rate
lemma sale {j k : ℝ} (hj : |j| ≤ log r.L) (hjk : r.ε ≤ k - j) (hk : k - j ≤ s.T^2)
  {x:Y} (hx:A.finite x) (hx':Q.join s G j≤x):
  s.K i*(A.cost (x⊔P.join s G k)-A.cost x) ≤
   -((1-5*r.ε)*(k-j))*dirDist (P.join s G k) x+4*s.K i*P.dust s:=by
 apply (A.telescope k x hx _ _ (fun _ => 4*s.K i*s.τ) (Q:=P)
  (fun _ hF => (hw.old_one A hF k).1)
  (fun _ hF _ hy hy' => hw.sale_one A hr ht hj hjk hk hy (hx'.trans hy') hF)).trans
 rw [← Finset.mul_sum]
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.sum_τ s hr)
  (mul_nonneg (by norm_num) (hr.K_pos s i).le))
open Cascade
lemma sale_many {z:ℝ} (hz : |z| ≤ log r.L)
  {h} (hh : r.ε ≤ h) (n : ℕ) (hn : h*n ≤ s.T^2)
  {x:Y} (hx:A.finite x) (hx':Q.join s G z≤x) (y:Y):
  (1-5*r.ε)*right z h n (fun t => dirDist (P.join s G t) y) ≤
   s.K i*A.cost x+4*s.K i*n*P.dust s +
   (1-5*r.ε)*(h*n)*dirDist x y:=by
 induction n generalizing x with
 | zero =>
   simpa [right] using mul_nonneg (hr.K_pos s i).le (A.nonneg hx)
 | succ n ih =>
   push_cast at hn ⊢
   have hh':=r.ε_pos.trans_le hh
   let t:=z+h*(n+1)
   have e:t-z=h*(n+1):=add_sub_cancel_left ..
   have low:r.ε≤t-z:=by
    rw [e]
    exact hh.trans
     (le_mul_of_one_le_right hh'.le (le_add_of_nonneg_left (by positivity)))
   let x':=x⊔P.join s G t
   have k:A.finite x':=A.sup hx (hw.old_finite A _)
   have p:=ih (by linarith) k (hx'.trans le_sup_left)
   have sold:=hw.sale A hr ht hz low (e.le.trans hn) hx hx'
   rw [e] at sold
   have tri:=dirDist_triangle x' x y
   rw [show dirDist x' x=dirDist (P.join s G t) x by
    unfold x'; rw [sup_comm]; exact dirDist_sup_of_le _ le_rfl] at tri
   have tri':=dirDist_triangle (P.join s G t) x y
   have:=hr.ε5
   rw [right_succ]
   linear_combination p+sold+(1-5*r.ε)*h*n*tri+(1-5*r.ε)*h*tri'
lemma spend {z h n} (k:Profile.Test r.ε (log r.L) z h n)
  (y:Y) (hy:A.finite y) (m:ℝ)
  (start : A.cost (y ⊔ Q.join s G z) ≤ m + 20*r.fee * Q.reserve s) :
  (1-5*r.ε)*right z h n (fun t => dirDist (P.join s G t) y/P.target) ≤
   m/Q.target+r.ε:=by
 have hx:=A.sup hy (hw.new_finite A k.window)
 have kn:=k.count.trans (hr.window_T s)
 have span : h*n ≤ s.T^2 := by
  rw [sq]
  exact mul_le_mul (k.hi.trans (hr.window_T s)) kn (by positivity) (hr.T_pos s).le
 have sale:=hw.sale_many A hr ht k.window k.lo n span hx le_sup_right y
 have dist:dirDist (y⊔Q.join s G z) y≤Q.reserve s:=by
  rw [sup_comm,dirDist_sup_of_le _ le_rfl]
  exact (dirDist_le_size ..).trans (hw.new.size_le hr ht.tails k.window)
 have factor : (1-5*r.ε) * (h*n) ≤ s.K i * r.fee :=
  (mul_le_of_le_one_left (mul_nonneg (r.ε_pos.le.trans k.lo) (by positivity))
   (sub_le_self _ (mul_nonneg (by norm_num) r.ε_pos.le))).trans
   (span.trans (hr.T_sq_fee s i))
 have cost:=mul_le_mul factor dist (dirDist_nonneg ..)
  (mul_nonneg (hr.K_pos s i).le hr.fee_pos.le)
 have dust:=P.pay_dust s hr (hr.tax_qty s i kn)
 have o:=hw.old.charge hr (by norm_num:(2:ℝ)≤1000)
 rw [hw.ratio] at o
 have p:=hw.new.charge hr (by norm_num:(42:ℝ)≤1000)
 simp_rw [div_eq_inv_mul _ P.target,right_mul]
 rw [← div_eq_inv_mul, ← mul_div_assoc,div_le_iff₀ hw.old.pos, add_mul,hw.ratio,mul_comm (s.K i), ← mul_assoc,div_mul_cancel₀ _ hw.new.pos.ne']

 have:=hr.K_pos s i
 linear_combination sale+s.K i*start+cost+dust+o/2+s.K i*p/2
lemma step:Profile.Step (P.profile s G f) (Q.profile s G g) r.ε (log r.L) d:=by
 obtain ⟨C⟩:=ht.ledgers M hw.pos
 refine ⟨hw.old.sound hr G f,hw.d_pos hr,fun z h n k => ?_,fun z h n k u => ?_⟩
 · have b:=hw.new_increment C hr ht k.window C.bot
   rw [C.zero,sub_zero,dirDist_bot] at b
   have start : C.cost (⊥ ⊔ Q.join s G z) ≤ size (Q.join s G z) + 20*r.fee * Q.reserve s :=
    b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right (by norm_num) hr.fee_pos.le) (Q.reserve_nn s hr)))
   simpa only [Bank.profile,dirDist_bot] using hw.spend C hr ht k ⊥ C.bot _ start
 · simp only [Bank.profile,intervalIntegral.integral_div]
   exact hw.spend C hr ht k _ (hw.test_cheap C u).1 _ (hw.after_price C hr ht k.window u)
end Switch
end Move
end
end CurveBSD.BSD.H.Restrict
section
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory
open scoped NNReal
open Filter Filter Topology
namespace BSD.H2
open CAT
variable {P:Places} {G H K:Rig}
variable {c:ℝ} {A B:G}
lemma Raw.Embedding.map_test {X:Raw G} {Y:Raw H}
  {F:G ⥤ H} [F.Additive] [F.Braided] (f:X.Embedding Y F c)
  (m:Test A):
  f.map (m.eval X)=((m.rescale c).map F).eval Y:=
 m.naturality F c f.map f.map_zero f.map_shift f.map_act f.map_blk f.map_ten
namespace HeightSystem.Embedding
variable {S:HeightSystem P G} {T:HeightSystem P H} (f:S.Embedding T c)
lemma pos (f:S.Embedding T c):0<c:=f.gen.pos
@[simp] theorem J_map (x:S.gen.pt A) (v) (z:(S.loc v).pt A):
  (T.solar _ v).J (f.gen.map x) ((f.loc v).map z)=c^2*(S.solar A v).J x z:=by
 have eq (t):T.solar _ v (scale t (f.gen.map x)) =
   (f.loc v).map (S.solar A v (scale t x)):=by simp
 apply le_antisymm
 · apply Solar.J_le _ _ _ (c^2*(dist 0 z^2/2))
   intro t ht
   rw [eq,Raw.Embedding.pair_map,mul_left_comm t, ← mul_add]
   exact mul_le_mul_of_nonneg_left ((S.solar A v).pair_le_J ht x z) (sq_nonneg _)
 · apply Solar.le_J _ _ _ 0
   intro t ht
   rw [add_zero,eq,Raw.Embedding.pair_map,mul_left_comm t]
   exact mul_le_mul_of_nonneg_left ((S.solar A v).J_le_pair ht x z) (sq_nonneg _)
@[simp] theorem defect_map (v) (x y:S.gen.pt A):
  (T.solar _ v).defect (f.gen.map x) (f.gen.map y) =
   c^2*(S.solar A v).defect x y:=by
 rw [Solar.defect,Solar.defect,T.solar_apply, ← f.map_R,J_map,Raw.Embedding.pair_map,
  ← mul_sub]
 rfl
@[simp] theorem Q_map (u) (x y:S.gen.pt A):
  T.Q u (f.gen.map x) (f.gen.map y)=c^2*S.Q u x y:=by
 simp only [Q,defect_map,Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
end HeightSystem.Embedding
namespace HSystem
structure Embedding (S:HSystem P G) (T:HSystem P H) (c:ℝ)
  extends HeightSystem.Embedding S.toSystem T.toSystem c where
 h_le {A:G} (x:S.gen.pt A):T.h (gen.map x)≤(c^2).toNNReal•S.h x
namespace Embedding
variable {S:HSystem P G} {T:HSystem P H} (f:S.Embedding T c)
include f in
lemma sq_ne:(c^2).toNNReal≠0:=
 (Real.toNNReal_pos.mpr (pow_pos f.pos _)).ne'
@[simp] theorem h_map (x:S.gen.pt A):T.h (f.gen.map x)=(c^2).toNNReal•S.h x:=by
 apply S.minimal_scaled _ f.sq_ne (fun x => T.h (f.gen.map x)) f.h_le
 · intros; simp
 · intro u B y m
   rw [Cost.nn_smul_coe (sq_nonneg c), ← f.Q_map,f.gen.map_test]
   exact T.maximal.bound ..
lemma h_map_finite (x:S.gen.pt A):T.h (f.gen.map x)≠⊤ ↔ S.h x≠⊤:=by
 rw [h_map,ne_eq,Cost.smul_eq_top]
 simp [f.sq_ne]
abbrev refl (S:HSystem P G):S.Embedding S 1 where
 toEmbedding := .refl _
 h_le x:=by
  change S.h x≤_
  simp
abbrev trans {U:HSystem P K} {d s:ℝ} (g:T.Embedding U d) (h:s=d*c):
  S.Embedding U s where
 toEmbedding:=f.toEmbedding.trans g.toEmbedding h
 h_le x:=by
  change U.h (g.gen.map (f.gen.map x))≤_
  rw [h_map,h_map,h,mul_pow,Real.toNNReal_mul (sq_nonneg _),mul_smul]
end Embedding
end HSystem
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Bundles
open H2
open CategoryTheory MonoidalCategory
variable {P:H2.Places} {R:Rig} (S:HSystem P R)
variable {A B C:R}
structure Refs (A:R) where
 val (v:P):(S.loc v).pt A
 bound (v:P):Bound 0 (val v)
 finite:Set.Finite {v | val v≠0}
section
variable {S}
lemma Refs.ext {A:R} {a₁ a₂:Refs S A}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Refs.mk.injEq]
 exact h1
end
namespace Refs
variable {S}
instance:CoeFun (Refs S A) (fun _ => ∀ v:P,(S.loc v).pt A):=⟨val⟩
instance:Zero (Refs S A):=⟨⟨fun _ => 0,fun _ => .refl _,by simp⟩⟩
@[simp] lemma zero_apply (v:P):(0:Refs S A) v=0:=rfl
def support (z:Refs S A):Finset P:=z.finite.toFinset
@[simp] lemma mem_support (z:Refs S A) (v:P):v∈z.support ↔ z v≠0:=
 Set.Finite.mem_toFinset _
lemma notMem_support {z:Refs S A} {v:P} (h:v∉z.support):z v=0:=
 not_not.mp fun h' => h ((mem_support ..).mpr h')
lemma fin2 (z:Refs S A) (w:Refs S B) {p:P → Prop}
  (h : ∀ v,z v=0 → w v=0 → ¬ p v):Set.Finite {v | p v}:=by
 apply (z.finite.union w.finite).subset
 intro v hv
 change z v≠0∨w v≠0
 by_contra! e
 exact h v e.1 e.2 hv
instance:Lattice (Refs S A):=
 letI:LE (Refs S A):=⟨fun z w => ∀ v,z v≤w v⟩
 letI:LT (Refs S A):=⟨fun z w => z≤w ∧ ¬ w≤z⟩
 letI:Max (Refs S A):=⟨fun z w =>
  ⟨fun v => z v⊔w v,fun v => (z.bound v).sup (w.bound v),
   fin2 z w (by intro v h k; simp [h,k])⟩⟩
 letI:Min (Refs S A):=⟨fun z w =>
  ⟨fun v => z v⊓w v,fun v => (z.bound v).inf (w.bound v),
   fin2 z w (by intro v h k; simp [h,k])⟩⟩
 Function.Injective.lattice val (by intro z w h; cases z; cases w; cases h; rfl)
  (by intros; rfl) (by intro a b; rw [lt_iff_le_not_ge]; rfl)
  (by intros; rfl) (by intros; rfl)
lemma le_def {z w:Refs S A}:z≤w ↔ ∀ v,z v≤w v:=Iff.rfl
@[simp] lemma sup_apply (z w:Refs S A) (v):(z⊔w) v=z v⊔w v:=rfl
@[simp] lemma inf_apply (z w:Refs S A) (v):(z⊓w) v=z v⊓w v:=rfl
def act (e:A ≅ B) (z:Refs S A):Refs S B where
 val v:=(BSD.H2.Device.act _ e (z v))
 bound v:=by
  simpa using (z.bound v).map _ (Raw.act_mono _ e) (Raw.act_shift _ e)
 finite:=fin2 z z (by intro v h _; simp [h])
@[simp] lemma act_apply (e:A ≅ B) (z:Refs S A) (v:P):
  z.act e v=(BSD.H2.Device.act _ e (z v)):=rfl
def blk (s:SumFrame A B C) (z:Refs S A) (w:Refs S B):Refs S C where
 val v:=(BSD.H2.Raw.blk _ s (z v) (w v))
 bound v:=by
  obtain ⟨t,h,k⟩:=((z.bound v).eventually.and (w.bound v).eventually).exists
  refine Bound.of_window (a := -t) (b:=t) ?_ ?_
  · simpa only [Raw.blk_shift,Raw.blk_zero] using Raw.blk_mono s h.1 k.1
  · simpa only [Raw.blk_shift,Raw.blk_zero] using Raw.blk_mono s h.2 k.2
 finite:=fin2 z w (by intro v h k; simp [h,k])
@[simp] lemma blk_apply (s:SumFrame A B C) (z:Refs S A) (w:Refs S B) (v:P):
  z.blk s w v=(BSD.H2.Raw.blk _ s (z v) (w v)):=rfl
def ten (z:Refs S A) (w:Refs S B):Refs S (A ⊗ B) where
 val v:=(BSD.H2.Device.ten _ (z v) (w v))
 bound v:=by
  rw [← Raw.ten_zero_zero]
  exact ((z.bound v).map ((BSD.H2.Device.ten _ · 0)) (fun _ _ h => Raw.ten_mono h le_rfl)
   (fun _ _ => Raw.shift_ten ..)).trans
    ((w.bound v).map _ (fun _ _ h => Raw.ten_mono le_rfl h)
     (fun _ _ => Raw.ten_shift ..))
 finite:=fin2 z w (by intro v h k; simp [h,k])
@[simp] lemma ten_apply (z:Refs S A) (w:Refs S B) (v:P):
  z.ten w v=(BSD.H2.Device.ten _ (z v) (w v)):=rfl
@[simp] lemma act_zero (e:A ≅ B):(0:Refs S A).act e=0:=by apply Refs.ext; funext u; simp
@[simp] lemma blk_zero (s:SumFrame A B C):
  (0:Refs S A).blk s 0=0:=by apply Refs.ext; funext u; simp
@[simp] lemma ten_zero_zero:
  (0:Refs S A).ten (0:Refs S B)=0:=by apply Refs.ext; funext u; simp
section single
open Classical
def single (v:P) (y:(S.loc v).pt A) (h:Bound 0 y):Refs S A where
 val:=Pi.single v y
 bound v':=by
  by_cases e:v'=v
  · subst v'; simpa
  · rw [Pi.single_eq_of_ne e] <;> exact Bound.refl _
 finite:=(Set.finite_singleton v).subset fun _ h' =>
  not_not.mp fun e => h' (Pi.single_eq_of_ne e _)
@[simp] lemma single_apply (v:P) (y:(S.loc v).pt A) (h:Bound 0 y):
  single v y h v=y:=by simp [single]
@[simp] lemma single_apply_of_ne {v v':P} (e:v'≠v)
  (y:(S.loc v).pt A) (h:Bound 0 y):
  single v y h v'=0:=Pi.single_eq_of_ne e _
lemma support_single_subset (v:P) (y:(S.loc v).pt A) (h:Bound 0 y):
  (single v y h).support⊆{v}:=
 fun _ h' => Finset.mem_singleton.mpr
  (not_not.mp fun e => (mem_support ..).mp h' (single_apply_of_ne e ..))
end single
def charge (z:Refs S A) (x:S.gen.pt A):ℝ:=
 Jsum P.weight (S.solar A) z.support z x
def volume (z:Refs S A):ℝ:=
 ∑ v∈z.support,P.weight v*vol (z v)
lemma charge_eq (z:Refs S A) {T:Finset P} (h:z.support⊆T)
  (x:S.gen.pt A):
  z.charge x=Jsum P.weight (S.solar A) T z x:=
 Finset.sum_subset h (fun _ _ hv => by simp [notMem_support hv])
lemma volume_eq (z:Refs S A) {T:Finset P} (h:z.support⊆T):
  z.volume = ∑ v∈T,P.weight v*vol (z v):=
 Finset.sum_subset h (fun _ _ hv => by simp [notMem_support hv])
@[simp] lemma charge_single (v:P) (y:(S.loc v).pt A) (h:Bound 0 y)
  (x:S.gen.pt A):
  (single v y h).charge x=P.weight v*(S.solar A v).J x y:=by
 rw [charge_eq _ (support_single_subset ..)]; simp [Jsum]
@[simp] lemma volume_single (v:P) (y:(S.loc v).pt A) (h:Bound 0 y):
  (single v y h).volume=P.weight v*vol y:=by
 rw [volume_eq _ (support_single_subset ..)]; simp
@[simp] lemma volume_zero:(0:Refs S A).volume=0:=by simp [volume]
@[simp] lemma charge_zero (z:Refs S A):z.charge 0=0:=Jsum_zero_left ..
@[simp] lemma zero_charge (x:S.gen.pt A):(0:Refs S A).charge x=0:=Jsum_zero_right ..
@[simp] lemma charge_one (z:Refs S A):z.charge (shift 1 0)=z.volume:=by
 simp only [charge,Jsum_shift_left,Jsum_zero_left,one_mul,zero_add,volume]
def pred (S:HSystem P R):Pred (Refs S) where
 carry z f w := ∀ v,Raw.Carry (z v) f (w v)
 carry_id:=by simp [le_def]
 comp h k v:=(h v).comp (k v)
 zero _ _ v:=Raw.carry_zero ..
 add h k v:=(h v).add (k v)
 neg h v:=(h v).neg
lemma trans (e:A ≅ B) (z:Refs S A):
  (pred S).Trans z e (z.act e) where
 hom v:=(Raw.trans e (z v)).hom
 inv v:=(Raw.trans e (z v)).inv
lemma split (s:SumFrame A B C) (z:Refs S A) (w:Refs S B):
  (pred S).Split s z w (z.blk s w) where
 fst v:=(Raw.split s (z v) (w v)).fst
 snd v:=(Raw.split s (z v) (w v)).snd
 inl v:=(Raw.split s (z v) (w v)).inl
 inr v:=(Raw.split s (z v) (w v)).inr
lemma carry_zero (f:A ⟶ B):(pred S).carry 0 f 0:=
 fun _ => Raw.carry_origin _ _
lemma carry_ten {D:R} {z:Refs S A} {w:Refs S B} {z':Refs S C} {w':Refs S D} {f g}
  (h:(pred S).carry z f w) (k:(pred S).carry z' g w'):
  (pred S).carry (z.ten z') (f ⊗ₘ g) (w.ten w'):=
 fun v => (h v).tensor (k v)
lemma ten_mono {z z':Refs S A} {w w':Refs S B}
  (hz:z≤z') (hw:w≤w'):z.ten w≤z'.ten w':=
 fun v => Raw.ten_mono (hz v) (hw v)
lemma exists_le_ten (z z':Refs S A):
  ∃ u:Refs S (𝟙_ R),z'≤(z.ten u).act (ρ_ A):=by
 classical
 have h (v : P) : ∃ t : ℝ, z' v ≤ shift t (z v) ∧ (z v = 0 → z' v = 0 → t = 0) := by
  by_cases hh:z v=0∧z' v=0
  · exact ⟨0,by simp [hh],fun _ _ => rfl⟩
  obtain ⟨t,_,_,ht⟩:=(z.bound v).symm.trans (z'.bound v)
  exact ⟨t,ht,fun e e' => (hh ⟨e,e'⟩).elim⟩
 choose t ht ht' using h
 refine ⟨⟨fun v => shift (t v) 0,fun v => bound_shift .., fin2 z z' ?_⟩, ?_⟩
 · intro v e e'
   simp [ht' v e e']
 · intro v
   change _≤(BSD.H2.Device.act _ (ρ_ A) (((BSD.H2.Device.ten _ (z v) (shift (t v) 0)))))
   rw [Raw.ten_shift,Raw.act_shift,Raw.act_rightUnitor]
   exact ht v
open Filter Filter
lemma eventually_support (z:Refs S A):
  ∀ᶠ T in atTop,z.support⊆T:=
 eventually_ge_atTop _
lemma eventually_charge (z:Refs S A):
  ∀ᶠ T in atTop, ∀ x,z.charge x=Jsum P.weight (S.solar A) T z x:=
 z.eventually_support.mono (fun _ => z.charge_eq)
lemma eventually_volume (z:Refs S A):
  ∀ᶠ T in atTop,z.volume = ∑ v∈T,P.weight v*vol (z v):=
 z.eventually_support.mono (fun _ => z.volume_eq)
lemma volume_act (e:A ≅ B) (z:Refs S A):
  (z.act e).volume=z.volume:=by
 classical
 obtain ⟨_,ha,hz⟩:=((z.act e).eventually_volume.and z.eventually_volume).exists
 simp [ha,hz]
lemma volume_blk (s:SumFrame A B C) (z:Refs S A) (w:Refs S B):
  wt C*(z.blk s w).volume=wt A*z.volume+wt B*w.volume:=by
 classical
 obtain ⟨_,ha,hz,hw⟩:=((z.blk s w).eventually_volume.and
  (z.eventually_volume.and w.eventually_volume)).exists
 rw [ha,hz,hw,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun v _ => ?_)
 rw [mul_left_comm,blk_apply,Raw.wt_vol_blk]
 ring
lemma volume_ten (z:Refs S A) (w:Refs S B):
  (z.ten w).volume=z.volume+w.volume:=by
 classical
 obtain ⟨_,ha,hz,hw⟩:=((z.ten w).eventually_volume.and
  (z.eventually_volume.and w.eventually_volume)).exists
 simp [ha,hz,hw,mul_add,Finset.sum_add_distrib]
end Refs
end CurveBSD.BSD.H.Bundles
end
end
section
open Filter
namespace CurveBSD.BSD.P7
open P2
namespace Rank
structure Prices {F:Level} (H f:ℝ) (p q:Profile) (W:Finset (Place F))
  (τ d:ℝ):Prop where
 nonneg:0≤τ
 extra:0≤d
 weight:τ*(∑ w∈W,F.mass w)=H*f
 small:(τ+d)*(∑ w∈W,F.mass w)≤H
 active : ∀ w∈W,seamContact F w p q=p.mu*(F.mass w*τ)
 off : ∀ w∉W,seamContact F w p q=0
 pays : ∀ w∈W, ∀ h∈Set.Ioc (0:ℝ) 1,
  Guard.Budget w (.ofSeam (h•p)) (.ofSeam q) (ENNReal.ofReal (τ+h*d))
variable {I J Y Z:Type} [Fintype Y] [Fintype Z] {δ:ℝ}
def Guarded (g:Bip I J Y Z δ) (F:Level) (H:ℝ) (y:I×Y)
  (p:Profile) (q:J×Z → Profile):Prop:=
 ∃ W:J×Z → Finset (Place F),(Pairwise fun z z' ↦ Disjoint (W z) (W z')) ∧
  ∀ z,0<g.f y z → ∃ τ d,Prices H (g.f y z) p (q z) (W z) τ d
end Rank
open Rank
structure ProfileData {I J Y Z:Type} [Fintype Y] [Fintype Z] {δ:ℝ}
  (C:ℝ) (g:Bip I J Y Z δ) where
 F:Level
 H:ℝ
 H_pos:0<H
 P:I×Y → Profile
 regular_P (y):Profile.Regular F (P y)
 apart_P (i):Pairwise fun y y' => P (i,y)⊓P (i,y')=0
 mu_P (y):(P y).mu=g.μ y
 mu_P_lt (y):(P y).mu<1
 cost_P (y) : ∃ A:ℝ,0≤A ∧
  (∀ x,P y x≠0 → |x.t| ≤ 1/2∧P y x=A) ∧
  (P y).energy+(2+C*A)*(P y).nu+(C*A)*g.μ y≤δ*H*g.μ y
 Q:J×Z → Profile
 regular_Q (z):Profile.Regular F (Q z)
 apart_Q (j):Pairwise fun z z' => Q (j,z)⊓Q (j,z')=0
 mu_Q_lt (z):(Q z).mu<1
 sum_nu_Q (j):H ≤ ∑ z,(Q (j,z)).nu
 cost_Q (j):
  ∑ z,(H*(Q (j,z)).mu+(Q (j,z)).nu+(Q (j,z)).energy)≤H*(1+δ)
 apart_edge (y z):0<g.f y z → P y⊓Q z=0
 mu_edge (y z):0<g.f y z → (P y).mu+(Q z).mu<1
 guarded (y):Guarded g F H y (P y) Q
open Filter Plan
def NoGraph:Prop:=
 ∃ C:ℝ,1≤C ∧ ∀ p:Plan, ∀ᶠ n:ℕ in atTop,
  ∀ {Y Z Z':Type} [Fintype Y] [Fintype Z] [Fintype Z'] {s:Source p n Y}
   {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
   {g':Bip (Fin p.N) (Fin 2) Y Z' (p.farErr n)},
   Near s g → Far s g' → ∀ (d:ProfileData C g) (d':ProfileData C g') (copies:ℕ),
    d'.H=copies*d.H → d.P=d'.P → False
end CurveBSD.BSD.P7
end
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {A B C:ℕ → Type} {c d e:Coords σ}
variable {u v z:ℝ}
abbrev Mask (c:Coords σ) := ∀ n,Set (c n)
namespace Mask
def coords (s:Mask c):Coords σ where
 val n:=s n
 fits:=Index.fits_of_le c (.of_forall fun _ ↦ Fintype.card_subtype_le _)
def take (s:Mask c) (M:Mx A c):Mx A s.coords:=
 fun n ↦ .of fun i j ↦ M n i.val j
def keep (s:Mask c) (M:Mx A c):Mx A c:=
 fun n ↦ .of fun i j ↦ if i∈s n then M n i j else 0
lemma subrow (s:Mask c) (M:Mx A c):Subrow σ (s.take M) M:=
 .of_forall fun _ i ↦ Or.inr ⟨i.val,rfl⟩
lemma subrow_of_le {s t:Mask c} (h:s≤t) (M:Mx A c):
  Subrow σ (s.take M) (t.take M):=
 .of_forall fun n i ↦ Or.inr ⟨⟨i.val,h n i.prop⟩,rfl⟩
lemma keep_take (s:Mask c) (M:Mx A c):Subrow σ (s.keep M) (s.take M):=
 .of_forall fun n i ↦ by
  by_cases h:i∈s n
  · exact Or.inr ⟨⟨i,h⟩,funext fun _ ↦ ite_eq_left h⟩
  · exact Or.inl (funext fun _ ↦ ite_eq_right h)
lemma take_keep (s:Mask c) (M:Mx A c):Subrow σ (s.take M) (s.keep M):=
 .of_forall fun _ i ↦ Or.inr ⟨i.val,funext fun _ ↦ (ite_eq_left i.prop).symm⟩
end Mask
variable {M:Mx A c}
lemma Allowed.take (h:Allowed σ F u M) (s:Mask c):
  Allowed σ F u (s.take M):=
 h.subrow (s.subrow M)
lemma Moderate.take (h:Moderate σ F M) (s:Mask c):
  Moderate σ F (s.take M):=
 h.subrow (s.subrow M)
lemma Moderate.keep (h:Moderate σ F M) (s:Mask c):
  Moderate σ F (s.keep M):=
 (h.take s).subrow (s.keep_take M)
lemma Surj.take [∀ n,Fintype (A n)] (h:Surj σ M) (s:Mask c):
  Surj σ (s.take M):=by
 filter_upwards [h] with n hn y
 obtain ⟨x,hx⟩:=hn (fun i ↦ if hi:i∈s n then y ⟨i,hi⟩ else 0)
 exact ⟨x,funext fun i ↦ (congrFun hx i.val).trans (dite_eq_left i.prop)⟩
namespace Mask
lemma card_coords (s:Mask c) (n):s.coords.card n=(s n).ncard:=
 (Nat.card_eq_fintype_card (α:=s.coords n)).symm.trans (Nat.card_coe_set_eq (s n))
lemma cap_sup (F:Level) {s t:Mask c} (h:Disjoint s t):
  cap F (s⊔t).coords=cap F s.coords+cap F t.coords:=by
 unfold cap
 rw [← add_mul]; congr 1
 apply Coords.volume_eq
 refine (s.coords.tendsto.add t.coords.tendsto).congr' ?_
 refine .of_forall fun n ↦ ?_
 dsimp only
 rw [card_coords,card_coords,card_coords,Pi.sup_apply,show s n⊔t n=s n∪t n from rfl,
  Set.ncard_union_eq (Pi.disjoint_iff.mp h n),Nat.cast_add,mul_add,add_div]
end Mask
namespace World
variable (w:World σ F)
def probe (u:ℝ) (J:Mat c c) (s:Mask c):FreqBox → Finset F.G → w.Cond c u:=
 w.send u (s.take J)
variable [w.Good] (hu:0≤u) {J:Mat c c} (hj:Moderate σ F J)
include hu hj
lemma probe_keep (s:Mask c) (R p):
  w.probe u J s R p=w.send u (s.keep J) R p:=
 le_antisymm (w.send_subrow hu (hj.keep s) (s.take_keep _) ..)
  (w.send_subrow hu (hj.take s) (s.keep_take _) ..)
lemma probe_mono {s t:Mask c} (hst:s≤t) {R S:FreqBox} (h:R≤S)
  {p q} (hp:p⊆q):
  w.probe u J s R p≤w.probe u J t S q:=
 (w.send_subrow hu (hj.take t) (Mask.subrow_of_le hst _) ..).trans
  (w.send_mono hu _ h hp)
lemma probe_top (hi:Inj σ J) (R p):w.probe u J ⊤ R p=w.parcel c u R p:=by
 have h:(⊤:Mask c).keep J=J:=by
  ext; simp [Mask.keep]
 rw [w.probe_keep hu hj,h,w.send_inj hu hj hi]
lemma probe_sup (s t:Mask c) (R p):
  w.probe u J (s⊔t) R p=w.probe u J s R p⊔w.probe u J t R p:=by
 refine le_antisymm ?_ <| sup_le (w.probe_mono hu hj le_sup_left le_rfl le_rfl)
  (w.probe_mono hu hj le_sup_right le_rfl le_rfl)
 let v:=t⊓sᶜ
 refine le_trans ?_ (sup_le_sup_left (w.probe_mono hu hj (show v≤t from inf_le_left) le_rfl le_rfl) _)
 have h:(s⊔t).keep J=s.keep J+v.keep J:=by
  ext n i j
  by_cases hs:i∈s n
  · simp [Mask.keep,v,hs]
  · simp [Mask.keep,v,hs]
 rw [w.probe_keep hu hj,w.probe_keep hu hj,w.probe_keep hu hj,h]
 exact w.send_add_le hu (hj.keep _) (hj.keep _) ..
variable {R:FreqBox}
omit hu
lemma size_probe (hi:Inj σ J) (s:Mask c) (hR:R.μ≤u) (p):
  size (w.probe u J s R p)=cap F s.coords*(R.μ/F.degree*p.card):=
 w.size_send (hj.take _) (hi.surj.take _) hR _
lemma disjoint_probe (hi:Inj σ J) {s t:Mask c} (hd:Disjoint s t) (hR:R.μ≤u) (p):
  Disjoint (w.probe u J s R p) (w.probe u J t R p):=by
 rw [disjoint_iff, ← size_eq_zero]
 have hu:=R.μ_pos.le.trans hR
 have h:=size_inf_add_size_sup (w.probe u J s R p) (w.probe u J t R p)
 rw [← w.probe_sup hu hj,w.size_probe hj hi _ hR,w.size_probe hj hi _ hR,
  w.size_probe hj hi _ hR,Mask.cap_sup F hd,add_mul] at h
 exact (add_eq_right.mp h)
end World
section
variable {ι:Type} [Fintype ι] (d:ι → Coords σ)
open scoped Topology
lemma bank_tends:
  Tendsto (fun n ↦ (σ.k n:ℝ)*Fintype.card (Σ i,d i n)/σ.s n)
   σ.f (𝓝 (∑ i,(d i).volume)):=by
 refine (tendsto_finsetSum _ (fun i _ ↦ (d i).tendsto)).congr' ?_
 exact .of_forall fun n ↦ by
  simp [Fintype.card_sigma,Finset.mul_sum,Finset.sum_div,Index.card]
def bank:Coords σ where
 val n:=Σ i,d i n
 fits:=Index.fits_of_tendsto (bank_tends d)
lemma cap_bank (F:Level):
  cap F (bank d) = ∑ i,cap F (d i):=by
 simp only [cap,(bank d).volume_eq (bank_tends d),Finset.sum_mul]
variable {d}
def stack (M : ∀ i,Mat c (d i)):Mat c (bank d):=
 fun n ↦ .of fun i j ↦ M i.1 n i.2 j
namespace World
variable (w:World σ F) [w.Good]
lemma size_joint_send (M : ∀ i,Mat c (d i)) (h : ∀ i,Moderate σ F (M i))
  (hs:Surj σ (stack M)) {R:FreqBox} (hR:R.μ≤u) (p):
  size (⨆ i,w.send u (M i) R p) = ∑ i,cap F (d i)*(R.μ/F.degree*p.card):=by
 have hu:=R.μ_pos.le.trans hR
 obtain ⟨hm,hc⟩:=w.send_cover hu Finset.univ M (fun i _ ↦ h i) (M:=stack M)
  (.of_forall fun _ i ↦ Or.inr ⟨i.1,Finset.mem_univ _,i.2,rfl⟩) R p
 have he:w.send u (stack M) R p = ⨆ i,w.send u (M i) R p:=by
  refine le_antisymm (hc.trans (iSup₂_le fun i _ ↦ le_iSup_of_le i le_rfl)) (iSup_le fun i ↦ ?_)
  exact w.send_subrow hu hm (.of_forall fun _ j ↦ Or.inr ⟨⟨i,j⟩,rfl⟩) R p
 rw [← he,w.size_send hm hs hR,cap_bank,Finset.sum_mul]
end World
end
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter Topology
namespace Count
lemma Regular.of_continuous {L:Type*} [CompleteLattice L] [MetricSpace L]
  [LengthLattice L] [CompleteSpace L] {g:ℝ → L}
  (ha:Antitone g) (hc:Continuous g)
  {l u:ℝ} (hl:g l=⊤) (hu:g u=⊥):Regular g:=by
 have hv:Score.Valid g:=by
  apply Score.valid_of_limits ha (fun t => (hc.tendsto t).mono_left nhdsWithin_le_nhds)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot l] with t ht
    exact (top_unique (hl.ge.trans (ha ht))).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop u] with t ht
    exact (bot_unique ((ha ht).trans hu.le)).symm
 let f:=Score.ofValid g hv
 refine ⟨f,⟨l,u,(Score.const_le_iff _).mpr hl,(Score.le_const_iff _).mpr ?_⟩,rfl⟩
 exact bot_unique ((f.strict_le_level u).trans hu.le)
variable {σ:Scale} {c:Coords σ} {F:Level} {p q r d:Pole}
lemma continuous_antitone {L:Type*} [CompleteLattice L] [MetricSpace L]
  [LengthLattice L] {g:ℝ → L} (ha:Antitone g)
  (hc:Continuous (fun t => size (g t))):Continuous g:=by
 have hd (x y:L) (h:x≤y):dist (size x) (size y)=dist x y:=by
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (size_mono h)),
   dist_comm,dist_eq_size_sub h]
 apply continuous_iff_continuousAt.mpr
 intro t
 refine tendsto_iff_dist_tendsto_zero.mpr
  ((tendsto_iff_dist_tendsto_zero.mp (hc.tendsto t)).congr fun s => ?_)
 rcases le_total t s with h | h
 · exact hd _ _ (ha h)
 · exact (dist_comm ..).trans ((hd _ _ (ha h)).trans (dist_comm ..))
lemma in_roomCut {I:Index} {x:Lists I c}
  (hp:p.Valid F) (hq:q.Valid F) (h:q≤p) (hx:BB σ F p x):
  In (roomRead c F p I x) (roomCut c F p q) ↔
  ∃ y,cost σ (x-y)=0∧BB σ F q y:=by
 rw [roomCut,in_image]
 constructor
 · rintro ⟨y,e⟩
   obtain ⟨y,hy,rfl⟩:=roomRead_surj hq y
   rw [roomIncl_read hq hp h hy] at e
   exact ⟨_,(roomRead_eq hp hx (hy.mono h)).mp e.symm,hy⟩
 · rintro ⟨y,e,hy⟩
   exact ⟨_,(roomIncl_read hq hp h hy).trans
    ((roomRead_eq hp hx (hy.mono h)).mpr e).symm⟩
lemma size_roomCut (hp:p.Valid F) (hq:q.Valid F) (h:q≤p):
  size (roomCut c F p q)=c.volume*F.degree*q.width⁺ := by
 have:=roomIncl_mono (c:=c) hq hp h
 exact (rk_of_mono (roomIncl c F q p)).trans (len_room ..)
lemma roomCut_self (hp:p.Valid F):roomCut c F p p=⊤:=
 (eq_of_le_of_size_le le_top (by rw [size_roomCut hp hp le_rfl,size_top,len_room]))
lemma roomCut_mono (hp:p.Valid F) (hq:q.Valid F) (hr:r.Valid F)
  (h:q≤r) (h':r≤p):
  roomCut c F p q≤roomCut c F p r:=by
 apply le_of_in
 intro I x hx
 obtain ⟨y,rfl⟩:=in_image.mp hx
 rw [← roomIncl_comp hq hr hp h h',app_comp]
 exact in_image.mpr ⟨_,rfl⟩
lemma depress_le (p:Pole) (hd:0≤d) (t:ℝ):p-t⁺ • d≤p:=
 sub_le_self _ (smul_nonneg (posPart_nonneg t) hd)
lemma regular_pin (hp:p.Valid F) (hd:d.Valid F) (h:0<d):
  Regular (fun t => roomCut c F p (p-t⁺ • d)):=by
 let g (t:ℝ):=roomCut c F p (p-t⁺ • d)
 have hs (t:ℝ):size (g t)=c.volume*F.degree*(p.width-t⁺ * d.width)⁺ := by
  rw [size_roomCut hp (hp.sub (hd.smul _)) (depress_le p h.le t),
   Pole.width_sub,Pole.width_smul]
 have ha:Antitone g:=by
  intro s t hst
  exact roomCut_mono hp (hp.sub (hd.smul _)) (hp.sub (hd.smul _))
   (sub_le_sub_left (smul_le_smul_of_nonneg_right (posPart_mono hst) h.le) _)
   (depress_le p h.le s)
 have hc:Continuous g:=by
  apply continuous_antitone ha
  simp_rw [hs,posPart_def]
  fun_prop
 apply Regular.of_continuous (l:=0) (u:=p.width/d.width) ha hc
 · simpa [g] using roomCut_self (c:=c) hp
 · have he:p.width≤(p.width/d.width)⁺ * d.width:=
    (div_le_iff₀ (Pole.width_pos h)).mp (le_posPart _)
   rw [← size_eq_zero,hs,posPart_of_nonpos (sub_nonpos.mpr he),mul_zero]
lemma pinScore_level (hp:p.Valid F) (hd:d.Valid F) (h:0<d) (t:ℝ):
  (pinScore c F p d).level t=roomCut c F p (p-t⁺ • d):=by
 rw [pinScore,ite_eq_left ⟨hd.1,h⟩,(regular_pin hp hd h).level]
lemma pinScore_eq_zero (h : ¬ (d.IsPin∧0<d)):
  pinScore c F p d=0:=
 ite_eq_right h
end CurveBSD.BSD.P2.Count
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open Filter CategoryTheory CategoryTheory Limits SharedCat CountCat
namespace Count
variable {σ:Scale}
section
variable {I:ℕ → Type} [∀ n,Finite (I n)]
 {K:Type} [NontriviallyNormedField K] [ProperSpace K]
end
variable {c:Coords σ} {F:Level} {p q r s:Pole} {v:Place F} {h d:ℝ}
 {I:Index} {x:Lists I c}
lemma in_roomCut_exact (hp:p.Valid F) (hq:q.Valid F) (h:q≤p)
  (hx:BB σ F p x):
  In (roomRead c F p I x) (roomCut c F p q) ↔
  ∀ᶠ r in pairs σ I, ∀ j,Exact σ F q r.n (delta x r j):=by
 rw [in_roomCut hp hq h hx,near_bb_iff_exact c hq]
lemma roomCut_inf (hp:p.Valid F) (hq:q.Valid F) (hr:r.Valid F)
  (h:q≤p) (k:r≤p):
  roomCut c F p q⊓roomCut c F p r=roomCut c F p (q⊓r):=by
 apply eq_of_in
 intro I x
 obtain ⟨x,hx,rfl⟩:=roomRead_surj hp x
 rw [in_inf,in_roomCut_exact hp hq h hx,in_roomCut_exact hp hr k hx,
  in_roomCut_exact hp (hq.inf hr) (inf_le_left.trans h) hx, ← eventually_and]
 exact eventually_congr (Eventually.of_forall fun _ =>
  ⟨fun ⟨a,b⟩ j => (a j).inf (b j),fun a =>
   ⟨fun j => (a j).mono inf_le_left,fun j => (a j).mono inf_le_right⟩⟩)
lemma pull_roomCut (hp:p.Valid F) (hq:q.Valid F) (hr:r.Valid F)
  (h:q≤p) (k:r≤p):
  (roomCut c F p r).pull (roomIncl c F q p)=roomCut c F q (q⊓r):=by
 apply eq_of_in
 intro I x
 obtain ⟨x,hx,rfl⟩:=roomRead_surj hq x
 rw [in_pull,roomIncl_read hq hp h hx,in_roomCut_exact hp hr k (hx.mono h),
  in_roomCut_exact hq (hq.inf hr) inf_le_left hx]
 exact eventually_congr ((BB.pairs_exact c hx hq).mono fun _ a =>
  ⟨fun b j => (a j).inf (b j),fun b j => (b j).mono inf_le_right⟩)
end CurveBSD.BSD.P2.Count
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {p q:Pole} {u v:ℝ}
structure Pin (F:Level) (p:Pole):Prop where
 nn:0≤p
 val:p.Valid F
namespace Pin
lemma width (h:Pin F p):0≤p.width:=Pole.width_nonneg h.nn
lemma zero:Pin F 0:=⟨le_rfl,.zero⟩
lemma add (h:Pin F p) (k:Pin F q):Pin F (p+q):=⟨add_nonneg h.nn k.nn,h.val.add k.val⟩
lemma pin (hp:0≤p) (hl:p.AtLevel F):Pin F p.pin:=
 ⟨Pole.pin_nonneg hp,by simp,hl.pin⟩
end Pin
def scalar (F:Level) (c:Coords σ) (p:Pole):Mat c c:=
 fun n ↦ balance F (p.width•Pole.H-p) (σ.k n)•1
lemma scalar_inj (F:Level) (c:Coords σ) (p):Inj σ (scalar F c p):=by
 refine Eventually.of_forall fun n x y e ↦ ?_
 simpa [scalar,Matrix.smul_mulVec,smul_right_inj (balance_ne_zero _ _ _)] using e
namespace Pin
variable (hp:Pin F p)
include hp
private lemma balance_ok:
  Balance (p.width•Pole.H-p) F (balance F (p.width•Pole.H-p)):=
 balance_spec ((valH _).sub hp.val) (by simp)
lemma mat_scalar (c:Coords σ):
  MatBound σ F (p.width•Pole.H-p) (scalar F c p):=by
 apply Bound.of_range (hp.balance_ok.scalarBound σ)
 refine Eventually.of_forall ?_
 rintro n ⟨i,j⟩
 by_cases h:i=j
 · right
   exact ⟨(),by simp [scalar,h]⟩
 · left
   simp [scalar,h]
lemma allowed (c:Coords σ):Allowed σ F p.width (scalar F c p):=by
 have le:=sub_le_self (p.width•Pole.H) hp.nn
 refine ⟨(hp.mat_scalar c).mono le,Eventually.of_forall (fun n i j ↦ ?_)⟩
 simp only [scalar,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
 split
 · rw [mul_one]; exact hp.balance_ok.integral le _
 · rw [mul_zero]; exact isIntegral_zero
lemma at_gap (c:Coords σ) (e:v-u=p.width):
  Allowed σ F (v-u) (scalar F c p):=e.symm ▸ hp.allowed c
end Pin
variable (c:Coords σ)
lemma size_wirePin (u:ℝ) (hp:Pin F p):
  size (wirePin F c u p)=cap F c*(u-p.width)⁺ := by
 have:=roomIncl_mono (c:=c) ((valH u).sub hp.val) (valH _) (sub_le_self _ hp.nn)
 rw [wirePin,size_imageSubobject,rk_of_mono,len_room]
 simp
lemma wirePin_zero (F:Level) (u:ℝ):wirePin F c u 0=⊤:=by
 apply size_eq_size_top.mp
 simp [size_wirePin c u Pin.zero,len_wire]
lemma push_wirePin_le {c d:Coords σ} (hp:Pin F p) (hq:Pin F q)
  {M:Mat c d} (hM:MatBound σ F (v•Pole.H-u•Pole.H) M)
  (hM':MatBound σ F ((v•Pole.H-q)-(u•Pole.H-p)) M):
  (wirePin F c u p).push (feed F u v M)≤wirePin F d v q:=by
 have hp':=(valH u).sub hp.val
 have hq':=(valH v).sub hq.val
 have h:roomIncl c F (u•Pole.H-p) _ ≫ feed F u v M =
   roomMap c d F _ (v•Pole.H-q) M ≫ roomIncl d F _ _:=by
  apply room_ext hp'
  intro I x hx
  have lp:=sub_le_self (u•Pole.H) hp.nn
  rw [feed,CountCat.app_comp,CountCat.app_comp,roomIncl_read hp' (valH _) lp hx,
   roomMap_read (valH _) (valH _) hM (hx.mono lp),roomMap_read hp' hq' hM' hx,
   roomIncl_read hq' (valH _) (sub_le_self _ hq.nn) (hM'.run hx)]
 rw [wirePin, ← image_comp,h,image_comp]
 exact push_le_image ..
lemma push_scalar_wirePin (hp:Pin F p) (hq:Pin F q) (e:v-u=p.width):
  (wirePin F c u q).push (feed F u v (scalar F c p))=wirePin F c v (p+q):=by
 have h:=hp.at_gap c e
 apply eq_of_le_of_size_eq (push_wirePin_le hq (hp.add hq) h.mb ?_)
 · have:=mono_feed h (scalar_inj ..)
   rw [size_push_of_mono,size_wirePin _ _ hq,size_wirePin _ _ (hp.add hq),
    Pole.width_add, ← sub_sub, ← e,sub_sub_cancel]
 · rw [show v•Pole.H-(p+q)-(u•Pole.H-q)=p.width•Pole.H-p from by
    rw [← e,sub_smul]; abel]
   exact hp.mat_scalar _
lemma image_feed_scalar (hp:Pin F p) (e:v-u=p.width):
  imageSubobject (feed F u v (scalar F c p))=wirePin F c v p:=by
 simpa only [wirePin_zero,push_top,add_zero] using push_scalar_wirePin c hp .zero e
lemma scalar_comm {d:Coords σ} (hp:Pin F p) {u' v':ℝ}
  (eu:u'-u=p.width) (ev:v'-v=p.width)
  {M:Mat c d} (hM:Allowed σ F (v-u) M):
  feed F u u' (scalar F c p) ≫ feed F u' v' M =
  feed F u v M ≫ feed F v v' (scalar F d p):=by
 rw [feed_comp (hp.at_gap c eu) (hM.mono (by linarith)),feed_comp hM (hp.at_gap d ev)]
 simp [scalar,Matrix.mul_smul,Matrix.smul_mul]
namespace World
variable (w:World σ F)
lemma size_pin (c:Coords σ) (u) (hp:Pin F p):
  size (w.pin c u p)=cap F c*(u-p.width)⁺ :=
 (w.lenPres.size_fmap _).trans (size_wirePin _ _ hp)
lemma pin_zero (c:Coords σ) (u):
  w.pin c u 0=⊤:=by simp [pin,wirePin_zero]
variable (c:Coords σ)
def slide (u v:ℝ) (p:Pole):w.tape c u ⟶ w.tape c v:=
 w.through u v (scalar F c p)
lemma mono_slide (hp:Pin F p) (e:v-u=p.width):Mono (w.slide c u v p):=
 w.mono_through (hp.at_gap _ e) (scalar_inj ..)
lemma image_slide (hp:Pin F p) (e:v-u=p.width):
  imageSubobject (w.slide c u v p)=w.pin c v p:=by
 rw [slide,through, ← fmap_image,image_feed_scalar _ hp e,pin]
lemma push_slide_pin (hp:Pin F p) (hq:Pin F q) (e:v-u=p.width):
  (w.pin c u q).push (w.slide c u v p)=w.pin c v (p+q):=by
 rw [slide,through,pin, ← fmap_push,push_scalar_wirePin c hp hq e,pin]
lemma cut_pin (u) (hp:p.IsPin):
  w.cut c u p=w.pin c u p:=by
 rw [cut,hp.pin_eq,hp.anchor_eq,anchor_zero,inf_top_eq]
lemma cut_anchor (u) (hp:p.IsAnchor):
  w.cut c u p=w.anchor c u p:=by
 rw [cut,hp.pin_eq,hp.anchor_eq,pin_zero,top_inf_eq]
lemma cut_zero (u):w.cut c u 0=⊤:=by
 simp [cut,pin_zero,anchor_zero]
variable [w.Good]
lemma cut_dye (hu:0≤u) (B:FreqBox) {t:Tint} (ht:t.Good F):
  w.cut c u (B.pole t)=w.dye c u B t:=by
 rw [cut_anchor _ _ _ (B.isAnchor_pole t),w.anchor_pole c hu ht]
lemma slide_anchor (hu:0≤u) (hp:0≤p) (hl:p.AtLevel F)
  (e:v-u=p.pin.width):
  (w.anchor c u p.anchor).push (w.slide c u v p.pin)=w.cut c v p:=by
 have h:=Pin.pin hp hl
 have he:u≤v:=sub_nonneg.mp (e.symm ▸ h.width)
 have:(w.anchor c v p.anchor).pull (w.slide c u v p.pin)=w.anchor c u p.anchor:=
  w.pull_anchor hu he (h.at_gap _ e) (scalar_inj ..) _
 rw [← this,push_pull,image_slide _ _ h e,cut]
omit [w.Good] in
lemma cut_bot_pin (hp:0≤p) (hl:p.AtLevel F) (h:u≤p.pin.width):
  w.cut c u p=⊥:=by
 have:w.pin c u p.pin=⊥:=by
  rw [← size_eq_zero,w.size_pin c u (Pin.pin hp hl),
   posPart_eq_zero.mpr (sub_nonpos.mpr h),mul_zero]
 rw [cut,this,bot_inf_eq]
lemma size_cut (u:ℝ) (hp:0≤p) (hl:p.AtLevel F):
  size (w.cut c u p)=cap F c*(u-p.width)⁺ := by
 obtain hu|hu:=le_total u p.pin.width
 · have:=hu.trans (Pole.width_le_width (Pole.pin_le hp))
   rw [w.cut_bot_pin c hp hl hu,size_bot,posPart_eq_zero.mpr (sub_nonpos.mpr this),mul_zero]
 have e:=sub_sub_cancel u p.pin.width
 have:=w.mono_slide c (Pin.pin hp hl) e
 have h:=sub_nonneg.mpr hu
 rw [← w.slide_anchor c h hp hl e,size_push_of_mono,
  w.size_anchor c h (Pole.anchor_nonneg hp) (by simp) hl.anchor,sub_sub,
  ← Pole.width_add,Pole.pin_add_anchor]
lemma cut_bot (hp:0≤p) (hl:p.AtLevel F) (h:u≤p.width):
  w.cut c u p=⊥:=by
 rw [← size_eq_zero,w.size_cut c _ hp hl,posPart_eq_zero.mpr (sub_nonpos.mpr h),mul_zero]
end World
lemma wirePin_sup (hp:Pin F p) (hq:Pin F q):
  wirePin F c u (p⊔q)=wirePin F c u p⊓wirePin F c u q:=by
 change roomCut c F _ (u•Pole.H-(p⊔q))=_
 rw [sub_sup]
 exact (roomCut_inf (valH _) ((valH _).sub hp.val) ((valH _).sub hq.val)
  (sub_le_self _ hp.nn) (sub_le_self _ hq.nn)).symm
namespace World
variable (w:World σ F) (c:Coords σ)
lemma pin_sup (hp:Pin F p) (hq:Pin F q):
  w.pin c u (p⊔q)=w.pin c u p⊓w.pin c u q:=by
 simp only [pin,wirePin_sup _ hp hq,fmap_inf]
lemma cut_sup [w.Good] (hu:0≤u) (hp:0≤p) (hl:p.AtLevel F)
  (hq:0≤q) (hk:q.AtLevel F):
  w.cut c u (p⊔q)=w.cut c u p⊓w.cut c u q:=by
 simp only [cut,Pole.pin_sup,Pole.anchor_sup]
 rw [w.pin_sup c (Pin.pin hp hl) (Pin.pin hq hk),
  w.anchor_sup c hu (Pole.anchor_nonneg hp) hl.anchor (Pole.anchor_nonneg hq) hk.anchor]
 ac_rfl
lemma cut_anti [w.Good] (hu:0≤u) (hp:0≤p) (hl:p.AtLevel F)
  (hk:q.AtLevel F) (h:p≤q):w.cut c u q≤w.cut c u p:=by
 have e:=w.cut_sup c hu hp hl (hp.trans h) hk
 rw [sup_eq_right.mpr h] at e
 exact e.le.trans inf_le_left
end World
lemma Pin.fresh (F:Level) {d:Pole} (hd:0≤d) (hu:0≤u):
  ∃ q,Pin F q∧q.width=u∧q⊔d=q+d:=by
 let:Infinite (Place ℚ):=
  Infinite.of_injective (fun q:Nat.Primes => Place.finite (ratPlace q))
   (fun _ _ h ↦ Place.finite.inj h)
 obtain ⟨v,hv⟩:=d.finite_baseSupport.exists_notMem
 let q:=u•Pole.atBase v
 have hq:0≤q:=smul_nonneg hu (Pole.atBase_nonneg v)
 refine ⟨q,⟨hq,Pole.Valid.smul ⟨Pole.isPin_atBase _,Pole.atLevel_atBase _ _⟩ _⟩,by simp [q], ?_⟩
 have apart (x):q x=0∨d x=0:=by
  cases x with
  | inl v' =>
    by_cases h:v'.base=v
    · right; by_contra hn; exact hv (h ▸ Pole.mem_baseSupport hn)
    · left; simp [q,Pole.atBase_inl,h]
  | inr => simp [q]
 apply Pole.ext; intro x
 change max (q x) (d x)=q x+d x
 obtain e|e:=apart x
 · rw [e,zero_add]; exact max_eq_right (hd x)
 · rw [e,add_zero]; exact max_eq_left (hq x)
namespace World
variable (w:World σ F) [w.Good] (c:Coords σ)
lemma isCompl_cut (hp:0≤p) (hl:p.AtLevel F) (hq:0≤q) (hk:q.AtLevel F)
  (he:q.width=u-p.width) (hd:q⊔p=q+p):
  IsCompl (w.cut c u p) (w.cut c u q):=by
 have pl:=Pole.width_nonneg hp
 have ql:=Pole.width_nonneg hq
 have hu:0≤u:=by linarith
 have h:w.cut c u p⊓w.cut c u q=⊥:=by
  rw [inf_comm, ← w.cut_sup c hu hq hk hp hl,hd]
  exact w.cut_bot c (add_nonneg hq hp) (hk.add hl) (by rw [Pole.width_add]; linarith)
 refine ⟨disjoint_iff.mpr h,codisjoint_iff.mpr (eq_of_le_of_size_eq le_top ?_)⟩
 rw [size_top, ← zero_add (size _), ← size_bot (X:=Subobject (w.tape c u)), ← h,
  size_inf_add_size_sup,w.size_cut c u hp hl,w.size_cut c u hq hk,len_tape,
  posPart_of_nonneg hu, ← he,posPart_of_nonneg ql,posPart_of_nonneg (show 0≤u-q.width by linarith),
  ← mul_add,add_sub_cancel]
lemma comp_cut (u) (hp:0≤p) (hl:p.AtLevel F):
  IsComplemented (w.cut c u p):=by
 rcases le_total u p.width with h | h
 · rw [w.cut_bot c hp hl h]
   exact ⟨_,isCompl_bot_top⟩
 obtain ⟨q,hq,he,hd⟩:=Pin.fresh F hp (sub_nonneg.mpr h)
 exact ⟨_,w.isCompl_cut c hp hl hq.nn hq.val.2 he hd⟩
lemma comp_dye (hu:0≤u) (B:FreqBox) {t:Tint} (ht:t.Good F):
  IsComplemented (w.dye c u B t):=by
 rw [← w.cut_dye c hu B ht]
 have hp:=B.pole_nonneg t
 have hl:=B.atLevel_pole ht
 rcases le_or_gt u (B.pole t).width with h | h
 · rw [w.cut_bot c hp hl h]
   exact ⟨_,isCompl_bot_top⟩
 let C:=FreqBox.ofLen B.y _ _ (by norm_num) le_rfl
  (div_pos (sub_pos.mpr h) (by norm_num:(0:ℝ)<0.54))
 have hq:=C.pole_nonneg .all
 have ht':Tint.all.Good F:=trivial
 refine ⟨_,w.isCompl_cut c hp hl hq (C.atLevel_pole ht') ?_ ?_⟩
 · rw [FreqBox.width_pole,FreqBox.μ]
   unfold C
   rw [FreqBox.ofLen_h,FreqBox.ofLen_len,div_mul_cancel₀ _ (by norm_num)]
   simp [Tint.deg]
 apply Pole.ext; rintro (v|z)
 · simp
 · change max (C.pole _ _) (B.pole _ _)=_+_
   by_cases hx:z.t∈B.band
   · have hz:z.t∉C.band:=fun hz ↦ hx.2.not_ge hz.1
     rw [FreqBox.pole_inr,ite_eq_right (fun h ↦ hz h.1),zero_add]
     exact max_eq_right (hp _)
   · rw [FreqBox.pole_inr B,ite_eq_right (fun h ↦ hx h.1),add_zero]
     exact max_eq_left (hq _)
end World
end BSD.P2.Primary
end CurveBSD
end
end
