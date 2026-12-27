import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V016
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

-- OAI.NumberTheory.RankCircuits.Rich.Mask
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth HMeasure
variable {G: Scale}
theorem reval_support_congr {A: Obj} (μ: HMeasure A) [G.ModMass μ]
    {f g: A → G.R} (e: ∀ i ∈ supp μ,f i = g i) :
    reval μ f = reval μ g := by
  let val (p: (A → (fixed ℝ)) → Prop) :=
    open Classical in if h: ∃ x,p x then G.res (heval μ h.choose) else 0
  exact congrArg val (by
    funext x; congr! 1; exact (forall_congr' fun i => forall_congr' fun h => by rw [e i h]))
namespace Mask
open Transfer Transfer.Prog RichMeta RichRules
private theorem internalK {A B : Obj} (b : B) : IsInternal (fun _ : A => b) :=
  ⟨iconst A b,funext fun i => (iconst_apply b i).symm⟩
theorem maskPred {A:Obj.{u}} {E:A → Obj.{v}} {p:∀ i,IPred (E i)} {x:∀ i,E i}
    (hp:Boxed p) (hx:Boxed x): IsPredicate (fun i => x i ∈ p i) := by
  apply predicate_truth
  apply Boxed.internal
  exact boxed_read _ _ _ (internal_push _ _ (internal_push _ _
    (internal_push _ _ (internal_push _ _ (internalK empty) hx.family.boxed)
      (internalK (fixed Prop)).boxed) hp) hx)
theorem maskSub {A:Obj.{u}} {E:A → Obj.{v}} {p:∀ i,IPred (E i)} {x:∀ i,E i}
    (hp:Boxed p) (hx:Boxed x) (h:∀ i,x i ∈ p i): Boxed (fun i => isub (x i) (h i)) :=
  boxed_read _ _ _ (internal_assumeProof _ _ (internal_push _ _
    (internal_push _ _ (internal_push _ _ (internalK empty) hx.family.boxed) hp) hx))
theorem maskIval {A:Obj.{u}} {E:A → Obj.{v}} {p:∀ i,IPred (E i)} {x:∀ i,ISub (p i)}
    (hd:Petit E) (hp:Petit p) (hx:Petit x): Petit (fun i => ival (x i)) := by
  refine ⟨legal_fun fun _ _ k => HMeasure.plot_ival (hd.legal.map k) (hp.legal.map k) (hx.legal.map k),
    (hd.small.and (hp.small.and hx.small)).mp ?_⟩
  intro i j e
  have l: ∀ {A B:Obj} {p:IPred A} {q:IPred B} {x:ISub p} {y:ISub q},
      A=B → HEq p q → HEq x y → HEq (ival x) (ival y) := by
    rintro _ _ _ _ _ _ rfl c e
    cases eq_of_heq c
    rw [eq_of_heq e]
  exact l (eq_of_heq e.1) e.2.1 e.2.2
open Classical
variable {I: Obj.{u}} {D: I → Obj.{v}} {μ: ∀ i,HMeasure (D i)}
    [∀ i,G.ModMass (μ i)] [∀ i,SlimSupport (μ i)] {f: ∀ i,D i → G.R}
def OverPetit (f: ∀ i,D i → G.R)
    (P: ∀ J: Obj.{max u v},(J → G.R) → Prop) :=
  ∀ (J: Obj.{max u v}) (r: J → I),IsInternal r →
    ∀ k: ∀ j,D (r j),Petit k → P J (fun j => f (r j) (k j))
theorem reduce (hd: Petit D) (hm: Petit μ) {P}
    (hf: OverPetit f P)
    (split: ∀ J: Obj.{max u v},RichRules.DifRule (fun _: J => G.R) (fun K _ => P K))
    (z: ∀ K,P K (fun _ => 0)) :
    ∃ g,UnderBox D g P ∧
      (fun i => reval (μ i) (f i)) = (fun i => reval (μ i) (g i)) := by
  have pp : Petit (fun i => HFinset.pred (supp (μ i))) := by
    refine ⟨legal_fun fun _ _ k => plot_pred (hd.legal.map k) (plot_supp (hd.legal.map k) (hm.legal.map k)),
      (hd.small.and hm.small).mp ?_⟩
    intro i j e
    have l: ∀ {A B:Obj} {x:HMeasure A} {y:HMeasure B},A=B → HEq x y →
        HEq (HFinset.pred (supp x)) (HFinset.pred (supp y)) := by
      rintro _ _ _ _ rfl h
      rw [eq_of_heq h]
    exact l (eq_of_heq e.1) e.2
  have pb := pp.boxed (show Knotted (fun i => IPred (D i)) from hd.small.mp fun _ _ e => heq_of_eq (congrArg IPred (eq_of_heq e)))
  refine ⟨fun i k => if h: k ∈ HFinset.pred (supp (μ i)) then
    f i (ival (isub k h)) else 0,?_,funext fun i => reval_support_congr _ (fun k h => ?_)⟩
  · intro J r hr k hk
    refine split J _ _ _ (maskPred (pb.pull hr) hk) ?_ (fun _ _ _ _ => z _)
    intro K s hs h
    have d := hr.comp hs
    have inst: ∀ j,Testable (SupportObj (μ (r (s j)))) := fun _ => SlimSupport.test
    have hd' := hd.pull _ d
    have p := pp.pull _ d
    have c : Knotted (fun j => ISub (HFinset.pred (supp (μ (r (s j)))))) := by
      refine (hd'.small.and p.small).mp ?_
      intro i j e
      have l: ∀ {A B:Obj} {x:IPred A} {y:IPred B},A=B → HEq x y → HEq (ISub x) (ISub y) := by
        rintro _ _ _ _ rfl z
        rw [eq_of_heq z]
      exact l (eq_of_heq e.1) e.2
    exact hf K _ d _ (maskIval hd' p ((maskSub (pb.pull d) (hk.pull hs) h).petit c))
  · simp only [dif_pos (show k ∈ HFinset.pred (supp (μ i)) from HFinset.mem_pred.mpr h),ival_isub]
theorem reval_reward (hd: Petit D) (hm: Petit μ)
    (hf: OverPetit f (fun _ => Reward)) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Reward.difRule) (fun _ => Reward.const 0)
  rw [e]
  exact RichRules.reval_reward hd.internal
    (hm.boxed (show Knotted (fun i => HMeasure (D i)) from hd.small.mp fun _ _ e => heq_of_eq (congrArg HMeasure (eq_of_heq e)))) h
theorem reval_global (hd: Petit D) (hm: Petit μ)
    (hf: OverPetit f (fun _ => Global)) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Global.difRule) (fun _ => Global.const 0)
  rw [e]
  exact RichRules.reval_global hd.internal
    (hm.boxed (show Knotted (fun i => HMeasure (D i)) from hd.small.mp fun _ _ e => heq_of_eq (congrArg HMeasure (eq_of_heq e)))) h
theorem reval_penalty (hd: Petit D) (hm: Petit μ)
    (hf: OverPetit f (fun _ => Penalty)) :
    Penalty (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Penalty.difRule) (fun _ => (TwoWay.const 0).2)
  rw [e]
  exact RichRules.reval_penalty hd.internal
    (hm.boxed (show Knotted (fun i => HMeasure (D i)) from hd.small.mp fun _ _ e => heq_of_eq (congrArg HMeasure (eq_of_heq e)))) h
theorem reval_twoway (hd: Petit D) (hm: Petit μ)
    (hf: OverPetit f (fun _ => TwoWay)) :
    TwoWay (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => TwoWay.difRule) (fun _ => TwoWay.const 0)
  rw [e]
  exact RichRules.reval_twoway hd.internal
    (hm.boxed (show Knotted (fun i => HMeasure (D i)) from hd.small.mp fun _ _ e => heq_of_eq (congrArg HMeasure (eq_of_heq e)))) h
end Mask
end OAI.NumberTheory.RankCircuits.NSA
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Lift
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth NSA.Transfer
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} [C.Wealth] {I: NSA.Obj.{3}}
variable {v: I → C.Obj} {x y: ∀ i,(v i).Flag}
variable {κ': HX.Sig G} {D: HX G κ'} [D.Wealth] {w: I → D.Obj} {z: ∀ i,(w i).Flag}
    {f: ∀ i,(v i).Sub → (w i).Sub → G.R}
private theorem cross_repr (hx: Richly x) (hz: Richly z)
    (hf: ∀ (J: NSA.Obj.{3}) (r: J → I),IsInternal r → ∀ u y,
      Richly u → Richly y → Legal (fun j => f (r j) (u j) (y j))) :
    ∃ b,∃ m: G.Mod b,(fun i => (x i).cross (z i) (f i)) =
      fun i => G.res (-b) * f i ⊤ ⊤ - G.res b * f i ⊥ ⊥ +
        reval (G.line (-b) b m.neg m) (fun t => f i ((x i).cut t) ((z i).cut t)) := by
  obtain ⟨a,m,mp,h⟩ := rich_boxes hx
  obtain ⟨b,n,np,k⟩ := rich_boxes hz
  refine ⟨max a b,m.max n,funext fun i =>
    Within.cross ((h i).mono (le_max_left ..)) ((k i).mono (le_max_right ..))
      (neg_le_self (mp.trans (le_max_left ..))) _ _ _ ?_⟩
  have hv := petit_ambient hx
  have hw := petit_ambient hz
  refine legal_fun fun P u hu => plot_fun fun P r0 y hy => ?_
  have hu := hu |>.reindex r0
  let u := fun j => u (r0 (j))
  exact plot_iff_legal.mpr (hf _ (fun _ => i) (isInternal_const _ i) u y
    (Sub.rich_petit (hv.pull _ (isInternal_const _ i)) (plot_iff_legal.mp hu).petit)
    (Sub.rich_petit (hw.pull _ (isInternal_const _ i)) (plot_iff_legal.mp hy).petit))
theorem reward_cross (hx: Richly x) (hz: Richly z)
    (hf: ∀ (J: NSA.Obj.{3}) (r: J → I),IsInternal r → ∀ u y,
      Richly u → Richly y → Reward (fun j => f (r j) (u j) (y j)))
    (hi: TwoWay (fun i => f i ⊤ ⊤)) (lo: TwoWay (fun i => f i ⊥ ⊥)) :
    Reward (fun i => (x i).cross (z i) (f i)) := by
  obtain ⟨b,m,e⟩ := cross_repr (f := f) hx hz
    (fun _ _ h _ _ k l => (hf _ _ h _ _ k l).legal)
  rw [e]
  have k := (hi.mul_left (Global.const (G.res (-b)))).sub (lo.mul_left (Global.const (G.res b)))
  apply Reward.add k.1
  refine Mask.reval_reward (D:=fun _ : I => fixed ℝ) (μ:=fun _ => G.line (-b) b m.neg m)
    (f:=fun i t => f i ((x i).cut t) ((z i).cut t)) petit_real
    (Petit.of_knotted (Knotted.const _) (legalK _)) ?_
  intro J r hr t ht
  exact hf _ r hr _ _ (rich_cut_apply (hx.pull r hr) ht) (rich_cut_apply (hz.pull r hr) ht)
theorem penalty_cross (hx: Richly x) (hz: Richly z)
    (hf: ∀ (J: NSA.Obj.{3}) (r: J → I),IsInternal r → ∀ u y,
      Richly u → Richly y → Penalty (fun j => f (r j) (u j) (y j)))
    (hi: TwoWay (fun i => f i ⊤ ⊤)) (lo: TwoWay (fun i => f i ⊥ ⊥)) :
    Penalty (fun i => (x i).cross (z i) (f i)) := by
  obtain ⟨b,m,e⟩ := cross_repr (f := f) hx hz
    (fun _ _ h _ _ k l => (hf _ _ h _ _ k l).legal)
  rw [e]
  have k := (hi.mul_left (Global.const (G.res (-b)))).sub (lo.mul_left (Global.const (G.res b)))
  apply Penalty.add k.2
  refine Mask.reval_penalty (D:=fun _ : I => fixed ℝ) (μ:=fun _ => G.line (-b) b m.neg m)
    (f:=fun i t => f i ((x i).cut t) ((z i).cut t)) petit_real
    (Petit.of_knotted (Knotted.const _) (legalK _)) ?_
  intro J r hr t ht
  exact hf _ r hr _ _ (rich_cut_apply (hx.pull r hr) ht) (rich_cut_apply (hz.pull r hr) ht)
theorem twoway_cross (hx: Richly x) (hz: Richly z)
    (hf: ∀ (J: NSA.Obj.{3}) (r: J → I),IsInternal r → ∀ u y,
      Richly u → Richly y → TwoWay (fun j => f (r j) (u j) (y j))) :
    TwoWay (fun i => (x i).cross (z i) (f i)) := by
  have hv := petit_ambient hx
  have hw := petit_ambient hz
  have hi: TwoWay (fun i => f i ⊤ ⊤) := hf _ (fun i => i) IsInternal.id _ _ (Sub.richTop hv) (Sub.richTop hw)
  have lo: TwoWay (fun i => f i ⊥ ⊥) := hf _ (fun i => i) IsInternal.id _ _ (Sub.richBot hv) (Sub.richBot hw)
  exact ⟨reward_cross (f:=f) hx hz (fun _ _ h _ _ a b => (hf _ _ h _ _ a b).1) hi lo,
    penalty_cross (f:=f) hx hz (fun _ _ h _ _ a b => (hf _ _ h _ _ a b).2) hi lo⟩
variable {g: ∀ i,(v i).Sub → G.R}
theorem reward_lift (hx: Richly x)
    (hg: RewardOn g) (hi: TwoWay (fun i => g i ⊤)) (lo: TwoWay (fun i => g i ⊥)) :
    Reward (fun i => (x i).lift (g i)) := reward_cross (f:=fun i x _ => g i x) hx hx (fun _ _ h _ _ a _ => hg _ _ h _ a) hi lo
theorem penalty_lift (hx: Richly x)
    (hg: PenaltyOn g) (hi: TwoWay (fun i => g i ⊤)) (lo: TwoWay (fun i => g i ⊥)) :
    Penalty (fun i => (x i).lift (g i)) := penalty_cross (f:=fun i x _ => g i x) hx hx (fun _ _ h _ _ a _ => hg _ _ h _ a) hi lo
theorem twoway_lift (hx: Richly x)
    (hg: ∀ (J: NSA.Obj.{3}) (r: J → I),IsInternal r →
      ∀ u,Richly u → TwoWay (fun j => g (r j) (u j))) :
    TwoWay (fun i => (x i).lift (g i)) := twoway_cross (f:=fun i x _ => g i x) hx hx (fun _ _ h _ _ a _ => hg _ _ h _ a)
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Pair
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth NSA.Transfer
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} [C.Wealth] {I: NSA.Obj.{3}}
variable {v: I → C.Obj} {x y: ∀ i,(v i).Flag}
theorem twoway_tr (hx: Richly x) :
    TwoWay (fun i => (x i).tr) := by
  unfold tr
  exact twoway_lift hx fun _ r hr _ hu => Sub.twoway_dim ((petit_ambient hx).pull r hr) hu
theorem twoway_over (hx: Richly x) (hy: Richly y) :
    TwoWay (fun i => (x i).over (y i)) := by
  unfold Flag.over
  exact twoway_cross hx hy fun _ r hr _ _ hu hv => Sub.twoway_leak ((petit_ambient hx).pull r hr) hu hv
theorem twoway_d₁ (hx: Richly x) (hy: Richly y) :
    TwoWay (fun i => (x i).d₁ (y i)) := (twoway_over hx hy).add (twoway_over hy hx)
theorem twoway_leak {w: I → C.Obj} {z: ∀ i,(w i).Flag} {f: ∀ i,HX.Hom (v i) (w i)}
    (hx: Richly x) (hz: Richly z) (hf: Richly (fun i => (f i).graph)) :
    TwoWay (fun i => (x i).leak (f i) (z i)) := by
  unfold leak
  have hv := petit_ambient hx
  have hw := petit_ambient hz
  refine twoway_cross (f:=fun i a b => ((f i).image a).leak b) hx hz ?_
  intro J r hr a b ha hb
  exact Sub.twoway_leak (hw.pull r hr)
    (Hom.rich_image (hx:=hv.pull r hr) (hy:=hw.pull r hr) (hf:=hf.pull r hr) (hu:=ha)) hb
theorem twoway_moment {u: ∀ i,(v i).Sub} (hx: Richly x) (hu: Richly u) :
    TwoWay (fun i => (x i).moment (u i)) := by
  unfold moment
  refine twoway_lift (g:=fun i z => (u i ⊓ z).dim) hx ?_
  intro J r hr z hz
  exact Sub.twoway_dim ((petit_ambient hx).pull r hr) (Sub.rich_inf (hu.pull r hr) hz)
theorem twoway_pair (hx: Richly x) (hy: Richly y) :
    TwoWay (fun i => (x i).pair (y i)) := by
  exact twoway_lift (g:=fun i => (y i).moment) hx fun _ r hr _ hu =>
    twoway_moment (hy.pull r hr) hu
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
end

-- OAI.NumberTheory.RankCircuits.Rich.Chart
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
variable {H G: Scale} {I: Obj} {f: I → H.R} {g: I → G.R}
theorem Penalty.coarsen (hf: Penalty f) (le: G ≤ H)
    (h: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) ((f i).val) ((g i).val)): Penalty g :=
  Reward.coarsen hf le (fun i => by
    have e : AlmostEq G.v (f i).val (g i).val := h i
    exact e.neg)
theorem TwoWay.coarsen (hf: TwoWay f) (le: G ≤ H)
    (h: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.v) ((f i).val) ((g i).val)): TwoWay g :=
  ⟨hf.1.coarsen le h,hf.2.coarsen le h⟩
theorem Petit.represent (hg: Petit g) :
    ∃ x: I → (fixed ℝ),Petit x ∧ (∀ i,G.Mod (x i)) ∧ ∀ i,G.res (x i) = g i := by
  obtain ⟨_,r,y,l,rfl⟩ := hg.factor
  obtain ⟨x,h⟩ := l.approxRes
  exact ⟨_,show Petit (fun i => x (r i)) from ((legal_ieval_const x).petit.pull r (isInternal_arr r)),
    fun i => (h (r i)).bounded (y (r i)).mod,
    fun i => Scale.res_eq (h (r i))⟩
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth NSA.Transfer Obj
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ} {I: NSA.Obj.{3}}
    {v: I → C.Chart g} {p q: ∀ i,(v i).Point}
def Lively {v: I → C.Chart g} (p: ∀ i,(v i).Point) :=
  Petit v ∧
  (C.Wealth → ∃ x: ∀ i,(v i).carrier.Flag,Richly x ∧
    ∀ i,∃ m,p i = (v i).showFlag (x i) m) ∧
  (¬ C.Wealth → Petit p)
theorem Lively.split (t: IPred I)
    (l: Lively (fun i: ISub t => p (ival i)))
    (r: Lively (fun i: ISub (otherSide t) => p (ival i))): Lively p := by
  refine ⟨.split t l.1 r.1,fun w => ?_,fun w => .split t (l.2.2 w) (r.2.2 w)⟩
  obtain ⟨x,a,b⟩ := l.2.1 w
  obtain ⟨y,c,d⟩ := r.2.1 w
  obtain ⟨_,rfl,rfl⟩ := reunite (fun i => (v i).carrier.Flag) t x y
  exact ⟨_,.split t a c,ival_cover t b d⟩
def rspace (C: HX G κ) (g: Scale): RSpace.{1} where
  carrier := Σ v: C.Chart g,v.Point
  live z := Lively (fun i => (z i).2)
  pull f h hf :=
    ⟨h.1.pull f hf,
      fun w => let ⟨_,a,b⟩ := h.2.1 w; ⟨_,a.pull f hf,fun _ => b _⟩,
      fun w => (h.2.2 w).pull f hf⟩
  split t z := Lively.split (p := fun i => (z i).2) t
set_option synthInstance.maxSize 2048 in
instance {v : C.Chart g} : RLaw v.Point (rspace C g) := ⟨fun x => ⟨_,x⟩⟩
theorem rich_showFlag [w: C.Wealth] {x: ∀ i,(v i).carrier.Flag}
    {m: ∀ i,(x i).Fits g} (hv: Petit v) (hx: Richly x) :
    Richly (fun i => (v i).showFlag (x i) (m i)) :=
  ⟨legal_fun fun _ r h =>
    ((legal_showFlag.map (hv.legal.map h)).app (hx.legal.map h)).app (plot_proof fun i => m (r i)),hv,fun _ => ⟨x,hx,fun i => ⟨m i,rfl⟩⟩,fun h => (h w).elim⟩
theorem rich_reps [w: C.Wealth] (hp: Richly p) :
    ∃ x: ∀ i,(v i).carrier.Flag,Richly x ∧ ∃ m: ∀ i,(x i).Fits g,
      p = fun i => (v i).showFlag (x i) (m i) := by
  obtain ⟨x,hx,e⟩ := hp.live.2.1 w
  choose m e using e
  exact ⟨x,hx,m,funext e⟩
theorem petit_ambient (hp: Richly p): Petit v := hp.live.1
theorem petit_of_not (hp: Richly p): ¬ C.Wealth → Petit p := hp.live.2.2
theorem rich_petit (hv: Petit v) (hp: Petit p): Richly p := by
  by_cases w: C.Wealth
  swap
  · exact ⟨hp.legal,hv,fun h => (w h).elim,fun _ => hp⟩
  obtain ⟨P,r,f,e⟩ := (hv.small.and hp.small).factor
  have E: (fun i => (⟨v i,p i⟩: Σ a: Chart C g,a.Point)) = (fun i => ⟨v (r (f i)),p (r (f i))⟩) :=
    funext fun i => Sigma.ext (eq_of_heq (e i).1).symm (e i).2.symm
  change (fun z: I → Σ a: Chart C g,a.Point => Richly (fun i => (z i).2)) (fun i => ⟨v i,p i⟩)
  rw [E]
  have h: Richly (fun j => p (r j)) := by
    obtain ⟨x,lx,m,e⟩ := exists_showFlag (p := fun j => p (r j)) ((hp.pull r (isInternal_arr r)).legal)
    rw [e]
    have l := hv.pull r (isInternal_arr r)
    exact rich_showFlag l (Obj.Flag.rich_petit (show Legal (fun i => (v (r i)).carrier) from legal_fun fun _ _ q => legal_carrier.map (l.legal.map q)).petit lx.petit)
  exact h.pull f (isInternal_arr f)
theorem rich_add (hp: Richly p) (hq: Richly q) :
    Richly (fun i => p i + q i) := by
  have hv := petit_ambient hp
  by_cases w: C.Wealth
  · obtain ⟨_,hx,_,rfl⟩ := rich_reps hp
    obtain ⟨_,hy,_,rfl⟩ := rich_reps hq
    simp only [← show_add]
    exact rich_showFlag hv (Obj.Flag.rich_add hx hy)
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    apply rich_petit hv
    refine ⟨legal_fun fun _ _ d =>
      ((legalPoint_add.map (hv.legal.map d)).app (a.legal.map d)).app (b.legal.map d),
      (hv.small.and (a.small.and b.small)).mp ?_⟩
    intro i j e
    have k : ∀ {U V : C.Chart g} {x y : U.Point} {z t : V.Point},
        U = V → HEq x z → HEq y t → HEq (x + y) (z + t) := by
      rintro _ _ _ _ _ _ rfl l r
      rw [eq_of_heq l,eq_of_heq r]
    exact k (eq_of_heq e.1) e.2.1 e.2.2
theorem rich_sup (hp: Richly p) (hq: Richly q) :
    Richly (fun i => p i ⊔ q i) := by
  have hv := petit_ambient hp
  by_cases w: C.Wealth
  · obtain ⟨_,hx,_,rfl⟩ := rich_reps hp
    obtain ⟨_,hy,_,rfl⟩ := rich_reps hq
    simp only [← show_sup]
    exact rich_showFlag hv (Obj.Flag.rich_sup hx hy)
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    apply rich_petit hv
    refine ⟨legal_fun fun _ _ d =>
      ((legalPoint_sup.map (hv.legal.map d)).app (a.legal.map d)).app (b.legal.map d),
      (hv.small.and (a.small.and b.small)).mp ?_⟩
    intro i j e
    have k : ∀ {U V : C.Chart g} {x y : U.Point} {z t : V.Point},
        U = V → HEq x z → HEq y t → HEq (x ⊔ y) (z ⊔ t) := by
      rintro _ _ _ _ _ _ rfl l r
      rw [eq_of_heq l,eq_of_heq r]
    exact k (eq_of_heq e.1) e.2.1 e.2.2
theorem rich_inf (hp: Richly p) (hq: Richly q) :
    Richly (fun i => p i ⊓ q i) := by
  have hv := petit_ambient hp
  by_cases w: C.Wealth
  · obtain ⟨_,hx,_,rfl⟩ := rich_reps hp
    obtain ⟨_,hy,_,rfl⟩ := rich_reps hq
    simp only [← show_inf]
    exact rich_showFlag hv (Obj.Flag.rich_inf hx hy)
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    apply rich_petit hv
    refine ⟨legal_fun fun _ _ d =>
      ((legalPoint_inf.map (hv.legal.map d)).app (a.legal.map d)).app (b.legal.map d),
      (hv.small.and (a.small.and b.small)).mp ?_⟩
    intro i j e
    have k : ∀ {U V : C.Chart g} {x y : U.Point} {z t : V.Point},
        U = V → HEq x z → HEq y t → HEq (x ⊓ y) (z ⊓ t) := by
      rintro _ _ _ _ _ _ rfl l r
      rw [eq_of_heq l,eq_of_heq r]
    exact k (eq_of_heq e.1) e.2.1 e.2.2
theorem rich_smul {a: I → g.R} (ha: Petit a) (hp: Richly p) :
    Richly (fun i => a i • p i) := by
  have hv := petit_ambient hp
  by_cases w: C.Wealth
  · obtain ⟨b,hb,m,e⟩ := ha.represent
    obtain ⟨x,hx,n,rfl⟩ := rich_reps hp
    rw [←funext e]
    rw [← funext fun i => (v i).show_scale (n i) (m i) (ma := (v i).up (m i))]
    exact rich_showFlag hv (Obj.Flag.rich_scale hx hb)
  · have b := petit_of_not hp w
    apply rich_petit hv
    refine ⟨legal_fun fun _ _ d =>
      ((legalPoint_smul.map (hv.legal.map d)).app (ha.legal.map d)).app (b.legal.map d),
      (hv.small.and (ha.small.and b.small)).mp ?_⟩
    intro i j e
    have k : ∀ {U V : C.Chart g} {a b : g.R} {x : U.Point} {y : V.Point},
        U = V → a = b → HEq x y → HEq (a • x) (b • y) := by
      rintro _ _ _ _ _ _ rfl rfl l
      rw [eq_of_heq l]
    exact k (eq_of_heq e.1) (eq_of_heq e.2.1) e.2.2
section
variable {I: NSA.Obj} {v: I → C.Chart g} {x: I → G.R}
theorem reward_rel (hv: Petit v) (hx: Reward x) :
    Reward (fun i => (v i).rel (x i)) := by
  simp only [rel,div_eq_mul_inv]
  have hg: Petit (fun i => (v i).unit⁻¹) := by
    change Petit (fun i => Scale.invNZ (v i).unit (v i).pos.ne')
    refine ⟨legal_fun fun _ r q =>
      (Scale.legal_invNZ.map (legal_unit.map (hv.legal.map q))).app (plot_proof fun i => (v (r i)).pos.ne'),
      hv.small.mp ?_⟩
    intro i j e
    change HEq (v i).unit⁻¹ (v j).unit⁻¹
    rw [eq_of_heq e]
  exact hx.mul_right hg.global (fun i => inv_nonneg.mpr (v i).pos.le)
theorem penalty_rel (hv: Petit v) (hx: Penalty x) :
    Penalty (fun i => (v i).rel (x i)) := by
  simpa only [Penalty,rel,neg_div] using reward_rel hv hx.reward_neg
theorem twoway_rel (hv: Petit v) (hx: TwoWay x) :
    TwoWay (fun i => (v i).rel (x i)) :=
  ⟨reward_rel hv hx.1,penalty_rel hv hx.2⟩
theorem reward_read (hv: Petit v) (hx: Reward x)
    (m: ∀ i,(v i).Small (x i)) :
    Reward (fun i => (v i).read (x i)) := by
  by_cases h: Nonempty I
  · exact (reward_rel hv hx).coarsen (v h.some).le (fun i => Scale.res_approx (m i))
  · rw [show (fun i => (v i).read (x i)) = fun _ => 0 from funext fun i => (h ⟨i⟩).elim]
    exact Reward.const 0
theorem penalty_read (hv: Petit v) (hx: Penalty x)
    (m: ∀ i,(v i).Small (x i)) :
    Penalty (fun i => (v i).read (x i)) := by
  by_cases h: Nonempty I
  · exact (penalty_rel hv hx).coarsen (v h.some).le (fun i => Scale.res_approx (m i))
  · rw [show (fun i => (v i).read (x i)) = fun _ => 0 from funext fun i => (h ⟨i⟩).elim]
    exact (TwoWay.const 0).2
theorem twoway_read (hv: Petit v) (hx: TwoWay x)
    (m: ∀ i,(v i).Small (x i)) :
    TwoWay (fun i => (v i).read (x i)) :=
  ⟨reward_read hv hx.1 m,penalty_read hv hx.2 m⟩
theorem reward_read' (hv: Petit v) (hx: Reward x)
    (m: ∀ i,(v i).Small (x i)) :
    Reward (fun i => (v i).read' _ (m i)) :=
  reward_read hv hx m
theorem penalty_read' (hv: Petit v) (hx: Penalty x)
    (m: ∀ i,(v i).Small (x i)) :
    Penalty (fun i => (v i).read' _ (m i)) :=
  penalty_read hv hx m
theorem twoway_read' (hv: Petit v) (hx: TwoWay x)
    (m: ∀ i,(v i).Small (x i)) :
    TwoWay (fun i => (v i).read' _ (m i)) :=
  twoway_read hv hx m
end
theorem twoway_pairing (hp: Richly p) (hq: Richly q) :
    TwoWay (fun i => (v i).pairing (p i) (q i)) := by
  have hv := petit_ambient hp
  by_cases w: C.Wealth
  · obtain ⟨_,hx,m,rfl⟩ := rich_reps hp
    obtain ⟨_,hy,n,rfl⟩ := rich_reps hq
    simp only [pairing_show]
    exact twoway_read hv (Obj.Flag.twoway_pair hx hy) (fun i => (v i).small_pair (m i) (n i))
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    apply Global.twoWay
    apply Petit.global
    refine ⟨legal_fun fun _ _ d =>
      ((legalPoint_pairing.map (hv.legal.map d)).app (a.legal.map d)).app (b.legal.map d),
      (hv.small.and (a.small.and b.small)).mp ?_⟩
    intro i j e
    have k : ∀ {U V : C.Chart g} {x y : U.Point} {z t : V.Point},
        U = V → HEq x z → HEq y t → HEq (U.pairing x y) (V.pairing z t) := by
      rintro _ _ _ _ _ _ rfl l r
      rw [eq_of_heq l,eq_of_heq r]
    exact k (eq_of_heq e.1) e.2.1 e.2.2
end OAI.NumberTheory.RankCircuits.HX.Chart
end
end

-- OAI.NumberTheory.RankCircuits.Flags.View
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth NSA.Transfer
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ}
open Obj
def views (C: HX G κ) (g: Scale): Arena g := {
  Obj := C.Chart g,
  Pt := Chart.Point,
  objSpace := Chart.space C,
  ptSpace := (Flag.space C).witness,
  weight := Chart.weight,
  constant := Chart.constant,
  pairing := fun {_} => Chart.pairing _,
  legal_weight := Chart.legalPoint_weight,
  legal_constant := Chart.legalPoint_const,
  legal_pairing := Chart.legalPoint_pairing,
  legal_sup := Chart.legalPoint_sup,
  legal_inf := Chart.legalPoint_inf,
  legal_add := Chart.legalPoint_add,
  legal_smul := Chart.legalPoint_smul,
  joint_nonempty := Chart.jointPoint _,add_mono := Chart.addPoint_mono _,
  superadd := Chart.pairing_superadd _,
  sort_mono := Chart.pairing_sort _,
  bounded := Chart.boundedPoint,
  rSpace := Chart.rspace C g,
  petit_ambient := Chart.petit_ambient,
  rich_petit := Chart.rich_petit,
  rich_add := Chart.rich_add,
  rich_inf := Chart.rich_inf,
  rich_sup := Chart.rich_sup,
  rich_smul := Chart.rich_smul,
  twoway_pairing := Chart.twoway_pairing }
abbrev View (C: HX G κ) (g: Scale) := (C.views g).Obj
end OAI.NumberTheory.RankCircuits.HX
namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth NSA.Transfer HX HX.Obj HX.Chart
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ} (V: (C.views g).Obj)
def project (X: V.carrier.Flag) (hx: X.Fits g): V.Pt := V.showFlag X hx
theorem legal_project: Legal (@project G g κ C) := legal_showFlag
theorem exists_project (p: V.Pt): ∃ X hx,V.project X hx = p := V.show_surj p
theorem projects {I: NSA.Obj} [Testable I] {v: I → C.View g} {p: ∀ i,(v i).Pt}
    (h: Legal p) :
    ∃ x: ∀ i,(v i).carrier.Flag,Legal x ∧ ∃ hx: ∀ i,(x i).Fits g,
      p = fun i => (v i).project (x i) (hx i) :=
  exists_showFlag h
section
variable {I: NSA.Obj.{3}} {v: I → C.View g} {p: ∀ i,(v i).Pt}
theorem rich_project [C.Wealth] {x: ∀ i,(v i).carrier.Flag}
    {m: ∀ i,(x i).Fits g} (hv: Petit v) (hx: Richly x) :
    Richly (fun i => (v i).project (x i) (m i)) :=
  Chart.rich_showFlag hv hx
theorem rich_projects [C.Wealth] (hp: Richly p) :
    ∃ x: ∀ i,(v i).carrier.Flag,Richly x ∧ ∃ m: ∀ i,(x i).Fits g,
      p = fun i => (v i).project (x i) (m i) :=
  Chart.rich_reps hp
theorem petit_of_not (hp: Richly p): ¬ C.Wealth → Petit p :=
  Chart.petit_of_not hp
end
theorem mass_eq: V.mass = V.read V.carrier.dim := V.weight_eq
variable {X Y: V.carrier.Flag} {hx: X.Fits g} {hy: Y.Fits g}
theorem project_le: V.project X hx ≤ V.project Y hy ↔ V.Tiny (X.over Y) := V.show_le
theorem project_eq: V.project X hx = V.project Y hy ↔ V.Tiny (X.d₁ Y) := V.show_eq
theorem project_mono (h: X ≤ Y): V.project X hx ≤ V.project Y hy := V.show_mono h
theorem pair_project: (V.project X hx).pair (V.project Y hy) = V.read (X.pair Y) :=
  V.pairing_show
variable {a b: (fixed ℝ)} {ma: G.Mod a} {mb: G.Mod b}
theorem project_const (m: g.Mod a) :
    V.project (V.carrier.const a ma) (Flag.fits_const m) = V.const (g.res a) :=
  V.show_const m
@[simp] theorem project_zero: V.project 0 Flag.fits_zero = 0 := by
  simpa using V.project_const g.mod_zero (ma := G.mod_zero)
theorem tr_project: (V.project X hx).tr = V.read X.tr := by
  have e := V.project_const g.mod_one (ma := G.mod_one); rw [Scale.res_one] at e
  rw [Pt.tr,← e,V.pair_project,Flag.pair_const,Scale.res_one,one_mul]
variable (hx hy)
set_option synthInstance.maxSize 2048 in
theorem project_inf :
    V.project (X ⊓ Y) (hx.inf hy) = V.project X hx ⊓ V.project Y hy := V.show_inf hx hy
set_option synthInstance.maxSize 2048 in
theorem project_sup :
    V.project (X ⊔ Y) (hx.sup hy) = V.project X hx ⊔ V.project Y hy := V.show_sup hx hy
set_option synthInstance.maxSize 2048 in
theorem project_add :
    V.project (X + Y) (hx.add hy) = V.project X hx + V.project Y hy := V.show_add hx hy
theorem project_scale (m: g.Mod a) :
    V.project (X.scale a ma) (hx.scale m) = g.res a • V.project X hx :=
  V.show_scale hx m
theorem project_shift (m: g.Mod a) :
    V.project (X.shift a ma) (hx.shift m) = (V.project X hx).shift (g.res a) := by
  rw [Pt.shift,← V.project_const m (ma := ma),← project_add]; simp
theorem project_seg {t} (m: g.Mod t) :
    V.project (X.seg Y t) (hx.seg hy t) = (V.project X hx).seg (V.project Y hy) (g.res t) := by
  have u := (m.max g.mod_zero).min g.mod_one
  simp only [Flag.seg]
  rw [V.project_add (hx.scale (g.mod_one.sub u)) (hy.scale u),
    V.project_scale hx (g.mod_one.sub u),V.project_scale hy u,
    Scale.res_sub g.mod_one u,Scale.res_min (m.max g.mod_zero) g.mod_one,
    Scale.res_max m g.mod_zero,Scale.res_one,Scale.res_zero]
  rfl
theorem project_clip (m: g.Mod b) (n: 0 ≤ b) :
    V.project (X.clip b mb) (Flag.fits_clip m n) = (V.project X hx).clip (g.res b) := by
  simp only [Flag.clip,Flag.clamp]
  rw [V.project_inf (hx.sup (Flag.fits_const m.neg)) (Flag.fits_const m),
    V.project_sup hx (Flag.fits_const m.neg),V.project_const m.neg,V.project_const m,Scale.res_neg]
  rfl
variable {hx hy}
theorem box_project (m: g.Mod b) (h: X.box b): (V.project X hx).box (g.res b) := V.show_box h m
theorem owe_zero_project: (V.project X hx).owe (V.project Y hy) 0 = V.read (X.over Y) := by
  rw [Pt.owe,Pt.shift_zero,← V.project_sup,tr_project,tr_project,Flag.over_eq,
    V.read_sub (V.small_tr (hx.sup hy)) (V.small_tr hy)]
theorem d₁_project: (V.project X hx).d₁ (V.project Y hy) = V.read (X.d₁ Y) := by
  rw [Pt.d₁,owe_zero_project,owe_zero_project,Flag.d₁,
    V.read_add (V.small_over hx hy) (V.small_over hy hx)]
theorem exists_project_box (m: g.Mod b) (n: 0 ≤ b) {p: V.Pt} (hp: p.box (g.res b)) :
    ∃ X hx,X.box b ∧ V.project X hx = p := by
  obtain ⟨x,hx,rfl⟩ := V.exists_project p
  exact ⟨_,_,Flag.clip_box n,(V.project_clip hx m n (mb := V.up m)).trans hp.clip⟩
theorem projects_box {I: NSA.Obj} [Testable I] {v: I → C.View g} {p: ∀ i,(v i).Pt}
    {r: I → (fixed ℝ)} (m: ∀ i,g.Mod (r i)) (n: ∀ i,0 ≤ r i)
    (hp: ∀ i,(p i).box (g.res (r i))) (l: Legal p)
    (lv: Legal v:= by assumption) (lr: Legal r:= by assumption) :
    ∃ x: ∀ i,(v i).carrier.Flag,Legal x ∧ (∀ i,(x i).box (r i)) ∧
      ∃ hx: ∀ i,(x i).Fits g,p = fun i => (v i).project (x i) (hx i) := by
  obtain ⟨x,lx,hx,rfl⟩ := projects l
  exact ⟨fun i => (x i).clip _ ((v i).up (m i)),legal_fun fun _ u e =>
    (((Flag.legal_clip.map (legal_carrier.map (lv.map e))).app (lx.map e)).app (lr.map e)).app
      (plot_proof fun i => (v (u i)).up (m (u i))),fun i => Flag.clip_box (n i),
    fun i => Flag.fits_clip (m i) (n i),funext fun i =>
      (((v i).project_clip (hx i) (m i) (n i)).trans (hp i).clip).symm⟩
end OAI.NumberTheory.RankCircuits.Arena.Obj
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth NSA.Transfer
variable {G g: Scale} {κ: HX.Sig G} {C: HX G κ} (V: C.Obj)
abbrev fine: C.View G := ⟨V,1,zero_lt_one,by simpa using V.dim.mod,le_rfl⟩
theorem legal_fine: Legal (@fine G κ C):= legal_fun fun _ _ a => ⟨a,legal_auto (1 : G.R) _⟩
@[simp] theorem carrier_fine: V.fine.carrier = V := rfl
@[simp] theorem unit_fine: V.fine.unit = 1 := rfl
@[simp] theorem read_fine (a): V.fine.read a = a:= by simp [Chart.read,Chart.rel]
@[simp] theorem mass_fine: V.fine.mass = V.dim:= by rw [Arena.Obj.mass_eq,read_fine]
abbrev prob (g: Scale) (le: g ≤ G) (d: 0 < V.dim): C.View g :=
  ⟨V,V.dim,d,by rw [div_self d.ne']; simpa using g.mod_one,le⟩
theorem legal_prob :
    Legal (fun V: C.Obj => V.prob g):= legal_fun fun _ _ a => plot_fun fun _ r _ _ => plot_fun fun _ u _ _ =>
      ⟨(a.reindex r).reindex u,legal_dim.map ((a.reindex r).reindex u)⟩
@[simp] theorem carrier_prob (le d): (V.prob g le d).carrier = V := rfl
@[simp] theorem unit_prob (le d): (V.prob g le d).unit = V.dim := rfl
@[simp] theorem mass_prob (le d): (V.prob g le d).mass = 1 := by
  rw [Arena.Obj.mass_eq,carrier_prob]
  simp [Chart.read,Chart.rel,d.ne']
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end

-- OAI.NumberTheory.RankCircuits.Flags.VolView
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth NSA.Transfer
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {V: C.Obj}
variable (V) {g: Scale}
def volumeUnit := max V.dim (G.res G.v⁻¹)
theorem legal_volumeUnit: Legal (@volumeUnit G κ C):= legal_fun fun _ _ a => (Scale.legal_max.map (legal_dim.map a)).app (legal_auto _ _)
theorem volumeUnit_pos: 0 < V.volumeUnit := by
  have mv : G.Mod G.v := Scale.le_def.mp le_rfl
  have b : ¬ G.Tiny G.v := by
    intro q
    have l := Scale.tiny_iff.mp q 0
    rw [pow_zero,inv_one,abs_of_pos G.v_pos] at l
    linarith only [G.two_le,l]
  have h : (1:G.R) ≤ G.res G.v := by
    simpa only [Scale.res_one] using Piece.resMonoSand G.mod_one mv (by linarith only [G.two_le])
  apply lt_of_lt_of_le _ (le_max_right ..)
  rw [Scale.res_inv mv b]
  exact inv_pos.mpr (zero_lt_one.trans_le h)
theorem dim_le_volumeUnit: V.dim ≤ V.volumeUnit := le_max_left ..
theorem volumeUnit_eq (h: G.res G.v⁻¹ ≤ V.dim): V.volumeUnit = V.dim :=
  max_eq_left h
abbrev volView (g: Scale) (l: g ≤ G): C.View g :=
  ⟨V,V.volumeUnit,V.volumeUnit_pos,by
    have n: 0 ≤ V.dim / V.volumeUnit := div_nonneg V.dim_nonneg V.volumeUnit_pos.le
    have u := (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit
    exact Scale.Mod.of_between (y:=1) g.mod_one n u,l⟩
theorem legal_volView: Legal (fun V: C.Obj => V.volView g):= legal_fun fun _ _ a => plot_fun fun _ r _ _ =>
    ⟨a.reindex r,legal_volumeUnit.map (a.reindex r)⟩
theorem mass_volView (l: g ≤ G) (h: V.volumeUnit = V.dim) :
    (V.volView g l).mass = 1 := by
  rw [Arena.Obj.mass_eq,Chart.read,Chart.rel]
  change g.res (V.dim / V.volumeUnit).val = 1
  rw [← h,div_self V.volumeUnit_pos.ne']; simp
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end

-- OAI.NumberTheory.RankCircuits.SQ.RawPts
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open Growth NSA Arena
open scoped Classical
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {V: C.Obj}
abbrev unitView (V: C.Obj): C.View G := V.volView G le_rfl
theorem legal_unitView: Legal (@unitView G κ C):= 
  legal_fun fun _ _ v => ((legal_volView (g:=G)).map v).app (plot_proof fun _ => le_rfl)
variable (V)
theorem carrier_unitView: V.unitView.carrier = V := rfl
theorem unit_unitView: V.unitView.unit = V.volumeUnit := rfl
theorem read_unitView (x): V.unitView.read x = x / V.volumeUnit := by
  rw [Chart.read,Chart.rel,V.unit_unitView]
  rw [Scale.res_val]
theorem mass_unitView: V.unitView.mass = V.dim / V.volumeUnit := by
  rw [Arena.Obj.mass_eq,V.read_unitView]
theorem mass_unitView_le: V.unitView.mass ≤ 1 := by
  rw [V.mass_unitView]
  exact (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit
namespace Flag
variable {V} (X Y: V.Flag)
variable {a: (fixed ℝ)}
abbrev finePt := V.fine.project X X.fits_same
theorem legal_finePt: Legal (@finePt G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r x h =>
    ((Arena.Obj.legal_project.map (legal_fine.map (v.reindex r))).app h).app
      (plot_proof fun i => (x i).fits_same)
abbrev d := X.finePt.d Y.finePt
theorem d_def: X.d Y = X.finePt.d Y.finePt := rfl
theorem legal_d: Legal (@d G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_d (A:=C.views G)).map (legal_fine.map ((v.reindex r).reindex s))).app ((legal_finePt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_finePt.map ((v.reindex r).reindex s)).app k)
abbrev owe := X.finePt.owe Y.finePt
theorem owe_def (a): X.owe Y a = X.finePt.owe Y.finePt a := rfl
theorem legal_owe: Legal (@owe G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_owe (A:=C.views G)).map (legal_fine.map ((v.reindex r).reindex s))).app ((legal_finePt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_finePt.map ((v.reindex r).reindex s)).app k)
abbrev tail := X.finePt.tail Y.finePt
theorem tail_def (a): X.tail Y a = X.finePt.tail Y.finePt a := rfl
theorem legal_tail: Legal (@tail G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_tail (A:=C.views G)).map (legal_fine.map ((v.reindex r).reindex s))).app ((legal_finePt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_finePt.map ((v.reindex r).reindex s)).app k)
abbrev norm := X.finePt.norm
theorem norm_def: X.norm = X.finePt.norm := rfl
theorem legal_norm: Legal (@norm G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => 
    ((Pt.legal_norm (A:=C.views G)).map (legal_fine.map (v.reindex r))).app ((legal_finePt.map (v.reindex r)).app (h))
@[simp] theorem finePt_zero: (0: V.Flag).finePt = 0 := V.fine.project_zero
theorem finePt_const (m: G.Mod a): (V.const a m).finePt = V.fine.const (G.res a) :=
  V.fine.project_const m
theorem finePt_inf: (X ⊓ Y).finePt = X.finePt ⊓ Y.finePt :=
  V.fine.project_inf X.fits_same Y.fits_same
theorem finePt_sup: (X ⊔ Y).finePt = X.finePt ⊔ Y.finePt :=
  V.fine.project_sup X.fits_same Y.fits_same
theorem finePt_add: (X + Y).finePt = X.finePt + Y.finePt :=
  V.fine.project_add X.fits_same Y.fits_same
theorem finePt_scale (m: G.Mod a) :
    (X.scale a m).finePt = G.res a • X.finePt :=
  V.fine.project_scale X.fits_same m
theorem finePt_shift (m: G.Mod a) :
    (X.shift a m).finePt = X.finePt.shift (G.res a) :=
  V.fine.project_shift X.fits_same m
theorem finePt_seg (m: G.Mod a) :
    (X.seg Y a).finePt = X.finePt.seg Y.finePt (G.res a) :=
  V.fine.project_seg X.fits_same Y.fits_same m
theorem finePt_clip (m: G.Mod a) (n: 0 ≤ a) :
    (X.clip a m).finePt = X.finePt.clip (G.res a) :=
  V.fine.project_clip X.fits_same m n
theorem finePt_mono: Monotone (@finePt G κ C V) :=
  fun _ _ => V.fine.project_mono
theorem box.finePt {X: V.Flag} (h: X.box a) (m: G.Mod a) :
    X.finePt.box (G.res a) :=
  V.fine.box_project m h
abbrev unitPt := V.unitView.project X X.fits_same
theorem legal_unitPt: Legal (@unitPt G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r x h =>
    ((Arena.Obj.legal_project.map (legal_unitView.map (v.reindex r))).app h).app
      (plot_proof fun i => (x i).fits_same)
abbrev nd := X.unitPt.d Y.unitPt
theorem nd_def: X.nd Y = X.unitPt.d Y.unitPt := rfl
theorem legal_nd: Legal (@nd G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_d (A:=C.views G)).map (legal_unitView.map ((v.reindex r).reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app k)
abbrev nd₁ := X.unitPt.d₁ Y.unitPt
theorem nd₁_def: X.nd₁ Y = X.unitPt.d₁ Y.unitPt := rfl
theorem legal_nd₁: Legal (@nd₁ G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_d₁ (A:=C.views G)).map (legal_unitView.map ((v.reindex r).reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app k)
abbrev npair := X.unitPt.pair Y.unitPt
theorem npair_def: X.npair Y = X.unitPt.pair Y.unitPt := rfl
theorem legal_npair: Legal (@npair G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_pair (A:=C.views G)).map (legal_unitView.map ((v.reindex r).reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app k)
abbrev nowe := X.unitPt.owe Y.unitPt
theorem nowe_def (a): X.nowe Y a = X.unitPt.owe Y.unitPt a := rfl
theorem legal_nowe: Legal (@nowe G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_owe (A:=C.views G)).map (legal_unitView.map ((v.reindex r).reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app k)
abbrev ntail := X.unitPt.tail Y.unitPt
theorem ntail_def (a): X.ntail Y a = X.unitPt.tail Y.unitPt a := rfl
theorem legal_ntail: Legal (@ntail G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => plot_fun fun _ s _ k => 
    (((Pt.legal_tail (A:=C.views G)).map (legal_unitView.map ((v.reindex r).reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app (h.reindex s))).app ((legal_unitPt.map ((v.reindex r).reindex s)).app k)
abbrev nnorm := X.unitPt.norm
theorem nnorm_def: X.nnorm = X.unitPt.norm := rfl
theorem legal_nnorm: Legal (@nnorm G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => 
    ((Pt.legal_norm (A:=C.views G)).map (legal_unitView.map (v.reindex r))).app ((legal_unitPt.map (v.reindex r)).app (h))
abbrev ntr := X.unitPt.tr
theorem ntr_def: X.ntr = X.unitPt.tr := rfl
theorem legal_ntr: Legal (@ntr G κ C):= 
  legal_fun fun _ _ v => plot_fun fun _ r _ h => 
    ((Pt.legal_tr (A:=C.views G)).map (legal_unitView.map (v.reindex r))).app ((legal_unitPt.map (v.reindex r)).app (h))
@[simp] theorem unitPt_zero: (0: V.Flag).unitPt = 0 := V.unitView.project_zero
theorem unitPt_const (m: G.Mod a): (V.const a m).unitPt = V.unitView.const (G.res a) :=
  V.unitView.project_const m
theorem unitPt_inf: (X ⊓ Y).unitPt = X.unitPt ⊓ Y.unitPt :=
  V.unitView.project_inf X.fits_same Y.fits_same
theorem unitPt_sup: (X ⊔ Y).unitPt = X.unitPt ⊔ Y.unitPt :=
  V.unitView.project_sup X.fits_same Y.fits_same
theorem unitPt_add: (X + Y).unitPt = X.unitPt + Y.unitPt :=
  V.unitView.project_add X.fits_same Y.fits_same
theorem unitPt_scale (m: G.Mod a) :
    (X.scale a m).unitPt = G.res a • X.unitPt :=
  V.unitView.project_scale X.fits_same m
theorem unitPt_shift (m: G.Mod a) :
    (X.shift a m).unitPt = X.unitPt.shift (G.res a) :=
  V.unitView.project_shift X.fits_same m
theorem unitPt_seg (m: G.Mod a) :
    (X.seg Y a).unitPt = X.unitPt.seg Y.unitPt (G.res a) :=
  V.unitView.project_seg X.fits_same Y.fits_same m
theorem unitPt_clip (m: G.Mod a) (n: 0 ≤ a) :
    (X.clip a m).unitPt = X.unitPt.clip (G.res a) :=
  V.unitView.project_clip X.fits_same m n
theorem unitPt_mono: Monotone (@unitPt G κ C V) :=
  fun _ _ => V.unitView.project_mono
theorem box.unitPt {X: V.Flag} (h: X.box a) (m: G.Mod a) :
    X.unitPt.box (G.res a) :=
  V.unitView.box_project m h
theorem tr_finePt: X.finePt.tr = X.tr := by
  rw [finePt,Arena.Obj.tr_project,V.read_fine]
theorem pair_finePt: X.finePt.pair Y.finePt = X.pair Y := by
  rw [finePt,finePt,Arena.Obj.pair_project,V.read_fine]
theorem d₁_finePt: X.finePt.d₁ Y.finePt = X.d₁ Y := by
  rw [finePt,finePt,Arena.Obj.d₁_project,V.read_fine]
theorem d_sq_pair: (X.d Y)^2 = X.pair X + Y.pair Y - 2 * X.pair Y := by
  rw [d,Pt.d_sq_pair,pair_finePt,pair_finePt,pair_finePt]
theorem owe_zero: X.owe Y 0 = X.over Y := by
  rw [owe,finePt,finePt,Arena.Obj.owe_zero_project,V.read_fine]
theorem owe_eq (m: G.Mod a): X.owe Y (G.res a) = (X.shift a m).over Y := by
  rw [← owe_zero,owe,owe,finePt_shift,Pt.owe_shift,zero_add]
theorem owe_eq_val (x: G.R): X.owe Y x = (X.shift x x.mod).over Y := by
  simpa only [Scale.res_val] using X.owe_eq Y x.mod
theorem tail_eq_val (x: G.R): X.tail Y x = (X.shift x x.mod ⊔ Y).d Y := by
  rw [d,finePt_sup,finePt_shift,Scale.res_val]
  rfl
theorem d_zero: X.d 0 = X.norm:= by rw [d,finePt_zero]; rfl
theorem ntr_eq: X.ntr = X.tr / V.volumeUnit := by
  rw [ntr,unitPt,Arena.Obj.tr_project,V.read_unitView]
theorem npair_eq: X.npair Y = X.pair Y / V.volumeUnit := by
  rw [npair,unitPt,unitPt,Arena.Obj.pair_project,V.read_unitView]
theorem nd₁_eq: X.nd₁ Y = X.d₁ Y / V.volumeUnit := by
  rw [nd₁,unitPt,unitPt,Arena.Obj.d₁_project,V.read_unitView]
theorem nd_sq: (X.nd Y)^2 = (X.d Y)^2 / V.volumeUnit := by
  have e : X.nd Y ^ 2 = X.npair X + Y.npair Y - 2 * X.npair Y := X.unitPt.d_sq_pair Y.unitPt
  rw [e,X.d_sq_pair Y,X.npair_eq X,Y.npair_eq Y,X.npair_eq Y]
  ring
theorem nowe_zero: X.nowe Y 0 = X.over Y / V.volumeUnit := by
  rw [nowe,unitPt,unitPt,Arena.Obj.owe_zero_project,V.read_unitView]
theorem nowe_eq (x: G.R): X.nowe Y x = X.owe Y x / V.volumeUnit := by
  rw [owe_eq_val,← nowe_zero,nowe,nowe,unitPt_shift,Pt.owe_shift,zero_add,Scale.res_val]
theorem ntail_sq (x: G.R): (X.ntail Y x)^2 = (X.tail Y x)^2 / V.volumeUnit := by
  rw [tail_eq_val,←nd_sq,nd,unitPt_sup,unitPt_shift,Scale.res_val]
  rfl
theorem nd_zero: X.nd 0 = X.nnorm:= by rw [nd,unitPt_zero]; rfl
theorem nnorm_sq: X.nnorm^2 = X.norm^2 / V.volumeUnit := by
  rw [← nd_zero,nd_sq,d_zero]
end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end

-- OAI.NumberTheory.EllipticRank.XTR.Cert
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX HX.Obj Growth
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ} {V: C.Obj}
abbrev Temp (I: NSA.Obj.{0}) := Arr I (fixed ℝ)
variable {I: NSA.Obj.{0}}
def tempZero (I: NSA.Obj.{0}): Temp I :=
  iconst I (0: (fixed ℝ))
set_option synthInstance.maxSize 2048 in
open Classical in
def indicator (s: HFinset I) (c: (fixed ℝ) := 1): Temp I :=
  opack (fun i => if i ∈ s then c else (0:(fixed ℝ)))
def spin (g: HPerm I) (v: Temp I): Temp I :=
  opack (fun i => v (hsymm g i))
def sigma (v w: Temp I): (fixed ℝ) :=
  by
    classical
    exact Lift.map₂ (fun (A: Type) (z: GermKit.D × GermKit.D) =>
      if h: z.1.type = (A → ℝ) ∧ z.2.type = (A → ℝ) then
        Real.sqrt (Real.log 2 * ∑' i: A,((cast h.1 z.1.val) i - (cast h.2 z.2.val) i)^2)
      else 0) I (Lift.map₂ Prod.mk (ibox v) (ibox w))
set_option synthInstance.maxSize 2048 in
structure Cert (V: C.Obj) [HFinite I] (f: Scale) (rms: (fixed ℝ)) (n: (fixed ℕ)) (menu: Menu I) where
  flag: Temp I → Lane I n → V.Flag
  legal: Legal flag
  zero (l): flag (tempZero I) l = 0
  box (v l): (flag v l).box rms
  law {v w: Temp I} {a: (fixed ℝ)}
      (mv: ∀ i,f.Mod (v i)) (mw: ∀ i,f.Mod (w i)) (ma: f.Mod a) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (f.v) (((ravg fun l => ((flag v l).tail (flag w l) (G.res a))^2) / V.dim).val) (Normal.htail (sigma v w) a ^ 2)
  cov {v: Temp I} (mv: ∀ i,f.Mod (v i)) (g: HPerm I) :
    f.Tiny ((ravg fun l =>
      ((flag (spin g v) (relay (sew g) l)).d (flag v l))^2) / V.dim).val
  keep_pos (s g) (want: g ∈ menu) (k: Preserves g s) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s) (relay g l)).d (flag (indicator s) l))^2) / V.dim).val
  keep_neg (s g) (want: g ∈ menu) (k: Preserves g (oppSet s)) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s (-1)) (relay g l)).d (flag (indicator s (-1)) l))^2) / V.dim).val
end OAI.NumberTheory.RankCircuits.XTR
end
end

-- OAI.NumberTheory.EllipticRank.XTR.Output
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX ScaleSeq
abbrev accuracy := QS 503000000
abbrev certRadius := Q 508000000
abbrev lanes := SlackN 690000000
variable {G: Scale} {κ: HX.Sig G} {E: HX G κ}
def Output (P: Recipient E): Prop :=
  ∀ (I: NSA.Obj.{0}) [HFinite I],accuracy.Mod (hcard I) →
  ∀ menu: Menu I,accuracy.Mod (hlog (HFinset.card menu + 1)) →
    ∃ (V: E.Obj) (ok: V.Sub → Prop)
      (cert: Cert V accuracy certRadius lanes menu),
      P V ok ∧ 0 < V.dim ∧
      ∀ v l t,ok ((cert.flag v l).cut t)
end OAI.NumberTheory.RankCircuits.XTR
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Concert
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth NSA.Transfer ScaleSeq HX
abbrev precision := QS 502900000
set_option synthInstance.maxSize 2048 in
structure Concert where
  I: NSA.Obj.{0}
  [finite: HFinite I]
  size: precision.Mod (hcard I)
  menu: Menu I
  bound: precision.Mod (hlog (HFinset.card menu + 1))
instance (c : Concert) : HFinite c.I := c.finite
variable {G: Scale} {κ: HX.Sig G} {C: HX G κ}
abbrev Concert.Book (p: Concert) (V: C.Obj) :=
  Cert V precision certRadius lanes p.menu
end OAI.NumberTheory.RankCircuits.XTR
end
end

-- OAI.NumberTheory.RankCircuits.HX.DimPi
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G: Scale} {kx: Sig G} {C: HX G kx} {I: NSA.Obj.{0}} [G.Small I]
variable {s: Obs G}
namespace Zone
variable {W: I → kx.Wire}
theorem pi_inf (U V: ∀ i,C.Zone (W i))
    (hW: Legal W:= by assumption) (hU: Legal U:= by assumption) (hV: Legal V:= by assumption) :
    pi (fun i => U i ⊓ V i) = pi U ⊓ pi V := by
  have h : Legal (fun i => U i ⊓ V i) :=
    legal_fun fun _ _ e => ((legal_inf.map (hW.map e)).app (hU.map e)).app (hV.map e)
  apply Zone.ext
  intro x
  rw [mem_inf,mem_pi hW h,mem_pi hW hU,mem_pi hW hV]
  simp only [mem_inf,forall_and]
theorem leak_pi (U V: ∀ i,C.Zone (W i))
    (hW: Legal W:= by assumption) (hU: Legal U:= by assumption) (hV: Legal V:= by assumption) :
    (pi U).leak (pi V) = Scale.sum (fun i => (U i).leak (V i)) := by
  have h : Legal (fun i => U i ⊓ V i) :=
    legal_fun fun _ _ e => ((legal_inf.map (hW.map e)).app (hU.map e)).app (hV.map e)
  unfold leak
  rw [← pi_inf U V hW hU hV,dim_pi U hW hU,dim_pi (fun i => U i ⊓ V i) hW h]
  exact (Scale.sum_sub
    (show Legal (fun i => (U i).dim) from legal_fun fun _ _ e => (legal_dim.map (hW.map e)).app (hU.map e))
    (show Legal (fun i => (U i ⊓ V i).dim) from legal_fun fun _ _ e => (legal_dim.map (hW.map e)).app (h.map e))).symm
end Zone
namespace Obj
variable {A: I → C.Obj}
namespace Sub
theorem leak_pi (U V: ∀ i,(A i).Sub)
    (hA: Legal A:= by assumption) (hU: Legal U:= by assumption) (hV: Legal V:= by assumption) :
    (pi U).leak (pi V) = Scale.sum (fun i => (U i).leak (V i)) := by
  rw [← leak_zone,zone_pi hA hU,zone_pi hA hV]
  simpa only [leak_zone] using Zone.leak_pi (fun i => (U i).zone) (fun i => (V i).zone)
    (legal_fun fun _ _ e => legal_wire.map (hA.map e))
    (legal_fun fun _ _ e => (legal_zone.map (hA.map e)).app (hU.map e))
    (legal_fun fun _ _ e => (legal_zone.map (hA.map e)).app (hV.map e))
theorem dim_pi (U: ∀ i,(A i).Sub)
    (hA: Legal A:= by assumption) (hU: Legal U:= by assumption) :
    (pi U).dim = Scale.sum (fun i => (U i).dim) := by
  simpa [leak] using leak_pi U (fun _ => ⊥) hA hU (legal_fun fun _ _ e => legal_bot.map (hA.map e))
variable {X: C.Obj}
theorem leak_meet_le (U V: I → X.Sub)
    (hU: Legal U:= by assumption) (hV: Legal V:= by assumption) :
    (HX.Obj.Sub.meet U).leak (HX.Obj.Sub.meet V) ≤ Scale.sum (fun i => (U i).leak (V i)) := by
  rw [← leak_pi U V (legalK X) hU hV]
  exact Hom.leak_preimage_le ..
theorem leak_join_le (U V: I → X.Sub)
    (hU: Legal U:= by assumption) (hV: Legal V:= by assumption) :
    (HX.Obj.Sub.join U).leak (HX.Obj.Sub.join V) ≤ Scale.sum (fun i => (U i).leak (V i)) := by
  rw [join_eq hU,join_eq hV,← leak_pi U V (legalK X) hU hV]
  exact Hom.leak_image_le ..
theorem leak_meet (W: X.Sub) (U: I → X.Sub) (hU: Legal U:= by assumption) :
    W.leak (HX.Obj.Sub.meet U) ≤ Scale.sum (fun i => W.leak (U i)) :=
  (leak_mono_left (le_meet (fun _ : I => le_refl W) (legalK W)) _).trans (leak_meet_le (fun _ => W) U (legalK W) hU)
theorem join_leak (U: I → X.Sub) (W: X.Sub) (hU: Legal U:= by assumption) :
    (HX.Obj.Sub.join U).leak W ≤ Scale.sum (fun i => (U i).leak W) :=
  (leak_anti_right _ (join_le (fun _ : I => le_refl W) (legalK W))).trans (leak_join_le U (fun _ => W) hU (legalK W))
theorem dim_join_le (U: I → X.Sub) (hU: Legal U:= by assumption) :
    (HX.Obj.Sub.join U).dim ≤ Scale.sum (fun i => (U i).dim) := by
  simpa [leak] using join_leak U ⊥ hU
end Sub
theorem dim_pi (A: I → C.Obj) (hA: Legal A:= by assumption) :
    (HX.Obj.pi A).dim = Scale.sum (fun i => (A i).dim) := by
  unfold dim
  rw [← Sub.pi_top hA,Sub.dim_pi (fun i => (⊤: (A i).Sub)) hA (legal_fun fun _ _ e => Sub.legal_top.map (hA.map e))]
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
end

-- OAI.NumberTheory.RankCircuits.Cash.NSA
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.NSARules
open OAI.NumberTheory.RankCircuits.NSA.Transfer
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer.Prog Filter
instance : Embedding (fixed ℕ) (fixed ℝ) where
  order := inferInstance
  send := hnatCast
  mono := hnatCast_strictMono
  discrete := true
  gap _ x y h := by
    simpa [hnatCast_add] using (hnatCast_le (α := ℝ)).mpr (hnat_lt.mp h)
instance : Embedding (fixed ℤ) (fixed ℝ) where
  order := inferInstance
  send := hintCast
  mono := hintCast_strictMono
  discrete := true
  gap _ x y h := by
    simpa [hintCast_add] using (hintCast_le (α := ℝ)).mpr (hint_lt.mp h)
instance : Preferred (fixed ℕ) := ⟨(fixed ℝ)⟩
instance : Preferred (fixed ℤ) := ⟨(fixed ℝ)⟩
instance : Embedding ℝ (fixed ℝ) where
  order := inferInstance
  send := std
  mono := std_strictMono
theorem nat_natCast (n: ℕ) :
    (hnatCast (n: (fixed ℕ)): (fixed ℝ)) = n := hnatCast_natCast n
theorem nat_num (n: ℕ) [n.AtLeastTwo] :
    (hnatCast (ofNat(n): (fixed ℕ)): (fixed ℝ)) = ofNat(n) := hnatCast_ofNat n
theorem nat_one :
    (hnatCast (1: (fixed ℕ)): (fixed ℝ)) = 1 := hnatCast_one
theorem nat_zero :
    (hnatCast (0: (fixed ℕ)): (fixed ℝ)) = 0 := hnatCast_zero
theorem nat_add (x y: (fixed ℕ)) :
    (hnatCast (x + y): (fixed ℝ)) = hnatCast x + hnatCast y := hnatCast_add x y
theorem nat_mul (x y: (fixed ℕ)) :
    (hnatCast (x * y): (fixed ℝ)) = hnatCast x * hnatCast y := hnatCast_mul x y
theorem nat_pow (x: (fixed ℕ)) (n: ℕ) :
    (hnatCast (x ^ n): (fixed ℝ)) = hnatCast x ^ n := hnatCast_pow x n
theorem nat_max (x y: (fixed ℕ)) :
    (hnatCast (max x y): (fixed ℝ)) = max (hnatCast x) (hnatCast y) :=
  by
      obtain ⟨j,a,b,p,q⟩ := pair_rep_hy x y
      exact ((phnat (α:=ℝ) (pmax p q)).eq_iff (pmax (phnat p) (phnat q))).mpr
        (Eventually.of_forall fun _ => Nat.cast_max ..)
theorem nat_min (x y: (fixed ℕ)) :
    (hnatCast (min x y): (fixed ℝ)) = min (hnatCast x) (hnatCast y) :=
  by
      obtain ⟨j,a,b,p,q⟩ := pair_rep_hy x y
      exact ((phnat (α:=ℝ) (pmin p q)).eq_iff (pmin (phnat p) (phnat q))).mpr
        (Eventually.of_forall fun _ => Nat.cast_min ..)
theorem nat_hpow (x: (fixed ℕ)) (n: (fixed ℕ)) :
    (hnatCast (x ^ n): (fixed ℝ)) = hnatCast x ^ n := hnatCast_hpow x n
theorem int_natCast (n: ℕ) :
    (hintCast (n: (fixed ℤ)): (fixed ℝ)) = n := hintCast_natCast n
theorem int_num (n: ℕ) [n.AtLeastTwo] :
    (hintCast (ofNat(n): (fixed ℤ)): (fixed ℝ)) = ofNat(n) := hintCast_ofNat n
theorem int_one :
    (hintCast (1: (fixed ℤ)): (fixed ℝ)) = 1 := hintCast_one
theorem int_zero :
    (hintCast (0: (fixed ℤ)): (fixed ℝ)) = 0 := hintCast_zero
theorem int_add (x y: (fixed ℤ)) :
    (hintCast (x + y): (fixed ℝ)) = hintCast x + hintCast y := hintCast_add x y
theorem int_mul (x y: (fixed ℤ)) :
    (hintCast (x * y): (fixed ℝ)) = hintCast x * hintCast y := hintCast_mul x y
theorem int_pow (x: (fixed ℤ)) (n: ℕ) :
    (hintCast (x ^ n): (fixed ℝ)) = hintCast x ^ n := hintCast_pow x n
theorem int_max (x y: (fixed ℤ)) :
    (hintCast (max x y): (fixed ℝ)) = max (hintCast x) (hintCast y) := by
      obtain ⟨j,a,b,p,q⟩ := pair_rep_hy x y
      exact ((phint (α:=ℝ) (pmax p q)).eq_iff (pmax (phint p) (phint q))).mpr
        (Eventually.of_forall fun _ => Int.cast_max ..)
theorem int_min (x y: (fixed ℤ)) :
    (hintCast (min x y): (fixed ℝ)) = min (hintCast x) (hintCast y) := by
      obtain ⟨j,a,b,p,q⟩ := pair_rep_hy x y
      exact ((phint (α:=ℝ) (pmin p q)).eq_iff (pmin (phint p) (phint q))).mpr
        (Eventually.of_forall fun _ => Int.cast_min ..)
theorem int_sub (x y: (fixed ℤ)) :
    (hintCast (x - y): (fixed ℝ)) = hintCast x - hintCast y := hintCast_sub x y
theorem int_neg (x: (fixed ℤ)) :
    (hintCast (-x): (fixed ℝ)) = -hintCast x := hintCast_neg x
theorem int_abs (x: (fixed ℤ)) :
    (hintCast |x|: (fixed ℝ)) = |hintCast x|:= by rw [abs_eq_max_neg,int_max,hintCast_neg,← abs_eq_max_neg]
theorem int_intCast (n: ℤ) :
    (hintCast (n: (fixed ℤ)): (fixed ℝ)) = n := hintCast_intCast n
theorem int_hpow (x: (fixed ℤ)) (n: (fixed ℕ)) :
    (hintCast (x ^ n): (fixed ℝ)) = hintCast x ^ n := hintCast_hpow x n
theorem real_natCast (n: ℕ) :
    (std (n: ℝ): (fixed ℝ)) = n := rfl
theorem real_num (n: ℕ) [n.AtLeastTwo] :
    (std (ofNat(n): ℝ): (fixed ℝ)) = ofNat(n) := rfl
theorem real_one :
    (std (1: ℝ): (fixed ℝ)) = 1 := rfl
theorem real_zero :
    (std (0: ℝ): (fixed ℝ)) = 0 := rfl
theorem real_add (x y: ℝ) :
    (std (x + y): (fixed ℝ)) = std x + std y := std_add x y
theorem real_mul (x y: ℝ) :
    (std (x * y): (fixed ℝ)) = std x * std y := std_mul x y
theorem real_pow (x: ℝ) (n: ℕ) :
    (std (x ^ n): (fixed ℝ)) = std x ^ n := std_pow x n
theorem real_max (x y: ℝ) :
    (std (max x y): (fixed ℝ)) = max (std x) (std y) := (rep_std Stage.first (max x y)).unique (pmax (rep_std _ x) (rep_std _ y))
theorem real_min (x y: ℝ) :
    (std (min x y): (fixed ℝ)) = min (std x) (std y) := (rep_std Stage.first (min x y)).unique (pmin (rep_std _ x) (rep_std _ y))
theorem real_sub (x y: ℝ) :
    (std (x - y): (fixed ℝ)) = std x - std y := std_sub x y
theorem real_neg (x: ℝ) :
    (std (-x): (fixed ℝ)) = -std x := std_neg x
theorem real_abs (x: ℝ) :
    (std |x|: (fixed ℝ)) = |std x| := std_abs x
theorem real_intCast (n: ℤ) :
    (std (n: ℝ): (fixed ℝ)) = n := rfl
local instance: Proof.Setup ℝ := ⟨inferInstance,inferInstance,inferInstance⟩
theorem nat_sub (x y: (fixed ℕ)) :
    ((x-y: (fixed ℕ)): (fixed ℝ)) = max ((x: (fixed ℝ)) - y) 0 := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy x y
  refine Transfer.finish (j:=j) _ (fun i => ((a i - b i: ℕ): ℝ) = max ((a i: ℝ) - b i) 0) ?_ ?_
  · exact (phnat (α:=ℝ) (ps ha hb)).eq_iff (pmax (ps (phnat ha) (phnat hb)) (pz j))
  · intro i
    exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.castNatSub (K:=ℝ) (a i) (b i)
theorem nat_nonneg (x: (fixed ℕ)) :
    0 ≤ (x: (fixed ℝ)):= by
  exact trop_hnatCast x
theorem nat_div (x y: (fixed ℕ)) :
    ((x/y: (fixed ℕ)): (fixed ℝ)) ≤ x ∧
    x / y * y ≤ x ∧
    (y = 0 ∨ x < (x/y+1)*y) ∧
    (x/y = 0 ∨ y > 0) := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy x y
  refine Transfer.finish (j:=j) _ (fun i => ((a i / b i: ℕ): ℝ) ≤ a i ∧ a i / b i * b i ≤ a i ∧ (b i = 0 ∨ a i < (a i / b i+1)*b i) ∧ (a i / b i = 0 ∨ b i > 0)) ?_ ?_
  · have d := pd ha hb
    exact tr_and _ _ _ _ (ple (phnat (α:=ℝ) d) (phnat ha))
      (tr_and _ _ _ _ (ple (pm d hb) ha)
        (tr_and _ _ _ _ (tr_or _ _ _ _ (hb.eq_iff (pz j)) (plt ha (pm (pa d (po j)) hb)))
          (tr_or _ _ _ _ (d.eq_iff (pz j)) (plt (pz j) hb))))
  · intro i
    exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.castNatDiv (K:=ℝ) (a i) (b i)
theorem nat_mod (x y: (fixed ℕ)) :
    ((x % y: (fixed ℕ)): (fixed ℝ)) = x - y*↑(x/y) := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy x y
  refine Transfer.finish (j:=j) _ (fun i => ((a i % b i: ℕ): ℝ) = a i - b i*↑(a i / b i)) ?_ ?_
  · exact (phnat (α:=ℝ) (pmod ha hb)).eq_iff (ps (phnat ha) (pm (phnat hb) (phnat (pd ha hb))))
  · intro i
    exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.castNatMod (K:=ℝ) (a i) (b i)
theorem int_nat (x: (fixed ℕ)) :
    ((x: (fixed ℤ)): (fixed ℝ)) = x :=
  hintCast_hnatCast x
theorem nat_std (x: ℕ) :
    ((std x: (fixed ℕ)): (fixed ℝ)) = x :=
  hnatCast_std x
theorem int_std (x: ℤ) :
    ((std x: (fixed ℤ)): (fixed ℝ)) = x :=
  hintCast_std x
theorem real_div (x y: ℝ) :
    std (x / y) = std x / std y := std_div x y
theorem real_inv (x: ℝ) :
    std (x⁻¹) = (std x)⁻¹ := std_inv x
theorem real_zpow (x: ℝ) (z: ℤ) :
    std (x ^ z) = std x ^ z := std_zpow x z
theorem real_hnorm (x: ℝ) :
    std ‖x‖ = |std x| := real_abs x
theorem real_hdist (x y: ℝ) :
    std (dist x y) = |std x - std y|:= by rw [OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.realDist,real_abs,real_sub]
private theorem packsqrt {j : Stage} {a : Sample → ℝ} {x : Hy ℝ} (hx : Rep j x a) :
    Rep j (hsqrt x) (fun i => √((a i))) :=
  rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℝ) (fun ρ => √(ρ.2)) _
    (fixed ℝ) _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ x _ _ models_empty hx)
private theorem packfloor {j : Stage} {a : Sample → ℝ} {x : Hy ℝ} (hx : Rep j x a) :
    Rep j (hfloor x) (fun i => ⌊(a i)⌋) :=
  rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℤ) (fun ρ => ⌊ρ.2⌋) _
    (fixed ℤ) _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ x _ _ models_empty hx)
private theorem packceil {j : Stage} {a : Sample → ℝ} {x : Hy ℝ} (hx : Rep j x a) :
    Rep j (hceil x) (fun i => ⌈(a i)⌉) :=
  rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℤ) (fun ρ => ⌈ρ.2⌉) _
    (fixed ℤ) _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ x _ _ models_empty hx)
private theorem packnfloor {j : Stage} {a : Sample → ℝ} {x : Hy ℝ} (hx : Rep j x a) :
    Rep j (hnfloor x) (fun i => ⌊(a i)⌋₊) :=
  rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℕ) (fun ρ => ⌊ρ.2⌋₊) _
    (fixed ℕ) _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ x _ _ models_empty hx)
private theorem packnceil {j : Stage} {a : Sample → ℝ} {x : Hy ℝ} (hx : Rep j x a) :
    Rep j (hnceil x) (fun i => ⌈(a i)⌉₊) :=
  rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℕ) (fun ρ => ⌈ρ.2⌉₊) _
    (fixed ℕ) _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ x _ _ models_empty hx)
theorem real_sqrt (x: ℝ) :
    std (√x) = hsqrt (std x) := by
  exact (rep_std Stage.first (Real.sqrt x)).unique (packsqrt (rep_std _ x))
theorem hyper_sqrt (x: (fixed ℝ)) :
    0 ≤ hsqrt x ∧
    x ≤ hsqrt x^2 ∧
    (x < 0 ∨ hsqrt x^2 = x) ∧
    (hsqrt x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < hsqrt x) := by
  obtain ⟨stage,a,ha⟩ := exists_rep_hy x
  refine Transfer.finish (j:=stage) _ (fun i => 0 ≤ √(a i) ∧ a i ≤ √(a i)^2 ∧ (a i < 0 ∨ √(a i)^2 = a i) ∧ (√(a i) = 0 ∨ 0 < a i) ∧ (a i ≤ 0 ∨ 0 < √(a i))) ?_ ?_
  · have s := packsqrt ha
    have k := pnp 2 s
    have z := pz (α:=ℝ) stage
    exact tr_and _ _ _ _ (ple z s) (tr_and _ _ _ _ (ple ha k)
      (tr_and _ _ _ _ (tr_or _ _ _ _ (plt ha z) (k.eq_iff ha))
        (tr_and _ _ _ _ (tr_or _ _ _ _ (s.eq_iff z) (plt z ha))
          (tr_or _ _ _ _ (ple ha z) (plt z s)))))
  · intro i
    exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.realSqrt (a i)
theorem hyper_floor (x: (fixed ℝ)) :
    (hfloor x: (fixed ℝ)) ≤ x ∧ x < (hfloor x: (fixed ℝ)) + 1 := by
  obtain ⟨stage,a,ha⟩ := exists_rep_hy x
  refine Transfer.finish (j:=stage) _ (fun i => (⌊a i⌋: ℝ) ≤ a i ∧ a i < (⌊a i⌋: ℝ)+1) ?_ ?_
  · have h := phint (α:=ℝ) (packfloor ha)
    exact tr_and _ _ _ _ (ple h ha) (plt ha (pa h (po stage)))
  · intro i
    exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.realFloor (a i)
theorem hyper_ceil (x: (fixed ℝ)) :
    x ≤ (hceil x: (fixed ℝ)) ∧ (hceil x: (fixed ℝ)) < x + 1 := by
  obtain ⟨stage,a,ha⟩ := exists_rep_hy x
  refine Transfer.finish (j:=stage) _ (fun i => a i ≤ (⌈a i⌉: ℝ) ∧ (⌈a i⌉: ℝ) < a i+1) ?_ ?_
  · have h := phint (α:=ℝ) (packceil ha)
    exact tr_and _ _ _ _ (ple ha h) (plt h (pa ha (po stage)))
  · intro i
    exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.realCeil (a i)
theorem hyper_nfloor (x: (fixed ℝ)) :
    (hnfloor x: (fixed ℝ)) = max (hfloor x: (fixed ℝ)) 0 := by
  obtain ⟨stage,a,ha⟩ := exists_rep_hy x
  refine Transfer.finish (j:=stage) _ (fun i => (⌊a i⌋₊: ℝ) = max (⌊a i⌋: ℝ) 0) ?_ ?_
  · exact (phnat (α:=ℝ) (packnfloor ha)).eq_iff (pmax (phint (packfloor ha)) (pz stage))
  · intro i
    rw [OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.realNFloor]; exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.castIntToNat (K:=ℝ) _
theorem hyper_nceil (x: (fixed ℝ)) :
    (hnceil x: (fixed ℝ)) = max (hceil x: (fixed ℝ)) 0 := by
  obtain ⟨stage,a,ha⟩ := exists_rep_hy x
  refine Transfer.finish (j:=stage) _ (fun i => (⌈a i⌉₊: ℝ) = max (⌈a i⌉: ℝ) 0) ?_ ?_
  · exact (phnat (α:=ℝ) (packnceil ha)).eq_iff (pmax (phint (packceil ha)) (pz stage))
  · intro i
    rw [OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.realNCeil]; exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.castIntToNat (K:=ℝ) _
theorem hyper_powAdd (x: (fixed ℝ)) (m n: (fixed ℕ)) :
    x ^ (m+n) = x^m * x^n := by
  obtain ⟨j,a,b,hx,hm⟩ := pair_rep_hy x m
  obtain ⟨r,c,hn⟩ := (rep_std j ℕ).exists_rep n
  have h := hx.reidx r
  have g := hm.reidx r
  exact ((ppow h (pa g hn)).eq_iff (pm (ppow h g) (ppow h hn))).mpr
    (Eventually.of_forall fun _ => pow_add ..)
theorem hyper_powCast (x: (fixed ℝ)) (n: ℕ) :
    x ^ (n: (fixed ℕ)) = x ^ n := by
  obtain ⟨j,a,h⟩ := exists_rep_hy x
  exact (ppow h (rep_std j n)).unique (pnp n h)
theorem hyper_powStd (x: (fixed ℝ)) (n: ℕ) :
    x ^ (std n) = x ^ n := by
  exact hyper_powCast x n
theorem hyper_powNum (x: (fixed ℝ)) (n: ℕ) [n.AtLeastTwo] :
    x ^ (ofNat(n): (fixed ℕ)) = x ^ n := hyper_powCast x n
theorem hyper_powZero (x: (fixed ℝ)) :
    x ^ (0: (fixed ℕ)) = 1:= by simpa using (hyper_powCast x 0).trans (pow_zero _)
theorem hyper_powOne (x: (fixed ℝ)) :
    x ^ (1: (fixed ℕ)) = x:= by simpa using (hyper_powCast x 1).trans (pow_one _)
theorem hyper_powFacts (x: (fixed ℝ)) (n: (fixed ℕ)) :
    (0 ≤ x^n ∨ x < 0) ∧
    (0 < x^n ∨ x ≤ 0) ∧
    (1 ≤ x^n ∨ x < 1) := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy x n
  refine Transfer.finish (j:=j) _ (fun i => (0 ≤ a i^b i ∨ a i < 0) ∧ (0 < a i^b i ∨ a i ≤ 0) ∧ (1 ≤ a i^b i ∨ a i < 1)) ?_ ?_
  · have d := ppow ha hb
    have z := pz (α:=ℝ) j
    have o := po (α:=ℝ) j
    exact tr_and _ _ _ _ (tr_or _ _ _ _ (ple z d) (plt ha z))
      (tr_and _ _ _ _ (tr_or _ _ _ _ (plt z d) (ple ha z))
        (tr_or _ _ _ _ (ple o d) (plt ha o)))
  · intro i
    exact OAI_S2Pin.NumberTheory.RankCircuits.Cash.Rules.powFacts (K:=ℝ) (a i) (b i)
end OAI.NumberTheory.RankCircuits.Cash.NSARules
end
end

-- OAI.NumberTheory.RankCircuits.Lens.Cell
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Transfer NSA.Lift
namespace Slot
def Cell (s: Slot) (l r: (fixed ℝ)): Prop := s.a ≤ l ∧ l ≤ r ∧ r ≤ s.b
def clip (s: Slot) (x: (fixed ℝ)): (fixed ℝ) := min s.b (max s.a x)
def muOn (s: Slot) (l r: (fixed ℝ)): (fixed ℝ) :=
  s.t * (hlog (s.clip r) - hlog (s.clip l))
def nuOn (s: Slot) (l r: (fixed ℝ)): (fixed ℝ) :=
  s.t * ((s.clip l)⁻¹ - (s.clip r)⁻¹)
theorem full (s: Slot): s.Cell s.a s.b := ⟨le_rfl,s.lt.le,le_rfl⟩
theorem clip_bounds (s: Slot) (x: (fixed ℝ)): s.a ≤ s.clip x ∧ s.clip x ≤ s.b :=
  ⟨le_min s.lt.le (le_max_left ..),min_le_left ..⟩
variable {s: Slot} {l m r: (fixed ℝ)}
theorem clip_fix (h: s.a ≤ l) (e: l ≤ s.b): s.clip l = l:= by rw [clip,max_eq_right h,min_eq_right e]
theorem Cell.clip_left (c: s.Cell l r): s.clip l = l := clip_fix c.1 (c.2.1.trans c.2.2)
theorem Cell.clip_right (c: s.Cell l r): s.clip r = r := clip_fix (c.1.trans c.2.1) c.2.2
theorem Cell.muOn (c: s.Cell l r): s.muOn l r = s.t * hlog (r/l) := by
  rw [Slot.muOn,c.clip_left,c.clip_right]
  have l0: 0 < l := s.a_pos.trans_le c.1
  have r0: 0 < r := l0.trans_le c.2.1
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy l r
  suffices h: 0 < l → 0 < r → hlog r - hlog l = hlog (r/l) by rw [h l0 r0]
  refine Transfer.finish (j:=j) _ (fun i => 0 < a i → 0 < b i → Real.log (b i) - Real.log (a i) = Real.log (b i/a i)) ?_ ?_
  · exact tr_arrow _ _ _ _ (plt (pz j) ha) (tr_arrow _ _ _ _ (plt (pz j) hb)
      ((ps (rep_map Real.log hb) (rep_map Real.log ha)).eq_iff (rep_map Real.log (pd hb ha))))
  · intro i
    intro p q; rw [Real.log_div q.ne' p.ne']
theorem Cell.nuOn (c: s.Cell l r): s.nuOn l r = s.t * (l⁻¹ - r⁻¹) := by
  rw [Slot.nuOn,c.clip_left,c.clip_right]
theorem muOn_full (s: Slot): s.muOn s.a s.b = s.mu := by
  rw [s.full.muOn,mu]
  obtain ⟨j,A,h⟩ := exists_rep_hy s.I
  have l := rep_map Band.a h
  have r := rep_map Band.b h
  exact congrArg (s.t * ·) ((rep_map Real.log (pd r l)).unique (rep_map Band.ell h))
theorem nuOn_full (s: Slot): s.nuOn s.a s.b = s.nu := s.full.nuOn
theorem muOn_add (s: Slot) (l m r: (fixed ℝ)) :
    s.muOn l m + s.muOn m r = s.muOn l r:= by unfold muOn; ring
theorem nuOn_add (s: Slot) (l m r: (fixed ℝ)) :
    s.nuOn l m + s.nuOn m r = s.nuOn l r:= by unfold nuOn; ring
theorem muOn_self (s: Slot) (l: (fixed ℝ)): s.muOn l l = 0:= by simp [muOn]
theorem nuOn_self (s: Slot) (l: (fixed ℝ)): s.nuOn l l = 0:= by simp [nuOn]
theorem clip_mono (s: Slot) (h: l ≤ r): s.clip l ≤ s.clip r:= by unfold clip; gcongr
theorem muOn_nonneg (s: Slot) (h: l ≤ r): 0 ≤ s.muOn l r := by
  apply mul_nonneg s.t_pos.le
  have p: 0 < s.clip l := s.a_pos.trans_le (s.clip_bounds l).1
  have h' := s.clip_mono h
  rw [sub_nonneg]
  suffices h: 0 < s.clip l → s.clip l ≤ s.clip r → hlog (s.clip l) ≤ hlog (s.clip r) from h p h'
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy (s.clip l) (s.clip r)
  refine Transfer.finish (j:=j) _ (fun i => 0 < a i → a i ≤ b i → Real.log (a i) ≤ Real.log (b i)) ?_ ?_
  · exact tr_arrow _ _ _ _ (plt (pz j) ha) (tr_arrow _ _ _ _ (ple ha hb)
      (ple (rep_map Real.log ha) (rep_map Real.log hb)))
  · intro i
    exact fun p h => Real.log_le_log p h
theorem nuOn_nonneg (s: Slot) (h: l ≤ r): 0 ≤ s.nuOn l r := by
  apply mul_nonneg s.t_pos.le
  exact sub_nonneg.mpr ((inv_le_inv₀ (s.a_pos.trans_le (s.clip_bounds r).1) (s.a_pos.trans_le (s.clip_bounds l).1)).mpr (s.clip_mono h))
private theorem width (p: 0 < l) (q: 0 < r) :
    r - l ≤ r * hlog (r/l) ∧ l * hlog (r/l) ≤ r - l := by
  suffices h: 0 < l → 0 < r → r-l ≤ r*hlog (r/l) ∧ l*hlog (r/l) ≤ r-l from h p q
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy l r
  refine Transfer.finish (j:=j) _ (fun i => 0 < a i → 0 < b i → b i-a i ≤ b i*Real.log (b i/a i) ∧ a i*Real.log (b i/a i) ≤ b i-a i) ?_ ?_
  · have u := rep_map Real.log (pd hb ha)
    exact tr_arrow _ _ _ _ (plt (pz j) ha) (tr_arrow _ _ _ _ (plt (pz j) hb)
      (tr_and _ _ _ _ (ple (ps hb ha) (pm hb u)) (ple (pm ha u) (ps hb ha))))
  · intro i
    intro p q
    have A := Real.one_sub_inv_le_log_of_pos (div_pos q p)
    rw [inv_div] at A
    have B := Real.log_le_sub_one_of_pos (div_pos q p)
    field_simp at A B
    constructor <;> linarith
theorem Cell.width (c: s.Cell l r) :
    s.t * (r-l) ≤ r * s.muOn l r ∧ l * s.muOn l r ≤ s.t * (r-l) := by
  rw [c.muOn]
  have a := s.a_pos.trans_le c.1
  obtain ⟨h,k⟩ := Slot.width a (a.trans_le c.2.1)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h s.t_pos.le,mul_le_mul_of_nonneg_left k s.t_pos.le]
theorem Cell.ratio (c: s.Cell l r) :
    l * s.nuOn l r ≤ s.muOn l r ∧ s.muOn l r ≤ r * s.nuOn l r := by
  rw [c.nuOn]
  have l0: 0 < l := s.a_pos.trans_le c.1
  have r0: 0 < r := l0.trans_le c.2.1
  obtain ⟨a,b⟩ := c.width
  constructor
  · apply (mul_le_mul_iff_right₀ r0).mp
    field_simp
    linarith
  · apply (mul_le_mul_iff_right₀ l0).mp
    field_simp
    linarith
theorem Cell.mu_le (c: s.Cell l r): s.muOn l r ≤ (s.t/s.a) * (r-l) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ s.a_pos]
  nlinarith [c.width.2,mul_le_mul_of_nonneg_right c.1 (s.muOn_nonneg c.2.1)]
theorem abs_muOn (s: Slot) (l r: (fixed ℝ)): |s.muOn l r| ≤ s.mu := by
  have bounds (x: (fixed ℝ)) :
      hlog s.a ≤ hlog (s.clip x) ∧ hlog (s.clip x) ≤ hlog s.b := by
    have p := s.a_pos
    have h := s.clip_bounds x
    have mono (y z: (fixed ℝ)): 0 < y → y ≤ z → hlog y ≤ hlog z := by
      obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy y z
      refine Transfer.finish (j:=j) _ (fun i => 0 < a i → a i ≤ b i → Real.log (a i) ≤ Real.log (b i)) ?_ ?_
      · exact tr_arrow _ _ _ _ (plt (pz j) ha) (tr_arrow _ _ _ _ (ple ha hb)
          (ple (rep_map Real.log ha) (rep_map Real.log hb)))
      · intro i
        exact fun p h => Real.log_le_log p h
    exact ⟨mono _ _ p h.1,mono _ _ (p.trans_le h.1) h.2⟩
  rw [← muOn_full,muOn,muOn,s.full.clip_left,s.full.clip_right]
  rw [abs_mul,abs_of_pos s.t_pos]
  apply mul_le_mul_of_nonneg_left _ s.t_pos.le
  exact abs_le.mpr ⟨by linarith [bounds l,bounds r],by linarith [bounds l,bounds r]⟩
theorem abs_nuOn (s: Slot) (l r: (fixed ℝ)): |s.nuOn l r| ≤ s.nu := by
  have bounds (x: (fixed ℝ)) :
      s.b⁻¹ ≤ (s.clip x)⁻¹ ∧ (s.clip x)⁻¹ ≤ s.a⁻¹ := by
    have v := s.clip_bounds x
    have q := s.a_pos.trans_le v.1
    exact ⟨(inv_le_inv₀ (q.trans_le v.2) q).mpr v.2,(inv_le_inv₀ q s.a_pos).mpr v.1⟩
  unfold nuOn nu
  rw [abs_mul,abs_of_pos s.t_pos]
  apply mul_le_mul_of_nonneg_left _ s.t_pos.le
  exact abs_le.mpr ⟨by linarith [bounds l,bounds r],by linarith [bounds l,bounds r]⟩
set_option synthInstance.maxSize 2048 in
open scoped Classical in
def trim (s: Slot) (l r: (fixed ℝ)): Slot :=
  if h: s.a ≤ l ∧ l < r ∧ r ≤ s.b then
    Slot.mk (HB.mk l r (s.a_pos.trans_le h.1) h.2.1) s.t s.t_pos (by
      simp only [HB.a_mk,HB.b_mk]
      exact h.2.2.trans (s.b_le.trans (mul_le_mul_of_nonneg_left h.1 (by norm_num))))
  else s
theorem trim_t (s: Slot) (l r: (fixed ℝ)): (s.trim l r).t = s.t := by
  unfold trim; split <;> simp
theorem trim_le (s: Slot) (l r: (fixed ℝ)): s.trim l r ≤ s := by
  rw [le_def,trim_t,HB.subset]
  refine ⟨?_,le_rfl⟩
  unfold trim
  split
  · rename_i h; simpa using And.intro h.1 h.2.2
  · exact ⟨le_rfl,le_rfl⟩
theorem Cell.trim (c: s.Cell l r) (h: l < r) :
    (s.trim l r).a = l ∧ (s.trim l r).b = r := by
  unfold Slot.trim
  rw [dif_pos ⟨c.1,h,c.2.2⟩]
  simp [Slot.a,Slot.b]
theorem Cell.trim_mu (c: s.Cell l r) (h: l < r) :
    (s.trim l r).mu = s.muOn l r := by
  rw [← muOn_full,(full _).muOn,c.muOn,(c.trim h).1,(c.trim h).2,trim_t]
theorem Cell.trim_nu (c: s.Cell l r) (h: l < r) :
    (s.trim l r).nu = s.nuOn l r := by
  rw [nu,c.nuOn,(c.trim h).1,(c.trim h).2,trim_t]
theorem Mod.trim {g: Scale} (hs: s.Mod g) (l r: (fixed ℝ)) :
    (s.trim l r).Mod g := by
  have h := HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  have a := (s.trim l r).a_pos
  have b: (s.trim l r).a ≤ 2*s.a := (s.trim l r).lt.le.trans (h.2.trans s.b_le)
  refine ⟨?_,?_,by rw [trim_t]; exact hs.2.2⟩
  · have m := hs.1.add hs.1
    rw [← two_mul] at m
    exact Growth.Grow.trans (Growth.Grow.of_abs_le (by simpa [abs_of_pos a,abs_of_pos (a.trans_le b)] using b)) m
  · exact Growth.Grow.trans (Growth.Grow.of_abs_le (by
      rw [abs_of_pos (inv_pos.mpr a),abs_of_pos (inv_pos.mpr s.a_pos)]
      exact (inv_le_inv₀ a s.a_pos).mpr h.1)) hs.2.1
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Lens.Split
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {g h G: Scale} {kx: Sig G} {C: HX G kx}
namespace RadialView
variable {X Y: C.Obj}
def Split (P: RadialView X) (g: Scale) (U: X.Sub): Prop :=
  ∀ x,LeAt (g.eye G) ((P x).image U) U
namespace Split
variable {P: RadialView X} {Q: RadialView Y}
variable {U V: X.Sub} {a b: (fixed ℝ)} {z: X.El (g.eye G)}
theorem dot (s: P.Split g U) (x: (fixed ℝ)) (hz: U.contains z): U.contains (P x z) :=
  s x ((P x).mem_image_of_mem hz)
theorem mk (s: ∀ x (z: X.El (g.eye G)),U.contains z → U.contains (P x z)): P.Split g U := by
  intro x z hz; obtain ⟨u,hu,rfl⟩ := Hom.mem_image.mp hz
  exact s x u hu
theorem weaken (s: P.Split g U) (e: h ≤ g): P.Split h U :=
  fun x => (s x).weaken_eye e
theorem congr (s: P.Split g U) (e: EqAt (g.eye G) U V): P.Split g V := by
  exact mk fun x _ hz => e.1 (s.dot x (e.2 hz))
theorem bot: P.Split g ⊥ := by
  intro x
  rw [Hom.image_bot]
  exact .of_le le_rfl
theorem top: P.Split g ⊤ := by
  intro x
  exact .of_le le_top
theorem inf (s: P.Split g U) (t: P.Split g V): P.Split g (U ⊓ V) := by
  refine mk ?_; intro x z
  rw [Obj.Sub.mem_inf,Obj.Sub.mem_inf]
  exact fun h => ⟨s.dot x h.1,t.dot x h.2⟩
theorem sup (s: P.Split g U) (t: P.Split g V): P.Split g (U ⊔ V) := by
  refine mk ?_; intro x z
  rw [Obj.Sub.mem_sup,Obj.Sub.mem_sup]
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨_,s.dot x hu,_,t.dot x hv,(Hom.apply_add ..).symm⟩
theorem image (s: P.Split g U) {f: HX.Hom X Y}
    (comm: ∀ x,(Q x).comp f = f.comp (P x)) :
    Q.Split g (f.image U) := by
  refine mk ?_; intro x z
  rw [Hom.mem_image,Hom.mem_image]
  rintro ⟨u,hu,rfl⟩
  exact ⟨_,s.dot x hu,by simpa using Hom.congr (comm x).symm u⟩
theorem preimage (s: P.Split g U) {f: HX.Hom Y X}
    (comm: ∀ x,(P x).comp f = f.comp (Q x)) :
    Q.Split g (f.preimage U) := by
  refine mk ?_; intro x z
  rw [Hom.mem_preimage,Hom.mem_preimage,← Hom.comp_apply,← comm,Hom.comp_apply]
  exact s.dot x
theorem prod (s: P.Split g U) {T: Y.Sub} (t: Q.Split g T) :
    (P.prod Q).Split g (U.prod T) := by
  refine mk ?_; intro x z
  simp [RadialView.prod]
  exact fun hu hv => ⟨s.dot x hu,t.dot x hv⟩
theorem cut (s: P.Split g U) (on: P.On a b) (x: (fixed ℝ)): P.Split g ((P x).image U) :=
  s.image fun _ => on.comm _ _
theorem slice_le (s: P.Split g U) (l r: (fixed ℝ)): LeAt (g.eye G) ((P.slice l r).image U) U := by
  intro z hz; obtain ⟨u,hu,rfl⟩ := Hom.mem_image.mp hz
  rw [RadialView.slice,Hom.sub_apply]
  exact U.sub_mem (s.dot r hu) (s.dot l hu)
theorem slice (s: P.Split g U) (on: P.On a b) (l r: (fixed ℝ)) :
    P.Split g ((P.slice l r).image U) :=
  s.image fun _ => on.comm_slice _ _ _
theorem dim_slice_add (s: P.Split g U) (on: P.On a b)
    {l m r: (fixed ℝ)} (lm: l ≤ m) (mr: m ≤ r) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) (((P.slice l m).image U).dim.val + ((P.slice m r).image U).dim.val) (((P.slice l r).image U).dim.val) := by
  rw [← on.split_left lm mr,← on.split_right lm mr,Hom.image_comp,Hom.image_comp]
  have e := ((s.slice on l r) m).tiny
  rw [(on.proj m).leak] at e
  simp only [Scale.R.val_sub,Scale.R.val_add] at e
  exact e
end Split
end RadialView
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Lens.Sized
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {G: Scale} {kx: Sig G} {C: HX G kx}
namespace RadialView
variable {X Y: C.Obj}
set_option synthInstance.maxSize 2048 in
structure Sized (P: RadialView X) (s: Slot) (k: G.R := 1)
   : Prop extends On P s.a s.b where
  k0: 0 ≤ k
  klim: OAI.NumberTheory.RankCircuits.Growth.Grow (2) (k.val) (1)
  rank {l r: (fixed ℝ)} (c: s.Cell l r) :
    (P.slice l r).rank = k * G.res (s.muOn l r)
theorem slice_prod (P: RadialView X) (Q: RadialView Y) (l r: (fixed ℝ)) :
    (P.prod Q).slice l r = (P.slice l r).prod (Q.slice l r) := by
  apply Hom.ext; intro z; apply Obj.El.ext <;> simp [slice,prod]
namespace Sized
variable {s: Slot} {P: RadialView X} {Q: RadialView Y} {k j: G.R}
theorem prod (p: P.Sized s k) (q: Q.Sized s j) :
    (P.prod Q).Sized s (k+j) := by
  refine ⟨p.toOn.prod q.toOn,add_nonneg p.k0 q.k0,by rw [Scale.R.val_add]; exact p.klim.add q.klim,?_⟩
  intro l r c
  rw [slice_prod,add_mul,← p.rank c,← q.rank c]
  unfold Hom.rank
  rw [← Obj.Sub.dim_prod]
  congr 1
  apply Obj.Sub.ext; rw [Obj.El.forall_pair]
  simp [Hom.mem_range,Obj.El.exists_pair]
theorem dim (p: P.Sized s k): X.dim = k * G.res s.mu := by
  have := p.rank s.full
  rw [p.slice_all,s.muOn_full,Hom.rank,
    show (Hom.id X).range = ⊤ by apply Obj.Sub.ext; intro x; simp [Hom.mem_range]] at this
  exact this
theorem dim_slice_le (p: P.Sized s k) (U: X.Sub)
    {l r: (fixed ℝ)} (c: s.Cell l r) :
    ((P.slice l r).image U).dim ≤ k * G.res (s.muOn l r) := by
  rw [← p.rank c]
  exact Obj.Sub.dim_mono (Hom.image_le_range ..)
theorem dim_mod {g: Scale} (p: P.Sized s k) (hs: s.Mod g)
    (U: X.Sub): g.Mod U.dim.val := by
  have q: g.Mod k.val := by
    have z : (⊥:Scale).Mod k.val := by unfold Scale.Mod; rw [Scale.v_bot]; exact p.klim
    exact z.mono bot_le
  have t : g.Mod s.mu :=
    hs.2.2.mul (Scale.Mod.of_between g.mod_one s.ell_pos.le s.ell_lt.le)
  have d : g.Mod (G.res s.mu).val := by
    rcases le_total g G with e|e
    · exact Chart.res_small t e
    · exact (G.res s.mu).mod.mono e
  have m : g.Mod X.dim.val := by
    rw [p.dim,Scale.R.val_mul]
    exact q.mul d
  exact Scale.Mod.of_between m U.dim_nonneg U.dim_le
end Sized
end RadialView
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.ScaleEj
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth Filter NSA.ShelfModel NSA.Lift NSA.Transfer
private def ejBitsSpec :
    {f: ℕ → (fixed ℕ) // ∀ j: ℕ,f j = Qbits 510000000 ^ (j+1)} :=
  ⟨fun j => Qbits 510000000 ^ (j+1),fun _ => rfl⟩
def Ejbits (j: ℕ): (fixed ℕ) := ejBitsSpec.val j
def EjN (j: ℕ): (fixed ℕ) := 2 ^ Ejbits j
def Ej (j: ℕ): (fixed ℝ) := EjN j
theorem Ejbits_def (j: ℕ): Ejbits j = Qbits 510000000 ^ (j+1) :=
  ejBitsSpec.property j
theorem Ej_zero: Ej 0 = Q 510000000 := by
  simp [Ej,EjN,Ejbits_def,Q,QN]
theorem EjN_cast (j: ℕ): (EjN j: (fixed ℝ)) = Ej j := rfl
theorem Ej_exp (j: ℕ): hexp ((Ejbits j: (fixed ℝ)) * hlog 2) = Ej j := by
  obtain ⟨k,a,h⟩ := exists_rep_hy (Ejbits j)
  apply ((rep_map Real.exp (pm (phnat (α := ℝ) h) (rep_map Real.log (rep_std k (2 : ℝ))))).eq_iff
    (phnat (α := ℝ) (ppow (rep_std k (2 : ℕ)) h))).mpr
  apply Eventually.of_forall
  intro i
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  norm_cast
theorem hlog_Ej (j: ℕ): hlog (Ej j) = (Ejbits j: (fixed ℝ)) * hlog 2 := by
  rw [←Ej_exp]
  obtain ⟨stage,a,ha⟩ := exists_rep_hy ((Ejbits j: (fixed ℝ)) * hlog 2)
  exact ((rep_map Real.log (rep_map Real.exp ha)).eq_iff ha).mpr
    (Eventually.of_forall fun _ => Real.log_exp _)
private theorem ejBase: 2 ≤ (Qbits 510000000: (fixed ℝ)) := by
  apply le_trans _ (Qbits_cmp 510000000).1
  by_contra! h
  exact (logQ_large 510000000).2.1 ⟨1,by
    rw [abs_of_pos (logQ_large _).1,abs_one,mul_one,pow_one]
    exact h.le.trans (le_max_left ..)⟩
theorem Ejbits_trigger (j: ℕ) :
    (Ejbits j: (fixed ℝ)) = (Qbits 510000000: (fixed ℝ))^j * (Qbits 510000000: (fixed ℝ)) ∧
    (Qbits 510000000: (fixed ℝ)) ≤ Ejbits j ∧
    OAI.NumberTheory.RankCircuits.Growth.Grow ((Qbits 510000000: (fixed ℝ))) ((Ejbits j: (fixed ℝ))) (1) := by
  rw [Ejbits_def,hnatCast_pow]
  refine ⟨pow_succ ..,le_self_pow₀ (by linarith [ejBase]) (by omega),j+1,?_⟩
  rw [abs_pow,abs_one,mul_one]
  simp only [scale,max_eq_right (ejBase.trans (le_abs_self _))]; exact le_rfl
theorem log_Ej_trigger (j: ℕ) :
    hlog (Ej j) ≤ (Ejbits j: (fixed ℝ)) ∧
    (Ejbits j: (fixed ℝ)) ≤ 2 * hlog (Ej j) := by
  rw [hlog_Ej]
  have g: 0 ≤ (Ejbits j: (fixed ℝ)):= by rw [Ejbits_def,hnatCast_pow]; exact pow_nonneg (by linarith [ejBase]) _
  refine ⟨by simpa using mul_le_mul_of_nonneg_left hlog_two.2 g,?_⟩
  rw [← div_le_iff₀' (by norm_num: (0: (fixed ℝ)) < 2),← mul_one_div]
  exact mul_le_mul_of_nonneg_left hlog_two.1 g
theorem Ej_two_le (j: ℕ): 2 ≤ Ej j := by
  have hn: (2: (fixed ℕ)) ≤ EjN j := by
    rw [EjN,Ejbits_def]
    have q := Qbits_pos 510000000
    suffices f: 0 < Qbits 510000000 → (2: (fixed ℕ)) ≤ 2 ^ (Qbits 510000000 ^ (j+1)) from f q
    obtain ⟨stage,a,ha⟩ := exists_rep_hy (Qbits 510000000)
    refine Transfer.finish (j:=stage) _ (fun i => 0 < a i → 2 ≤ 2 ^ (a i ^ (j+1))) ?_ ?_
    · exact tr_arrow _ _ _ _ (plt (pz stage) ha) (ple (rep_std stage (2:ℕ))
        (ppow (rep_std stage (2:ℕ)) (pnp (j+1) ha)))
    · intro i
      intro q; exact le_self_pow₀ (by decide) (by positivity)
  unfold Ej
  simpa only [hnatCast_ofNat] using (hnatCast_le (α:=ℝ)).mpr hn
private theorem ejLogGap {i j: ℕ} (h: i < j) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (hlog (Ej i)) (hlog (Ej j)) := by
  rw [hlog_Ej,hlog_Ej,Ejbits_def,Ejbits_def,hnatCast_pow,hnatCast_pow]
  have t := ejBase
  have p: 0 < (Qbits 510000000: (fixed ℝ)):= by linarith
  have l: 0 < hlog 2:= by linarith [hlog_two.1]
  rintro ⟨n,e⟩
  apply (logQ_large 510000000).2.1
  refine ⟨n,?_⟩
  rw [abs_of_pos (logQ_large _).1,abs_one,mul_one]
  rw [abs_of_pos (by positivity),abs_of_pos (by positivity: 0 < (Qbits 510000000: (fixed ℝ))^(i+1)*hlog 2)] at e
  apply (Qbits_cmp _).1.trans
  apply (mul_le_mul_iff_left₀ (show 0 < (Qbits 510000000: (fixed ℝ))^(i+1)*hlog 2 by positivity)).mp
  refine le_trans ?_ e
  rw [← mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) l.le
theorem Ej_gap {i j: ℕ} (h: i < j): OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Ej i) (1) (Ej j) := by
  have hm: (Ejbits i: (fixed ℝ)) * (Qbits 510000000: (fixed ℝ)) ≤ Ejbits j := by
    rw [Ejbits_def i,Ejbits_def j,hnatCast_pow,hnatCast_pow,←pow_succ]
    exact pow_le_pow_right₀ (by linarith [ejBase]) (by omega)
  rw [←Ej_exp,←Ej_exp]
  apply hexp_gap
  · rw [Ej_exp]; exact Ej_two_le i
  · rw [← hlog_Ej,hlog_Ej,Ejbits_def,hnatCast_pow]; exact mul_pos (pow_pos (by linarith [ejBase]) _) (by linarith [hlog_two.1])
  · rw [← hlog_Ej,← hlog_Ej]; exact ejLogGap h
theorem Ej_trigger (j: ℕ) :
    Ej j ≥ Ej 0 ∧ Ej 0 = Q 510000000 ∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Ej j) (1) (Q 510000001) := by
  refine ⟨?_,Ej_zero,?_⟩
  · change Ej 0 ≤ Ej j
    rcases Nat.eq_zero_or_pos j with rfl|h
    · exact le_rfl
    have z : Much (Ej 0) 1 (Ej j) := Ej_gap h
    have t : Grow (Ej 0) (Ej 0) 1 := Grow.base_of_le le_rfl
    have p : Much (Ej 0) (Ej 0) (Ej j) := t.trans_much z
    simpa only [abs_of_pos (zero_lt_two.trans_le (Ej_two_le 0)),
      abs_of_pos (zero_lt_two.trans_le (Ej_two_le j))] using p.abs_lt.le
  rw [←Ej_exp,←Q_exp]
  apply hexp_gap
  · rw [Ej_exp]; exact Ej_two_le j
  · rw [← hlog_Q]; exact (logQ_large _).1
  · rw [← hlog_Q]
    intro k
    apply logQ_gap (show 510000000 < 510000001 by decide)
    have b := (Qbits_cmp 510000000).2
    have a := (logQ_large 510000000).1
    have pos : 0 < (Qbits 510000000 : Hy ℝ) := zero_lt_two.trans_le ejBase
    have u : Grow 2 (Qbits 510000000:Hy ℝ) (hlog (Q 510000000)) := by
      refine ⟨1,?_⟩
      simpa only [scale,pow_one,abs_of_pos pos,abs_of_pos a,abs_of_pos (show (0:Hy ℝ) < 2 by norm_num),max_self] using b
    have g : Grow (hlog (Q 510000000)) (Qbits 510000000:Hy ℝ) 1 :=
      (Grow.weaken u).trans (Grow.base_of_le le_rfl)
    have d : Grow (hlog (Q 510000000)) (hlog 2) 1 :=
      Grow.of_abs_le (by rw [abs_one,abs_of_pos (by linarith [hlog_two.1])]; exact hlog_two.2)
    rw [Ejbits_def,hnatCast_pow] at k
    have m := (Grow.pow g (j+1)).mul d
    rw [one_pow,one_mul] at m
    exact (Grow.weaken k).trans m
theorem Ej_below (j: ℕ): BelowHorizon (Ej j) := by
  intro h
  have z : Much (Ej j) 1 (Q 510000001) := (Ej_trigger j).2.2
  have u : Much (Ej j) (Ej j) (Q 510000001) := (Grow.base_of_le le_rfl).trans_much z
  exact Q_below 510000001 (Grow.change h (Grow.base_of_le u.abs_lt.le))
def EjS (j: ℕ): Scale := .of (Ej j) (Ej_below j)
theorem EjS_cmp (j: ℕ) :
    (OAI.NumberTheory.RankCircuits.Growth.Grow (Ej j) ((EjS j).v) (1)) ∧ (OAI.NumberTheory.RankCircuits.Growth.Grow ((EjS j).v) (Ej j) (1)) :=
  Scale.v_of _ _
example : EjS 10 < EjS 20 := by
  intro h
  exact Ej_gap (show 10 < 20 by decide) (Grow.change (Grow.change (EjS_cmp 20).2 h) (EjS_cmp 10).1)
example : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (hlog (Ej 40)) (hlog (Ej 41)) := ejLogGap (by decide)
end OAI.NumberTheory.RankCircuits.ScaleSeq
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Transfer
namespace Slot
instance : PartialOrder Slot where
  lt s t := s ≤ t ∧ ¬ t ≤ s
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl s:= by simp [le_def,HB.subset]
  le_trans := by
    simp only [le_def,HB.subset]
    intro s t u h g
    exact ⟨⟨g.1.1.trans h.1.1,h.1.2.trans g.1.2⟩,h.2.trans g.2⟩
  le_antisymm := by
    simp only [le_def,HB.subset]
    intro s t h g
    exact ext (HB.ext (g.1.1.antisymm h.1.1) (h.1.2.antisymm g.1.2)) (h.2.antisymm g.2)
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.TensorLift
section
namespace OAI.NumberTheory.RankCircuits.Square
variable {K: Type*} [Field K] [NumberField K]
def TensorLift (p: Nat.Primes) (f: Gal(K/ℚ) → K): Prop :=
  ∀ S: Subring (Gal(K/ℚ) → K),
    (∀ a: K,(∀ v: FinEmb K p,‖v a‖ ≤ 1) →
      (fun _ => a) ∈ S ∧ (fun σ => σ.symm a) ∈ S) →
    f ∈ S
theorem TensorLift.mul {p: Nat.Primes} {f g: Gal(K/ℚ) → K}
    (hf: TensorLift p f) (hg: TensorLift p g) :
    TensorLift p (f*g) :=
  fun S k => S.mul_mem (hf S k) (hg S k)
theorem TensorLift.one (p: Nat.Primes): TensorLift p (1: Gal(K/ℚ) → K) :=
  fun S _ => S.one_mem
theorem TensorLift.prod {p: Nat.Primes} {I: Type*} {s: Finset I}
    {f: I → Gal(K/ℚ) → K} (h: ∀ i ∈ s,TensorLift p (f i)) :
    TensorLift p (∏ i ∈ s,f i) :=
  fun S k => S.prod_mem (fun i hi => h i hi S k)
end OAI.NumberTheory.RankCircuits.Square
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Tariff
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA NSA.Lift Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Growth NF
namespace Params
open Classical
variable (z:Params)

set_option maxHeartbeats 1500000 in
private theorem rep_brAdd {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {P : Obj.{0}} {aP : (i : Sample) → Type 0} (hP : Rep j P aP)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {x : Arr P (NF.mat k I I)} {ax : (i : Sample) → (aP i) → Matrix (aI i) (aI i) (ak i).K} (hx : Rep j x ax)
    {y : Arr P (NF.mat k I I)} {ay : (i : Sample) → (aP i) → Matrix (aI i) (aI i) (ak i).K} (hy : Rep j y ay) :
    Rep j (brAdd k P I x y) (fun i => (ax i)+(ay i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hP) hI) hx) hy)

set_option maxHeartbeats 1500000 in
private theorem rep_brNeg {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {P : Obj.{0}} {aP : (i : Sample) → Type 0} (hP : Rep j P aP)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {x : Arr P (NF.mat k I I)} {ax : (i : Sample) → (aP i) → Matrix (aI i) (aI i) (ak i).K} (hx : Rep j x ax) :
    Rep j (brNeg k P I x) (fun i => -(ax i)) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hP) hI) hx)

set_option maxHeartbeats 1500000 in
private theorem rep_brMul {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {P : Obj.{0}} {aP : (i : Sample) → Type 0} (hP : Rep j P aP)
    {I : Obj.{0}} {aI : (i : Sample) → Type 0} (hI : Rep j I aI)
    {x : Arr P (NF.mat k I I)} {ax : (i : Sample) → (aP i) → Matrix (aI i) (aI i) (ak i).K} (hx : Rep j x ax)
    {y : Arr P (NF.mat k I I)} {ay : (i : Sample) → (aP i) → Matrix (aI i) (aI i) (ak i).K} (hy : Rep j y ay)
    (h : IsHFinite I) (ah : ∀ i, Finite (aI i)) :
    Rep j (brMul k P I x y h) (fun i => (letI := (ah i); letI := Fintype.ofFinite (aI i); (ax i)*(ay i))) :=
  rep_read _ _ _ _ _ _ _ (models_assumeProof ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.2 → Matrix ρ.2 ρ.2 ρ.1.1.2.K))) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Finite ρ.1.1.2) (IsHFinite I) _ h _ ah (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hk) hP) hI) hx) hy))
section
variable {z:Params} {j:Stage} {k:Sample→ StationField} {u:Sample→ Type}
    {X Y:z.mat} {A B:∀ i,Matrix (u i) (u i) (k i).K}
private theorem takeM (z:Params) (X Y:z.mat):
    ∃ j,∃ k:Sample→ StationField,∃ u:Sample→ Type,∃ A B:∀ i,Matrix (u i) (u i) (k i).K,
      Rep j z.k k ∧ Rep j z.L u ∧ Rep j X A ∧ Rep j Y B ∧ (∀ i,Finite (u i)) := by
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  have m:= rep_mat g p p
  obtain ⟨r,A,a⟩:= m.exists_rep X
  obtain ⟨v,B,b⟩:= (m.reidx r).exists_rep Y
  obtain ⟨q,_,w⟩:= reindex_of_eventually ((rep_finite ((p.reidx r).reidx v)).mp z.finite.out)
  exact ⟨_,_,_,_,_,((g.reidx r).reidx v).reidx q,((p.reidx r).reidx v).reidx q,
    (a.reidx v).reidx q,b.reidx q,w⟩

end
section
variable {z:Params} {j:Stage} {k:Sample→ StationField} {u:Sample→ Type}
    {X Y:z.branch} {A B:∀ i,((k i).K ≃ₐ[ℚ] (k i).K)→ Matrix (u i) (u i) (k i).K}
private theorem takeB (z:Params) (X Y:z.branch):
    ∃ j,∃ k:Sample→ StationField,∃ u:Sample→ Type,∃ A B:∀ i,((k i).K ≃ₐ[ℚ] (k i).K)→ Matrix (u i) (u i) (k i).K,
      Rep j z.k k ∧ Rep j z.L u ∧ Rep j X A ∧ Rep j Y B ∧ (∀ i,Finite (u i)) := by
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  have m:= rep_arr (rep_Gal g) (rep_mat g p p)
  obtain ⟨r,A,a⟩:= m.exists_rep X
  obtain ⟨v,B,b⟩:= (m.reidx r).exists_rep Y
  obtain ⟨q,_,w⟩:= reindex_of_eventually ((rep_finite ((p.reidx r).reidx v)).mp z.finite.out)
  exact ⟨_,_,_,_,_,((g.reidx r).reidx v).reidx q,((p.reidx r).reidx v).reidx q,
    (a.reidx v).reidx q,b.reidx q,w⟩

end
theorem ok_zero:z.OK 0:= by
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  exact (rep_OK g p p (rep_matrixZero g p p)).mpr (Eventually.of_forall fun _=> integral_zero)
theorem ok_one:z.OK 1:= by
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  exact (rep_OK g p p (rep_matrixOne g p)).mpr (Eventually.of_forall fun _=> integral_one)
theorem OK.add {z} {A B} (h:OK z A) (j:z.OK B):z.OK (A+B):= by
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A B
  apply (rep_OK g p p (rep_matrixAdd g p p a b)).mpr
  filter_upwards [(rep_OK g p p a).mp h,(rep_OK g p p b).mp j] with i ha hb
  exact ha.add hb
theorem OK.neg {z} {A} (h:OK z A):z.OK (-A):= by
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A A
  apply (rep_OK g p p (rep_matrixNeg g p p a)).mpr
  filter_upwards [(rep_OK g p p a).mp h] with i ha
  exact ha.neg
theorem OK.mul {z} {A B} (h:OK z A) (j:z.OK B):z.OK (A*B):= by
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A B
  apply (rep_OK g p p (rep_mmul g p p p a b z.finite.out w)).mpr
  filter_upwards [(rep_OK g p p a).mp h,(rep_OK g p p b).mp j] with i ha hb
  letI:= w i
  letI:= Fintype.ofFinite (u i)
  exact ha.mul hb
theorem ht_add (A B) :
    z.ht (A+B) ≤ max (z.ht A) (z.ht B) + 1/(z.n:(fixed ℝ)):= by
  unfold ht
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A B
  rw [max_div_div_right z.on_n.1.le,← add_div]
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  apply (ple (rep_ht g p p (rep_matrixAdd g p p a b)) (pa (pmax (rep_ht g p p a) (rep_ht g p p b)) (po s))).mpr
  apply Eventually.of_forall
  intro i
  letI:= w i
  exact rowHt_add (X i) (Y i)
theorem ht_mul (A B) :
    z.ht (A*B) ≤ z.ht A + z.ht B:= by
  unfold ht
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A B
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  apply (ple (rep_ht g p p (rep_mmul g p p p a b z.finite.out w)) (pa (rep_ht g p p a) (rep_ht g p p b))).mpr
  apply Eventually.of_forall
  intro i
  letI:= w i
  letI:= Fintype.ofFinite (u i)
  exact rowHt_mul (X i) (Y i)
@[simp] theorem ht_neg (A):z.ht (-A) = z.ht A:= by
  unfold ht
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A A
  apply congrArg (fun x:Hy ℝ=> x / (z.n:Hy ℝ))
  apply ((rep_ht g p p (rep_matrixNeg g p p a)).eq_iff (rep_ht g p p a)).mpr
  apply Eventually.of_forall
  intro i
  letI:= w i
  exact rowHt_neg (X i)
theorem priceB_add (A B:z.branch) :
    z.priceB (A+B) ≤ z.priceB A + z.priceB B + 1/(z.n:(fixed ℝ)):= by
  unfold priceB
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeB z A B
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  apply (ple (rep_total g p p (rep_Gal g) (rep_brAdd g (rep_Gal g) p a b)) (pa (pa (rep_total g p p (rep_Gal g) a) (rep_total g p p (rep_Gal g) b)) (po s))).mpr
  apply Eventually.of_forall
  intro i
  letI:= w i
  exact commonPrice_add (X i) (Y i)
theorem priceB_mul (A B:z.branch) :
    z.priceB (A*B) ≤ z.priceB A + z.priceB B:= by
  unfold priceB
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeB z A B
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  apply (ple (rep_total g p p (rep_Gal g) (rep_brMul g (rep_Gal g) p a b z.finite.out w)) (pa (rep_total g p p (rep_Gal g) a) (rep_total g p p (rep_Gal g) b))).mpr
  apply Eventually.of_forall
  intro i
  letI:= w i
  letI:= Fintype.ofFinite (u i)
  exact commonPrice_mul (X i) (Y i)
@[simp] theorem priceB_neg (A:z.branch) :
    z.priceB (-A) = z.priceB A:= by
  unfold priceB
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeB z A A
  apply congrArg (fun x:Hy ℝ=> x / (z.n:Hy ℝ))
  apply ((rep_total g p p (rep_Gal g) (rep_brNeg g (rep_Gal g) p a)).eq_iff (rep_total g p p (rep_Gal g) a)).mpr
  apply Eventually.of_forall
  intro i
  letI:= w i
  exact commonPrice_neg (X i)
theorem vert_add (A B:z.mat):z.vert (A+B) = (z.vert A+z.vert B):= by
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A B
  exact (rep_iconst (rep_Gal g) (rep_mat g p p) (rep_matrixAdd g p p a b)).unique (rep_brAdd g (rep_Gal g) p (rep_iconst (rep_Gal g) (rep_mat g p p) a) (rep_iconst (rep_Gal g) (rep_mat g p p) b))
theorem vert_mul (A B:z.mat):z.vert (A*B) = (z.vert A*z.vert B):= by
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A B
  exact (rep_iconst (rep_Gal g) (rep_mat g p p) (rep_mmul g p p p a b z.finite.out w)).unique (rep_brMul g (rep_Gal g) p (rep_iconst (rep_Gal g) (rep_mat g p p) a) (rep_iconst (rep_Gal g) (rep_mat g p p) b) z.finite.out w)
theorem vert_neg (A:z.mat):z.vert (-A) = (-z.vert A):= by
  obtain ⟨s,k,u,X,Y,g,p,a,b,w⟩:= takeM z A A
  exact (rep_iconst (rep_Gal g) (rep_mat g p p) (rep_matrixNeg g p p a)).unique (rep_brNeg g (rep_Gal g) p (rep_iconst (rep_Gal g) (rep_mat g p p) a))
theorem vert_one:z.vert 1 = 1:= by
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  exact (rep_iconst (rep_Gal g) (rep_mat g p p) (rep_matrixOne g p)).unique (rep_iconst (rep_Gal g) (rep_mat g p p) (rep_matrixOne g p))
theorem vert_zero:z.vert 0 = 0:= by
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  exact (rep_iconst (rep_Gal g) (rep_mat g p p) (rep_matrixZero g p p)).unique (rep_iconst (rep_Gal g) (rep_mat g p p) (rep_matrixZero g p p))
theorem price_add (A B) :
    z.price (A+B) ≤ z.price A + z.price B + 1/(z.n:(fixed ℝ)):= by
  simpa only [← vert_add,priceB_vert] using z.priceB_add (z.vert A) (z.vert B)
theorem price_mul (A B) :
    z.price (A*B) ≤ z.price A + z.price B:= by
  simpa only [← vert_mul,priceB_vert] using z.priceB_mul (z.vert A) (z.vert B)
@[simp] theorem price_neg (A):z.price (-A) = z.price A:= by
  simpa only [← vert_neg,priceB_vert] using z.priceB_neg (z.vert A)
@[simp] theorem ht_zero:z.ht 0 = 0:= by
  unfold ht
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  have e:NF.ht (0:z.mat) = 0:= by
    apply ((rep_ht g p p (rep_matrixZero g p p)).eq_iff (pz s)).mpr
    filter_upwards [(rep_finite p).mp z.finite.out] with i h
    exact rowHt_zero
  rw [e,zero_div]
theorem price_zero:z.price 0 = 0 :=
  le_antisymm ((z.price_le z.ok_zero).trans_eq z.ht_zero) (z.price_nonneg _)
@[simp] theorem priceB_zero:z.priceB 0 = 0:= by
  rw [← z.vert_zero,priceB_vert,price_zero]
@[simp] theorem htB_zero:z.htB 0 = 0:= by
  rw [← z.vert_zero,htB_vert,ht_zero]
@[simp] theorem ht_one:z.ht 1 = 0:= by
  unfold ht
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  have e:NF.ht (1:z.mat) = 0:= by
    apply ((rep_ht g p p (rep_matrixOne g p)).eq_iff (pz s)).mpr
    filter_upwards [(rep_finite p).mp z.finite.out] with i h
    exact rowHt_one
  rw [e,zero_div]
theorem price_one:z.price 1 = 0 :=
  le_antisymm ((z.price_le z.ok_one).trans_eq z.ht_one) (z.price_nonneg _)
@[simp] theorem priceB_one:z.priceB 1 = 0:= by
  rw [← z.vert_one,priceB_vert,price_one]
@[simp] theorem htB_one:z.htB 1 = 0:= by
  rw [← z.vert_one,htB_vert,ht_one]
private theorem nInvMod:z.d.Mod (1/(z.n:(fixed ℝ))):= by
  have p:= z.on_n.1
  have u:1 ≤ (z.n:(fixed ℝ)):= by simpa using (hnatCast_le (α:=ℝ)).mpr (hnat_lt.mp z.n_pos)
  refine Scale.mod_iff.mpr ⟨0,?_⟩
  rw [abs_of_pos (one_div_pos.mpr p),pow_zero,div_le_iff₀ p,one_mul]
  exact u
variable {z} in
set_option maxHeartbeats 800000 in
theorem Cheap.add {A B} (h:z.Cheap A) (j:z.Cheap B):z.Cheap (A+B):= by
  have k:= z.price_add A B
  exact Growth.Grow.trans (Growth.Grow.of_abs_le
    ((abs_of_nonneg (z.price_nonneg _)).le.trans (k.trans (le_abs_self _)))) (Scale.Mod.add (Scale.Mod.add h j) z.nInvMod)
variable {z} in
set_option maxHeartbeats 800000 in
theorem Cheap.mul {A B} (h:z.Cheap A) (j:z.Cheap B):z.Cheap (A*B):= by
  have k:= z.price_mul A B
  exact Growth.Grow.trans (Growth.Grow.of_abs_le
    ((abs_of_nonneg (z.price_nonneg _)).le.trans (k.trans (le_abs_self _)))) (Scale.Mod.add h j)
variable {z} in
theorem Cheap.neg {A} (h:z.Cheap A):z.Cheap (-A):= by unfold Cheap; rw [price_neg]; exact h
variable {z} in
set_option maxHeartbeats 800000 in
theorem CheapB.add {A B} (h:z.CheapB A) (j:z.CheapB B):z.CheapB (A+B):= by
  have k:= z.priceB_add A B
  exact Growth.Grow.trans (Growth.Grow.of_abs_le
    ((abs_of_nonneg (z.priceB_nonneg _)).le.trans (k.trans (le_abs_self _)))) (Scale.Mod.add (Scale.Mod.add h j) z.nInvMod)
variable {z} in
set_option maxHeartbeats 800000 in
theorem CheapB.mul {A B} (h:z.CheapB A) (j:z.CheapB B):z.CheapB (A*B):= by
  have k:= z.priceB_mul A B
  exact Growth.Grow.trans (Growth.Grow.of_abs_le
    ((abs_of_nonneg (z.priceB_nonneg _)).le.trans (k.trans (le_abs_self _)))) (Scale.Mod.add h j)
variable {z} in
theorem CheapB.neg {A} (h:z.CheapB A):z.CheapB (-A):= by unfold CheapB; rw [priceB_neg]; exact h
variable {z}
theorem Pass.neg {x y A} (h:z.Pass x y A):z.Pass x y (-A) :=
  ⟨h.left,h.right,h.ok.neg,by rw [ht_neg]; exact h.covers⟩
private theorem coversTiny {a b c:(fixed ℝ)} (h:z.sharp.Tiny (max (a-b) 0))
    (k:z.sharp.Tiny c) {x:(fixed ℝ)} (e:x ≤ a+c) :
    z.sharp.Tiny (max (x-b) 0):= by
  refine Scale.tiny_iff.mpr fun n=> ?_
  have m:= Scale.tiny_iff.mp (h.add k) n
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_lt (by linarith [le_max_left (a-b) 0,le_abs_self (max (a-b) 0+c)]) ((abs_nonneg _).trans_lt m)
theorem Pass.add {x y A B} (h:z.Pass x y A) (j:z.Pass x y B):z.Pass x y (A+B) :=
  ⟨h.left,h.right,h.ok.add j.ok,by
    have s:z.sharp.Tiny (1/(z.n:(fixed ℝ))):= by
      have t:= z.bounds.1.abs_lt
      rw [abs_one] at t
      have a:= (Growth.Grow.of_abs_le (g:=z.sharp.v) (x:=1) (y:=(z.T:(fixed ℝ))^4)
        (by rw [abs_one,abs_pow]; exact one_le_pow₀ t.le)).trans_much z.bounds.2
      intro u
      obtain ⟨i,m⟩ := u
      apply a
      refine ⟨i,?_⟩
      rw [abs_one,abs_div,abs_one,← mul_div_assoc,mul_one,le_div_iff₀ (abs_pos.mpr z.on_n.1.ne'),one_mul] at m
      simpa using m
    have k:= z.ht_add A B
    rcases le_total (z.ht A) (z.ht B) with l|l
    · rw [max_eq_right l] at k
      exact coversTiny j.covers s (by linarith)
    · rw [max_eq_left l] at k
      exact coversTiny h.covers s (by linarith)⟩
theorem Pass.mul {x y w A B} (h:z.Pass y w A) (j:z.Pass x y B):z.Pass x w (A*B) :=
  ⟨j.left,h.right,h.ok.mul j.ok,by
    apply coversTiny h.covers (show z.sharp.Tiny (max (x + z.ht B - y) 0) from j.covers)
    linarith [z.ht_mul A B,le_max_left (x+z.ht B-y) 0]⟩
theorem Width.pass {x y} (h:z.Width x) (j:z.Width y) (he:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (x) (y)) :
    z.Pass x y 1 :=
  ⟨h,j,z.ok_one,by rw [ht_one,add_zero]; exact he⟩
theorem Width.diag {x} (h:z.Width x):z.Pass x x 1 :=
  h.pass h (AlmostLE.of_le le_rfl)
variable (z)
section
variable {z:Params} {j:Stage} {k:Sample→ StationField} {u:Sample→ Type}
    {x:z.k.K} {a:∀ i,(k i).K}
set_option maxHeartbeats 360000 in
private theorem rWhole {j : Stage}
    {k : Hy StationField} {ak : (i : Sample) → StationField} (hk : Rep j k ak)
    {x : NF.K k} {ax : (i : Sample) → (ak i).K} (hx : Rep j x ax) :
    Tr j (NF.Whole x) (fun i => IsIntegral ℤ (ax i)) := by
  have m := models_push ((_ : PUnit.{1}) × StationField) (fun ρ => ρ.2.K) (NF.K k) _ x _ ax
    (models_push PUnit.{1} (fun _ => StationField) (fixed StationField) empty k _ ak
      (models_empty (j:=j)) hk) hx
  have w := tr_readProp _ (fun ρ => IsIntegral ℤ ρ.2) _ _ m
  exact w
private theorem rScalar (g:Rep j z.k k) (p:Rep j z.L u) (h:Rep j x a):
    Rep j (z.scalar x) (fun i=> a i • (1:Matrix (u i) (u i) (k i).K)) := by
  exact rep_matrixSMul g p p h (rep_matrixOne g p)
private theorem rNatP {p:HPrime} {b:Sample→ Nat.Primes} (hp:Rep j p b):
    Rep j p.nat (fun i=> (b i).val) :=
  rep_map (fun a : Nat.Primes => a.val) hp
private theorem rPow {p:HPrime} {b:Sample→ Nat.Primes} {e:Hy ℤ} {E:Sample→ ℤ}
    (g:Rep j z.k k) (l:Rep j z.L u) (hp:Rep j p b) (he:Rep j e E):
    Rep j (z.powMat p e) (fun i=> ((b i).val:(k i).K)^E i • (1:Matrix (u i) (u i) (k i).K)) := by
  apply rScalar g l
  exact rep_read ((_:((_:((_:PUnit.{1}) × (StationField))) × (Nat.Primes))) × (ℤ)) (fun ρ=> ρ.1.1.2.K) (fun ρ=> (ρ.1.2.val:ρ.1.1.2.K)^ρ.2) _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty g) hp) he)
end
private theorem takeField (x:z.k.K): ∃ j,∃ k:Sample→ StationField,∃ u:Sample→ Type,
    ∃ a:∀ i,(k i).K,Rep j z.k k ∧ Rep j z.L u ∧ Rep j x a := by
  obtain ⟨s,k,u,g,p⟩:= pair_rep_hy z.k z.L
  obtain ⟨r,a,h⟩:= (rep_K g).exists_rep x
  exact ⟨_,_,_,_,g.reidx r,p.reidx r,h⟩
theorem ok_scalar {x} (hx:NF.Whole x):z.OK (z.scalar x):= by
  obtain ⟨s,k,u,a,g,p,h⟩:= z.takeField x
  apply (rep_OK g p p (rScalar g p h)).mpr
  filter_upwards [(rWhole g h).mp hx] with i t
  exact integral_one.smul t
theorem ht_scalar (x):z.ht (z.scalar x) ≤ NF.home x / z.n := by
  obtain ⟨s,k,u,a,g,p,h⟩:= z.takeField x
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  apply (ple (rep_ht g p p (rScalar g p h)) (rep_home g h)).mpr
  filter_upwards [(rep_finite p).mp z.finite.out] with i w
  exact (rowHt_smul ..).trans (by rw [rowHt_one,add_zero])
theorem price_scalar {x} (hx:NF.Whole x):z.price (z.scalar x) ≤ NF.home x / z.n :=
  (z.price_le (z.ok_scalar hx)).trans (z.ht_scalar x)
theorem price_scalar_inv {x} (hx:NF.Whole x) (h:x ≠ 0) :
    z.price (z.scalar x⁻¹) ≤ NF.home x / z.n := by
  obtain ⟨s,k,u,a,g,p,r⟩:= z.takeField x
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  apply (ple (rep_price g p p (rScalar g p (rep_fieldInv g r))) (rep_home g r)).mpr
  filter_upwards [(rep_finite p).mp z.finite.out,(rWhole g r).mp hx,
    (tr_not _ _ (r.eq_iff (rep_fieldZero g))).mp h] with i f b e
  refine Clear.rowPrice_le ⟨e,b,?_,le_rfl,?_⟩
  · rw [smul_smul,mul_inv_cancel₀ e,one_smul]; exact integral_one
  · rw [smul_smul,mul_inv_cancel₀ e,one_smul,rowHt_one]
    exact house_nonneg _
private theorem nnWhole (n):NF.Whole (z.k.nn n):= by
  obtain ⟨j,k,N,g,h⟩:= pair_rep_hy z.k n
  exact (rWhole g (rep_nn g h)).mpr (Eventually.of_forall fun _=> isIntegral_natCast _)
def natMat (n:Hy ℕ):=z.scalar (z.k.nn n)
theorem ok_natMat (n):z.OK (z.natMat n):=z.ok_scalar (z.nnWhole _)
def logSize (n:Hy ℕ):Hy ℝ:=hlog n / z.n
theorem home_nn (n):NF.home (z.k.nn n) / z.n ≤ z.logSize n:= by
  obtain ⟨j,k,N,g,h⟩:= pair_rep_hy z.k n
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  apply (ple (rep_home g (rep_nn g h)) (rep_map Real.log (phnat (α:=ℝ) h))).mpr
  apply Eventually.of_forall
  intro i
  rcases Nat.eq_zero_or_pos (N i) with l|l
  · simp [l,house_zero]
  rw [house_le]
  have a:1 ≤ (N i:ℝ):= by exact_mod_cast l
  exact ⟨Real.log_nonneg a,fun σ=> by rw [Real.exp_log (by positivity),map_natCast,Complex.norm_natCast]⟩
theorem ht_natMat (n):z.ht (z.natMat n) ≤ z.logSize n :=
  (z.ht_scalar _).trans (z.home_nn n)
theorem price_natMat (n):z.price (z.natMat n) ≤ z.logSize n :=
  (z.price_le (z.ok_natMat n)).trans (z.ht_natMat n)
theorem powMat_ofNat (p) (e:(fixed ℕ)):z.powMat p e = z.natMat (p.nat ^ e):= by
  obtain ⟨j,k,u,hg,hu⟩ := pair_rep_hy z.k z.L
  obtain ⟨r,P,hp⟩ := (rep_std j Nat.Primes).exists_rep p
  obtain ⟨q,E,he⟩ := (rep_std r.stage ℕ).exists_rep e
  have g := (hg.reidx r).reidx q
  have l := (hu.reidx r).reidx q
  have v := hp.reidx q
  apply ((rPow g l v (phnat (α:=ℤ) he)).eq_iff (rScalar g l (rep_nn g (ppow (rNatP v) he)))).mpr
  exact Eventually.of_forall fun i => by simp
theorem ok_powMat (p) (e:(fixed ℕ)):z.OK (z.powMat p e):= by
  rw [powMat_ofNat]; exact z.ok_natMat _
theorem logSize_power (p:HPrime) (e:(fixed ℕ)) :
    z.logSize (p.nat ^ e) = z.fare p e:= by
  unfold logSize fare
  apply congrArg (fun x : Hy ℝ => x / (z.n : Hy ℝ))
  obtain ⟨j,a,b,hp,he⟩ := pair_rep_hy p e
  have h := rNatP hp
  apply ((rep_map Real.log (phnat (α:=ℝ) (ppow h he))).eq_iff
    (pm (phint (α:=ℝ) (phnat (α:=ℤ) he)) (rep_map Real.log (phnat (α:=ℝ) h)))).mpr
  exact Eventually.of_forall fun i => by rw [Nat.cast_pow,Real.log_pow,Int.cast_natCast]
theorem ht_powMat (p) (e:(fixed ℕ)) :
    z.ht (z.powMat p e) ≤ z.fare p e:= by
  rw [powMat_ofNat,← logSize_power]
  exact z.ht_natMat _
theorem fare_add (p e e'):z.fare p (e+e') = z.fare p e + z.fare p e' := by
  simp only [fare,hintCast_add,add_mul,add_div]
theorem powMat_add (p e e'):z.powMat p (e+e') = z.powMat p e * z.powMat p e' := by
  obtain ⟨j,k,u,hg,hu⟩ := pair_rep_hy z.k z.L
  obtain ⟨r,P,hp⟩ := (rep_std j Nat.Primes).exists_rep p
  obtain ⟨q,E,he⟩ := (rep_std r.stage ℤ).exists_rep e
  obtain ⟨b,F,hf⟩ := (rep_std q.stage ℤ).exists_rep e'
  obtain ⟨c,_,w⟩ := reindex_of_eventually ((rep_finite (((hu.reidx r).reidx q).reidx b)).mp z.finite.out)
  have g := (((hg.reidx r).reidx q).reidx b).reidx c
  have l := (((hu.reidx r).reidx q).reidx b).reidx c
  have v := ((hp.reidx q).reidx b).reidx c
  have a := (he.reidx b).reidx c
  have d := hf.reidx c
  apply ((rPow g l v (pa a d)).eq_iff
    (rep_mmul g l l l (rPow g l v a) (rPow g l v d) z.finite.out w)).mpr
  refine Eventually.of_forall fun i => ?_
  letI := w i
  letI := Fintype.ofFinite (u (r (q (b (c i)))))
  rw [zpow_add₀ (by exact_mod_cast (P (q (b (c i)))).2.ne_zero),smul_mul_assoc,one_mul,smul_smul]
@[simp] theorem powMat_zero (p):z.powMat p 0 = 1:= by
  obtain ⟨j,k,u,hg,hu⟩ := pair_rep_hy z.k z.L
  obtain ⟨r,P,hp⟩ := (rep_std j Nat.Primes).exists_rep p
  have g := hg.reidx r
  have l := hu.reidx r
  apply ((rPow g l hp (pz _)).eq_iff (rep_matrixOne g l)).mpr
  exact Eventually.of_forall fun i => by simp only [zpow_zero,one_smul]; congr 1
private theorem powMat_inv (p : HPrime) (i : Hy ℕ) :
    z.powMat p (-(i:Hy ℤ)) = z.scalar (z.k.nn (p.nat ^ i))⁻¹ := by
  obtain ⟨j,k,u,hg,hu⟩ := pair_rep_hy z.k z.L
  obtain ⟨r,P,hp⟩ := (rep_std j Nat.Primes).exists_rep p
  obtain ⟨q,E,he⟩ := (rep_std r.stage ℕ).exists_rep i
  have g := (hg.reidx r).reidx q
  have l := (hu.reidx r).reidx q
  have v := hp.reidx q
  apply ((rPow g l v (pn (phnat (α:=ℤ) he))).eq_iff
    (rScalar g l (rep_fieldInv g (rep_nn g (ppow (rNatP v) he))))).mpr
  exact Eventually.of_forall fun i => by simp [zpow_neg]
theorem price_powMat (p e) :
    z.price (z.powMat p e) ≤ |z.fare p e| := by
  have d:(∃ i:(fixed ℕ),e = i) ∨ (∃ i:(fixed ℕ),e = -(i:(fixed ℤ))):= by
    obtain ⟨j,a,ha⟩ := exists_rep_hy e
    refine Transfer.finish (j:=j) _ (fun i => (∃ j:ℕ,a i = j) ∨ (∃ j:ℕ,a i = -(j:ℤ))) ?_ ?_
    · exact tr_or _ _ _ _
        (tr_ex _ _ _ _ (rep_std j ℕ) fun _ r _ h => (ha.reidx r).eq_iff (phnat (α:=ℤ) h))
        (tr_ex _ _ _ _ (rep_std j ℕ) fun _ r _ h => (ha.reidx r).eq_iff (pn (phnat (α:=ℤ) h)))
    · intro i
      cases a i with
      | ofNat j => exact .inl ⟨j,rfl⟩
      | negSucc j => exact .inr ⟨j+1,rfl⟩
  rcases d with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (z.price_le (z.ok_powMat p i)).trans ((z.ht_powMat p i).trans (le_abs_self _))
  · rw [show z.fare p (-i) = -z.fare p i by simp [fare,hintCast_neg,neg_div],abs_neg,
        z.powMat_inv p i]
    refine (z.price_scalar_inv (z.nnWhole _) ?_).trans ((z.home_nn _).trans ?_)
    · obtain ⟨j,k,P,g,v⟩ := pair_rep_hy z.k p
      obtain ⟨r,E,h⟩ := (rep_std j ℕ).exists_rep i
      refine (tr_not _ _ ((rep_nn (g.reidx r) (ppow (rNatP (v.reidx r)) h)).eq_iff (rep_fieldZero (g.reidx r)))).mpr ?_
      exact Eventually.of_forall fun a => by exact_mod_cast pow_ne_zero (E a) (P (r a)).2.ne_zero
    · rw [logSize_power]; exact le_abs_self _
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Symbols
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open HX
namespace Params
variable (z:Params)
abbrev vertical (p:HPrime) (A:z.mat):z.localMat p :=
  z.atPrime p (z.vert A)
end Params
namespace Plates
variable {plain:Bool} (z:Plates plain)
abbrev FliesB (s:Slot) (p:HPrime) (m n:Mode) (A:z.branch) :=
  z.Flies s p m n (z.atPrime p A)
abbrev FliesV (s:Slot) (p:HPrime) (m n:Mode) (A:z.mat) :=
  z.Flies s p m n (z.vertical p A)
abbrev Sub (s:Slot) (p:HPrime) (m n:Mode) :=
  z.Flies s p m n 1
abbrev ver (s:Slot) (A:z.mat):= z.br s (z.vert A)
abbrev brY (s:Slot) (p:HPrime) (m n:Mode) (A:z.branch) :=
  z.fly s p m n (z.atPrime p A)
abbrev verY (s:Slot) (p:HPrime) (m n:Mode) (A:z.mat) :=
  z.fly s p m n (z.vertical p A)
abbrev changeY (s:Slot) (p:HPrime) (m n:Mode) :=
  z.fly s p m n 1
def loOn (s t S:Slot) (p:HPrime) :=
  (z.lo s t p).comp (z.resY S s p .canon)
def hiOn (s t T:Slot) (p:HPrime) :=
  (z.hi s t p).comp (z.resY T t p .canon)

set_option maxHeartbeats 400000 in
private theorem pconst {I : Probe} {A : I → NSA.Obj.{0}} {B : NSA.Obj.{0}}
    {x : I → B} (h : Plot A) (k : Plot x) : Plot (fun i => iconst (A i) (x i)) :=
  by
    unfold iconst
    exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
      (plot_push _ _ (legal_auto empty I) h) (legal_auto B I)) k)
private theorem pfin {I : Probe} {p : I → HPrime} (h : Plot p) :
    Plot (fun i => z.k.fin (p i)) :=
  plot_readType ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes)
    (fun ρ => FinEmb ρ.1.2.K ρ.2)
    (plot_push _ (fun _ => Nat.Primes) (plot_push _ (fun _ => StationField)
      (legal_auto empty I) (legal_auto z.k I)) h)
theorem legal_ver : Legal z.ver := by
  refine legal_fun fun _ s hs =>
    plot_fun fun P r1 a ha => ?_
  exact ((z.legal_br.map (hs.reindex r1)).app (pconst (legal_auto z.k.Gal P) ha))
theorem legal_brY : Legal z.brY := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 p hp =>
    plot_fun fun _ r2 m hm =>
    plot_fun fun _ r3 n hn =>
    plot_fun fun P r4 a ha => ?_
  exact (((((z.legal_fly.map ((((hs.reindex r1).reindex r2).reindex r3).reindex r4)).app (((hp.reindex r2).reindex r3).reindex r4)).app ((hm.reindex r3).reindex r4)).app (hn.reindex r4)).app (pconst (pfin z (((hp.reindex r2).reindex r3).reindex r4)) ha))
theorem legal_verY : Legal z.verY := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 p hp =>
    plot_fun fun _ r2 m hm =>
    plot_fun fun _ r3 n hn =>
    plot_fun fun P r4 a ha => ?_
  exact (((((z.legal_fly.map ((((hs.reindex r1).reindex r2).reindex r3).reindex r4)).app (((hp.reindex r2).reindex r3).reindex r4)).app ((hm.reindex r3).reindex r4)).app (hn.reindex r4)).app (pconst (pfin z (((hp.reindex r2).reindex r3).reindex r4)) (pconst (legal_auto z.k.Gal P) ha)))
theorem legal_changeY : Legal z.changeY := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 p hp =>
    plot_fun fun _ r2 m hm =>
    plot_fun fun P r3 n hn => ?_
  exact (((((z.legal_fly.map (((hs.reindex r1).reindex r2).reindex r3)).app ((hp.reindex r2).reindex r3)).app (hm.reindex r3)).app hn).app (pconst (pfin z ((hp.reindex r2).reindex r3)) (legal_auto (1 : z.branch) P)))
theorem legal_loOn : Legal z.loOn := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 t ht =>
    plot_fun fun _ r2 u hu =>
    plot_fun fun P r3 p hp => ?_
  have a := (((hs.reindex r1).reindex r2).reindex r3)
  have b := ((ht.reindex r2).reindex r3)
  have q := hp
  have c := legal_auto Mode.canon P
  have l := (((z.legal_Lens.map a).app b).app q)
  have y := (((z.legal_Y.map a).app q).app c)
  have w := (hu.reindex r3)
  exact (((((Hom.legal_comp.map (((z.legal_Y.map w).app q).app c)).app y).app l).app (((z.legal_lo.map a).app b).app q)).app ((((z.legal_resY.map w).app a).app q).app c))
theorem legal_hiOn : Legal z.hiOn := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 t ht =>
    plot_fun fun _ r2 u hu =>
    plot_fun fun P r3 p hp => ?_
  have a := (((hs.reindex r1).reindex r2).reindex r3)
  have b := ((ht.reindex r2).reindex r3)
  have q := hp
  have c := legal_auto Mode.canon P
  have l := (((z.legal_Lens.map a).app b).app q)
  have y := (((z.legal_Y.map b).app q).app c)
  have w := (hu.reindex r3)
  exact (((((Hom.legal_comp.map (((z.legal_Y.map w).app q).app c)).app y).app l).app (((z.legal_hi.map a).app b).app q)).app ((((z.legal_resY.map w).app b).app q).app c))
example : Legal (fun (s : Slot) (t : Slot) (p : HPrime) (x : (fixed ℝ)) =>
    ((z.lo s t p).comp (z.ey s p x)).range.dim) := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 t ht =>
    plot_fun fun _ r2 p hp =>
    plot_fun fun P r3 x hx => ?_
  have a := (((hs.reindex r1).reindex r2).reindex r3)
  have b := ((ht.reindex r2).reindex r3)
  have q := (hp.reindex r3)
  have c := legal_auto Mode.canon P
  have l := (((z.legal_Lens.map a).app b).app q)
  have y := (((z.legal_Y.map a).app q).app c)
  have w := ((z.toSheets.legal_Vy.map hx).app q)
  have g := (((((Hom.legal_comp.map w).app y).app l).app (((z.legal_lo.map a).app b).app q)).app (((z.legal_ey.map a).app q).app hx))
  exact ((Obj.Sub.legal_dim.map l).app (((Hom.legal_range.map w).app l).app g))
set_option maxHeartbeats 1500000 in
example : Legal z.Flies := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 p hp =>
    plot_fun fun _ r2 m hm =>
    plot_fun fun _ r3 n hn =>
    plot_fun fun P r4 A hA => ?_
  exact plot_readProp ((ρ : ((_ : ((_ : ((_ : ((_ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Stamp → (q : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K q → (ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop))) × (Stamp))) × (Nat.Primes))) × (Gauge))) × (Gauge))) × (FinEmb ρ.1.1.1.1.1.1.2.K ρ.1.1.2 → (ρ.1.1.1.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.1.1.1.2.K) → Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2.K)) (fun ρ => ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (plot_push ((_ : ((_ : ((_ : ((_ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Stamp → (q : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K q → (ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop))) × (Stamp))) × (Nat.Primes))) × (Gauge))) × (Gauge)) (fun ρ => FinEmb ρ.1.1.1.1.1.1.2.K ρ.1.1.2 → (ρ.1.1.1.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.1.1.1.2.K) → Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2.K) (plot_push ((_ : ((_ : ((_ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Stamp → (q : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K q → (ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop))) × (Stamp))) × (Nat.Primes))) × (Gauge)) (fun ρ => Gauge) (plot_push ((_ : ((_ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Stamp → (q : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K q → (ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop))) × (Stamp))) × (Nat.Primes)) (fun ρ => Gauge) (plot_push ((_ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Stamp → (q : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K q → (ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop))) × (Stamp)) (fun ρ => Nat.Primes) (plot_push ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Stamp → (q : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K q → (ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop)) (fun ρ => Stamp) (plot_push ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0)) (fun ρ => Stamp → (q : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K q → (ρ.1.2.K ≃ₐ[ℚ] ρ.1.2.K) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop) (plot_push ((_ : PUnit.{1}) × (StationField)) (fun ρ => Type 0) (plot_push PUnit.{1} (fun ρ => StationField) (legal_auto empty P) (legal_auto z.k P)) (legal_auto z.L P)) (legal_auto z.permit P)) ((((hs.reindex r1).reindex r2).reindex r3).reindex r4)) (((hp.reindex r2).reindex r3).reindex r4)) ((hm.reindex r3).reindex r4)) (hn.reindex r4)) hA)
end Plates
namespace Params
variable (z:Params)
def Pairing (s t:Slot) (p:HPrime) (k:(fixed ℕ)):Prop :=
  z.Live s ∧ z.Live t ∧ z.Has p ∧ 0 < k ∧
    t.a = (p.num ^ k) * s.a ∧ t.b = (p.num ^ k) * s.b
namespace Pairing
variable {z} {s t:Slot} {p:HPrime} {k:(fixed ℕ)}
theorem low (h:z.Pairing s t p k):z.Live s:= h.1
theorem high (h:z.Pairing s t p k):z.Live t:= h.2.1
theorem has (h:z.Pairing s t p k):z.Has p:= h.2.2.1
theorem pos (h:z.Pairing s t p k):0 < k:= h.2.2.2.1
theorem left (h:z.Pairing s t p k):t.a = (p.num ^ k) * s.a:= h.2.2.2.2.1
theorem right (h:z.Pairing s t p k):t.b = (p.num ^ k) * s.b:= h.2.2.2.2.2
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.ColdPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HX
variable {plain:Bool}
class ColdPage (z:Plates plain):Prop where
  ev_self {s}: z.Live s → z.ev s s.mu = Hom.id (z.X s)
  ev_pi_dim_mass {x} {I:NSA.Obj.{0}} [z.G.Small I] {s:I → Slot} :
    z.Width x → Legal s → (∀ i,z.Live (s i)) → (∀ i j,i ≠ j → (s i).Apart (s j)) →
    (Hom.pi (fun i => z.ev (s i) x)).range.dim =
      z.unit * min (z.G.res x) (Scale.sum (fun i => z.G.res (s i).mu))
  br_one {s}: z.Live s → z.br s 1 = Hom.id _
  br_add {s A B}: z.Live s → z.CheapB A → z.CheapB B →
    z.br s (A + B) = z.br s A + z.br s B
  br_mul {s A B}: z.Live s → z.CheapB A → z.CheapB B →
    z.br s (A * B) = (z.br s A).comp (z.br s B)
  br_full {s A}: z.Live s → z.CheapB A → (∀ σ,z.Full (A σ)) →
    (z.br s A).Bijective
  ev_vx {s x y A}: z.Live s → z.Pass x y A →
    (z.ev s y).comp (z.vx x y A) = (z.ver s A).comp (z.ev s x)
  res_ev {s t x}: z.Live s → t ≤ s → z.Width x →
    (z.res s t).comp (z.ev s x) = z.ev t x
  res_br {s t A}: z.Live s → t ≤ s → z.CheapB A →
    (z.res s t).comp (z.br s A) = (z.br t A).comp (z.res s t)
  rad_on {s}: z.Live s → (z.rad s).On s.a s.b
  rad_rank_mass {s l r} :
    z.Live s → s.Cell l r → ((z.rad s).slice l r).rank = z.unit * z.G.res (s.muOn l r)
  res_rad {s t}: z.Live s → t ≤ s → ∀ a,
    (z.res s t).comp (z.rad s a) = (z.rad t a).comp (z.res s t)
  rad_br {s A}: z.Live s → z.CheapB A → ∀ a,
    (z.rad s a).comp (z.br s A) = (z.br s A).comp (z.rad s a)
namespace Plates
export ColdPage (ev_self ev_pi_dim_mass br_one br_add br_mul br_full ev_vx res_ev res_br rad_on
  rad_rank_mass res_rad rad_br)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.HotPage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open HX
variable {plain:Bool}
namespace Plates
variable (z:Plates plain)
abbrev powY (s:Slot) (p:HPrime) (m:Mode) (e:(fixed ℕ)) :=
  z.verY s p m m (z.powMat p e)
set_option maxHeartbeats 1300000 in
theorem legal_powY : Legal z.powY := by
  refine legal_fun fun _ s hs =>
    plot_fun fun _ r1 p hp =>
    plot_fun fun _ r2 m hm =>
    plot_fun fun P r3 e he => ?_
  exact (((((z.legal_verY.map (((hs.reindex r1).reindex r2).reindex r3)).app ((hp.reindex r2).reindex r3)).app (hm.reindex r3)).app (hm.reindex r3)).app (plot_read ((ρ : ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.1.2.K))) × (Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (plot_push ((ρ : ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0))) × (ρ.1.1.2.K)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (plot_push ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0))) × (Type 0)) (fun ρ => ρ.1.1.2.K) (plot_push ((_ : ((_ : PUnit.{1}) × (StationField))) × (Type 0)) (fun ρ => Type 0) (plot_push ((_ : PUnit.{1}) × (StationField)) (fun ρ => Type 0) (plot_push PUnit.{1} (fun ρ => StationField) (legal_auto empty P) (legal_auto z.k P)) (legal_auto z.L P)) (legal_auto z.L P)) (plot_read ((_ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes))) × (Int)) (fun ρ => ρ.1.1.2.K) (fun ρ => (ρ.1.2.val:ρ.1.1.2.K)^ρ.2) (plot_push ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes)) (fun ρ => Int) (plot_push ((_ : PUnit.{1}) × (StationField)) (fun ρ => Nat.Primes) (plot_push PUnit.{1} (fun ρ => StationField) (legal_auto empty P) (legal_auto z.k P)) ((hp.reindex r2).reindex r3)) (NSA.Lift.plot_map (fun n : ℕ => (n:ℤ)) he)))) (legal_auto (1:z.mat) P))))
end Plates
namespace Params
variable (z:Params)
def mask {p:HPrime} (f:IPred (z.k.fin p)):z.localMat p :=
  by classical exact opack (fun v => if v ∈ f then 1 else 0)
end Params
namespace Mode
open Classical
def flag (m:Mode):(fixed ℝ):= if m.IsRatio then 0 else 1
end Mode
class HotPage (z:Plates plain):Prop where
  free_Y_mass {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.Y s p m).Free z.B (z.unit * z.G.res s.mu)
  resY_self {s p m} :
    z.Live s → z.Has p → z.Valid m → z.resY s s p m = Hom.id _
  resY_comp {s t p m u} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → u ≤ t →
    (z.resY t u p m).comp (z.resY s t p m) = z.resY s u p m
  resY_surj_canon {s t p} :
    z.Live s → t ≤ s → z.Has p → (z.resY s t p .canon).Surjective
  resY_surj_thick {s t p m} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → t.t = s.t → (z.resY s t p m).Surjective
  resY_ey {s t p x} :
    z.Live s → t ≤ s → z.Has p → z.Width x →
    (z.resY s t p .canon).comp (z.ey s p x) = z.ey t p x
  radY_on {s p m} :
    z.Live s → z.Has p → z.Valid m → (z.radY s p m).On s.a s.b
  resY_radY {s t p m} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → ∀ a,
    (z.resY s t p m).comp (z.radY s p m a) =
      (z.radY t p m a).comp (z.resY s t p m)
  radY_rank_mass {s p m a b} :
    z.Live s → z.Has p → z.Valid m → s.Cell a b →
    ((z.radY s p m).slice a b).range.dim = z.B * (z.unit * z.G.res (s.muOn a b))
  ey_surj {s p x} :
    z.Live s → z.Has p → z.Width x → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (s.t * p.log) (x)) → (z.ey s p x).Surjective
  ey_vy {s p x y A} :
    z.Live s → z.Has p → z.Pass x y A →
    (z.ey s p y).comp (z.vy p x y A) = (z.verY s p .canon .canon A).comp (z.ey s p x)
  fly_one {s p m} :
    z.Live s → z.Has p → z.Valid m → z.fly s p m m 1 = Hom.id _
  fly_add {s p m n A B} :
    z.Live s → z.Has p → z.Valid m → z.Valid n →
    z.Flies s p m n A → z.Flies s p m n B →
    z.fly s p m n (A+B) = z.fly s p m n A + z.fly s p m n B
  fly_mul {s p m n o A B} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Valid o →
    z.Flies s p n o A → z.Flies s p m n B →
    z.fly s p m o (A*B) = (z.fly s p n o A).comp (z.fly s p m n B)
  resY_fly {s t p m n A} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → z.Valid n → z.Flies s p m n A →
    (z.resY s t p n).comp (z.fly s p m n A) = (z.fly t p m n A).comp (z.resY s t p m)
  radY_fly {s p m n A} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Flies s p m n A → ∀ a,
    (z.radY s p n a).comp (z.fly s p m n A) = (z.fly s p m n A).comp (z.radY s p m a)
  fly_mask_le {s p m} :
    z.Live s → z.Has p → z.Valid m → ∀ U f,(z.fly s p m m (z.mask f)).image U ≤ U
  Y_off {s}: ¬ z.Live s → ∀ p m,z.Y s p m = z.Vy s.mu p
  powY_range_le {s p m e h} :
    z.Live s → z.Has p → z.Valid m →
    z.G.Mod h →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (h * s.b) (z.fare p (e:(fixed ℕ)) - s.t * p.log * m.flag)) →
    (z.powY s p m e).range ≤ (z.Y s p m).rollIm (z.G.res h)
  le_powY_range {s p m e h} :
    z.Live s → z.Has p → z.Valid m →
    z.G.Mod h →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.sharp.v) (z.fare p (e:(fixed ℕ)) + s.t * p.log * m.flag) (h * s.a)) →
    (z.Y s p m).rollIm (z.G.res h) ≤ (z.powY s p m e).range
  cost_canon {s p} :
    z.Live s → z.Has p → z.cost s p .canon = 0
  cost_twist_mass {s p m e} :
    z.Live s → z.Has p → z.Valid m → z.d.Mod (z.load e) →
    z.cost s p (m.twist e) = z.cost s p m - (z.unit * z.G.res (z.fare p e * s.nu))
  dim_changeY_mass {s p m n} :
    z.Live s → z.Has p → z.Valid m → z.Valid n → z.Sub s p m n →
    (z.changeY s p m n).range.dim =
      z.B * (z.unit * z.G.res s.mu) - (z.cost s p n - z.cost s p m)
namespace Plates
export HotPage (free_Y_mass resY_self resY_comp resY_surj_canon resY_surj_thick resY_ey radY_on
  resY_radY radY_rank_mass ey_surj ey_vy fly_one fly_add fly_mul resY_fly radY_fly fly_mask_le
  Y_off powY_range_le le_powY_range cost_canon cost_twist_mass dim_changeY_mass)
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
