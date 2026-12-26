import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- CUT6. RankCircuits/NSA/Internal.lean and Rich/Space.lean. Evaluation on variable fibers.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
namespace Cut6
variable {A B C : Obj.{0}} {s : Stage} {α β γ : Sample → Type}
theorem payFrom (d : G D.{0}) (h : tok d = A.token) :
    payload (fromPayload A d h) = d :=
  congrArg Subtype.val (A.store.apply_symm_apply ⟨d, h⟩)
theorem arrTok (ha : A.token = g s α) (hb : B.token = g s β) :
    (Arr A B).token = g s (fun i => α i → β i) := by
  rw [Arr, obj₂, Obj.token_ofToken, ha, hb]
  rfl
theorem prodTok (ha : A.token = g s α) (hb : B.token = g s β) :
    (ProdObj A B).token = g s (fun i => α i × β i) := by
  rw [ProdObj, obj₂, Obj.token_ofToken, ha, hb]
  rfl
theorem atStage (ha : A.token = g s α) (r : Reidx s) :
    A.token = g r.stage (fun i => α (r i)) := ha.trans (g_reidx r α).symm
theorem payAt {x : A} {a : ∀ i, α i} (h : payload x = pay s a) (r : Reidx s) :
    payload x = pay r.stage (fun i => a (r i)) := h.trans (pay_reidx r a).symm
def pack (ha : A.token = g s α) (a : ∀ i, α i) : A :=
  fromPayload A (pay s a) ((tok_pay s a).trans ha.symm)
theorem payPack (ha : A.token = g s α) (a : ∀ i, α i) : payload (pack ha a) = pay s a :=
  payFrom _ _
/-- A total operation on dynamically typed values. Only the typed branch is
    used when the arguments are representatives of an arrow and its input. -/
private def applyAt (b : Type) (p : D.{0} × D.{0}) : D.{0} := by
  classical
  exact if h : p.1.type = (p.2.type → b) then ⟨b, cast h p.1.val p.2.val⟩ else p.2
private theorem applyAt_mk {X Y : Type} (f : X → Y) (x : X) :
    applyAt Y (D.mk _ f, D.mk _ x) = D.mk _ (f x) := by
  simp [applyAt]
private theorem evalMap (f : Arr A B) (x : A) : payload (ieval f x) =
    G.map₂ applyAt B.token (G.map₂ Prod.mk (payload f) (payload x)) := by
  let pt := obj_pair_tok A B
  let s := pt.choose
  let a := pt.choose_spec.choose
  let b := pt.choose_spec.choose_spec.choose
  have ha : A.token = g s a := pt.choose_spec.choose_spec.choose_spec.1
  have hb : B.token = g s b := pt.choose_spec.choose_spec.choose_spec.2
  let pf := exists_pay ((tok_payload f).trans (arrTok ha hb))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let px := exists_pay ((tok_payload x).trans (atStage ha rf))
  let rx := px.choose
  let xv := px.choose_spec.choose
  have he : payload (ieval f x) = pay rx.stage (fun k => fv (rx k) (xv k)) := by
    unfold ieval
    exact payFrom _ _
  have hf : payload f = pay rx.stage (fun i => fv (rx i)) :=
    pf.choose_spec.choose_spec.symm.trans (pay_reidx rx fv).symm
  have hx : payload x = pay rx.stage xv := px.choose_spec.choose_spec.symm
  refine he.trans (Eq.trans (congrArg₂ (G.map₂ applyAt) (atStage (atStage hb rf) rx)
    (congrArg₂ (G.map₂ Prod.mk) hf hx)) ?_).symm
  exact congrArg (g rx.stage) (funext fun i => applyAt_mk (fv (rx i)) (xv i))
theorem evalPay (hb : B.token = g s β) {f : Arr A B} {x : A}
    {fv : ∀ i, α i → β i} {xv : ∀ i, α i}
    (hf : payload f = pay s fv) (hx : payload x = pay s xv) :
    payload (ieval f x) = pay s (fun i => fv i (xv i)) := by
  rw [evalMap, hb, hf, hx]
  simp only [pay, G.map₂_g, applyAt_mk]
theorem idEval (A : Obj.{0}) (x : A) : ieval (iid A) x = x := by
  let t := obj_single_tok A
  let a := t.choose_spec.choose
  have ha : A.token = g t.choose a := t.choose_spec.choose_spec
  have hid : payload (iid A) = pay t.choose (fun k (y : a k) => y) := by
    unfold iid
    exact payFrom _ _
  obtain ⟨r,y,e⟩ := exists_pay ((tok_payload x).trans ha)
  apply payload_inj
  exact (evalPay (atStage ha r) (payAt hid r) e.symm).trans e
theorem compEval (z : Arr B C) (f : Arr A B) (x : A) :
    ieval (icomp z f) x = ieval z (ieval f x) := by
  let pt := obj_pair_tok A B
  let s := pt.choose
  let a := pt.choose_spec.choose
  let b := pt.choose_spec.choose_spec.choose
  have ha : A.token = g s a := pt.choose_spec.choose_spec.choose_spec.1
  have hb : B.token = g s b := pt.choose_spec.choose_spec.choose_spec.2
  let tc := obj_single_tok C
  let c := tc.choose_spec.choose
  have hc : C.token = g tc.choose c := tc.choose_spec.choose_spec
  let u := Reidx.grow (Stage.le_joint_left s tc.choose)
  let v := Reidx.grow (Stage.le_joint_right s tc.choose)
  let pf := exists_pay ((tok_payload f).trans (arrTok (atStage ha u) (atStage hb u)))
  let rf := pf.choose
  let fv := pf.choose_spec.choose
  let pz := exists_pay ((tok_payload z).trans (atStage (arrTok (atStage hb u) (atStage hc v)) rf))
  let rz := pz.choose
  let zv := pz.choose_spec.choose
  have hz : payload z = pay rz.stage zv := pz.choose_spec.choose_spec.symm
  have hf : payload f = pay rf.stage fv := pf.choose_spec.choose_spec.symm
  have hcomp : payload (icomp z f) = pay rz.stage (fun i => (zv i) ∘ (fv (rz i))) := by
    unfold icomp
    exact payFrom _ _
  obtain ⟨r,y,e⟩ := exists_pay ((tok_payload x).trans (atStage (atStage (atStage ha u) rf) rz))
  have hb' := atStage (atStage (atStage (atStage hb u) rf) rz) r
  have hc' := atStage (atStage (atStage (atStage hc v) rf) rz) r
  apply payload_inj
  exact (evalPay hc' (payAt hcomp r) e.symm).trans
    (evalPay hc' (payAt hz r) (evalPay hb' (payAt (payAt hf rz) r) e.symm)).symm
theorem internalId (A : Obj.{0}) : IsInternal (fun x : A => x) :=
  ⟨iid A, funext fun x => (idEval A x).symm⟩
theorem internalComp {f : A → B} {z : B → C} (hz : IsInternal z) (hf : IsInternal f) :
    IsInternal (fun x => z (f x)) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨z,rfl⟩ := hz
  exact ⟨icomp z f, funext fun x => (compEval z f x).symm⟩
end Cut6
end Conjectures.Bsd.ShaInitialV2.W2
end
/- CUT6, Rich/Supply.lean, Rich/Tokens.lean, Rich/Space.lean.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   Internal objects and family legality are the W2 specializations. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2.NSA
universe u v w
def RSpace.prod (U V : RSpace) : RSpace where
  carrier := U.carrier × V.carrier
  live x := U.live (fun i => (x i).1) ∧ V.live (fun i => (x i).2)
  pull f h hf := ⟨U.pull f h.1 hf,V.pull f h.2 hf⟩
  split p _ J K a b ha hb cover left right l r :=
    ⟨U.split p J K a b ha hb cover left right l.1 r.1,
     V.split p J K a b ha hb cover left right l.2 r.2⟩
instance {α : Type u} {β : Type v} {U V : RSpace} [RLaw α U] [RLaw β V] :
    RLaw (α × β) (U.prod V) :=
  ⟨fun x => (RLaw.mark x.1,RLaw.mark x.2)⟩
def Space.cut6Prod (S : Space.{u}) (T : Space.{v}) : Space.{max u v} where
  Carrier := S × T
  plot x := S.plot (fun i => (x i).1) ∧ T.plot (fun i => (x i).2)
  empty h _ := ⟨S.empty h _, T.empty h _⟩
  reindex h r := ⟨S.reindex h.1 r, T.reindex h.2 r⟩
  patch := by
    intro I p x y z hx hy hl hr
    exact ⟨S.patch p hx.1 hy.1 (fun _ h => congrArg Prod.fst (hl _ h))
        (fun _ h => congrArg Prod.fst (hr _ h)),
      T.patch p hx.2 hy.2 (fun _ h => congrArg Prod.snd (hl _ h))
        (fun _ h => congrArg Prod.snd (hr _ h))⟩
instance (priority := low) instCut6ProdLaw {α : Type u} {β : Type v}
    {S T : Space} [Law α S] [Law β T] : Law (α × β) (S.cut6Prod T) :=
  ⟨fun x => (Law.code x.1, Law.code x.2)⟩
section
variable {I : Obj.{0}}
    {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] {T : Space} [∀ i, Law (β i) T]
    {U : RSpace} [∀ i, RLaw (α i) U] {V : RSpace} [∀ i, RLaw (β i) V]
theorem Richly.pair {a : ∀ i, α i} {b : ∀ i, β i} (ha : Richly a) (hb : Richly b) :
    Richly (fun i => (a i, b i)) := ⟨fun P r => ⟨ha.legal P r,hb.legal P r⟩,ha.live,hb.live⟩
variable {x : ∀ i, α i × β i}
theorem Richly.fst (hx : Richly x) : Richly (fun i => (x i).1) :=
  ⟨fun P r => (hx.legal P r).1,hx.live.1⟩
theorem Richly.snd (hx : Richly x) : Richly (fun i => (x i).2) :=
  ⟨fun P r => (hx.legal P r).2,hx.live.2⟩
end
variable {I : Obj.{0}}
    {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] {T : Space} [∀ i, Law (β i) T]
    {U : RSpace} [∀ i, RLaw (α i) U] {V : RSpace} [∀ i, RLaw (β i) V]
theorem Minted.stocked (h : Minted α) : Stocked α := h.map TokenMint.toTokenRack
theorem Stocked.nonempty (s : Stocked α) (i : I) : Nonempty (α i) :=
  let ⟨a⟩ := s; a.ne.map (a.get i)
def SendsRich (f : ∀ i, α i → β i) :=
  ∀ (J : Obj.{0}) (r : J → I), IsInternal r → ∀ x : ∀ j, α (r j), Richly x →
    Richly (fun j => f (r j) (x j))
def TokenRack.image (a : TokenRack α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i)) : TokenRack β where
  T := a.T
  ne := a.ne
  get i t := f i (a.get i t)
  rich _ _ hr ht := hf _ _ hr _ (a.rich _ _ hr ht)
  surj i := (s i).comp (a.surj i)
theorem Stocked.image (a : Stocked α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i)) : Stocked β :=
  Nonempty.map (fun t => t.image f hf s) a
theorem Minted.image (a : Minted α) (f : ∀ i, α i → β i) (hf : SendsRich f)
    (s : ∀ i, Function.Surjective (f i))
    (l : ∀ (J : Obj.{0}) (r : J → I), IsInternal r → ∀ y : ∀ j, β (r j), Richly y →
      ∃ x : ∀ j, α (r j), Richly x ∧ y = fun j => f (r j) (x j)) :
    Minted β := by
  obtain ⟨t⟩ := a
  refine ⟨t.image f hf s, ?_⟩
  intro J r y hr hy
  obtain ⟨x,hx,rfl⟩ := l J r hr y hy
  obtain ⟨_,h,rfl⟩ := t.lift _ _ hr hx
  exact ⟨_,h,rfl⟩
theorem Minted.retract (a : Minted α) (f : ∀ i, α i → β i) (g : ∀ i, β i → α i)
    (hf : SendsRich f) (hg : SendsRich g) (e : ∀ i y, f i (g i y) = y) : Minted β :=
  a.image f hf (fun i y => ⟨_,e i y⟩)
    fun _ _ hr _ hy => ⟨_,hg _ _ hr _ hy,funext fun _ => (e _ _).symm⟩
end Conjectures.Bsd.ShaInitialV2.W2
end
/- CUT6. Rich/Supply.lean. Internal product without a restriction on the token domains.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
namespace Cut6
variable {A B J : Obj.{0}} {s : Stage} {α β : Sample → Type}
private def dynPair (x y : D.{0}) : D.{0} := ⟨x.type × y.type, (x.val, y.val)⟩
def ipair (x : A) (y : B) : ProdObj A B :=
  fromPayload _ (G.map₂ dynPair (payload x) (payload y)) (by
    rw [ProdObj, obj₂, Obj.token_ofToken, ← tok_payload x, ← tok_payload y]
    obtain ⟨s,f,g,h,k⟩ := pair_surj (payload x) (payload y)
    rw [← h, ← k]
    rfl)
theorem pairPay {x : A} {y : B} {a : ∀ i, α i} {b : ∀ i, β i}
    (hx : payload x = pay s a) (hy : payload y = pay s b) :
    payload (ipair x y) = pay s (fun i => (a i, b i)) := by
  unfold ipair
  rw [payFrom, hx, hy]
  rfl
theorem projectionExists (A B : Obj.{0}) :
    ∃ l : Arr (ProdObj A B) A, ∃ r : Arr (ProdObj A B) B,
      ∀ (x : A) (y : B), ieval l (ipair x y) = x ∧ ieval r (ipair x y) = y := by
  obtain ⟨s,a,b,ha,hb⟩ := obj_pair_tok A B
  let hp := prodTok ha hb
  let fl := fun i (p : a i × b i) => p.1
  let fr := fun i (p : a i × b i) => p.2
  refine ⟨pack (arrTok hp ha) fl, pack (arrTok hp hb) fr, fun x y => ?_⟩
  obtain ⟨u,a',ea⟩ := exists_pay ((tok_payload x).trans ha)
  obtain ⟨v,b',eb⟩ := exists_pay ((tok_payload y).trans (atStage hb u))
  have ex := payAt ea.symm v
  have ep := pairPay ex eb.symm
  exact ⟨payload_inj ((evalPay (atStage (atStage ha u) v)
      (payAt (payAt (payPack (arrTok hp ha) fl) u) v) ep).trans ex.symm),
    payload_inj ((evalPay (atStage (atStage hb u) v)
      (payAt (payAt (payPack (arrTok hp hb) fr) u) v) ep).trans eb)⟩
def fstArr (A B : Obj.{0}) : Arr (ProdObj A B) A := (projectionExists A B).choose
def sndArr (A B : Obj.{0}) : Arr (ProdObj A B) B := (projectionExists A B).choose_spec.choose
@[simp] theorem fst_pair (x : A) (y : B) : ieval (fstArr A B) (ipair x y) = x :=
  ((projectionExists A B).choose_spec.choose_spec x y).1
@[simp] theorem snd_pair (x : A) (y : B) : ieval (sndArr A B) (ipair x y) = y :=
  ((projectionExists A B).choose_spec.choose_spec x y).2
theorem internalPair {f : J → A} {z : J → B} (hf : IsInternal f) (hz : IsInternal z) :
    IsInternal (fun j => ipair (f j) (z j)) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨s,a,b,ha,hb⟩ := obj_pair_tok A B
  obtain ⟨t,c,hc⟩ := obj_single_tok J
  let u := Reidx.grow (Stage.le_joint_left s t)
  let v := Reidx.grow (Stage.le_joint_right s t)
  have ha' := atStage ha u
  have hb' := atStage hb u
  have hc' := atStage hc v
  obtain ⟨l,fv,ef⟩ := exists_pay ((tok_payload f).trans (arrTok hc' ha'))
  obtain ⟨r,zv,ez⟩ := exists_pay ((tok_payload z).trans (atStage (arrTok hc' hb') l))
  have hj := atStage (atStage hc' l) r
  have hprod := atStage (atStage (prodTok ha' hb') l) r
  let k := fun i (x : c (v (l (r i)))) => (fv (r i) x,zv i x)
  refine ⟨pack (arrTok hj hprod) k, funext fun x => payload_inj ?_⟩
  obtain ⟨q,xv,ex⟩ := exists_pay ((tok_payload x).trans hj)
  have e1 := evalPay (atStage (atStage (atStage ha' l) r) q) (payAt (payAt ef.symm r) q) ex.symm
  have e2 := evalPay (atStage (atStage (atStage hb' l) r) q) (payAt ez.symm q) ex.symm
  exact (pairPay e1 e2).trans
    (evalPay (atStage hprod q) (payAt (payPack (arrTok hj hprod) k) q) ex.symm).symm
end Cut6
open Cut6
universe u v w
variable {I : Obj.{0}}
    {α : I → Type u} {β : I → Type v}
    {S : Space} [∀ i, Law (α i) S] {T : Space} [∀ i, Law (β i) T]
    {U : RSpace} [∀ i, RLaw (α i) U] {V : RSpace} [∀ i, RLaw (β i) V]
def TokenRack.prod (a : TokenRack α) (b : TokenRack β) : TokenRack (fun i => α i × β i) where
  T := ProdObj a.T b.T
  ne := ⟨ipair a.ne.some b.ne.some⟩
  get i t := (a.get i (ieval (fstArr a.T b.T) t), b.get i (ieval (sndArr a.T b.T) t))
  rich f t hf ht := Richly.pair
    (a.rich f _ hf (internalComp (show IsInternal (ieval (fstArr a.T b.T)) from ⟨_,rfl⟩) ht))
    (b.rich f _ hf (internalComp (show IsInternal (ieval (sndArr a.T b.T)) from ⟨_,rfl⟩) ht))
  surj := by
    rintro i ⟨x,y⟩
    obtain ⟨t,rfl⟩ := a.surj i x
    obtain ⟨s,rfl⟩ := b.surj i y
    exact ⟨ipair t s, by simp⟩
theorem Stocked.prod (a : Stocked α) (b : Stocked β) : Stocked (fun i => α i × β i) :=
  let ⟨a⟩ := a; let ⟨b⟩ := b; ⟨a.prod b⟩
theorem Minted.prod (a : Minted α) (b : Minted β) : Minted (fun i => α i × β i) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  refine ⟨a.prod b.toTokenRack, ?_⟩
  intro J r x hr hx
  obtain ⟨s,hs,es⟩ := a.lift _ _ hr hx.fst
  obtain ⟨t,ht,et⟩ := b.lift _ _ hr hx.snd
  refine ⟨fun j => ipair (s j) (t j),internalPair hs ht,?_⟩
  exact funext fun j => by simp [TokenRack.prod,←congrFun es j,←congrFun et j]
end Conjectures.Bsd.ShaInitialV2.W2
end
/- CUT6. Rich/{Tokens,Space,Supply,Hoist,Tactic/Families}.lean. Probe reindexing.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
universe u v w
open Cut6
variable {I J : Obj.{0}}
theorem LegalFam.pull {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (h : LegalFam x) (f : J → I) (hf : IsInternal f) :
    LegalFam (fun j => x (f j)) := by
  intro P r
  obtain ⟨g,e⟩ := internalComp hf (show IsInternal (ieval r) from ⟨r,rfl⟩)
  exact (congrArg (fun k : P → I => S.plot (fun j => Law.code (x (k j)))) e).mpr (h P g)
theorem LegalFam.plot {P : Probe} {α : P → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (h : LegalFam (I := P.obj) x) : Plot (I := P) x :=
  (congrArg (fun k : P → P => S.plot (fun j => Law.code (x (k j))))
      (funext (idEval P.obj))).mp (h P (iid P.obj))
/-- Function space at a fixed internal domain. The test quantifies over
    all internal input families on every reindexed probe. -/
def Space.cut6Hom (I : Obj.{0}) (S : Space.{u}) : Space.{u} where
  Carrier := I → S
  plot {P} z := ∀ (Q : Probe) (r : Arr Q.obj P.obj) (t : Q → I), IsInternal t →
    S.plot (fun j => z (r j) (t j))
  empty h _ Q r _ _ := S.empty (fun ⟨i⟩ => h ⟨r i⟩) _
  reindex := by
    intro P Q z h r R q t ht
    simpa only [compEval] using h R (icomp r q) t ht
  patch := by
    intro P p x y z hx hy hl hr Q r t ht
    refine S.patch (icomp p r) (hx Q r t ht) (hy Q r t ht) ?_ ?_
    · intro j h
      rw [compEval] at h
      exact congrFun (hl _ h) _
    · intro j h
      rw [compEval] at h
      exact congrFun (hr _ h) _
instance (priority := low) instCut6HomLaw {D : Obj.{0}} {α : D → Type u}
    {S : Space} [∀ i, Law (α i) S] : Law (∀ i, α i) (Space.cut6Hom D S) :=
  ⟨fun x i => Law.code (x i)⟩
section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]
theorem Richly.pull {x : ∀ i, α i} (h : Richly x) (f : J → I) (hf : IsInternal f) :
    Richly (fun j => x (f j)) := ⟨h.legal.pull f hf,U.pull f h.live hf⟩
def TokenRack.pull (h : TokenRack α) (f : J → I) (hf : IsInternal f) :
    TokenRack (fun j => α (f j)) where
  T := h.T
  ne := h.ne
  get j := h.get (f j)
  rich _ t hg ht := h.rich _ t (internalComp hf hg) ht
  surj _ := h.surj _
theorem Stocked.pull (h : Stocked α) (f : J → I) (hf : IsInternal f) :
    Stocked (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h
def TokenMint.pull (h : TokenMint α) (f : J → I) (hf : IsInternal f) :
    TokenMint (fun j => α (f j)) where
  toTokenRack := h.toTokenRack.pull f hf
  lift _ x hg := h.lift _ x (internalComp hf hg)
theorem Minted.pull (h : Minted α) (f : J → I) (hf : IsInternal f) :
    Minted (fun j => α (f j)) := Nonempty.map (fun q => q.pull f hf) h
theorem Minted.of_probe [it : Testable I] (h : ∀ (P : Probe) (r : Arr P.obj I),
    Minted (fun i => α (r i))) : Minted α :=
  (congrArg (fun g : I → I => Minted (fun i => α (g i))) (funext (idEval I))).mp
    (h ⟨I,it⟩ (iid I))
theorem Stocked.of_probe [it : Testable I] (h : ∀ (P : Probe) (r : Arr P.obj I),
    Stocked (fun i => α (r i))) : Stocked α :=
  (congrArg (fun g : I → I => Stocked (fun i => α (g i))) (funext (idEval I))).mp
    (h ⟨I,it⟩ (iid I))
theorem TokenRack.legal_get (a : TokenRack α) : Legal a.get := by
  intro P Q r t ht R u k hk
  exact LegalFam.plot (P := R) (a.rich _ _ (internalComp ht (show IsInternal (ieval u) from ⟨_,rfl⟩)) hk).legal
end
abbrev RLaw.pull {α : Type u} {β : Type v} {U : RSpace}
    [RLaw β U] (f : α → β) : RLaw α U :=
  ⟨fun x => RLaw.mark (f x)⟩
instance {α : Type u} {U : RSpace} [RLaw α U] (p : α → Prop) :
    RLaw (Subtype p) U := RLaw.pull Subtype.val
instance (priority := low) instCut6SubLaw {α : Type u} {S : Space} [Law α S] (p : α → Prop) :
    Law (Subtype p) S := ⟨fun x => Law.code x.val⟩
section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {U : RSpace} [∀ i, RLaw (α i) U]
variable {p : ∀ i, α i → Prop}
theorem Richly.subtype {x : ∀ i, α i} (hx : Richly x) (h : ∀ i, p i (x i)) :
    Richly (fun i => (⟨x i,h i⟩ : Subtype (p i))) := ⟨hx.legal,hx.live⟩
theorem Richly.subtype_val {x : ∀ i, Subtype (p i)} (hx : Richly x) :
    Richly (fun i => (x i).val) := ⟨hx.legal,hx.live⟩
theorem Richly.of_subtype_val {x : ∀ i, Subtype (p i)}
    (h : Richly (fun i => (x i).val)) :
    Richly x := ⟨h.legal,h.live⟩
end
theorem hoistAux {α β : I → Sort u} {x : ∀ i, α i} {y : ∀ i, β i}
    (h : ∀ i, x i ≍ y i) : x ≍ y :=
  Function.hfunext rfl (by rintro i _ e; obtain rfl := eq_of_heq e; exact h i)
end Conjectures.Bsd.ShaInitialV2.W2
end
/- CUT6. NSA/{Solo,Legal}.lean, Rich/Petit.lean. Testable products, image sections.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
namespace Cut6
variable {A B : Obj.{0}} {s : Stage} {α β : Sample → Type}
theorem finiteAt (ha : A.token = g s α) :
    IsHFinite A ↔ ∀ᶠ i in base s, Finite (α i) := by
  rw [IsHFinite, ha, G.map_g]
  change (↑((fun i => Finite (α i)) ∘ trim s) : Germ full Prop) =
    ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in full, Finite (α (trim s w)) = True) ↔ ∀ᶠ w in full, Finite (α (trim s w))
  simp only [eq_iff_iff, iff_true]
theorem cardAt (ha : A.token = g s α) :
    hcard A = germ s (fun i => Nat.card (α i)) := by
  rw [hcard, ha, G.map_g]
  rfl
theorem smallFixed (X : Type) [Finite X] : Testable (fixed X) := by
  have hx : (fixed X).token = g Stage.first (fun _ => X) := rfl
  refine ⟨(finiteAt hx).mpr (Eventually.of_forall fun _ => inferInstance),1,?_⟩
  rw [underN, pow_one, cardAt hx]
  change germ Stage.first (fun _ => Nat.card X) ≤ germ Stage.first (fun s => max s.idx (horizonCount s.idx))
  apply (hyPred₂_iff (· ≤ ·)).mpr
  have he : ∀ᶠ s in base Stage.first, Nat.card X ≤ s.idx :=
    (ShelfModel.idx_ge (fun _ => Nat.card X)).mono fun _ hi => hi
  exact he.mono fun _ hi => hi.trans (le_max_left _ _)
theorem smallEmpty (h : ¬ Nonempty A) : Testable A := by
  obtain ⟨s,a,ha⟩ := obj_single_tok A
  have hn : ¬ ∀ᶠ i in base s, Nonempty (a i) := by
    intro hp
    obtain ⟨r,_,hr⟩ := reindex_of_eventually hp
    exact h ⟨pack (atStage ha r) (fun i => (hr i).some)⟩
  have he : ∀ᶠ i in base s, IsEmpty (a i) :=
    (Ultrafilter.eventually_or (f := uf.map (trim s))).mp
      (Eventually.of_forall fun i => isEmpty_or_nonempty (a i)) |>.resolve_right hn
  refine ⟨(finiteAt ha).mpr (he.mono fun i hi => by let := hi; infer_instance), 0, ?_⟩
  rw [underN,pow_zero,cardAt ha]
  change germ s _ ≤ std (1 : ℕ)
  rw [← germ_const s (1 : ℕ)]
  exact (hyPred₂_iff (· ≤ ·)).mpr (he.mono fun i hi => by
    let := hi
    simp)
private theorem natMono {a b : Hy ℕ} (h : a ≤ b) (c : Hy ℕ) : a * c ≤ b * c := by
  obtain ⟨s,x,y,z,rfl,rfl,rfl⟩ := hy_triple_germ a b c
  change hyPred₂ (· ≤ ·) (hyMap₂ (· * ·) (germ s x) (germ s z))
    (hyMap₂ (· * ·) (germ s y) (germ s z))
  rw [hyMap₂_germ,hyMap₂_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun _ hi =>
    Nat.mul_le_mul_right _ hi)
theorem smallProd (ha : Testable A) (hb : Testable B) : Testable (ProdObj A B) := by
  obtain ⟨s,a,b,h,k⟩ := obj_pair_tok A B
  obtain ⟨m,hm⟩ := ha.card
  obtain ⟨n,hn⟩ := hb.card
  refine ⟨(finiteAt (prodTok h k)).mpr ?_, m+n, ?_⟩
  · filter_upwards [(finiteAt h).mp ha.finite,(finiteAt k).mp hb.finite] with i hi ki
    let := hi
    let := ki
    infer_instance
  · have e : hcard (ProdObj A B) = hcard A * hcard B := by
      rw [cardAt (prodTok h k),cardAt h,cardAt k]
      change _ = hyMap₂ (· * ·) _ _
      rw [hyMap₂_germ]
      simp only [Nat.card_prod]
    rw [underN,e,pow_add]
    refine le_trans (natMono hm _) ?_
    rw [mul_comm, mul_comm (W1.horizonN ^ m)]
    exact natMono hn _
theorem internalConst (A : Obj.{0}) {B : Obj.{0}} (y : B) : IsInternal (fun _ : A => y) := by
  obtain ⟨s,a,b,ha,hb⟩ := obj_pair_tok A B
  obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload y).trans hb)
  let k := fun i (_ : a (r i)) => v i
  have ht := arrTok (atStage ha r) (atStage hb r)
  refine ⟨pack ht k,funext fun x => payload_inj ?_⟩
  obtain ⟨q,w,hw⟩ := exists_pay ((tok_payload x).trans (atStage ha r))
  exact (payAt hv.symm q).trans
    (evalPay (atStage (atStage hb r) q) (payAt (payPack ht k) q) hw.symm).symm
/-- Internal inverse on the range, with a default only outside the range. -/
theorem innerInverse (f : Arr A B) (h : Nonempty A) :
    ∃ t : Arr B A, ∀ x, ieval f (ieval t (ieval f x)) = ieval f x := by
  classical
  obtain ⟨s,a,b,ha,hb⟩ := obj_pair_tok A B
  obtain ⟨u,z,hz⟩ := exists_pay ((tok_payload h.some).trans ha)
  obtain ⟨r,v,hv⟩ := exists_pay ((tok_payload f).trans (atStage (arrTok ha hb) u))
  have ha' := atStage (atStage ha u) r
  have hb' := atStage (atStage hb u) r
  let l := fun i => @Function.invFun _ _ ⟨z (r i)⟩ (v i)
  have e (i) (x : a (u (r i))) : v i (l i (v i x)) = v i x := by
    let : Nonempty (a (u (r i))) := ⟨z (r i)⟩
    exact Function.invFun_eq ⟨_,rfl⟩
  refine ⟨pack (arrTok hb' ha') l, fun x => payload_inj ?_⟩
  obtain ⟨q,w,hw⟩ := exists_pay ((tok_payload x).trans ha')
  have hf := payAt hv.symm q
  have ex := evalPay (atStage hb' q) hf hw.symm
  have et := evalPay (atStage ha' q) (payAt (payPack (arrTok hb' ha') l) q) ex
  exact (evalPay (atStage hb' q) hf et).trans
    ((pay_eq.mpr (Eventually.of_forall fun i => e (q i) (w i))).trans ex.symm)
end Cut6
open Cut6
def Solo : Obj.{0} := fixed Unit
def solo : Solo := std ()
instance : Testable Solo := smallFixed Unit
abbrev Probe.solo : Probe := ⟨fixed PUnit,smallFixed PUnit⟩
end Conjectures.Bsd.ShaInitialV2.W2
end
/- CUT6. Rich/{Petit,Space}.lean. Covers use the full W2.RSpace.split interface.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
universe u v w
open Cut6
variable {I J : Obj.{0}} {R W : I → I → Prop}
theorem OnKernel.mp (h : OnKernel R) (f : ∀ i j, R i j → W i j) : OnKernel W :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,fun _ _ e => f _ _ (h _ _ e)⟩
theorem OnKernel.pull (h : OnKernel R) {f : J → I} (hf : IsInternal f) :
    OnKernel (fun i j => R (f i) (f j)) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨P,r,h⟩ := h
  exact ⟨P,icomp r f,fun _ _ e => h _ _ (by simpa only [compEval] using e)⟩
theorem OnKernel.test [t : Testable J] {f : I → J} (hf : IsInternal f) :
    OnKernel (fun i j => f i = f j) := by
  obtain ⟨f,rfl⟩ := hf
  exact ⟨⟨J,t⟩,f,fun _ _ e => e⟩
theorem OnKernel.all (h : ∀ i j, R i j) : OnKernel R := by
  obtain ⟨f,_⟩ := internalConst I solo
  exact ⟨⟨Solo,inferInstance⟩,f,fun _ _ _ => h _ _⟩
theorem OnKernel.and (h : OnKernel R) (z : OnKernel W) :
    OnKernel (fun i j => R i j ∧ W i j) := by
  obtain ⟨P,r,h⟩ := h
  obtain ⟨Q,s,z⟩ := z
  let := smallProd P.test Q.test
  have e := OnKernel.test (internalPair (show IsInternal (ieval r) from ⟨_,rfl⟩)
    (show IsInternal (ieval s) from ⟨_,rfl⟩))
  refine e.mp ?_
  intro i j eq
  constructor
  · exact h i j (by simpa only [fst_pair] using congrArg (ieval (fstArr P.obj Q.obj)) eq)
  · exact z i j (by simpa only [snd_pair] using congrArg (ieval (sndArr P.obj Q.obj)) eq)
theorem OnKernel.factor (h : OnKernel R) :
    ∃ P : Probe, ∃ u : Arr P.obj I, ∃ r : Arr I P.obj, ∀ i, R (u (r i)) i := by
  by_cases hi : Nonempty I
  · obtain ⟨P,r,hr⟩ := h
    obtain ⟨t,ht⟩ := innerInverse r hi
    exact ⟨P,t,r,fun i => hr _ _ (ht i)⟩
  · exact ⟨⟨I,smallEmpty hi⟩,iid I,iid I,fun i => (hi ⟨i⟩).elim⟩
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}
theorem LegalFam.petit [Testable I] (h : LegalFam x) : Petit x :=
  ⟨h,(OnKernel.test (internalId I)).mp (by rintro i _ rfl; rfl)⟩
theorem Petit.pull (h : Petit x) (f : J → I) (hf : IsInternal f) :
    Petit (fun j => x (f j)) := ⟨h.legal.pull f hf,h.small.pull hf⟩
theorem Petit.factor {A : Type u} {S : Space} [Law A S] {x : I → A} (h : Petit x) :
    ∃ P : Probe, ∃ r : Arr I P.obj, ∃ y : P → A, LegalFam (I := P.obj) y ∧ x = fun i => y (r i) :=
  let ⟨P,u,r,e⟩ := h.small.factor
  ⟨P,r,_,(h.pull (ieval u) ⟨_,rfl⟩).legal,funext fun _ => (eq_of_heq (e _)).symm⟩
namespace Cut6
/-- A section on a branch for the arbitrary internal covers in W2.RSpace.split. -/
theorem onRange {A : Obj.{0}} {f : A → I} (hf : IsInternal f) (ha : Nonempty A) :
    ∃ t : I → A, IsInternal t ∧ ∀ i, (∃ j, f j = i) → f (t i) = i := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨t,e⟩ := innerInverse f ha
  exact ⟨ieval t,⟨_,rfl⟩,by rintro _ ⟨j,rfl⟩; exact e j⟩
private theorem kernelSide {A : Obj.{0}} {f : A → I} (hf : IsInternal f)
    (h : OnKernel (fun i j => R (f i) (f j))) :
    OnKernel (fun i j => (∃ a, f a = i) → (∃ b, f b = j) → R i j) := by
  by_cases ha : Nonempty A
  · obtain ⟨t,ht,e⟩ := onRange hf ha
    exact (h.pull ht).mp fun i j hij hi hj => by rw [← e i hi,← e j hj]; exact hij
  · exact OnKernel.all fun _ _ hi _ => (ha ⟨hi.choose⟩).elim
end Cut6
variable {A B : Obj.{0}} {f : A → I} {z : B → I}
theorem OnKernel.split (p : IPred I) (hf : IsInternal f) (hz : IsInternal z)
    (cover : ∀ i, (∃ a, f a = i) ∨ (∃ b, z b = i))
    (hl : ∀ a, Truth (p (f a))) (hr : ∀ b, ¬ Truth (p (z b)))
    (l : OnKernel (fun i j => R (f i) (f j))) (r : OnKernel (fun i j => R (z i) (z j))) :
    OnKernel R := by
  let := smallFixed Prop
  have k := OnKernel.test (show IsInternal (ieval p) from ⟨_,rfl⟩)
  refine (k.and ((kernelSide hf l).and (kernelSide hz r))).mp ?_
  rintro i j ⟨e,le,ri⟩
  rcases cover i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases cover j with ⟨b,rfl⟩|⟨b,rfl⟩
  · exact le ⟨_,rfl⟩ ⟨_,rfl⟩
  · exact (hr b ((congrArg Truth e).mp (hl a))).elim
  · exact (hr a ((congrArg Truth e).mpr (hl b))).elim
  · exact ri ⟨_,rfl⟩ ⟨_,rfl⟩
theorem LegalFam.split (p : IPred I) (hf : IsInternal f) (hz : IsInternal z)
    (cover : ∀ i, (∃ a, f a = i) ∨ (∃ b, z b = i))
    (hl : ∀ a, Truth (p (f a))) (hr : ∀ b, ¬ Truth (p (z b)))
    (l : LegalFam (fun j => x (f j))) (r : LegalFam (fun j => x (z j))) :
    LegalFam x := by
  intro P q
  by_cases hp : Nonempty P
  swap
  · exact S.empty hp _
  have left (i : I) (h : Truth (p i)) : ∃ a, f a = i :=
    (cover i).resolve_right (by rintro ⟨b,rfl⟩; exact hr b h)
  have right (i : I) (h : ¬Truth (p i)) : ∃ b, z b = i :=
    (cover i).resolve_left (by rintro ⟨a,rfl⟩; exact h (hl a))
  by_cases ha : Nonempty A
  · obtain ⟨t,ht,et⟩ := onRange hf ha
    have lx := (l.pull t ht) P q
    by_cases hb : Nonempty B
    · obtain ⟨u,hu,eu⟩ := onRange hz hb
      have rx := (r.pull u hu) P q
      refine S.patch (icomp p q) lx rx ?_ ?_
      · intro j h
        rw [compEval] at h
        exact congrArg (fun i => Law.code (x i)) (et _ (left _ h)).symm
      · intro j h
        rw [compEval] at h
        exact congrArg (fun i => Law.code (x i)) (eu _ (right _ h)).symm
    · have e : (fun i => f (t i)) = fun i => i :=
        funext fun i => et i ((cover i).resolve_right fun h => hb ⟨h.choose⟩)
      exact (congrArg (fun g : I → I => S.plot (fun j => Law.code (x (g (q j))))) e).mp lx
  · have h : ∀ i, ∃ b, z b = i := fun i => (cover i).resolve_left fun h => ha ⟨h.choose⟩
    obtain ⟨u,hu,eu⟩ := onRange hz ⟨(h (q hp.some)).choose⟩
    have e : (fun i => z (u i)) = fun i => i := funext fun i => eu i (h i)
    exact (congrArg (fun g : I → I => S.plot (fun j => Law.code (x (g (q j))))) e).mp
      ((r.pull u hu) P q)
theorem Petit.split (p : IPred I) (hf : IsInternal f) (hz : IsInternal z)
    (cover : ∀ i, (∃ a, f a = i) ∨ (∃ b, z b = i))
    (hl : ∀ a, Truth (p (f a))) (hr : ∀ b, ¬ Truth (p (z b)))
    (l : Petit (fun j => x (f j))) (r : Petit (fun j => x (z j))) : Petit x :=
  ⟨.split p hf hz cover hl hr l.legal r.legal,.split p hf hz cover hl hr l.small r.small⟩
theorem Richly.split {U : RSpace} [∀ i, RLaw (α i) U]
    (p : IPred I) (hf : IsInternal f) (hz : IsInternal z)
    (cover : ∀ i, (∃ a, f a = i) ∨ (∃ b, z b = i))
    (hl : ∀ a, Truth (p (f a))) (hr : ∀ b, ¬ Truth (p (z b)))
    (l : Richly (fun j => x (f j))) (r : Richly (fun j => x (z j))) : Richly x :=
  ⟨.split p hf hz cover hl hr l.legal r.legal,
    U.split p A B f z hf hz cover hl hr l.live r.live⟩
end Conjectures.Bsd.ShaInitialV2.W2
end
/- CUT6, Rich/Tactic/{Knotted,Signs,Small}.lean and Rich/Hoist.lean.
   Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Cut6
universe u v w
/-- Just the small-kernel condition (without legality). Used for petit
automation. `Congr` can automate even dependent composition across binders. -/
def Knotted {I : Obj.{0}} {α : I → Sort v} (x : ∀ i, α i) :=
  OnKernel (fun i j => x i ≍ x j)
variable {I : Obj.{0}} {α : I → Sort u} {x : ∀ i, α i}
theorem Knotted.pull {J : Obj.{0}} (h : Knotted x)
    (f : J → I) (hf : IsInternal f) :
    Knotted (fun j => x (f j)) := OnKernel.pull h hf
theorem Knotted.const {A : Sort u} (x : A) :
    Knotted (fun _ : I => x) := OnKernel.all fun _ _ => .refl _
theorem Knotted.domain [Testable I] : Knotted x :=
  (OnKernel.test (f := fun i : I => i) (internalId I)).mp (by rintro i _ rfl; rfl)
namespace RichMeta.Knot
theorem plug {R Q : I → I → Prop} (h : OnKernel fun i j => R i j → Q i j)
    (a : OnKernel R) : OnKernel Q :=
  (h.and a).mp fun _ _ hh => hh.1 hh.2
theorem proof {p q : Prop} (a : p) (b : q) : a ≍ b :=
  proof_irrel_heq ..
theorem cod (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    C ≍ D := by
  obtain rfl := eq_of_heq h
  exact heq_of_eq (funext fun _ => eq_of_heq (H _ _ (.refl _)))
theorem piEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (h : A ≍ B) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    (∀ x, C x) ≍ (∀ y, D y) := by
  have e := cod _ _ _ _ h H
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq e
  rfl
theorem applyEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y) (a : A) (b : B)
    (fg : f ≍ g) (ab : a ≍ b) (H : ∀ x y, x ≍ y → C x ≍ D y) :
    f a ≍ g b := by
  cases ab
  obtain rfl := eq_of_heq (cod _ _ _ _ (.refl _) H)
  obtain rfl := eq_of_heq fg
  rfl
theorem lambdaEq (A B : Sort u) (C : A → Sort v) (D : B → Sort v)
    (f : ∀ x, C x) (g : ∀ y, D y)
    (h : A ≍ B) (fg : ∀ x y, x ≍ y → f x ≍ g y) :
    f ≍ g := by
  exact Function.hfunext (eq_of_heq h) fg
/-- Internal knot search goal in an open binder context; see Congr. -/
def Open (R : I → I → Prop) : Prop := OnKernel R
end RichMeta.Knot
theorem Knotted.proofs {I : Obj.{0}} {p : I → Prop} (x : ∀ i, p i) :
    Knotted x := OnKernel.all fun _ _ => proof_irrel_heq ..
section
variable {I : Obj.{0}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S] {x : ∀ i, α i}
theorem Petit.knotted (h : Petit x) : Knotted x := h.small
theorem Petit.of_knotted (s : Knotted x) (h : LegalFam x) : Petit x := ⟨h,s⟩
end
namespace RichRules
variable {G : W1.Scale} {a b : G.R}
theorem sub_nn (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h
theorem neg_np (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
theorem neg_nn (h : a ≤ 0) : 0 ≤ -a := neg_nonneg.mpr h
theorem inv_nn (h : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr h
theorem inv_p (h : 0 < a) : 0 < a⁻¹ := inv_pos.mpr h
theorem neg_p (h : a < 0) : 0 < -a := neg_pos.mpr h
theorem neg_n (h : 0 < a) : -a < 0 := neg_neg_of_pos h
end RichRules
end Conjectures.Bsd.ShaInitialV2.W2
end
