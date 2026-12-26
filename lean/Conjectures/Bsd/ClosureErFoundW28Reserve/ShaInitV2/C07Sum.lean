import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Roof
import Conjectures.Bsd.ClosureShaInitialV2.W2dCurveAndPortal

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RankCircuits/NSA/{Internal,RSum}.lean. The evaluation lemmas through evalPay
   reuse C06RichSupply's dynamic evaluation proof, scoped here under Cut7.
   The sum is evaluated using the actual choices of W2d.sumOn. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
namespace Cut7
variable {A B C : Obj.{0}} {s : Stage} {α β γ : Sample → Type}
theorem payFrom (d : G D.{0}) (h : tok d = A.token) :
    payload (fromPayload A d h) = d :=
  congrArg Subtype.val (A.store.apply_symm_apply ⟨d, h⟩)
theorem arrTok (ha : A.token = g s α) (hb : B.token = g s β) :
    (Arr A B).token = g s (fun i => α i → β i) := by
  rw [Arr, obj₂, Obj.token_ofToken, ha, hb]
  rfl
theorem atStage (ha : A.token = g s α) (r : Reidx s) :
    A.token = g r.stage (fun i => α (r i)) := ha.trans (g_reidx r α).symm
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


private def dynSum (A : Type) (z : D.{0} × D.{0}) : ℝ := by
  classical
  exact if h : z.1.type = Finset A then
    if k : z.2.type = (A → ℝ) then ∑ x ∈ (cast h z.1.val : Finset A), (cast k z.2.val) x
    else 0 else 0

private theorem dynSum_mk {A : Type} (s : Finset A) (f : A → ℝ) :
    dynSum A (D.mk _ s, D.mk _ f) = ∑ x ∈ s, f x := by simp [dynSum]

def sumRaw {I : Obj.{0}} (u : HFinset I) (f : Arr I HReal) : Hy ℝ :=
  (germEquiv ℝ).symm (G.map₂ dynSum I.token (G.map₂ Prod.mk (payload u) (payload f)))

theorem sumRaw_at {I : Obj.{0}} {u : HFinset I} {f : Arr I HReal}
    {uv : ∀ k, Finset (α k)} {fv : ∀ k, α k → ℝ}
    (hi : I.token = g s α) (hu : payload u = pay s uv) (hf : payload f = pay s fv) :
    sumRaw u f = germ s (fun k => ∑ x ∈ uv k, fv k x) := by
  rw [sumRaw,hi,hu,hf]
  simp only [pay,G.map₂_g,dynSum_mk]
  rfl

open Square.Curve.Bundle

variable {I : Obj.{0}} {G : W1.Scale}

theorem sumOn_rep (u : HFinset I) (f : I → G.R)
    (h : ∃ z : Arr I HReal, ∀ i, i ∈ u → G.EqMod (ieval z i) (f i).val) :
    sumOn u f = ScaleExt.res G (sumRaw u h.choose) := by
  classical
  let ps := obj_single_tok I
  let j := ps.choose
  let a := ps.choose_spec.choose
  have hi : I.token = GermKit.g j a := ps.choose_spec.choose_spec
  have hs : (HFinset I).token = GermKit.g j (fun k => Finset (a k)) := by
    rw [HFinset, obj₁, Obj.token_ofToken, hi]; rfl
  have hr : HReal.token = GermKit.g j (fun _ => ℝ) := fixed_at ℝ j
  have hf := arrTok hi hr
  let ps0 := exists_pay ((tok_payload u).trans hs)
  let rs := ps0.choose
  let sv := ps0.choose_spec.choose
  let pg := exists_pay ((tok_payload h.choose).trans (atStage hf rs))
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  have hu : payload u = pay rg.stage (fun k => sv (rg k)) :=
    ps0.choose_spec.choose_spec.symm.trans (pay_reidx rg sv).symm
  have hz : payload h.choose = pay rg.stage gv := pg.choose_spec.choose_spec.symm
  rw [sumOn, dite_eq_left h, sumRaw_at (atStage (atStage hi rs) rg) hu hz]

private theorem choose_eq {A : Type} {P Q : A → Prop} (hp : ∃ x, P x) (hq : ∃ x, Q x)
    (e : P = Q) : hp.choose = hq.choose := by subst Q; rfl

theorem sumOn_congr (u : HFinset I) {f f' : I → G.R} (e : ∀ i, i ∈ u → f i = f' i) :
    sumOn u f = sumOn u f' := by
  classical
  let p := fun (f : I → G.R) (z : Arr I HReal) => ∀ i, i ∈ u → G.EqMod (ieval z i) (f i).val
  have he : p f = p f' := by
    funext z
    apply propext
    exact ⟨fun h i hi => (e i hi) ▸ h i hi, fun h i hi => (e i hi).symm ▸ h i hi⟩
  by_cases h : ∃ z, p f z
  · have h' : ∃ z, p f' z := he ▸ h
    rw [sumOn_rep u f h,sumOn_rep u f' h',choose_eq h h' he]
  · have h' : ¬ ∃ z, p f' z := he ▸ h
    rw [sumOn, sumOn, dite_eq_right h, dite_eq_right h']

end Cut7
end Conjectures.Bsd.ShaInitialV2.W2
