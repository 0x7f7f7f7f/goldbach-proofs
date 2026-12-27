import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Setup

/- Uniform bounds on arbitrary probe rows and simultaneous transfer of finite sums. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

/-- A coded family on a probe attains an upper bound of moderate size. -/
theorem probe_bound {H : Scale} {I : Obj.{0}} [Testable I] {x : I → Hy ℝ}
    (h : P751.Coded x) (hm : ∀ i, H.Mod (x i)) :
    ∃ b : Hy ℝ, 0 ≤ b ∧ H.Mod b ∧ ∀ i, x i ≤ b := by
  by_cases hi : Nonempty I
  case neg => exact ⟨0, le_rfl, mod_zero H, fun i => (hi ⟨i⟩).elim⟩
  -- As in P751.sum_bound, pass to a stage with nonempty finite fibres.
  obtain ⟨t, ht⟩ := get_rep h
  obtain ⟨j, a, f, ha, rfl⟩ := pair_surj I.token t
  obtain ⟨r, v, _⟩ := exists_pay ((tok_payload hi.some).trans ha.symm)
  obtain ⟨s, _, hs⟩ := reindex_of_eventually
    ((finiteAt (atStage ha.symm r)).mp (Testable.finite (A := I)))
  let m := r.comp s
  have maxima (n : Sample) : ∃ k : a (m n), ∀ i : a (m n),
      f (m n) (D.mk _ i) ≤ f (m n) (D.mk _ k) := by
    have : Finite (a (m n)) := hs n
    have : Nonempty (a (m n)) := ⟨v (s n)⟩
    let _ := Fintype.ofFinite (a (m n))
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (fun i : a (m n) => f (m n) (D.mk _ i)) Finset.univ_nonempty
    exact ⟨k, fun i => hk i (Finset.mem_univ i)⟩
  choose k hk using maxima
  let z := pack (atStage ha.symm m) k
  have hz : payload z = pay m.stage k := payPack _ _
  refine ⟨|x z|, abs_nonneg _, mod_abs (hm z), fun i => le_trans ?_ (le_abs_self (x z))⟩
  obtain ⟨d, w, hw⟩ := exists_pay ((tok_payload i).trans (atStage ha.symm m))
  rw [← ht i, ← ht z, get_g (a := a) (m.comp d) w hw.symm,
    get_g (a := a) (m.comp d) (fun n => k (d n)) (payAt hz d), gle]
  exact Eventually.of_forall fun n => hk (d n) (w n)

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

/-- Test the bound on the graph probe, which covers every dependent pair. -/
theorem row_bound {H : Scale} {Q : Probe} {F : Q → Obj.{0}}
    (hi : XTR.EnginePlot.IndexPlot F) (sm : ∀ q, H.Small (F q))
    (P : ∀ q, F q → Hy ℝ → Prop)
    (h : ∀ (L : Probe) (u : Arr L.obj Q.obj) (k : ∀ q, F (ieval u q)),
      XTR.EnginePlot.BoxedU (P := L) (I := fun q => F (ieval u q)) k →
      ∃ b : Hy ℝ, 0 ≤ b ∧ H.Mod b ∧ ∀ q, P (ieval u q) (k q) b) :
    ∃ b : Hy ℝ, 0 ≤ b ∧ H.Mod b ∧ ∀ q i, P q i b := by
  -- The graph and its two projections follow P751.regroup and P751.flatten
  -- in S1P751HxUnitObject. Here we retain the bound on the entire graph.
  obtain ⟨j, a, b, ha, hb⟩ := hi
  have hf (p : Q) : (F p).token = ev (table j b) (payload p) := by
    obtain ⟨r, v, hv, he⟩ := hb p
    rw [hv, table_pay]
    exact he
  let ab n := Σ t, b n t
  let J := Obj.ofToken (g j ab)
  have hj : J.token = g j ab := Obj.token_ofToken _
  let L : Probe := ⟨J, graphTest ha hf sm hj⟩
  let u : Arr J Q.obj := pack (arrTok hj ha) (fun _ => Sigma.fst)
  have hu : payload u = pay j (fun n (z : ab n) => z.1) := payPack _ _
  let snd := table j (fun n (z : ab n) => D.mk _ z.2)
  have ht (q : J) : tok (ev snd (payload q)) = (F (ieval u q)).token := by
    obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload q).trans hj)
    rw [hf, evalPay (atStage ha r) (payAt hu r) hv.symm, ← hv, table_pay, table_pay]
    rfl
  let k (q : J) := fromPayload (F (ieval u q)) _ (ht q)
  have hk (q : J) : payload (k q) = ev snd (payload q) := payFrom ..
  have boxed : XTR.EnginePlot.BoxedU (P := L) (I := fun q => F (ieval u q)) k :=
    boxedOf ⟨snd, hk⟩
  obtain ⟨c, hc, hm, hp⟩ := h L u k boxed
  refine ⟨c, hc, hm, ?_⟩
  intro p i
  -- Lift the pair to a common stage before transporting the dependent predicate.
  obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload p).trans ha)
  have he := hf p
  rw [← hv, table_pay] at he
  obtain ⟨l, w, hw⟩ := exists_pay ((tok_payload i).trans he)
  let m := r.comp l
  let vw (n : Sample) : ab (m n) := ⟨v (l n), w n⟩
  let q := pack (atStage hj m) vw
  have hq : payload q = pay m.stage vw := payPack _ _
  have e : ieval u q = p := by
    apply payload_inj
    exact (evalPay (atStage ha m) (payAt hu m) hq).trans (payAt hv.symm l).symm
  have ke : payload (k q) = payload i := by
    rw [hk, hq]
    exact (table_pay (fun n (z : ab n) => D.mk _ z.2) m vw).trans hw
  have good : P (ieval u q) (k q) c := hp q
  generalize k q = y at ke good
  revert y
  generalize ieval u q = p' at e ⊢
  subst p'
  intro y hy hyP
  rwa [payload_inj hy] at hyP

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

/-- One moderate upper bound controls all cardinalities of a small index plot. -/
theorem arity_bound {H : Scale} {Q : Probe} {F : Q → Obj.{0}}
    (hi : XTR.EnginePlot.IndexPlot F) (sm : ∀ q, H.Small (F q)) :
    ∃ b : Hy ℝ, 0 ≤ b ∧ H.Mod b ∧ ∀ q, hnatToReal (hcard (F q)) ≤ b := by
  have hc : P751.Coded (I := Q.obj) (fun q => hcard (F q)) := by
    obtain ⟨j, a, b, _, hb⟩ := hi
    refine ⟨table j (fun n (u : a n) => Nat.card (b n u)), ?_⟩
    intro q
    obtain ⟨r, v, hv, he⟩ := hb q
    dsimp only
    rw [cardAt he, germ, Equiv.apply_symm_apply, hv, table_pay]
  have := Q.test
  exact probe_bound (hc.map (fun n : ℕ => (n : ℝ))) (fun q => (sm q).2)

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

/-- Evaluate one summand using the parameter, projection, inclusion and row value. -/
def stdTerm {α β : Type} (f : α → E → E → β → E) (c : Hy α) (d e : M) (b : Hy β) : M :=
  hyMap₂ (fun a b => f a.1 a.2.1 a.2.2 b) (hyMap₂ Prod.mk c (hyMap₂ Prod.mk d e)) b

/-- Transfer a simultaneous finite-sum statement to a coded hyperfinite family. -/
theorem sum_transfer {I : Obj.{0}} {α β : Type}
    (c : Hy α) (R : α → β → Prop) (B : α → ℕ → E → E → Prop)
    (f g : α → E → E → β → E)
    (stdstep : ∀ (a : α) (ι : Type) [Fintype ι] (d e : ι → E),
      (∀ i k, d i * e k = if i = k then 1 else 0) →
      ∀ h : ι → β, (∀ i, R a (h i)) →
        B a (Fintype.card ι) (∑ i, f a (d i) (e i) (h i)) (∑ i, g a (d i) (e i) (h i)))
    (hi : IsHFinite I) (x : I → Hy β) (hx : P751.Coded x) (h : ∀ i, hyPred₂ R c (x i)) :
    hyPred₂ (fun a b => B a.1 a.2 b.1 b.2) (hyMap₂ Prod.mk c (hcard I))
      (hyMap₂ Prod.mk
        (total I (fun i => stdTerm f c (P751.d i) (P751.e i) (x i)))
        (total I (fun i => stdTerm g c (P751.d i) (P751.e i) (x i)))) := by
  -- Represent the index, the coded row and the parameter at one stage.
  obtain ⟨t, ht⟩ := get_rep hx
  obtain ⟨j, A, u, hA, rfl⟩ := pair_surj I.token t
  let p := Reidx.grow (Stage.le_joint_left j (support (germEquiv α c)))
  obtain ⟨a, ha⟩ := support_le (d := germEquiv α c) (j := p.stage) (Stage.le_joint_right ..)
  let ι (n : Sample) := A (p n)
  let row (n : Sample) := u (p n)
  have hι : I.token = GermKit.g p.stage ι := atStage hA.symm p
  have hx' (i : I) : get (GermKit.g p.stage row) i = x i := by
    rw [show GermKit.g p.stage row = GermKit.g j u from g_reidx p u, ht]
  have hc : c = germ p.stage a := ((germEquiv α).symm_apply_eq.mpr ha).symm
  have hc' (r : Reidx p.stage) : c = germ r.stage (fun n => a (r n)) :=
    hc.trans (congrArg (germEquiv α).symm (g_reidx r a).symm)
  have good : ∀ᶠ n in base p.stage, ∀ i : ι n, R (a n) (row n (D.mk _ i)) := by
    refine allAt hι ?_
    intro i r v hv
    have hi' := h i
    rwa [hc' r, ← hx' i, get_g (a := ι) r v hv, hyPred₂_iff] at hi'
  -- Both sums use the very same split maps on every finite fibre.
  let term (F : α → E → E → β → E) (n : Sample) (z : P751.Dyn) :=
    F (a n) (P751.Std.split z).1 (P751.Std.split z).2 (row n z)
  have repr (F : α → E → E → β → E) (i : I) :
      get (GermKit.g p.stage (term F)) i = stdTerm F c (P751.d i) (P751.e i) (x i) := by
    obtain ⟨r, v, hv⟩ := exists_pay ((tok_payload i).trans hι)
    rw [get_g (a := ι) r v hv.symm, hc' r, ← hx' i, get_g (a := ι) r v hv.symm]
    simp only [stdTerm, P751.d, P751.e, readD, ← hv, pay, germ, hyMap₂,
      Equiv.apply_symm_apply, G.map_g, G.map₂_g, term]
  rw [total_get (repr f), total_get (repr g), sumT_at hι, sumT_at hι, hc, cardAt hι,
    hyMap₂_germ, hyMap₂_germ, hyPred₂_iff]
  filter_upwards [(finiteAt hι).mp hi, good] with n hn hr
  let _ := Fintype.ofFinite (ι n)
  rw [Nat.card_eq_fintype_card, addRow_eq, addRow_eq]
  exact stdstep (a n) (ι n) (fun i => (P751.Std.split (D.mk _ i)).1)
    (fun i => (P751.Std.split (D.mk _ i)).2) P751.Std.splits
    (fun i => row n (D.mk _ i)) hr

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

/-- Alignment of several ordinary representatives at one stage. -/
theorem unpack_pair {A B : Type} {j : Stage} (a : Hy A) (b : Hy B) {x : Sample → A × B}
    (h : germ j x = hyMap₂ Prod.mk a b) :
    germ j (fun i => (x i).1) = a ∧ germ j (fun i => (x i).2) = b := by
  have e := congrArg (hyMap Prod.fst) h
  have f := congrArg (hyMap Prod.snd) h
  obtain ⟨t,u,v,rfl,rfl⟩ := hy_pair_germ a b
  simp only [hyMap₂_germ,hyMap_germ] at e f
  exact ⟨e,f⟩

theorem rep4 {A B C D : Type} (a : Hy A) (b : Hy B) (c : Hy C)
    (d : Hy D) :
    ∃ (j : Stage) (a' : Sample → A) (b' : Sample → B) (c' : Sample → C) (d' : Sample → D),
      germ j a' = a ∧ germ j b' = b ∧ germ j c' = c ∧ germ j d' = d := by
  obtain ⟨j,u,v,w,hu,hv,hw⟩ :=
    hy_triple_germ (hyMap₂ Prod.mk a b) c d
  obtain ⟨ha,hb⟩ := unpack_pair a b hu
  exact ⟨j,_,_,_,_,ha,hb,hv,hw⟩

theorem rep5 {A B C D E : Type} (a : Hy A) (b : Hy B) (c : Hy C)
    (d : Hy D) (e : Hy E) :
    ∃ (j : Stage) (a' : Sample → A) (b' : Sample → B) (c' : Sample → C) (d' : Sample → D) (e' : Sample → E),
      germ j a' = a ∧ germ j b' = b ∧ germ j c' = c ∧ germ j d' = d ∧ germ j e' = e := by
  obtain ⟨j,u,v,w,hu,hv,hw⟩ :=
    hy_triple_germ (hyMap₂ Prod.mk a b) (hyMap₂ Prod.mk c d) e
  obtain ⟨ha,hb⟩ := unpack_pair a b hu
  obtain ⟨hc,hd⟩ := unpack_pair c d hv
  exact ⟨j,_,_,_,_,_,ha,hb,hc,hd,hw⟩

theorem rep6 {A B C D E F : Type} (a : Hy A) (b : Hy B) (c : Hy C)
    (d : Hy D) (e : Hy E) (f : Hy F) :
    ∃ (j : Stage) (a' : Sample → A) (b' : Sample → B) (c' : Sample → C) (d' : Sample → D) (e' : Sample → E) (f' : Sample → F),
      germ j a' = a ∧ germ j b' = b ∧ germ j c' = c ∧ germ j d' = d ∧ germ j e' = e ∧ germ j f' = f := by
  obtain ⟨j,u,v,w,hu,hv,hw⟩ :=
    hy_triple_germ (hyMap₂ Prod.mk a b) (hyMap₂ Prod.mk c d) (hyMap₂ Prod.mk e f)
  obtain ⟨ha,hb⟩ := unpack_pair a b hu
  obtain ⟨hc,hd⟩ := unpack_pair c d hv
  obtain ⟨he,hf⟩ := unpack_pair e f hw
  exact ⟨j,_,_,_,_,_,_,ha,hb,hc,hd,he,hf⟩

theorem rep7 {A B C D E F G : Type} (a : Hy A) (b : Hy B) (c : Hy C)
    (d : Hy D) (e : Hy E) (f : Hy F) (g : Hy G) :
    ∃ (j : Stage) (a' : Sample → A) (b' : Sample → B) (c' : Sample → C) (d' : Sample → D) (e' : Sample → E) (f' : Sample → F) (g' : Sample → G),
      germ j a' = a ∧ germ j b' = b ∧ germ j c' = c ∧ germ j d' = d ∧ germ j e' = e ∧ germ j f' = f ∧ germ j g' = g := by
  obtain ⟨j,u,v,w,s,hu,hv,hw,hs⟩ :=
    rep4 (hyMap₂ Prod.mk a b) (hyMap₂ Prod.mk c d) (hyMap₂ Prod.mk e f) g
  obtain ⟨ha,hb⟩ := unpack_pair a b hu
  obtain ⟨hc,hd⟩ := unpack_pair c d hv
  obtain ⟨he,hf⟩ := unpack_pair e f hw
  exact ⟨j,_,_,_,_,_,_,_,ha,hb,hc,hd,he,hf,hs⟩

end WriteObstruction

end
