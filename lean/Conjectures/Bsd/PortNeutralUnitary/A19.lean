import Conjectures.Bsd.PortNeutralUnitary.A18

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Limit.FormComplete.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology

structure Span (V : Coh) where
  A : V.C.Ob
  S : V.G.Ob
  p : V.G.Arr
  q : V.G.Arr
variable {V : Coh}

structure Span.Valid (x : Span V) (X : V.G.Ob) : Prop where
  bundle : V.Bundle x.A
  p : (Sheet.Arr.On x.p x.S X)
  q : (Sheet.Arr.On x.q x.S (V.η.ob x.A))

def Span.shape (x : Span V) : ℝ × ℝ × ℝ × ℝ :=
  (x.S.rk, (V.η.ob x.A).rk, Conjectures.Bsd.SeedC03.HeckeWeil.AR.len x.p, Conjectures.Bsd.SeedC03.HeckeWeil.AR.len x.q)

def shape (X : V.G.Ob) : ℝ × ℝ × ℝ × ℝ := (X.rk, X.rk, X.rk, X.rk)
variable {ι : Type*} [Small.{1} ι] [UPTheory]
  {U : Ultrafilter ι} {W : ι → Coh} {L : Ultra U W V}

def Spans (l : L.g.UPLink) (x : ∀ i, Span (W i)) (A : V.C.Ob) : Prop :=
  ∃ s a : L.g.UPLink, s.src = (fun i => (x i).S) ∧
    s.Arr l (fun i => (x i).p) l.tgt.id ∧
    s.Arr a (fun i => (x i).q) l.tgt.id ∧
    L.Pass (fun i => (x i).A) a A
open Map.UPLink
namespace Spans
variable {l : L.g.UPLink} {x y : ∀ i, Span (W i)} {A B : V.C.Ob}

lemma valid (h : Spans l x A) : ∀ᶠ i in U, (x i).Valid (l.src i) := by
  obtain ⟨s,a,e,p,q,pass⟩ := h
  obtain ⟨ad,src,_⟩ := L.passLaw.typed pass
  filter_upwards [ad.bundle,p.host,q.host,src] with i b hp hq h
  rw [e] at hp hq
  exact ⟨b, hp, h.symm ▸ hq⟩

lemma shape_lim (h : Spans l x A) :
    Tendsto (fun i => (x i).shape) U (𝓝 (shape l.tgt)) := by
  obtain ⟨s,a,e,p,q,pass⟩ := h
  apply Tendsto.prodMk_nhds
  · simpa only [e, ← p.src, Ob.src_id] using s.rk
  apply Tendsto.prodMk_nhds
  · refine (show Tendsto _ _ (𝓝 l.tgt.rk) from ?_).congr'
      ((L.passLaw.typed pass).2.1.mono fun _ h => congrArg Ob.rk h.symm)
    simpa only [← q.tgt, Ob.tgt_id] using a.rk
  simpa using p.len.prodMk_nhds q.len

lemma bundle (h : Spans l x A) : V.Bundle A := by
  obtain ⟨_,_,_,_,_,pass⟩ := h; exact (L.passLaw.typed pass).2.2.1

lemma eta (h : Spans l x A) : V.η.ob A = l.tgt := by
  obtain ⟨_,_,_,_,q,pass⟩ := h; exact (L.passLaw.typed pass).2.2.2.trans q.tgt.symm

lemma slope_lim [L.BundleLaws] (h : Spans l x A) :
    Tendsto (fun i => (W i).slope (x i).A) U (𝓝 (V.slope A)) := by
  obtain ⟨_,_,_,_,_,pass⟩ := h; exact BundleLaws.slope (L := L) ⟨_,_,_,pass⟩

lemma surj (ha : V.Bundle A) (e : V.η.ob A = l.tgt) :
    ∃ x, Spans l x A := by
  obtain ⟨B,a,pass⟩ := L.passLaw.exists_src ha
  have et := e.symm.trans (L.passLaw.typed pass).2.2.2
  have on : (Sheet.Arr.On (l.tgt.id.pair l.tgt.id) l.tgt ((l.plus a).tgt)) := by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_pair l.tgt.id l.tgt.id) (Eq.trans (Ob.src_id l.tgt) et)) (Eq.symm et), Eq.trans (Eq.trans (Arr.tgt_pairP l.tgt.id l.tgt.id) (Eq.trans (congrArg (fun x => HasPlus.plus x l.tgt.id.tgt) (Eq.trans (Ob.tgt_id l.tgt) et)) (congrArg (fun x => HasPlus.plus a.tgt x) (Eq.trans (Ob.tgt_id l.tgt) et)))) (Eq.symm (Eq.trans (tgt_plusP l a) (congrArg (fun x => HasPlus.plus x a.tgt) et)))⟩
  obtain ⟨Y,hy,cy⟩ := cut_surj_all (l.plus a) (u := (l.tgt.id.pair l.tgt.id).im) (by exact le_trans (Arr.im_le_full (l.tgt.id.pair l.tgt.id)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (l.plus a).tgt.full) (Eq.trans (Arr.tgt_pairP l.tgt.id l.tgt.id) (Eq.trans (congrArg (fun x => HasPlus.plus x l.tgt.id.tgt) (Eq.trans (Ob.tgt_id l.tgt) et)) (congrArg (fun x => HasPlus.plus a.tgt x) (Eq.trans (Ob.tgt_id l.tgt) et))))) (congrArg (fun x => (HasPlus.plus a.tgt a.tgt).full ≤ x.full) (Eq.trans (tgt_plusP l a) (congrArg (fun x => HasPlus.plus x a.tgt) et)))) (le_refl (HasPlus.plus a.tgt a.tgt).full)))
  let M := (l.plus a).src
  let f i := (M i).incl (Y i)
  obtain ⟨s, _, _, arr⟩ := (l.plus a).exists_mono
    (.of_forall fun i => (by exact Arr.on_iff.mpr ⟨Ob.src_incl (M i) (Y i), Ob.tgt_incl (M i) (Y i)⟩ : (Sheet.Arr.On ((M i).incl (Y i)) ((M i).sub (Y i)) ((M i))))) on
    (.of_forall fun i => (M i).mono_incl (Y i)) (l.tgt.mono_id.pair_left _)
    (cy.congr (.of_forall fun i => (Ob.im_incl (hy i)).symm)).eq
  refine ⟨fun i => ⟨B i, s.src i, (Sheet.Arr.comp ((l.src i).fst (a.src i)) (f i)),
    (Sheet.Arr.comp ((l.src i).snd (a.src i)) (f i))⟩, s, a, rfl, ?_, ?_, pass⟩
  · have hp := (Arr.fst l a).comp arr
    (focus (rewrite [Sheet.Arr.fst_comp_pairP] at hp; rotate_left; exact Eq.trans (Eq.trans (Ob.tgt_id l.tgt) et) (Eq.symm et); exact Eq.trans (Ob.tgt_id l.tgt) et; try with_reducible rfl))
    exact hp
  · have hq := (Arr.snd l a).comp arr
    (focus (rewrite [Sheet.Arr.snd_comp_pair] at hq; rotate_left; exact Eq.trans (Eq.trans (Ob.tgt_id l.tgt) et) (Eq.symm et); exact Eq.trans (Ob.tgt_id l.tgt) et; exact Eq.refl l.tgt.id.src; try with_reducible rfl))
    exact hq

lemma up_iso {X Y : ∀ i, (W i).G.Ob} {f} {r : ℝ}
    (on : ∀ᶠ i in U, (Sheet.Arr.On (f i) (X i) (Y i)))
    (rx : Tendsto (fun i => (X i).rk) U (𝓝 r))
    (ry : Tendsto (fun i => (Y i).rk) U (𝓝 r))
    (rf : Tendsto (fun i => Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (f i)) U (𝓝 r)) : (UP.arr U f).Iso := by
  have a := UP.Fits.of_tendsto rx
  have b := UP.Fits.of_tendsto ry
  have e := tendsto_nhds_unique (UP.arr_len (.of_on a b on)) rf
  constructor
  · rw [Arr.mono_iff_len, (UP.arr_on on).src, e]
    exact tendsto_nhds_unique rx (UP.ob_rk a)
  · rw [Arr.epi_iff_len, (UP.arr_on on).tgt, e]
    exact tendsto_nhds_unique ry (UP.ob_rk b)

lemma build (ev : ∀ᶠ i in U, (x i).Valid (l.src i))
    (r : Tendsto (fun i => (x i).shape) U (𝓝 (shape l.tgt)))
    (ui : SLaw.UI (fun i => (W i).slope (x i).A) U) :
    ∃ A, Spans l x A := by
  have pon := ev.mono fun _ h => h.p
  have qon := ev.mono fun _ h => h.q
  have rs := r.fst_nhds
  have ra := r.snd_nhds.fst_nhds
  have rp := r.snd_nhds.snd_nhds.fst_nhds
  have rq := r.snd_nhds.snd_nhds.snd_nhds
  obtain ⟨s,src,tgt,p⟩ := l.exists_back (.of_tendsto rs) pon
    (up_iso pon rs l.rk rp)
    (by exact Arr.on_iff.mpr ⟨Ob.src_id l.tgt, Ob.tgt_id l.tgt⟩ : (Sheet.Arr.On l.tgt.id l.tgt l.tgt)) l.tgt.iso_id
  obtain ⟨a,e,_,q⟩ := s.exists_up_step
    (Y := fun i => (W i).η.ob (x i).A) (.of_tendsto ra) (by rw [src]; exact qon)
    (up_iso qon rs ra rq)
    (by exact Arr.on_iff.mpr ⟨Eq.trans (Ob.src_id l.tgt) (Eq.symm tgt), Ob.tgt_id l.tgt⟩ : (Sheet.Arr.On l.tgt.id s.tgt l.tgt)) l.tgt.iso_id
  obtain ⟨A,pass⟩ := L.passLaw.exists_pass ⟨ev.mono fun _ h => h.bundle, ui⟩ a
    (.of_forall fun i => congrFun e.symm i)
  exact ⟨A,s,a,src,p,q,pass⟩
end Spans

def testCut (V : Coh) (A B : V.C.Ob) (U : V.G.Cut) (n : ℕ) : ℝ :=
  max 0 (V.d A + (V.D ((Sheet.HasPlus.plus A B))).pinCost U n n)

def test (V : Coh) (A B : V.C.Ob) : ℕ → ℝ :=
  testCut V A B (V.η.ob A).id.graph

omit [UPTheory] in
lemma below_iff_test [V.Core] {A B : V.C.Ob}
    (a : V.Bundle A) (b : V.Bundle B) (e : V.η.ob A = V.η.ob B) :
    V.Below A B ↔ test V A B = 0 := by
  have g := (a.plus b).good
  have h := g.closedLaw.pinCost_diag_le_iff (c := -V.d A) (x := (V.η.ob A).id.graph)
  have ar (x y : ℝ) : x + y ≤ 0 ↔ y ≤ -x := by constructor <;> intro <;> linarith
  simp only [test, testCut, funext_iff, Pi.zero_apply, max_eq_left_iff, ar]
  constructor
  · intro k n
    have gap := k.comm.gap_le_iff.mpr k
    exact (h.mpr ⟨k.comm.graph, neg_le_neg (sub_nonpos.mp gap)⟩ n (by positivity))
  · intro k
    obtain ⟨reg,deg⟩ := h.mp (by
      intro t _
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact (g.feasible.monotone_pinCost _ hn).trans (k n))
    have c : V.Comm A B := ⟨⟨a,b,by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Ob.src_id (V.η.ob A)) e) (Eq.symm e), Eq.trans (Ob.tgt_id (V.η.ob A)) e⟩,reg⟩⟩
    exact c.gap_le_iff.mp (sub_nonpos.mpr (neg_le_neg_iff.mp deg))

def Span.test (x y : Span V) (X : V.G.Ob) : ℕ → ℝ :=
  testCut V x.A y.A (((Sheet.HasPlus.plus x.q y.q)).map (((Sheet.HasPlus.plus x.p y.p)).comap X.id.graph))

lemma Spans.test_lim {l : L.g.UPLink} {x y : ∀ i, Span (W i)} {A B : V.C.Ob}
    [L.BundleLaws] (ha : Spans l x A) (hb : Spans l y B) :
    Tendsto (fun i => (x i).test (y i) (l.src i)) U (𝓝 (test V A B)) := by
  unfold test Span.test
  rw [ha.eta]
  obtain ⟨_,a,_,p,q,pass⟩ := ha
  obtain ⟨_,b,_,p',q',pass'⟩ := hb
  have cut := (q.plus q').map ((p.plus p').comap (Arr.id l).graph)
  simp at cut
  have le : l.tgt.id.graph ≤ ((Sheet.HasPlus.plus l.tgt l.tgt)).full := l.tgt.id.graph_le_full
  rw [Ob.comap_id, inf_eq_left.mpr le,
    Ob.map_id, inf_eq_left.mpr le] at cut
  let A' : L.BLink := ⟨_,_,_,pass⟩
  let B' : L.BLink := ⟨_,_,_,pass'⟩
  exact tendsto_pi_nhds.mpr fun n => tendsto_const_nhds.max ((BundleLaws.d A').add
    ((A'.plus B').relaxed.tendsto_pinCost cut tendsto_const_nhds tendsto_const_nhds))
variable [FreeUl U] [L.BundleLaws]

omit [Small.{1} ι] [UPTheory] in
lemma diagonal {κ α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {F : Filter κ} [F.NeBot] {P : κ → ι → Prop} {f : κ → ι → α} {g : κ → α} {a : α}
    (h : ∀ k, ∀ᶠ i in U, P k i) (hl : ∀ k, Tendsto (f k) U (𝓝 (g k)))
    (hm : Tendsto g F (𝓝 a)) :
    ∃ d : ι → κ, (∀ᶠ i in U, P (d i) i) ∧ Tendsto (fun i => f (d i) i) U (𝓝 a) := by
  obtain ⟨s,b⟩ := exists_antitone_basis (𝓝 a)
  have hit (n : ℕ) : ∃ k, ∀ᶠ i in U, P k i ∧ f k i ∈ s n := by
    obtain ⟨k,hk⟩ := (hm.eventually (eventually_eventually_nhds.mpr (b.mem n))).exists
    exact ⟨k,(h k).and ((hl k).eventually hk)⟩
  choose k hk using hit
  obtain ⟨d,hd,ev⟩ := FreeUl.diagonal hk
  refine ⟨_, ev.mono fun i hi => hi.1, b.tendsto_right_iff.mpr fun n _ => ?_⟩
  filter_upwards [ev, hd.eventually (eventually_ge_atTop n)] with i hi le
  exact b.antitone le hi.2

def orient {α : Type*} {β : Sort*} (inc : Bool) (r : α → α → β) (x y : α) : β :=
  match inc with
  | true => r x y
  | false => r y x
variable (inc : Bool)

lemma close (l : L.g.UPLink) {f : ℕ → V.C.Ob} (bf : ∀ n, V.Bundle (f n))
    (e : ∀ n, V.η.ob (f n) = l.tgt)
    {F : Filter ℕ} [F.NeBot] {s : SLaw} {t : ℕ → ℕ → ℝ}
    (sl : Tendsto (fun k => V.slope (f k)) F (𝓝 s))
    (ts : Tendsto (fun k n => orient inc (test V) (f n) (f k)) F (𝓝 t)) :
    ∃ A, V.Bundle A ∧ V.η.ob A = l.tgt ∧ V.slope A = s ∧
      (∀ n, orient inc (test V) (f n) A = t n) := by
  choose x hx using fun n => Spans.surj (bf n) (e n)
  let t' i u n := orient inc Span.test (x n i) u (l.src i)
  let obs i u := (t' i u, (W i).slope u.A, u.shape)
  let Obs A := ((fun n => orient inc (test V) (f n) A), V.slope A, shape l.tgt)
  have lim y A (h : Spans l y A) : Tendsto (fun i => obs i (y i)) U (𝓝 (Obs A)) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun n => ?_)
      (h.slope_lim.prodMk_nhds h.shape_lim)
    cases inc
    · exact h.test_lim (hx n)
    · exact (hx n).test_lim h
  have tgt : Tendsto (Obs ∘ f) F (𝓝 (t, s, shape l.tgt)) :=
    ts.prodMk_nhds (sl.prodMk_nhds tendsto_const_nhds)
  obtain ⟨d,ev,td⟩ := diagonal (fun n => (hx n).valid) (fun n => lim _ _ (hx n)) tgt
  have shape := td.snd_nhds.snd_nhds
  have slope := td.snd_nhds.fst_nhds
  obtain ⟨A,hA⟩ := Spans.build ev shape (.of_tendsto slope)
  have eq := tendsto_nhds_unique (lim _ _ hA) td
  exact ⟨A,hA.bundle,hA.eta,congrArg (·.2.1) eq, fun n => congrArg (·.1 n) eq⟩
variable [V.Core]

omit [UPTheory] in
lemma slope_tail {A B : V.C.Ob} (h : V.Below A B ∨ V.Below B A)
    {t ε : ℝ} (d : dist (V.d A) (V.d B) < ε / 2)
    (c : (V.slope A).call t ≤ ε / 2)
    (p : (V.slope A).put (-t) ≤ ε / 2) :
    (V.slope B).call t ≤ ε ∧ (V.slope B).put (-t) ≤ ε := by
  have cmp {X Y : V.C.Ob} (k : V.Below X Y) (u : ℝ) :
      (V.slope X).call u - (V.slope X).put u - ((V.slope Y).call u - (V.slope Y).put u)
        = V.d X - V.d Y := by
    rw [SLaw.parity, SLaw.parity, k.left.slope_mass, k.right.slope_mass,
      k.left.slope_moment, k.right.slope_moment, Coh.r, Coh.r, k.eta]
    ring
  obtain ⟨d₁,d₂⟩ := abs_lt.mp (show |V.d A - V.d B| < _ from d)
  rcases h with h|h
  · exact ⟨by linarith [cmp h t, h.putLE t], (h.putLE _).trans (by linarith)⟩
  · exact ⟨(h.callLE _).trans (by linarith), by linarith [cmp h (-t), h.callLE (-t)]⟩

include L in
lemma bound {f : ℕ → V.C.Ob} {c : ℝ}
    (step : ∀ n, orient inc V.Below (f n) (f (n+1)))
    (d : Tendsto (V.d ∘ f) atTop (𝓝 c)) :
    ∃ A, (∀ n, orient inc V.Below (f n) A) ∧ V.d A = c := by
  have bf (n) : V.Bundle (f n) := by
    cases inc
    · exact Below.toIntegral (step n) |>.right
    · exact Below.toIntegral (step n) |>.left
  have ch (m n : ℕ) (le : m ≤ n) : orient inc V.Below (f m) (f n) := by
    induction le with
    | refl => cases inc <;> exact (bf m).below
    | @step n _ ih =>
      cases inc
      · exact Below.trans (step n) ih
      · exact Below.trans ih (step n)
  have cmp (m n) (le : m ≤ n) : V.Below (f m) (f n) ∨ V.Below (f n) (f m) := by
    cases inc
    · exact .inr (ch _ _ le)
    · exact .inl (ch _ _ le)
  obtain ⟨_,l,p⟩ := L.passLaw.exists_src (bf 0)
  have e (n) : V.η.ob (f n) = l.tgt :=
    Eq.trans ((cmp 0 n n.zero_le).elim (fun h => h.eta.symm) Below.eta)
      (L.passLaw.typed p).2.2.2
  have ui : SLaw.UI (V.slope ∘ f) atTop := by
    refine ⟨⟨l.tgt.rk, .of_forall fun n =>
      ((bf n).slope_mass.trans (congrArg Ob.rk (e n))).le⟩, fun ε hε => ?_⟩
    obtain ⟨m,dm⟩ := Metric.cauchySeq_iff.mp d.cauchySeq _ (half_pos hε)
    obtain ⟨t,ht⟩ := (SLaw.UI.const (V.slope (f m)) (pure m)).tails (half_pos hε)
    obtain ⟨_,u,v⟩ := ht.exists
    exact ⟨t, (eventually_ge_atTop m).mono fun n le =>
      slope_tail (cmp _ _ le) (dm m le_rfl n le) u v⟩
  obtain ⟨F,hF⟩ := Ultrafilter.exists_le (atTop (α := ℕ))
  obtain ⟨s,sl⟩ := (ui.mono hF).ultralimit
  have test_eq n {A} (a : V.Bundle A) (eta : V.η.ob A = l.tgt) :
      orient inc V.Below (f n) A ↔ orient inc (test V) (f n) A = 0 := by
    cases inc
    · exact below_iff_test a (bf n) (eta.trans (e n).symm)
    · exact below_iff_test (bf n) a ((e n).trans eta.symm)
  obtain ⟨A,a,eta,slope,t⟩ := close inc l bf e sl (t := fun _ => 0)
    (tendsto_pi_nhds.mpr fun n => tendsto_const_nhds.congr'
      (((eventually_ge_atTop n).filter_mono hF).mono fun k le =>
        ((test_eq n (bf k) (e k)).mp (ch n k le)).symm))
  refine ⟨A,fun n => (test_eq n a eta).mpr (t n), ?_⟩
  rw [← a.slope_moment, slope]
  exact tendsto_nhds_unique (sl.slMoment.congr fun n => (bf n).slope_moment) (d.mono_left hF)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh

theorem Ultra.formComplete {ι : Type*} [Small.{1} ι] [Sheet.UPTheory]
    {U : Ultrafilter ι} [FreeUl U] {W : ι → Coh} {V : Coh} [V.Core]
    (L : Ultra U W V) [L.BundleLaws] : V.FormComplete where
  inc _ _ := Ultra.bound (L := L) true
  dec _ _ := Ultra.bound (L := L) false

theorem Ultra.formTheory : Ultra.FormTheory := by
  intro ι _ _ U _ W _ V _ L _
  exact L.formComplete
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Shift.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} (v : W.Place) (s t : ℝ)
variable {A B : W.C.Ob} {f g : W.C.Arr} {U V : W.C.Cut}

@[simp] theorem shift_one : v.shift t 1 = v.line t := mul_one _

@[simp] theorem shift_line : v.shift s (v.line t) = v.line (s+t) :=
  (v.add ..).symm

@[simp] theorem bundle_line : W.Bundle (v.line t) := (v.isLine _).bundle

@[simp] theorem eta_line : W.η.ob (v.line t) = 1 := (v.isLine _).eta

@[simp] theorem shift_zero (A) : v.shift 0 A = A := by
  rw [shift, v.zero, one_mul]

theorem shift_add (A) :
    v.shift (s+t) A = v.shift s (v.shift t A) := by
  rw [shift, v.add, mul_assoc]; rfl

@[simp] theorem shift_neg_shift (A) :
    v.shift (-t) (v.shift t A) = A := by
  rw [← shift_add, neg_add_cancel, shift_zero]

@[simp] theorem shift_shift_neg (A) :
    v.shift t (v.shift (-t) A) = A := by
  rw [← shift_add, add_neg_cancel, shift_zero]

theorem shift_injective : Function.Injective (v.shift t) :=
  Function.LeftInverse.injective (v.shift_neg_shift t)

@[simp] theorem shift_inj : v.shift t A = v.shift t B ↔ A = B :=
  (v.shift_injective _).eq_iff

theorem shift_mul (A B : W.C.Ob) :
    v.shift t (A * B) = v.shift t A * B :=
  (mul_assoc ..).symm

@[simp] theorem shiftArr_zero (f) : v.shiftArr 0 f = f := by
  rw [shiftArr, v.zero, id_one, one_mul]

theorem shiftArr_add (f) :
    v.shiftArr (s+t) f = v.shiftArr s (v.shiftArr t f) := by
  rw [shiftArr, v.add, id_mul, mul_assoc]; rfl

@[simp] theorem shiftArr_neg_shift (f) :
    v.shiftArr (-t) (v.shiftArr t f) = f := by
  rw [← shiftArr_add, neg_add_cancel, shiftArr_zero]

@[simp] theorem shiftArr_shift_neg (f) :
    v.shiftArr t (v.shiftArr (-t) f) = f := by
  rw [← shiftArr_add, add_neg_cancel, shiftArr_zero]

theorem shiftArr_injective : Function.Injective (v.shiftArr t) :=
  Function.LeftInverse.injective (v.shiftArr_neg_shift t)

@[simp] theorem shiftArr_inj : v.shiftArr t f = v.shiftArr t g ↔ f = g :=
  (v.shiftArr_injective _).eq_iff

theorem shiftArr_mul (f g : W.C.Arr) :
    v.shiftArr t (f * g) = v.shiftArr t f * g :=
  (mul_assoc ..).symm

@[simp] theorem shiftCut_zero (U) : v.shiftCut 0 U = U := by
  rw [shiftCut, v.zero, full_one, one_mul]

theorem shiftCut_add (U) :
    v.shiftCut (s+t) U = v.shiftCut s (v.shiftCut t U) := by
  rw [shiftCut, v.add, full_mul, mul_assoc]; rfl

@[simp] theorem shiftCut_neg_shift (U) :
    v.shiftCut (-t) (v.shiftCut t U) = U := by
  rw [← shiftCut_add, neg_add_cancel, shiftCut_zero]

@[simp] theorem shiftCut_shift_neg (U) :
    v.shiftCut t (v.shiftCut (-t) U) = U := by
  rw [← shiftCut_add, add_neg_cancel, shiftCut_zero]

theorem shiftCut_injective : Function.Injective (v.shiftCut t) :=
  Function.LeftInverse.injective (v.shiftCut_neg_shift t)

@[simp] theorem shiftCut_inj : v.shiftCut t U = v.shiftCut t V ↔ U = V :=
  (v.shiftCut_injective _).eq_iff

theorem shiftCut_mul (U V : W.C.Cut) :
    v.shiftCut t (U * V) = v.shiftCut t U * V :=
  (mul_assoc ..).symm

@[simp] theorem src_shiftArr (f) : (v.shiftArr t f).src = v.shift t f.src :=
  src_mul ..

@[simp] theorem tgt_shiftArr (f) : (v.shiftArr t f).tgt = v.shift t f.tgt :=
  tgt_mul ..

theorem shiftArr_on (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.On (v.shiftArr t f) (v.shift t A) (v.shift t B)) := by exact on_iff.mpr ⟨Eq.trans (src_shiftArr v t f) (congrArg (fun x => v.shift t x) (on_iff.mp hf).left), Eq.trans (tgt_shiftArr v t f) (congrArg (fun x => v.shift t x) (on_iff.mp hf).right)⟩

theorem shiftCut_full (A : W.C.Ob) :
    v.shiftCut t A.full = (v.shift t A).full :=
  (full_mul ..).symm

theorem shiftCut_le_full (h : U ≤ A.full) :
    v.shiftCut t U ≤ (v.shift t A).full :=
  Cut.mul_le_full le_rfl h

@[simp] theorem bundle_shift :
    W.Bundle (v.shift t A) ↔ W.Bundle A := by
  refine ⟨fun h => ?_, fun h => (v.bundle_line t).mul h⟩
  rw [← v.shift_neg_shift t A]
  exact (v.bundle_line _).mul h

@[simp] theorem shift_zero_ob [W.Strict] : v.shift t 0 = 0 :=
  mul_zero _

@[simp] theorem shiftArr_id (A : W.C.Ob) :
    v.shiftArr t A.id = (v.shift t A).id :=
  (id_mul ..).symm

@[simp] theorem shiftArr_zero_arr (A B : W.C.Ob) :
    v.shiftArr t (A.zero B) = (v.shift t A).zero (v.shift t B) :=
  mul_zero_arr ..

theorem shiftArr_add_arr (e : f.Par g) :
    v.shiftArr t (f + g) = v.shiftArr t f + v.shiftArr t g :=
  mul_add_arr _ e

@[simp] theorem shiftArr_neg (f) :
    v.shiftArr t (-f) = -v.shiftArr t f :=
  mul_neg_arr ..

theorem shiftArr_comp (e : f.tgt = g.src) :
    v.shiftArr t ((Sheet.Arr.comp g f)) = (Sheet.Arr.comp (v.shiftArr t g) (v.shiftArr t f)) :=
  id_mul_comp _ e

theorem shiftCut_mono : Monotone (v.shiftCut t) :=
  fun _ _ h => mul_le_mul_right h _

@[simp] theorem shiftCut_le_shiftCut :
    v.shiftCut t U ≤ v.shiftCut t V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h => v.shiftCut_mono _ h⟩
  simpa only [shiftCut_neg_shift] using v.shiftCut_mono (-t) h

@[simp] theorem shiftCut_bot : v.shiftCut t ⊥ = ⊥ :=
  Cut.mul_bot_cut _

theorem shiftCut_sup (U V : W.C.Cut) :
    v.shiftCut t (U ⊔ V) = v.shiftCut t U ⊔ v.shiftCut t V :=
  Cut.mul_sup_cut ..

theorem shiftCut_inf (U V : W.C.Cut) :
    v.shiftCut t (U ⊓ V) = v.shiftCut t U ⊓ v.shiftCut t V := by
  apply le_antisymm
  · rw [le_inf_iff, shiftCut_le_shiftCut, shiftCut_le_shiftCut]
    exact ⟨inf_le_left, inf_le_right⟩
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift, le_inf_iff,
    ← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  refine ⟨inf_le_left, ?_⟩
  rw [← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  exact inf_le_right

theorem shiftCut_map (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.map U) = (v.shiftArr t f).map (v.shiftCut t U) := by
  rw [← map_inf_src (v.shiftArr ..), src_shiftArr, ← shiftCut_full, ← shiftCut_inf,
    ← map_inf_src f]
  exact (map_id_mul le_rfl inf_le_right).symm

private theorem shiftCut_comap_le (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) ≤ (v.shiftArr t f).comap (v.shiftCut t U) := by
  (focus (rewrite [← map_le_iff_le_comap, ← shiftCut_map, shiftCut_le_shiftCut, map_comap]; rotate_left; exact Eq.mpr (congrArg (fun x => v.shiftCut t (f.comap U) ≤ x.full) (src_shiftArr v t f)) (shiftCut_le_full v t (comap_le_full f U)); try with_reducible rfl))
  exact inf_le_right

theorem shiftCut_comap (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) = (v.shiftArr t f).comap (v.shiftCut t U) := by
  apply le_antisymm (v.shiftCut_comap_le ..)
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift]
  refine le_trans (v.shiftCut_comap_le ..) ?_
  rw [shiftArr_neg_shift, shiftCut_neg_shift]

theorem shiftCut_ker (f : W.C.Arr) :
    v.shiftCut t f.ker = (v.shiftArr t f).ker := by
  rw [← comap_bot, shiftCut_comap, shiftCut_bot, comap_bot]

theorem shiftCut_im (f : W.C.Arr) :
    v.shiftCut t f.im = (v.shiftArr t f).im := by
  rw [im, shiftCut_map, shiftCut_full, ← src_shiftArr]
  rfl

@[simp] theorem mono_shiftArr : (v.shiftArr t f).Mono ↔ f.Mono := by
  rw [Mono, ← shiftCut_ker, ← v.shiftCut_bot t, shiftCut_inj]
  rfl

@[simp] theorem epi_shiftArr : (v.shiftArr t f).Epi ↔ f.Epi := by
  rw [Epi, ← shiftCut_im, tgt_shiftArr, ← shiftCut_full, shiftCut_inj]
  rfl

@[simp] theorem iso_shiftArr : (v.shiftArr t f).Iso ↔ f.Iso :=
  ⟨fun h => ⟨(v.mono_shiftArr t).mp h.mono, (v.epi_shiftArr t).mp h.epi⟩,
    fun h => ⟨(v.mono_shiftArr t).mpr h.mono, (v.epi_shiftArr t).mpr h.epi⟩⟩

@[simp] theorem exact_shiftArr :
    Exact (v.shiftArr t f) (v.shiftArr t g) ↔ Exact f g := by
  constructor <;> rintro ⟨e, h⟩
  · rw [src_shiftArr, tgt_shiftArr, shift_inj] at e
    rw [← shiftCut_im, ← shiftCut_ker, shiftCut_inj] at h
    exact ⟨e, h⟩
  · refine ⟨by exact Eq.trans (Eq.trans (tgt_shiftArr v t f) (congrArg (fun x => v.shift t x) e)) (Eq.symm (src_shiftArr v t g)), ?_⟩
    rw [← shiftCut_im, ← shiftCut_ker, h]

@[simp] theorem shortExact_shiftArr :
    ShortExact (v.shiftArr t f) (v.shiftArr t g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(v.exact_shiftArr t).mp h.toExact, (v.mono_shiftArr t).mp h.mono,
      (v.epi_shiftArr t).mp h.epi⟩,
    fun h => ⟨(v.exact_shiftArr t).mpr h.toExact, (v.mono_shiftArr t).mpr h.mono,
      (v.epi_shiftArr t).mpr h.epi⟩⟩
section
noncomputable section

def shiftMap : W.C.Map W.C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := v.shift t
  arr := v.shiftArr t
  src_arr := v.src_shiftArr t
  tgt_arr := v.tgt_shiftArr t
  arr_id' _ _ := shiftArr_id ..
  arr_add' _ _ e _ _ := v.shiftArr_add_arr t e
  arr_comp' _ _ e _ _ _ := v.shiftArr_comp t e

instance : (v.shiftMap t).Total := ⟨fun _ => trivial⟩

instance : (v.shiftMap t).PP where
  cut := v.shiftCut t
  bot := shiftCut_bot ..
  sup := v.shiftCut_sup t
  full _ _ := shiftCut_full ..
  inf _ _ _ _ _ _ := shiftCut_inf ..
  map _ _ _ _ _ := shiftCut_map ..
  comap _ _ _ _ _ := shiftCut_comap ..
end
end

theorem shiftMap_ob (A) : (v.shiftMap t).ob A = v.shift t A := rfl

theorem shiftMap_arr (f) : (v.shiftMap t).arr f = v.shiftArr t f := rfl

theorem shiftMap_cut (U) : (v.shiftMap t).cut U = v.shiftCut t U := rfl

instance : (v.shiftMap t).IsEquiv where
  le_of _ _ _ _ _ h := (v.shiftCut_le_shiftCut t).mp h
  cut_surj _ _ U h := by
    rw [shiftMap_ob] at h
    refine ⟨v.shiftCut (-t) U, ?_, shiftCut_shift_neg ..⟩
    simpa only [shift_neg_shift] using v.shiftCut_le_full (-t) h
  ess_surj A := by
    have e : (v.shiftMap t).ob (v.shift (-t) A) = A := shift_shift_neg ..
    exact ⟨⟨v.shift (-t) A, A, trivial, A.id, by exact on_iff.mpr ⟨Eq.trans (src_id A) (Eq.symm e), tgt_id A⟩, iso_id _⟩, rfl⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Coh.Roof.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
variable [W.Strict]

@[simp] theorem roof_tgt (A) : (W.roof A).tgt = A := Strict.roof_tgt A

theorem roof_on (A) : (Sheet.Arr.On (W.roof A) ((W.roof A).src) A) := by exact Arr.on_iff.mpr ⟨Eq.refl (W.roof A).src, roof_tgt W A⟩

theorem roof_src (A) : W.Bundle (W.roof A).src := Strict.roof_src A

theorem roof_epi (A) : (W.roof A).Epi := Strict.roof_epi A

theorem roof_id (h : W.Bundle A) : W.roof A = A.id := Strict.roof_id h

theorem rename {i : W.G.Arr} (hf : (Sheet.Arr.On f A B))
    (e : f.Epi) (a : W.Bundle A) (h : i.Iso) (s : i.src = W.η.ob B) :
    ∃ g : W.C.Arr, g.src = B ∧ g.Iso ∧ W.η.arr g = i ∧
      (¬ W.Bundle B → (Sheet.Arr.comp g f) = W.roof g.tgt) := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.rename e a h s

theorem compare (hf : (Sheet.Arr.On f A B)) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → (Sheet.Arr.comp f (W.roof A)) = W.roof B) :
    f = A.id := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.compare i e sq

theorem compare_ob (hf : (Sheet.Arr.On f A B)) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → (Sheet.Arr.comp f (W.roof A)) = W.roof B) :
    A = B := by
  rw [← hf.tgt, W.compare hf i e sq, Ob.tgt_id]

theorem roof_mul (h : ¬ W.Bundle (A * B)) :
    W.roof (A * B) = W.roof A * W.roof B := Strict.roof_mul h

theorem roof_plus (A B) : W.roof ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (W.roof A) (W.roof B)) :=
  Strict.roof_plus A B

theorem roof_tag (A : W.C.Ob) (r : ℝ) :
    (W.roof (A.tag r)).src = (W.roof A).src.tag r ∧
      (Sheet.Arr.comp (W.roof (A.tag r)) ((W.roof A).src.enter r)) = (Sheet.Arr.comp (A.enter r) (W.roof A)) :=
  Strict.roof_tag A r

theorem roof_quot (u : U ≤ A.full) (h : ¬ W.Bundle (A.quot U)) :
    W.roof (A.quot U) = (Sheet.Arr.comp (A.proj U) (W.roof A)) :=
  Strict.roof_quot u h

theorem roof_sub (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    (Sheet.Arr.comp (A.incl U) (W.roof (A.sub U))) = (Sheet.Arr.comp (W.roof A) ((W.roof A).src.incl ((W.roof A).comap U))) :=
  Strict.roof_sub u h

theorem roof_sub_src (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    (W.roof (A.sub U)).src = (W.roof A).src.sub ((W.roof A).comap U) := by
  simpa using congrArg Arr.src (W.roof_sub u h)

theorem roof_detect (s : (W.roof A).src = (W.roof B).src)
    (k : (W.roof A).ker = (W.roof B).ker)
    (e : W.η.arr (W.roof A) = W.η.arr (W.roof B)) : A = B := by
  have i := Arr.iso_outOf (W.roof_epi _) (W.roof_epi _) s.symm k.symm
  have sq := Arr.outOf_comp (W.roof_epi _) s.symm k.le
  apply W.compare_ob (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_outOf (W.roof B) (W.roof A)) (roof_tgt W A), Eq.trans (Arr.tgt_outOf (W.roof B) (W.roof A)) (roof_tgt W B)⟩) i _ (fun _ => sq)
  apply (W.η.epi_arrT (W.roof_epi A)).cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr (W.roof A)) (congrArg (fun x => W.η.5 x) (roof_tgt W A))) (Eq.symm (Eq.trans (W.η.src_arr ((W.roof B).outOf (W.roof A))) (congrArg (fun x => W.η.5 x) (Eq.trans (Arr.src_outOf (W.roof B) (W.roof A)) (roof_tgt W A)))))) (by exact Eq.trans (Eq.trans (W.η.tgt_arr (W.roof A)) (congrArg (fun x => W.η.5 x) (roof_tgt W A))) (Eq.symm (Ob.src_id (W.η.ob A))))
  (focus (rewrite [← W.η.arr_compT, sq, Arr.id_comp, e]; rotate_left; exact Eq.trans (W.η.tgt_arr (W.roof A)) (congrArg (fun x => W.η.5 x) (roof_tgt W A)); exact Eq.trans (roof_tgt W A) (Eq.symm (Eq.trans (Arr.src_outOf (W.roof B) (W.roof A)) (roof_tgt W A))); try with_reducible rfl))

theorem proj_eq_roof (e : W.η.arr ((W.roof A).src.proj (W.roof A).ker) =
    W.η.arr (W.roof A)) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have eq := Ob.ker_proj (W.roof A).ker_le_full
  have iso := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A) (by exact Ob.src_proj (W.roof A).src (W.roof A).ker) eq
  have sq := Arr.outOf_comp (W.roof_epi A) (by exact Ob.src_proj (W.roof A).src (W.roof A).ker) eq.ge
  let B := (W.roof A).src.quot (W.roof A).ker
  have on : (Sheet.Arr.On (((W.roof A).src.proj (W.roof A).ker).outOf (W.roof A)) A B) := by
    unfold B; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_outOf ((W.roof A).src.proj (W.roof A).ker) (W.roof A)) (roof_tgt W A), Eq.trans (Arr.tgt_outOf ((W.roof A).src.proj (W.roof A).ker) (W.roof A)) (Ob.tgt_proj (W.roof A).src (W.roof A).ker)⟩
  rw [W.compare on iso, Arr.id_comp (by exact roof_tgt W A)] at sq
  · exact sq.symm
  · apply (W.η.epi_arrT (W.roof_epi A)).cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr (W.roof A)) (congrArg (fun x => W.η.5 x) (roof_tgt W A))) (Eq.symm (Eq.trans (W.η.src_arr (((W.roof A).src.proj (W.roof A).ker).outOf (W.roof A))) (congrArg (fun x => W.η.5 x) (Eq.trans (Arr.src_outOf ((W.roof A).src.proj (W.roof A).ker) (W.roof A)) (roof_tgt W A)))))) (by exact Eq.trans (Eq.trans (W.η.tgt_arr (W.roof A)) (congrArg (fun x => W.η.5 x) (roof_tgt W A))) (Eq.symm (Ob.src_id (W.η.ob A))))
    (focus (rewrite [← W.η.arr_compT, sq, Arr.id_comp, e]; rotate_left; exact Eq.trans (W.η.tgt_arr (W.roof A)) (congrArg (fun x => W.η.5 x) (roof_tgt W A)); exact Eq.trans (roof_tgt W A) (Eq.symm (Eq.trans (Arr.src_outOf ((W.roof A).src.proj (W.roof A).ker) (W.roof A)) (roof_tgt W A))); try with_reducible rfl))
  · intro n
    have nb := (W.bundle_iso on iso).not.mp n
    (focus (rewrite [sq, show B = (W.roof A).src.quot (W.roof A).ker from rfl,
      W.roof_quot (W.roof A).ker_le_full nb, W.roof_id (W.roof_src A), Arr.comp_id]; rotate_left; exact Ob.src_proj (W.roof A).src (W.roof A).ker; try with_reducible rfl))
namespace Tor
variable {W}

omit [W.Strict] in
theorem eta_arr_zero (h : W.Tor A) (t : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).zero 0 := by
  rw [← h.eta]
  (focus (rewrite [Arr.eq_zero_iff_im]; rotate_left; exact Arr.on_iff.mpr ⟨W.η.src_arr f, Eq.trans (W.η.tgt_arr f) (congrArg (fun x => W.η.5 x) t)⟩; try with_reducible rfl))
  have := (W.η.arr f).im_le_full
  rwa [W.η.tgt_arr, t, h.eta, Ob.full_zero, le_bot_iff] at this

theorem proj_roof (h : W.Tor A) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have i := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A)
    (by exact Ob.src_proj (W.roof A).src (W.roof A).ker) (Ob.ker_proj (W.roof A).ker_le_full)
  have b : W.Tor ((W.roof A).src.quot (W.roof A).ker) :=
    h.of_epi (by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_outOf ((W.roof A).src.proj (W.roof A).ker) (W.roof A)) (roof_tgt W A), Eq.trans (Arr.tgt_outOf ((W.roof A).src.proj (W.roof A).ker) (W.roof A)) (Ob.tgt_proj (W.roof A).src (W.roof A).ker)⟩) i.epi
  apply W.proj_eq_roof
  rw [b.eta_arr_zero (Ob.tgt_proj ..), h.eta_arr_zero (W.roof_tgt A), Ob.src_proj]

theorem quot_roof (h : W.Tor A) :
    (W.roof A).src.quot (W.roof A).ker = A := by
  simpa using congrArg Arr.tgt h.proj_roof
end Tor
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.Tensor.Central.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob Cut
variable {C : Sheet} [C.Tensor] {Z : C.Ob}

theorem Arr.mul_comm_of_central {f : C.Arr}
    (s : f.src.Central) (t : f.tgt.Central) (g : C.Arr) :
    f * g = g * f :=
  commute_of_apart (s _) (t _)

theorem Arr.On.mul_comm {f : C.Arr} {X Y : C.Ob} (hf : (Sheet.Arr.On f X Y))
    (s : X.Central) (t : Y.Central) (g : C.Arr) :
    f * g = g * f :=
  mul_comm_of_central (hf.src.symm ▸ s) (hf.tgt.symm ▸ t) g
namespace Ob.Central

theorem mul_comm (h : Z.Central) (X) : Z * X = X * Z := (h _).eq

theorem id_comm (h : Z.Central) (f) : Z.id * f = f * Z.id :=
  On.mul_comm (by exact on_iff.mpr ⟨src_id Z, tgt_id Z⟩) h h f

theorem swap_mul_left (h : Z.Central) (X Y : C.Ob) :
    (Z * X).swap Y = Z.id * X.swap Y := by
  rw [Ob.swap_mul_left, (h _).swap, ← id_mul]
  (focus (rewrite [id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul Z.id (X.swap Y)) (Eq.trans (congrArg (fun x => x * (X.swap Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_swap X Y)))) (Eq.symm (mul_assoc Z Y X)); try with_reducible rfl))

theorem swap_mul_right (h : Z.Central) (X Y : C.Ob) :
    X.swap (Z * Y) = Z.id * X.swap Y := by
  rw [Ob.swap_mul_right, (h _).symm.swap, ← id_mul, ← h.mul_comm X]
  (focus (rewrite [comp_id]; rotate_left; exact Eq.trans (Eq.trans (src_mul Z.id (X.swap Y)) (Eq.trans (congrArg (fun x => x * (X.swap Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_swap X Y)))) (Eq.symm (mul_assoc Z X Y)); try with_reducible rfl))
variable [C.Rectangle]

theorem cut_comm (h : Z.Central) {U : C.Cut} (u : U ≤ Z.full) (V : C.Cut) :
    U * V = V * U := by
  induction V using Cut.induction_sup with
  | single _ _ v => exact (h _).commute_cut u v
  | sup _ _ ih ih' => rw [mul_sup_cut, sup_mul_cut, ih, ih']

theorem full_comm (h : Z.Central) (V) : Z.full * V = V * Z.full :=
  h.cut_comm le_rfl V
end Ob.Central
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- C03.Coh.Line.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Line
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} {L M A B : W.C.Ob}

@[simp] theorem line_one (W : Coh) [W.Strict] : W.Line 1 :=
  ⟨W.bundle_one, W.η.ob_one⟩
namespace Line

theorem mul [W.Strict] (h : W.Line L) (k : W.Line M) : W.Line (L * M) := by
  refine ⟨h.bundle.mul k.bundle, ?_⟩
  (focus (rewrite [W.η.ob_mul, h.eta, k.eta, one_mul]; rotate_left; exact Map.dom_all W.η L; exact Map.dom_all W.η M; try with_reducible rfl))

theorem r (h : W.Line L) : W.r L = 1 := by
  rw [Coh.r, h.eta, rk_one]

theorem r_pos (h : W.Line L) : 0 < W.r L :=
  h.r.symm ▸ (zero_lt_one : (0 : ℝ) < 1)

theorem r_mul (h : W.Line L) (A) : W.r (L * A) = W.r A := by
  rw [W.r_mul, h.r, one_mul]

theorem d_mul (h : W.Line L) (A) :
    W.d (L * A) = W.d A + W.d L * W.r A := by
  rw [W.d_mul h.bundle, h.r, one_mul]

theorem charge_full_mul (h : W.Line L) {U} (u : U ≤ A.full) :
    W.charge (L.full * U) = W.charge U + W.d L * len (W.η.cut U) := by
  rw [W.charge_full_mul h.bundle u, h.r, one_mul]

theorem bundle_mul (h : W.Line L) : W.Bundle (L * A) ↔ W.Bundle A :=
  ⟨fun b => b.of_mul_right h.r_pos, h.bundle.mul⟩

theorem tor_mul (h : W.Line L) : W.Tor (L * A) ↔ W.Tor A := by
  simp only [Tor, h.r_mul]
variable [W.Strict]

theorem eta_ob (h : W.Line L) (A) :
    W.η.ob (L * A) = W.η.ob A := by
  (focus (rewrite [W.η.ob_mul, h.eta, one_mul]; rotate_left; exact Map.dom_all W.η L; exact Map.dom_all W.η A; try with_reducible rfl))

theorem eta_arr (h : W.Line L) (f : W.C.Arr) :
    W.η.arr (L.id * f) = W.η.arr f := by
  (focus (rewrite [W.η.arr_mul, W.η.arr_idT, h.eta, id_one, one_mul]; rotate_left; exact Map.dom_all W.η L.id.src; exact Map.dom_all W.η L.id.tgt; exact Map.dom_all W.η f.src; exact Map.dom_all W.η f.tgt; try with_reducible rfl))

theorem eta_cut (h : W.Line L) (U : W.C.Cut) :
    W.η.cut (L.full * U) = W.η.cut U := by
  rw [W.η.cut_mul, W.η.cut_fullT, h.eta, full_one, one_mul]

theorem isom (h : W.Line L) {f} (i : W.Isom A B f) :
    W.Isom (L * A) (L * B) f := by
  have p := (W.isom_id h.bundle).mul i
  rwa [h.eta, id_one, one_mul] at p

theorem integral (h : W.Line L) {f} (i : W.Integral A B f) :
    W.Integral (L * A) (L * B) f := by
  have p := (W.integral_id h.bundle).mul i
  rwa [h.eta, id_one, one_mul] at p

theorem lift_mul (h : W.Line L) {f} (i : W.Integral A B f) :
    W.lift (L * A) (L * B) f = L.id * W.lift A B f := by
  have p := (W.integral_id h.bundle).lift_mul i
  rwa [W.lift_id h.bundle, h.eta, id_one, one_mul] at p

theorem below (h : W.Line L) (i : W.Below A B) : W.Below (L * A) (L * B) :=
  h.bundle.below.mul i

theorem incl_mul (h : W.Line L) (i : W.Below A B) :
    W.incl (L * A) (L * B) = L.id * W.incl A B := by
  rw [h.bundle.below.incl_mul i, W.incl_self h.bundle]
end Line

theorem Below.line (h : W.Below A B) : W.Line A ↔ W.Line B :=
  ⟨fun l => ⟨h.right, h.eta.symm.trans l.eta⟩, fun l => ⟨h.left, h.eta.trans l.eta⟩⟩
variable [W.Strict]

theorem apart_of_roof_apart
    (g : (W.η.ob A).Apart (W.η.ob B))
    (k : (W.roof A).src.Apart (W.roof B).src) :
    A.Apart B := by
  unfold Apart
  refine W.compare (swap_on ..) (iso_swap ..) ?_ fun n => ?_
  · (focus (rewrite [W.η.arr_swap, g.swap, W.η.ob_mul]; rotate_left; exact Map.dom_all W.η A; exact Map.dom_all W.η B; exact Map.dom_all W.η A; exact Map.dom_all W.η B; try with_reducible rfl))
  · have n' : ¬ W.Bundle (B*A) := by
      rw [← W.bundle_iso (swap_on A B) (iso_swap ..)]
      exact n
    rw [W.roof_mul n, W.roof_mul n',
      swap_nat_of_tgt (W.roof_tgt _) (W.roof_tgt _),
      k.swap, k.eq, comp_id (src_mul ..)]
namespace Line

theorem central (h : W.Line L) : L.Central := by
  intro X
  apply apart_of_roof_apart
  · rw [h.eta]
    exact one_apart _
  · rw [W.roof_id h.bundle, src_id]
    apply h.bundle.apart (W.roof_src _)
    rw [h.eta]
    exact one_apart _

theorem roof_mul (h : W.Line L) (X) :
    W.roof (L * X) = L.id * W.roof X := by
  by_cases b : W.Bundle (L * X)
  · rw [W.roof_id b, W.roof_id (h.bundle_mul.mp b), id_mul]
  · rw [W.roof_mul b, W.roof_id h.bundle]
end Line
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Twist.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} (v : W.Place) (t : ℝ) {A B : W.C.Ob}

theorem Bundle.shift (a : W.Bundle A) : W.Bundle (v.shift t A) :=
  (v.bundle_shift t).mpr a
namespace Place

@[simp] theorem r_line : W.r (v.line t) = 1 :=
  (v.isLine t).r

@[simp] theorem r_shift (A) : W.r (v.shift t A) = W.r A :=
  (v.isLine t).r_mul _

@[simp] theorem tor_shift : W.Tor (v.shift t A) ↔ W.Tor A :=
  (v.isLine t).tor_mul

theorem d_shift (A) :
    W.d (v.shift t A) = W.d A + v.weight * t * W.r A := by
  rw [Place.shift, (v.isLine t).d_mul, v.d_line]

theorem charge_shiftCut {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) =
      W.charge U + v.weight * t * len (W.η.cut U) := by
  rw [shiftCut, (v.isLine t).charge_full_mul u, v.d_line]
end Place
namespace Tor

theorem shift (a : W.Tor A) : W.Tor (v.shift t A) :=
  (v.tor_shift t).mpr a

theorem d_shift (a : W.Tor A) : W.d (v.shift t A) = W.d A := by
  rw [v.d_shift, a.r_eq, mul_zero, add_zero]

theorem charge_shiftCut (a : W.Tor A) {U} (u : U ≤ A.full) :
    W.charge (v.shiftCut t U) = W.charge U := by
  rw [v.charge_shiftCut t u, a.cut u]
  simp
end Tor
variable [W.Strict] {g : W.G.Arr}

theorem Integral.shift (h : W.Integral A B g) :
    W.Integral (v.shift t A) (v.shift t B) g :=
  (v.isLine t).integral h

theorem Isom.shift (h : W.Isom A B g) :
    W.Isom (v.shift t A) (v.shift t B) g :=
  (v.isLine t).isom h

theorem Below.shift (h : W.Below A B) :
    W.Below (v.shift t A) (v.shift t B) :=
  (v.isLine t).below h
namespace Place

theorem integral_shift :
    W.Integral (v.shift t A) (v.shift t B) g ↔ W.Integral A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem isom_shift :
    W.Isom (v.shift t A) (v.shift t B) g ↔ W.Isom A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem below_shift :
    W.Below (v.shift t A) (v.shift t B) ↔ W.Below A B :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

@[simp] theorem eta_shift (A) :
    W.η.ob (v.shift t A) = W.η.ob A :=
  (v.isLine t).eta_ob _

@[simp] theorem eta_shiftArr (f) :
    W.η.arr (v.shiftArr t f) = W.η.arr f :=
  (v.isLine t).eta_arr _

@[simp] theorem eta_shiftCut (U) :
    W.η.cut (v.shiftCut t U) = W.η.cut U :=
  (v.isLine t).eta_cut _

theorem lift_shift (A B g) :
    W.lift (v.shift t A) (v.shift t B) g = v.shiftArr t (W.lift A B g) := by
  by_cases h : W.Integral A B g
  · exact (v.isLine t).lift_mul h
  rw [lift, dite_eq_right (mt (v.integral_shift t).mp h), lift, dite_eq_right h, shiftArr_zero_arr]

theorem incl_shift (A B) :
    W.incl (v.shift t A) (v.shift t B) = v.shiftArr t (W.incl A B) := by
  rw [Coh.incl, Coh.incl, eta_shift, lift_shift]

theorem roof_shift (A) :
    W.roof (v.shift t A) = v.shiftArr t (W.roof A) :=
  (v.isLine t).roof_mul A

theorem central_line : (v.line t).Central :=
  (v.isLine t).central

theorem shift_eq_right (X) : v.shift t X = X * (v.line t) :=
  (v.central_line t).mul_comm X

theorem mul_shift (X Y : W.C.Ob) :
    v.shift t (X * Y) = X * v.shift t Y := by
  rw [shift_eq_right, shift_eq_right, mul_assoc]

theorem shiftArr_eq_right (X) : v.shiftArr t X = X * (v.line t).id :=
  (v.central_line t).id_comm X

theorem mul_shiftArr (X Y : W.C.Arr) :
    v.shiftArr t (X * Y) = X * v.shiftArr t Y := by
  rw [shiftArr_eq_right, shiftArr_eq_right, mul_assoc]

theorem shiftCut_eq_right (X) : v.shiftCut t X = X * (v.line t).full :=
  (v.central_line t).full_comm X

theorem mul_shiftCut (X Y : W.C.Cut) :
    v.shiftCut t (X * Y) = X * v.shiftCut t Y := by
  rw [shiftCut_eq_right, shiftCut_eq_right, mul_assoc]

theorem shift_comm (w : W.Place) (s) (X) :
    v.shift t (w.shift s X) = w.shift s (v.shift t X) := by
  rw [w.shift_eq_right, shift_mul, w.shift_eq_right]

theorem shift_mul_shift (s) (X Y : W.C.Ob) :
    v.shift t X * v.shift s Y = v.shift (t+s) (X * Y) := by
  rw [← shift_mul, ← mul_shift, ← shift_add]

theorem shiftArr_comm (w : W.Place) (s) (X) :
    v.shiftArr t (w.shiftArr s X) = w.shiftArr s (v.shiftArr t X) := by
  rw [w.shiftArr_eq_right, shiftArr_mul, w.shiftArr_eq_right]

theorem shiftArr_mul_shiftArr (s) (X Y : W.C.Arr) :
    v.shiftArr t X * v.shiftArr s Y = v.shiftArr (t+s) (X * Y) := by
  rw [← shiftArr_mul, ← mul_shiftArr, ← shiftArr_add]

theorem shiftCut_comm (w : W.Place) (s) (X) :
    v.shiftCut t (w.shiftCut s X) = w.shiftCut s (v.shiftCut t X) := by
  rw [w.shiftCut_eq_right, shiftCut_mul, w.shiftCut_eq_right]

theorem shiftCut_mul_shiftCut (s) (X Y : W.C.Cut) :
    v.shiftCut t X * v.shiftCut s Y = v.shiftCut (t+s) (X * Y) := by
  rw [← shiftCut_mul, ← mul_shiftCut, ← shiftCut_add]

theorem swap_shift_left (X Y) :
    (v.shift t X).swap Y = v.shiftArr t (X.swap Y) :=
  (v.central_line t).swap_mul_left ..

theorem swap_shift_right (X Y : W.C.Ob) :
    X.swap (v.shift t Y) = v.shiftArr t (X.swap Y) :=
  (v.central_line t).swap_mul_right ..

theorem apart_shift_left : (v.shift t A).Apart B ↔ A.Apart B := by
  rw [Apart, swap_shift_left, ← shift_mul, ← shiftArr_id, shiftArr_inj]
  rfl

theorem apart_shift_right : A.Apart (v.shift t B) ↔ A.Apart B := by
  rw [apart_comm, apart_shift_left, apart_comm]
end Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.Step.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} [W.Strict] (v : W.Place)
variable (s t h : ℝ) {A B : W.C.Ob}

@[simp] theorem src_step (A) : (v.step s t A).src = v.shift s A := by
  rw [step, shift, src_mul, W.src_incl_bundle, src_id]

@[simp] theorem tgt_step (A) : (v.step s t A).tgt = v.shift t A := by
  rw [step, shift, tgt_mul, W.tgt_incl_bundle, tgt_id]

theorem step_on (A) : (Sheet.Arr.On (v.step s t A) (v.shift s A) (v.shift t A)) := by exact on_iff.mpr ⟨src_step v s t A, tgt_step v s t A⟩

theorem incoming_eq (A) :
    v.incoming h A = v.step (-h) 0 A := by
  rw [step, v.zero]; rfl

theorem outgoing_eq (A) :
    v.outgoing h A = v.step 0 h A := by
  rw [step, v.zero]; rfl

@[simp] theorem src_incoming (A) : (v.incoming h A).src = v.shift (-h) A := by
  rw [incoming_eq]; exact src_step v (-h) 0 A

@[simp] theorem tgt_incoming (A) : (v.incoming h A).tgt = A := by
  rw [incoming_eq]; exact Eq.trans (tgt_step v (-h) 0 A) (shift_zero v A)

theorem incoming_on (A) : (Sheet.Arr.On (v.incoming h A) (v.shift (-h) A) A) := by exact on_iff.mpr ⟨src_incoming v h A, tgt_incoming v h A⟩

@[simp] theorem src_outgoing (A) : (v.outgoing h A).src = A := by
  rw [outgoing_eq]; exact Eq.trans (src_step v 0 h A) (shift_zero v A)

@[simp] theorem tgt_outgoing (A) : (v.outgoing h A).tgt = v.shift h A := by
  rw [outgoing_eq]; exact tgt_step v 0 h A

theorem outgoing_on (A) : (Sheet.Arr.On (v.outgoing h A) A (v.shift h A)) := by exact on_iff.mpr ⟨src_outgoing v h A, tgt_outgoing v h A⟩

@[simp] theorem step_self (A) :
    v.step s s A = (v.shift s A).id := by
  rw [step, W.incl_self (v.bundle_line _), shift, id_mul]

@[simp] theorem incoming_zero (A) :
    v.incoming 0 A = A.id := by rw [incoming_eq, neg_zero, step_self, shift_zero]

@[simp] theorem outgoing_zero (A) :
    v.outgoing 0 A = A.id := by rw [outgoing_eq, step_self, shift_zero]

theorem step_nat {f} (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.step s t B) (v.shiftArr s f)) = (Sheet.Arr.comp (v.shiftArr t f) (v.step s t A)) := by
  (focus (rewrite [step, step, shiftArr, shiftArr, ← comp_mul_comp, ← comp_mul_comp,
    comp_id, id_comp, id_comp, comp_id]; rotate_left; exact (on_iff.mp hf).left; exact tgt_incl_bundle W (v.line s) (v.line t); exact (on_iff.mp hf).right; exact src_incl_bundle W (v.line s) (v.line t); exact Eq.trans (tgt_incl_bundle W (v.line s) (v.line t)) (Eq.symm (src_id (v.line t))); exact Eq.trans (tgt_id A) (Eq.symm (on_iff.mp hf).left); exact Eq.trans (tgt_id (v.line s)) (Eq.symm (src_incl_bundle W (v.line s) (v.line t))); exact Eq.trans (on_iff.mp hf).right (Eq.symm (src_id B)); try with_reducible rfl))

theorem incoming_nat {f} (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.incoming h B) (v.shiftArr (-h) f)) = (Sheet.Arr.comp f (v.incoming h A)) := by
  rw [incoming_eq, incoming_eq, v.step_nat _ _ hf, shiftArr_zero]

theorem outgoing_nat {f} (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.outgoing h B) f) = (Sheet.Arr.comp (v.shiftArr h f) (v.outgoing h A)) := by
  rw [outgoing_eq, outgoing_eq, ← v.step_nat _ _ hf, shiftArr_zero]

theorem shiftArr_step (A) :
    v.shiftArr h (v.step s t A) = v.step (h+s) (h+t) A := by
  rw [step, step, shiftArr_mul, ← v.incl_shift, shift_line, shift_line]

theorem step_mul (A B : W.C.Ob) :
    v.step s t (A * B) = v.step s t A * B.id := by
  rw [step, id_mul, ← mul_assoc]
  rfl

theorem mul_step (A B : W.C.Ob) :
    v.step s t (A * B) = A.id * v.step s t B := by
  rw [step, step, id_mul, ← mul_assoc, ← mul_assoc,
      (W.incl_bundle_on ..).mul_comm (v.central_line s) (v.central_line t) A.id]

theorem step_shift (w : W.Place) (h) (A) :
    v.step s t (w.shift h A) = w.shiftArr h (v.step s t A) :=
  v.mul_step s t _ _

theorem incoming_mul (A B : W.C.Ob) :
    v.incoming h (A * B) = v.incoming h A * B.id := by
  rw [incoming_eq, step_mul, incoming_eq]

theorem mul_incoming (A B : W.C.Ob) :
    v.incoming h (A * B) = A.id * v.incoming h B := by
  rw [incoming_eq, mul_step, incoming_eq]

theorem incoming_shift (w : W.Place) (k) (A) :
    v.incoming h (w.shift k A) = w.shiftArr k (v.incoming h A) :=
  v.mul_incoming h _ _

theorem outgoing_mul (A B : W.C.Ob) :
    v.outgoing h (A * B) = v.outgoing h A * B.id := by
  rw [outgoing_eq, step_mul, outgoing_eq]

theorem mul_outgoing (A B : W.C.Ob) :
    v.outgoing h (A * B) = A.id * v.outgoing h B := by
  rw [outgoing_eq, mul_step, outgoing_eq]

theorem outgoing_shift (w : W.Place) (k) (A) :
    v.outgoing h (w.shift k A) = w.shiftArr k (v.outgoing h A) :=
  v.mul_outgoing h _ _

theorem shiftArr_incoming (A) :
    v.shiftArr s (v.incoming h A) = v.step (s-h) s A := by
  rw [incoming_eq, shiftArr_step, add_zero, sub_eq_add_neg]

theorem shiftArr_outgoing (A) :
    v.shiftArr s (v.outgoing h A) = v.step s (s+h) A := by
  rw [outgoing_eq, shiftArr_step, add_zero]

theorem outgoing_eq_shiftArr (A) :
    v.outgoing h A = v.shiftArr h (v.incoming h A) := by
  rw [outgoing_eq, shiftArr_incoming, sub_self]

theorem step_eq_incoming (A) :
    v.step s t A = v.incoming (t-s) (v.shift t A) := by
  rw [incoming_shift, shiftArr_incoming, sub_sub_cancel]

theorem step_eq_outgoing (A) :
    v.step s t A = v.outgoing (t-s) (v.shift s A) := by
  rw [outgoing_shift, shiftArr_outgoing, add_sub_cancel]

theorem below_line_neg {h} (p : 0 ≤ h) : W.Below (v.line (-h)) 1 := by
  rw [← v.zero]
  exact v.mono (neg_nonpos.mpr p)

theorem below_line_pos {h} (p : 0 ≤ h) : W.Below 1 (v.line h) := by
  rw [← v.zero]
  exact v.mono p

theorem step_one :
    v.step s t 1 = W.incl (v.line s) (v.line t) := by
  rw [step, id_one, mul_one]

theorem incoming_one :
    v.incoming h 1 = W.incl (v.line (-h)) 1 := by
  rw [incoming, id_one, mul_one]

theorem outgoing_one :
    v.outgoing h 1 = W.incl 1 (v.line h) := by
  rw [outgoing, id_one, mul_one]
variable {s t h}

theorem step_comp (p : s ≤ t) {u} (q : t ≤ u) (A) :
    (Sheet.Arr.comp (v.step t u A) (v.step s t A)) = v.step s u A := by
  (focus (rewrite [step, step, step, ← comp_mul_comp, (v.mono q).incl_incl (v.mono p), comp_id]; rotate_left; exact src_id A; exact Eq.trans (tgt_incl_bundle W (v.line s) (v.line t)) (Eq.symm (src_incl_bundle W (v.line t) (v.line u))); exact Eq.trans (tgt_id A) (Eq.symm (src_id A)); try with_reducible rfl))

theorem incoming_add (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.incoming (h+k) A = (Sheet.Arr.comp (v.incoming h A) (v.shiftArr (-h) (v.incoming k A))) := by
  rw [shiftArr_incoming, incoming_eq, incoming_eq,
      step_comp v (sub_le_self _ q) (neg_nonpos.mpr p),
      neg_add, sub_eq_add_neg]

theorem outgoing_add (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.outgoing (h+k) A = (Sheet.Arr.comp (v.shiftArr h (v.outgoing k A)) (v.outgoing h A)) := by
  rw [shiftArr_outgoing, outgoing_eq, outgoing_eq, step_comp v p (le_add_of_nonneg_right q)]

theorem eta_step (p : s ≤ t) (A) :
    W.η.arr (v.step s t A) = (W.η.ob A).id := by
  (focus (rewrite [step, W.η.arr_mul, (v.mono p).eta_incl, W.η.arr_idT,
      eta_line, id_one, one_mul]; rotate_left; exact Map.dom_all W.η (W.incl (v.line s) (v.line t)).src; exact Map.dom_all W.η (W.incl (v.line s) (v.line t)).tgt; exact Map.dom_all W.η A.id.src; exact Map.dom_all W.η A.id.tgt; try with_reducible rfl))

theorem eta_incoming (p : 0 ≤ h) (A) :
    W.η.arr (v.incoming h A) = (W.η.ob A).id := by
  rw [incoming_eq, v.eta_step (neg_nonpos.mpr p)]

theorem eta_outgoing (p : 0 ≤ h) (A) :
    W.η.arr (v.outgoing h A) = (W.η.ob A).id := by
  rw [outgoing_eq, v.eta_step p]

theorem shift_mono (p : s ≤ t) (a : W.Bundle A) :
    W.Below (v.shift s A) (v.shift t A) :=
  (v.mono p).mul a.below

theorem step_eq_incl (p : s ≤ t) (a : W.Bundle A) :
    v.step s t A = W.incl (v.shift s A) (v.shift t A) := by
  rw [shift, shift, (v.mono p).incl_mul a.below, W.incl_self a]
  rfl

theorem below_incoming (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below (v.shift (-h) A) A := by
  simpa only [shift_zero] using v.shift_mono (neg_nonpos.mpr p) a

theorem below_outgoing (p : 0 ≤ h) (a : W.Bundle A) :
    W.Below A (v.shift h A) := by
  simpa only [shift_zero] using v.shift_mono p a

theorem incoming_eq_incl (p : 0 ≤ h) (a : W.Bundle A) :
    v.incoming h A = W.incl (v.shift (-h) A) A := by
  rw [incoming_eq, v.step_eq_incl (neg_nonpos.mpr p) a, shift_zero]

theorem outgoing_eq_incl (p : 0 ≤ h) (a : W.Bundle A) :
    v.outgoing h A = W.incl A (v.shift h A) := by
  rw [outgoing_eq, v.step_eq_incl p a, shift_zero]

theorem mono_step (p : s ≤ t) (a : W.Bundle A) :
    (v.step s t A).Mono := by
  rw [v.step_eq_incl p a]
  exact (v.shift_mono p a).mono_incl

theorem mono_incoming (p : 0 ≤ h) (a : W.Bundle A) :
    (v.incoming h A).Mono := by
  rw [incoming_eq]
  exact v.mono_step (neg_nonpos.mpr p) a

theorem mono_outgoing (p : 0 ≤ h) (a : W.Bundle A) :
    (v.outgoing h A).Mono := by
  rw [outgoing_eq]
  exact v.mono_step p a

theorem line_le_line_iff : W.Below (v.line s) (v.line t) ↔ s ≤ t := by
  refine ⟨fun h => ?_, v.mono⟩
  have e := h.d_le
  rwa [v.d_line, v.d_line, mul_le_mul_iff_right₀ v.pos] at e

theorem step_eq_zero_of_lt (p : t < s) (A) :
    v.step s t A = (v.shift s A).zero (v.shift t A) := by
  rw [step, Coh.incl, Coh.lift, dite_eq_right, zero_mul_arr]
  · rw [shift, shift, src_id, tgt_id]
  exact fun h => p.not_ge (v.line_le_line_iff.mp ⟨h⟩)

theorem incoming_of_neg (p : h < 0) (A) :
    v.incoming h A = (v.shift (-h) A).zero A := by
  rw [incoming_eq, v.step_eq_zero_of_lt (neg_pos.mpr p), shift_zero]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Loc.Killed.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place.Killed
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob Cut
variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr} {U : W.C.Cut}

theorem power_le (A) : v.power h A ≤ A.full := by unfold Place.power; exact le_trans (im_le_full (v.incoming h A)) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (tgt_incoming v h A)) (le_refl A.full))

@[simp] theorem power_zero (A) : v.power 0 A = A.full := by
  rw [Place.power, incoming_zero, im_id]

theorem power_of_neg {h} (p : h < 0) (A) : v.power h A = ⊥ := by
  rw [Place.power, v.incoming_of_neg p, im_zero]

theorem power_mul (A B : W.C.Ob) : v.power h (A * B) = v.power h A * B.full := by
  rw [Place.power, incoming_mul, im_mul, im_id, Place.power]

theorem mul_power (A B : W.C.Ob) : v.power h (A * B) = A.full * v.power h B := by
  rw [Place.power, mul_incoming, im_mul, im_id, Place.power]

theorem power_one_mul (A : W.C.Ob) : v.power h 1 * A.full = v.power h A := by
  rw [← power_mul, one_mul]

theorem power_one_mul_le (U) : v.power h 1 * U ≤ U :=
  calc
    _ ≤ 1 * U := mul_le_mul_left ((v.power_le h 1).trans_eq full_one) _
    _ = _ := one_mul _

theorem map_power_one_mul (u : U ≤ f.src.full) :
    f.map (v.power h 1 * U) = v.power h 1 * f.map U := by
  simpa only [id_one, one_mul] using map_id_mul (v.power_le h 1) u

theorem map_power (s : f.src = A) :
    f.map (v.power h A) = v.power h 1 * f.im := by
  (focus (rewrite [← power_one_mul, map_power_one_mul, map_full]; rotate_left; exact s; exact Eq.mpr (congrArg (fun x => A.full ≤ x.full) s) (le_refl A.full); try with_reducible rfl))

theorem map_power_le (hf : (Sheet.Arr.On f A B)) :
    f.map (v.power h A) ≤ v.power h B := by
  rw [v.map_power _ hf.src, ← v.power_one_mul h B]
  exact mul_le_mul_right (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (on_iff.mp hf).right) (le_refl B.full))) _

theorem map_power_of_epi (hf : (Sheet.Arr.On f A B)) (e : f.Epi) :
    f.map (v.power h A) = v.power h B := by
  rw [v.map_power _ hf.src, e.im, hf.tgt, power_one_mul]

theorem map_incoming_shift (u : U ≤ A.full) :
    (v.incoming h A).map (v.shiftCut (-h) U) = v.power h 1 * U := by
  rw [Place.power, incoming_one, incoming, shiftCut]
  (focus (rewrite [map_mul_id, map_full]; rotate_left; exact src_incl_bundle W (v.line (-h)) 1; exact Eq.mpr (congrArg (fun x => (v.line (-h)).full ≤ x.full) (src_incl_bundle W (v.line (-h)) 1)) (le_refl (v.line (-h)).full); exact u; try with_reducible rfl))

theorem power_add {h} (p : 0 ≤ h) {k} (q : 0 ≤ k) (A) :
    v.power (h+k) A = v.power h 1 * v.power k A := by
  rw [Place.power, v.incoming_add p q, im_comp, ← shiftCut_im]
  exact v.map_incoming_shift _ (v.power_le ..)

theorem power_anti {h k} (p : 0 ≤ h) (e : h ≤ k) (A) :
    v.power k A ≤ v.power h A := by
  rw [← sub_add_cancel k h, v.power_add (sub_nonneg.mpr e) p]
  exact v.power_one_mul_le ..

theorem eta_power {h} (p : 0 ≤ h) (A) :
    W.η.cut (v.power h A) = (W.η.ob A).full := by
  rw [Place.power, W.η.cut_imT, v.eta_incoming p, im_id]

theorem power_shift (w : W.Place) (t) (A) :
    v.power h (w.shift t A) = w.shiftCut t (v.power h A) :=
  v.mul_power h _ _
variable {h}

theorem killed_iff (p : 0 ≤ h) : v.Killed h A ↔ v.power h A = ⊥ :=
  ⟨fun e => e.power, fun e => ⟨p,e⟩⟩

theorem killed_iff_incoming (p : 0 ≤ h) :
    v.Killed h A ↔ v.incoming h A = (v.shift (-h) A).zero A := by
  rw [v.killed_iff p, Place.power, eq_zero_iff_im (v.incoming_on ..)]

theorem killed_iff_outgoing (p : 0 ≤ h) :
    v.Killed h A ↔ v.outgoing h A = A.zero (v.shift h A) := by
  rw [v.killed_iff_incoming p, ← v.shiftArr_inj h,
    ← outgoing_eq_shiftArr, shiftArr_zero_arr, shift_shift_neg]

theorem killed_zero (p : 0 ≤ h) : v.Killed h 0 :=
  ⟨p, le_bot_iff.mp ((v.power_le ..).trans_eq full_zero)⟩

@[simp] theorem killed_zero_iff : v.Killed 0 A ↔ A = 0 := by
  rw [v.killed_iff le_rfl, power_zero]
  exact ⟨StrictZero.eq_zero A, fun e => by rw [e, full_zero]⟩
namespace Killed
variable {v}

theorem incoming (a : v.Killed h A) :
    v.incoming h A = (v.shift (-h) A).zero A :=
  (v.killed_iff_incoming a.nonneg).mp a

theorem outgoing (a : v.Killed h A) :
    v.outgoing h A = A.zero (v.shift h A) :=
  (v.killed_iff_outgoing a.nonneg).mp a

theorem tor (a : v.Killed h A) : W.Tor A := by
  rw [W.tor_iff, ← v.eta_power a.nonneg, a.power, W.η.cut_bot]

theorem isLocal (a : v.Killed h A) : v.Local A := ⟨_, a⟩

theorem of_le (a : v.Killed h A) {k} (e : h ≤ k) : v.Killed k A :=
  ⟨a.nonneg.trans e, le_bot_iff.mp ((v.power_anti a.nonneg e A).trans_eq a.power)⟩

theorem map_power (b : v.Killed h B) (hf : (Sheet.Arr.On f A B)) :
    f.map (v.power h A) = ⊥ :=
  le_bot_iff.mp ((v.map_power_le _ hf).trans_eq b.power)

theorem le_ker (b : v.Killed h B) (hf : (Sheet.Arr.On f A B)) :
    v.power h A ≤ f.ker := by
  (focus (rewrite [← map_eq_bot_iff, b.map_power hf]; rotate_left; exact le_trans (power_le v h A) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (on_iff.mp hf).left) (le_refl A.full)); try with_reducible rfl))

theorem of_mono (b : v.Killed h B) (hf : (Sheet.Arr.On f A B)) (m : f.Mono) : v.Killed h A :=
  ⟨b.nonneg, le_bot_iff.mp ((b.le_ker hf).trans_eq m.ker)⟩

theorem of_epi (a : v.Killed h A) (hf : (Sheet.Arr.On f A B)) (e : f.Epi) : v.Killed h B := by
  refine ⟨a.nonneg, ?_⟩
  rw [← v.map_power_of_epi _ hf e, a.power, map_bot]

theorem sub (a : v.Killed h A) (U) : v.Killed h (A.sub U) :=
  a.of_mono (incl_on ..) (mono_incl ..)

theorem quot (a : v.Killed h A) (U) : v.Killed h (A.quot U) :=
  a.of_epi (Ob.proj_on ..) (Ob.epi_proj ..)

theorem tag (a : v.Killed h A) (r) : v.Killed h (A.tag r) :=
  a.of_epi (enter_on ..) (epi_enter ..)

theorem mul_right (a : v.Killed h A) (B) : v.Killed h (A * B) := by
  refine ⟨a.nonneg, ?_⟩
  rw [power_mul, a.power, bot_mul_cut]

theorem mul_left (a : v.Killed h A) (B) : v.Killed h (B * A) := by
  refine ⟨a.nonneg, ?_⟩
  rw [mul_power, a.power, mul_bot_cut]

theorem shift (a : v.Killed h A) (w : W.Place) (t) :
    v.Killed h (w.shift t A) :=
  a.mul_left _

theorem power_one_mul_eq (a : v.Killed h A) (u : U ≤ A.full) :
    v.power h 1 * U = ⊥ := by
  exact le_bot_iff.mp ((mul_le_mul_right u _).trans_eq
    ((v.power_one_mul h A).trans a.power))
end Killed

theorem power_plus (h) (A B : W.C.Ob) :
    v.power h ((Sheet.HasPlus.plus A B)) = A.box B (v.power h A) (v.power h B) := by
  rw [box, map_power _ _ (src_inl ..), map_power _ _ (src_inr ..),
      ← mul_sup_cut, sup_im_inl_inr, power_one_mul]
  rfl

variable {v} in
theorem Killed.plus (a : v.Killed h A) (b : v.Killed h B) :
    v.Killed h ((Sheet.HasPlus.plus A B)) := by
  refine ⟨a.nonneg, ?_⟩
  rw [power_plus, a.power, b.power, box, map_bot, map_bot, sup_bot_eq]

@[simp] theorem killed_plus :
    v.Killed h ((Sheet.HasPlus.plus A B)) ↔ v.Killed h A ∧ v.Killed h B :=
  ⟨fun a => ⟨a.of_mono (by exact on_iff.mpr ⟨src_inl A B, tgt_inlP A B⟩) (mono_inlP A B), a.of_mono (by exact on_iff.mpr ⟨src_inr A B, tgt_inrP A B⟩) (mono_inrP A B)⟩,
    fun p => p.1.plus p.2⟩

@[simp] theorem killed_shift (w : W.Place) (t) :
    v.Killed h (w.shift t A) ↔ v.Killed h A :=
  ⟨fun a => by simpa only [shift_neg_shift] using a.shift w (-t),
    fun a => a.shift w t⟩

theorem killed_exact (ex : Exact f g)
    (a : v.Killed h f.src) {k} (b : v.Killed k g.tgt) :
    v.Killed (h+k) f.tgt := by
  refine ⟨add_nonneg a.nonneg b.nonneg, ?_⟩
  have le : v.power k f.tgt ≤ f.im := ex.eq.symm ▸ b.le_ker ⟨ex.mid.symm, rfl⟩
  rw [v.power_add a.nonneg b.nonneg]
  apply le_bot_iff.mp
  refine le_trans (mul_le_mul_right le _) ?_
  rw [← v.map_power h (f := f) rfl, a.power, map_bot]

theorem killed_quot_iff (p : 0 ≤ h) (u : U ≤ A.full) :
    v.Killed h (A.quot U) ↔ v.power h A ≤ U := by
  (focus (rewrite [v.killed_iff p, ← v.map_power_of_epi h (A.proj_on U) (A.epi_proj U),
    map_eq_bot_iff, ker_proj u]; rotate_left; exact le_trans (power_le v h A) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Ob.src_proj A U)) (le_refl A.full)); try with_reducible rfl))

theorem killed_sub_iff (p : 0 ≤ h) (u : U ≤ A.full) :
    v.Killed h (A.sub U) ↔ v.power h 1 * U = ⊥ := by
  (focus (rewrite [v.killed_iff p, ← (A.mono_incl U).map_inj, map_bot, map_power,
    im_incl u]; rotate_left; exact src_incl A U; exact le_trans (power_le v h (A.sub U)) (Eq.mpr (congrArg (fun x => (A.sub U).full ≤ x.full) (src_incl A U)) (le_refl (A.sub U).full)); exact wt_bot_le (A.incl U).src.full; try with_reducible rfl))
namespace Local
variable {v}

theorem tor (a : v.Local A) : W.Tor A := a.elim fun _ h => h.tor

theorem of_mono (b : v.Local B) (hf : (Sheet.Arr.On f A B)) (m : f.Mono) :
    v.Local A := b.elim fun _ h => (h.of_mono hf m).isLocal

theorem of_epi (a : v.Local A) (hf : (Sheet.Arr.On f A B)) (e : f.Epi) :
    v.Local B := a.elim fun _ h => (h.of_epi hf e).isLocal

theorem sub (a : v.Local A) (U) : v.Local (A.sub U) :=
  a.of_mono (incl_on ..) (mono_incl ..)

theorem quot (a : v.Local A) (U) : v.Local (A.quot U) :=
  a.of_epi (Ob.proj_on ..) (Ob.epi_proj ..)

theorem tag (a : v.Local A) (r) : v.Local (A.tag r) :=
  a.of_epi (enter_on ..) (epi_enter ..)

theorem mul_right (a : v.Local A) (B) : v.Local (A * B) :=
  a.elim fun _ h => (h.mul_right B).isLocal

theorem mul_left (a : v.Local A) (B) : v.Local (B * A) :=
  a.elim fun _ h => (h.mul_left B).isLocal

theorem shift (a : v.Local A) (w : W.Place) (t) :
    v.Local (w.shift t A) :=
  a.mul_left _

theorem common (a : v.Local A) (b : v.Local B) :
    ∃ h, v.Killed h A ∧ v.Killed h B := by
  obtain ⟨h,a⟩ := a
  obtain ⟨k,b⟩ := b
  exact ⟨_, a.of_le (le_max_left h k), b.of_le (le_max_right ..)⟩

theorem plus (a : v.Local A) (b : v.Local B) : v.Local ((Sheet.HasPlus.plus A B)) := by
  obtain ⟨_, a, b⟩ := a.common b
  exact (a.plus b).isLocal
end Local

@[simp] theorem local_zero : v.Local 0 := (v.killed_zero (le_refl 0)).isLocal

@[simp] theorem local_plus :
    v.Local ((Sheet.HasPlus.plus A B)) ↔ v.Local A ∧ v.Local B :=
  ⟨fun a => ⟨a.of_mono (by exact on_iff.mpr ⟨src_inl A B, tgt_inlP A B⟩) (mono_inlP A B), a.of_mono (by exact on_iff.mpr ⟨src_inr A B, tgt_inrP A B⟩) (mono_inrP A B)⟩,
    fun p => p.1.plus p.2⟩

@[simp] theorem local_shift (w : W.Place) (t) :
    v.Local (w.shift t A) ↔ v.Local A := by
  simp only [Local, killed_shift]

theorem local_exact (ex : Exact f g)
    (a : v.Local f.src) (b : v.Local g.tgt) : v.Local f.tgt := by
  obtain ⟨_, a⟩ := a
  obtain ⟨_, b⟩ := b
  exact (v.killed_exact ex a b).isLocal

theorem local_shortExact (ex : ShortExact f g) :
    v.Local f.tgt ↔ v.Local f.src ∧ v.Local g.tgt :=
  ⟨fun h => ⟨h.of_mono (by exact on_iff.mpr ⟨Eq.refl f.src, Eq.refl f.tgt⟩) ex.mono, h.of_epi ⟨ex.mid.symm,rfl⟩ ex.epi⟩,
    fun p => v.local_exact ex.toExact p.1 p.2⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Coh.Force.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob
variable (W : Coh) [W.Strict] {A B : W.C.Ob} {p : W.C.Arr} {U : W.C.Cut}

set_option maxHeartbeats 600000 in
theorem force_proj (hp : (Sheet.Arr.On p A B)) (e : p.Epi) (k : p.ker = U)
    (g : W.η.arr p = (W.η.ob A).proj (W.η.cut U))
    (r : ¬ W.Bundle B → W.roof B = (Sheet.Arr.comp p (W.roof A))) :
    p = A.proj U := by
  have u : U ≤ A.full := by rw [← k]; exact le_trans (ker_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (on_iff.mp hp).left) (le_refl A.full))
  have k' : (A.proj U).ker = p.ker := (Ob.ker_proj u).trans k.symm
  have q : (Sheet.Arr.On ((A.proj U).outOf p) B (A.quot U)) := by exact on_iff.mpr ⟨Eq.trans (src_outOf (A.proj U) p) (on_iff.mp hp).right, Eq.trans (tgt_outOf (A.proj U) p) (Ob.tgt_proj A U)⟩
  have iso := iso_outOf (Ob.epi_proj ..) e (by exact Eq.trans (Ob.src_proj A U) (Eq.symm (on_iff.mp hp).left)) k'
  have sq := outOf_comp e (by exact Eq.trans (Ob.src_proj A U) (Eq.symm (on_iff.mp hp).left)) k'.ge
  rw [W.compare q iso, id_comp hp.tgt] at sq
  · exact sq
  · apply (W.η.epi_arrT e).cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr p) (congrArg (fun x => W.η.5 x) (on_iff.mp hp).right)) (Eq.symm (Eq.trans (W.η.src_arr ((A.proj U).outOf p)) (congrArg (fun x => W.η.5 x) (Eq.trans (src_outOf (A.proj U) p) (on_iff.mp hp).right))))) (by exact Eq.trans (Eq.trans (W.η.tgt_arr p) (congrArg (fun x => W.η.5 x) (on_iff.mp hp).right)) (Eq.symm (src_id (W.η.ob B))))
    (focus (rewrite [← W.η.arr_compT, sq, W.η.arr_projT, id_comp, g]; rotate_left; exact Eq.trans (W.η.tgt_arr p) (congrArg (fun x => W.η.5 x) (on_iff.mp hp).right); exact u; exact Eq.trans (on_iff.mp hp).right (Eq.symm (Eq.trans (src_outOf (A.proj U) p) (on_iff.mp hp).right)); try with_reducible rfl))
  · intro h
    rw [r h, ← comp_assoc, sq, W.roof_quot u ((W.bundle_iso q iso).not.mp h)]

theorem force_proj_tor (hp : (Sheet.Arr.On p A B)) (e : p.Epi) (k : p.ker = U)
    (t : W.Tor B)
    (r : ¬ W.Bundle B → W.roof B = (Sheet.Arr.comp p (W.roof A))) :
    p = A.proj U := by
  apply W.force_proj hp e k _ r
  rw [← k, W.η.cut_kerT, t.eta_arr_zero hp.tgt, hp.src, ker_zero, Ob.proj_full]

theorem compare_tgt (hp : (Sheet.Arr.On p A B)) (i : p.Iso)
    (e : W.η.arr p = (W.η.ob B).id)
    (sq : ¬ W.Bundle A → (Sheet.Arr.comp p (W.roof A)) = W.roof B) :
    p = B.id := by
  have a : W.η.ob A = W.η.ob B := by
    simpa only [W.η.src_arr, hp.src, src_id] using congrArg Arr.src e
  have t := W.compare hp i (by rwa [a]) sq
  rw [← hp.tgt, t, tgt_id]

theorem force_incl (hp : (Sheet.Arr.On p A B)) (m : p.Mono) (k : p.im = U)
    (g : W.η.arr p = (W.η.ob B).incl (W.η.cut U))
    (r : ¬ W.Bundle A →
      (Sheet.Arr.comp p (W.roof A)) = (Sheet.Arr.comp (W.roof B) ((W.roof B).src.incl ((W.roof B).comap U)))) :
    p = B.incl U := by
  have u : U ≤ B.full := by rw [← k]; exact le_trans (im_le_full p) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (on_iff.mp hp).right) (le_refl B.full))
  have k' : p.im = (B.incl U).im := k.trans (im_incl u).symm
  have q : (Sheet.Arr.On ((B.incl U).into p) (B.sub U) A) := by exact on_iff.mpr ⟨Eq.trans (src_into (B.incl U) p) (src_incl B U), Eq.trans (tgt_into (B.incl U) p) (on_iff.mp hp).left⟩
  have iso := iso_into (mono_incl ..) m (by exact Eq.trans (tgt_incl B U) (Eq.symm (on_iff.mp hp).right)) k'.symm
  have sq := comp_into m (by exact Eq.trans (tgt_incl B U) (Eq.symm (on_iff.mp hp).right)) k'.ge
  rw [W.compare_tgt q iso, comp_id hp.src] at sq
  · exact sq
  · apply (W.η.mono_arrT m).cancel (by exact Eq.trans (Eq.trans (W.η.tgt_arr ((B.incl U).into p)) (congrArg (fun x => W.η.5 x) (Eq.trans (tgt_into (B.incl U) p) (on_iff.mp hp).left))) (Eq.symm (Eq.trans (W.η.src_arr p) (congrArg (fun x => W.η.5 x) (on_iff.mp hp).left)))) (by exact Eq.trans (tgt_id (W.η.ob A)) (Eq.symm (Eq.trans (W.η.src_arr p) (congrArg (fun x => W.η.5 x) (on_iff.mp hp).left))))
    (focus (rewrite [← W.η.arr_compT, sq, W.η.arr_inclT, comp_id, g]; rotate_left; exact Eq.trans (W.η.src_arr p) (congrArg (fun x => W.η.5 x) (on_iff.mp hp).left); exact u; exact Eq.trans (Eq.trans (tgt_into (B.incl U) p) (on_iff.mp hp).left) (Eq.symm (on_iff.mp hp).left); try with_reducible rfl))
  · intro h
    apply m.cancel (by exact Eq.trans (Eq.trans (tgt_comp ((B.incl U).into p) (W.roof (B.sub U))) (Eq.trans (tgt_into (B.incl U) p) (on_iff.mp hp).left)) (Eq.symm (on_iff.mp hp).left)) (by exact Eq.trans (roof_tgt W A) (Eq.symm (on_iff.mp hp).left))
    rw [← comp_assoc, sq, W.roof_sub u h, r ((W.bundle_iso q iso).not.mp h)]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
