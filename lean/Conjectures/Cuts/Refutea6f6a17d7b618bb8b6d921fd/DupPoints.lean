import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.LimitSpace
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows3
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.GridLength

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- HW.G.DupPoints -/
noncomputable section FromHWGDupPoints

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T U : F} {W : Web F}

structure Raw (W : Web F) (A : F) where
  tape : F
  val : W ((Frame.box _ A tape))
  mobile : Mobile val

instance : Setoid (Raw W A) where
  r a b := ∃ T, ∃ p : Pad a.tape T, ∃ q : Pad b.tape T, p.run a.val = q.run b.val
  iseqv := {
    refl a := ⟨_, Pad.iso (F.id _), Pad.iso (F.id _), rfl⟩
    symm := by rintro a b ⟨T, p, q, e⟩; exact ⟨_, q, p, e.symm⟩
    trans := by
      rintro a b c ⟨S, p, q, e⟩ ⟨T, r, s, d⟩
      refine ⟨_, p.trans (Pad.left S T), s.trans (Pad.right S T), ?_⟩
      rw [Pad.run_trans, Pad.run_trans, e, ← d, ← Pad.run_trans, ← Pad.run_trans]
      exact b.mobile ..
  }

def Point (W : Web F) (A : F) := Quotient (inferInstance : Setoid (Raw W A))

variable {x y : W ((Frame.box _ A T))} {a b : Point W A}

def put (x : W ((Frame.box _ A T))) (h : Mobile x) : Point W A :=
  Quotient.mk' ⟨_, x, h⟩

structure Rep (x : W ((Frame.box _ A T))) (a : Point W A) : Prop where
  mobile : Mobile x
  val : put x mobile = a

lemma rep_put (x : W ((Frame.box _ A T))) (h : Mobile x) : Rep x (put x h) := ⟨h, rfl⟩

lemma irreducible_rep (hx : Rep x a) (hy : Rep y a) : x = y := by
  obtain ⟨U, p, q, e⟩ := Quotient.exact (hx.val.trans hy.val.symm)
  exact (p.after A).inj (e.trans (hy.mobile q p))

namespace Rep

lemma eq_iff (hx : Rep x a) (hy : Rep y b) : a = b ↔ x = y :=
  ⟨by rintro rfl; exact irreducible_rep hx hy,
    by rintro rfl; exact hx.val.symm.trans hy.val⟩

lemma eq (hx : Rep x a) (hy : Rep y b) (e : x = y) : a = b :=
  (hx.eq_iff hy).mpr e

lemma pad (hx : Rep x a) (p : Pad T U) : Rep (p.run x) a := by
  refine ⟨Mobile.pad hx.mobile p, Eq.trans ?_ hx.val⟩
  apply Quotient.sound
  refine ⟨U, Pad.iso (F.id U), p, ?_⟩
  change (Pad.iso (F.id U)).run (p.run x) = p.run x
  rw [Pad.run_iso, Frame.par_id, W.act_id]

lemma iso (hx : Rep x a) (g : F.Gate T U) :
    Rep (W.act (F.par (F.id A) g) x) a := by
  simpa only [Pad.run_iso] using hx.pad (Pad.iso g)

end Rep

lemma one (a : Point W A) : ∃ (T : F) (x : W ((Frame.box _ A T))), Rep x a :=
  Quotient.inductionOn a (fun x => ⟨_, x.val, rep_put _ x.mobile⟩)

def view (a : Point W A) (T : F) : W ((Frame.box _ A T)) := by
  classical
  exact if h : ∃ x : W ((Frame.box _ A T)), Rep x a then h.choose else 0

lemma Rep.view (hx : Rep x a) : Rep (Dup.view a T) a := by
  have h : ∃ z : W (F.box A T), Rep z a := ⟨x, hx⟩
  rw [Dup.view, dite_eq_left h]
  exact h.choose_spec

lemma ev (a : Point W A) : ∀ᶠ T in atTop, Rep (view a T) a := by
  obtain ⟨T, x, h⟩ := one a
  filter_upwards [eventually_ge_atTop T] with U hU
  obtain ⟨p⟩ := hU
  exact (h.pad p).view

lemma ev_all {ι : Type*} [Finite ι] (a : ι → Point W A) :
    ∀ᶠ T in atTop, ∀ i, Rep (view (a i) T) (a i) :=
  eventually_all.mpr fun _ => ev _

lemma many {ι : Type*} [Finite ι] (a : ι → Point W A) :
    ∃ (T : F) (x : ι → W ((Frame.box _ A T))), ∀ i, Rep (x i) (a i) :=
  (ev_all a).exists.imp fun _ h => ⟨_, h⟩

lemma two (a b : Point W A) :
    ∃ (T : F) (x y : W ((Frame.box _ A T))),
      Rep x a ∧ Rep y b := by
  obtain ⟨T, h⟩ := ((ev a).and (ev b)).exists
  exact ⟨_, _, _, h⟩

lemma three (a b c : Point W A) :
    ∃ (T : F) (x y z : W ((Frame.box _ A T))),
      Rep x a ∧ Rep y b ∧ Rep z c := by
  obtain ⟨T, h⟩ := ((ev a).and ((ev b).and (ev c))).exists
  exact ⟨_, _, _, _, h⟩

lemma four (a b c d : Point W A) :
    ∃ (T : F) (x y z w : W ((Frame.box _ A T))),
      Rep x a ∧ Rep y b ∧ Rep z c ∧ Rep w d := by
  obtain ⟨T, h⟩ := ((ev a).and ((ev b).and ((ev c).and (ev d)))).exists
  exact ⟨_, _, _, _, _, h⟩

lemma ev_seq [Rich F] (a : ℕ → Point W A) :
    ∀ᶠ T in atTop, ∀ n, Rep (view (a n) T) (a n) := by
  choose S h using fun n => eventually_atTop.1 (ev (a n))
  obtain ⟨U, g⟩ := Rich.bound S
  filter_upwards [eventually_ge_atTop U] with T hT n
  exact h n T ((g n).trans hT)

lemma Rep.run (hx : Rep x a) (p : Pad T U) : p.run x = Dup.view a U :=
  irreducible_rep (hx.pad p) (hx.pad p).view

instance : Nonempty (Point W A) := ⟨put ((Web.ten _ (W.o A) (W.o A))) (pure_mobile _)⟩

def read (f : ∀ T, W ((Frame.box _ A T))) : Point W A :=
  Classical.epsilon fun a => ∀ᶠ T in atTop, Rep (f T) a

lemma rep_read {f : ∀ T, W ((Frame.box _ A T))}
    (h : ∀ U (p : Pad T U), p.run x = f U) :
    Rep x (read f) := by
  have m : Mobile x := fun {U} p q => (h U p).trans (h U q).symm
  have e : ∀ᶠ U in atTop, Rep (f U) (put x m) := by
    filter_upwards [eventually_ge_atTop T] with U hU
    obtain ⟨p⟩ := hU
    exact h U p ▸ (rep_put x m).pad p
  have r : ∀ᶠ U in atTop, Rep (f U) (read f) :=
    Classical.epsilon_spec (show ∃ a, ∀ᶠ U in atTop, Rep (f U) a from ⟨_, e⟩)
  obtain ⟨U, g, k⟩ := (e.and r).exists
  exact ⟨m, g.eq k rfl⟩

def finalVal {α : Type*} [Nonempty α] (f : F → α) : α :=
  Classical.epsilon fun r => ∀ᶠ T in atTop, f T = r

lemma final_eq {α : Type*} [Nonempty α] (T : F) {f : F → α} {r : α}
    (h : ∀ U (_ : Pad T U), r = f U) :
    finalVal f = r := by
  have e : ∀ᶠ U in atTop, f U = r := by
    filter_upwards [eventually_ge_atTop T] with U hU
    obtain ⟨p⟩ := hU
    exact (h U p).symm
  have g : ∀ᶠ U in atTop, f U = finalVal f :=
    Classical.epsilon_spec (show ∃ s, ∀ᶠ U in atTop, f U = s from ⟨_, e⟩)
  obtain ⟨U, d, t⟩ := (e.and g).exists
  exact t.symm.trans d

instance : Zero (Point W A) := ⟨read (fun _ => 0)⟩

lemma rep_zero : Rep (0 : W ((Frame.box _ A T))) 0 :=
  rep_read fun _ p => (p.after A).flow_zero

instance : Dist (Point W A) := ⟨fun a b => finalVal fun T => dist (view a T) (view b T)⟩

lemma Rep.dist (hx : Rep x a) (hy : Rep y b) : dist a b = dist x y := by
  refine final_eq T fun U p => ?_
  rw [← hx.run p, ← hy.run p]
  exact ((p.after A).dist_flow x y).symm

instance : MetricSpace (Point W A) where
  dist_self a := by
    obtain ⟨_, x, h⟩ := one a
    rw [h.dist h, dist_self]
  dist_comm a b := by
    obtain ⟨_, x, y, h, k⟩ := two a b
    rw [h.dist k, k.dist h, dist_comm]
  dist_triangle a b c := by
    obtain ⟨_, x, y, z, h, k, l⟩ := three a b c
    rw [h.dist l, h.dist k, k.dist l]
    exact dist_triangle ..
  eq_of_dist_eq_zero := by
    intro a b
    obtain ⟨_, x, y, h, k⟩ := two a b
    rw [h.dist k, h.eq_iff k, dist_eq_zero]
    exact id

lemma Rep.size (hx : Rep x a) : size a = size x :=
  hx.dist rep_zero

lemma Rep.pair (hx : Rep x a) (hy : Rep y b) : pair a b = pair x y := by
  rw [AR.pair, AR.pair, hx.size, hy.size, hx.dist hy]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGDupPoints

/- HW.G.DupWeb -/
noncomputable section FromHWGDupWeb

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A B S T U : F} {W : Web F}

namespace Aux

def gate (g : (Frame.Gate _ A B)) (a : Point W A) : Point W B :=
  read fun T => (Web.act _ (((Frame.par _ g (F.id T)))) (view a T))

def tensor : Point W A → Point W B → Point W ((Frame.box _ A B)) :=
  Quotient.lift₂ (fun x y => put (weave x.val y.val) (Mobile.weave x.mobile y.mobile)) (by
    rintro x y z w ⟨S, p, q, h⟩ ⟨T, r, s, k⟩
    apply Quotient.sound
    refine ⟨(Frame.box _ S T), p.par r, q.par s, ?_⟩
    dsimp
    rw [Pad.run_weave, Pad.run_weave, h, k])

end Aux
open Aux

variable {a : Point W A} {b : Point W B} {x : W ((Frame.box _ A S))} {y : W ((Frame.box _ B T))}

lemma Rep.gate (hx : Rep x a) (g : (Frame.Gate _ A B)) :
    Rep ((Web.act _ (((Frame.par _ g (F.id S)))) x)) (gate g a) :=
  rep_read fun U p => by rw [Pad.run_act, hx.run p]

lemma Rep.tensor (hx : Rep x a) (hy : Rep y b) :
    Rep (weave x y) (tensor a b) := by
  rw [← hx.val, ← hy.val]
  exact rep_put _ (Mobile.weave hx.mobile hy.mobile)

-- These identities act on representatives. The second component of each
-- gate records the order of the tapes, independently of the visible registers.
private lemma weave_par {C D : F} (g : F.Gate A C) (h : F.Gate B D)
    (x : W (F.box A S)) (y : W (F.box B T)) :
    W.act (F.par (F.par g h) (F.id (F.box S T))) (weave x y) =
      weave (W.act (F.par g (F.id S)) x) (W.act (F.par h (F.id T)) y) := by
  unfold weave
  rw [← W.act_par (F.par g (F.id S)) (F.par h (F.id T)) x y]
  simp only [← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

private lemma weave_swap (x : W (F.box A S)) (y : W (F.box B T)) :
    W.act (F.par (F.swap A B) (F.id (F.box S T))) (weave x y) =
      W.act (F.par (F.id (F.box B A)) (F.swap T S)) (weave y x) := by
  unfold weave
  rw [← W.act_swap x y]
  simp only [← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

private lemma weave_assoc {C : F} (x : W (F.box A S)) (y : W (F.box B T))
    (z : W (F.box C U)) :
    W.act (F.par (F.id (F.box A (F.box B C))) (F.assoc S T U))
      (W.act (F.par (F.assoc A B C) (F.id (F.box (F.box S T) U))) (weave (weave x y) z)) =
        weave x (weave y z) := by
  unfold weave
  rw [Route.ten_act_left, Route.ten_act_right, ← W.act_assoc x y z]
  simp only [← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

private lemma weave_unitor (x : W (F.box A S)) :
    W.act (F.par (F.id A) (F.unitor S))
      (W.act (F.par (F.unitor A) (F.id (F.box S F.unit)))
        (weave x (0 : W (F.box F.unit F.unit)))) = x := by
  simp only [weave, ← Web.act_seq]
  refine Route.changeGate
    (F.seq (F.par (F.id (F.box A S)) (F.unitor F.unit)) (F.unitor (F.box A S))) ?_ ?_
  · apply F.faithful
    simp [Frame.forall_pack]
  · rw [W.act_seq, W.act_par, W.act_id, W.act_zero, W.act_unitor]

abbrev web (W : Web F) : Web F where
  Pt := Point W
  act := gate
  ten := tensor
  act_id {A} a := by
    obtain ⟨S, x, hx⟩ := one a
    exact (hx.gate (F.id A)).eq hx (by rw [Frame.par_id A S, W.act_id x])
  act_seq g h a := by
    obtain ⟨S, x, hx⟩ := one a
    refine (hx.gate (F.seq g h)).eq ((hx.gate g).gate h) ?_
    rw [← W.act_seq (F.par g (F.id S)) (F.par h (F.id S)) x, ← Frame.par_seq, Frame.id_seq]
  act_par g h a b := by
    obtain ⟨S, x, hx⟩ := one a
    obtain ⟨T, y, hy⟩ := one b
    exact ((hx.tensor hy).gate (F.par g h)).eq ((hx.gate g).tensor (hy.gate h))
      (weave_par g h x y)
  act_swap {A B} a b := by
    obtain ⟨S, x, hx⟩ := one a
    obtain ⟨T, y, hy⟩ := one b
    exact ((hx.tensor hy).gate (F.swap A B)).eq ((hy.tensor hx).iso (F.swap T S))
      (weave_swap x y)
  act_assoc {A B C} a b c := by
    obtain ⟨S, x, hx⟩ := one a
    obtain ⟨T, y, hy⟩ := one b
    obtain ⟨U, z, hz⟩ := one c
    exact ((((hx.tensor hy).tensor hz).gate (F.assoc A B C)).iso (F.assoc S T U)).eq
      (hx.tensor (hy.tensor hz)) (weave_assoc x y z)
  act_unitor {A} a := by
    obtain ⟨S, x, hx⟩ := one a
    have hz := rep_zero (W := W) (A := F.unit) (T := F.unit)
    exact (((hx.tensor hz).gate (F.unitor A)).iso (F.unitor S)).eq hx (weave_unitor x)
  act_zero g := ((rep_zero (W := W) (T := F.unit)).gate g).eq rep_zero
    (W.act_zero (F.par g (F.id F.unit)))
  dist_act g a b := by
    obtain ⟨_, x, y, hx, hy⟩ := two a b
    rw [(hx.gate g).dist (hy.gate g), hx.dist hy, dist_act]
  ten_zero A B :=
    ((rep_zero (T := A)).tensor (rep_zero (T := B))).eq rep_zero (by simp [weave])
  dist_ten_r a b c := by
    obtain ⟨_, x, y, hx, hy⟩ := two a b
    obtain ⟨_, z, hz⟩ := one c
    rw [(hx.tensor hz).dist (hy.tensor hz), hx.dist hy]
    simp [weave]

section
variable {a : web W A} {b : web W B}

lemma Rep.act (hx : Rep x a) (g : (Frame.Gate _ A B)) :
    Rep ((Web.act _ (((Frame.par _ g (F.id S)))) x)) ((Web.act _ g a)) := hx.gate g

lemma Rep.ten (hx : Rep x a) (hy : Rep y b) :
    Rep (weave x y) ((Web.ten _ a b)) := hx.tensor hy

lemma Rep.center (hx : Rep x a) : Center a ↔ Center x := by
  unfold Center
  rw [(hx.ten hx).size, hx.size]
  simp [weave]
end

def feed (x : W A) : web W A :=
  read fun T => (Web.ten _ x (W.o T))

lemma rep_feed (x : W A) (T : F) : Rep ((Web.ten _ x (W.o T))) (feed x) :=
  rep_read fun U p => by simp [o]

abbrev inject (W : Web F) : Emb W (web W) where
  map := feed
  zero A := (rep_feed (0 : W A) A).eq rep_zero (W.ten_zero A A)
  dist {A} x y := ((rep_feed x A).dist (rep_feed y A)).trans (W.dist_ten_r x y (W.o A))
  ten {A B} x y := (rep_feed (W.ten x y) (F.box A B)).eq ((rep_feed x A).ten (rep_feed y B))
    (by simp only [weave, Web.act_shuffle, o, Web.ten_zero])
  act {A B} g x := (rep_feed (W.act g x) A).eq ((rep_feed x A).act g)
    (by rw [W.act_par, W.act_id])

lemma rep_inject (x : W A) (T : F) : Rep (W.ten x (W.o T)) ((inject W) x) :=
  rep_feed x T

lemma Rep.ten_front {b : web W B} (hy : Rep y b) (x : W A) :
    Rep (W.act (F.inv (F.assoc A B T)) (W.ten x y)) ((web W).ten ((inject W) x) b) := by
  let g := F.seq (F.swap F.unit T) (F.unitor T)
  have hg : F.seq (F.shuffle A F.unit B T) (F.par (F.id (F.box A B)) g) =
      F.seq (F.par (F.unitor A) (F.id (F.box B T))) (F.inv (F.assoc A B T)) := by
    apply F.faithful
    simp [g, Frame.forall_pack]
  have h := ((rep_inject x F.unit).ten hy).iso g
  rw [weave, ← W.act_seq, hg, W.act_seq, W.act_par, W.act_unitor, W.act_id] at h
  exact h

lemma Rep.ten_O {b : web W B} (hy : Rep y b) (A : F) :
    Rep (W.act (F.inv (F.assoc A B T)) (W.ten 0 y)) ((web W).ten 0 b) := by
  rw [← (inject W).zero A]
  exact hy.ten_front (0 : W A)

lemma Rep.realize {a : web W A} (hx : Rep x a) :
    (inject W) x = (web W).ten a (0 : web W S) := by
  rw [← (web W).act_swap (0 : web W S) a]
  refine (rep_inject x S).eq ((hx.ten_O S).act (F.swap S A)) ?_
  have h := (mobile_iff x).mp hx.mobile
  rw [Pad.run_left, Pad.run_right] at h
  apply (W.act_isometry (F.assoc A S S)).injective
  refine h.trans ?_
  rw [← W.act_swap x (0 : W S)]
  simp only [← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

class Idempotent (W : Web F) : Prop where
  pure {A T : F} (x : W ((Frame.box _ A T))) (h : Mobile x) : ∃ y : W A, x = (Web.ten _ y 0)

lemma pad_emb {W' : Web F} (e : Emb W W') (x : W ((Frame.box _ A T))) (p : Pad T U) :
    p.run (e x) = e (p.run x) := by simp [Pad.run, Pad.flow, e.act, e.ten]

lemma mobile_emb {W' : Web F} (e : Emb W W') (x : W ((Frame.box _ A T))) :
    Mobile (e x) ↔ Mobile x := by simp [Mobile, pad_emb]

private lemma cancel_tape (T : F) {x y : W A}
    (h : W.ten x (0 : W T) = W.ten y (0 : W T)) : x = y :=
  (isometry_ten_r (A := A) (0 : W T)).injective h

instance : Idempotent (web W) where
  pure := by
    intro A T b h
    obtain ⟨U, x, hx⟩ := one b
    have m : Mobile ((Web.act _ (F.assoc A T U) x)) := by
      rw [← mobile_emb (inject W), (inject W).act, hx.realize, ← Pad.run_left]
      exact Mobile.pad h _
    let a : web W A := put _ m
    have e := (rep_put _ m).realize
    rw [(inject W).act, hx.realize] at e
    refine ⟨a, ?_⟩
    apply cancel_tape (W := web W) U
    apply ((web W).act_isometry (F.assoc A T U)).injective
    rw [Web.act_assoc, Web.ten_zero]
    exact e

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGDupWeb

/- HW.G.DupCat -/
noncomputable section FromHWGDupCat

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL

instance [Curved W] : Curved (web W) where
  ambient A := by
    let U := Ultrafilter.of (atTop ×ˢ atTop : Filter (F × ℕ))
    haveI : Free U := ⟨⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩⟩
    have g : Tendsto (Prod.fst : F × ℕ → F) U atTop := tendsto_fst.mono_left (Ultrafilter.of_le _)
    choose X c f h using fun i : F × ℕ => Curved.ambient (W := W) ((Frame.box _ A i.1))
    let o := fun i => f i 0
    let l (a : web W A) := fun i => f i (view a i.1)
    refine ⟨UL U o, inferInstance, fun a => point U o (l a), Isometry.of_dist_eq ?_⟩
    have lim (a : web W A) : Lim (l a) (point U o (l a)) := by
      apply Near.lim_point
      refine ⟨size a, ?_⟩
      filter_upwards [g.eventually (ev a)] with i hi
      unfold l o
      rw [(h i).dist_eq, hi.size]; exact le_rfl
    intro a b
    refine tendsto_nhds_unique_of_eventuallyEq ((lim a).dist (lim b)) tendsto_const_nhds ?_
    filter_upwards [g.eventually (ev a), g.eventually (ev b)] with i ha hb
    exact ((h i).dist_eq ..).trans (ha.dist hb).symm

lemma Rep.tendsto_iff {x : W ((Frame.box _ A T))} {a : web W A} (hx : Rep x a)
    {ι : Type*} {l : Filter ι} {y : ι → W ((Frame.box _ A T))} {b : ι → web W A}
    (hy : ∀ i, Rep (y i) (b i)) :
    Tendsto b l (𝓝 a) ↔ Tendsto y l (𝓝 x) := by
  conv => rhs; rw [tendsto_iff_dist_tendsto_zero]
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun i => (hy i).dist hx]

variable [CompleteCat W]

variable {x y : W ((Frame.box _ A T))} {a b : web W A}

private lemma segment (hx : Rep x a) (hy : Rep y b) (t) :
    Rep (chord x y t) (read fun T => chord (view a T) (view b T) t) :=
  rep_read fun U p => by
    rw [← hx.run p, ← hy.run p]
    exact (p.after A).isometry.map_chord ..

variable [Rich F]

instance : CompleteCat (web W) where
  comparison A := ⟨by
    intro a b t
    refine ⟨read (fun T => chord (view a T) (view b T) t), fun c => ?_⟩
    obtain ⟨_, x, y, z, h, k, l⟩ := three a b c
    rw [l.dist (segment h k t), l.dist h, l.dist k, h.dist k]
    exact cn ..⟩
  complete A := Metric.complete_of_cauchySeq_tendsto (by
    intro a ha
    obtain ⟨T, h⟩ := (ev_seq a).exists
    have k : CauchySeq fun n => view (a n) T := by
      rw [Metric.cauchySeq_iff] at *
      simpa only [fun n m => (h n).dist (h m)] using ha
    obtain ⟨x, g⟩ := cauchySeq_tendsto_of_complete k
    have hx : Mobile x := isClosed_mobile.mem_of_tendsto g (.of_forall fun n => (h n).mobile)
    exact ⟨_, ((rep_put x hx).tendsto_iff h).mpr g⟩)

instance : Cat (Point W A) where
  comparison := CompleteCat.comparison (W := web W) A
  complete := CompleteCat.complete (W := web W) A

lemma Rep.chord (hx : Rep x a) (hy : Rep y b) (t) :
    Rep (chord x y t) (chord (X := web W A) a b t) := by
  have h := segment hx hy t
  suffices read (fun T => AR.chord (Dup.view a T) (Dup.view b T) t) =
      AR.chord (X := web W A) a b t from
    this ▸ h
  apply eq_chord (X := web W A)
  · rw [h.dist hx, hx.dist hy, dist_chord_left]
  · rw [h.dist hy, hx.dist hy, dist_chord_right]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGDupCat

/- HW.G.DupReflection -/
noncomputable section FromHWGDupReflection

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

variable {W' : Web F} (e : Emb W W')

namespace Aux

def extend (a : web W A) : W' A :=
  haveI : Nonempty (W' A) := ⟨0⟩
  Classical.epsilon fun b =>
    ∀ T (x : W ((Frame.box _ A T))), Rep x a → e x = (Web.ten _ b 0)

variable [Idempotent W']

lemma extend_spec (a : web W A) :
    ∀ T (x : W ((Frame.box _ A T))), Rep x a → e x = (Web.ten _ (extend e a) 0) := by
  obtain ⟨S, x, hx⟩ := one a
  obtain ⟨b, hb⟩ := Idempotent.pure _ ((mobile_emb e x).mpr hx.mobile)
  unfold extend
  apply Classical.epsilon_spec (p := fun b => ∀ T (x : W ((Frame.box _ A T))), Rep x a → e x = (Web.ten _ b 0))
  refine ⟨b, fun T y hy => ?_⟩
  let p := Pad.left S T
  let q := Pad.right S T
  apply (q.after A).inj
  change q.run (e y) = q.run (W'.ten b (0 : W' T))
  rw [pad_emb, irreducible_rep (hy.pad q) (hx.pad p), ← pad_emb, hb]
  simp only [Pad.run_ten, Pad.flow_zero]

end Aux
open Aux

variable [Idempotent W']

lemma Rep.extend {a : web W A} {x : W ((Frame.box _ A T))} (hx : Rep x a) :
    e x = (Web.ten _ (extend e a) 0) := extend_spec e a T x hx

def lift : Emb (web W) W' where
  map := extend e
  zero A := by
    apply cancel_tape (W := W') A
    rw [← (rep_zero (W := W) (A := A) (T := A)).extend e, e.zero, W'.ten_zero]
  dist a b := by
    obtain ⟨T, x, y, hx, hy⟩ := two a b
    rw [← W'.dist_ten_r _ _ (0 : W' T), ← hx.extend e, ← hy.extend e, e.dist, hx.dist hy]
  ten a b := by
    obtain ⟨S, x, hx⟩ := one a
    obtain ⟨T, y, hy⟩ := one b
    apply cancel_tape (W := W') (F.box S T)
    rw [← (hx.ten hy).extend e, weave, e.act, e.ten, hx.extend e, hy.extend e,
      act_shuffle, W'.ten_zero]
  act g a := by
    obtain ⟨T, x, hx⟩ := one a
    apply cancel_tape (W := W') T
    rw [← (hx.act g).extend e, e.act, hx.extend e, W'.act_par, W'.act_zero]

lemma Rep.lift {a : web W A} {x : W ((Frame.box _ A T))} (hx : Rep x a) :
    e x = (Web.ten _ ((lift e) a) 0) := hx.extend e

lemma lift_inject (x : W A) : (lift e) ((inject W) x) = e x := by
  apply cancel_tape (W := W') A
  rw [← (rep_inject x A).lift e, e.ten]
  simp only [o, Emb.zero]

variable {G : Frame} (Y : Web G) (r : Recode F G)

lemma mobile_pull (x : Y.pull r (F.box A T)) (h : Mobile x) :
    Mobile (Y.act (G.inv (r.zip A T)) (show Y (r (F.box A T)) from x)) := by
  rw [mobile_iff, Pad.run_left, Pad.run_right] at h ⊢
  let y : Y (r (F.box A T)) := x
  let z := Y.act (G.inv (r.zip A T)) y
  let v := Y.act (r.map (F.assoc A T T))
    (Y.act (r.zip (F.box A T) T) (Y.ten y (0 : Y (r T))))
  let w := Y.act (G.assoc (r A) (r T) (r T)) (Y.ten z (0 : Y (r T)))
  let swapF := F.par (F.id A) (F.swap T T)
  let swapG := G.par (G.id (r A)) (G.swap (r T) (r T))
  change v = Y.act (r.map swapF) v at h
  change w = Y.act swapG w
  -- Zip the two tapes, then zip the result with the visible register.
  let k := G.seq (G.par (G.id (r A)) (r.zip T T)) (r.zip A (F.box T T))
  have hw : Y.act k w = v := by
    simpa only [k, w, v, z, Web.act_seq, Web.act_par, Web.act_id, Web.act_inv] using
      (congrArg (fun g => Y.act g (Y.ten z (0 : Y (r T)))) (r.zip_assoc A T T)).symm
  have hk : G.seq swapG k = G.seq k (r.map swapF) := by
    unfold swapG swapF k
    rw [Frame.seq_seq, r.zip_par, r.map_id]
    simp only [← Frame.seq_seq, ← Frame.par_seq, Frame.id_seq, r.zip_swap]
  apply (Y.act_isometry k).injective
  rw [← Y.act_seq swapG k w, hk, Y.act_seq k, hw]
  exact h

instance [Idempotent Y] : Idempotent (Y.pull r) where
  pure x h := by
    obtain ⟨y, d⟩ := Idempotent.pure _ (mobile_pull Y r x h)
    exact ⟨y, (inv_act_eq_iff ..).mp d⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGDupReflection

/- HW.G.DupLat -/
noncomputable section FromHWGDupLat

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

variable [Lat W] {x y : W ((Frame.box _ A T))}

instance : Len (Point W A) := ⟨fun a => finalVal fun T => len (view a T)⟩
instance : Shift (Point W A) := ⟨fun a s => read fun T => shift (view a T) s, 1⟩
instance : Min (Point W A) := ⟨fun a b => read fun T => view a T ⊓ view b T⟩
instance : Max (Point W A) := ⟨fun a b => read fun T => view a T ⊔ view b T⟩
instance : LE (Point W A) := ⟨fun a b => a ⊓ b = a⟩

namespace Rep

variable {a b : Point W A}

lemma len (hx : Rep x a) : len a = len x :=
  final_eq T fun U p => by
    rw [← hx.run p]
    exact ((p.after A).len_flow x).symm

lemma shift (hx : Rep x a) (s) : Rep (shift x s) (shift a s) :=
  rep_read fun U p => by
    rw [← hx.run p]
    exact (p.after A).flow_shift x s

lemma inf (hx : Rep x a) (hy : Rep y b) : Rep (x ⊓ y) (a ⊓ b) :=
  rep_read fun U p => by
    rw [← hx.run p, ← hy.run p]
    exact (p.after A).flow_inf x y

lemma sup (hx : Rep x a) (hy : Rep y b) : Rep (x ⊔ y) (a ⊔ b) :=
  rep_read fun U p => by
    rw [← hx.run p, ← hy.run p]
    exact (p.after A).flow_sup x y

lemma le (hx : Rep x a) (hy : Rep y b) : a ≤ b ↔ x ≤ y :=
  ((hx.inf hy).eq_iff hx).trans inf_eq_left

end Rep

instance : Lattice (Point W A) where
  le := (· ≤ ·)
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.le h).mpr le_rfl
  le_trans a b c := by
    obtain ⟨T, x, y, z, h, i, j⟩ := three a b c
    rw [h.le i, i.le j, h.le j]
    exact le_trans
  le_antisymm a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, i.le h, h.eq_iff i]
    exact le_antisymm
  inf_le_left a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.inf i).le h).mpr inf_le_left
  inf_le_right a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.inf i).le i).mpr inf_le_right
  le_inf a b c := by
    obtain ⟨T, x, y, z, h, i, j⟩ := three a b c
    rw [h.le i, h.le j, h.le (i.inf j)]
    exact le_inf
  le_sup_left a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact (h.le (h.sup i)).mpr le_sup_left
  le_sup_right a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact (i.le (h.sup i)).mpr le_sup_right
  sup_le a b c := by
    obtain ⟨T, x, y, z, h, i, j⟩ := three a b c
    rw [h.le j, i.le j, (h.sup i).le j]
    exact sup_le

variable [Rich F]

instance : WBT (Point W A) where
  toCat := (inferInstance : Cat (Point W A))
  rate_nonneg := zero_le_one
  shift_zero a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.shift 0).eq h (by simp)
  shift_shift a s t := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.shift s).shift t).eq (h.shift _) (Axis.shift_shift ..)
  len_zero := (rep_zero (T := A)).len.trans Axis.len_zero
  len_shift a s := by
    obtain ⟨T, x, h⟩ := one a
    change len (shift a s) = len a + 1 * s
    rw [(h.shift s).len, h.len, Axis.len_shift, Lat.rate_one]
  dist_sq_shift a b s := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    change dist (shift a s) b ^ 2 = dist a b ^ 2 + 2 * s * (len a - len b) + 1 * s ^ 2
    rw [(h.shift s).dist i, h.dist i, h.len, i.len, Axial.dist_sq_shift, Lat.rate_one]
  len_mono a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, h.len, i.len]
    exact fun g => ValLat.len_mono g
  len_val a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.inf i).len, (h.sup i).len, h.len, i.len]
    exact ValLat.len_val ..
  shift_mono s a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, (h.shift s).le (i.shift s)]
    exact fun g => ShiftLat.shift_mono s g
  monotone_shift a s t g := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.shift s).le (h.shift t)).mpr (ShiftLat.monotone_shift x g)
  dist_sq_sort a b c d := by
    obtain ⟨T, x, y, z, w, h, i, j, m⟩ := four a b c d
    rw [(h.inf i).dist (j.inf m), (h.sup i).dist (j.sup m), h.dist j, i.dist m]
    exact WBT.dist_sq_sort ..

instance : Lat (web W) where
  kit A := LatKit.of (Point W A)
  rate_one _ := rfl
  act_inf g a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.inf i).act g).eq ((h.act g).inf (i.act g)) (Lat.act_inf ..)
  act_shift g a s := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.shift s).act g).eq ((h.act g).shift s) (Lat.act_shift ..)
  inf_ten a b z0 := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    obtain ⟨_, z, j⟩ := one z0
    exact ((h.inf i).ten j).eq ((h.ten j).inf (i.ten j))
      (by simp [weave, Lat.inf_ten, Lat.act_inf])
  sup_ten a b z0 := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    obtain ⟨_, z, j⟩ := one z0
    exact ((h.sup i).ten j).eq ((h.ten j).sup (i.ten j))
      (by simp [weave, Lat.sup_ten, Lat.act_sup])
  shift_ten a s z0 := by
    obtain ⟨T, x, h⟩ := one a
    obtain ⟨_, z, j⟩ := one z0
    exact ((h.shift s).ten j).eq ((h.ten j).shift s)
      (by simp [weave, Lat.shift_ten, Lat.act_shift])

instance [TrivialCenter W] : TrivialCenter (web W) where
  center a ha := by
    obtain ⟨T, x, h⟩ := one a
    exact h.center.mpr (TrivialCenter.center _ (h.len.symm.trans ha))

lemma inject_law : (inject W).Law where
  inf {A} x y := (rep_inject (x ⊓ y) A).eq ((rep_inject x A).inf (rep_inject y A))
    (Lat.inf_ten x y (W.o A))
  sup {A} x y := (rep_inject (x ⊔ y) A).eq ((rep_inject x A).sup (rep_inject y A))
    (Lat.sup_ten x y (W.o A))
  shift {A} x s := (rep_inject (shift x s) A).eq ((rep_inject x A).shift s)
    (Lat.shift_ten x s (W.o A))

lemma lift_law {W' : Web F} [Lat W'] [Idempotent W'] {e : Emb W W'} (g : e.Law) :
    (lift e).Law where
  inf a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    apply cancel_tape (W := W') T
    erw [← (h.inf i).lift e, Lat.inf_ten, ← h.lift e, ← i.lift e, g.inf]
  sup a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    apply cancel_tape (W := W') T
    erw [← (h.sup i).lift e, Lat.sup_ten, ← h.lift e, ← i.lift e, g.sup]
  shift a s := by
    obtain ⟨T, x, h⟩ := one a
    apply cancel_tape (W := W') T
    erw [← (h.shift s).lift e, Lat.shift_ten, ← h.lift e, g.shift]

lemma rep_anchor (s) :
    Rep (anchor s : W ((Frame.box _ A T))) (anchor s) :=
  rep_zero.shift s

lemma Rep.clip {a : Point W A} (hx : Rep x a) (s t) :
    Rep (clip x s t) (clip a s t) :=
  (hx.inf (rep_anchor t)).sup (rep_anchor s)

instance [AllTight W] : AllTight (web W) where
  tight a := by
    obtain ⟨T, x, h⟩ := one a
    apply isClosed_tight.mem_of_tendsto
      ((h.tendsto_iff (fun t => h.clip (-t) t)).mpr (AllTight.tight x).tendsto_clip)
    exact .of_forall fun _ => (capped_clip ..).tight

variable [Conic W]

instance : Dil (Point W A) := ⟨fun s a => read fun T => dil s (view a T)⟩

omit [Rich F] in
lemma Rep.dil {a : Point W A} (hx : Rep x a) (s) : Rep (dil s x) (dil s a) :=
  rep_read fun U p => by
    rw [← hx.run p]
    exact (p.after A).flow_dil s x

instance : WBTCone (Point W A) where
  dil_nonpos {t} ht a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.dil t).eq rep_zero (dil_nonpos ht x)
  dil_one a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.dil 1).eq h (by simp)
  dil_mul {t s} ht hs a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.dil _).eq ((h.dil s).dil t) (Cone.dil_mul ht hs x)
  dist_dil {t} ht a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.dil t).dist (i.dil t), h.dist i, Cone.dist_dil ht]
  dist_dil_self {t s} ht hs a := by
    obtain ⟨T, x, h⟩ := one a
    rw [(h.dil t).dist (h.dil s), h.size, Cone.dist_dil_self ht hs]
  dil_mono t a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [h.le i, (h.dil t).le (i.dil t)]
    exact fun e => WBTCone.dil_mono t e

instance : Conic (web W) where
  cone A := ConeKit.of (Point W A)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGDupLat
