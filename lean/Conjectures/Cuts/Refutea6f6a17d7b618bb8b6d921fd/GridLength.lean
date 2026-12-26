import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Barycenter

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- HW.G.Route -/
noncomputable section FromHWGRoute

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Route

variable {F : Frame} {A B C D : F} {W : Web F}

def Via (x : W A) (g : F.Gate B A) (y : W B) : Prop :=
  x = W.act g y

lemma raw (x : W A) : Via x (F.id A) x := (W.act_id x).symm

lemma act {x : W A} {y : W B} {g : F.Gate B A} (k : F.Gate A C) (h : Via x g y) :
    Via (W.act k x) (F.seq g k) y := by
  unfold Via at h ⊢
  rw [h, W.act_seq]

lemma ten {x : W A} {y : W B} {z : W C} {w : W D} {g : F.Gate B A} {k : F.Gate D C}
    (h : Via x g y) (h' : Via z k w) :
    Via (W.ten x z) (F.par g k) (W.ten y w) := by
  unfold Via at h h' ⊢
  rw [h, h', W.act_par]

lemma start {x y : W A} {u : W B} {v : W C} {g : F.Gate B A} {k : F.Gate C A}
    (h : Via x g u) (h' : Via y k v) (p : W.act (F.seq g (F.inv k)) u = v) : x = y := by
  unfold Via at h h'
  rw [h, h', ← p, W.act_seq, Web.act_inv]

lemma changeGate {x : W A} {y : W B} {g : F.Gate A B} (k : F.Gate A B)
    (e : g = k) (h : W.act k x = y) : W.act g x = y :=
  e ▸ h

-- Compare the two actions on one input. Frame labels suffice even when
-- the input itself does not split as a tensor.
lemma act_of_eval {g k : F.Gate A B} {x : W A}
    (h : ∀ ω u, F.eval g ω u = F.eval k ω u) :
    W.act g x = W.act k x :=
  congrArg (fun a => W.act a x) (F.faithful h)

lemma ten_act_left (g : F.Gate A B) (x : W A) (y : W C) :
    W.ten (W.act g x) y = W.act (F.par g (F.id C)) (W.ten x y) := by
  rw [W.act_par, W.act_id]

lemma ten_act_right (g : F.Gate B C) (x : W A) (y : W B) :
    W.ten x (W.act g y) = W.act (F.par (F.id A) g) (W.ten x y) := by
  rw [W.act_par, W.act_id]

end Route
end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGRoute

/- HW.G.Pad -/
noncomputable section FromHWGPad

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A B C D S T U V : F} {W : Web F}

structure Pad (A B : F) where
  rest : F
  via : F.Gate (F.box A rest) B

namespace Pad

def left (A B : F) : Pad A (F.box A B) := ⟨B, F.id (F.box A B)⟩

def right (A B : F) : Pad B (F.box A B) := ⟨A, F.swap B A⟩

abbrev iso (g : F.Gate A B) : Pad A B :=
  ⟨F.unit, F.seq (F.unitor A) g⟩

abbrev trans (p : Pad A B) (q : Pad B C) : Pad A C :=
  ⟨F.box p.rest q.rest,
    F.seq (F.inv (F.assoc A p.rest q.rest))
      (F.seq (F.par p.via (F.id q.rest)) q.via)⟩

abbrev par (p : Pad A S) (q : Pad B T) : Pad (F.box A B) (F.box S T) :=
  ⟨F.box p.rest q.rest, F.seq (F.shuffle A B p.rest q.rest) (F.par p.via q.via)⟩

abbrev after (p : Pad S T) (A : F) : Pad (F.box A S) (F.box A T) :=
  ⟨p.rest, F.seq (F.assoc A S p.rest) (F.par (F.id A) p.via)⟩

def flow (p : Pad A B) (x : W A) : W B :=
  W.act p.via (W.ten x 0)

abbrev run (p : Pad S T) (x : W (F.box A S)) : W (F.box A T) :=
  (p.after A).flow x

section
variable (p : Pad A B)

@[simp] lemma flow_zero : p.flow (0 : W A) = 0 := by simp [flow]

@[simp] lemma dist_flow (x y : W A) : dist (p.flow x) (p.flow y) = dist x y := by
  simp [flow]

lemma isometry : Isometry (p.flow (W := W)) :=
  Isometry.of_dist_eq p.dist_flow

lemma inj : Function.Injective (p.flow (W := W)) := p.isometry.injective

@[simp] lemma size_flow (x : W A) : size (p.flow x) = size x := by simp [flow]

@[simp] lemma center_flow (x : W A) : Center (p.flow x) ↔ Center x := by simp [flow]
end

-- The flow identities from HW.G.Padding also apply to pads of the form p.after A.
lemma flow_left (B : F) (x : W A) : (left A B).flow x = W.ten x 0 :=
  W.act_id _

lemma flow_right (A : F) (y : W B) : (right A B).flow y = W.ten 0 y :=
  W.act_swap y _

lemma flow_iso (g : F.Gate A B) (x : W A) : (iso g).flow x = W.act g x := by
  simp only [flow, iso, Web.act_seq, Web.act_unitor]

lemma flow_trans (p : Pad A B) (q : Pad B C) (x : W A) :
    (p.trans q).flow x = q.flow (p.flow x) := by
  simp only [flow, trans]
  rw [← W.ten_zero p.rest q.rest, W.act_seq, inv_assoc_act, W.act_seq, W.act_par, W.act_id]

lemma flow_par (p : Pad A C) (q : Pad B D) (x : W A) (y : W B) :
    (p.par q).flow (W.ten x y) = W.ten (p.flow x) (q.flow y) := by
  simp only [flow, par]
  rw [← W.ten_zero p.rest q.rest, W.act_seq, act_shuffle, W.act_par]

lemma run_eq (p : Pad S T) (x : W (F.box A S)) :
    p.run x = W.act (F.par (F.id A) p.via) (W.act (F.assoc A S p.rest) (W.ten x 0)) :=
  W.act_seq (F.assoc A S p.rest) (F.par (F.id A) p.via) (W.ten x 0)

@[simp] lemma run_ten (p : Pad S T) (x : W A) (y : W S) :
    p.run (W.ten x y) = W.ten x (p.flow y) := by
  simp only [run_eq, flow, Web.act_assoc, Web.act_par, Web.act_id]

@[simp] lemma run_left (T : F) (x : W (F.box A S)) :
    (left S T).run x = W.act (F.assoc A S T) (W.ten x 0) := by
  simp only [run_eq, left, Frame.par_id, Web.act_id]

@[simp] lemma run_right (S : F) (x : W (F.box A T)) :
    (right S T).run x =
      W.act (F.par (F.id A) (F.swap T S)) (W.act (F.assoc A T S) (W.ten x 0)) :=
  run_eq (right S T) x

@[simp] lemma run_iso (g : F.Gate S T) (x : W (F.box A S)) :
    (iso g).run x = W.act (F.par (F.id A) g) x := by
  rw [← flow_iso (F.par (F.id A) g) x]
  simp only [run, flow, after, iso]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

lemma run_trans (p : Pad S T) (q : Pad T U) (x : W (F.box A S)) :
    (p.trans q).run x = q.run (p.run x) := by
  unfold run
  rw [← flow_trans (p.after A) (q.after A) x]
  simp only [flow, after, trans]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

lemma run_act (p : Pad S T) (g : F.Gate A B) (x : W (F.box A S)) :
    p.run (W.act (F.par g (F.id S)) x) = W.act (F.par g (F.id T)) (p.run x) := by
  simp only [run, flow, after, Route.ten_act_left, ← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

-- A gate on the extra register preserves its zero. It can therefore be
-- absorbed into the pad before applying it to an arbitrary point.
private lemma run_reindex (p q : Pad S T) (e : F.Gate p.rest q.rest)
    (he : p.via = F.seq (F.par (F.id S) e) q.via) (x : W (F.box A S)) :
    p.run x = q.run x := by
  let g := F.seq (F.assoc A S p.rest) (F.par (F.id A) p.via)
  let k := F.seq (F.assoc A S q.rest) (F.par (F.id A) q.via)
  have hg : g = F.seq (F.par (F.id (F.box A S)) e) k := by
    apply F.faithful
    simp [g, k, he, Frame.forall_pack]
  change W.act g (W.ten x (0 : W p.rest)) = W.act k (W.ten x (0 : W q.rest))
  rw [hg, W.act_seq, W.act_par, W.act_id, W.act_zero]

end Pad

def Mobile (x : W ((Frame.box _ A T))) : Prop :=
  ∀ {U} (p q : Pad T U), p.run x = q.run x

lemma Mobile.pad {x : W ((Frame.box _ A T))} (hx : Mobile x) (p : Pad T U) :
    Mobile (p.run x) := by
  intro _ q r
  rw [← Pad.run_trans, ← Pad.run_trans]
  exact hx ..

lemma pure_mobile (x : W A) : Mobile ((Web.ten _ x (W.o T))) := by intro _ p q; simp [o]

lemma isClosed_mobile : IsClosed {x : W ((Frame.box _ A T)) | Mobile x} := by
  simp only [Mobile, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_eq (p.after _).isometry.continuous (q.after _).isometry.continuous

private lemma back_pad (x : W (F.box A T))
    (h : (Pad.left T T).run x = (Pad.right T T).run x) (p : Pad T U) :
    (Pad.left T U).run x = (Pad.right T U).run (p.run x) := by
  calc
    _ = (p.after T).run ((Pad.left T T).run x) := by
      rw [← Pad.run_trans]
      symm
      refine Pad.run_reindex ((Pad.left T T).trans (p.after T)) (Pad.left T U) p.via ?_ x
      dsimp only [Pad.trans, Pad.left, Pad.after]
      apply F.faithful
      simp [Frame.forall_pack]
    _ = (p.after T).run ((Pad.right T T).run x) := by rw [h]
    _ = _ := by
      rw [← Pad.run_trans, ← Pad.run_trans]
      refine Pad.run_reindex ((Pad.right T T).trans (p.after T)) (p.trans (Pad.right T U))
        (F.swap T p.rest) ?_ x
      dsimp only [Pad.trans, Pad.right, Pad.after]
      apply F.faithful
      simp [Frame.forall_pack]

lemma mobile_iff (x : W ((Frame.box _ A T))) :
    Mobile x ↔ (Pad.left T T).run x = (Pad.right T T).run x := by
  refine ⟨fun h => h .., fun h U p q => ?_⟩
  exact ((Pad.right T U).after A).inj ((back_pad x h p).symm.trans (back_pad x h q))

def weave (x : W (F.box A S)) (y : W (F.box B T)) : W (F.box (F.box A B) (F.box S T)) :=
  W.act (F.shuffle A S B T) (W.ten x y)

lemma Pad.run_weave (p : Pad S U) (q : Pad T V) (x : W (F.box A S)) (y : W (F.box B T)) :
    (p.par q).run (weave x y) = weave (p.run x) (q.run y) := by
  unfold weave Pad.run
  rw [← Pad.flow_par (p.after A) (q.after B) x y]
  simp only [Pad.flow, Pad.after, Pad.par, Route.ten_act_left, ← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

lemma Mobile.weave {x : W (F.box A S)} {y : W (F.box B T)} (hx : Mobile x) (hy : Mobile y) :
    Mobile (weave x y) := by
  rw [mobile_iff]
  have h := congrArg₂ Dup.weave ((mobile_iff x).mp hx) ((mobile_iff y).mp hy)
  rw [← Pad.run_weave, ← Pad.run_weave] at h
  -- Pair the two copies of S and the two copies of T to use h.
  apply (W.act_isometry (F.par (F.id (F.box A B)) (F.shuffle S T S T))).injective
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Pad.run, Pad.flow, Pad.after, Pad.par, Pad.left, ← Web.act_seq]
    apply Route.act_of_eval
    simp [Frame.forall_pack]
  · simp only [Pad.run, Pad.flow, Pad.after, Pad.par, Pad.right, ← Web.act_seq]
    apply Route.act_of_eval
    simp [Frame.forall_pack]

scoped instance : Preorder F where
  le S T := Nonempty (Pad S T)
  le_refl S := ⟨Pad.iso (F.id S)⟩
  le_trans _ _ _ h k := h.elim fun p => k.elim fun q => ⟨p.trans q⟩

scoped instance : IsDirectedOrder F where
  directed S T := ⟨(Frame.box _ S T), ⟨Pad.left S T⟩, ⟨Pad.right S T⟩⟩

scoped instance : Nonempty F := ⟨F.unit⟩

class Rich (F : Frame) : Prop where
  bound (T : ℕ → F) : ∃ U, ∀ n, T n ≤ U

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGPad

/- HW.G.Padding -/
noncomputable section FromHWGPadding

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup.Pad

open AR Web

variable {F : Frame} {A B : F} {W : Web F}

lemma pair_flow (p : Pad A B) (x y : W A) :
    pair (p.flow x) (p.flow y) = pair x y := by simp [pair]

variable [Lat W] (p : Pad A B)

lemma len_flow (x : W A) : len (p.flow x) = len x := by simp [flow]

lemma flow_shift (x : W A) (t : ℝ) :
    p.flow (shift x t) = shift (p.flow x) t := by
  simp [flow, Lat.shift_ten, Lat.act_shift]

lemma flow_anchor (t : ℝ) :
    p.flow (W := W) (anchor t) = anchor t := by
  simp [anchor, flow_shift]

lemma flow_inf (x y : W A) : p.flow (x ⊓ y) = p.flow x ⊓ p.flow y := by
  simp [flow, Lat.inf_ten, Lat.act_inf]

lemma flow_sup (x y : W A) : p.flow (x ⊔ y) = p.flow x ⊔ p.flow y := by
  simp [flow, Lat.sup_ten, Lat.act_sup]

lemma mono : Monotone (p.flow (W := W)) := by
  intro x y h
  rw [← inf_eq_left, ← flow_inf, inf_eq_left.mpr h]

lemma capped {x : W A} (hx : Capped x) : Capped (p.flow x) :=
  (hx.gten (show Capped (0 : W p.rest) from capped_zero)).gact p.via

lemma flow_dil [Conic W] (t : ℝ) (x : W A) :
    p.flow (dil t x) = dil t (p.flow x) := by
  simp [flow, ← act_dil, ← ten_dil]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup.Pad

end
end
end FromHWGPadding

/- HW.G.CrossGrid -/
noncomputable section FromHWGCrossGrid

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen

open AR Web
open Dup (Pad)

variable {F : Frame} {A B : F} {W : Web F} [Lat W]

def event (b : Bool) (x : W A) (y : W B) :=
  if b then (Web.ten _ x (W.o B)) ⊔ (Web.ten _ (W.o A) y) else (Web.ten _ x (W.o B)) ⊓ (Web.ten _ (W.o A) y)

def rateAt (b : Bool) (r : ℝ) := if b then 1 - r else r

def offset (b : Bool) (r s : ℝ) := if b then r * s else -(r * s)

def fit [Conic W] (b : Bool) (x : W A) (y : W B) :=
  shift ((Web.ten _ (dil (rateAt b (len y)) x) (dil (rateAt b (len x)) y)))
    (offset b (len x) (len y))

lemma event_flow {C D : F} (p : Pad A C) (q : Pad B D) (b : Bool) (x : W A) (y : W B) :
    event b (p.flow x) (q.flow y) = (p.par q).flow (event b x y) := by
  cases b <;> simp [event, o, Pad.flow_sup, Pad.flow_inf, Pad.flow_par]

variable [Conic W] [AllTight W] {x x' : W A} {y y' : W B}

lemma rate_nonneg (hx : IsInd x) (b : Bool) :
    0 ≤ rateAt b (len x) := by
  cases b
  · simpa [rateAt] using len_mono hx.1
  · apply sub_nonneg.mpr
    simpa [Lat.rate_one] using len_mono hx.2.1

lemma len_nonneg (hx : IsInd x) : 0 ≤ len x := rate_nonneg hx false

lemma flow_ind (p : Pad A B) (hx : IsInd x) :
    IsInd (p.flow x) :=
  ⟨by simpa using p.mono hx.1, by simpa [p.flow_anchor] using p.mono hx.2.1,
   by rw [p.size_flow, p.len_flow]; exact hx.2.2⟩

lemma ind_l (hx : IsInd x) : IsInd (W.ten x (W.o B)) := by
  simpa only [Pad.flow_left, o] using flow_ind (Pad.left A B) hx

lemma ind_r (hy : IsInd y) : IsInd (W.ten (W.o A) y) := by
  simpa only [Pad.flow_right, o] using flow_ind (Pad.right A B) hy

lemma ind_rect (hx : IsInd x) (hy : IsInd y) : IsInd (event false x y) :=
  (ind_l hx).inf (ind_r hy)

section Rank

variable [TrivialCenter W]

lemma len_rect (hx : IsInd x) (hy : IsInd y) :
    len (event false x y) = len x * len y := by
  rw [show event false x y = (Web.ten _ x (W.o B)) ⊓ (Web.ten _ (W.o A) y) from rfl,
    ← (ind_l hx).pair_len (ind_r hy), pair_ten]
  simp [o]

lemma rect_pair (hx : IsInd x) (hy : IsInd y) (hu : IsInd x') (hv : IsInd y') :
    pair (event false x y) (event false x' y') = pair x x' * pair y y' := by
  rw [(ind_rect hx hy).pair_len (ind_rect hu hv), hx.pair_len hu, hy.pair_len hv,
    ← len_rect (hx.inf hu) (hy.inf hv)]
  congr 1
  simp only [event, Bool.false_eq_true, ↓reduceIte, Lat.inf_ten, ten_inf]
  ac_rfl

lemma l_pair (hx : IsInd x) (hu : IsInd x') (hv : IsInd y') :
    pair ((Web.ten _ x (W.o B))) (event false x' y') = pair x x' * len y' := by
  rw [(ind_l hx).pair_len (ind_rect hu hv), hx.pair_len hu,
    ← len_rect (hx.inf hu) hv]
  simp [event, Lat.inf_ten, inf_assoc]

lemma r_pair (hy : IsInd y) (hu : IsInd x') (hv : IsInd y') :
    pair ((Web.ten _ (W.o A) y)) (event false x' y') = len x' * pair y y' := by
  rw [(ind_r hy).pair_len (ind_rect hu hv), hy.pair_len hv,
    ← len_rect hu (hy.inf hv)]
  simp [event, ten_inf, inf_left_comm]

end Rank

structure Cell (S : Set (W ((Frame.box _ A B)))) (x : W A) (y : W B) : Prop where
  flat : MaxFlat S
  hx : IsInd x
  hy : IsInd y
  l : (Web.ten _ x (W.o B)) ∈ S
  r : (Web.ten _ (W.o A) y) ∈ S

omit [AllTight W] in
lemma fit_eq (b : Bool) (x : W A) (y : W B) :
    fit b x y =
    shift (cadd (dil (rateAt b (len y)) ((Web.ten _ x (W.o B))))
      (dil (rateAt b (len x)) ((Web.ten _ (W.o A) y)))) (offset b (len x) (len y)) := by
  simp [fit, o, ← ten_dil, ← ten_cadd]

variable {S : Set (W ((Frame.box _ A B)))}
  (c : Cell S x y) (c' : Cell S x' y')
include c

lemma Cell.mem_event (b : Bool) : event b x y ∈ S := by
  cases b
  · exact c.flat.inf_mem c.l c.r
  · exact c.flat.sup_mem c.l c.r

lemma Cell.mem_fit (b : Bool) : fit b x y ∈ S := by
  rw [fit_eq]
  exact c.flat.shift_mem (c.flat.flat.cadd_mem (c.flat.flat.dil_mem c.l _)
    (c.flat.flat.dil_mem c.r _)) _

lemma Cell.pair_fit {z} (hz : z ∈ S) (b : Bool) :
    pair (fit b x y) z = rateAt b (len y) * pair ((Web.ten _ x (W.o B))) z +
      rateAt b (len x) * pair ((Web.ten _ (W.o A) y)) z + offset b (len x) (len y) * len z := by
  rw [fit_eq, pair_shift_left,
    c.flat.flat.linear (c.flat.flat.dil_mem c.l _) (c.flat.flat.dil_mem c.r _) hz,
    pair_dil_left (rate_nonneg c.hy _), pair_dil_left (rate_nonneg c.hx _)]

lemma Cell.flip {z} (hz : z ∈ S) :
    pair (event true x y) z - pair (fit true x y) z =
      -(pair (event false x y) z - pair (fit false x y) z) := by
  rw [c.pair_fit hz, c.pair_fit hz]
  simp only [rateAt, offset, event, Bool.false_eq_true, ↓reduceIte]
  linarith only [c.flat.flat.pair_sort c.l c.r hz]

lemma Cell.flip' {z} (hz : z ∈ S) :
    pair z (event true x y) - pair z (fit true x y) =
      -(pair z (event false x y) - pair z (fit false x y)) := by
  simpa only [pair_comm _ z] using c.flip hz

variable [TrivialCenter W]
include c'

lemma Cell.rect_fit :
    pair (fit false x y) (event false x' y') =
      len y * len y' * pair x x' + len x * len x' * pair y y'
        - len x * len y * len x' * len y' := by
  rw [c.pair_fit (c'.mem_event _), l_pair c.hx c'.hx c'.hy, r_pair c.hy c'.hx c'.hy,
    len_rect c'.hx c'.hy]
  simp only [rateAt, offset, Bool.false_eq_true, ↓reduceIte]
  ring

lemma Cell.fit_fit :
    pair (fit false x y) (fit false x' y') =
      len y * len y' * pair x x' + len x * len x' * pair y y'
        - len x * len y * len x' * len y' := by
  unfold fit
  rw [pair_shift_left, pair_shift_right, len_shift, Lat.rate_one, len_ten, len_ten, pair_ten,
    pair_dil_left (rate_nonneg c.hy _), pair_dil_right (rate_nonneg c'.hy _),
    pair_dil_left (rate_nonneg c.hx _), pair_dil_right (rate_nonneg c'.hx _),
    len_dil (rate_nonneg c.hy _), len_dil (rate_nonneg c.hx _),
    len_dil (rate_nonneg c'.hy _), len_dil (rate_nonneg c'.hx _)]
  simp only [rateAt, offset, Bool.false_eq_true, ↓reduceIte]
  ring

lemma Cell.orth (b : Bool) :
    pair (event b x y) (event b x' y') + pair (fit b x y) (fit b x' y') -
    pair (event b x y) (fit b x' y') - pair (fit b x y) (event b x' y') =
      (pair x x' - len x * len x') * (pair y y' - len y * len y') := by
  suffices hb : pair (event false x y) (event false x' y') +
      pair (fit false x y) (fit false x' y') -
      pair (event false x y) (fit false x' y') -
      pair (fit false x y) (event false x' y') =
        (pair x x' - len x * len x') * (pair y y' - len y * len y') by
    cases b
    · exact hb
    · linear_combination hb + c.flip (c'.mem_event true) - c.flip (c'.mem_fit true)
        - c'.flip' (c.mem_event false) + c'.flip' (c.mem_fit false)
  rw [rect_pair c.hx c.hy c'.hx c'.hy, c.fit_fit c', c.rect_fit c',
    pair_comm (event ..), c'.rect_fit c, pair_comm x' x, pair_comm y' y]
  ring

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen
alias Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup.Pad.flow_ind := Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen.flow_ind

end
end
end FromHWGCrossGrid
