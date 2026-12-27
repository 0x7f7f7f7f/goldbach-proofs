import Conjectures.Bsd.W28P709RoomTask.RoomLift.Foliage
import Conjectures.Bsd.W28P709RoomTask.RoomLift.Returns

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C10/Foliage, trials, exits, stability and the room service.
   Coherent returns, rank-one absorption and the final room implications. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion


namespace Conjectures.Bsd.SeedC03.Coh
variable (W : Coh) [W.Core]
theorem etaN_swap (X Y : (cohN W).Ob) :
    (cohNuEta W).arr (X.swap Y) = ((cohNuEta W).ob X).swap ((cohNuEta W).ob Y) :=
  W.η.arr_swapT X.val Y.val
theorem etaN_ob_mul (X Y : (cohN W).Ob) :
    (cohNuEta W).ob (X * Y) = (cohNuEta W).ob X * (cohNuEta W).ob Y :=
  W.η.ob_mulT X.val Y.val
theorem etaN_apart {X Y : (cohN W).Ob} (h : X.Apart Y) :
    ((cohNuEta W).ob X).Apart ((cohNuEta W).ob Y) :=
  W.η.apart_obT (show X.val.Apart Y.val from congrArg widenArr h.swap)
theorem clear_νη {A : (cohN W).Ob} {U : (cohN W).Cut} (hu : U ≤ A.full) :
    W.Clear A.val ((cohNuEta W).cut U) := by
  have t : W.Saturated A.val (widenCut U) := ⟨hu, (A.quot U).property.bundle⟩
  refine ⟨⟨⟨A.property.bundle, (cohNuEta W).cut_le_fullT hu⟩, widenCut U, hu, rfl⟩,
    A.property, (t.deg_eq rfl).trans ?_⟩
  exact (W.d_sub (A := A.val) (U := widenCut U) hu).symm.trans (A.sub U).property.eq
end Conjectures.Bsd.SeedC03.Coh

/- C10/Foliage/Pass -/
namespace Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Coh.Integral
variable {W : Coh} {A B : W.C.Ob} {f : W.G.Arr} {U X : W.G.Cut}
variable {ι : Type*} [Fintype ι]

/-- Transport pressure on X along a map injective on a clear envelope of X. -/
lemma P_exit (h : W.Integral A B f) (nb : W.Neutral B) (u : W.Clear A U)
    (e : f.dropLen U = 0) (x : X ≤ U) (p : Pens ι W.G.Cut) (t : ℝ) :
    ((W.D B).restrict (· ≤ f.map X)).P p t =
      ((W.D A).restrict (· ≤ X)).P (p.map f.comap) t := by
  have l : U ≤ f.src.full := by rw [h.on.src]; exact u.le
  have eq y (r : W.Reg A y) (m : y ≤ U) :
      (W.D B).pObj p t (f.map y) = (W.D A).pObj (p.map f.comap) t y := by
    have d : W.deg B (f.map y) = W.deg A y := by
      refine le_antisymm ((u.neutral.le_deg_comap nb (h.reg_map r) h).trans ?_)
        (u.neutral.le_deg_map r h)
      simpa only [u.eq, zero_add, Arr.recover l e m] using
        u.neutral.le_deg_inf u.reg (h.reg_comap (h.reg_map r))
    simp only [Deg.pObj, D_deg, d, Arr.len_map_drop (m.trans l), Arr.dropLen_of_le e m,
      sub_zero, Pens.loss_eq, f.gap_map (m.trans l)]
    rfl
  rw [Deg.P_eq_sSup, Deg.P_eq_sSup]
  apply congrArg sSup
  ext
  simp only [Set.mem_image, Set.mem_ofPred_eq, Deg.reg_restrict, D_Reg, Deg.pObj_restrict]
  constructor
  · rintro ⟨y, ⟨r, m⟩, rfl⟩
    have k := u.reg.inf (h.reg_comap r)
    refine ⟨_, ⟨k, ?_⟩, ?_⟩
    · exact (inf_le_inf le_rfl (f.comap_mono m)).trans_eq (Arr.recover l e x)
    · rw [← eq _ k inf_le_left, Arr.map_inf_comap, inf_eq_right.mpr (m.trans (f.map_mono x))]
  · rintro ⟨y, ⟨r, m⟩, rfl⟩
    exact ⟨_, ⟨h.reg_map r, f.map_mono m⟩, eq _ r (m.trans x)⟩

end Coh.Integral

namespace Sheet.Arr
variable {C : Sheet} [C.Length] [C.Complete] {ι : Type*}

lemma len_meets_image {f : C.Arr} {U} (u : U ≤ f.src.full) (e : f.dropLen U = 0)
    (V : ι → C.Cut) :
    len (meets (f.map U) V) = len (meets U fun i => f.comap (V i)) := by
  let M := meets (f.map U) V
  have eq : U ⊓ f.comap M = meets U (fun i => f.comap (V i)) := by
    unfold M
    rw [comap_meets]
    apply le_antisymm (le_meets inf_le_left fun _ => inf_le_right.trans (meets_le ..))
    refine le_inf (meets_le_self ..) (le_meets ((meets_le_self ..).trans ?_) (fun _ => meets_le ..))
    rw [comap_map, inf_eq_left.mpr u]
    exact le_sup_right
  rw [← eq, ← sub_zero (len (U ⊓ _)), ← dropLen_of_le e (inf_le_left (b := f.comap M)),
    ← len_map_drop (inf_le_left.trans u), map_inf_comap, inf_eq_right.mpr (meets_le_self ..)]

variable [C.Tensor] [C.Rectangle] [C.PureRects]

omit [C.Length] [C.Complete] in
lemma swap_pull {f g q : C.Arr} {T X Z A B : C.Ob}
    (hf : Arr.On f T X) (hg : Arr.On g A B) (hq : Arr.On q X Z) {V} (v : V ≤ B.full) :
    (Arr.comp (X.swap B) (f * g)).comap ((B.id * q).comap (V * Z.full)) =
      T.cross A (Arr.comp q f).ker (g.comap V) := by
  rw [← comap_comp, ← comp_assoc, ← Ob.swap_nat_on hq ⟨B.src_id, B.tgt_id⟩, comp_assoc,
    ← comp_mul_comp (hf.tgt.trans hq.src.symm) (hg.tgt.trans B.src_id.symm),
    id_comp hg.tgt, comap_comp, Ob.comap_swap_mul le_rfl v]
  · have c := comap_mul_cross (f := Arr.comp q f) (g := g) bot_le
      (V := V) (by rwa [hg.tgt])
    simpa [Ob.cross, hf.src, hg.src, hq.tgt, hg.tgt] using c
  · simp [hq.tgt, hg.tgt]
  · simp [hq.src]

omit [C.Length] [C.Complete] [C.Rectangle] [C.PureRects] in
lemma swap_apart {X B : C.Ob} (h : X.Apart B) (Y : C.Ob) :
    B.id * X.swap Y = X.swap (B * Y) := by
  rw [Ob.swap_mul_right, h.swap, h.eq, ← Ob.id_mul, comp_id (by simp [mul_assoc])]

variable [C.ProductLength] [C.Biexact] [C.Ab]

/-- Exit center along f, others along g. Further exits q at center.
Arbitrary targets incorporating spectator Y. -/
lemma len_after {f g : C.Arr} {T X A B : C.Ob} {U}
    (hf : Arr.On f T X) (hg : Arr.On g A B)
    (u : U ≤ (T*A).full) (e : (f*g).dropLen U = 0) (a : X.Apart B)
    {Y : C.Ob} {Z : ι → C.Ob} {q : ι → C.Arr} (hq : ∀ i, Arr.On (q i) X (Z i))
    {V : ι → C.Cut} (v : ∀ i, V i ≤ (B*Y).full) :
    len (meets ((B.id * X.swap Y).map ((f*g).map U * Y.full)) fun i =>
      (B.id * Y.id * q i).comap (V i * (Z i).full)) =
    len (meets (U * Y.full) fun i =>
      T.cross (A * Y) (Arr.comp (q i) f).ker ((g * Y.id).comap (V i))) := by
  have hu : U ≤ (f*g).src.full := by rwa [src_mul, hf.src, hg.src]
  have hu' : U * Y.full ≤ (f*g*Y.id).src.full := by
    rw [src_mul, Ob.src_id]
    exact Cut.mul_le_full hu le_rfl
  rw [swap_apart a, ← map_mul_id hu le_rfl, ← map_comp, len_meets_image]
  · simp only [mul_assoc f, ← Ob.id_mul, fun i => swap_pull hf (hg.mul ⟨Y.src_id, Y.tgt_id⟩) (hq i) (v i)]
  · exact hu'
  · rw [dropLen_comp hu' (by simp [hf.tgt, hg.tgt, mul_assoc]), dropLen_mul_id hu, e,
      (X.mono_swap _).dropLen, zero_mul, add_zero]

end Sheet.Arr
end Conjectures.Bsd.SeedC03

/- C10/Foliage/Trial -/
namespace Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-- Post-exit trial cut, center exit space X, others B, spectator Y.
C lives in B*X, targets V in B*Y. -/
def Sheet.Ob.exitTrial {S : Sheet} [S.Length] [S.Complete] [S.Tensor] [S.Rectangle]
    {ι : Type} (X B Y : S.Ob) (C : S.Cut) (Z : ι → S.Ob) (q : ι → S.Arr) (V : ι → S.Cut) :=
  meets ((B.id * X.swap Y).map (C * Y.full)) fun i =>
    (B.id * Y.id * q i).comap (V i * (Z i).full)

variable {W : Coh} [W.Core] {ι : Type} [Fintype ι]

lemma Coh.len_exitTrial {X B Y : (cohN W).Ob} {C} (c : C ≤ (B*X).full)
    {Z : ι → (cohN W).Ob} {q : ι → (cohN W).Arr} (hq : ∀ i, Arr.On (q i) X (Z i))
    {V : ι → (cohN W).Cut} (v : ∀ i, V i ≤ (B*Y).full) :
    len (X.exitTrial B Y C Z q V) =
      len (((cohNuEta W).ob X).exitTrial ((cohNuEta W).ob B) ((cohNuEta W).ob Y) ((cohNuEta W).cut C)
        ((cohNuEta W).ob ∘ Z) ((cohNuEta W).arr ∘ q) ((cohNuEta W).cut ∘ V)) := by
  have l : (B.id * X.swap Y).map (C * Y.full) ≤ (B*Y*X).full := by
    simpa [mul_assoc] using (B.id * X.swap Y).map_le_full (C * Y.full)
  rw [Ob.exitTrial, ← Coh.etaN_len (W := W) ((meets_le_self ..).trans l),
    map_meets_finite (cohNuEta W).cut, (cohNuEta W).cut_mapT, W.etaN_mul, (cohNuEta W).cut_fullT, W.etaN_arr_mul,
    (cohNuEta W).arr_idT, W.etaN_swap, Ob.exitTrial]
  · congr 2
    funext i
    rw [(cohNuEta W).cut_comapT, W.etaN_mul, (cohNuEta W).cut_fullT, W.etaN_arr_mul, W.etaN_arr_mul,
      (cohNuEta W).arr_idT, (cohNuEta W).arr_idT]
    · rfl
    · rw [Arr.tgt_mul, Arr.tgt_mul, Ob.tgt_id, Ob.tgt_id, (hq i).tgt]
      exact Cut.mul_le_full (v i) le_rfl
  · rw [Arr.src_mul, Ob.src_id, Ob.src_swap, ← mul_assoc]
    exact Cut.mul_le_full c le_rfl
  · intro i z hz
    apply (cohNuEta W).cut_infT (hz.trans l)
    simpa [(hq i).src] using (B.id * Y.id * q i).comap_le_full (V i * (Z i).full)

end Conjectures.Bsd.SeedC03

namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth
variable {W : Coh} [W.Core] {ι : Type} [Fintype ι]
variable {G : QGroup} {L : Weaver W G} [L.Ready] {I : Type} [Finite I]
variable (c : L.Cloth I)

variable {d w : ℝ} {P : I → Profile G} {E : Edges I (Profile G)}


/-- Augmented section before exit. -/
def expanded (d w) (E : Edges I (Profile G)) (P : I → Profile G) :=
  c.incident (L.tape d w) P ⊓ (W.η.ob (L.tape d w).obj).full * c.sec E

variable [L.Masked] {l r : ι → ℝ}

lemma expanded_mask (hp : ∀ i, (P i).Lsc)
    (hd : Pairwise fun i j => Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j)))
    {Y} (n : W.Neutral Y) {V : ι → W.G.Cut} (v : ∀ i : ι, W.Clear (c.obj * Y) (V i)) :
    ((W.D (c.obj * Y)).restrict (· ≤ c.fieldCut E P * (W.η.ob Y).full)).P (fees l r V) w =
      len (meets (c.expanded d w E P * (W.η.ob Y).full) fun i =>
        (W.η.ob (L.tape d w).obj).cross (c.baseOb * W.η.ob Y) (L.mask d w (l i) (r i)) (V i)) := by
  rw [fieldCut, Cut.inf_mul_cut (c.sec_le _) (c.kernels_le _) le_rfl,
    ← L.pressure d w c hp n ((c.clear_sec E).mul n.clear_full) hd v]
  have ub : c.incident (L.tape d w) P ≤ (W.η.ob (L.tape d w).obj * c.baseOb).full := by
    rw [Ob.full_mul]; exact c.incident_le ..
  rw [expanded, Cut.inf_mul_cut ub (Cut.mul_le_full le_rfl (c.sec_le _)) le_rfl, mul_assoc,
    trialCut]
  simp only [Coh.cyl, W.η.ob_mulT]

/-- Exited mask identity, with X center exit space, B old board, Y spectator.
All slot and exit data explicit. -/
lemma expanded_pressure (hp : ∀ i, (P i).Lsc)
    (hd : Pairwise fun i j => Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j)))
    {X B Y : (cohN W).Ob} (a : X.Apart B)
    {f g} (hf : Arr.On f (W.η.ob (L.tape d w).obj) ((cohNuEta W).ob X))
    (hg : W.Integral c.obj B.val g)
    (es : g.dropLen (c.sec E) = 0)
    (eu : (f * g).dropLen (c.expanded d w E P) = 0)
    {C} (hc : C ≤ (B*X).full) (ec : (cohNuEta W).cut C = (f*g).map (c.expanded d w E P))
    {Z : ι → (cohN W).Ob} {q : ι → (cohN W).Arr} (hq : ∀ i, Arr.On (q i) X (Z i))
    (mask : ∀ i, (Arr.comp ((cohNuEta W).arr (q i)) f).ker = L.mask d w (l i) (r i))
    {V : ι → (cohN W).Cut} (v : ∀ i, V i ≤ (B*Y).full) :
    ((W.D (B*Y).val).restrict (· ≤ g.map (c.fieldCut E P) * ((cohNuEta W).ob Y).full)).P
      (fees l r ((cohNuEta W).cut ∘ V)) w = len (X.exitTrial B Y C Z q V) := by
  let k := g * ((cohNuEta W).ob Y).id
  have n := Y.property
  have i : W.Integral (c.obj * Y.val) (B*Y).val k := by
    exact hg.mul (W.integral_id n.bundle)
  have s : c.sec E ≤ g.src.full := by rw [hg.on.src]; exact c.sec_le E
  have e : k.dropLen (c.sec E * ((cohNuEta W).ob Y).full) = 0 := by
    unfold k
    rw [Arr.dropLen_mul_id s, es, zero_mul]
  have u : c.fieldCut E P ≤ c.sec E := inf_le_left
  have j (m) := (W.clear_νη (v m)).comap i (c.neutral.mul n)
  have ub : c.expanded d w E P ≤ (W.η.ob (L.tape d w).obj * c.baseOb).full :=
    inf_le_right.trans (Cut.mul_le_full le_rfl (c.sec_le E))
  have v' (m) : (cohNuEta W).cut (V m) ≤ ((cohNuEta W).ob B * (cohNuEta W).ob Y).full := by
    rw [← W.etaN_ob_mul]
    exact (cohNuEta W).cut_le_fullT (v m)
  rw [← Arr.map_mul_id (u.trans s) le_rfl]
  refine (i.P_exit ((B*Y).property) ((c.clear_sec E).mul n.clear_full) e
      (mul_le_mul' u le_rfl) _ _).trans ?_
  have t : Arr.On g c.baseOb ((cohNuEta W).ob B) := hg.on
  rw [Coh.len_exitTrial hc hq v, ec, Ob.exitTrial]
  dsimp only [Function.comp_def]
  rw [Arr.len_after hf t ub eu
      (W.etaN_apart a) (fun m => (cohNuEta W).arr_on (hq m)) v']
  simp only [mask]
  exact c.expanded_mask hp hd n j

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion


/- C10/Foliage/Grow -/

open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SpineP677.C09.Raw.Weaver
open Conjectures.Bsd.PatchC09C13Faithful (finTen)
namespace Conjectures.Bsd.SpineP677.C10
local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance growKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance growKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance growKitLen (s : Kit) : s.N.Length := s.length
local instance growKitTag (s : Kit) : s.N.Tag := s.tag
local instance growKitComp (s : Kit) : s.N.Complete := s.complete
local instance growKitRank (s : Kit) : s.N.Ranked := s.ranked
local instance growKitAb (s : Kit) : s.N.Ab := s.ab

namespace Hut
local instance hutLawGrow {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.R.Law := h.law
local instance hutTapesGrow {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : HasTapes h.R := h.tapes
local instance hutMaskGrow {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.L.Masked := h.masked
local instance hutBaseGrow {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.S.Basic := h.basic

open Sheet C09 C09.Raw C09.Raw.Weaver Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable (h : Hut W G a) {I : Type} [Fintype I] (x : NW) (t : I ↪ ℕ) {v : Ind I} {k : ℕ}

/-- Center full exit. -/
def crown (v : Ind I) (k : ℕ) :=
  (cohNuEta W).arr (h.L.shoot (ochre k) (rate.indWidth v x) (initial v.h))

lemma crown_on :
    Arr.On (h.crown x v k) (W.η.ob (h.L.tape (ochre k) (rate.indWidth v x)).obj)
      ((cohNuEta W).ob ((h.kit x).full v k)) := by
  rw [Kit.full, h.window]
  exact (cohNuEta W).arr_on (h.L.shoot_on ..)

lemma crown_mask {l r} (i : Set.Ico l r ⊆ Set.Ico 0 v.h) :
    (Arr.comp ((cohNuEta W).arr ((h.kit x).project v k l r)) (h.crown x v k)).ker =
      h.L.mask (ochre k) (rate.indWidth v x) l r := by
  rw [crown, h.project x v k i,
    ← (cohNuEta W).arr_compT ((h.L.shoot_on ..).tgt.trans (h.L.move_on ..).src.symm),
    h.L.move_shoot (P := initial v.h) (Q := ⟨l,r⟩) _ _ _ i,
    h.L.tint_self, Arr.comp_id (h.L.shoot_on ..).src, ← (cohNuEta W).cut_kerT]
  exact h.L.shoot_ker ..

variable {A B : Atom I} (g : AtomGrow A B v k)

lemma removes_pos : Removes (.inr g.pos) (lift x g.e) := by
  constructor
  · rintro (_|i)
    · exact Sum.inl_ne_inr
    · exact fun e => g.ne i (Sum.inr.inj e)
  · rintro (⟨(i|j),_⟩|l) n
    · exact (range_lift_anc ..).mpr ⟨i,rfl⟩
    · exact (range_lift_spr ..).mpr (g.spr j)
    · exact (range_lift_ind ..).mpr ((g.image l).resolve_left (fun e => n (congrArg _ e)))

include g

lemma sec_grow {p : I → Pulse} (hp : ∀ i, (v.ask i).val x = p i) :
    (h.c x t B).sec ((B.leafEdges x).profile G) =
      (h.c x t A).expanded (ochre k) (rate.indWidth v x) ((A.leafEdges x).profile G)
        (fins G (A.probe x p)) := by
  have e : (fun j => (B.leafEdges x).profile G (.inr g.pos) (lift x g.e j)) =
      fins G (A.probe x p) := by
    funext j
    rcases j with (⟨(_|_),_⟩|_) <;>
      simp [fins, lift, Atom.leafEdges, Atom.waves, Atom.probe, g.bg, g.ind, hp]
  have s : (h.c x t B).slot (.inr g.pos) = h.L.tape (ochre k) (rate.indWidth v x) := by
    change h.L.tape (ochre (B.ink g.pos)) (rate.indWidth (B.ind g.pos) x) = _
    rw [g.ink, g.ind]
  rw [(h.c x t B).sec_peel_incident (removes_pos x g), h.pull_lift x t _ g.pres,
    Cloth.fiber, s, e, edge_lift]
  rfl

lemma out_grow :
    (h.c x t B).out (front x B) = h.crown x v k * (h.c x t A).out (front x A) := by
  rw [(h.c x t B).out_peel _ (removes_pos x g), h.pull_lift x t _ g.pres, front_lift]
  change h.crown x (B.ind g.pos) (B.ink g.pos) * (h.c x t A).out _ = _
  rw [g.ind, g.ink]

lemma center_pane :
    (h.c x t B).paneAt (front x B) (.inr g.pos) = (h.kit x).full v k := by
  rw [h.pane_ind, g.ind, g.ink]

lemma apart_grow :
    ((h.kit x).full v k).Apart ((h.kit x).board t A) := by
  have e : ((h.c x t B).paneAt (front x B) (.inr g.pos)).Apart
      (((h.c x t B).pull (lift x g.e)).canopy (front x B ∘ lift x g.e)) := by
    apply Ob.apart_ten
    intro i _
    exact (h.c x t B).apart_pane _ ((removes_pos x g).1 i).symm
  rw [h.center_pane x t g, h.pull_lift x t _ g.pres, front_lift, h.canopy] at e
  exact e

lemma board_grow :
    (h.kit x).board t B = (h.kit x).board t A * (h.kit x).full v k := by
  rw [← h.canopy, Cloth.canopy_peel _ _ (removes_pos x g), h.center_pane x t g,
    h.pull_lift x t _ g.pres, front_lift, h.canopy]
  exact (h.apart_grow x t g).eq

set_option maxHeartbeats 850000 in
lemma pressure {ι : Type} [Fintype ι]
    (r : I → Pulse) (hr : ∀ i, (v.ask i).val x = r i)
    (Y : (cohN W).Ob) (p : Pens ι (cohN W).Cut)
    (ht : ∀ i, p.tgt i ≤ ((fun b : (cohN W).Ob => b * Y) ((h.kit x).board t A)).full)
    {lo : ι → ℝ} (hl : ∀ i, 0 ≤ lo i) (hw : ∀ i, 0 ≤ p.w i)
    (hu : ∀ i, lo i + p.w i ≤ v.h)
    (hd : Pairwise fun i j => Disjoint (Set.Ico (lo i) (lo i + p.w i))
          (Set.Ico (lo j) (lo j + p.w j))) :
    ((W.D ((fun b : (cohN W).Ob => b * Y) ((h.kit x).board t A)).val).restrict
        (· ≤ h.q x t A r * ((cohNuEta W).ob Y).full)).P
        (p.map (cohNuEta W).cut) (v.b + h.room.due x r) =
      len ((h.kit x).trial ((h.kit x).board t A) Y v k ((h.kit x).atom t B) p lo) := by
  let up := fun i => lo i + p.w i
  have cost : p.map (cohNuEta W).cut = fees lo up ((cohNuEta W).cut ∘ p.tgt) := by
    unfold Pens.map fees up
    congr 1
    funext i
    simp [hw]
  have strike : v.b + h.room.due x r = rate.indWidth v x := by
    change v.b + ∑ i, toll x (r i) = _
    simp [Fees.indWidth, rate, hr]
  rw [cost, strike, h.q_map, asked]
  refine (h.c x t A).expanded_pressure (P := fins G (A.probe x r))
    (X := (h.kit x).full v k) (B := (h.kit x).board t A) (Y := Y)
    (E := (A.leafEdges x).profile G) (C := (h.kit x).atom t B)
    (Z := fun i => (h.kit x).window v k (lo i) (up i))
    (V := p.tgt) (g := (h.c x t A).out (front x A))
    (fun i => Packet.lsc_profile _ _) hd (h.apart_grow x t g)
    (h.crown_on x) ?_ (h.loss x t A) ?_ ?_ ?_
    (q := fun i => (h.kit x).project v k (lo i) (up i))
    (fun i => (h.plugLaw x).exit_on ..)
    (fun i => h.crown_mask x (Set.Ico_subset_Ico (hl i) (hu i))) ht
  · rw [← h.canopy]
    exact (h.c x t A).out_integral _
  · rw [← h.out_grow x t g, ← h.sec_grow x t g hr]
    exact h.loss x t B
  · erw [← h.board_grow x t g]
    exact h.atom_le x t B
  · rw [← h.out_grow x t g, ← h.sec_grow x t g hr, h.atom, h.q_map, h.asked_zero]

omit g in
lemma trialLaw : h.room.TrialLaw where
  query_pressure x t _ _ _ _ g := h.pressure x t g

end Hut
end Conjectures.Bsd.SpineP677.C10

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion

namespace Finset
variable {ι : Type*} {M : Type*} [Monoid M]

lemma ten_slot [DecidableEq ι] {S : Finset ι} {g : ι → M} (i : ι) (hi : i ∈ S)
    (hc : Pairwise fun i j => Commute (g i) (g j)) :
    S.ten g = g i * (S.filter (· ≠ i)).ten g := by
  have he : insert i (S.filter (· ≠ i)) = S := by
    ext j
    by_cases h : j = i
    · simp [h, hi]
    · simp [h]
  conv => lhs; rw [← he]
  exact ten_insert (by simp) (fun _ _ _ _ h => hc h)

lemma ten_univ_slot [DecidableEq ι] [Fintype ι] {g : ι → M} (i : ι)
    (hc : Pairwise fun i j => Commute (g i) (g j)) :
    univ.ten g = g i * (univ.filter (· ≠ i)).ten g :=
  ten_slot i (mem_univ _) hc

end Finset

open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SpineP677.C09.Raw.Weaver
open Conjectures.Bsd.PatchC09C13Faithful (finTen)
namespace Conjectures.Bsd.SpineP677.C10
local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance slotKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance slotKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance slotKitLen (s : Kit) : s.N.Length := s.length
local instance slotKitTag (s : Kit) : s.N.Tag := s.tag
local instance slotKitComp (s : Kit) : s.N.Complete := s.complete
local instance slotKitRank (s : Kit) : s.N.Ranked := s.ranked
local instance slotKitAb (s : Kit) : s.N.Ab := s.ab

namespace Kit
variable (s : Kit) {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)
def trayProject (l r : A.K → ℝ) : s.N.Arr :=
  Finset.univ.ten fun k => s.project (A.ind k) (A.ink k) (l k) (r k)
def pinProject (P : Pins I) (c : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Arr :=
  Finset.univ.ten fun j => s.exit (.spr (c j)) (s.sprPlug P j 1) (s.sprPlug P j (r j))

variable {s} (p : s.PlugLaw)
include p
theorem ind_anc (k : ℕ) (v) : (s.plug (.ind k) v).Apart (s.anc t) :=
  Ob.apart_ten fun _ _ => p.plug_apart (by simp)
theorem ind_plate (k : ℕ) (v) : (s.plug (.ind k) v).Apart (s.plate A.spr A.tint) :=
  Ob.apart_ten fun _ _ => p.plug_apart (by simp)
theorem spr_anc (q : Shade) (v) : (s.plug (.spr q) v).Apart (s.anc t) :=
  Ob.apart_ten fun _ _ => p.plug_apart (by simp)
theorem exit_comm {c d : Hue} {v w y z : Plug} (e : c ≠ d) :
    Commute (s.exit c v w) (s.exit d y z) := by
  apply Arr.commute_of_apart
  · rw [(p.exit_on ..).src, (p.exit_on ..).src]
    exact p.plug_apart e
  · rw [(p.exit_on ..).tgt, (p.exit_on ..).tgt]
    exact p.plug_apart e

theorem trayProject_self :
    s.trayProject A 0 (fun k => (A.ind k).h) = (s.tray A).id := by
  rw [trayProject, tray, show @finTen A.K s.N.Ob _ = Finset.ten from rfl, Ob.id_ten]
  exact Finset.ten_congr' fun i _ => p.exit_self ..
theorem pinProject_self (P : Pins I) (c : P.J ↪ Shade) :
    s.pinProject P c 1 = (s.plate P c).id := by
  rw [pinProject, plate, pinWindows, show @finTen P.J s.N.Ob _ = Finset.ten from rfl, Ob.id_ten]
  exact Finset.ten_congr' fun j _ => p.exit_self ..

theorem exitInd_trayProject (k : A.K) (l r : A.K → ℝ)
    (h : ∀ i, i ≠ k → l i = 0 ∧ r i = (A.ind i).h) :
    s.exitInd t A k (l k) (r k) =
      (s.anc t).id * ((s.plate A.spr A.tint).id * s.trayProject A l r) := by
  have pr : s.trayProject A l r =
      s.project (A.ind k) (A.ink k) (l k) (r k) *
      (s.trayOn A (Finset.univ.filter (· ≠ k))).id := by
    unfold trayProject
    rw [Finset.ten_univ_slot k]
    · apply congrArg
      rw [trayOn, show @finTen A.K s.N.Ob _ = Finset.ten from rfl, Ob.id_ten]
      refine Finset.ten_congr' fun i hi => ?_
      obtain ⟨hl,hr⟩ := h i (Finset.mem_filter.mp hi).2
      rw [hl,hr]
      exact p.exit_self ..
    · exact fun i j n => exit_comm p (show Hue.ind (A.ink i) ≠ Hue.ind (A.ink j) by simpa using n)
  rw [exitInd, Ob.id_mul, Ob.id_mul, pr, Commute.left_comm, Commute.left_comm _ (s.trayOn A _).id]
  all_goals
    apply Arr.commute_of_apart <;> unfold project <;>
      simp only [(p.exit_on ..).src, (p.exit_on ..).tgt, Ob.src_id, Ob.tgt_id]
  all_goals first | exact ind_anc t p _ _ | exact ind_plate A p _ _

theorem exitSpr_pinProject (j : A.spr.J) (r : A.spr.J → ℝ) (h : ∀ i, i ≠ j → r i = 1) :
    s.exitSpr t A j (r j) =
      (s.anc t).id * (s.pinProject A.spr A.tint r * (s.tray A).id) := by
  have pr : s.pinProject A.spr A.tint r =
      s.exit (.spr (A.tint j)) (s.sprPlug A.spr j 1) (s.sprPlug A.spr j (r j)) *
      (s.plateOn A.spr A.tint (Finset.univ.filter (· ≠ j))).id := by
    unfold pinProject
    rw [Finset.ten_univ_slot j]
    · apply congrArg
      rw [plateOn, show @finTen A.spr.J s.N.Ob _ = Finset.ten from rfl, Ob.id_ten]
      refine Finset.ten_congr' fun i hi => ?_
      rw [h i (Finset.mem_filter.mp hi).2]
      exact p.exit_self ..
    · exact fun i k n => exit_comm p (show Hue.spr (A.tint i) ≠ Hue.spr (A.tint k) by simpa using n)
  rw [exitSpr, Ob.id_mul, Ob.id_mul, pr, Commute.left_comm, mul_assoc]
  apply Arr.commute_of_apart
  · rw [(p.exit_on ..).src, Ob.src_id]; exact spr_anc t p _ _
  · rw [(p.exit_on ..).tgt, Ob.tgt_id]; exact spr_anc t p _ _
end Kit

/- C10/Foliage/ExitRank -/
namespace Hut
local instance exitLaw {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.R.Law := h.law
local instance exitTapes {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : HasTapes h.R := h.tapes
local instance exitMask {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.L.Masked := h.masked
local instance exitBase {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.S.Basic := h.basic

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet C09 C09.Raw C09.Raw.Weaver
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {I : Type} [Fintype I] (h : Hut W G a) (x : NW) (t : I ↪ ℕ) (A : Atom I)

private theorem transfer_general {L : Weaver W G} [L.Ready] [L.Masked]
    {J : Type} [Finite J] (c : L.Cloth J) (F P : J → Portion)
    (hp : ∀ i, (P i).seg ⊆ (F i).seg) (B : Edges J Packet)
    (C : (cohN W).Cut) (l : C ≤ (c.canopy F).full)
    (hc : (cohNuEta W).cut C = (c.out F).map (c.sec (B.profile G)))
    (hz : c.loss F B = 0) :
    len (C ⊓ (c.transfer F P c.color).ker) = c.loss P B := by
  have k : (c.transfer F P c.color).ker ≤ (c.canopy F).full := by
    rw [← (c.transfer_on F P c.color).src]
    exact Arr.ker_le_full _
  have hsec : c.sec (B.profile G) ≤ (c.out F).src.full := by
    rw [(c.out_on F).src]
    exact c.sec_le _
  have mid := (c.out_on F).tgt.trans ((cohNuEta W).arr_on (c.transfer_on F P c.color)).src.symm
  unfold Cloth.loss at hz ⊢
  rw [← Coh.etaN_len (W := W) (inf_le_left.trans l), (cohNuEta W).cut_infT l k,
    hc, (cohNuEta W).cut_kerT, ← c.transfer_out_same _ _ hp, Arr.dropLen_comp hsec mid, hz, zero_add]
  rfl

lemma transfer_len (P : A.Leaf x.n → Portion)
    (hp : ∀ i, (P i).seg ⊆ (front x A i).seg) :
    len ((h.kit x).atom t A ⊓
      ((h.c x t A).transfer (front x A) P (h.c x t A).color).ker) =
      (h.c x t A).loss P (A.leafEdges x) := by
  refine transfer_general (h.c x t A) (front x A) P hp (A.leafEdges x)
    ((h.kit x).atom t A) ?_ ?_ (h.loss x t A)
  · exact (h.q_clear x t A).nCut_le
  · exact (h.atom x t A).trans ((h.q_map x t A 0).trans
      (congrArg (fun U => ((h.c x t A).out (front x A)).map U) (h.asked_zero x t A)))

private def windows (a' : ℕ) (r : A.spr.J → ℝ) (l u : A.K → ℝ) : A.Leaf x.n → Portion
  | .inl (.inl _, _) => initial 1
  | .inl (.inr j, i) => Foliage.slice a' (r j) i
  | .inr k => ⟨l k, u k⟩

private lemma windows_len (r : A.spr.J → ℝ) (l u : A.K → ℝ)
    (hr : ∀ j, r j ∈ Set.Ioc (0 : ℝ) 1)
    (hk : ∀ k, Set.Ico (l k) (u k) ⊆ Set.Ico 0 (A.ind k).h) :
    len ((h.kit x).atom t A ⊓ (((h.kit x).anc t).id *
      ((h.kit x).pinProject A.spr A.tint r * (h.kit x).trayProject A l u)).ker) =
      (h.c x t A).loss (windows x A a r l u) (A.leafEdges x) := by
  rw [← h.transfer_len]
  · congr 3
    symm
    rw [Cloth.transfer, flatten_all ((h.c x t A).commute_shift ..), Kit.anc, show @finTen I (h.kit x).N.Ob _ = Finset.ten from rfl, Ob.id_ten]
    refine congrArg₂ _ (Finset.ten_congr rfl fun i _ => ?_)
      (congrArg₂ _ (Finset.ten_congr rfl fun j _ => ?_) (Finset.ten_congr rfl fun k _ => ?_))
    · rw [← (h.plugLaw x).exit_self]
      change _ = Foliage.go h.L a x _ _ .anc .anc
      rw [Foliage.go, ite_eq_left (PlugTo.refl _)]
      rfl
    · change _ = Foliage.go h.L a x _ _ (.spr _ 1) (.spr _ (r j))
      rw [Foliage.go, ite_eq_left (PlugTo.spr (hr j).1 (hr j).2 le_rfl)]
      refine Finset.ten_congr rfl fun k _ => ?_
      rw [Foliage.shape, Foliage.slice_one]
      rfl
    · rw [h.project x _ _ (hk k)]
      rfl
  · rintro (⟨(_|j),k⟩|i)
    · exact le_rfl
    · exact Set.Ico_subset_Ico_right (Sweep.length_le_one a (min_le_right (r j) 1) k)
    · exact hk i

lemma ker_volume (k : A.K) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ (A.ind k).h) :
    len ((h.kit x).atom t A ⊓ ((h.kit x).exitInd t A k l u).ker) =
      h.S.v (A.leafEdges x) (A.leafWidths x 0 - atOne (.inr k) (u-l)) := by
  let b := fun i => if i = k then l else 0
  let d := fun i => if i = k then u else (A.ind i).h
  let P := windows x A a (fun _ => 1) b d
  have e : len ((h.kit x).atom t A ⊓ ((h.kit x).exitInd t A k l u).ker) =
      (h.c x t A).loss P (A.leafEdges x) := by
    rw [← show b k = l by simp [b], ← show d k = u by simp [d],
      Kit.exitInd_trayProject t A (h.plugLaw x) k b d (fun i ne => by simp [b,d,ne]),
      ← Kit.pinProject_self (h.plugLaw x) A.spr A.tint]
    exact h.windows_len x t A 1 b d (fun _ => ⟨zero_lt_one, le_rfl⟩) (by
      intro i; by_cases a : i = k
      · subst i; simpa [b,d] using Set.Ico_subset_Ico hl hu
      · simp [b,d,a])
  let z : A.Leaf x.n := .inr k
  let f := Function.Embedding.subtype (· ≠ z)
  let w := (stem x A).codRestrict {i | i ≠ z} (fun _ => Sum.inl_ne_inr)
  have eq : P ∘ f = front x A ∘ f := by
    ext1 y
    change P y.val = front x A y.val
    rcases y with ⟨(⟨(_|_), _⟩|i), ne⟩
    · rfl
    · exact Foliage.slice_one ..
    · have : i ≠ k := fun e => ne (congrArg _ e)
      simp [P, windows, front, b, d, this, initial]
  have c := (h.c x t A).loss_peel P (A.leafEdges x) h.short (removesSubtype z)
  have v := (h.c x t A |>.pull f).loss_zero _ _ h.short
    ((h.covers x t A).pull f w (fun _ => rfl))
  dsimp only at c
  rw [eq, v, mul_zero, add_zero, show (h.c x t A).width - (A.leafEdges x).fee = A.leafWidths x 0 from width_net x A,
    show (P z).size = u-l by simp [P,z,windows,b,d,Portion.size,hlu]] at c
  exact e.trans (le_antisymm c.2 c.1)

variable (q : A.spr.J)

private def stay (m : ℕ) : A.remain x.n q m ↪ A.Leaf x.n := .subtype _

private lemma stay_width (m) :
    ((h.c x t A).pull (stay x A q m)).width -
        ((A.leafEdges x).submatrix (stay x A q m)).fee ≤
      A.leafCap x.n ∘ Subtype.val := by
  let B := A.leafEdges x
  let S := A.remain x.n q m
  let f := stay x A q m
  have e (i : S) (z : ∀ k, B (.inl (.inr q, k)) i = 0) :
      (h.c x t A).width i - (B.submatrix f).fee i = A.leafWidths x 0 i := by
    change width x A i - _ = _
    rw [← width_net x A, Pi.sub_apply]
    congr 1
    rw [Edges.fee_eq, Edges.fee_eq]
    have v : ∑ j : {z // z ∉ S}, (B j i).mass = 0 := by
      refine Finset.sum_eq_zero ?_
      rintro ⟨j, hj⟩ _
      have : ¬ ∀ k, j = .inl (.inr q, k) → k.val < m := hj
      push Not at this
      obtain ⟨k, rfl, _⟩ := this
      simp [z]
    have w := Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun j => (B j i).mass)
    rw [v, add_zero] at w
    exact w
  intro i
  change (h.c x t A).width i - (B.submatrix f).fee i ≤ A.leafCap x.n i
  rcases i with ⟨(⟨(_|_),_⟩|_),_⟩
  · exact sub_le_self 1 ((B.submatrix f).fee_nonneg _)
  · rw [e]; exact le_rfl
    simp [B, Atom.leafEdges, Atom.waves]
  · rw [e]; exact le_rfl
    simp [B, Atom.leafEdges, Atom.waves]

omit [Fintype I] in
private lemma removes_stay (i : Fin x.n) :
    ∃ f : A.remain x.n q i.val ↪ A.remain x.n q (i.val+1),
      Removes (A.lastLeaf q i) f ∧
      f.trans (stay x A q (i.val+1)) = stay x A q i.val := by
  refine ⟨⟨fun z => ⟨z.val, fun j e => Nat.lt_succ_of_lt (z.property j e)⟩, ?_⟩, ?_, rfl⟩
  · intro x y e; have v := congrArg Subtype.val e; exact Subtype.ext v
  · constructor
    · intro z e
      exact lt_irrefl _ (z.property i (congrArg Subtype.val e))
    · intro z ne
      refine ⟨⟨z.val, fun j e => ?_⟩, rfl⟩
      have le := Nat.le_of_lt_succ (z.property j e)
      refine lt_of_le_of_ne le fun v => ne ?_
      have : j = i := Fin.ext v
      subst j
      exact Subtype.ext e

private def lost (P : A.Leaf x.n → Portion) (m : ℕ) : ℝ :=
  ((h.c x t A).pull (stay x A q m)).loss (P ∘ stay x A q m)
    ((A.leafEdges x).submatrix (stay x A q m))

private lemma step (P) (i : Fin x.n)
    (hp : (P (.inl (.inr q, i))).size ≤ 1) :
    lost h x t A q P (i.val+1) - lost h x t A q P i.val ≤
      h.S.v ((A.leafEdges x).submatrix Subtype.val)
        (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf q i) (P (.inl (.inr q, i))).size) := by
  let f₁ := stay x A q (i.val+1)
  let c := (h.c x t A).pull f₁
  let B := (A.leafEdges x).submatrix f₁
  obtain ⟨f, rm, e⟩ := removes_stay x A q i
  refine sub_le_iff_le_add.mpr ((c.loss_peel (P ∘ f₁) B h.short rm).2.trans (add_le_add ?_ ?_))
  · exact h.S.v_mono B (sub_le_sub (h.stay_width x t A q _) le_rfl)
  · rw [lost, ← e]
    have r : (c.paneAt (P ∘ f₁) (A.lastLeaf q i)).rk ≤ 1 :=
      (h.L.pane_rank_le ..).trans hp
    exact mul_le_of_le_one_left (Arr.dropLen_nonneg ..) r

lemma ker_sweep {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    len ((h.kit x).atom t A ⊓ ((h.kit x).exitSpr t A q u).ker) ≤
      ∑ i : Fin x.n, h.S.v ((A.leafEdges x).submatrix Subtype.val)
        (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf q i) (Sweep.length a u i)) := by
  let r := fun j => if j = q then u else 1
  let P := windows x A a r 0 (fun k => (A.ind k).h)
  let g := h.lost x t A q P
  have g₀ : g 0 = 0 := by
    let f := stay x A q 0
    let w := (stem x A).codRestrict (A.remain x.n q 0)
      (by intro _ _ e; cases e)
    have e : P ∘ f = front x A ∘ f := by
      ext1 z
      change P z.val = front x A z.val
      rcases z with ⟨(⟨(_|j),i⟩|_),s⟩
      · rfl
      · have : j ≠ q := by rintro rfl; exact (Nat.not_lt_zero _ (s i rfl))
        simp [P, windows, r, this, front]
      · rfl
    unfold g lost
    rw [e]
    exact ((h.c x t A).pull f).loss_zero _ _ h.short
      ((h.covers x t A).pull f w (fun _ => rfl))
  calc
    _ = (h.c x t A).loss P (A.leafEdges x) := by
      rw [← show r q = u by simp [r], Kit.exitSpr_pinProject t A (h.plugLaw x) q r
        (by simp [r]; grind), ← Kit.trayProject_self A (h.plugLaw x)]
      apply h.windows_len
      · intro j; unfold r; split
        · exact hu
        · exact ⟨zero_lt_one, le_rfl⟩
      · exact fun _ => le_rfl
    _ = g x.n := (h.c x t A).loss_reindex P _ (f := stay x A q x.n)
      (fun z => ⟨⟨z, fun i _ => i.isLt⟩, rfl⟩)
    _ = ∑ i : Fin x.n, (g (i.val+1) - g i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i), Finset.sum_range_sub, g₀,
        sub_zero]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have size : (P (.inl (.inr q, i))).size = Sweep.length a u i := by
        simp [P, windows, r, Foliage.slice, min_eq_left hu.2,
          size_initial (Sweep.length_pos a u i).le]
      rw [← size]
      exact step h x t A q P i (size.trans_le (Sweep.length_le_one a hu.2 i))

end Hut
end Conjectures.Bsd.SpineP677.C10

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion


/- C10/Foliage/Passive -/

open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SpineP677.C09.Raw.Weaver
open Conjectures.Bsd.PatchC09C13Faithful (finTen)
namespace Conjectures.Bsd.SpineP677.C10
local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance passKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance passKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance passKitLen (s : Kit) : s.N.Length := s.length
local instance passKitTag (s : Kit) : s.N.Tag := s.tag
local instance passKitComp (s : Kit) : s.N.Complete := s.complete
local instance passKitRank (s : Kit) : s.N.Ranked := s.ranked
local instance passKitAb (s : Kit) : s.N.Ab := s.ab

namespace Hut
local instance hutLawPass {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.R.Law := h.law
local instance hutTapesPass {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : HasTapes h.R := h.tapes
local instance hutMaskPass {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.L.Masked := h.masked
local instance hutBasePass {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.S.Basic := h.basic

open Sheet C09 C09.Raw C09.Raw.Weaver Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
open Conjectures.Bsd.RadcomMegaC07C08.KernelExt (ProfileBox rect)
open Filter Topology

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}

private lemma grille_of (s : Kit) {Y Z : s.N.Ob} {D : s.N.Cut} (d : D ≤ Y.full * Z.full)
    (h : ∀ X ≤ Y.full * Z.full,
      (∀ U, s.Grid Y Z U → D ≤ U → X ≤ U) → X ≤ D) :
    s.Grille Y Z D where
  le := d
  approx ε hp := by
    let f := fun i : {U // s.Grid Y Z U ∧ D ≤ U} => i.val
    let V := Y.full * Z.full
    have e : meets V f = D := by
      apply le_antisymm (h _ (meets_le_self ..)
        (fun U g l => meets_le V f ⟨U,g,l⟩))
      exact le_meets d fun i => i.property.2
    have t := (tendsto_meetsFin V f).len
    rw [e] at t
    obtain ⟨ss,k⟩ := (t.eventually (gt_mem_nhds (lt_add_of_pos_right _ hp))).exists
    refine ⟨_, ?_, e.ge.trans (meets_le_meetsFin V f ss), k⟩
    have g : s.Grid Y Z V := by simpa using Kit.Grid.cross (s := s) (X := Y) (Y := Z) le_rfl le_rfl
    exact pred_meetsFin g (fun i _ _ hz => hz.inf i.property.1)

variable (h : Hut W G a) (x : NW)

lemma passive_cut (k l b b' p) :
    (cohNuEta W).cut ((h.kit x).passive k l b b' p) =
      (h.L.tape (ochre k) b).diag (h.L.tape (ochre l) b') (p.profile G) :=
  (h.L.clear_diag ..).νη_nCut

lemma passive_grille (k l b b' p) :
    (h.kit x).Grille ((h.kit x).passiveWindow k b) ((h.kit x).passiveWindow l b')
      ((h.kit x).passive k l b b' p) := by
  rw [h.passive_window, h.passive_window]
  let Y := h.L.port (ochre k) b
  let Z := h.L.port (ochre l) b'
  have d : (h.kit x).passive k l b b' p ≤ (Y*Z).full := (h.L.clear_diag ..).nCut_le
  apply grille_of (h.kit x)
  · exact d.trans_eq (Ob.full_mul Y Z)
  intro X v j
  have v : X ≤ (Y*Z).full := v.trans_eq (Ob.full_mul Y Z).symm
  erw [← Coh.etaN_le (W := W) v d, h.passive_cut, Kernel.diag, ← h.L.diag_shade]
  letI : Nonempty (ProfileBox (p.profile G)) :=
    ⟨⟨0,0, by intro z y hz _; exact absurd hz (lt_irrefl (0 : ℝ))⟩⟩
  refine le_ciInf ?_
  rintro ⟨F,H,r⟩

  let U := W.nCut Y.val ((h.L.shade (ochre k) b).ker F)
  have u : U ≤ Y.full := (h.L.clear_shade (ochre k) b F).nCut_le
  have eu : (cohNuEta W).cut U = (h.L.shade (ochre k) b).ker F :=
    (h.L.clear_shade ..).νη_nCut
  let V := W.nCut Z.val ((h.L.shade (ochre l) b').ker H)
  have g : V ≤ Z.full := (h.L.clear_shade (ochre l) b' H).nCut_le
  have eg : (cohNuEta W).cut V = (h.L.shade (ochre l) b').ker H :=
    (h.L.clear_shade ..).νη_nCut
  have l₁ : U * Z.full ≤ (Y*Z).full := Cut.mul_le_full u le_rfl
  have l₂ : Y.full * V ≤ (Y*Z).full := Cut.mul_le_full le_rfl g
  have eq : (cohNuEta W).cut (U * Z.full ⊔ Y.full * V) =
      rect (h.L.shade (ochre k) b) (h.L.shade (ochre l) b') F H := by
    rw [(cohNuEta W).cut_sup, W.etaN_mul, W.etaN_mul, (cohNuEta W).cut_fullT, (cohNuEta W).cut_fullT, eu, eg]
    rfl
  rw [← eq, Coh.etaN_le (W := W) v (sup_le l₁ l₂)]
  apply j _ (.cross u g)
  erw [← Coh.etaN_le (W := W) d (sup_le l₁ l₂), h.passive_cut, Kernel.diag, ← h.L.diag_shade, eq]
  exact C08RectAux.diag_le_rect r

omit [W.Core] in
/-- Cutting by a cylinder on untouched slots through an exit that is injective on
the allowed opposite domain. -/
private lemma cyl_map {Y : W.G.Ob} {D : W.G.Cut} (d : D ≤ Y.full) {f : W.G.Arr}
    {S : W.G.Cut} (s : S ≤ f.src.full) (e : f.dropLen S = 0)
    {U : W.G.Cut} (u : U ≤ Y.full * S) :
    (Y.id * f).map (U ⊓ D * f.src.full) =
      (Y.id * f).map U ⊓ D * f.tgt.full := by
  have pre : U ⊓ D * f.src.full = U ⊓ D * S := by
    rw [← inf_eq_left.mpr u, inf_assoc, Cut.mul_inf_mul_cut le_rfl d s le_rfl,
      inf_eq_right.mpr d, inf_eq_left.mpr s, inf_eq_left.mpr u]
  have post : (Y.id * f).map U ≤ Y.full * f.map S :=
    ((Y.id * f).map_mono u).trans_eq (Arr.map_id_mul le_rfl s)
  rw [pre, Arr.map_inf_in _ _ u (mul_le_mul' d le_rfl), Arr.map_id_mul d s,
    ← inf_eq_left.mpr post]
  conv_rhs =>
    rw [inf_assoc, Cut.mul_inf_mul_cut le_rfl d (Arr.map_le_full ..) le_rfl,
      inf_eq_right.mpr d, inf_eq_left.mpr (Arr.map_le_full ..)]
  · rw [inf_eq_left.mpr post]
  · rw [Arr.src_mul, Ob.src_id]
    exact Cut.mul_le_full le_rfl s
  · rw [Arr.dropLen_id_mul _ s, e, mul_zero]

section Pair

variable {L : Weaver W G} [L.Ready] {ι : Type} [Finite ι]
variable (c : L.Cloth ι) {i j : ι}

private lemma sec_pair (n : i ≠ j) (E) :
    c.sec E ≤ (c.fiber i * c.fiber j).full * (c.erase₂ i j).sec (E.submatrix Subtype.val) := by
  let f : {z // z ≠ i ∧ z ≠ j} ↪ {z // z ≠ i} :=
    ⟨fun z => ⟨z.val, z.property.1⟩, by intro _ _ e; apply Subtype.ext; simpa using e⟩
  have r : Removes ⟨j,n.symm⟩ f :=
    ⟨fun z e => z.property.2 (congrArg Subtype.val e),
     fun z ne => ⟨⟨_,z.property,fun e => ne (Subtype.ext e)⟩,rfl⟩⟩
  rw [Ob.full_mul, mul_assoc]
  exact (c.sec_le_peel (removesSubtype i) E).trans
    (mul_le_mul' le_rfl ((c.erase i).sec_le_peel r _))

private lemma cut_edge (n : i ≠ j) (E F : Edges ι (Profile G)) (R : Profile G)
    (z : E i j = 0) (p : F i j = R)
    (g : ∀ k l, (k,l) ≠ (i,j) → (k,l) ≠ (j,i) → F k l = E k l) :
    c.sec F = c.sec E ⊓ c.edge i j R := by
  subst R
  refine le_antisymm (le_inf (c.sec_anti ?_) (c.sec_le_edge F n))
    (c.le_sec.mpr ⟨inf_le_left.trans (c.sec_le E), ?_⟩)
  · intro k l
    by_cases a : (k,l) = (i,j)
    · cases a; rw [z]; exact zero_le
    by_cases b : (k,l) = (j,i)
    · cases b; rw [← E.flip, z, star_zero]; exact zero_le
    exact (g k l a b).ge
  · intro k l t
    by_cases a : (k,l) = (i,j)
    · cases a; exact inf_le_right
    by_cases b : (k,l) = (j,i)
    · cases b; rw [c.edge_flip F t]; exact inf_le_right
    rw [g k l a b]
    exact inf_le_left.trans (c.sec_le_edge E t)

omit [Finite ι] in
private lemma germ_wide (P) (h : c.width i ≤ (P i).size) :
    (cohNuEta W).arr (c.sprout P i) = (c.fiber i).id := by
  rw [Cloth.sprout, L.shoot_full _ _ _ h]
  exact (cohNuEta W).arr_idT _

end Pair

variable {I : Type} [Fintype I] (t : I ↪ ℕ) (A : Atom I)

set_option maxHeartbeats 600000 in
lemma q_plus (i j : A.K) (n : i ≠ j) (z : A.bg i j = 0) (p) :
    h.q x t (A.plusBg (.single i j p)) 0 =
      ((h.c x t A).out (front x A)).map
        ((h.c x t A).sec ((A.leafEdges x).profile G) ⊓
         (h.c x t A).edge (.inr i) (.inr j) (p.profile G)) := by
  let B := A.plusBg (.single i j p)
  have c : (h.c x t B : h.L.Cloth (A.Leaf x.n)) = h.c x t A := by
    refine Cloth.ext _ ?_ ?_
    · ext k; rcases k with (⟨(_|_),_⟩|_) <;> rfl
    funext k; rcases k with (⟨(_|_),_⟩|_) <;> rfl
  have f : (front x B : A.Leaf x.n → Portion) = front x A := by
    funext k; rcases k with _|_ <;> rfl
  have w : (B.waves x : Edges (A.Leaf x.n) _) = A.waves x := by
    apply Edges.ext
    rintro (⟨(_|_),_⟩|_) (⟨(_|_),_⟩|_) <;> rfl
  change h.q x t B 0 = _
  rw [h.q_map, h.asked_zero, f, c]
  congr 1
  apply cut_edge _ (fun e => n (Sum.inr.inj e))
  · simp [Atom.leafEdges, z, Atom.waves]
  · change Packet.profile G ((A.bg i j + Edges.single i j p i j) + 0) = _
    rw [z, Edges.single_self n, zero_add, add_zero]
  · rw [Atom.leafEdges, Atom.leafEdges, w]
    rintro (_|k) (_|l) h₁ h₂
    · rfl
    · rfl
    · rfl
    · have a : ¬ (k = i ∧ l = j) := by simpa using h₁
      have b : ¬ (k = j ∧ l = i) := by simpa using h₂
      change Packet.profile G ((A.bg k l + Edges.single i j p k l) + A.waves x (.inr k) (.inr l)) =
        Packet.profile G (A.bg k l + A.waves x (.inr k) (.inr l))
      rw [Edges.single_apply, ite_eq_right n, ite_eq_right a, ite_eq_right b, add_zero]

variable {i j : A.K}

lemma width_passive (p : IndPassive (A.ind i)) :
    (h.c x t A).width (.inr i) = (A.ind i).b :=
  congrFun (rate.indWidth_passive (v := A.ind i) (funext p.1)) x

lemma pass_wide (p : IndPassive (A.ind i)) :
    (h.c x t A).width (.inr i) ≤ (front x A (.inr i)).size := by
  rw [h.width_passive x t A p, front, p.2, size_initial (A.ind i).nonneg]

private lemma slot_passive (p : IndPassive (A.ind i)) :
    (h.c x t A).slot (.inr i) = h.L.tape (ochre (A.ink i)) (A.ind i).b := by
  rw [Cloth.slot, h.width_passive x t A p]
  rfl

private noncomputable def remaining (i j : A.K) :=
  ((h.c x t A).erase₂ (.inr i) (.inr j)).canopy (front x A ∘ Subtype.val)

private lemma q_passive (n : i ≠ j) (s : IndPassive (A.ind i)) (d : IndPassive (A.ind j))
    (z : A.bg i j = 0) (p) :
    h.q x t (A.plusBg (.single i j p)) 0 =
      h.q x t A 0 ⊓
        (cohNuEta W).cut ((h.kit x).passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p) *
          ((cohNuEta W).ob (h.remaining x t A i j)).full := by
  let c := h.c x t A
  let v : A.Leaf x.n := .inr i
  let w : A.Leaf x.n := .inr j
  have m : v ≠ w := fun e => n (Sum.inr.inj e)
  let r := c.erase₂ v w
  let e := Function.Embedding.subtype (fun k => k ≠ v ∧ k ≠ w)
  let f := r.out (front x A ∘ e)
  let ok := (stem x A).codRestrict {k | k ≠ v ∧ k ≠ w}
    (fun _ => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩)
  have L : f.dropLen (r.sec (((A.leafEdges x).profile G).submatrix e)) = 0 :=
    r.loss_zero (front x A ∘ e) ((A.leafEdges x).submatrix e) h.short ((h.covers x t A).pull e ok (fun _ => rfl))
  rewrite [h.q_plus x t A i j n z, h.q_map, h.asked_zero,
    c.out_pair _ m,
    germ_wide _ _ (h.pass_wide x t A s), germ_wide _ _ (h.pass_wide x t A d),
    ← Ob.id_mul, Cloth.edge, h.passive_cut, ← h.slot_passive x t A s,
    ← h.slot_passive x t A d]
  have sf : r.full = f.src.full := congrArg _ (r.out_on ..).src.symm
  have tf : (cohNuEta W).ob (h.remaining x t A i j) = f.tgt := (r.out_on ..).tgt.symm
  rw [sf, tf]
  apply cyl_map _ _ L (sec_pair c m _)
  · exact c.diag_le ..
  · rw [← sf]; exact r.sec_le _

set_option maxHeartbeats 800000 in
lemma atom_passive (n : i ≠ j) (s : IndPassive (A.ind i)) (d : IndPassive (A.ind j))
    (z : A.bg i j = 0) (p) :
    (h.kit x).atom t (A.plusBg (.single i j p)) =
      (h.kit x).atom t A ⊓ ((h.kit x).anc t).full * (h.kit x).passivePanel A i j p := by
  letI := Classical.propDecidable
  let k := h.kit x
  let Y (i : A.K) := k.full (A.ind i) (A.ink i)
  let U := k.passive (A.ink i) (A.ink j) (A.ind i).b (A.ind j).b p
  have u : U ≤ (Y i * Y j).full := by
    unfold Y
    have eq (j : A.K) (p : IndPassive (A.ind j)) :
        k.full (A.ind j) (A.ink j) = k.passiveWindow (A.ink j) (A.ind j).b := by
      unfold Kit.full Kit.window Fees.indPlug Kit.passiveWindow PlugPassive
      rw [p.2, Fees.indWidth_passive _ (v := A.ind j) (funext p.1)]
    rw [eq i s, eq j d, Ob.full_mul]
    exact (h.passive_grille ..).le
  apply h.eq_atom
  · exact inf_le_left.trans (h.atom_le x t A)
  have view : h.remaining x t A i j =
      k.anc t * (k.plate A.spr A.tint * k.trayOn A (Finset.univ.filter fun m => m ≠ i ∧ m ≠ j)) := by
    unfold remaining
    apply h.canopy_pull
    all_goals simp
  have bnd : (k.anc t).full * k.passivePanel A i j p ≤ (k.board t A).full := by
    have pair : k.board t A = Y i * Y j *
        (k.anc t * (k.plate A.spr A.tint * k.trayOn A (Finset.univ.filter fun m => m ≠ i ∧ m ≠ j))) := by
      have l := (h.c x t A).canopy_pair (front x A) (i := .inr i) (j := .inr j)
        (fun e => n (Sum.inr.inj e))
      rw [h.pane_ind, h.pane_ind, h.canopy] at l
      rw [← view]
      exact l
    rw [pair]
    have a := (Kit.ind_anc t (h.plugLaw x) (A.ink i) ((h.kit x).indPlug (A.ind i) 0 (A.ind i).h)).mul_left
      (Kit.ind_anc t (h.plugLaw x) (A.ink j) ((h.kit x).indPlug (A.ind j) 0 (A.ind j).h))
    have b := (Kit.ind_plate A (h.plugLaw x) (A.ink i) ((h.kit x).indPlug (A.ind i) 0 (A.ind i).h)).mul_left
      (Kit.ind_plate A (h.plugLaw x) (A.ink j) ((h.kit x).indPlug (A.ind j) 0 (A.ind j).h))
    have a' : (Y i * Y j).Apart (k.anc t) := a
    have b' : (Y i * Y j).Apart (k.plate A.spr A.tint) := b
    rw [a'.commute.left_comm, b'.commute.left_comm]
    exact Cut.mul_le_full le_rfl (Cut.mul_le_full le_rfl (Cut.mul_le_full u le_rfl))
  erw [(cohNuEta W).cut_infT (h.atom_le x t A) bnd, h.atom, h.q_passive x t A n s d z]
  · let Z := k.trayOn A (Finset.univ.filter fun m => m ≠ i ∧ m ≠ j)
    let P := k.plate A.spr A.tint
    have a : (Y i * Y j).Apart (k.anc t) := by exact (Kit.ind_anc t (h.plugLaw x) _ _).mul_left (Kit.ind_anc t (h.plugLaw x) _ _)
    have b : (Y i * Y j).Apart P := by exact (Kit.ind_plate A (h.plugLaw x) _ _).mul_left (Kit.ind_plate A (h.plugLaw x) _ _)
    have e : h.remaining x t A i j = k.anc t * (P * Z) := view
    erw [← (cohNuEta W).cut_fullT, ← W.etaN_mul, e, Ob.full_mul, Ob.full_mul]
    erw [(a.commute_cut u le_rfl).left_comm, (b.commute_cut u le_rfl).left_comm]
    rfl


lemma atomLaw : (h.kit x).AtomLaw where
  toPlugLaw := h.plugLaw x
  atom_le := h.atom_le x
  atom_free := fun t A hm hv => h.atom_free x t hm (fun k => funext (hv k))
  atom_emb := fun u _ he => h.atom_emb x u _ he
  atom_iso := fun t u _ g he => h.atom_iso x t u _ g he
  atom_split := fun u _ _ s he he' => h.atom_split x u _ _ s he he'
  passive_grille := h.passive_grille x
  atom_passive := h.atom_passive x

lemma stable (y : NW) (k b) : (h.kit x).passiveWindow k b = (h.kit y).passiveWindow k b := by
  rw [h.passive_window, h.passive_window]

end Hut
end Conjectures.Bsd.SpineP677.C10

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SpineP677.C09
open scoped Classical Quaternion


/- C10/Foliage/Code -/
namespace Conjectures.Bsd.SeedC08
open Sheet Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Core] {G : QGroup}

lemma CoreAction.Orbit.ten {Φ : CoreAction W G} [Φ.Basic] {ι : Type*}
    {A : ι → W.C.Ob} {x : ι → Z G → W.G.Cut} {s : Finset ι}
    (h : ∀ i ∈ s, Φ.Orbit (A i) (x i)) :
    Φ.Orbit (s.ten A) (fun z => s.ten fun i => x i z) := by
  have e : s.ten x = (fun z => s.ten fun i => x i z) := by
    funext z
    exact Finset.map_ten' (· z) rfl (fun _ _ => rfl) s x
  rw [← e]
  exact Finset.ten_induction₂ Φ.Orbit (fun _ _ _ _ => CoreAction.Orbit.mul)
    (W.clear_one.orbit Φ) h

end Conjectures.Bsd.SeedC08

namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth
variable {W : Coh} [W.Core] {G : QGroup}
lemma orbit_kernels [Conjectures.Bsd.SeedC03.C08.CoreTheory] {L : Weaver W G}
    {R : Rotor W G} [R.Law] {ι : Type} [Finite ι]
    (c : L.Cloth ι) (h : L.Normal R) (F : ι → Profile G) :
    R.action.Orbit c.obj (fun z => c.kernels fun i => (F i).rt z) := by
  refine CoreAction.Orbit.ten (x := fun i z => (c.slot i).ker ((F i).rt z)) fun i _ => ?_
  have t : (c.slot i).Input R := (h.normal ..).toInput
  simpa only [← t.tr_ker] using (t.core (F i)).orbit

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Cloth
namespace Conjectures.Bsd.SpineP677.C09.Pulse
lemma rt_one {G : QGroup} (p : Pulse) : p.rt (1 : Z G) = p := by
  by_cases hp : p = 0
  · rw [hp, zero_rt]
  apply Pulse.ext
  · simp [q_rt]
  · rw [offset_rt hp]; simp
end Conjectures.Bsd.SpineP677.C09.Pulse

open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SpineP677.C09.Raw.Weaver
open Conjectures.Bsd.PatchC09C13Faithful (finTen)
namespace Conjectures.Bsd.SpineP677.C10
local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance queryKitTen (s : Kit) : s.N.Tensor := s.tensor
local instance queryKitRect (s : Kit) : s.N.Rectangle := s.rectangle
local instance queryKitLen (s : Kit) : s.N.Length := s.length
local instance queryKitTag (s : Kit) : s.N.Tag := s.tag
local instance queryKitComp (s : Kit) : s.N.Complete := s.complete
local instance queryKitRank (s : Kit) : s.N.Ranked := s.ranked
local instance queryKitAb (s : Kit) : s.N.Ab := s.ab

namespace Hut
open Filter Topology
variable {W : Coh} [W.Core] {G : QGroup}
local instance hutLawQuery {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.R.Law := h.law
local instance hutTapesQuery {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : HasTapes h.R := h.tapes
local instance hutMaskQuery {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.L.Masked := h.masked
local instance hutBaseQuery {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (h : Hut W G a) : h.S.Basic := h.basic

variable {a : ℕ} (h : Hut W G a) {I : Type} [Fintype I]
variable (x : NW) (t : I ↪ ℕ) (A : Atom I) (p : I → Pulse)

omit [Fintype I] in
lemma fins_rt (z : Z G) :
    fins G (A.probe x fun i => (p i).rt z) =
      fun i => (fins G (A.probe x p) i).rt z := by
  funext i
  rcases i with (⟨(i|j),k⟩|k) <;>
    simp [fins, Atom.probe, NW.indPacket_rt, Packet.profile_rt]

lemma orbit [Conjectures.Bsd.SeedC03.C08.CoreTheory] :
    h.R.action.Orbit ((h.kit x).board t A).val
      (fun z => h.q x t A fun i => (p i).rt z) := by
  erw [← h.canopy]
  simp only [q, Cloth.qsec, fins_rt]
  exact (((h.c x t A).clear_sec _).orbit _ |>.inf
    ((h.c x t A).orbit_kernels h.link.toNormal _)).map
    ((h.c x t A).out_integral _) ((h.c x t A).canopy (front x A)).property

lemma reg_asked : W.Reg (h.c x t A).obj (h.asked x t A p) :=
  (h.c x t A).reg_field h.link _ (h.S.fins_regular _)

lemma reg_q : W.Reg ((h.kit x).board t A).val (h.q x t A p) := by
  erw [← h.canopy]
  exact ((h.c x t A).out_integral _).reg_map (h.reg_asked ..)

lemma q_le : h.q x t A p ≤ (cohNuEta W).cut ((h.kit x).atom t A) := by
  rw [h.atom, h.q_map, h.q_map]
  exact Arr.map_mono _ (h.asked_le ..)

lemma queryLaw [Conjectures.Bsd.SeedC03.C08.CoreTheory] : h.room.QueryLaw where
  atoms := h.atomLaw
  toll_nonneg := toll_nonneg
  toll_zero := toll_zero
  toll_rt := toll_rt
  indFee_eq _ _ := rfl
  query_le := h.q_le
  query_zero x t A := (h.atom x t A).symm
  query_code x t A p :=
    ⟨⟨_, h.orbit x t A p, by simp [Pulse.rt_one]⟩, h.reg_q ..⟩
  query_tr x t A p := (h.orbit x t A p).tr_eq (by simp [Pulse.rt_one])
  query_emb x u p := h.q_emb x u _ p
  query_iso x t u p := h.q_iso x t u _ p
  query_split x u p := h.q_split x u _ _ p

variable [W.Scaled] 

lemma deg_asked {c : ℝ}
    (hc : ∀ u, 0 ≤ u →
      h.S.probeLoss (A.leafEdges x) (A.leafWidths x p) (A.probe x p) u ≤ c) :
    -c ≤ W.deg (h.c x t A).obj (h.asked x t A p) + h.room.due x p * len (h.asked x t A p) := by
  rw [← sub_le_iff_le_add]
  apply ge_of_tendsto ((h.c x t A).neutral.bundle.tendsto_cap_sub (h.reg_asked ..))
  filter_upwards [eventually_ge_atTop (h.room.due x p)] with y hy
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ y = u + h.room.due x p :=
    ⟨_, sub_nonneg.mpr hy, (sub_add_cancel ..).symm⟩
  rw [h.cap_asked, h.len_asked]
  have := hc u hu
  unfold C09.Raw.Sky.probeLoss at this
  linarith

lemma deg_q {c : ℝ}
    (hc : ∀ u, 0 ≤ u →
      h.S.probeLoss (A.leafEdges x) (A.leafWidths x p) (A.probe x p) u ≤ c) :
    -c ≤ W.deg ((h.kit x).board t A).val (h.q x t A p) + h.room.due x p * len (h.q x t A p) := by
  erw [h.len_q, ← h.canopy]
  exact (h.deg_asked x t A p hc).trans (add_le_add_left
    ((h.c x t A).neutral.le_deg_map (h.reg_asked ..) ((h.c x t A).out_integral _)) _)

lemma rounded : h.room.Rounded where
  query_volume x t A p := (h.len_q ..).trans (h.len_asked x t A p)
  query_deg x t A p := h.deg_q x t A p
  ker_volume := h.ker_volume
  ker_sweep := h.ker_sweep

end Hut
end Conjectures.Bsd.SpineP677.C10

/- C10/Foliage/Service -/
namespace Conjectures.Bsd.SpineP677.C10
open C09 C09.Raw C09.Raw.Weaver

local instance leafCore : Conjectures.Bsd.SeedC03.C08.CoreTheory := optimizer_core

private theorem Hut.actual {W : Coh} [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
    (h : Hut W G a) : h.room.Actual where
  toQueryLaw := h.queryLaw
  toTrialLaw := h.trialLaw
  toRounded := h.rounded
  stable := h.stable
  diag _ _ _ _ _ _ _ := rfl

theorem Room.leafService : Room.LeafService where
  actual {W} _ _ {G} _ {a} R _ _ L _ S _ link :=
    let h : Hut W G a := { R, L, S, link, short := Cloth.shortening link }
    ⟨h.room, rfl, rfl, h.actual⟩

end Conjectures.Bsd.SpineP677.C10

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.SeedC04 (EvalTheory)
theorem roomTask_of_pan_nsat
    (pan : ∀ [EvalTheory] [UPTheory], Coh.Pan.Theory)
    (nsat : ∀ [EvalTheory] [UPTheory], Coh.NSatTheory) :
    SpineP677.RoomTask :=
  roomTask_of_pan_nsat_leaf pan nsat SpineP677.C10.Room.leafService
end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks

open Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

/-- A single power over the naturals suffices for the simultaneous absorber.
    All approximants have rank one, so their slopes are uniformly integrable. -/
theorem absorption_of_powers
    (powers : ∀ [UPTheory] (W : Coh) [W.Core] [Monster W],
      ∃ (V : Coh) (_ : V.Core) (up : UPBundle (Ultrafilter.of (atTop : Filter ℕ)) (fun _ => W.G))
        (L : Ultra (Ultrafilter.of (atTop : Filter ℕ)) (fun _ => W) V up), L.BundleLaws ∧ Nonempty (Const L)) : Absorption := by
  intro up W _ _ G R _ A ha wa
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hr : Tendsto (fun j : ℕ => 1 - ((j:ℝ)+1)⁻¹) U (𝓝 1) := by
    have hn : Tendsto (fun j : ℕ => (j:ℝ)) U atTop :=
      tendsto_natCast_atTop_atTop.mono_left hu
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_atTop_add_const_right _ 1 hn).inv_tendsto_atTop)
  obtain ⟨X,n,w,e⟩ := FiniteApproximation.approx R A ha wa
  obtain ⟨V,_,u,L,laws,⟨δ⟩⟩ := powers W
  obtain ⟨Y,y,p,ny,wy⟩ := L.pass_one_rank n w
  have pin := Coh.near_forall W fun i => Coh.near_c_ob W (A i)
  obtain ⟨D,_,_,_,r,fix⟩ := δ.returns pin
  exact return_absorber r fix ha Y ny wy fun i =>
    L.pass_absorbs δ (ha i) (wa i) p ny wy hr ((e i).filter_mono hu)

end Conjectures.Bsd.SpineP677.C09.Raw.Masks

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SeedC04 (EvalTheory)

/-- Only the constant coherent power over the naturals is used.
    No general saturation or torsion limit service is required here. -/
theorem roomTask_of_constant_power
    (power : ∀ [UPTheory] (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [Monster W],
      ∃ (V : Coh) (_ : V.Core) (up : UPBundle U (fun _ => W.G))
        (L : Ultra U (fun _ => W) V up), L.BundleLaws ∧ Nonempty (Const L)) :
    SpineP677.RoomTask := by
  have absorb : Masks.Absorption := by
    apply Masks.absorption_of_powers
    intro _ W _ _
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := ⟨id, tendsto_id.mono_left (Ultrafilter.of_le _)⟩
    exact power U W
  intro ev u
  exact @roomTask_of_pan_absorption_leaf (by intro _ _; exact Coh.Pan.of_power power)
    absorb SpineP677.C10.Room.leafService ev u

/-- Application to the coherent limit and diagonal interfaces. -/
theorem roomTask_of_limit_diag [LimitTheory.{0}] [DiagTheory.{0}] :
    SpineP677.RoomTask :=
  roomTask_of_constant_power (by
    intro _ U _ W _ _
    exact diagonal_limit U W)

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

end
