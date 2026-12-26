import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Defs
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   and the local BSD closure sources. -/

noncomputable section

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter Topology

namespace Conjectures.Bsd.ShowCurtain
section PlateFull
variable (D : Script)

def scriptBopIntegralAtFixed (T : D.Bop) {p : Nat.Primes} (v : FinEmb D.K p) : Prop :=
  ∀ br, Op.IntegralAt (D.emb v br) (T br)

structure PlateFullFixed {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Plate D W s) : Prop where
  rank_vert {T : D.R} : Op.Pure T → Op.Rat D.n T →
    len (P.vert T).range = P.obj.vol * Op.rank T
  integral {T : D.R} (h : Op.Good D.n T) (w w' : ℝ) (hc : w + Op.cost D.n T ≤ w') :
    (P.can w).Fee (P.can w') (P.vert T) 0
  integral_pr (br : D.Br) (w : ℝ) :
    (P.sep w).Fee (P.sep w) (P.pr {br}) 0
  enf_maps {T : D.Bop} : scriptBopRat D T → ∀ u, scriptBopIntegralAtFixed D T (VPlaceRep u.2) →
    (P.hot u T).Sends (P.enf u) (P.enf u)
  base_maps {T : D.Bop} : scriptBopRat D T → ∀ u, scriptBopIntegralAtFixed D T (VPlaceRep u.2) →
    Script.Bop.BlockConst T (VPlaceRep u.2) → (P.hot u T).Sends (P.base u) (P.base u)

end PlateFull

end Conjectures.Bsd.ShowCurtain

namespace Conjectures.Bsd.ShaAvImpossibleV1

/-- Every slot is integral at the embedding belonging to its branch. -/
structure CabinetFull (D : Script) where
  W : WC (scriptWt D)
  [sound : W.Sound]
  menu : Menu
  slot (s : menu) : Plate D W s.val
  full (s) : Conjectures.Bsd.ShowCurtain.PlateFullFixed D (slot s)
  V (w : ℝ) : W.Bundle
  neutral (w) : (V w).Semistable
  ev (s) (w) : Stage.Obj.Hom (V w).obj (slot s).obj
  ev_integral (s w) : (V w).Fee ((slot s).can w) (ev s w) 0
  surj (s) : ∃ w, Function.Surjective (ev s w)
  inj (s) {w} : w ≤ s.val.width → Function.Injective (ev s w)
  send (T : D.R) (w w') : Stage.Obj.Hom (V w).obj (V w').obj
  send_integral {T : D.R} : Op.Good D.n T → ∀ {w w'}, w + Op.cost D.n T ≤ w' →
    (V w).Fee (V w') (send T w w') 0
  ev_send (s) {T : D.R} : Op.Good D.n T → ∀ {w w'}, w + Op.cost D.n T ≤ w' →
    (ev s w').comp (send T w w') = ((slot s).vert T).comp (ev s w)
  radix (q) {d w w'} : 0 ≤ d → 0 ≤ w → w' = d + w →
    (send 1 d w').range ⊓ (send (scriptPow D q d) w w').range = ⊥
  res (s t) : Stage.Obj.Hom (slot s).obj (slot t).obj
  rhot (s t) (u) : Tower.Hom ((slot s).loc u) ((slot t).loc u)
  res_ev {s t : menu} : t.val.Thin s.val → ∀ w, (res s t).comp (ev s w) = ev t w
  res_act {s t : menu} : t.val.Thin s.val → ∀ {T : D.Bop}, scriptBopRat D T →
    (res s t).comp ((slot s).act T) = ((slot t).act T).comp (res s t)
  rsync {s t : menu} : t.val.Thin s.val → ∀ w w' u,
    ((slot s).can w).Sync ((slot t).can w') (res s t) u (rhot s t u)
  rhot_base {s t : menu} : t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).base u) ((slot t).base u)
  rhot_enf {s t : menu} : t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).enf u) ((slot t).enf u)

instance instCabinetFullSound {D : Script} (C : CabinetFull D) : C.W.Sound := C.sound

structure SquareFull (D : Script) extends CabinetFull D where
  V_vol (w) : (V w).obj.vol = max w 0
  slot_vol (s : menu) : (slot s).obj.vol = s.val.width

namespace CabinetFull
variable {D : Script} (C : CabinetFull D)

def long (n : ℕ) : C.menu := ⟨Stamp.long n, C.menu.reserved n⟩

end CabinetFull

namespace CabinetFull
variable {D : Script} (C : CabinetFull D) (s : C.menu)

def suffix (t : Option Stamp) : (C.slot s).obj.Cut :=
  (Fee.request C.menu s.val t).elim ⊤ (fun v => (C.res s v).ker)

def web {N : ℕ} (b : NSA.Arr D.S (NSA.HFin (NSA.std N))) (thinner : Fin N → Option Stamp) :
    (C.slot s).obj.Cut :=
  ⨆ i : Fin N, ((C.slot s).vert (Conjectures.Bsd.ShaOpsSweetspotV2.opBlockExact b i)).map (C.suffix s (thinner i))

def probe (p : FeeProbe D) : (C.slot s).obj.Cut :=
  ((C.slot s).act p.A).map (C.web s p.block p.thinner)

open Classical in
def shrink (p : FeeProbe D) (u : FinPlace D.K) : ((C.slot s).loc u).Lat :=
  if (C.slot s).enf u = (C.slot s).base u then (C.slot s).base u
  else ((C.slot s).base u).imposeSet p.extra ((C.slot s).hot u) ((C.slot s).base u)

theorem shrink_le (p : FeeProbe D) (u : FinPlace D.K) :
    C.shrink s p u ≤ (C.slot s).base u := by
  unfold shrink
  split
  · exact le_rfl
  · exact fun _ h => ((Tower.Lat.mem_imposeSet).mp h).1

theorem shrink_eq (p : FeeProbe D) {u : FinPlace D.K}
    (h : (C.slot s).enf u = (C.slot s).base u) :
    C.shrink s p u = (C.slot s).base u := by
  unfold shrink; exact ite_eq_left h

theorem shrink_fin (p : FeeProbe D) :
    ∀ᶠ u in cofinite, C.shrink s p u = (C.slot s).base u :=
  (C.slot s).enf_fin.mono fun _ => C.shrink_eq s p

abbrev shrunk (p : FeeProbe D) (w : ℝ) : C.W.Bundle :=
  ((C.slot s).can w).modify (C.shrink s p) (C.shrink_fin s p)

def ordinary : ℝ := ((C.slot s).can s.val.width).mass

def extra (p : FeeProbe D) : ℝ :=
  C.ordinary s - (C.shrunk s p s.val.width).price (C.probe s p)

open Classical in
def fee (f : Fee D) : ℝ :=
  if h : f.Valid C.menu then
    f.probe.elim (C.ordinary ⟨_, h.mem⟩) (C.extra ⟨_, h.mem⟩)
  else 0

end CabinetFull

namespace SquareFull
variable {D : Script} (S : SquareFull D)

abbrev Sections := ∀ w : ℝ, (S.V w).obj.Cut

def Module (T : S.Sections) : Prop :=
  ∀ ⦃f : D.R⦄, Op.Good D.n f → OpScalar f → ∀ ⦃w w'⦄, w + Op.cost D.n f ≤ w' →
    (S.send f w w').map (T w) ≤ T w'

def PrefixClosed (T : S.Sections) : Prop :=
  ∀ ⦃w w'⦄, w ≤ w' → (S.send 1 w w').comap (T w') = T w

def gen (T : S.Sections) (s : ℝ) : S.Sections :=
  fun w => ⨆ (f : D.R) (_ : Op.Good D.n f) (_ : OpScalar f) (_ : s + Op.cost D.n f ≤ w),
    (S.send f s w).map (T s)

abbrev LongSeq := ∀ n, (S.slot (S.long n)).obj.Cut

def evalLong (T : S.Sections) : S.LongSeq :=
  fun n => (S.ev _ _).map (T ((n : ℕ) + 1 : ℝ))

def vertMotion (v : AllVPlace D.K) : S.W.C.Motion :=
  S.W.C.trivialMotion (VPlaceWeight v.2) (VPlaceWeight_pos v.2)

end SquareFull

/-- The tape interface is indexed by the square, including its plate type. -/
structure TapeFull {D : Script} (S : SquareFull D) where
  catR : Stage
  [fullR : catR.Full]
  Reg : catR.Obj
  take : S.LongSeq → Reg.Cut
  act : D.R → Stage.Obj.Hom Reg Reg
  vert (v : AllVPlace D.K) : Tower (S.vertMotion v)
  put (v : AllVPlace D.K) (w : ℝ) : (S.V w).obj →+ vert v
  digit (q : Nat.Primes) (d w : ℝ) : Stage.Obj.Hom (S.V w).obj (S.V d).obj
  digAct (q : Nat.Primes) (d : ℝ) : D.R → Stage.Obj.Hom (S.V d).obj (S.V d).obj

instance instTapeFullFullR {D : Script} {S : SquareFull D} (t : TapeFull S) : t.catR.Full := t.fullR

namespace TapeFull
variable {D : Script} {S : SquareFull D} (t : TapeFull S)

abbrev Cut := t.Reg.Cut
abbrev Hist := History D.K t.Cut

def generic (T : S.Sections) : t.Cut := t.take (S.evalLong T)
def span (T : S.Sections) (s : ℝ) : t.Cut := t.generic (S.gen T s)

def sat (X : t.Cut) : S.Sections :=
  fun w => ⨆ (T : S.Sections) (_ : S.Module T) (_ : ∀ u, (S.V u).deg (T u) = 0) (_ : t.generic T ≤ X), T w

def Small (X : t.Cut) : Prop :=
  ∃ h : ℝ, ∀ w : ℝ, w * len X ≤ len (t.sat X w) + h

def ht (X : t.Cut) : ℝ :=
  ⨆ w : ℝ, w * len X - len (t.sat X w)

def Cheap (X : t.Cut) : Prop := t.Small X ∧ t.ht X = 0
def Adm (X : t.Cut) : Prop := X ∈ closure {Y | t.Small Y}

def read (q : Nat.Primes) (d : ℝ) (X : t.Cut) : (S.V d).obj.Cut :=
  limUnder (𝓝[{Y | t.Small Y}] X) (fun Y => ⨆ w, (t.digit q d w).map (t.sat Y w))

def red (v : AllVPlace D.K) (X : t.Cut) : (t.vert v).Sub := by
  classical
  exact if t.Adm X then Classical.epsilon fun U =>
    ∀ d : ℝ, 0 ≤ d →
      let L : (t.vert v).Lat := 0
      ∀ x : t.vert v,
        (∃ y ∈ L, y ∈ U ∧ x - y ∈ L.down d) ↔
        ∃ z ∈ t.read v.1 d X, x - t.put v d z ∈ L.down d
  else ⊥

private theorem adm_part_i {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L K : T.Lat) : T.Adm (fun x => x ∈ L.sg ⊓ U.sg ⊔ K.sg) := by
  have h : T.Adm (fun x => x ∈ L.sg ⊓ U.sg) := by
    rw [inf_comm]
    exact U.adm.inter L.adm L.lower.choose_spec
  obtain ⟨a, ha⟩ := (L.prod K).upper
  refine ((h.prod K.adm).image a (fun _ hp => ha ⟨hp.1.1, hp.2⟩)
    (T.fst T + T.snd T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_, hp, e⟩ => ⟨_, hp.1, _, hp.2, e⟩,
    fun ⟨y, h, _, k, e⟩ => ⟨(y, _), ⟨h, k⟩, e⟩⟩

def subPart {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L K : T.Lat) : T.Lat where
  sg := L.sg ⊓ U.sg ⊔ K.sg
  adm := adm_part_i U L K
  rolls := by
    intro s h x k
    obtain ⟨_, hy, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp k
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, ⟨L.rolls h hy.1, U.rolls s hy.2⟩, _, K.rolls h hz, rfl⟩
  lower := let ⟨a, h⟩ := K.lower; ⟨a, h.trans le_sup_right⟩
  upper := let ⟨a, h, k⟩ := (L.upper_ev.and K.upper_ev).exists
           ⟨a, sup_le (le_trans inf_le_left h) k⟩

def step (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) :
    (t.vert v).Lat :=
  subPart (t.red v X) L (L.down d)

def lat (B : t.Hist) (v : AllVPlace D.K) : (t.vert v).Lat := by
  classical
  exact B.foldr (fun m L => if m.v = v then t.step v m.X m.d L else L) 0

def loss (B : t.Hist) (v : AllVPlace D.K) (X : t.Cut) : ℝ :=
  (t.red v X).idx 0 (t.lat B v)

def deg (B : t.Hist) (X : t.Cut) : ℝ :=
  -t.ht X - ∑ᶠ v, VPlaceWeight v.2 * t.loss B v X

def sol (B : t.Hist) : S.Sections :=
  fun w => sSup {Y | ∀ x ∈ Y, ∀ v, t.put v w x ∈ t.lat B v}

def sec (B : t.Hist) (X : t.Cut) : S.Sections :=
  fun w => t.sol B w ⊓ t.sat X w

def delay (B : t.Hist) : Delay t.Cut where
  Small := t.Small
  deg := t.deg B
  value := fun w => len (t.sol B w)

def Opt (B : t.Hist) (s : ℝ) (X : t.Cut) : Prop :=
  t.Small X ∧ t.deg B X + s * len X = len (t.sol B s)

def hn (B : t.Hist) (s : ℝ) : t.Cut := (t.delay B).leader s
def Stable (f : D.R) (X : t.Cut) : Prop := (t.act f).map X ≤ X
def Sp (X : t.Cut) : Prop := ∀ ⦃f : D.R⦄, Op.Good D.n f → Op.Pure f → t.Stable f X

structure Color (q : Nat.Primes) (w : ℝ) (m : ℕ) where
  proj : Fin m → Stage.Obj.Hom t.Reg t.Reg
  ortho (i j) : proj i * proj j = if i = j then proj i else 0
  sum : ∑ i, proj i = 1
  rank (i) : len (proj i).range = 1 / (m : ℝ)
  cheap (i) {X} : t.Cheap X → (proj i).map X ≤ X
  commute (i) {f : D.R} : Op.Good D.n f → Op.cost D.n f ≤ 0 →
    t.act f * proj i = proj i * t.act f
  shift (i j) : j.val = (i.val + 1) % m →
    t.act (scriptPow D q w) * proj i = proj j * t.act (scriptPow D q w)
  speed {f : D.R} {k : ℕ} : Op.Good D.n f → Op.cost D.n f ≤ k * w → ∀ i j : Fin m,
    (∀ a : ℕ, a ≤ k → j.val ≠ (i.val + a) % m) → proj j * t.act f * proj i = 0

structure Valid : Prop where
  total_cut : total t.Cut = 1
  act_one : t.act 1 = 1
  act_add {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → t.act (f + g) = t.act f + t.act g
  act_mul {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → t.act (f * g) = t.act f * t.act g
  len_act_range {f : D.R} : Op.Rat D.n f → Op.Pure f → len (t.act f).range = Op.rank f
  take_bot : t.take ⊥ = ⊥
  take_top : t.take ⊤ = ⊤
  take_inf (X Y) : t.take (X ⊓ Y) = t.take X ⊓ t.take Y
  take_sup (X Y) : t.take (X ⊔ Y) = t.take X ⊔ t.take Y
  len_take (X : S.LongSeq) {r : ℝ} :
    Tendsto (fun n => len (X n) / (n + 1 : ℝ)) atTop (𝓝 r) → len (t.take X) = r
  take_act {f : D.R} (hf : Op.Rat D.n f) (X : S.LongSeq) :
    t.take (fun n => ((S.slot _).vert f).map (X n)) = (t.act f).map (t.take X)
  generic_inf (T U) : t.generic (T ⊓ U) = t.generic T ⊓ t.generic U
  generic_sup (T U) : t.generic (T ⊔ U) = t.generic T ⊔ t.generic U
  len_le_generic {T} (hT : S.Module T) {w : ℝ} (hw : 0 ≤ w) :
    len (T w) ≤ w * len (t.generic T)
  tendsto_generic {T} (hT : S.Module T) :
    Tendsto (fun w => len (T w) / w) atTop (𝓝 (len (t.generic T)))
  module_sat (X) : S.Module (t.sat X)
  deg_sat (X w) : (S.V w).deg (t.sat X w) = 0
  sat_inf (X Y) : t.sat (X ⊓ Y) = t.sat X ⊓ t.sat Y
  generic_sat_le (X) : t.generic (t.sat X) ≤ X
  generic_sat {X} (hX : t.Small X) : t.generic (t.sat X) = X
  le_sat {X} {T} (hT : S.Module T) (hneut : ∀ w, (S.V w).deg (T w) = 0)
      (hle : t.generic T ≤ X) : T ≤ t.sat X
  le_sat_of_small {X} {T} (hT : S.Module T) (hX : t.Small X) (hle : t.generic T ≤ X) :
    T ≤ t.sat X
  sat_act {f : D.R} (hf : Op.Good D.n f) {w w'} (hw : w + Op.cost D.n f ≤ w') (Y) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w')
  comap_sat_scalar {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f) (hne : f ≠ 0)
      {w w'} (hw : w + Op.cost D.n f ≤ w') (Y) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w
  stable_scalar {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) {X} (hX : t.Adm X) :
    t.Stable f X
  generic_map_le {f : D.R} (hf : Op.Good D.n f) {T U} (hT : S.Module T) {c}
      (hc : Op.cost D.n f ≤ c)
      (h : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (t.act f).map (t.generic T) ≤ t.generic U
  module_gen (T s) : S.Module (S.gen T s)
  gen_le {T} (hT : S.Module T) (s) : S.gen T s ≤ T
  gen_self {T} (hT : S.Module T) (s) : S.gen T s s = T s
  len_gen {T} (hT : S.Module T) (hpr : S.PrefixClosed T) {s w : ℝ} (hs : s ≤ w) :
    len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s)
  len_support {T} (hT : S.Module T) (hpr : S.PrefixClosed T) (s w : ℝ) :
    len (T s) + (w - s) * len (t.span T s) ≤ len (T w)
  span_mono {T} (hT : S.Module T) : Monotone (t.span T)
  gen_cover {T} (hT : S.Module T) {q r : Nat.Primes} (hqr : q ≠ r)
      {s w δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hw : w = s + (n + 1 : ℝ) * δ) :
    S.gen T s w ≤ ⨆ i : Fin (n + 1),
      (S.send (scriptPow D q (i.val * δ) * scriptPow D r ((n - (i.val : ℝ)) * δ)) (s + δ) w).map (T (s + δ))
  digit_self (q d) : t.digit q d d = Stage.Obj.id (S.V d).obj
  digit_ker (q) {d} (hd : 0 ≤ d) (w) :
    (t.digit q d w).ker = (S.send (scriptPow D q d) (w - d) w).range
  digit_prefix (q d) {w w'} (hw : w ≤ w') :
    (t.digit q d w').comp (S.send 1 w w') = t.digit q d w
  digit_integral (q d w) : (S.V w).Fee (S.V d) (t.digit q d w) 0
  digAct_integral (q d) {f : D.R} (hf : Op.Good D.n f) :
    (S.V d).Fee (S.V d) (t.digAct q d f) 0
  digit_act (q d) {f : D.R} (hf : Op.Good D.n f) {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (t.digit q d w').comp (S.send f w w') = (t.digAct q d f).comp (t.digit q d w)
  read_sat (q d) {X} (hX : t.Small X) :
    t.read q d X = ⨆ w, (t.digit q d w).map (t.sat X w)
  len_read (q) {d} (hd : 0 ≤ d) {X} (hX : t.Adm X) :
    len (t.read q d X) = d * len X
  deg_read (q d) {X} (hX : t.Adm X) : (S.V d).deg (t.read q d X) = 0
  read_mono (q d) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.read q d X ≤ t.read q d Y
  read_map (q d) {f : D.R} (hf : Op.Good D.n f) {X Y}
      (hX : t.Adm X) (hY : t.Adm Y) (h : (t.act f).map X ≤ Y) :
    (t.digAct q d f).map (t.read q d X) ≤ t.read q d Y
  len_digAct_map_read_crt {X} (hX : t.Small X)
      {p} {v : FinEmb D.K p} {d : ℝ} (hd : 0 ≤ d)
      {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
      (h : Op.DivAt D.n v d (1 - f))
      (he : ∀ w : FinEmb D.K p, VPlace.mk w ≠ VPlace.mk v → Op.DivAt D.n w d f) :
    len ((t.digAct p d f).map (t.read p d X)) = VPlaceWeight (VPlace.mk v) * d * len X
  read_cheap (q d) {X} (hX : t.Cheap X) : t.read q d X = t.sat X d
  read_rebate (s : Finset Nat.Primes) {f : D.R} (hf : Op.Good D.n f) {X Y}
      (hX : t.Small X) (hY : t.Small Y) (d : Nat.Primes → ℝ) :
    let I := (t.act f).map X ⊔ Y
    (∑ q ∈ s, gap (t.read q (d q) I)
        ((t.digAct q (d q) f).map (t.read q (d q) X) ⊔ t.read q (d q) Y))
      ≤ t.ht X + t.ht Y + Op.cost D.n f
  vert_rank (v) : (t.vert v).rank = 1
  rank_red (v) {X} (hX : t.Adm X) : (t.red v X).rank = len X
  red_mono (v) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.red v X ≤ t.red v Y
  red_cheap (v) {X Y} (hX : t.Cheap X) (hY : t.Cheap Y) :
    let L : (t.vert v).Lat := 0
    L.sg ⊓ (t.red v (X ⊔ Y)).sg =
      L.sg ⊓ (t.red v X).sg ⊔ L.sg ⊓ (t.red v Y).sg
  sol_nil : t.sol [] = ⊤
  deg_sol (B w) : (S.V w).deg (t.sol B w) = 0
  module_sol (B) : S.Module (t.sol B)
  prefixClosed_sol (B) : S.PrefixClosed (t.sol B)
  sol_act {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
      {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol B w'
  sol_gate (g : Gate) (B : t.Hist) (w) :
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w)
  comap_sol_block {q} {B : t.Hist} (hq : B.At (fun v => v.1 ≠ q)) {d w w'}
      (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (S.send (scriptPow D q d) w w').comap (t.sol B w') = t.sol B w
  sol_anti (m B) : t.sol (m :: B) ≤ t.sol B
  sol_cons {m : Move D.K t.Cut} (h : t.Small m.X) (B) :
    t.sec B m.X ≤ t.sol (m :: B)
  sol_shift (m : Move D.K t.Cut) (B) {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
      (hdiv : Op.DivAt D.n (VPlaceRep m.v.2) m.d f) {w w'} (hw : w + Op.cost D.n f ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w'
  len_sec_le (B) {X} (hX : t.Small X) {a b} (hab : a ≤ b) :
    len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X
  sec_growth (B) {X} (hX : t.Small X) :
    Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X))
  cheap_top : t.Cheap ⊤
  cheap_bot : t.Cheap ⊥
  small_map {f : D.R} (hf : Op.Good D.n f) {X} (hX : t.Small X) :
    t.Small ((t.act f).map X)
  small_comap {f : D.R} (hf : Op.Good D.n f) {Y} (hY : t.Small Y) :
    t.Small ((t.act f).comap Y)
  deg_grade {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
      {X Y} (hX : t.Small X) (hY : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + Op.cost D.n f * (len I - len Y)
  delay_good (B) : (t.delay B).Good
  opt_span (B s) : t.Opt B s (t.span (t.sol B) s)
  sp_hn {B : t.Hist} (hB : B.On t.Sp) (s) : t.Sp (t.hn B s)
  stable_hn {f : D.R} (hf : Op.Good D.n f) (hz : Op.cost D.n f ≤ 0)
      {B : t.Hist} (hB : B.On (t.Stable f)) (s) :
    t.Stable f (t.hn B s)
  close_history {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)
  exists_color (q : Nat.Primes) {w : ℝ} {m : ℕ} : 0 < w → 0 < m → Nonempty (t.Color q w m)

end TapeFull

class TapeTheoryFull : Prop where
  exists_valid {D : Script} (S : SquareFull D) : ∃ t : TapeFull S, t.Valid

namespace SquareFull
variable [TapeTheoryFull] {D : Script} (S : SquareFull D)

def tape : TapeFull S := (TapeTheoryFull.exists_valid S).choose
theorem tape_valid : S.tape.Valid := (TapeTheoryFull.exists_valid S).choose_spec

end SquareFull

namespace SquareFull
variable {D : Script} [TapeTheoryFull]
structure Kernel (S : SquareFull D) (Good : S.tape.Cut → Prop) : Prop where
  ev_kernel {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    len (S.tape.sol B w ⊓ (S.ev s w).ker) =
      len (S.tape.sol B (w - s.val.width))

end SquareFull

namespace SquareFull
variable {D : Script} (S : SquareFull D)

def scene (X : S.Sections) (s : S.menu) : (S.slot s).obj.Cut :=
  ⨆ w, (S.ev s w).map (X w)
def Frugal (T : TapeFull S) (X : T.Cut) : Prop :=
  T.Small X ∧ ∀ s : S.menu, len (S.scene (T.sat X) s) ≤ s.val.width * len X

end SquareFull

end Conjectures.Bsd.ShaAvImpossibleV1

namespace Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaAvCoarseV1.SAV

namespace SquareFull
variable {D : Script} [TapeTheoryFull]

structure CoreFixed (S : SquareFull D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop where
  adm {X} : Good X → S.tape.Adm X
  bot : Good ⊥
  top : Good ⊤
  grade {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : Op.Good D.n T) :
    Good (X ⊓ (S.tape.act T).comap Y) ∧ Good ((S.tape.act T).map X ⊔ Y)
  show_grade (s) {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : Op.Good D.n T) :
    view s (X ⊓ (S.tape.act T).comap Y) =
      view s X ⊓ ((S.slot s).vert T).comap (view s Y) ∧
    view s ((S.tape.act T).map X ⊔ Y) =
      ((S.slot s).vert T).map (view s X) ⊔ view s Y
  split (s) {X} : Good X → (S.slot s).Split (view s X)
  len_branch (s br) {X} : Good X →
    len ((S.slot s).branch br (view s X)) = s.val.width / scriptGFixed D * len X
  cal_branch (s br) {X} : Good X →
    (S.slot s).Cal ((S.slot s).branch br (view s X))

structure DenseFixed (S : SquareFull D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends CoreFixed S Good view, S.Kernel Good where
  small {X} : Good X → S.tape.Small X
  hits {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ X, Good X ∧ S.tape.Opt B w X ∧ ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ view s X

structure TieFixed (S : SquareFull D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends CoreFixed S Good view, S.Kernel Good where
  closed : IsClosed {X | Good X}
  dense {X} : Good X → X ∈ closure {Y | Good Y ∧ S.tape.Small Y}
  good_hn {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (w) :
    Good (S.tape.hn B w)
  ev_le {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    (S.ev s w).map (S.tape.sol B w) ≤ view s (S.tape.hn B w)

end SquareFull

structure FoldedSqFull (D : Script) [TapeTheoryFull] extends SquareFull D where
  Good : toSquareFull.tape.Cut → Prop
  view : ∀ s, toSquareFull.tape.Cut → (slot s).obj.Cut
  tie : Conjectures.Bsd.ShaInitialV2.Fixed.SquareFull.TieFixed toSquareFull Good view

namespace FoldedSqFull
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)

structure Fine (X : S.tape.Cut) : Prop where
  good : S.Good X
  small : S.tape.Small X

structure Nice (X : S.tape.Cut) : Prop extends S.Fine X where
  inv : S.tape.Sp X

private theorem gap_sup_sum {L : Type*} [ValLat L] [OrderBot L] {ι : Type*}
    (s : Finset ι) (f : ι → L) (x : L) :
    gap (s.sup f) x ≤ ∑ i ∈ s, gap (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_of_le (bot_le : ⊥ ≤ x)]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have h := gap_sup_le (f a) (s.sup f) x x
    rw [sup_idem] at h
    exact h.trans (add_le_add le_rfl ih)

private theorem isClosed_completeSublattice {L : Type*} [RankLat L] (S : CompleteSublattice L) :
    IsClosed (S : Set L) := by
  apply isClosed_of_closure_subset
  intro x hx
  let y := sInf ((S : Set L) ∩ Set.Ici x)
  have ym : y ∈ S := S.sInfClosed Set.inter_subset_left
  have xy : x ≤ y := le_sInf fun _ h => h.2
  suffices yx : y ≤ x from le_antisymm yx xy ▸ ym
  by_contra ne
  have pos : 0 < gap y x := by
    rw [gap_of_ge xy]
    exact sub_pos_of_lt (strictMono_len (lt_of_le_not_ge xy ne))
  obtain ⟨ε, εpos, εlt⟩ := exists_between pos
  let b := fun n : ℕ => ε / 2 / 2 ^ n
  have sum : HasSum b ε := hasSum_geometric_two' _
  choose f fm fd using fun n => Metric.mem_closure_iff.mp hx (b n) (by unfold b; positivity)
  have d n : dist (f n) x ≤ b n := by rw [dist_comm]; exact (fd n).le
  have lim : Tendsto f atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) d sum.summable.tendsto_atTop_zero)
  have hsup : Tendsto (fun s : Finset ℕ => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
    have : (⨆ s : Finset ℕ, s.sup f) = ⨆ i, f i :=
      le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup _ i)
        (iSup_le fun i => le_iSup_of_le {i} (by simp))
    rw [← this]
    exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
  have yi : y ≤ ⨆ i, f i := sInf_le
    ⟨S.sSupClosed (Set.range_subset_iff.mpr fm), le_of_tendsto' lim (le_iSup _)⟩
  have hgle : gap (⨆ i, f i) x ≤ ε :=
    le_of_tendsto_of_tendsto' (tendsto_gap hsup tendsto_const_nhds) sum
      (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ =>
        (by rw [dist_eq_d1]; exact le_add_of_nonneg_right (gap_nonneg ..) : gap (f i) x ≤ dist (f i) x).trans (d i)))
  exact εlt.not_ge ((gap_mono_left yi x).trans hgle)

instance instValLatSublat {L : Type*} [RankLat L] (S : CompleteSublattice L) : ValLat S where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance instRankLatSublat {L : Type*} [RankLat L] (S : CompleteSublattice L) : RankLat S where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  strict := ⟨fun _ _ h => strictMono_len (L := L) h⟩
  complete := (isClosed_completeSublattice S).completeSpace_coe

def states : CompleteSublattice S.tape.Cut :=
  sInf {L | (∀ ⦃X⦄, S.Nice X → X ∈ L) ∧ (∀ g ⦃X⦄, X ∈ L → (S.tape.act (Op.gate g)).map X ∈ L)}

def motion : GateAction S.states :=
  Classical.epsilon fun ρ => ∀ g (X : S.states), (ρ g X).val = (S.tape.act (Op.gate g)).map X.val

def cheapSet : Set S.states := {X | S.tape.Cheap X.val}

abbrev State [FlagTheory.{1}] : Type 1 := F S.states

theorem total_cut : total S.states = 1 := by
  have h1 : total S.states = total S.tape.Cut := rfl
  rw [h1]
  exact S.tape_valid.total_cut

end FoldedSqFull

structure ModelFull (D : Script) [TapeTheoryFull] [FlagTheory.{1}] extends FoldedSqFull D where
  meter : Meter (FoldedSqFull.State toFoldedSqFull)
  action : meter.action = FoldedSqFull.motion toFoldedSqFull
  cheap_dial (a t) : toFoldedSqFull.tape.Cheap (cut (meter.dial a) t).val
  cheap_eval (z : Chamber) (t) : toFoldedSqFull.tape.Cheap (cut (meter.eval z) t).val

abbrev RequestedModelFull (D : Script) [TapeTheoryFull] [FlagTheory.{1}] (M : Menu) :=
  {S : ModelFull D // M ≤ S.menu}

structure PricingFull [TapeTheoryFull] [FlagTheory.{1}] {D : Script} (S : FoldedSqFull D)
    (p : Nat.Primes)
    (price : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S) : Prop where
  law : Ops.CashLaw VPlaceWeight Set.univ price
  act (Q : VPlace D.K p → FoldedSqFull.State S) (k : Gate) :
    price (fun v => gateAct (FoldedSqFull.motion S) k (Q v)) =
      gateAct (FoldedSqFull.motion S) k (price Q)
  zero : price 0 = 0

class PriceTheoryFull [TapeTheoryFull] [FlagTheory.{1}] : Prop where
  price {D : Script} (S : FoldedSqFull D) {p : Nat.Primes} (hp : Unram D.K p) :
    ∃ f : (VPlace D.K p → FoldedSqFull.State S) → FoldedSqFull.State S,
      PricingFull S p f ∧
      (∀ {x : FoldedSqFull.State S}, (∀ t, cut x t ∈ FoldedSqFull.cheapSet S) →
        f (fun _ => x) = x) ∧
      (∀ (x : FoldedSqFull.State S),
        Tendsto (fun t : ℝ => dil t⁻¹ (f (fun _ => dil t x))) atTop (𝓝 x))
  inc {D : Script} (S : ModelFull D) {p : Nat.Primes} (hp : Unram D.K p)
      {A J : Set ℕ} (h : Disjoint A J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On A) (hd : ∀ v, (d v).On J) :
    let f := (price S.toFoldedSqFull hp).choose
    size (f (S.meter.eval ∘ c)) ^ 2 ≤
      pair (f (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (f (S.meter.eval ∘ c))
  fee_nonneg {D : Script} (S : SquareFull D) (b : Fee D) : 0 ≤ S.fee b

namespace ModelFull
variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] (S : ModelFull D)

open Classical in
def budget (M : Menu) (b : Fee D) : ℝ :=
  if b.Valid M then S.fee b else 0

theorem budget_nonneg (M : Menu) [PriceTheoryFull] (b : Fee D) : 0 ≤ S.budget M b := by
  rw [budget]
  split
  · exact PriceTheoryFull.fee_nonneg S.toSquareFull b
  · exact le_rfl

variable [PriceTheoryFull] {p : Nat.Primes}

def price (hp : Unram D.K p) :
    (VPlace D.K p → FoldedSqFull.State S.toFoldedSqFull) →
      FoldedSqFull.State S.toFoldedSqFull :=
  (PriceTheoryFull.price S.toFoldedSqFull hp).choose

private theorem price_spec (hp : Unram D.K p) :
    PricingFull S.toFoldedSqFull p (S.price hp) ∧
      (∀ {x : FoldedSqFull.State S.toFoldedSqFull},
        (∀ t, cut x t ∈ FoldedSqFull.cheapSet S.toFoldedSqFull) →
        S.price hp (fun _ => x) = x) ∧
      (∀ (x : FoldedSqFull.State S.toFoldedSqFull),
        Tendsto (fun t : ℝ => dil t⁻¹ (S.price hp (fun _ => dil t x))) atTop (𝓝 x)) :=
  (PriceTheoryFull.price S.toFoldedSqFull hp).choose_spec

theorem price_law (hp : Unram D.K p) :
    Ops.PriceLaw VPlaceWeight S.meter (S.price hp) where
  zero := (S.price_spec hp).1.zero
  lip _ _ := (S.price_spec hp).1.law.dist_le (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  mono _ _ h := (S.price_spec hp).1.law.mono (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) h
  cash _ r := (S.price_spec hp).1.law.cash (fun _ => Set.mem_univ _) r
  trace _ := (S.price_spec hp).1.law.trace (fun _ => Set.mem_univ _)
  act x g := by
    change S.price hp (fun v => gateAct S.meter.action g (x v)) =
      gateAct S.meter.action g (S.price hp x)
    rw [S.action]
    exact (S.price_spec hp).1.act x g
  diag z := (S.price_spec hp).2.1 (fun t => S.cheap_eval z t)

def site (hp : Unram D.K p) (M : Menu) :
    Ops.Site (V := VPlace D.K p) VPlaceWeight (Fee D) where
  w_pos := VPlaceWeight_pos
  w_sum := sum_VPlaceWeight
  budget := S.budget M
  budget_nonneg := S.budget_nonneg M
  L := FoldedSqFull.states S.toFoldedSqFull
  total_one := FoldedSqFull.total_cut S.toFoldedSqFull
  meter := S.meter
  price := S.price hp
  aux x := S.price (Script.unram_otherPrime D p) (fun _ => x)
  law := S.price_law hp
  price_inc := PriceTheoryFull.inc S hp
  aux_act x g := (S.price_law (Script.unram_otherPrime D p)).act (fun _ => x) g
  aux_size x := by
    have h0 : S.price (Script.unram_otherPrime D p) 0 = 0 :=
      (S.price_law (Script.unram_otherPrime D p)).zero
    have h := (S.price_law (Script.unram_otherPrime D p)).lip (fun _ => x) 0
    simpa [h0, dist_origin, ← Finset.sum_mul, sum_VPlaceWeight] using h
  aux_asymptote := (S.price_spec (Script.unram_otherPrime D p)).2.2

end ModelFull

end Conjectures.Bsd.ShaInitialV2.Fixed
