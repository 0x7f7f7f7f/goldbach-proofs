import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F002
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB118
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
def mapH (s : Hy A) (f : A → B) : Hy B :=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j : ShelfModel.Stage} {s : Hy A} {a : ShelfModel.Sample → A}
  (h : Rep j s a) (f : A → B) : Rep j (mapH s f) (fun i => f (a i)) := by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
theorem mapH_comp (s : Hy A) (f : A → B) (g : B → C) :
  mapH (mapH s f) g = mapH s (fun i => g (f i)) := by
 obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
 have hs : Rep j s a := rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i => g (f i))).symm)
theorem mapH_id (s : Hy A) : mapH s id = s := by
 obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
 have hs : Rep j s a := rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep hs id).trans hs.symm)
theorem mapH_const (s : Hy A) (b : B) : mapH s (fun _ => b) = std b := by
 obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
 exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _ => b)).trans (rep_std j b).symm)
private theorem pairH_exists (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
  (e : I = mapH s F) : ∃ z : Hy (Sigma F), mapH z Sigma.fst = s ∧
   ∃ (j : ShelfModel.Stage) (a : ShelfModel.Sample → Sigma F),
    Rep j z a ∧ Rep j x (fun i => (a i).2) := by
 obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
 have h₀ : Rep j s a := rep_hy.mpr h.symm
 have h₁ : Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
 obtain ⟨r,y,hy⟩ := h₁.exists_rep x
 let p : ShelfModel.Sample → Sigma F := fun i => ⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
def pairH (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
  (e : I = mapH s F) : Hy (Sigma F) :=
 (pairH_exists s F x e).choose
private theorem mapH_pair (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
  (e : I = mapH s F) (g : A → C) :
  mapH (pairH s F x e) (fun p => g p.1) = mapH s g := by
 rw [← mapH_comp _ Sigma.fst g]
 exact congrArg (fun q => mapH q g) (pairH_exists s F x e).choose_spec.1
def readH (s : Hy A) (F : A → Type v) (f : ∀ a, F a)
  {I : Obj.{v}} (e : I = mapH s F) : I := by
 have h : ∃ x : I, ∃ (j : ShelfModel.Stage) (a : ShelfModel.Sample → A),
    Rep j s a ∧ Rep j x (fun i => f (a i)) := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have h₀ : Rep j s a := rep_hy.mpr h.symm
  have h₁ : Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
  obtain ⟨x,hx⟩ := h₁.exists_represented (fun i => f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
def zipH (x : Hy A) (y : Hy B) : Hy (A × B) :=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
theorem mapH_fst (x : Hy A) (y : Hy B) (f : A → C) :
  mapH (zipH x y) (fun p => f p.1) = mapH x f := by
 obtain ⟨j,a,b,h,k⟩ := GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw [Equiv.apply_symm_apply,← h,← k]
 rfl
private theorem cutH_exists (s : Hy A) (P : A → Prop)
  (h : mapH s P = std True) : ∃ z : Hy (Subtype P), mapH z Subtype.val = s := by
 obtain ⟨j,a,ha⟩ := GermKit.g_surj _ (germEquiv _ s)
 have hs : Rep j s a := rep_hy.mpr ha.symm
 have ht : Rep j (std True) (fun i => P (a i)) := h ▸ mapH_rep hs P
 have he := GermKit.geq.mp ((rep_hy.mp ht).symm.trans (rep_hy.mp (rep_std j True)))
 obtain ⟨r,_,hr⟩ := reindex_of_eventually (p := fun i => P (a i)) (he.mono fun _ e => of_eq_true e)
 let b : ShelfModel.Sample → Subtype P := fun i => ⟨a (r i),hr i⟩
 exact ⟨germ r.stage b,payload_inj ((mapH_rep (rep_germ r.stage b) Subtype.val).trans (hs.reidx r).symm)⟩
def cutH (s : Hy A) (P : A → Prop) (h : mapH s P = std True) : Hy (Subtype P) :=
 (cutH_exists s P h).choose
private theorem mapH_cut (s : Hy A) (P : A → Prop) (h : mapH s P = std True) (f : A → C) :
  mapH (cutH s P h) (fun a => f a.val) = mapH s f := by
 rw [← mapH_comp _ Subtype.val f]
 exact congrArg (fun q => mapH q f) (cutH_exists s P h).choose_spec
private def valH (s : Hy A) (f : A → GermKit.D.{v}) {I : Obj.{v}}
  (e : I = mapH s (fun i => (f i).type)) : I :=
 readH s (fun i => (f i).type) (fun i => (f i).val) e
private def tyH (s : Hy A) (F : A → Type v) : Obj.{v} := mapH s F
private theorem mapH_snd (x : Hy A) (y : Hy B) : mapH (zipH x y) Prod.snd = y := by
 obtain ⟨j,a,b,h,k⟩ := GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 apply (germEquiv _).injective
 unfold mapH zipH
 rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← h, ← k]
 rfl
section
variable (s : Hy A) (P : A → ℕ) (n : Hy ℕ) (h : mapH s P = n)
include h in
theorem ticket_match :
  mapH (zipH s n) (fun q => P q.1 = q.2) = std True := by
 obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy s n
 have hz : Rep j (zipH s n) (fun i => (a i,b i)) := by
  apply rep_hy.mpr
  rw [zipH, Equiv.apply_symm_apply, rep_hy.mp ha, rep_hy.mp hb]
  rfl
 apply ((mapH_rep hz (fun q => P q.1 = q.2)).eq_iff (rep_std j True)).mpr
 exact (((mapH_rep ha P).eq_iff hb).mp h).mono fun _ e => eq_true e
private theorem ticket_reps {j : ShelfModel.Stage}
  {a : ShelfModel.Sample → {q : A × ℕ // P q.1 = q.2}}
  (ha : Rep j (cutH (zipH s n) (fun q => P q.1 = q.2) (ticket_match s P n h)) a) :
  Rep j s (fun i => (a i).val.1) ∧ Rep j n (fun i => (a i).val.2) := by
 have hm := (cutH_exists (zipH s n) (fun q => P q.1 = q.2) (ticket_match s P n h)).choose_spec
 have hz : Rep j (zipH s n) (fun i => (a i).val) := hm ▸ mapH_rep ha Subtype.val
 have l : mapH (zipH s n) Prod.fst = s := (mapH_fst s n id).trans (mapH_id s)
 exact ⟨l ▸ mapH_rep hz Prod.fst, mapH_snd s n ▸ mapH_rep hz Prod.snd⟩
variable {I : Obj.{0}} (hi : I = mapH s (fun p => Fin (P p)))
include hi in
theorem ticket_types :
  let t := cutH (zipH s n) (fun q => P q.1 = q.2) (ticket_match s P n h)
  Arr I (HFin n) = mapH t (fun q => Fin (P q.1.1) → Fin q.1.2) ∧
  Arr (HFin n) I = mapH t (fun q => Fin q.1.2 → Fin (P q.1.1)) := by
 let t := cutH (zipH s n) (fun q => P q.1 = q.2) (ticket_match s P n h)
 obtain ⟨j,a,ha⟩ := exists_rep_hy t
 obtain ⟨hs,hn⟩ := ticket_reps s P n h ha
 have hI : Rep j I (fun i => Fin (P (a i).1.1)) := hi.symm ▸ mapH_rep hs (fun p => Fin (P p))
 exact ⟨(rep_arr hI (rep_hfin hn)).unique
  (mapH_rep ha (fun q => Fin (P q.1.1) → Fin q.1.2)),
  (rep_arr (rep_hfin hn) hI).unique
  (mapH_rep ha (fun q => Fin q.1.2 → Fin (P q.1.1)))⟩
theorem ticket_inverse :
   let t := cutH (zipH s n) (fun q => P q.1 = q.2) (ticket_match s P n h)
   let f := readH t (fun q => Fin (P q.1.1) → Fin q.1.2)
    (fun q => Fin.cast q.2) (ticket_types s P n h hi).1
   let g := readH t (fun q => Fin q.1.2 → Fin (P q.1.1))
    (fun q => Fin.cast q.2.symm) (ticket_types s P n h hi).2
   (∀ j : HFin n, f (g j) = j) ∧ (∀ j : I, g (f j) = j) := by
 let t := cutH (zipH s n) (fun q => P q.1 = q.2) (ticket_match s P n h)
 obtain ⟨j,a,ha⟩ := exists_rep_hy t
 obtain ⟨hs,hn⟩ := ticket_reps s P n h ha
 have hI : Rep j I (fun i => Fin (P (a i).1.1)) := hi.symm ▸ mapH_rep hs (fun p => Fin (P p))
 have hN := rep_hfin hn
 have hf := WdB109.readH_rep (s := t) (fun q => Fin (P q.1.1) → Fin q.1.2)
   (fun q => Fin.cast q.2) (ticket_types s P n h hi).1 ha
 have hg := WdB109.readH_rep (s := t) (fun q => Fin q.1.2 → Fin (P q.1.1))
   (fun q => Fin.cast q.2.symm) (ticket_types s P n h hi).2 ha
 constructor
 · intro x
   obtain ⟨r,y,hy⟩ := hN.exists_rep x
   have hxy := rep_ieval (hN.reidx r) (hI.reidx r) (hg.reidx r) hy
   exact ((rep_ieval (hI.reidx r) (hN.reidx r) (hf.reidx r) hxy).eq_iff hy).mpr
    (Filter.Eventually.of_forall fun _ => Fin.ext rfl)
 · intro x
   obtain ⟨r,y,hy⟩ := hI.exists_rep x
   have hxy := rep_ieval (hI.reidx r) (hN.reidx r) (hf.reidx r) hy
   exact ((rep_ieval (hN.reidx r) (hI.reidx r) (hg.reidx r) hxy).eq_iff hy).mpr
    (Filter.Eventually.of_forall fun _ => Fin.ext rfl)
end
end
end WdB118
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z : Boat) [Fair z]
set_option synthInstance.maxSize 2048 in
lemma digits : DigitPage z.press where
 cut_vy p x y l := z.snip_iy p x y (z.mild l)
 cut_comp p x y w l _ := z.snip_comp p x.strip y.strip w.strip (z.mild l)
 arc_on p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).on
 arc_step p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).slice
 arc_shift {p x a} _ _ _ := z.lunar_shift p x a
 arc_free_mass p x := z.lunar_free p x.strip
 cut_arc {_ _ _ a} p x y l _ := z.snip_lunar p x.strip y.strip (z.mild l) a
 arc_vy {_ _ _ a} p g _ := z.lunar_iy p g a
 arc_shift_vy {_ _ _ _ a} p x y g _ := z.lunar_shift_iy p x y (z.mildEq g) a
 cut_shift_zero p x y g b l := z.snip_shift_zero p x y (z.mild g) b (z.mild l)
 ey_arc_surj s p x l := z.launch_arc p s x (AlmostLE.of_le l.le)
 ey_prefix_eq s p x b _ g h l :=
  z.level_eq s x.strip ⟨p,b.strip,z.mildEq (AlmostEq.symm g)⟩ h (z.mild l)
 prefix_le_ey s p x b _ h l :=
  z.level_slot s x.strip p b.strip h (z.mild l)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z : Boat) [Fair z]
set_option synthInstance.maxSize 2048 in
lemma flights : FlightPage z.press where
 flies_zero s p m n := flies_iff.mpr (z.visa_zero s p m n)
 flies_add h k := flies_iff.mpr ((flies_iff.mp h).add (flies_iff.mp k))
 flies_neg h := flies_iff.mpr (flies_iff.mp h).neg
 flies_mul h k := flies_iff.mpr ((flies_iff.mp h).mul (flies_iff.mp k))
 flies_res _ l h := flies_iff.mpr ((flies_iff.mp h).mono l)
 flies_ok h := (flies_iff.mp h).1
 flies_sep h e i l s := flies_iff.mpr (z.visa_ok h (Or.inl i) e l s)
 flies_coherent h i e l s := flies_iff.mpr (z.visa_ok h (Or.inr i) e l s)
 flies_twist s p m e := flies_iff.mpr (z.visa_twist s p m e)
 sub_shape e l s p := flies_iff.mpr (z.visa_shape e l s p)
 sub_sep s p := flies_iff.mpr (z.visa_sep s p)
 sub_ratio s p := flies_iff.mpr (z.visa_ratio s p)
set_option synthInstance.maxSize 2048 in
lemma heat : HotPage z.press where
 free_Y_mass {_ _ m} s p _ := z.free_hull p s m
 resY_self s p := z.clipHull_self p s
 resY_comp s l p a := z.clipHull_comp p s a l
 resY_surj_canon s l p := z.clipHull_surj p s z.valid_canon l
 resY_surj_thick s l p a _ := z.clipHull_surj p s a l
 resY_ey s l p x := z.clip_launch p s x.strip l
 radY_on s p := z.radar_on p s
 resY_radY s l p a := z.clipHull_radar p s a l
 radY_rank_mass s p a := z.radar_rank p s a
 ey_surj s p x l := z.launch_full p s x (z.mild l)
 ey_vy s p := z.launch_iy p s
 fly_one s p := z.carry_one p s
 fly_add s p a b h k :=
  z.carry_add p s a b (flies_iff.mp h) (flies_iff.mp k)
 fly_mul s p a b c h k :=
  z.carry_mul p s a b c (flies_iff.mp h) (flies_iff.mp k)
 resY_fly s l p a b h := z.clipHull_carry p s a b l (flies_iff.mp h)
 radY_fly s p a b h := z.radar_carry p s a b (flies_iff.mp h)
 fly_mask_le s p a U f := z.carry_mask p s a f U
 Y_off s p a := congrArg Stage.obj (z.hull_off s p a)
 powY_range_le s p a h l := z.power_range_le p s a h (z.mild l)
 le_powY_range s p a h l := z.le_power_range p s a h (z.mild l)
 cost_canon s p := by
  change z.unit * z.wharf _ _ _ = _
  rw [z.wharf_canon p s,mul_zero]
 cost_twist_mass s p a h := by
  change z.unit * z.wharf _ _ _ = _
  rw [z.wharf_twist p s a h,mul_sub]
 dim_changeY_mass {i q m n} s p a b h := by
  apply ((div_eq_iff z.unit_pos.ne').mp (z.carry_dim p s a b (flies_iff.mp h))).trans
  change _ = z.B * (z.unit * z.G.res i.mu) - (z.unit * z.wharf i q n - z.unit * z.wharf i q m)
  ring
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z : Boat) [Fair z]
open Hinge
set_option synthInstance.maxSize 2048 in
lemma lenses : LensPage z.press where
 lo_surj := full_Lo (z := z)
 hi_surj := full_Hi (z := z)
 dim_Lens_mass := glass_dim (z := z)
 lo_ey := sights_launch (z := z)
 ey_joint h x g := sights_fill (z := z) h x (AlmostLE.of_le g.le)
 le_lo_ker h := ker_Lo_above (z := z) h
 lo_ker_le h := ker_Lo_below (z := z) h
 le_hi_ker h g := ker_Hi_above (z := z) h (z.mild g)
 hi_ker_le h g := ker_Hi_below (z := z) h (z.mild g)
 lo_ker_layer h := ker_Lo_layer (z := z) h
 focus_comm h := shrink_sights (z := z) h
 beam_comm h := shine_comm (z := z) h
set_option synthInstance.maxSize 2048 in
lemma gauges : Gauges z.press where
 correct f l k hs hp u :=
  ⟨z.trueGlass _ _ f l k, z.true_canon f l k hp hs, z.true_torque l k hp hs u⟩
 sep_surj hs hp l := z.clipHull_surj hp hs z.valid_sep l
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z : Boat) [Fair z]
open HX.Obj
omit [PrismAPI] in
set_option synthInstance.maxSize 2048 in
lemma kernel_zone {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} {f : (HX.Hom (X) (Y))}
  (h : f.Surjective) (d : X.den = ⊥) :
  f.ker.zone.dim = X.dim - Y.dim := by
 have a := f.dim_ker_add_range
 rw [h.range, Sub.dim_top, Sub.dim, d, Zone.dim_bot, sub_zero] at a
 exact eq_sub_of_add_eq a
set_option synthInstance.maxSize 2048 in
lemma kern {s p x} (hs : z.Live s) (hp : z.Has p) (hx : z.Wide x) :
   (z.launch₂ s p x).ker.zone = z.red₂ p (z.ev s x).ker.zone := by
 apply Eq.symm
 apply Zone.eq_of_le_of_dim_ge
 · exact z.launch₂_kernel hp hs hx.width
 · have r := (z.free_red₂ hp (z.ev s x).ker.zone).dim
   rw [Zone.dim_obj] at r
   erw [r, kernel_zone (z.ev_surj_large hs hx.width (AlmostLE.of_le (hs.lt.le.trans hx.2))) rfl,
    kernel_zone (z.launch₂_full hp hs hx) rfl, (z.free_hull₂ hp hs).dim,
    z.dim_V_mass hx.width, z.dim_X_mass hs]
   change (z.V₂ x p).dim - _ ≤ _
   rw [(z.free_V₂_mass hp hx.width).dim, mul_sub]
open Classical
set_option synthInstance.maxSize 2048 in
lemma trays : TrayPage z.press where
 free_Y₂_mass s p := z.free_hull₂ p s
 ey₂_wide s p x := ⟨z.launch₂_full p s x, kern z s p x⟩
 roll_le_tray s p q := z.roll_basket p s q
 pour_surj s p q := z.drain_surj p s q
 pour_ker s p q := z.drain_ker p s q
 tray_unwind s p q := z.basket_unwind p s q
 tray_dim_mass {i v k m} s p q a := by
  apply ((div_eq_iff z.unit_pos.ne').mp (z.basket_dim p s q a)).trans
  change _ = 3*z.B/2*(z.unit*z.G.res i.mu) + z.unit*z.wharf i v m -
   if v = z.q then z.unit*z.G.res (z.fare z.q k * i.nu) else 0
  split <;> ring
 pour_sub s p q a b h := z.drain_change p s q a b (flies_iff.mp h)
 ey₂_vy₂ s p := z.launch_iy₂ p s
 res₂_ey₂ s l p x := z.clip_launch₂ p s x.strip l
 pour_res s l p q a := z.drain_res p s q a l
 pour_ver s p q a b ok h := z.drain_ver p s q a b ok (flies_iff.mp h)
 pour_ey s p q x := z.drain_launch p s q x.strip
 pour_more s p q r a := z.drain_more p s q a r
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX Params
namespace Boat
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {A B : z.localMat p} {r : z.Pen p}
set_option synthInstance.maxSize 2048 in
def carry₂ (s p) (A : z.localMat p) :=
 z.sail₂ s s p (z.poem s A)
set_option synthInstance.maxSize 2048 in
open Transfer.Prog in
set_option maxHeartbeats 830000 in
theorem legal_carry₂ : Legal z.carry₂ := by
 refine legal_fun fun _ d s=>plot_fun fun _ i e p=>plot_fun fun J j M h=>?_
 have x:=(s.reindex i).reindex j
 have y:=p.reindex j
 refine (((z.legal_sail₂.map x).app x).app y).app ?_
 exact plot_read _ _ _ (plot_assumeProof _ _ (x:=fun _=>z.finite) (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) y) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) x) h))
variable (hp : z.Has p) (hs : z.Live s)
include hp hs
set_option synthInstance.maxSize 2048 in
lemma twin_note (n : z.Note s r A) (h : r.Sends (z.plain s) (z.plain s)) :
  z.Cruise₂ (z.carry₂ s p A) r := by
 have e := (z.note_poem s A).agree n
 refine (z.plot_sail₂ hp hs hs ?_).congr ((e _).to (z.ghost_for ..))
 intro c x m
 have := (((e _).to (z.ghost_le ..)) m).add (h m)
 rwa [Rod.sub_hit,sub_add_cancel] at this
set_option synthInstance.maxSize 2048 in
lemma twin_visa (h : z.Visa s .canon .canon A) (n : z.Note s r A) :
  z.Cruise₂ (z.carry₂ s p A) r :=
 z.twin_note hp hs n (h.sends n)
set_option synthInstance.maxSize 2048 in
lemma twin_poem (h : z.Visa s .canon .canon A) :
  z.Cruise₂ (z.carry₂ s p A) (z.poem s A) :=
 z.twin_visa hp hs h (z.note_poem s A)
set_option synthInstance.maxSize 2048 in
lemma carry₂_one : z.carry₂ s p 1 = Hom.id _ :=
 (z.twin_note hp hs (z.note_one s) (Rod.sends_one.mpr le_rfl)).eq
  (z.model_hull₂ hp hs).idPlot rfl
set_option synthInstance.maxSize 2048 in
lemma carry₂_add (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
  z.carry₂ s p (A+B) = z.carry₂ s p A + z.carry₂ s p B :=
 (z.twin_visa hp hs (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
  ((z.twin_poem hp hs h).add (z.twin_poem hp hs k)) rfl
set_option synthInstance.maxSize 2048 in
lemma carry₂_mul (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
  z.carry₂ s p (A*B) = (z.carry₂ s p A).comp (z.carry₂ s p B) :=
 (z.twin_visa hp hs (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
  ((z.twin_poem hp hs h).comp (z.twin_poem hp hs k)) rfl
set_option synthInstance.maxSize 2048 in
lemma clipHull_carry₂ (l : t ≤ s) (h : z.Visa s .canon .canon A) :
  (z.clipHull₂ s t p).comp (z.carry₂ s p A) =
   (z.carry₂ t p A).comp (z.clipHull₂ s t p) :=
 ((z.plot_clipHull₂ hp hs l).comp (z.twin_poem hp hs h)).eq
  ((z.twin_visa hp (hs.mono l) (h.mono l) ((z.note_poem s A).mono l)).comp
   (z.plot_clipHull₂ hp hs l)) (by simp)
set_option synthInstance.maxSize 2048 in
lemma carry₂_mask (U) (f : IPred (z.k.fin p)) :
  (z.carry₂ s p (z.mask f)).image U ≤ U := by
 have h := z.twin_note hp hs (z.note_mask f s) (z.prune_sends ..)
 exact h.paints.prunes h.source U
set_option synthInstance.maxSize 2048 in
lemma carry₂_ver {M} (ok : z.OK M) :
  z.carry₂ s p (z.vertical p M) = z.upright₂ s p M :=
 (z.twin_note hp hs (z.note_nib ..) (z.nib_berth ok ..)).eq
  (z.cruise_upright₂ hp hs ok) rfl
set_option synthInstance.maxSize 2048 in
lemma carry_drain {q a b} (hq : z.Seat q) (ha : z.Valid a) (hb : z.Valid b)
  (h : z.Visa s .canon .canon A) (k : z.Visa s a b A) :
  Mounts (z.carry₂ s p A) (z.carry s p a b A) (z.drain s p q a) (z.drain s p q b) :=
 z.drain_mount hp hs hq ha hb hs (z.twin_poem hp hs h) (z.cruise_poem hp hs ha hb k)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
open HX.Obj
set_option synthInstance.maxSize 2048 in
lemma mul_paint {o} (r s : z.Pen p) (v : z.Dye p o) :
 (r*s).paint v = r.paint (s.paint v) := Rod.comp_paint ..
set_option synthInstance.maxSize 2048 in
lemma one_paint {o} (v : z.Dye p o) :
 (1 : z.Pen p).paint v = v := Rod.id_paint ..
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable {q : (fixed Nat)} (hq : z.Seat q)
variable (ha : z.Valid a) (hb : z.Valid b)
variable {o : Obs z.G}
include hp hs hq
set_option synthInstance.maxSize 2048 in
lemma draft_into (hb : z.Valid b) :
  (z.winch (p := p) q)⁻¹.pen.Sends (z.draft s) (z.stern s b) := by
 rw [← Rod.pull_iff,Wind.pull,inv_inv,winch_stern,draft_eq]
 exact z.stroke_inward hp hs
  (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le)
  (z.light_rewind hq (Scale.Mod.mono hb z.gaps_buoy.1.le)) (by norm_num)
include ha hb
set_option synthInstance.maxSize 2048 in
lemma drain_carries {f : (HX.Hom ((z.hull s p a).obj) ((z.hull s p b).obj))} {r}
  (g : z.Cruise f r)
  {i j : z.Bit o} (h : Tint (z.draft s) (r.paint (z.dyeHot p i)) (z.dyeHot p j))
  (hi : (((z.basket s p q a).obj.num).contains (i)))
  (hj : (((z.basket s p q b).obj.num).contains (j))) :
  f (z.drain s p q a ((z.basket s p q a).obj.view i hi)) =
    z.drain s p q b ((z.basket s p q b).obj.view j hj) := by
 have x := g.comp (z.plot_drain hp hs hq ha)
 have y := z.plot_drain hp hs hq hb
 obtain ⟨k,hk,e⟩ := (z.hull s p b).rep (z.drain s p q b
  ((z.basket s p q b).obj.view j hj))
 rw [e, ← Hom.comp_apply]
 refine (x.paints.iff x.target hi hk).mpr ?_
 rw [← Wind.comm,mul_paint]
 exact ((z.draft_into hp hs hq hb).tint h).trans (y.paints e)
variable {x y : (fixed Real)} {A : z.branch}
variable (hx : z.Width x) (hy : z.Width y)
variable (cheap : z.CheapB A)
variable (visa : z.Visa s a b (z.atPrime p A))
include hx hy cheap visa
set_option synthInstance.maxSize 2048 in
lemma spill_elem {v w : z.Bit o} (pair : ((z.red₂ p (z.MM s x y A)).contains (v.pair w))) {hv hw}
  {i : (z.basket s p q a).obj.El o} {j : (z.basket s p q b).obj.El o}
  (e : z.launch₂ s p x ((z.stage₂ p x).view v hv) = (z.basket s p q a).inc i)
  (f : z.launch₂ s p y ((z.stage₂ p y).view w hw) = (z.basket s p q b).inc j) :
  z.carry s p a b (z.atPrime p A) (z.drain s p q a i) = z.drain s p q b j := by
 induction i using El.ind
 induction j using El.ind
 rw [Sub.inc_view] at e f
 have l := z.plot_launch₂ hp hs hx.strip
 have m := z.plot_launch₂ hp hs hy.strip
 have s₁ := l.paints e; have s₂ := m.paints f
 rw [one_paint] at s₁ s₂
 have n := z.note_poem s (z.atPrime p A)
 have paid := z.prepaid hp hs ha hb (visa.sends n)
 have h : Tint (z.draft s) ((z.poem s (z.atPrime p A)).paint (z.dyeHot p v)) (z.dyeHot p w) :=
  z.duplex hp hs hx hy cheap pair n paid
 exact z.drain_carries hp hs hq ha hb (z.cruise_visa hp hs ha hb visa n)
  ((paid.base.tint s₁.symm).trans (h.trans (s₂.mono (z.base_draft s)))) _ _
set_option synthInstance.maxSize 2048 in
lemma spill_graph :
  ((z.drain s p q a).prod (z.drain s p q b)).image
   (((z.basket s p q a).inc.prod (z.basket s p q b).inc).preimage
    (((z.launch₂ s p x).prod (z.launch₂ s p y)).image
     (((HX.Obj.prod ((z.stage₂ p x).obj) ((z.stage₂ p y).obj))).hull (z.red₂ p (z.MM s x y A))))) ≤
   (z.carry s p a b (z.atPrime p A)).graph := by
 rw [Sub.le_iff]
 intro point m
 rw [Hom.mem_image,El.exists_pair] at m
 obtain ⟨i,j,h,rfl⟩ := m
 rw [Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
 rw [Hom.mem_preimage,Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.mem_image] at h
 obtain ⟨_,m,e⟩ := h
 rw [mem_hull,Pin.exists_pair] at m
 obtain ⟨v,w,pair,num,rfl⟩ := m
 have both : (((z.stage₂ p x).obj.num).contains (v)) ∧ (((z.stage₂ p y).obj.num).contains (w)) := by
  simpa [HX.Obj.prod] using num
 rw [Hom.prod_apply,El.pair_inj,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair] at e
 exact z.spill_elem hp hs hq ha hb hx hy cheap visa pair e.1 e.2
omit hq ha hb visa
set_option synthInstance.maxSize 2048 in
lemma spill_graph₂ (cert : z.Visa s .canon .canon (z.atPrime p A)) :
  ((z.launch₂ s p x).prod (z.launch₂ s p y)).image
   (((HX.Obj.prod ((z.stage₂ p x).obj) ((z.stage₂ p y).obj))).hull (z.red₂ p (z.MM s x y A))) ≤
    (z.carry₂ s p (z.atPrime p A)).graph := by
 intro o _ m
 obtain ⟨_,m',rfl⟩ := Hom.mem_image.mp m
 rw [mem_hull,Pin.exists_pair] at m'
 obtain ⟨v,w,pair,num,rfl⟩ := m'
 have both : (((z.stage₂ p x).obj.num).contains (v)) ∧ (((z.stage₂ p y).obj.num).contains (w)) := by
  simpa [HX.Obj.prod] using num
 rw [Hom.prod_apply,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
 have l := (z.twin_poem hp hs cert).comp (z.plot_launch₂ hp hs hx.strip)
 rw [mul_one] at l
 obtain ⟨k,hk,e⟩ := (z.hull₂ s p).rep (z.launch₂ s p y ((z.stage₂ p y).view w both.2))
 have b := (z.plot_launch₂ hp hs hy.strip).paints e
 rw [one_paint] at b
 rw [e, ← Hom.comp_apply]
 have n := z.note_poem s (z.atPrime p A)
 refine (l.paints.iff l.target both.1 hk).mpr (Tint.trans ?_ b)
 have d : z.stroke (p := p) 0 = 1 := by
  apply mul_left_cancel (a := z.stroke 1)
  rw [← stroke_add,add_zero,mul_one]
 have a := z.duplex hp hs hx hy cheap pair n (e := 0)
 rw [d,Wind.pen_one,one_mul,Rod.one_pull] at a
 exact a (cert.sends n)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z : Boat) [Fair z]
set_option synthInstance.maxSize 2048 in
lemma masks : MaskPage z.press where
 emit_MM s p q x y a b c h :=
  z.spill_graph p s q a b x y c (flies_iff.mp h)
set_option synthInstance.maxSize 2048 in
abbrev air : Air z.press where
 fly₂ := z.carry₂
 legal_fly₂ := z.legal_carry₂
set_option synthInstance.maxSize 2048 in
lemma wind : AirPage z.air where
 aux_spec s p e n t m l g := by
  rw [Hom.image_le]
  exact z.aux s p e n t m l g
 fly₂_one s p := z.carry₂_one p s
 fly₂_add s p h k := z.carry₂_add p s (flies_iff.mp h) (flies_iff.mp k)
 fly₂_mul s p h k := z.carry₂_mul p s (flies_iff.mp h) (flies_iff.mp k)
 fly₂_res s p l h := z.clipHull_carry₂ p s l (flies_iff.mp h)
 fly₂_mask s p := z.carry₂_mask p s
 pour_fly s p q a b h k := z.carry_drain p s q a b (flies_iff.mp h) (flies_iff.mp k)
 fly₂_ver s p := z.carry₂_ver p s
 emit₂_MM s p x y c h := z.spill_graph₂ p s x.width y.width c (flies_iff.mp h)
set_option synthInstance.maxSize 2048 in
lemma edges : EdgePage z.press where
 fly_edge_cleared s l p a b h k := by
  have q : z.Seat 0 := by
   rw [Params.Seat, show ((0:(fixed Nat)):(fixed Int)) = 0 by first | rfl | simp [std_add,std_mul,std_neg], Params.load_zero]
   exact Scale.mod_zero _
  apply (z.wind.pour_fly s p q a b k h).drip_le
  rw [Hom.image_le]
  intro _ x u
  rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.wind.fly₂_res s p l k,
   Hom.comp_apply,Hom.mem_ker.mp u, Hom.apply_zero]
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z : Boat) [Fair z]
set_option synthInstance.maxSize 2048 in
theorem fitted : Pages z.press where
 toSectionPage := z.hoist_sections _
 toColdPage := z.hoist_cold _
 toFlightPage := z.flights
 toHotPage := z.heat
 toTrayPage := z.trays
 toEdgePage := z.edges
 toMaskPage := z.masks
 toDigitPage := z.digits
 toLensPage := z.lenses
end Boat
set_option synthInstance.maxSize 2048 in
theorem regatta [PrismAPI] : Regatta := by
 intro z fair
 exact ⟨z.stencil,z.fitted,z.gauges,z.air,z.wind⟩
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB118
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Pin21
noncomputable section
namespace Pas
variable {S A : NSA.Obj.{0}}
private theorem constFree {I : NSA.Obj.{0}} (p : HP S I) (a : A) :
  hpFree p (iconst S a) := by
 refine (ask (ad (ad (ad (ad (ad start S) I) A) p) a) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,I⟩,A⟩,p⟩,a⟩
 intro i j
 rfl
end Pas
end
end OAI.NumberTheory.RankCircuits
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable [PlaceAPI] {z : Archive}
 {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}
variable {b : Bit z.Spect}
set_option synthInstance.maxSize 2048 in
lemma Rig.join (o : hpOrth F.air.home b) (a : Rig F s k) (a' : Rig F s l) :
   Rig F s (b.join k l) := by
 refine ⟨a.good,fun i => ?_, Bit.free_join o a.free a'.free⟩
 rcases b.join_cases k l i with h|h <;> rw [h.2]
 · exact a.small _
 · exact a'.small _
set_option synthInstance.maxSize 2048 in
lemma Breeze.join (o : hpOrth F.air.home b) (a : Breeze F s x) (a' : Breeze F s y) :
   Breeze F s (b.join x y) := by
 refine ⟨a.good,fun i => ?_, Bit.free_join o a.free a'.free⟩
 rcases b.join_cases x y i with h|h <;> rw [h.2]
 · exact a.small _
 · exact a'.small _
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
lemma Agree.join (b : Bit z.Spect) (a : Agree s k x w) (a' : Agree s l y w) :
   Agree s (b.join k l) (b.join x y) w := by
 intro i
 have ne : (std true : fixed Bool) ≠ std false := by intro e;exact (by decide:true ≠ false) (std_inj.mp e)
 rcases b.join_cases k l i with h|h <;> rcases b.join_cases x y i with j|j <;> rw [h.2,j.2]
 · exact a i
 · exact (ne (j.1.symm.trans h.1)).elim
 · exact (ne (h.1.symm.trans j.1)).elim
 · exact a' i
set_option synthInstance.maxSize 2048 in
lemma join_zero (b : Bit z.Spect) : b.join (0 : Paint z.Spect) 0 = 0 := by
 apply arr_ext
 intro i
 rcases b.join_cases (0 : Paint z.Spect) 0 i with h|h <;> exact h.2
end
variable {m : (fixed Nat)}
set_option synthInstance.maxSize 2048 in
structure Cut (F : Cab z) (f : Fan z s m) : Prop where
 orth : hpOrth F.air.home f.b
 left : Rig F s f.left
 right : Rig F s f.right
namespace Cut
variable {f : Fan z s m} (c : Cut F f)
include c
set_option synthInstance.maxSize 2048 in
lemma line : Rig F s f.line := c.left.join c.orth c.right
set_option synthInstance.maxSize 2048 in
lemma fly : Fly z s f.rotor := f.fly c.line.load
variable [Keeps z]
set_option synthInstance.maxSize 2048 in
lemma sew (port : F.PortEnd) (n : NS q)
  (a : Breeze F s x) (b : Breeze F s y) (fx : hpFree f.b x) (fy : hpFree f.b y)
  (u : (fixed Real))
  (sa : Agree s f.left x (iconst _ u)) (sb : Agree s f.right y (iconst _ u))
  (zipped : Floats z s (tack F s q f.line (f.b.join x y))) :
  Fog 2 (f.rotor.hook F.torch s • tack F s q f.left x)
   (tack F s q f.right y) := by
 have e := c.fly.splice (w:=iconst _ u) (x:=f.b.join x y) port (by rw [f.rotor_bit]; exact c.orth) n
 rw [f.rotor_k,f.left_eq,f.right_eq,f.rotor_bit] at e
 have h := e c.line (a.join c.orth b) (sa.join f.b sb)
  (Pas.constFree _ u) (Pas.constFree _ u) zipped
 rwa [Bit.take_left fx,Bit.take_right _ fy] at h
end Cut
end Ink
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
set_option synthInstance.maxSize 2048 in
abbrev gust := hsqrt (hsqrt packetLog)
set_option synthInstance.maxSize 2048 in
abbrev squall := hsqrt (hsqrt gust)
set_option synthInstance.maxSize 2048 in
abbrev fetch := Q 10000001
set_option synthInstance.maxSize 2048 in
structure Mid (s : Slot) (m : (fixed Nat)) : Prop where
 ready : Ready s
 dyad : TwoSize m
 width : pencilWidth * s.a * gust ≤ m ∧
  m ≤ 2 * (pencilWidth * s.a * gust)
variable {s : Slot} {m : (fixed Nat)}
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → M118
private lemma root118 {x : Hy ℝ} (h : 1 ≤ x) : 1 ≤ hsqrt x ∧ hsqrt x ≤ x := by
 have e:=trop_hsqrt x
 constructor <;> nlinarith only [e.1,e.2.trans (max_eq_left (zero_le_one.trans h)),h]
private lemma pack118 : 1 ≤ packetLog := by
 have h:=(logQ_large 10000003).2.1.abs_lt
 rw [abs_one,abs_of_pos (logQ_large _).1] at h
 exact h.le
private lemma teeth118 (r : Ready s) : Q 400000 ≤ pencilWidth * s.a * gust := by
 have g := (root118 (root118 pack118).1).1
 have a : (QS 25000000).Mod s.a⁻¹ := r.good.1.2.1.mono (QS_strictMono.monotone (by decide:1000000 ≤ 25000000))
 have h := Grow.change a (QS_cmp 25000000).1
 have t:Grow pasFuel (Q 400000*s.a⁻¹) 1:=by
  simpa only [one_mul] using Grow.mul (show Grow pasFuel (Q 400000) 1 from
   K36.rise (Q_pos _).le (Q_strictMono.monotone (by decide:400000≤25000000)) |>.trans (K36.same pasFuel)) h
 have x : Q 400000*s.a⁻¹ < pencilWidth := K36.cap t (Q_gap (by decide:25000000<1000000000)) (Q_pos _)
 have b := (mul_inv_le_iff₀ s.a_pos).mp x.le
 exact b.trans (le_mul_of_one_le_right ((Q_pos _).le.trans b) g)
lemma Ready.mid (r : Ready s) : ∃ m, Mid s m := by
 obtain ⟨m,d,w⟩ := Prism.two_near ((VF.N36.one _).trans (teeth118 r))
 exact ⟨m,r,d,w⟩
set_option maxHeartbeats 130000 in
private lemma ratio118 (s:Slot) : s.t/s.a ≤ 2*(2*(s.self/s.mu)) := by
 have e := (div_le_iff₀ s.a_pos).mp s.de37
 have u : s.mu ≤ s.nu * s.b := (div_le_iff₀ s.b_pos).mp s.nu_bounds.1
 rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ s.a_pos s.mu_pos]
 calc
  _ ≤ s.t*(s.nu*(2*s.a)) := mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left e s.nu_pos.le)) s.t_pos.le
  _ = 2*(s.t*s.nu)*s.a := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [s.self_bounds.1]) s.a_pos.le
set_option maxHeartbeats 110000 in
private lemma ten118 : hsqrt gust ^ 10 = packetLog*gust := by
 have h : 0 ≤ gust := (trop_hsqrt _).1
 have k : 0 ≤ hsqrt packetLog := (trop_hsqrt _).1
 rw [show 10=2*5 by decide,pow_mul,Z37.ss h,
  show gust^5=(gust^2)^2*gust by ring,Z37.ss k,Z37.ss (logQ_large 10000003).1.le]
set_option maxHeartbeats 155000 in
lemma Ready.little (r : Ready s) : M118 2 s.t (s.a * hsqrt gust) := by
 intro h
 have a := h.mul (Grow.refl s.a⁻¹)
 rw [mul_right_comm,mul_inv_cancel₀ s.a_pos.ne',one_mul,←div_eq_mul_inv] at a
 have b := ratio118 s
 have l : Grow 2 (2*(2*(s.self/s.mu))) (s.self/s.mu) := by
  rw [two_mul,two_mul]
  have z : Grow 2 (s.self/s.mu) (s.self/s.mu) := Grow.refl _
  exact (z.add z).add (z.add z)
 have u := a.trans ((K36.rise (div_pos s.t_pos s.a_pos).le b).trans l)
 have b := (Grow.pow u 10).trans r.2.2
 have c := ten118
 have q := b.mul (Grow.refl packetLog⁻¹)
 rw [c,mul_right_comm,mul_inv_cancel₀ (logQ_large 10000003).1.ne',one_mul] at q
 have v := Grow.pow q 4
 rw [show 4=2*2 by decide,pow_mul,Z37.ss (trop_hsqrt packetLog).1,Z37.ss (logQ_large 10000003).1.le,one_pow] at v
 exact (logQ_large 10000003).2.1 v
namespace Mid
variable (r : Mid s m)
include r
lemma below : M118 (Q 1000000) (m : Hy ℝ) volLong := by
 have pl : gS.Mod packetLog := by
  have h:=Grow.trans_much (K36.same packetLog) (logQ_large 10000003).2.2
  exact Grow.trans (Grow.of_abs_le h.abs_lt.le) (N36.mq (by decide:0≤1000000))
 have h : gS.Mod (2*(s.a*gust)) := (B35.twoMod _).mul (r.ready.good.1.1.mul pl.root24.root24)
 have k : Grow (Q 1000000) (m:Hy ℝ) pencilWidth := by
  have b := r.width.2
  rw [mul_assoc pencilWidth,mul_left_comm] at b
  have t := Grow.mul (Grow.refl pencilWidth) (Grow.change h (QS_cmp 1000000).1)
  rw [mul_one] at t
  exact (K36.rise (trop_hnatCast m) b).trans t
 intro l
 have b := (l.trans k).mul (Grow.refl pencilWidth⁻¹)
 rw [volLong_real,mul_comm pencilWidth,mul_assoc,mul_inv_cancel₀ Pas.K.p.ne',mul_one] at b
 apply Q_gap (by decide:1000000<10000000)
 exact (K36.rise (Q_pos 10000000).le (le_self_pow₀ (N36.one _) (by decide : (20:ℕ)≠0))).trans b
lemma vol : Vol m := Grow.trans (Grow.of_abs_le r.below.abs_lt.le) vol_volLong
lemma cabin : m ∣ pencilWidthN * pencilWidthN := r.dyad.dvd_cabin r.vol
lemma teeth : comb ∣ m :=
 (TwoSize.qn 400000).dvd r.dyad (by rw [QN_cast]; exact (teeth118 r.ready).trans r.width.1)
omit r in
lemma fetch_id : hexp (hlog fetch) = fetch := by
 obtain ⟨j,X,h⟩ := exists_rep_hy fetch
 apply ((Lift.rep_map Real.exp (Lift.rep_map Real.log h)).eq_iff h).mpr
 exact ((plt (pz _) h).mp (Q_pos 10000001)).mono fun _ w => Real.exp_log w
omit r in
lemma blow : 0 < squall ∧ M118 2 1 squall ∧ squall ≤ Q 100000 := by
 have e (x : Hy ℝ) (h : 1 ≤ x) (l : M118 2 1 x) : M118 2 1 (hsqrt x) := by
  intro t
  have b := t.mul t
  rw [←sq,(trop_hsqrt x).2,max_eq_left (zero_le_one.trans h),one_mul] at b
  exact l b
 have a := root118 pack118
 have b := root118 a.1
 have c := root118 b.1
 have d := root118 c.1
 have l := e _ pack118 (logQ_large 10000003).2.1
 have u := e _ a.1 l
 have y := e _ b.1 u
 have t := (K36.cap (K36.same _) (logQ_large 10000003).2.2 (Q_pos _)).le
 refine ⟨zero_lt_one.trans_le d.1, e _ c.1 y, ?_⟩
 exact d.2.trans (c.2.trans (b.2.trans (a.2.trans (t.trans (Q_strictMono.monotone (by decide:0≤100000))))))
omit r in
private lemma gust_pos : 0 < gust :=
 zero_lt_one.trans_le (root118 (root118 pack118).1).1
omit r in
private lemma sq118 : squall ≤ gust :=
 (root118 (root118 (root118 (root118 pack118).1).1).1).2.trans
  (root118 (root118 (root118 pack118).1).1).2
omit r in
private lemma mul118 {x y a:Hy ℝ} (p:0<a) (h:M118 2 x y) : M118 2 (a*x) (a*y) := by
 intro t
 have v:=t.mul (Grow.refl a⁻¹)
 rw [mul_right_comm,mul_inv_cancel₀ p.ne',one_mul,mul_right_comm a,mul_inv_cancel₀ p.ne',one_mul] at v
 exact h v
omit r in
private lemma slim118 : M118 2 squall⁻¹ 1 := by
 intro h
 apply blow.2.1
 simpa only [one_mul,inv_mul_cancel₀ blow.1.ne'] using h.mul (Grow.refl squall)
private lemma slope118 : s.t * pencilWidth ≤ squall⁻¹ * m * squall⁻¹ := by
 have e := r.ready.little.abs_lt
 have u : 0<hsqrt gust := zero_lt_one.trans_le (root118 (root118 (root118 pack118).1).1).1
 rw [abs_of_pos s.t_pos,abs_of_pos (mul_pos s.a_pos u)] at e
 rw [mul_comm squall⁻¹,mul_assoc,←sq,inv_pow,Z37.ss u.le,← div_eq_mul_inv,le_div_iff₀ u]
 calc
  _ ≤ (s.a * hsqrt gust) * pencilWidth * hsqrt gust := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e.le Pas.K.p.le) u.le
  _ = pencilWidth * s.a * gust := by rw [show s.a * hsqrt gust * pencilWidth * hsqrt gust =
   pencilWidth * s.a * (hsqrt gust)^2 by ring,Z37.ss gust_pos.le]
  _ ≤ _ := r.width.1
private lemma wide118 : M118 2 (pencilWidth * s.a / gust) ((m:Hy ℝ) * squall⁻¹) := by
 have t : M118 2 1 gust := by
  intro h
  exact blow.2.1 ((K36.rise blow.1.le sq118).trans h)
 have u : M118 2 gust⁻¹ 1 := by
  intro h
  apply t
  simpa only [one_mul,inv_mul_cancel₀ gust_pos.ne'] using h.mul (Grow.refl gust)
 have p:=mul_pos Pas.K.p s.a_pos
 have l:pencilWidth*s.a ≤ (m:Hy ℝ)*squall⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ blow.1]
  exact (mul_le_mul_of_nonneg_left sq118 p.le).trans r.width.1
 rw [div_eq_mul_inv]
 intro h
 apply mul118 p u
 rw [mul_one]
 exact (K36.rise p.le l).trans h
omit r in
private lemma gap118 : M118 2 (hlog fetch) gust := by
 intro h
 have v := Grow.pow h 4
 rw [show 4=2*2 by decide,pow_mul,Z37.ss (trop_hsqrt packetLog).1,Z37.ss (logQ_large 10000003).1.le] at v
 exact logQ_gap (by decide:10000001<10000003) (v.weaken.trans (K36.pow (K36.same _) 4))
private lemma light118 : M118 2 ((m:Hy ℝ)/pencilWidth * hlog fetch) (s.a * hsqrt packetLog) := by
 have h:(m:Hy ℝ)/pencilWidth ≤ 2*(s.a*gust):=by
  rw [div_le_iff₀ Pas.K.p]
  exact r.width.2.trans_eq (by ring)
 have a:=div_nonneg (trop_hnatCast m) Pas.K.p.le
 have p:=mul_pos s.a_pos gust_pos
 have t:Grow 2 ((m:Hy ℝ)/pencilWidth) (s.a*gust):=by
  refine (K36.rise a h).trans ?_
  rw [two_mul]
  exact (Grow.refl _).add (Grow.refl _)
 have f:=mul118 p gap118
 rw [mul_assoc s.a gust gust,←sq,Z37.ss (trop_hsqrt packetLog).1] at f
 exact (t.mul (Grow.refl (hlog fetch))).trans_much f
omit r in
private lemma drive118 : 0<(drive:Hy ℝ)∧(drive:Hy ℝ)*Pas.K.P*Pas.K.B^22≤ Pas.K.S ∧
  Pas.K.S≤(drive:Hy ℝ)*(2*(Pas.K.P*Pas.K.B^22)):=
 K36.floor Pas.K.p (zero_lt_one.trans_le (Pas.K.bp _)) Pas.K.limit drive_round
omit r in
private lemma cap118 : Grow pasFuel fetch 1 :=
 (K36.rise (Q_pos _).le (Q_strictMono.monotone (by decide:10000001≤25000000))).trans (K36.same _)
omit r in
private lemma one118 : 1 ≤ hlog fetch :=
 (K36.cap (Grow.refl 1) (logQ_large 10000001).2.1 (logQ_large _).1).le
omit r in
private lemma inv118 : Grow (Q 10000000) Pas.tick⁻¹ pencilWidth := by
 refine Grow.trans (K36.rise (inv_pos.mpr tick_pos).le
  (K36.tick Pas.K.p (Pas.K.bp _) Pas.K.s drive118).2.2) ?_
 simpa only [one_mul,mul_one] using Grow.mul (Grow.weaken B35.twice (g:=Q 10000000))
  (Grow.mul (Grow.refl pencilWidth) (K36.pow (K36.same (Q 10000000)) 22))
set_option maxHeartbeats 430000 in
private lemma reach118 {i:fixed ℤ} (h:Grow 2 (i*Pas.tick) (hsqrt s.a)) :
  |(i:Hy ℝ)| ≤ m * fetch := by
 have n : gS ≤ QS 10000000 := QS_strictMono.monotone (by decide:1000000≤10000000)
 have b := r.ready.good.1
 have u := Grow.change ((b.1.root24.mul b.2.1).mono n) (QS_cmp 10000000).1
 have t := Grow.mul h.weaken inv118
 rw [mul_inv_cancel_right₀ tick_pos.ne'] at t
 have x:Grow (Q 10000000) (i:Hy ℝ) (pencilWidth*s.a):=by
  have k:=u.mul (Grow.refl (pencilWidth*s.a))
  rw [one_mul, mul_mul_mul_comm, inv_mul_cancel₀ s.a_pos.ne',mul_one] at k
  exact t.trans k
 have p:=mul_pos Pas.K.p s.a_pos
 have a:=le_mul_of_one_le_right p.le (root118 (root118 pack118).1).1
 have l:=a.trans r.width.1
 have y:=x.trans (K36.rise p.le l)
 have j : 0<(m:Hy ℝ) := p.trans_le l
 have d:=y.mul (Grow.refl (m:Hy ℝ)⁻¹)
 rw [mul_inv_cancel₀ j.ne',←div_eq_mul_inv] at d
 have g := d.trans_much (Q_gap (by decide:10000000<10000001)) |>.abs_lt
 rw [abs_div,abs_of_pos j,abs_of_pos (Q_pos _),div_lt_iff₀ j,mul_comm] at g
 exact g.le
private lemma load118 {i:fixed ℤ} (h:Grow 2 (i*Pas.tick) (hsqrt s.a)) :
  Grow pasFuel (i:Hy ℝ) pencilWidth := by
 have k:=Grow.mul r.vol cap118
 rw [mul_one] at k
 exact (Grow.of_abs_le ((r.reach118 h).trans (le_abs_self _))).trans k
omit r in
private lemma tiny118 : M118 (Q 1000000) ((volLong:Hy ℝ)*Pas.tick) 1 := by
 refine Grow.trans_much ?_ (K36.inv (Q_gap (by decide:1000000<10000000)))
 rw [volLong_real]
 refine K36.rise (mul_nonneg (mul_nonneg Pas.K.p.le (pow_pos (Q_pos _) _).le) tick_pos.le) ?_
 rw [←one_div,le_div_iff₀ (Q_pos _),tick_def]
 change Pas.K.P*Pas.K.B^20*((drive:Hy ℝ)/Pas.K.S)*Pas.K.B≤ 1
 rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ Pas.K.s,one_mul]
 have x:=drive118.2.1
 calc
  _ = (drive:Hy ℝ)*Pas.K.P*Pas.K.B^21 := by ring
  _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (N36.one _) (by decide:21≤22))
   (mul_pos drive118.1 Pas.K.p).le).trans x
lemma short {i : (fixed Real)} (h : Grow 2 i volLong) :
  M118 2 (i * Pas.tick) (hsqrt s.a) := by
 intro b
 have c:=b.weaken.mul (r.ready.good.1.1.root24.mul r.ready.good.1.2.1)
 rw [mul_one,←mul_assoc,←sq,Z37.ss s.a_pos.le,mul_inv_cancel₀ s.a_pos.ne'] at c
 exact tiny118 ((Grow.change c (QS_cmp 1000000).1).trans (h.weaken.mul (Grow.refl Pas.tick)))
omit r in
lemma wave {i : (fixed Int)} (h : Grow 2 (i * Pas.tick) (hsqrt s.a)) :
  Grow 2 (phase s.a (drive * i)) 1 := by
 rw [phase,hintCast_mul,mul_comm,mul_div_assoc,←tick_def,div_eq_mul_inv]
 have p:hsqrt s.a ≠ 0:=by
  intro e
  have u:=Z37.ss s.a_pos.le
  rw [e,zero_pow (by decide)] at u
  exact s.a_pos.ne u
 simpa only [mul_inv_cancel₀ p] using h.mul (Grow.refl (hsqrt s.a)⁻¹)
set_option synthInstance.maxSize 2048 in
def blade : Blade s m where
 ready := r.ready
 dyad := r.dyad
 teeth := r.teeth
 vol := r.vol
 w := hlog fetch
 θ := squall⁻¹
 one := one118
 capacity := by rw [fetch_id]; exact cap118
 slim := slim118
 pos := inv_pos.mpr blow.1
 inv := by rw [inv_inv]; exact blow.2.2
 slope := r.slope118
 wide := r.wide118
 light := r.light118
set_option synthInstance.maxSize 2048 in
lemma reach {i : (fixed Int)} (h : OAI.NumberTheory.RankCircuits.Growth.Grow (2) (i * Pas.tick) (hsqrt s.a)) :
  |(i : (fixed Real))| ≤ m * hexp r.blade.w := by
 change _ ≤ _ * hexp (hlog fetch)
 rw [fetch_id]
 exact r.reach118 h
set_option synthInstance.maxSize 2048 in
lemma load {i : (fixed Int)} (h : OAI.NumberTheory.RankCircuits.Growth.Grow (2) (i * Pas.tick) (hsqrt s.a)) :
  OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((i : (fixed Real))) (pencilWidth) := by
 exact r.load118 h
end Mid
end Ink
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable [PlaceAPI] {z : Archive}
 {s : Slot} {F : Cab z} {q : HParam} {x : Paint z.Spect}
 {m : (fixed Nat)} {y : HP z.Spect (HFin m)} {b : Bit z.Spect} {h : Steps z}
set_option synthInstance.maxSize 2048 in
structure Stock (F : Cab z) (s : Slot) (y : HP z.Spect (HFin m)) (b : Bit z.Spect) : Prop where
 mid : Mid s m
 yorth : hpOrth F.air.home y
 borth : hpOrth F.air.home b
 orth : hpOrth b y
set_option synthInstance.maxSize 2048 in
structure Cast (F : Cab z) (s : Slot) (y : HP z.Spect (HFin m)) (b : Bit z.Spect)
  (h : Steps z) : Prop extends Stock F s y b where
 yfree : hpFree y h
 bfree : hpFree b h
 free : hpFree F.air.home h
 small (i) : OAI.NumberTheory.RankCircuits.Growth.Grow (2) (h i * Pas.tick) (hsqrt s.a)
 far (i) : (m : (fixed Real)) ≤ |(h i : (fixed Real))|
namespace Cast
variable (c : Cast F s y b h)
include c
set_option synthInstance.maxSize 2048 in
def fan : Fan z s m where
 toBlade := c.mid.blade
 b := b
 y := y
 orth := c.orth
 h := h
 fb := c.bfree
 fy := c.yfree
 space i := ⟨c.far i,c.mid.reach (c.small i)⟩
 l := 0
 d := drive
set_option synthInstance.maxSize 2048 in
lemma ready : Pas.Ready y h :=
 ⟨c.mid.vol,fun i => c.mid.load (c.small i), c.yfree⟩
set_option synthInstance.maxSize 2048 in
lemma right_eq : c.fan.right = drive • hpNode y := by
 change iconst _ (0 : (fixed Int)) + drive • hpNode y = _
 rw [show iconst z.Spect (0 : (fixed Int)) = 0 from by apply arr_ext; intro i; rw [iconst_apply,Arr.zero_apply],zero_add]
set_option synthInstance.maxSize 2048 in
lemma right_short (i) : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (hpNode y i * Pas.tick) (hsqrt s.a) :=
 c.mid.short ((K36.rise (hpNode_bdd y i).1 (hpNode_bdd y i).2.le).trans
  (Grow.of_abs_le c.mid.below.abs_lt.le))
set_option synthInstance.maxSize 2048 in
lemma right_signal : Agree s c.fan.right 0 (iconst _ 0) := by
 intro i
 rw [c.right_eq, Arr.smul_apply,Arr.zero_apply,iconst_apply,add_zero,sub_zero]
 rw [hintCast_mul,mul_comm (Pas.drive:Hy ℝ),mul_div_assoc,← Pas.tick_def]
 exact c.right_short i
set_option synthInstance.maxSize 2048 in
lemma left_signal (hs : ∀ i, OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (h i * Pas.tick) (hsqrt s.a)) :
  Agree s c.fan.left 0 (iconst _ 0) := by
 intro i
 have t := c.right_signal i
 rw [Arr.zero_apply,iconst_apply,add_zero,sub_zero] at t
 rw [Arr.zero_apply,iconst_apply,add_zero,sub_zero]
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((((c.fan.right + drive • h) i) : (fixed Real)) / _)) (_)
 rw [Arr.add_apply,Arr.smul_apply]
 rw [hintCast_add,hintCast_mul,add_div,mul_comm (Pas.drive:Hy ℝ),mul_div_assoc,← Pas.tick_def]
 exact Much.add t (hs i)
set_option synthInstance.maxSize 2048 in
lemma right : Rig F s c.fan.right := by
 rw [c.right_eq]
 refine ⟨c.mid.ready.good,fun i => ?_,c.yorth.node.smul _⟩
 rw [Arr.smul_apply]
 exact Mid.wave (c.right_short i).grow
set_option synthInstance.maxSize 2048 in
lemma jump : Rig F s (drive • h) := by
 refine ⟨c.mid.ready.good,fun i => ?_,c.free.smul _⟩
 rw [Arr.smul_apply]
 exact Mid.wave (c.small i)
set_option synthInstance.maxSize 2048 in
lemma cut : Cut F c.fan :=
 ⟨c.borth,c.right.add c.jump,c.right⟩
set_option maxHeartbeats 325000 in
set_option synthInstance.maxSize 2048 in
lemma short_hit [Keeps z] (port : F.PortEnd) (n : NS q) (hs : ∀ i, OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (h i * Pas.tick) (hsqrt s.a)) :
  Fog 2 (((c.fan.rotor)).hook F.torch s • (F.torch.mast s) c.fan.left • (F.lamp s q)) ((F.torch.mast s) c.fan.right • (F.lamp s q)) := by
 have bz := Breeze.zero F c.mid.ready.good
 have f : hpFree c.fan.b (0 : Paint z.Spect) := by
  have w:(0:Paint z.Spect)=iconst _ (0:Hy ℝ):=by apply arr_ext;intro i;rw [iconst_apply,Arr.zero_apply]
  rw [w]
  exact Pas.constFree _ _
 have z0 : Floats z s (tack F s q c.fan.line (c.fan.b.join (0:Paint z.Spect) 0)) := by
  rw [join_zero]
  exact floats_zero c.mid.ready n c.cut.line
 have v:=Cut.sew (f:=c.fan) (x:=(0:Paint z.Spect)) (y:=(0:Paint z.Spect))
  c.cut port n bz bz f f 0 (c.left_signal hs) c.right_signal z0
 rw [tack_zero F c.mid.ready.good,tack_zero F c.mid.ready.good] at v
 exact v
set_option synthInstance.maxSize 2048 in
lemma roll_hit (n : NS q) :
  Fog 2 (((c.fan.rotor)).hook F.torch s • (F.torch.mast s) c.fan.left • (F.lamp s q))
   ((F.torch.mast s) c.fan.right • (F.torch.roll s y h) • (F.lamp s q)) := by
 let G := F.torch.gun s
 let B := z.helm s
 let T := F.torch.yaw s
 let r := c.fan.right
 let j := drive • h
 have g := F.torch.trio (live c.mid.ready.good)
 have e : G r * (F.torch.roll s y h) = B.shift y (-h) * (G r * G j) := by
  change G c.fan.right * (z.helm s).move (F.torch.gun s) y h = _
  unfold r
  rw [g.gun.move_rev c.ready,Board.wheel_eq,c.right_eq]
  simp only [mul_assoc,G,B,j,mul_inv_cancel_left]
 rw [Rotor.hook,c.fan.left_eq,c.fan.right_eq,c.fan.rotor_gap,c.fan.rotor_page,
   ← mul_smul,mul_assoc,mul_assoc,← g.gun_eq c.cut.left.load,mul_smul]
 have s0 := (F.lamp_skid c.mid.ready.good n).slip c.right.load c.jump.load
 have a := ((s0.mono (w:=2) (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat];exact Grow.weaken B35.twice)).symm.fog.smul (B.shift y (-h))).smul ((T r)⁻¹)
 rw [← mul_smul (B.shift y (-h)),← mul_smul (B.shift y (-h)),← e] at a
 replace e : (T r)⁻¹ • (G r * (F.torch.roll s y h)) • (F.lamp s q) = (F.torch.mast s) r • (F.torch.roll s y h) • (F.lamp s q) := by
  unfold G T; rw [g.gun_eq c.right.load,mul_smul,mul_smul,inv_smul_smul]
 rw [e] at a
 exact a
set_option synthInstance.maxSize 2048 in
lemma short [Keeps z] (port : F.PortEnd) (n : NS q) (hs : ∀ i, OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (h i * Pas.tick) (hsqrt s.a)) :
  Fog 2 ((F.torch.roll s y h) • (F.lamp s q)) (F.lamp s q) := by
 have a := ((c.roll_hit n).symm.trans (c.short_hit port n hs)).smul ((F.torch.mast s) c.fan.right)⁻¹
 rwa [inv_smul_smul,inv_smul_smul] at a
set_option synthInstance.maxSize 2048 in
lemma floats [Keeps z] (pas : F.PAS) (n : NS q) (a : Breeze F s x)
   (win : Fog 2 ((F.torch.roll s y h) • (F.lamp s q)) (puff F s x • (F.lamp s q)))
   {k : Steps z} (t : Rig F s k) :
   Floats z s (tack F s q k x) := by
 have g := c.mid.ready
 apply Floats.retack _ g n c.right t a
 apply c.cut.fly.handoff F.torch (floats_zero g n c.cut.left) (floats_zero g n c.right)
     (tack_still F g n _ _)
 · rw [tack_zero F g.good]
   exact (win.symm.smul _).trans (c.roll_hit n).symm
 · exact tack_bound pas g.2.1 n n (.zero F g.good) a _
end Cast
end Ink
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
section
variable {S I J K : NSA.Obj.{0}}
variable {j : Stage} {U V W A : Sample → Type}
variable {p : HP S I} {q : HP S J} {P : ∀ i, Port (U i) (V i)} {R : ∀ i, Port (U i) (W i)}
set_option maxHeartbeats 360000 in
private theorem pairRep118 (o : hpOrth p q) (s : Rep j S U) (v : Rep j I V) (w : Rep j J W)
  (a : Rep j p P) (b : Rep j q R) (g : ∀ i, (P i).Orth (R i)) :
  Rep j (hpPair p q o) (fun i => (P i).pair (R i) (g i)) := by
 let C := ad (ad (ad (ad (ad start S) I) J) p) q
 let D := (ask C (hpOrth p q)).keep o
 have h : D.valid j (fun i => ⟨⟨⟨⟨⟨⟨(),U i⟩,V i⟩,W i⟩,P i⟩,R i⟩,g i⟩) :=
  ⟨⟨⟨⟨⟨rfl,s⟩,v⟩,w⟩,a⟩,b⟩
 unfold hpPair Image.pick
 exact rep_read _ _ _ _ _ _ _ (D.sound h)
private theorem trFree118 {f : NSA.Arr S K} {F : ∀ i, U i → A i}
  (s : Rep j S U) (v : Rep j I V) (k : Rep j K A) (a : Rep j p P) (c : Rep j f F) :
  Tr j (hpFree p f) (fun i => (P i).Free (F i)) := by
 let C := ad (ad (ad (ad (ad start S) I) K) p) f
 have h : C.valid j (fun i => ⟨⟨⟨⟨⟨(),U i⟩,V i⟩,A i⟩,P i⟩,F i⟩) :=
  ⟨⟨⟨⟨⟨rfl,s⟩,v⟩,k⟩,a⟩,c⟩
 unfold hpFree pred
 exact tr_readProp _ _ _ _ (C.sound h)
set_option maxHeartbeats 510000 in
private theorem freePair118 {f : NSA.Arr S K} (o : hpOrth p q)
  (l : hpFree p f) (r : hpFree q f) : hpFree (hpPair p q o) f := by
 let C := ad (ad (ad (ad (ad (ad (ad start S) I) J) K) p) q) f
 obtain ⟨j,x,h⟩ := ((ask C (hpOrth p q)).keep o).ok
 have s := h.1.1.1.1.1.1.2
 have v := h.1.1.1.1.1.2
 have w := h.1.1.1.1.2
 have a := h.1.1.1.2
 have m := pairRep118 o s v w h.1.1.2 h.1.2 (fun i => (x i).2)
 have t := (trFree118 s v a h.1.1.2 h.2).mp l
 have u := (trFree118 s w a h.1.2 h.2).mp r
 refine (trFree118 s (rep_prod v w) a m h.2).mpr ?_
 exact (t.and u).mono fun i e => e.1.pair e.2 (x i).2
set_option maxHeartbeats 420000 in
private lemma sub118 {t:HP S I} {a:HP I K} {T:∀ i,Port (U i) (V i)} {B:∀ i,Port (V i) (A i)}
  (s:Rep j S U) (v:Rep j I V) (k:Rep j K A) (r:Rep j t T) (l:Rep j a B) :
  Rep j (hpSub t a) (fun i => (T i).sub (B i)) := by
 let C := ad (ad (ad (ad (ad start S) I) K) t) a
 have h : C.valid j (fun i => ⟨⟨⟨⟨⟨(),U i⟩,V i⟩,A i⟩,T i⟩,B i⟩) :=
  ⟨⟨⟨⟨⟨rfl,s⟩,v⟩,k⟩,r⟩,l⟩
 unfold hpSub Image.pick
 exact rep_read _ _ _ _ _ _ _ (C.sound h)
set_option maxHeartbeats 640000 in
private lemma pair118 (o:hpOrth p q) :
   hpSub (hpPair p q o) hpFst = p ∧ hpSub (hpPair p q o) hpSnd = q := by
 let C := ad (ad (ad (ad (ad start S) I) J) p) q
 obtain ⟨j,x,h⟩ := ((ask C (hpOrth p q)).keep o).ok
 have s := h.1.1.1.1.2
 have v := h.1.1.1.2
 have w := h.1.1.2
 have m := pairRep118 o s v w h.1.2 h.2 (fun i => (x i).2)
 let E := ad (ad start I) J
 have l : E.valid j (fun i => ⟨⟨(),(x i).1.1.1.1.2⟩,(x i).1.1.1.2⟩) := ⟨⟨rfl,v⟩,w⟩
 have a : Rep j (@hpFst I J) (fun i => @Port.fst ((x i).1.1.1.1.2) ((x i).1.1.1.2)) := by
   unfold hpFst Image.pick
   exact rep_read _ _ _ _ _ _ _ (E.sound l)
 have b : Rep j (@hpSnd I J) (fun i => @Port.snd ((x i).1.1.1.1.2) ((x i).1.1.1.2)) := by
   unfold hpSnd Image.pick
   exact rep_read _ _ _ _ _ _ _ (E.sound l)
 constructor
 · exact ((sub118 s (rep_prod v w) v m a).eq_iff h.1.2).mpr
    (Filter.Eventually.of_forall fun i => Port.pair_sub_fst _ _ _)
 · exact ((sub118 s (rep_prod v w) w m b).eq_iff h.2).mpr
    (Filter.Eventually.of_forall fun i => Port.pair_sub_snd _ _ _)
end
variable [PlaceAPI] {z : Archive}
 {s : Slot} {F : Cab z} {q : HParam} {x : Paint z.Spect}
 {m : (fixed Nat)} {y : HP z.Spect (HFin m)} {b : Bit z.Spect} {h : Steps z}
namespace Stock
variable [Keeps z]
variable (p : Stock F s y b) (port : F.PortEnd) (n : NS q)
include p port n
set_option synthInstance.maxSize 2048 in
lemma far_short {i : (fixed Int)} (small : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (i * Pas.tick) (hsqrt s.a)) (far : (m : (fixed Real)) ≤ |(i : (fixed Real))|) :
  Fog 2 (F.torch.roll s y (iconst _ i) • (F.lamp s q)) (F.lamp s q) := by
 have f {A} (x : HP z.Spect A) : hpFree x (iconst _ i) := Pas.constFree x i
 have g : Cast F s y b (iconst _ i) :=
  ⟨p,f _,f _,f _,fun _ => by rw [iconst_apply]; exact small.grow,
    fun _ => by rw [iconst_apply]; exact far⟩
 exact g.short port n (fun _ => by rw [iconst_apply]; exact small)
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma far_by_pair (i : (fixed Int)) (nn : 0 ≤ i) (lt : i < volLong) :
  Fog 2 (F.torch.roll s y (iconst _ i) • (F.lamp s q)) (F.lamp s q) := by
 have pp : 0 ≤ (i:Hy ℝ) := by simpa only [hintCast_zero] using (hintCast_le (α:=ℝ)).mpr nn
 have l : (i:Hy ℝ) < volLong := by simpa only [hintCast_hnatCast] using (hintCast_lt (α:=ℝ)).mpr lt
 let k : fixed Int := m
 have e : (k:Hy ℝ) = m := hintCast_hnatCast _
 have u:Grow 2 (i:Hy ℝ) volLong := K36.rise pp l.le
 have v:Grow 2 (k:Hy ℝ) volLong := by rw [e];exact Grow.of_abs_le p.mid.below.abs_lt.le
 have a := p.mid.short v
 have a' := p.mid.short (i:=((i+k:fixed ℤ):Hy ℝ)) (by rw [hintCast_add];exact u.add v)
 have hk := p.far_short port n (i:=k) a (by rw [e];exact le_abs_self _)
 have hi := p.far_short port n (i:=i+k) a' (by rw [hintCast_add,e];exact (le_add_of_nonneg_left pp).trans (le_abs_self _))
 have d := (F.lamp_skid p.mid.ready.good n).add
  (.const p.mid.vol y (p.mid.load118 (i:=i) (p.mid.short u).grow))
  (.const p.mid.vol y (p.mid.load118 (i:=k) a.grow))
 have t:iconst z.Spect i + iconst _ k = iconst _ (i+k) := by
  apply arr_ext
  intro j
  rw [Arr.add_apply,iconst_apply,iconst_apply,iconst_apply]
 rw [mul_smul,t] at d
 exact (hk.symm.smul _).trans (((d.mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat];exact Grow.weaken B35.twice)).fog).trans hi)
set_option synthInstance.maxSize 2048 in
lemma match_scalar {i : (fixed Int)} (l : OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((i : (fixed Real))) (pencilWidth)) :
  Fog 2 (F.torch.roll s y (iconst _ i) • (F.lamp s q)) (F.torch.roll s F.air.home (iconst _ i) • (F.lamp s q)) := by
 have d := F.lamp_skid p.mid.ready.good n
 exact d.tuned.align d.toLinen (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat];exact Grow.weaken B35.twice) p.yorth.symm vol_volLong p.mid.below
  (p.far_by_pair port n) l
omit port n [Keeps z] in
set_option synthInstance.maxSize 2048 in
lemma margins (i) :
  let u := margin (hpPair F.air.home y p.yorth) i
  hpOrth F.air.home u ∧ hpOrth y u := by
 have o := margin_orth (hpPair F.air.home y p.yorth) i
 have a := o.sub_left hpFst
 have b := o.sub_left hpSnd
 obtain ⟨u,v⟩:=pair118 p.yorth
 rw [u] at a; rw [v] at b
 exact ⟨a,b⟩
set_option synthInstance.maxSize 2048 in
lemma match_roll (l : Pas.Ready F.air.home h) (l' : Pas.Ready y h) :
  Fog 2 (F.torch.roll s y h • (F.lamp s q)) (F.torch.roll s F.air.home h • (F.lamp s q)) := by
 inhabit z.Spect.El
 have o := p.margins default
 have u := lamp_ramp F p.mid.ready.good n (margin (hpPair F.air.home y p.yorth) default)
 have g := (F.torch.trio (live p.mid.ready.good)).gun
 apply (u.smul (g.route_move l' o.2)).fog (u.smul (g.route_move l o.1)) (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat];exact Grow.weaken B35.twice)
 have f : hpFree (hpPair F.air.home y p.yorth) h := by
  have a := l.free; have b := l'.free
  exact freePair118 p.yorth a b
 intro i
 rw [f.margin_at]
 exact p.match_scalar port n (l.loads _)
end Stock
open NSA.Pin21
set_option synthInstance.maxSize 2048 in
def dodge {S : NSA.Obj.{0}} (m : (fixed Nat)) (k : Shift S) : Shift S :=
 by
  refine (im (ad (ad (ad start S) m) k) _).pick ?_
  rintro ⟨⟨⟨_,S⟩,m⟩,k⟩ i
  exact if k i < 0 then k i - m else k i + m
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma dodge_free {S A : NSA.Obj.{0}} {p : HP S A} {f : Paint S} (h : hpFree p f) :
  hpFree p (dodge m (tickMany f)) := by
 revert h
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad start S) A) p) f) m) Pas.tick) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,p⟩,f⟩,m⟩,t⟩ h i a
 exact congrArg (fun u:ℝ => if ⌊u/t⌋ < 0 then ⌊u/t⌋ - (m:ℤ) else ⌊u/t⌋ + (m:ℤ)) (h i a)
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma dodge_step {S : NSA.Obj.{0}} (m) (k : Shift S) (i) :
   |(dodge m k i : (fixed Real)) - k i| ≤ m ∧ (m : (fixed Real)) ≤ |(dodge m k i : (fixed Real))| := by
 refine (Pin21.ask (ad (ad (ad (ad start S) m) k) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,k⟩,i⟩
 dsimp
 have p : 0 ≤ (m : ℝ) := by positivity
 split
 · next h =>
    have e : (k i : ℝ) < 0 := by exact_mod_cast h
    push_cast; constructor
    · apply max_le <;> linarith only [p]
    · exact le_max_of_le_right (by linarith only [e])
 · next h =>
    have e : 0 ≤ (k i : ℝ) := by exact_mod_cast not_lt.mp h
    push_cast; constructor
    · apply max_le <;> linarith only [p]
    · exact le_max_of_le_left (by linarith only [e])
namespace Stock
variable (p : Stock F s y b)
include p
set_option synthInstance.maxSize 2048 in
lemma cast_dodge (a : Breeze F s x) (u : hpFree y x) (v : hpFree b x) :
  Cast F s y b (dodge m (tickMany x)) where
 toStock := p
 free := dodge_free a.free
 yfree := dodge_free u
 bfree := dodge_free v
 far i := (dodge_step ..).2
 small i := by
  have e := p.mid.short (i:=(m : (fixed Real))) (Grow.of_abs_le p.mid.below.abs_lt.le)
  have t := (dodge_step m (tickMany x) i).1
  rw [tickMany_apply] at t
  have j:Grow 2 (1:Hy ℝ) volLong := by
   rw [volLong_real]
   exact K36.rise zero_le_one (one_le_mul_of_one_le_of_one_le (N36.one _) (Pas.K.bp _))
  have d:Grow 2 (Pas.tick) (hsqrt s.a) := by
   simpa only [one_mul] using (p.mid.short j).grow
  have l := (Grow.of_abs_le ((ticks_phase (x i)).trans (le_abs_self _))).trans d
  have k:=l.add (a.small i)
  rw [sub_add_cancel] at k
  have w:Grow 2 _ (hsqrt s.a) :=
   ((Grow.of_abs_le (t.trans (le_abs_self _))).mul (Grow.refl Pas.tick)).trans e.grow
  rw [sub_mul] at w
  have q:=w.add k
  rw [sub_add_cancel] at q
  exact q
set_option synthInstance.maxSize 2048 in
private lemma near118 (n:NS q) (a:Breeze F s x)
  (l:Pas.Ready F.air.home (dodge m (tickMany x))) :
  Fog 2 (F.torch.roll s F.air.home (dodge m (tickMany x)) • (F.lamp s q)) (puff F s x • (F.lamp s q)) := by
 have e := (F.lamp_skid a.good n).near l a.ready fun i => by
  exact (Grow.of_abs_le ((dodge_step m (tickMany x) i).1.trans (le_abs_self _))).trans_much p.mid.below
 exact (e.mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat];exact Grow.weaken B35.twice)).fog
set_option synthInstance.maxSize 2048 in
lemma floats [Keeps z] (pas : F.PAS) (port : F.PortEnd) (n : NS q)
  {k} (t : Rig F s k) (a : Breeze F s x)
  (u : hpFree y x) (v : hpFree b x) :
  Floats z s (tack F s q k x) := by
 have c := p.cast_dodge a u v
 have l : Pas.Ready F.air.home _ := ⟨vol_volLong,c.ready.loads,c.free⟩
 apply c.floats pas n a _ t
 apply (p.match_roll port n l c.ready).trans
 exact p.near118 n a l
end Stock
set_option synthInstance.maxSize 2048 in
private lemma wing118 (F:Cab z) (r : Mid s m) :
   Stock F s (F.air.wing (std 4) r.cabin) F.air.probe :=
 ⟨r,F.air.orth_wing (by intro e;exact (by decide : (2:Fin 12) ≠ 4) (std_inj.mp e)), (F.air.orth_probe_wing ..).symm,
    F.air.orth_probe_wing ..⟩
set_option synthInstance.maxSize 2048 in
lemma fair [Keeps z] (pas : F.PAS) (port : F.PortEnd) (r : Ready s) (n : NS q)
  {k} (t : Rig F s k) (a : Breeze F s x)
  (mix : ∀ {A} {u : HP z.Spect A}, hpOrth F.air.mix u → hpFree u x) :
  Floats z s (tack F s q k x) := by
 obtain ⟨m,h⟩ := r.mid
 have p := wing118 F h
 exact p.floats pas port n t a (mix (F.air.orth_mix_wing ..)) (mix F.air.orth_mix_probe)
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB119
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA Growth ScaleSeq Square
open Growth.Grow renaming of_abs_le→ ga9,trans_much→ gt9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open Lift renaming plot_map₂→lp2
open NSA.Transfer.Prog renaming models_push→mpu
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→ Gm,AlmostLE→ Gl,AlmostEq→ Geq9
namespace RankCircuits
open HX HX.Obj Igneous Freeze Assembly Pas VF Prism
section
namespace Assembly.Silhouette
open Ink
variable {z:Archive}
 {X Y: ∀s,(z.main.X s).Flag}
lemma add(x:Silhouette z X)(y:Silhouette z Y):Silhouette z (fun s=>X s+Y s) where
 legal:=legal_fun fun _ _ h=>((Flag.legal_add.map (z.main.legal_X.map h)).app (x.legal.map h)).app (y.legal.map h)
 halves hs hl hr h:=by
  have a:=x.halves hs hl hr h; have b:=y.halves hs hl hr h
  refine⟨a.selfFits.add b.selfFits,a.leftFits.add b.leftFits,a.rightFits.add b.rightFits,?_⟩
  rw[Iso.move_add,←Flag.add_prod]
  rename_i s l r c
  have nn:=Flag.d₁_nonneg ((crack z hs h).move (X s)+(crack z hs h).move (Y s))
   ((X l).prod (X r)+(Y l).prod (Y r))
  apply gt9 _ (Much.add a.error b.error)
  apply Grow.of_abs_le
  rw[abs_of_nonneg nn]
  exact (Flag.d₁_add_add _ _ _ _).trans (le_abs_self _)
lemma scale(x:Silhouette z X){c:(fixed Real)}(m:gS.Mod c):Silhouette z (fun s=>(X s).scale c (m.mono (gS_G z))) where
 legal:=legal_fun fun _ _ h=>(((Flag.legal_scale.map (z.main.legal_X.map h)).app
  (x.legal.map h)).app (legal_all c _)).app (plot_proof fun _=>m.mono (gS_G z))
 halves hs hl hr h:=by
  have a:=x.halves hs hl hr h
  refine⟨a.selfFits.scale m,a.leftFits.scale m,a.rightFits.scale m,?_⟩
  rw[Iso.move_scale,←Flag.scale_prod,Flag.d₁_scale]
  rw[mul_comm]
  apply Much.mul_bounded a.error
  apply (C38.changeG (gS_G z)).mpr
  exact (B35.resMod (gS_G z) m).max gS.mod_zero
lemma ramp(z:Archive):Silhouette z z.main.rampX where
 legal:=z.main.legal_rampX
 halves {s l r} _ hs hl hr h:=by
  let f u:=(z.main.rampX_box u).fits (g:=gS) (ga9 (by norm_num))
  refine⟨f _,f _,f _,?_⟩
  rw[Flag.d₁_of_le,Flag.tr_prod,Iso.tr_move,(z.main.rampX_fair (live hl)).tr,(z.main.rampX_fair (live hr)).tr,
    (z.main.rampX_fair (live hs)).tr]
  · rw[add_zero,sub_zero]
    exact fun e=>one_ne_zero (Grow.eq_zero e)
  intro t
  rw[Iso.cut_move,Flag.cut_prod]
  simp only[crack]
  rw[Hom.image_le]
  intro _ x a
  rw[Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
  exact⟨(z.main.rampX_res (live hs) h.left t) (Hom.mem_image.mpr ⟨x,a,by simp⟩),
    (z.main.rampX_res (live hs) h.right t) (Hom.mem_image.mpr ⟨x,a,by simp⟩)⟩
private lemma crackMask{s l r:Slot}{c:(fixed Real)}(hs:s.Good gS)
  (h:s.Halves c l r)(b:Swatch z.Spect):
  (crack z hs h).image ((z.helm s).mask b).range=
   ((z.helm l).mask b).range.prod ((z.helm r).mask b).range:=by
 have a:=(z.wire (live hs)).ok_mask b
 have e:(crack z hs h).comp ((z.helm s).mask b)= (((z.helm l).mask b).prod ((z.helm r).mask b)).comp (crack z hs h).hom:=by
  simp only[crack,Board.mask]
  apply Hom.ext
  intro x
  simpa using And.intro (Hom.congr ((link_res z (live hs) h.left).seat a) x)
   (Hom.congr ((link_res z (live hs) h.right).seat a) x)
 rw[←Hom.image_top,←Hom.image_comp,e,Hom.image_comp]
 simp[Curve.Bundle.range_prod_eq]
set_option maxHeartbeats 880000 in
lemma stripe{f:Paint z.Spect}(p:Printable z.main.G f)(h: ∀i,|f i| ≤ 1):Silhouette z (fun s=>(z.helm s).stripe f) where
 legal:=by
  have t:Legal (fun (V:z.main.C.Obj) (B:Board z.Spect V) (x:Paint z.Spect)=>B.stripe x):=(((Board.legal_stripe (C:=z.main.C)).app (legal_all z.Spect)).app
   (legal_all (inferInstance:HIdx z.Spect))).app (legal_all (inferInstance:Nonempty z.Spect))
  refine legal_fun fun I s w=> ?_
  have u:=t.map (x:=fun i=>z.main.X (s i)) (z.main.legal_X.map w)
  have v:=u.app (x:=fun i=>z.helm (s i)) (z.legal_helm.map w)
  exact v.app (x:=fun _=>f) (legal_all f I)
 halves hs hl hr m:=by
  have b {s} (u:Slot.Good gS s):=(((z.wire (live u)).stripe p).box (z.wire (live u)) h).fits (g:=gS) gS.mod_one
  refine⟨b hs,b hl,b hr,?_⟩
  rename_i s l r c
  have e:(crack z hs m).move ((z.helm s).stripe f) =
    ((z.helm l).stripe f).prod ((z.helm r).stripe f) := by
   apply HX.Obj.Flag.ext
   intro t
   rw[Iso.cut_move,Flag.cut_prod]
   rw[(z.wire (live hs)).stripe p t,(z.wire (live hl)).stripe p t,(z.wire (live hr)).stripe p t,crackMask]
  rw[e,Flag.d₁_self]
  exact fun v=>one_ne_zero (Grow.eq_zero v)
variable {m:(fixed Nat)}{D:Rotor z.Spect m}{t:(fixed Real)}
lemma sorted(v:D.Valid t) (o):Silhouette z (fun s=>D.sorted z s o):=((ramp z).scale (c:=min 1 (max D.a 0)) (by
 apply gS.mod_iff.mpr
 refine⟨0,?_⟩
 rw[pow_zero,abs_of_nonneg (le_min zero_le_one (le_max_right ..))]
 exact min_le_left ..)).add (stripe (v.ink o) (D.paint_abs o))
lemma gate(v:D.Valid t)(T:Torch z):Silhouette z (D.gate T):=by
 have p:Projected z (D.pulse z):= ⟨(Rotor.legal_pulse z).app (legal_all m) |>.app (legal_all D),fun hs _ e=>(link_res z (live hs) e).pilot _⟩
 have y:Projected z (fun s=>T.yaw s (-D.k)):= ⟨legal_fun fun _ _ a=>(T.legal_yaw.map a).app (legal_all (-D.k) _),fun hs _ e=>(link_res z (live hs) e).yaw _ _⟩
 exact y.act (p.act (sorted v _))
lemma pools(s)(x:Silhouette z X)(y:Silhouette z Y):Pools gS s (fun u=>(X u).npair (Y u)):=by
 have e {a} (m:Slot.Good gS a):z.main.G.res a.mu*(X a).npair (Y a)=(X a).pair (Y a):=by
  rw[Flag.npair_eq,←z.main.volumeUnit_X (Slot.good37 m (gS_u z))]
  exact mul_div_cancel₀ _ (z.main.X a).volumeUnit_pos.ne'
 intro a l r c h _ _ ha hl hr
 rw[e ha,e hl,e hr]
 exact (x.halves ha hl hr h).pair (y.halves ha hl hr h) (gS_G z)
private lemma pools_sub{G g:Scale}{s:Slot}{f f' :Slot→G.R}
  (p:Pools g s f)(q:Pools g s f'):Pools g s (fun u=>f u-f' u):=by
 intro a l r c h e t ha hl hr
 rw[mul_sub,mul_sub,mul_sub,sub_add_sub_comm]
 exact AlmostEq.sub (p h e t ha hl hr) (q h e t ha hl hr)
open NSA.Transfer.Prog
private lemma b94(s:Slot)(n:fixed ℕ):Legal (fun i:HFin n=>s.sector i):=by
 refine legal_fun fun I i hi=> ?_
 have hv:Plot (fun j=>hval (i j)):=by
  apply plot_read
  exact plot_push _ _ (plot_push _ _ (legal_auto empty I) (legal_auto n I)) hi
 have hr:Plot (fun j=>s.rim (i j)):=lp2 (· + · :ℝ→ℝ→ℝ) (legal_auto (hlog s.a) I)
   (lp2 (· * · :ℝ→ℝ→ℝ) (Lift.plot_map (fun k:ℕ=>(k:ℝ)) hv)
    (legal_auto (s.threadWidth n) I))
 have hI:Plot (fun j=>(s.sector (i j)).I):=by
  simp_rw [Slot.sector_I]
  exact lp2 logBand hr (legal_auto (s.threadWidth n) I)
 have ht:Plot (fun j=>(s.sector (i j)).t):=by
  simp_rw [Slot.sector_t]
  exact legal_auto s.t I
 have e (u:Slot):u=Slot.mk u.I u.t u.t_pos u.b_le:=Slot.ext (by simp) (by simp)
 rw[show (fun j=>s.sector (i j))=(fun j=>Slot.mk (s.sector (i j)).I
  (s.sector (i j)).t (s.sector (i j)).t_pos (s.sector (i j)).b_le) from funext fun _=>e _]
 apply plot_read
 exact plot_assumeProof _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) hI) ht)
set_option maxHeartbeats 760000 in
lemma pooled{s:Slot}{n:(fixed Nat)} [Nonempty (HFin n)] (hs:s.Good gS)(m:gS.Mod n)
  {A B: ∀s,(z.main.X s).Flag}(x:Silhouette z X)(y:Silhouette z Y)
  (a:Silhouette z A)(b:Silhouette z B):
  let f:=fun t=>((X t).npair (A t)-(Y t).npair (A t)) - ((X t).npair (B t)-(Y t).npair (B t))
  (∀i:HFin n,Gm (2) (f (s.sector i)) (1))→Gm (2) (f s) (1):=by
 intro f h
 have p:Pools gS s f:=pools_sub (pools_sub (x.pools s a) (y.pools s a))
  (pools_sub (x.pools s b) (y.pools s b))
 have l:Legal f:=by
  refine legal_fun fun I t e=> ?_
  have k:=Flag.legal_npair.map (z.main.legal_X.map e)
  have sub:=Scale.legal_sub (G:=z.main.G)
  exact (sub.map ((sub.map ((k.app (x.legal.map e)).app (a.legal.map e))).app
   ((k.app (y.legal.map e)).app (a.legal.map e)))).app
   ((sub.map ((k.app (x.legal.map e)).app (b.legal.map e))).app
    ((k.app (y.legal.map e)).app (b.legal.map e)))
 haveI:gS.Small (HFin n):=⟨inferInstance,by rw[hcard_hFin]; exact m⟩
 haveI:Testable (HFin n):=Scale.Small.testable gS _
 have c:=mean_close (p:=fun i:HFin n=>f (s.sector i)) (y:=0) (v:=2)
  (legal_fun fun _ _ e=>l.map ((b94 s n).map e))
  (fun i=>by change Much 2 (f (s.sector i)-0) 1; rw[sub_zero]; exact h i)
 have t:=p.mean m (gS_G z) hs l
 have u:AlmostEq 2 (f s) (ravg (fun i:HFin n=>f (s.sector i))):=fun w=>t (Grow.weaken w)
 have b:=AlmostEq.trans u c
 change Much 2 (f s-0) 1 at b
 rwa [sub_zero] at b
end Assembly.Silhouette
end
section
namespace Ink
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{V:C.Obj}(u v w:V.Aut)
def returner:((HX.Obj.prod (V) (V))).Aut where
 hom:=u.symm.hom.prod v.symm.hom
 bijective:=by
  apply Hom.bijective_of_inverse (u.hom.prod v.hom) <;> intro x <;> simp
lemma return_graph:returner u v•w.graph.flag=(v⁻¹*w*u).graph.flag:=by
 have e:(returner u v).image w.graph=(v⁻¹*w*u).graph:=by
  apply HX.Obj.Sub.ext
  intro x
  rw[←(returner u v).apply_symm_apply x]
  generalize (returner u v).symm x=y
  rw[Iso.apply_mem_image,Hom.mem_graph,Hom.mem_graph]
  rw[Iso.mul_apply,Iso.mul_apply]
  change _↔v.symm (w (u (((u.symm.hom.prod v.symm.hom) y).fst)))= ((u.symm.hom.prod v.symm.hom) y).snd
  simp
 apply HX.Obj.Flag.ext
 intro t
 rw[Flag.smul_eq,Iso.cut_move,Sub.cut_flag,Sub.cut_flag]
 split_ifs <;> simp[e]
lemma fog_all{X Y:V.Flag}(h:Fog 2 X Y) {k}(m:Grow (2) (k) (1)):Gm (2) (X.unitPt.gap Y.unitPt k) (1):=by
 rcases le_total k 1 with e|e
 · refine gt9 (ga9 ?_) h
   rw[abs_of_nonneg (X.unitPt.gap_nonneg Y.unitPt k)]
   exact (X.unitPt.gap_mono Y.unitPt e).trans (le_abs_self _)
 · have u:=X.unitPt.gap_mul Y.unitPt 1 e
   rw[mul_one] at u
   refine gt9 (ga9 ?_) (Much.mul_bounded h m)
   rw[abs_of_nonneg (X.unitPt.gap_nonneg Y.unitPt k),mul_comm]
   exact u.trans (le_abs_self _)
set_option maxHeartbeats 480000 in
lemma rotate{X Y L R:V.Flag}{e:ℝ}
  (l:Capped ((u•X).nd₁ L) (e/2))
  (r:Capped ((v•Y).nd₁ R) (e/2))
  (f:Fog 2 (w•L) R)
  {k}(m:Grow (2) (k) (1)):
  Capped ((V.unitView.act (v⁻¹*w*u) X.unitPt).gap Y.unitPt k) e:=by
 let X' :=v⁻¹•w•u•X
 let L' :=v⁻¹•w•L
 let R' :=v⁻¹•R
 have a:Capped (X'.unitPt.gap L'.unitPt k) (e/2):=by
  refine Capped.down ?_ (AlmostLE.of_le (X'.unitPt.gap_le_d₁ L'.unitPt k))
  change Capped (X'.nd₁ L') _
  rw[act_nd₁ v⁻¹ (w•u•X) (w•L),act_nd₁ w (u•X) L]
  exact l
 have b:Capped (R'.unitPt.gap Y.unitPt k) (e/2):=by
  refine Capped.down ?_ (AlmostLE.of_le (R'.unitPt.gap_le_d₁ Y.unitPt k))
  change Capped ((v⁻¹•R).nd₁ Y) _
  rw[←act_nd₁ v (v⁻¹•R) Y,smul_inv_smul,HX.Obj.Flag.nd₁_comm]
  exact r
 rw[←unit_smul,mul_smul,mul_smul]
 have c:=fog_all (f.smul v⁻¹) m
 have d:=a.add b
 rw[add_halves] at d
 change Capped (X'.unitPt.gap Y.unitPt k) e
 refine d.down (AlmostLE.trans (AlmostLE.of_le ((X'.unitPt.gap_triangle L'.unitPt Y.unitPt k).trans
  (add_le_add_right (L'.unitPt.gap_triangle R'.unitPt Y.unitPt k) _))) ?_)
 have h:AlmostEq 2 (L'.unitPt.gap R'.unitPt k) 0:=by
  change Much 2 (_-0) 1
  rw[sub_zero]
  exact c
 simpa only [zero_add] using AlmostLE.add (AlmostLE.refl (X'.unitPt.gap L'.unitPt k)) (AlmostLE.add h.le (AlmostLE.refl (R'.unitPt.gap Y.unitPt k)))
private lemma twice9{K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y:K}(h:Much 2 (x/(2*y)) 1):Much 2 (x/y) 1:=by
 have b:Grow (2:K) 2 1:=by
  simpa only [one_add_one_eq_two] using Grow.add (Grow.refl (g:=(2:K)) 1) (Grow.refl 1)
 have e:x/(2*y)*2=x/y:=by rw[div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]; ring
 rw[←e]
 exact Much.mul_bounded h b
private lemma b95{K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [EmbedStd K] {x y u t q:K}{a:ℝ}(p:AlmostLE q x (y+t*u))(h:Much 2 (y/u) 1)
  (e:HasSt t a)(k:0<u⁻¹)(b:Grow q u⁻¹ 1):Capped (x/u) a:=by
 have r:=AlmostLE.mul_right_nonneg p k.le b
 rw[add_mul,mul_assoc t,mul_inv_cancel₀ (inv_pos.mp k).ne',mul_one,←div_eq_mul_inv,←div_eq_mul_inv] at r
 have l:AlmostLE 2 (x/u) (y/u+t):=fun m=>r (Grow.weaken m)
 have d:AlmostEq 2 (y/u) 0:=by
  change Much 2 (_-0) 1
  rw[sub_zero]
  exact h
 apply (Capped.st e).down
 apply AlmostLE.trans l
 simpa only [zero_add] using AlmostLE.add d.le (AlmostLE.refl t)
private lemma carry9{H G:Scale}{x y u:G.R}{v:fixed ℝ}
  (l:H≤G)(m:G.Mod v)(h:AlmostLE (G.res H.v) x (y+u))
  (p:AlmostLE H.v u.val v):AlmostLE (G.res H.v) (-y) (-x+G.res v):=by
 have b:=(C38.pass l (x:=u) (y:=G.res v)).mpr (B35.seq p (B35.left l (Scale.res_approx m)))
 exact almost_shift h b (by ring)
variable [PlaceAPI]
 [SQ.Passage] [SQ.PassagePlus] {z:Archive} [Keeps z]
 {s:Slot}{m:(fixed Nat)}{D:Rotor z.Spect m}(g:Fly z s D)
 (T:Torch z)
open scoped Square.CastFees
include g
set_option maxHeartbeats 620000 in
lemma Fly.gauge
   {X Y L R:(z.main.X s).Flag}{e a b:ℝ}
   {u v:(z.main.X s).Aut}{c d:(fixed Real)}
   (l:Capped ((u•X).nd₁ L) (e/2))
   (r:Capped ((v•Y).nd₁ R) (e/2))
   (f:Fog 2 (D.hook T s•L) R)
   (j:Gm (2) (s.self) (s.mu))(k:Gm (2) (D.bill) (s.a))
   (fr:z.main.Freight s u.hom (c*s.mu))(ca:HasSt c a)
   (gs:z.main.Freight s v.hom (d*s.mu))(db:HasSt d b):
   Gauge (z.torque.body s 0) X.unitPt Y.unitPt e (a+b):=by
 let Z:=g.packet T
 have zp:Z.Within 0 1:=(g.toll T).within
 let h:=returner u v
 intro t p
 refine⟨v⁻¹*D.hook T s*u,h•Z,
   rotate u v _ l r f (EmbedStd.bounded t),zp.move _,?_,?_⟩
 · rw[←return_graph]
   have o:=((g.flies T).act h).err
   rw[HX.Obj.volume_pair (g.ready.mass z)] at o
   unfold Z
   exact twice9 o
 · have pc:(Square.Curve.Bundle.prod ((z.torque.body s 0)) ((z.torque.body s 0))).Budget z.main.u (Square.Curve.Bundle.prod ((z.torque.body s 0)) ((z.torque.body s 0))) h.hom ((c+d)*s.mu):=by
     rw[add_mul]
     exact (fr.inverse.sq z.torque z.main.u.mod_zero z.torque.ready_coat).prod
      (gs.inverse.sq z.torque z.main.u.mod_zero z.torque.ready_coat)
   let A:=z.torque.body s 0
   have m:=(Curve.Bundle.prod A A).dg_move (Curve.Bundle.prod A A) h zp zero_le_one
     (ml:=z.main.h.mod_zero) (mr:=z.main.h.mod_one)
   rw[←Flag.smul_eq] at m
   simp only[Scale.res_zero,Scale.res_one,sub_zero,one_mul,zero_mul] at m
   have w:Growth.Much (2) ((Square.Curve.Bundle.prod ((z.torque.body s 0)) ((z.torque.body s 0))).height Z) (1):=g.duty_free T j k
   unfold Curve.Bundle.height at w
   rw[HX.Obj.volume_pair (g.ready.mass z),g.ready.cold_volume z] at w
   let G:=z.main.G
   have l:=z.main.ug35
   have mm:=(Slot.mu35 g.ready.good.1).mono (gS_G z)
   have im:=(Slot.miMu37 g.ready.good).mono (gS_u z)
   have cm:G.Mod (c+d):=Grow.weaken (ca.add db).bdd
   rw[g.ready.cold_volume z]
   have p:Growth.AlmostLE (z.main.G.res z.main.u.v) (-(Square.Curve.Bundle.prod ((z.torque.body s 0)) ((z.torque.body s 0))).dg (h•Z)) (
       -(Square.Curve.Bundle.prod ((z.torque.body s 0)) ((z.torque.body s 0))).dg Z+z.main.G.res ((c+d)*s.mu)):=by
     exact carry9 l (cm.mul mm)
      ((C38.pass l).mpr (B35.weaken (z.main.ur35.trans z.main.on_h.2.le)
      ((C38.pass z.main.on_G.2.1.le).mp m))) pc.2
   rw[Scale.res_mul cm mm] at p
   have eq:HasSt (G.res (c+d)) (a+b):=by
     apply HasSt.val.mp
     apply AlmostEq.trans _ (ca.add db)
     exact AlmostEq.symm (fun n=>Scale.res_approx cm (Grow.weaken n))
   have r:=Scale.res_inv mm (C38.nz (im.mono l) s.mu_pos)
   refine b95 p (twice9 w) eq ?_ ?_
   · rw[←r]
     exact C38.ip mm (im.mono l) s.mu_pos
   · rw[←r]
     apply (C38.changeG l).mpr
     rw[Scale.R.val_one]
     exact B35.resMod l im
end Ink
end
end RankCircuits
namespace RankCircuits
open HX HX.Obj Igneous Freeze Assembly Pas VF Prism
section
namespace Ink
variable [PlaceAPI] {z:Archive}{F:Cab z}
def OnTin(F:Cab z){A:NSA.Obj.{0}}(x:(NSA.Arr (z.Spect) (A))):=
 ∀i j,F.air.mix i=F.air.mix j→F.air.probe i=F.air.probe j→x i=x j
-- Private free port equivalence adapted from the P743 V036 Fits proof
section
open NSA.Pin21
variable {S A B:NSA.Obj.{0}}
private lemma b49{Γ:Type 1}{C:Context Γ}{B:NSA.Obj.{0}}{b:Γ→Type}
 {x y:B}{u v:∀t,b t}
 (_:Val C B b)(h:Val C x (a:=b) u) (k:Val C y (a:=b) v):
 Pin21.Rel C (x=y) (fun t=>u t=v t):=eqV h k
private lemma b52{x:HP S A}{f:NSA.Arr S B}:hpFree x f↔ ∀i a,f (hpPut x i a)=f i:=by
 refine (askM (ad (ad (ad (ad (ad start S) A) B) x) f) _ (by
  constructor
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2
   | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
   | apply constV | apply emptyV | apply pushV | apply typeV | apply dataD | apply propV
   | apply b49 | apply iffV | apply everyV | (intro;apply laterV) | rfl
  all_goals try (funext t;exact Eq.refl (t.1.1.2 (t.1.1.1.2.put t.1.2 t.2)=t.1.1.2 t.1.2))
  all_goals try rfl)).use ?_
 intro t;rfl
end
set_option maxHeartbeats 900000 in
lemma legal_onTin(F:Cab z) (A):Legal (OnTin F (A:=A)):=by
 refine legal_fun fun I x hx=>?_
 unfold OnTin
 refine plot_internal_forall (legal_auto z.Spect I) (plot_fun fun J r i hi=>?_)
 refine plot_internal_forall (legal_auto z.Spect J) (plot_fun fun K t j hj=>?_)
 have a:=hi.reindex t
 have b:=(hx.reindex r).reindex t
 have same {B:NSA.Obj.{0}} (v:NSA.Arr z.Spect B):=(((legal_internal_eq K).app (legal_auto B K)).app ((legal_ieval_const v).map a)).app ((legal_ieval_const v).map hj)
 have w:=((legal_ieval K).app (legal_auto z.Spect K)).app (legal_auto A K)
 have h:=((legal_internal_eq K).app (legal_auto A K)).app ((w.app b).app a)
 have p:=legal_truth_binary (fun a b=>a→b) K
 exact (p.app (same (hpGet F.air.mix))).app ((p.app (same (hpGet F.air.probe))).app (h.app ((w.app b).app hj)))
lemma OnTin.free{A B:NSA.Obj.{0}}{x:(NSA.Arr (z.Spect) (A))}(t:OnTin F x)
  {y:HP z.Spect B}(h:hpOrth F.air.mix y)(k:hpOrth F.air.probe y):
  hpFree y x:=by
 apply b52.mpr
 intro i a
 exact t _ _ (b52.mp h.symm.get i a) (b52.mp k.symm.get i a)
lemma OnTin.wing{A:NSA.Obj.{0}}{x:(NSA.Arr (z.Spect) (A))}(t:OnTin F x){m:(fixed Nat)}{h:m∣ _} {i}:hpFree (F.air.wing i h) x:=
 t.free (F.air.orth_mix_wing ..) (F.air.orth_probe_wing ..)
lemma OnTin.float [Keeps z] (pas:F.PAS)(port:F.PortEnd)
  {x:Paint z.Spect}(t:OnTin F x){s:Slot}(r:Ready s)
  {q:HParam}(n:NS q) {k}(l:Rig F s k)(a:Breeze F s x):
  Floats z s (tack F s q k x):=by
 have tt:TwoSize 2:=by
  refine⟨1,?_⟩
  have h:=Lift.rep_map₂ (fun x y:ℕ=>x^y) (rep_std .first 2) (rep_std .first 1)
  exact ((rep_std .first (2:ℕ)).eq_iff h).mpr (Filter.Eventually.of_forall fun _=>by norm_num)
 have d:=tt.dvd_cabin (by
  unfold Vol
  rw[hnatCast_ofNat]
  refine Grow.trans (Grow.weaken (grow_std 2)) (ga9 ?_)
  exact (Q_large 1000000000).2.abs_lt.le)
 obtain⟨m,h⟩:=r.mid
 obtain⟨b⟩:=Pas.portBool
 have p:Stock F s (F.air.wing (std 4) h.cabin) (hpSub (F.air.wing (std 5) d) b):= ⟨h,F.air.orth_wing (fun e=>(by decide:(2:Fin 12)≠4) (std_inj.mp e)),
   (F.air.orth_wing (fun e=>(by decide:(2:Fin 12)≠5) (std_inj.mp e))).sub_right _,
   (F.air.orth_wing (fun e=>(by decide:(5:Fin 12)≠4) (std_inj.mp e))).sub_left _⟩
 exact p.floats pas port n l a t.wing
  (t.free ((F.air.orth_mix_wing ..).sub_right _) ((F.air.orth_probe_wing ..).sub_right _))
lemma tack_shell(F:Cab z){q:HParam}(n:NS q) (k x):Silhouette z (fun s=>tack F s q k x):=
 (Projected.mast F k).act ((Projected.swing F _ x).act (F.silhouette_lamp n))
private lemma b42(G:Scale)(c:fixed ℝ):G.Mod (min 1 (max c 0)):=by
 apply G.mod_iff.mpr
 refine⟨0,?_⟩
 rw[pow_zero,abs_of_nonneg (le_min zero_le_one (le_max_right ..))]
 exact min_le_left ..
def wheat(F:Cab z)(s:Slot)(p:HParam)(k:Steps z)
  (x f:Paint z.Spect)(c:(fixed Real)):=
 tack F s p k x+(z.helm s).stripe f+(z.main.rampX s).scale (min 1 (max c 0)) (b42 _ _)
set_option maxHeartbeats 1800000 in
lemma legal_wheat(F:Cab z):Legal (wheat F):=by
 have t:Legal (fun (V:z.main.C.Obj) (B:Board z.Spect V) (x:Paint z.Spect)=>B.stripe x):=(((Board.legal_stripe (C:=z.main.C)).app (legal_all z.Spect)).app
   (legal_all (inferInstance:HIdx z.Spect))).app (legal_all (inferInstance:Nonempty z.Spect))
 refine legal_fun fun I s a=>plot_fun fun J r p b=>plot_fun fun K u k d=>
  plot_fun fun L v x e=>plot_fun fun M w f g=>plot_fun fun N y c h=>?_
 have p:=(((legal_tack F).map a).reindex r).app b
 have q:=(((p.reindex u).app d).reindex v).app e
 have j:=(((a.reindex r).reindex u).reindex v).reindex w
 have X:=z.main.legal_X.map j
 have l:=((t.map X).app (z.legal_helm.map j)).app g
 have m:=((Flag.legal_add.map X).app (q.reindex w)).app l
 have n:=j.reindex y
 have P:=z.main.legal_X.map n
 have C:=lp2 (min:ℝ→ℝ→ℝ) (legal_all (1:fixed ℝ) N)
  (lp2 (max:ℝ→ℝ→ℝ) h (legal_all (0:fixed ℝ) N))
 exact ((Flag.legal_add.map P).app (m.reindex y)).app
  ((((Flag.legal_scale.map P).app (z.main.legal_rampX.map n)).app C).app (plot_proof fun i=>b42 _ (c i)))
def scraps(F:Cab z)(p q:HParam){m:(fixed Nat)}(s:Slot)
  (D:Rotor z.Spect m)(o:Orders z.Spect)(x f:Paint z.Spect)(c:(fixed Real)):=
 let X:=wheat F s p D.k x f c
 let Y:=tack F s q D.k x
 let B:=D.gate F.torch s
 let C:=D.sorted z s o
 (X.npair B-Y.npair B)-(X.npair C-Y.npair C)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
lemma legal_scraps(F:Cab z):Legal (@scraps _ z F):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ t _ c=>plot_fun fun _ u _ d=>
  plot_fun fun I v D e=>plot_fun fun J w _ f=>plot_fun fun K y _ g=>plot_fun fun L h _ k=>plot_fun fun N i _ l=>?_
 have m:=(c.reindex u).reindex v
 have s:=d.reindex v
 have p:=(((a.reindex r).reindex t).reindex u).reindex v
 have q:=((b.reindex t).reindex u).reindex v
 have V:=z.main.legal_X.map s
 have E:=Flag.legal_npair.map V
 have X:Plot (fun j=>(D j).k):=by
  unfold Prism.Rotor.k
  apply Transfer.Prog.plot_read
  exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) e
 have B:=((Prism.Rotor.legal_gate F.torch).map m |>.app e).app s
 have C:=((((Prism.Rotor.legal_sorted z).map m).app e).app s).reindex w |>.app f
 have A:=((((legal_wheat F).map s).app p).app X).reindex w
 have U:=(((((A.reindex y).app g).reindex h).app k).reindex i).app l
 have R:=(((((legal_tack F).map s).app q).app X).reindex w).reindex y |>.app g
 have P:=((((E.reindex w).reindex y).reindex h).reindex i)
 have H:=P.app U
 have T:=P.app ((R.reindex h).reindex i)
 have B':=(((B.reindex w).reindex y).reindex h).reindex i
 have C':=((C.reindex y).reindex h).reindex i
 exact (Scale.legal_sub.map ((Scale.legal_sub.map (H.app B')).app (T.app B'))).app
  ((Scale.legal_sub.map (H.app C')).app (T.app C'))
def Glaze(z:Archive){m:(fixed Nat)}(D:Rotor z.Spect m)
  (o:Orders z.Spect)(f:Paint z.Spect):=
 Printable z.main.G f∧(∀i,|f i| ≤ 1)∧D.ordered o f
omit [PlaceAPI] in
set_option maxHeartbeats 1500000 in
lemma legal_glaze(z:Archive):Legal (@Glaze z):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ t _ c=>plot_fun fun I v f d=>?_
 unfold Glaze
 have u:=((legal_printable (G:=z.main.G) I).app (legal_all z.Spect I)).app (legal_all (inferInstance:HIdx z.Spect) I)
 refine (legal_and.map (u.app d)).app ((legal_and.map ?_).app ?_)
 · refine plot_internal_forall (legal_auto z.Spect I) (plot_fun fun J k x e=>?_)
   have T:=((((legal_ieval J).app (legal_all z.Spect J)).app (legal_all (fixed ℝ) J)).app (d.reindex k)).app e
   exact legal_truth.map (lp2 (fun x y:ℝ=>x≤y) (legal_abs.map T) (legal_all (1:fixed ℝ) J))
 · unfold Prism.Rotor.ordered
   apply Transfer.Prog.plot_readProp
   exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (Transfer.Prog.plot_push _ _ (legal_auto _ I) (((a.reindex r).reindex t).reindex v))
     ((b.reindex t).reindex v)) (c.reindex v)) d
variable {p q:HParam}{s:Slot}
 {m:(fixed Nat)}{D:Rotor z.Spect m}{o:Orders z.Spect}{x f w:Paint z.Spect}
lemma Glaze.shell(F:Cab z)(g:Glaze z D o f)(n:NS p) (k x c):Silhouette z (fun s=>wheat F s p k x f c):=
 ((tack_shell F n k x).add (.stripe g.1 g.2.1)).add
  ((Silhouette.ramp z).scale (b42 _ c))
omit [PlaceAPI] in
private lemma press_add{G:Scale}{κC:HX.Sig G}{C:HX G κC}{V:C.Obj}{X Y Z:V.Flag}
  (d:Grow (2) (X.nd Y) (1))(b:Z.box 1):Grow (2) ((X+Z).nd Y) (1):=by
 have e:(X+Z).nd X^2=Z.nnorm^2:=by
  simp only[Flag.nd,Flag.unitPt_add,Flag.nnorm]
  let j:=Arena.Pt.joint X.unitPt Z.unitPt; apply j.stat_eq (j.stat_d (j.rep_add j.rep_X j.rep_Y) j.rep_X) (j.stat_norm j.rep_Y); apply j.of_all; intro x y; ring
 have m:=b.nnorm G.mod_one (by norm_num)
 rw[Scale.res_one] at m
 have k:=(sq_eq_sq₀ (Flag.nd_nonneg _ _) (Flag.nnorm_nonneg _)).mp e
 refine Grow.trans (ga9 ?_) ((ga9 (x:=(X+Z).nd X) (by rw[k,abs_of_nonneg (Flag.nnorm_nonneg _),abs_one]; exact m)).add d)
 rw[abs_of_nonneg (Flag.nd_nonneg _ _)]
 exact ((X+Z).nd_triangle X Y).trans (le_abs_self _)
set_option maxHeartbeats 1300000 in
lemma scarce [Keeps z] (pas:F.PAS)(port:F.PortEnd)
   (r:Rated z s D)
   (k:Rig F s D.k)(t:Breeze F s x)(a:OnTin F x)
   (aw:OnTin F w)(u:hpFree D.strip w)(e:Agree s D.k x w)
   (n:NS p)(n' :NS q)
   (o' :hpFree D.strip o)(g:Glaze z D o f) (c):
   Gm (2) (scraps F p q s D o x f c) (1):=by
 have l {p} (h:NS p):=tack_cargo port r.ready h k t e aw.wing
   (a.float pas port r.ready h k t) o
 apply r.quota o' (fun p _=>spool_per u p) _ (l n')
 · apply press_add (press_add (tack_bound pas r.ready.2.1 n n' t t _) _)
   · apply ((z.main.rampX_box s).scale _ (b42 _ c)).mono
     exact (mul_le_of_le_one_left (by norm_num:(0:fixed ℝ)≤1/2) (max_le (min_le_left ..) zero_le_one)).trans (by norm_num)
   exact ((z.wire (live k.good)).stripe g.1).box (z.wire (live k.good)) g.2.1
 · refine ((l n).stripe r.ready g.1 g.2.1 (Grow.refl _) g.2.2).ramp r.ready (c:=min 1 (max c 0)) ?_
   apply Grow.of_abs_le
   rw[abs_of_nonneg (le_min zero_le_one (le_max_right ..)),abs_one]
   exact min_le_left ..
end Ink
end
end RankCircuits
end OAI.NumberTheory
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB119
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA Growth ScaleSeq Square
open Growth.Grow renaming of_abs_le→ ga9,trans_much→ gt9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open Lift renaming plot_map₂→lp2
open NSA.Transfer.Prog renaming models_push→mpu
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→ Gm,AlmostLE→ Gl,AlmostEq→ Geq9
namespace RankCircuits
open HX HX.Obj Igneous Freeze Assembly Pas VF Prism
section
namespace Ink
def taut(s:Slot):=Ready s∧Gm (2) (s.self) (s.mu)
variable {s:Slot}
structure Knife (s:Slot) where
 m:(fixed Nat)
 g:(fixed Int)
 blade:Blade s m
 pos:0<g
 span:Gm (2) ((m:(fixed Real))) (g)
 fetch:(g:(fixed Real))≤ m*hexp blade.w
 reach:Gm (2) ((g:(fixed Real))) (shearBase*hsqrt s.a)
 bill:Gm (2) ((m:(fixed Real))/pencilWidth*blade.w) (s.a)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
private lemma rs9{x:fixed ℝ}(p:0≤x):hsqrt x^2=x:=(trop_hsqrt _).2.trans (max_eq_left p)
private lemma rp9{x:fixed ℝ}(p:0<x):0<hsqrt x:=(trop_hsqrt _).1.lt_of_ne (by intro e; have:=rs9 p.le; rw[←e,zero_pow (by decide)] at this; exact p.ne this)
private lemma lg9{x y:fixed ℝ}(p:0≤x)(h:x≤y):Grow 2 x y:=ga9 ((abs_of_nonneg p).le.trans (h.trans (le_abs_self _)))
private lemma ms9{x y:fixed ℝ}(p:y≠0)(h:Much 2 x 1):Much 2 (y*x) y:=by
 intro k
 have:=k.mul (Grow.refl y⁻¹)
 rw[mul_inv_cancel₀ p,mul_right_comm,mul_inv_cancel₀ p,one_mul] at this
 exact h this
private lemma sr9{x:fixed ℝ}(p:0≤x)(h:Much 2 x 1):Much 2 (hsqrt x) 1:=by
 intro k
 exact h (by simpa only [one_pow,rs9 p] using k.pow 2)
set_option maxHeartbeats 1300000 in
lemma slim(h:taut s): ∃t:(fixed Real),0<t∧Gm (2) (t) (1)∧ Gm (2) (s.t) (s.a*t*t*t)∧squall⁻¹≤t:=by
 have ap:=s.a_pos
 have tp:=s.t_pos
 have m:Much 2 (s.t/s.a) 1:=by
  intro g
  apply h.2
  have a:=g.mul (Grow.refl s.mu)
  rw[one_mul] at a
  refine a.trans ((lg9 (mul_pos (div_pos tp ap) s.mu_pos).le ?_).trans
   (show Grow 2 (4*s.self) s.self by simpa only [one_mul,std_ofNat] using (grow_std 4).mul (Grow.refl s.self)))
  have k:=(div_le_iff₀ s.b_pos).mp s.nu_bounds.1
  have j:=k.trans (mul_le_mul_of_nonneg_left s.b_le s.nu_pos.le)
  rw[div_mul_eq_mul_div,div_le_iff₀ ap]
  calc
   _≤ s.t*(s.nu*(2*s.a)):=mul_le_mul_of_nonneg_left j tp.le
   _=4*(s.t*s.nu/2)*s.a:=by ring
   _≤_:=by gcongr; exact s.self_bounds.1
 let u:=s.t/s.a
 let r:=hsqrt (hsqrt u)
 have pu:=div_pos tp ap
 have pr:=rp9 (rp9 pu)
 have p:=Mid.blow
 have q:=inv_pos.mpr p.1
 have a:=sr9 (rp9 pu).le (sr9 pu.le m)
 have c:Much 2 squall⁻¹ 1:=by
  intro g
  exact p.2.1 (by simpa only [one_mul,inv_mul_cancel₀ p.1.ne'] using g.mul (Grow.refl squall))
 refine⟨r+squall⁻¹,add_pos pr q,Much.add a c,?_,le_add_of_nonneg_left pr.le⟩
 have e:s.a*r*r*r*r=s.t:=by
  rw[show s.a*r*r*r*r=s.a*(r^2)^2 by ring,rs9 (rp9 pu).le,rs9 pu.le,mul_div_cancel₀ _ ap.ne']
 rw[←e]
 refine Much.trans_grow (ms9 (mul_pos (mul_pos (mul_pos ap pr) pr) pr).ne' a) (lg9 (by positivity) ?_)
 gcongr <;> exact le_add_of_nonneg_right q.le
lemma slim_log{t:(fixed Real)}(p:0<t)(c:Gm (2) (t) (1)):hexp (hlog (2/t))=2/t∧1≤hlog (2/t)∧Gm (2) (t*hlog (2/t)) (1):=by
 have e:std (Real.exp 1)≤2/t:=by
  rw[le_div_iff₀ p,mul_comm]
  exact (le_abs_self _).trans ((Much.abs_lt (Much.mul_bounded c (grow_std (Real.exp 1)))).le.trans
    (by rw[abs_one]; exact one_le_two))
 have b:hexp (hlog (2/t))=2/t∧1≤hlog (2/t)∧hlog (2/t)≤2*hsqrt (2/t):=by
  obtain⟨j,a,h⟩:=er9 (2/t)
  have u:=(ple (rep_std j (Real.exp 1)) h).mp e
  have z:=Lift.rep_map Real.log h
  have hr:Rep j (hsqrt (2/t)) (fun i=>Real.sqrt (a i)):=rep_read _ (fun _:(_:PUnit.{1}) × ℝ=>ℝ) (fun x=>Real.sqrt x.2) _
     (fixed ℝ) _ _ (mpu _ (fun _=>ℝ) (fixed ℝ) _ (2/t) _ _ models_empty h)
  refine⟨((Lift.rep_map Real.exp z).eq_iff h).mpr ?_,(ple (rep_std j (1:ℝ)) z).mpr ?_,
    (ple z (pm (rep_std j (2:ℝ)) hr)).mpr ?_⟩ <;>
    filter_upwards [u] with i hi <;> have w:=(Real.exp_pos _).trans_le hi
  · exact Real.exp_log w
  · exact (Real.le_log_iff_exp_le w).mpr hi
  have h:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr w)
  rw[Real.log_sqrt w.le] at h
  linarith
 refine⟨b.1,b.2.1,?_⟩
 have k:=mul_le_mul_of_nonneg_left b.2.2 p.le
 refine gt9 (lg9 (mul_pos p (zero_lt_one.trans_le b.2.1)).le k) ?_
 intro g
 have v:=g.pow 2
 rw[one_pow,mul_pow,mul_pow,rs9 (div_pos zero_lt_two p).le,show t^2*(2^2*(2/t))=t*8 by field_simp; ring] at v
 exact Much.mul_bounded c (grow_std 8) v
private lemma cm9{x y z:fixed ℝ}(p:z≠0)(h:Much 2 x y):Much 2 (x*z) (y*z):=by
 intro k
 exact h (by simpa only [mul_inv_cancel_right₀ p] using k.mul (Grow.refl z⁻¹))
private lemma ml9{x y:fixed ℝ}(p:0≤y)(h:Much 2 x y):x≤y:=(le_abs_self _).trans ((Much.abs_lt h).le.trans (abs_of_nonneg p).le)
private lemma qm9{i j:ℕ}(h:i≤j):Grow (Q j) (Q i) 1:=Grow.base_of_le (by rw[abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]; exact Q_strictMono.monotone h)
private lemma qg9{x:fixed ℝ}{i:ℕ}(h:(QS 200000).Mod x)(k:200000≤ i):Grow (Q i) x 1:=(Grow.change h (QS_cmp _).1).change (qm9 k)
lemma gm9{g x y:fixed ℝ}(a:Grow g x 1)(b:Grow g y 1):Grow g (x*y) 1:=by simpa only [one_mul] using a.mul b
private lemma win9{x y g:fixed ℝ}(h:Grow g x 1)(k:Much g 1 y):Much 2 x y:=fun e=>k ((Grow.weaken e).trans h)
private lemma same9{x y:fixed ℝ}(p:0≤x)(h:x≤2*y):Grow 2 x y:=(lg9 p h).trans (by simpa only [one_mul,std_ofNat] using (grow_std 2).mul (Grow.refl y))
set_option maxHeartbeats 3400000 in
lemma sharp(h:taut s):Nonempty (Knife s):=by
 have j:=h.1.1
 obtain⟨t,p,c,a,b⟩:=slim h
 have ps:=Mid.blow.1
 have it:=(inv_le_comm₀ p ps).mpr b
 have inv:=it.trans Mid.blow.2.2
 have ga:=s.a_pos
 have gp:=Q_pos 1000000000
 have tt:t≤1:=ml9 zero_le_one c
 have bb:Q 400000≤pencilWidth*s.a*t:=by
   have f:=gm9 (gm9 (qm9 (le_refl 400000)) (qg9 j.1.2.1 (by decide)))
    (Grow.trans (Grow.weaken (lg9 (inv_pos.mpr p).le inv)) (qm9 (by decide)))
   have g:=ml9 gp.le (win9 f (Q_gap (by decide)))
   rw[mul_inv_le_iff₀ p,mul_inv_le_iff₀ ga] at g
   rwa [mul_right_comm] at g
 have one:=(ml9 (Q_pos _).le (Q_large _).2).trans bb
 obtain⟨m,d,u⟩:=Prism.two_near one
 have lp:=mul_pos gp ga
 obtain⟨g,_,v⟩:=Prism.two_near (one.trans (mul_le_of_le_one_right lp.le tt))
 have l:=slim_log p c
 have gl:=(trop_hsqrt (hsqrt packetLog)).1
 have gl2:=(trop_hsqrt packetLog).1
 have sg:squall^4=gust:=by
   rw[show 4=2*2 by decide,pow_mul,rs9 (trop_hsqrt gust).1,rs9 gl]
 have ss:=ml9 ps.le Mid.blow.2.1
 have gs:1≤hsqrt packetLog:=by
   rw[←rs9 gl2]
   change 1≤gust^2
   rw[←sg]
   exact one_le_pow₀ (one_le_pow₀ ss)
 have wide:Much 2 1 (gust*t*t):=by
   apply Much.trans_grow Mid.blow.2.1
   apply lg9 ps.le
   rw[←sg]
   calc
    _≤ squall^2:=le_self_pow₀ ss (by decide)
    _=squall^4*squall⁻¹*squall⁻¹:=by field_simp
    _≤_:=by gcongr
 have mp:=(mul_pos lp p).trans_le u.1
 have gp' :=lp.trans_le v.1
 have bill:Much 2 (m/pencilWidth*hlog (2/t)) s.a:=by
   refine gt9 (same9 (mul_pos (div_pos mp gp) (zero_lt_one.trans_le l.2.1)).le ?_)
    (ms9 ga.ne' l.2.2)
   rw[div_mul_eq_mul_div,div_le_iff₀ gp]
   exact (mul_le_mul_of_nonneg_right u.2 (zero_le_one.trans l.2.1)).trans_eq (by unfold pencilWidth; ring)
 have vol:Vol m:=by
   refine Grow.trans (Grow.weaken (same9 mp.le u.2)) ?_
   rw[mul_assoc]
   simpa only [mul_one] using (Grow.refl pencilWidth).mul
    (gm9 (qg9 j.1.1 (by decide:200000≤25000000)) (Grow.weaken (Much.grow c)))
 have span:Much 2 (m:fixed ℝ) g:=gt9 (same9 mp.le u.2) (Much.trans_grow (ms9 lp.ne' c) (lg9 lp.le v.1))
 have reach:Much 2 (g:fixed ℝ) (shearBase*hsqrt s.a):=by
   have root:=j.1.1.root24
   have k:=win9 (gm9 (qm9 (le_refl 1000000000)) (qg9 root (by decide))) (Q_expU_gap _ 5119).2
   apply gt9 (same9 gp'.le v.2)
   have o:=cm9 (rp9 ga).ne' k
   rwa [mul_assoc,←sq,rs9 ga.le] at o
 refine⟨⟨m,g,⟨h.1,d,(TwoSize.qn _).dvd d (bb.trans u.1),vol,hlog (2/t),t,l.2.1,?_,c,p,inv,?_,?_,
   Much.trans_grow bill (lg9 ga.le (le_mul_of_one_le_right ga.le gs))⟩,?_,?_,?_,?_,bill⟩⟩
 · rw[l.1,div_eq_mul_inv]
   exact gm9 (Grow.weaken (grow_std 2)) ((Grow.weaken (lg9 (inv_pos.mpr p).le inv)).trans (qm9 (by decide)))
 · have x:=ml9 (mul_pos (mul_pos (mul_pos ga p) p) p).le a
   calc
    _≤ s.a*t*t*t*pencilWidth:=mul_le_mul_of_nonneg_right x gp.le
    _=t*(pencilWidth*s.a*t)*t:=by ring
    _≤_:=by gcongr; exact u.1
 · have gpos:=zero_lt_one.trans_le (one_le_pow₀ (n:=4) ss)
   rw[sg] at gpos
   have wa:=cm9 (div_pos lp gpos).ne' wide
   rw[one_mul,show gust*t*t*(pencilWidth*s.a/gust)=pencilWidth*s.a*t*t by field_simp] at wa
   exact Much.trans_grow wa (lg9 (mul_pos (mul_pos lp p) p).le (mul_le_mul_of_nonneg_right u.1 p.le))
 · exact (hintCast_lt (α:=ℝ)).mp (by simpa only [hintCast_hnatCast,hintCast_zero] using! gp')
 · simpa only [hintCast_hnatCast] using! span
 · change _≤_*hexp (hlog (2/t))
   rw[hintCast_hnatCast,l.1,←mul_div_assoc,le_div_iff₀ p]
   exact (mul_le_mul_of_nonneg_right v.2 p.le).trans ((show 2*(pencilWidth*s.a)*t=pencilWidth*s.a*t*2 by ring).le.trans (mul_le_mul_of_nonneg_right u.1 zero_le_two))
 · simpa only [hintCast_hnatCast] using! reach
private lemma launch(s:Slot)(x:ℝ)
  (g:(fixed Int))(p:0<g)(c:Growth.Much (2) ((g:(fixed Real))) (shearBase*hsqrt s.a)):
  ∃d:(fixed Int),HasSt (phase s.a (d*g)) x:=by
 have b:0< (g:fixed ℝ):=by simpa only [hintCast_zero] using (hintCast_lt (α:=ℝ)).mpr p
 let t:=(g:(fixed Real))/shearBase/hsqrt s.a
 have u:=(Q_expU_gap 0 5119).1
 have v:=rp9 s.a_pos
 have n:0<t∧Much 2 t 1:=by
  refine⟨div_pos (div_pos b u) v,fun e=>c ?_⟩
  have z:=e.mul (Grow.refl (shearBase*hsqrt s.a))
  rwa [one_mul,show t*(shearBase*hsqrt s.a)=g by unfold t; rw[div_div,mul_comm shearBase]; field_simp] at z
 let d:=hfloor (std x/t)
 have r:=Cash.NSARules.hyper_floor (std x/t)
 have a:(d:fixed ℝ)*t≤ std x:=(le_div_iff₀ n.1).mp r.1
 have q:std x< ((d:fixed ℝ)+1)*t:=(div_lt_iff₀ n.1).mp r.2
 have m: |(d:fixed ℝ)*t-std x| ≤ t:=by rw[abs_le]; constructor <;> linarith[n.1]
 refine⟨d,?_⟩
 have e:phase s.a (d*g)=d*t:=by unfold phase t; rw[hintCast_mul]; ring
 rw[e]
 exact gt9 (ga9 (m.trans (le_abs_self _))) n.2
def faces{S:NSA.Obj.{0}}(s:Slot)(k:Shift S)(v:ℝ):=
 ∀i,HasSt (phase s.a (k i)) v
set_option maxHeartbeats 2500000 in
lemma head [PlaceAPI]
  {z:Archive}(F:Cab z)(h:taut s)(v w:ℝ):
  ∃m,∃f:Fan z s m,Cut F f∧Gm (2) (f.rotor.bill) (s.a)∧f.b=hpSub F.air.mix hpSnd∧
    faces s f.left v∧faces s f.right w:=by
 have r:=h.1.good
 obtain⟨k⟩:=sharp h
 have j:0< (k.g:fixed ℝ):=by simpa only [hintCast_zero] using (hintCast_lt (α:=ℝ)).mpr k.pos
 obtain⟨d,a⟩:=launch s (v-w) k.g k.pos k.reach
 have ge:1≤ (k.g:fixed ℝ):=by
  obtain⟨J,a,hg⟩:=er9 k.g
  apply (ple (po J) (phint hg)).mpr
  filter_upwards [(plt (pz J) hg).mp k.pos] with i hi
  exact_mod_cast (show 1≤a i by omega)
 obtain⟨l,t⟩:=launch s w 1 (by exact (plt (pz .first) (po .first)).mpr (Eventually.of_forall fun _=>zero_lt_one))
  (by rw[hintCast_one]; exact gt9 (lg9 zero_le_one ge) k.reach)
 rw[mul_one] at t
 let y:=F.air.wing (std 5) (k.blade.dyad.dvd_cabin k.blade.vol)
 let f:Fan z s k.m:= ⟨k.blade,hpSub F.air.mix hpSnd,y,(F.air.orth_mix_wing ..).sub_left _,iconst _ k.g,
    hpFree.const _ _,hpFree.const _ _,
    fun _=>by rw[iconst_apply,abs_of_pos j]; exact⟨ml9 j.le k.span,k.fetch⟩,l,d⟩
 have v' :faces s f.right w:=by
  intro i
  rw[Fan.right,Arr.add_apply,Arr.smul_apply,iconst_apply,phase_add]
  change HasSt (phase s.a l+phase s.a (d*hpNode y i)) w
  have o:Much 2 (phase s.a (d*hpNode y i)) 1:=by
    have n:=hpNode_bdd y i
    have e:Much 2 ((hpNode y i:fixed ℝ)/k.g) 1:=by
     intro g
     have u:=g.mul (Grow.refl (k.g:fixed ℝ))
     rw[one_mul,div_mul_cancel₀ _ j.ne'] at u
     exact k.span (u.trans (lg9 n.1 n.2.le))
    convert Much.mul_bounded e a.bdd using 1
    unfold phase
    rw[hintCast_mul,hintCast_mul]
    have pj:=j.ne'
    field_simp
    <;> ring
  exact t.of_approx (by change Much 2 (_-phase s.a l) 1; rwa [add_sub_cancel_left])
 have u' :faces s f.left v:=by
  intro i
  rw[Fan.left,show f.d=d from rfl,show f.h=iconst _ k.g from rfl]
  rw[Arr.add_apply,Arr.smul_apply,iconst_apply,phase_add]
  simpa only [smul_eq_mul,add_sub_cancel] using (v' i).add a
 have oy:hpOrth F.air.home y:=F.air.orth_wing (fun h=>(by decide:(2:Fin 12)≠5) (std_inj.mp h))
 have fr:hpFree F.air.home f.right:=by
  apply hpFree.add
  · exact hpFree.const _ _
  · exact oy.node.smul _
 have fl:hpFree F.air.home f.left:=by
    rw[Fan.left,show f.h=iconst _ k.g from rfl]
    apply fr.add
    exact hpFree.smul _ (hpFree.const _ _)
 exact⟨_,f,⟨(F.air.orth_mix_wing ..).symm.sub_right _,⟨r,fun i=>(u' i).bdd,fl⟩,
  ⟨r,fun i=>(v' i).bdd,fr⟩⟩,by rw[f.bill]; exact k.bill,rfl,u',v'⟩
end Ink
end
section
namespace Ink
open scoped Whisk
open Filter
variable [PlaceAPI] {z : Archive} {F : Cab z}
def Batch (u : (fixed Real)) (s : Slot) :=
 (OAI.NumberTheory.RankCircuits.Growth.Grow (u) (s.a) (1)) ∧ (OAI.NumberTheory.RankCircuits.Growth.Grow (u) (1) (s.a)) ∧ (OAI.NumberTheory.RankCircuits.Growth.Grow (u) (s.t) (1)) ∧ (OAI.NumberTheory.RankCircuits.Growth.Grow (u) (1) (s.t)) ∧ (OAI.NumberTheory.RankCircuits.Growth.Grow (u) (1) (s.ell))
def Butter (F : Cab z) {m : (fixed Nat)} (s : Slot) (D : Rotor z.Spect m)
  (x w : Paint z.Spect) :=
 D.Valid s.t ∧ (m : (fixed Real)) ≤ pencilWidth ∧
 OnTin F D.k ∧ (∀ i, |(D.k i : (fixed Real))/shearBase| ≤ 1) ∧
 OnTin F x ∧ (∀ i, |x i| ≤ 1) ∧
 OnTin F w ∧ hpFree D.strip w ∧
 (∀ i, |(D.k i : (fixed Real))/shearBase + x i - w i| ≤ (Q 0)⁻¹)
set_option maxHeartbeats 2200000 in
lemma legal_butter (F : Cab z) : Legal (@Butter _ z F) := by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ t D c=>
   plot_fun fun _ u _ d=>plot_fun fun I v _ e=>?_
 have m:=(((a.reindex r).reindex t).reindex u).reindex v
 have s:=((b.reindex t).reindex u).reindex v
 have l:=(c.reindex u).reindex v
 have x:=d.reindex v
 let R:=fun i=>D (u (v i))
 have k:Plot (fun i=>(R i).k):=by
   unfold Prism.Rotor.k
   apply Transfer.Prog.plot_read
   exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) l
 have h:Plot (fun i=>(R i).θ):=by
   unfold Prism.Rotor.θ
   apply Transfer.Prog.plot_read
   exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) l
 have g:Plot (fun i=>(R i).a):=by
   unfold Prism.Rotor.a
   apply Transfer.Prog.plot_read
   exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) l
 have w:Plot (fun i=>(R i).w):=by
   unfold Prism.Rotor.w
   apply Transfer.Prog.plot_read
   exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) l
 have y:Plot (fun i=>(R i).gap):=by
   unfold Prism.Rotor.gap
   apply Transfer.Prog.plot_read
   exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) l
 have n:=Lift.plot_map (fun i:ℕ=>(i:ℝ)) m
 have one:=legal_auto (1:fixed ℝ) I
 have z0:=legal_auto (0:fixed ℝ) I
 have L {A B:I→fixed ℝ} (p:Plot A) (q:Plot B):=legal_truth.map (lp2 (fun i j:ℝ=>i≤j) p q)
 have T {A:I→fixed ℝ} (p:Plot A):=legal_truth.map (lp2 (fun i j:ℝ=>i<j) z0 p)
 have H:=(legal_and.map (T h)).app ((legal_and.map (L h one)).app
   (L (Lift.plot_map (fun i:ℝ=>i⁻¹) h) (legal_auto (Q 100000) I)))
 have G:=(legal_and.map (T g)).app (L g one)
 have M:=lp2 (fun i j:ℝ=>i*j) (Lift.plot_map Stamp.t s) (legal_auto pencilWidth I)
 have N:=lp2 (fun i j:ℝ=>i*j) (lp2 (fun i j:ℝ=>i*j) g n) h
 have W:=lp2 (fun i j:ℝ=>i*j) n (Lift.plot_map Real.exp w)
 have S:=legal_auto z.Spect I
 unfold Butter Prism.Rotor.Valid
 refine (legal_and.map ((legal_and.map H).app ((legal_and.map G).app ((legal_and.map (L M N)).app
   ((legal_and.map ((legal_and.map (L one w)).app ?_)).app ?_))))).app
   ((legal_and.map (L n (legal_auto pencilWidth I))).app ((legal_and.map ((legal_onTin F _).map k)).app
   ((legal_and.map ?_).app ((legal_and.map ((legal_onTin F _).map x)).app ((legal_and.map ?_).app
   ((legal_and.map ((legal_onTin F _).map e)).app ((legal_and.map ?_).app ?_)))))))
 · refine plot_internal_forall S (plot_fun fun J q i hi=>?_)
   have u:=((((legal_ieval J).app (S.reindex q)).app (legal_auto (fixed ℤ) J)).app (y.reindex q)).app hi
   have Y:=legal_abs.map (Lift.plot_map (fun i:ℤ=>(i:ℝ)) u)
   exact (legal_and.map (legal_truth.map (lp2 (fun i j:ℝ=>i≤j) (n.reindex q) Y))).app
    (legal_truth.map (lp2 (fun i j:ℝ=>i≤j) Y (W.reindex q)))
 · apply Transfer.Prog.plot_readProp
   exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) (legal_auto _ I)) S) l
 · refine plot_internal_forall S (plot_fun fun J q i hi=>?_)
   have u:=((((legal_ieval J).app (S.reindex q)).app (legal_auto (fixed ℤ) J)).app (k.reindex q)).app hi
   have Y:=lp2 (fun i j:ℝ=>i/j) (Lift.plot_map (fun i:ℤ=>(i:ℝ)) u) (legal_auto shearBase J)
   exact legal_truth.map (lp2 (fun i j:ℝ=>i≤j) (legal_abs.map Y) (one.reindex q))
 · refine plot_internal_forall S (plot_fun fun J q i hi=>?_)
   have u:=((((legal_ieval J).app (S.reindex q)).app (legal_auto (fixed ℝ) J)).app (x.reindex q)).app hi
   exact legal_truth.map (lp2 (fun i j:ℝ=>i≤j) (legal_abs.map u) (one.reindex q))
 · have z':Plot (fun i=>(R i).strip):=by
    unfold Prism.Rotor.strip
    apply Transfer.Prog.plot_read
    exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) m) l
   unfold hpFree NSA.Pin21.pred NSA.Pin21.ad NSA.Pin21.extend
   dsimp only [Pin21.im]
   apply Transfer.Prog.plot_readProp
   refine Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (Transfer.Prog.plot_push _ _ (legal_auto _ I) ?_) (legal_auto _ I)) z') e
   unfold Prism.Pages ProdObj
   apply Transfer.Prog.plot_readType
   refine Transfer.Prog.plot_push _ _ (legal_auto _ I) ?_
   unfold HFin
   apply Transfer.Prog.plot_readType
   exact Transfer.Prog.plot_push _ _ (legal_auto _ I) m
 · refine plot_internal_forall S (plot_fun fun J q i hi=>?_)
   have z':=(((legal_ieval J).app (S.reindex q)).app (legal_auto (fixed ℝ) J))
   have u:=((((legal_ieval J).app (S.reindex q)).app (legal_auto (fixed ℤ) J)).app (k.reindex q)).app hi
   have Y:=lp2 (fun i j:ℝ=>i/j) (Lift.plot_map (fun i:ℤ=>(i:ℝ)) u) (legal_auto shearBase J)
   have D':=lp2 (fun i j:ℝ=>i-j) (lp2 (fun i j:ℝ=>i+j) Y ((z'.app (x.reindex q)).app hi)) ((z'.app (e.reindex q)).app hi)
   exact legal_truth.map (lp2 (fun i j:ℝ=>i≤j) (legal_abs.map D') (legal_auto (Q 0)⁻¹ J))
variable {s : Slot}
section
omit [PlaceAPI]
private lemma bg9 (b:Batch 2 s) (G:Scale):s.Good G:=
 ⟨⟨Grow.weaken b.1,Grow.weaken b.2.1.inv_bounded,Grow.weaken b.2.2.1⟩,
   Grow.weaken b.2.2.2.1.inv_bounded,Grow.weaken b.2.2.2.2.inv_bounded⟩
lemma Batch.good (b:Batch 2 s):s.Good gS:=bg9 b _
private lemma strips : ∃ n : (fixed Nat), (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) ((n : (fixed Real)))) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((n : (fixed Real))^10) (packetLog) :=
 by
  have t:=logQ_large 30
  have a:=Qbits_cmp 30
  have e:=t.2.1.trans_grow (lg9 t.1.le a.1)
  refine ⟨Qbits 30,e,Much.grow (win9 ?_ (logQ_gap (by decide:30<10000003)))⟩
  have k:=Grow.trans (Grow.weaken (same9 (trop_hnatCast _) a.2)) (Grow.base_of_le (le_refl _))
  simpa only [one_pow] using k.pow 10
private lemma vg9 (b:Batch 2 s) {n:fixed ℕ} (i:HFin n):
   Grow 2 (s.sector i).a 1 ∧ Grow 2 1 (s.sector i).a:=
 ⟨(same9 (s.sector i).a_pos.le ((s.sector i).lt.le.trans ((s.sector_posn i).2.trans s.b_le))).trans b.1,
   b.2.1.trans (lg9 s.a_pos.le (s.sector_posn i).1)⟩
private lemma nmod9 {n:fixed ℕ} (p:Much 2 1 (n:fixed ℝ)) (q:Grow 2 ((n:fixed ℝ)^10) packetLog)
  {i:ℕ}: (QS i).Mod (n:fixed ℝ):=by
 have h:1≤(n:fixed ℝ):=by simpa only [abs_one,abs_of_nonneg (trop_hnatCast _)] using p.abs_lt.le
 have a:Grow (Q i) packetLog 1:=by
  apply Grow.base_of_le
  exact ((Grow.trans_much (Grow.base_of_le (le_refl _)) (logQ_large 10000003).2.2).abs_lt.le.trans
    (by rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)];exact Q_strictMono.monotone (Nat.zero_le _)))
 exact Grow.change (Grow.trans (Grow.weaken ((lg9 (trop_hnatCast _) (le_self_pow₀ h (by decide:10≠0))).trans q)) a) (QS_cmp _).2
private lemma narrow (b : Batch 2 s) {n : (fixed Nat)} (p : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) ((n : (fixed Real))))
   (q : OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((n : (fixed Real))^10) (packetLog)) (i : HFin n) :
   Ready (s.sector i) := by
 have d:0<(n:fixed ℝ):=lt_of_le_of_ne (trop_hnatCast _) (Much.nonzero p).symm
 have l:=(lg9 s.ell_pos.le s.ell_lt.le)
 have r:Grow 2 (s.sector i).ell⁻¹ n:=by
   rw [s.sector_ell,inv_div,div_eq_mul_inv]
   simpa only [mul_one] using (Grow.refl (n:fixed ℝ)).mul b.2.2.2.2.inv_bounded
 refine ⟨s.sector_good (bg9 b _) (nmod9 p q) i,?_,Grow.trans ?_ q⟩
 · rw [s.sector_ell]
   intro g
   have m:=Grow.mul g (Grow.refl (n:fixed ℝ))
   rw [one_mul,div_mul_cancel₀ _ d.ne'] at m
   exact p (m.trans l)
 have t:=(s.sector i).self_bounds.2
 have x:=lg9 (s.sector i).self_pos.le t
 rw [s.sector_t,div_eq_mul_inv] at x
 have h:=x.trans (gm9 b.2.2.1 (gm9 (gm9 b.2.2.1 (grow_std 2)) (vg9 b i).2.inv_bounded))
 rw [div_eq_mul_inv,Slot.mu,mul_inv,s.sector_t]
 apply Grow.pow
 simpa only [one_mul] using h.mul (b.2.2.2.1.inv_bounded.mul r)
end
private lemma sq9 {x:fixed ℝ} (p:0≤x) (g:Grow 2 1 x):Grow 2 1 (hsqrt x):=by
 by_contra f
 have k:Much 2 (hsqrt x) 1:=f
 apply k.mul_bounded k.grow
 rwa [←sq,rs9 p]
private lemma qsq9 {x:fixed ℝ} (p:0≤x) (g:Much 2 1 x):Much 2 1 (hsqrt x):=by
 intro f
 exact g (by simpa only [rs9 p,one_pow] using f.pow 2)
private lemma invt9 {x:fixed ℝ} (g:Much 2 1 x):Much 2 x⁻¹ 1:=by
 intro a
 exact g (by simpa only [one_mul,inv_mul_cancel₀ g.nonzero] using a.mul (Grow.refl x))
set_option maxHeartbeats 1850000 in
private lemma lip {m : (fixed Nat)} {D : Rotor z.Spect m} {x w}
   (h : Butter F s D x w) (b : Batch 2 s)
   (l : OAI.NumberTheory.RankCircuits.Growth.Grow (2) (hexp D.w) (1))
   {v : Slot} (r : Ready v) (a : OAI.NumberTheory.RankCircuits.Growth.Grow (2) (v.a) (1) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (v.a)) (e : v.t = s.t) :
   Rated z v D ∧ Rig F v D.k ∧ Breeze F v x ∧ Agree v D.k x w := by
 rcases h with ⟨d,u,k,small,t,y,_,_,err⟩
 have p:=sq9 v.a_pos.le a.2
 have e' {x:fixed ℝ} (u:|x|≤1):Grow 2 x 1:=Grow.of_abs_le (u.trans_eq abs_one.symm)
 have j:Rig F v D.k:=⟨r.good,fun i=>by
   unfold phase
   rw [div_eq_mul_inv _ (hsqrt _)]
   exact gm9 (e' (small i)) p.inv_bounded,k.wing⟩
 have T:Much 2 1 (hsqrt packetLog):=qsq9 (logQ_large _).1.le (logQ_large _).2.1
 have B:=rp9 (show 0<packetLog from (logQ_large _).1)
 refine ⟨?_,j,⟨r.good,fun i=>(e' (y i)).trans p,t.wing⟩,fun i=>Grow.trans_much
   (Grow.of_abs_le ((err i).trans (le_abs_self _))) ((invt9 (Q_large 0).2).trans_grow p)⟩
 have m₁:Vol m:=Grow.weaken (lg9 (trop_hnatCast _) u)
 refine ⟨r,by rwa [e],⟨m₁,Grow.weaken l,j.load⟩,?_,?_⟩
 · have w:=Q_pos 1000000000
   have h:Grow 2 pencilWidth (m*D.θ):=by
     have f:=d.slope.trans (show D.a*(m:fixed ℝ)*D.θ≤ m*D.θ by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (trop_hnatCast _) d.a) d.pos.le)
     have y:=b.2.2.2.1.mul (Grow.refl pencilWidth)
     rw [one_mul] at y
     exact y.trans (lg9 (mul_nonneg s.t_pos.le w.le) f)
   rw [div_eq_mul_inv,mul_assoc]
   have g:=Much.mul_bounded (invt9 (qsq9 B.le T)) a.1
   rw [mul_comm] at g
   exact (ms9 w.ne' g).trans_grow h
 · have h:D.w≤hexp D.w:=by
     obtain ⟨i,c,t⟩:=exists_rep_hy D.w
     exact (ple t (Lift.rep_map Real.exp t)).mpr (Filter.Eventually.of_forall fun i=>
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
   have r':Grow 2 D.bill 1:=gm9 (lg9 (div_nonneg (trop_hnatCast _) (Q_pos _).le)
     ((div_le_one (Q_pos _)).mpr u)) ((lg9 (zero_le_one.trans d.one) h).trans l)
   apply Grow.trans_much r'
   exact T.trans_grow (by simpa only [one_mul] using a.2.mul (Grow.refl (hsqrt packetLog)))
variable [Keeps z]
def Discrepancy (F : Cab z) (p q : HParam) (u : (fixed Real)) :=
 ∀ (s : Slot) (m : (fixed Nat)) (D : Rotor z.Spect m), Batch u s → (OAI.NumberTheory.RankCircuits.Growth.Grow (u) (hexp D.w) (1)) →
 ∀ x w, Butter F s D x w → ∀ o, hpFree D.strip o → ∀ f, Glaze z D o f → ∀ c,
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (u) ((scraps F p q s D o x f c).val) (1)
private lemma raw (pas : F.PAS) (port : F.PortEnd) {p q} (h : NS p) (k : NS q) :
  Discrepancy F p q 2 := by
 obtain ⟨n,r,d⟩ := strips
 have : Nonempty (HFin n) := by
  have u:0<(n:fixed ℝ):=lt_of_le_of_ne (trop_hnatCast _) (Much.nonzero r).symm
  obtain ⟨i,v,h⟩:=exists_rep_hy n
  have e:0<n:=(hnatCast_lt (α:=ℝ)).mp (by rw [hnatCast_zero];exact u)
  apply (Transfer.tr_nonempty _ _ (rep_hfin h)).mpr
  exact ((plt (pz i) h).mp e).mono fun _ u=>⟨⟨0,u⟩⟩
 intro s m D b a x w j o base f g c
 suffices Much 2 (scraps F p q s D o x f c) 1 by
  intro t
  apply this
  have w:=(C38.changeG (x:=(1:z.main.G.R)) (y:=scraps F p q s D o x f c) bot_le).mpr
  rw [Scale.v_bot,Scale.res_ofNat] at w
  exact w t
 have A := g.shell F h D.k x c
 have B := tack_shell F k D.k x
 have T := Silhouette.gate j.1 F.torch
 have U := Silhouette.sorted j.1 o
 have ss : ∀ i : HFin n, OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (scraps F p q (s.sector i) D o x f c) (1) := by
  intro i
  obtain ⟨r',k',x',e⟩:=lip j b a (narrow b r d i) (vg9 b i) (s.sector_t i)
  rcases j with ⟨_,_,_,_,t,_,tw,u,_⟩
  exact scarce pas port r' k' x' t tw u e h k base g c
 have zzz:=Silhouette.pooled (Batch.good b) (nmod9 r d) A B T U ss
 exact zzz
set_option maxHeartbeats 2400000 in
lemma crisp (pas : F.PAS) (port : F.PortEnd) {p q} (h : NS p) (k : NS q) :
  ∀ᶠ u in Swell, Discrepancy F p q u := by
 have l:⊥ < z.main.G:=(z.main.gaps.1.trans z.main.ur).trans z.main.rG
 suffices ∀ᶠ u in Swell,
    ∀ (m : (fixed Nat)) (D : Rotor z.Spect m) s x w o f c,
    Batch u s → (OAI.NumberTheory.RankCircuits.Growth.Grow (u) (hexp D.w) (1)) →
    Butter F s D x w → hpFree D.strip o → Glaze z D o f →
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (u) ((scraps F p q s D o x f c).val) (1) from
  this.mono (fun _ v s m D b a x w j o base f g c =>
    v m D s x w o f c b a j base g)
 apply swDeck
 iterate 6 apply swPair
 apply swIntro
 intro f
 unfold Batch
 refine Whisk.overspill ?_ (fun i b a j base g=>raw pas port h k _ _ _ b a _ _ j _ base _ g _)
 rw [Whisk.Test.mk_all]
 simp only [Whisk.Test.mk_imp,Whisk.Test.mk_nand,Whisk.Test.mk_ngrow,
  Whisk.Test.neg_const,Whisk.Test.mk_small,Whisk.Test.mk_eq]
 apply Legal.app ((Whisk.Test.legal_all.app (legal_auto ShelfGrid)).app (legal_auto (inferInstance:Testable ShelfGrid)))
 refine legal_fun fun I i hi=>?_
 have u:=(legal_ieval_const f).map hi
 have split {A B:NSA.Obj.{0}} {r:I→ProdObj A B} (g:Plot r):
    Plot (fun i=>ifst (r i)) ∧ Plot (fun i=>isnd (r i)):=by
  constructor
  · unfold ifst
    apply Transfer.Prog.plot_read
    exact Transfer.Prog.plot_push _ _ (legal_auto _ I) g
  · unfold isnd
    apply Transfer.Prog.plot_read
    exact Transfer.Prog.plot_push _ _ (legal_auto _ I) g
 obtain ⟨u,c⟩:=split u
 obtain ⟨u,e⟩:=split u
 obtain ⟨u,o⟩:=split u
 obtain ⟨u,w⟩:=split u
 obtain ⟨u,x⟩:=split u
 obtain ⟨d,s⟩:=split u
 have deck {r:I→packetDeck z.Spect} (g:Plot r):Plot (fun i=>Prism.tag (r i)) ∧ Plot (fun i=>badge (r i)):=by
  constructor
  · unfold Prism.tag
    apply Transfer.Prog.plot_read
    exact Transfer.Prog.plot_push _ _ (legal_auto _ I) g
  · unfold badge
    apply Transfer.Prog.plot_read
    exact Transfer.Prog.plot_push _ _ (legal_auto _ I) g
 obtain ⟨m,D⟩:=deck d
 have B:=(legal_butter F).map m |>.app s |>.app D |>.app x |>.app w
 have J:=(legal_glaze z).map m |>.app D |>.app o |>.app e
 have R:=((((((((legal_scraps F).map (legal_auto p I)).app (legal_auto q I)).app m).app s).app D).app o).app x).app e |>.app c
 have U:=Lift.plot_map Stamp.toBand s
 have A:=Lift.plot_map Band.a U
 have L:=Lift.plot_map Band.ell U
 have T:=Lift.plot_map Stamp.t s
 have prep {n:I→fixed ℕ}{r:∀i,Rotor z.Spect (n i)} {y:I→Orders z.Spect}
    (a:Plot n) (b:Plot r) (d:Plot y):
    Plot (fun i=>hexp (r i).w) ∧ Plot (fun i=>hpFree (r i).strip (y i)):=by
  have h:Plot (fun i=>(r i).w):=by
    unfold Prism.Rotor.w
    apply Transfer.Prog.plot_read
    exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) a) b
  refine ⟨Lift.plot_map Real.exp h,?_⟩
  have z':Plot (fun i=>(r i).strip):=by
    unfold Prism.Rotor.strip
    apply Transfer.Prog.plot_read
    exact Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) a) b
  unfold hpFree NSA.Pin21.pred NSA.Pin21.ad NSA.Pin21.extend
  dsimp only [Pin21.im]
  apply Transfer.Prog.plot_readProp
  refine Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (Transfer.Prog.plot_push _ _ (legal_auto _ I) ?_) (legal_auto _ I)) z') d
  unfold Prism.Pages ProdObj
  apply Transfer.Prog.plot_readType
  refine Transfer.Prog.plot_push _ _ (legal_auto _ I) ?_
  unfold HFin
  apply Transfer.Prog.plot_readType
  exact Transfer.Prog.plot_push _ _ (legal_auto _ I) a
 obtain ⟨V,W⟩:=prep m D o
 have one {r:I→fixed ℝ} (g:Plot r):=(Whisk.Test.legal_much.map (legal_auto (1:fixed ℝ) I)).app g
 have t:=Whisk.legal_flake.map (legal_auto (0:fixed ℝ) I)
 have nil {r:I→Whisk.Flake} (g:Plot r):= (Whisk.Test.legal_both.map ((Whisk.Test.legal_le.map g).app t)).app ((Whisk.Test.legal_le.map t).app g)
 have neg {r:I→Prop} (g:Plot r):=Whisk.Test.legal_const.map (legal_not.map g)
 have join {r y:I→Whisk.Test} (a:Plot r) (b:Plot y):=(Whisk.Test.legal_either.map a).app b
 have small {r:I→fixed ℝ} (g:Plot r):=nil (Whisk.legal_flake.map g)
 exact join (join (one A) (join (small A) (join (one T) (join (small T) (small L)))))
  (join (one V) (join (neg B) (join (neg W) (join (neg J) (nil ((Whisk.legal_res l).map R))))))
end Ink
end
section
namespace Ink
def span (z : Archive) (p : Param) : ℝ :=
 z.rankR * Real.exp (p.v+p.c)
lemma reach_std (z : Archive) (p : Param) :
  flaw z (std p) = std (coarseK z.E * span z p) := by
 have c : (p.panel (Dot z.E)).swap.charge = span z p := by
  change (Panel.diag _ _ (fun _ => _)).charge = _
  rw [Panel.charge_const]
  simp [span,Dot,Archive.rankR,Param.panel]
 rw [← c]
 unfold flaw
 have h : HParam.dome z.E (std p) = std (p.panel (Dot z.E)) := Pin27.mapStd (Param.panel _) p
 rw [std_mul,h,HPanel.swap_std,HPanel.charge_std]
def tab (z : Archive) (p : Param) (e r : ℝ) :=
 2 * coarseK z.E ^ 2 * span z p * r^2 / e
lemma tab_limp (z : Archive) (p : Param) {e : ℝ} (he : 0 < e) :
  tab z p e p.θ ≤
  2 * coarseK z.E ^ 2 * Param.J z.rankR p / e := by
 rw [Param.J_eq,Param.L,tab,span]
 apply div_le_div_of_nonneg_right _ he.le
 have : 0 ≤ z.rankR * Real.exp (p.h + p.c) :=
  mul_nonneg z.rankR_pos.le (Real.exp_pos _).le
 nlinarith
variable [PlaceAPI] {z : Archive}
 {s : Slot} {F : Cab z} {p : Param} {k l : Steps z} {v w e : ℝ}
lemma corrective (p : Param) (a : Rig F s k) (b : Rig F s l)
   (h : faces s k v) (j : faces s l w)
   {x} (zipped : Breeze F s x) (he : 0 < e) :
   ∃ (u : (z.main.X s).Aut) (c : (fixed Real)),
     Capped ((u • tack F s (std p) k x).nd₁ (tack F s (std p) l x)) (e/2) ∧
     z.main.Freight s u.hom (c * s.mu) ∧
     HasSt c (tab z p e (w-v)) := by
 have ck := coarseK_pos z.E
 have cp : 0 < span z p := mul_pos z.rankR_pos (Real.exp_pos _)
 let δ := e / (2 * (coarseK z.E * span z p))
 have q : 0 < δ := by unfold δ; positivity
 have o : 0 < std δ := std_lt.mpr q
 have d : Kindling (std δ) := ⟨ml9 o.le ((invt9 (Q_large 1600).2).trans_grow ((trop_std δ).2.resolve_left o.ne')),grow_std δ⟩
 obtain ⟨i,peak⟩ := peak_exists Classical.ofNonempty s (l-k)
 have ang : HasSt (phase s.a ((l-k) i)) (w-v) := by
   rw [Arr.sub_apply,phase_sub]
   exact (j i).sub (h i)
 refine ⟨_,_,?_,(b.sub a).freight d peak ang.abs.bdd,?_⟩
 · refine Capped.down (Capped.st ?_) (girder_cross (ns_std p) a b zipped d)
   have zt : flaw z (std p) * std δ = std (e/2) := by
     rw [reach_std]
     rw [←std_mul,std_inj]
     unfold δ
     field_simp
   rw [zt]
   rw [Scale.res_std]
   exact HasSt.ofReal _ _
 · rw [show tab z p e (w-v) = coarseK z.E * (w-v)^2 / δ by
     unfold tab δ; field_simp]
   unfold fee
   rw [sq_abs]
   exact ((HasSt.of_std _).mul (ang.pow 2)).div (.of_std _) q.ne'
abbrev pullX {S : NSA.Obj.{0}} (s : Slot) (x : ℝ) : Paint S :=
 iconst S (std x * hsqrt s.a)
omit [PlaceAPI] in
lemma pull_agree (x : ℝ) (h : faces s k (v-x)) :
  Agree s k (pullX s x) (pullX s v) := by
 intro i
 rw [iconst_apply,iconst_apply]
 have eq := std_sub v x
 have t : Much 2 (phase s.a (k i) - (std v - std x)) 1 := by rw [←eq];exact h i
 rw [show (k i : (fixed Real))/shearBase + std x * hsqrt s.a - std v * hsqrt s.a =
   (phase s.a (k i) - (std v - std x))*hsqrt s.a from by
  have p := rp9 s.a_pos
  unfold phase
  rw [sub_mul, div_mul_cancel₀ _ p.ne']
  ring]
 have h':=cm9 (rp9 s.a_pos).ne' t
 rw [one_mul] at h'
 exact h'
variable [Keeps z] [SQ.Passage] [SQ.PassagePlus]
lemma gauge (pas : F.PAS) (port : F.PortEnd) (h : taut s)
  (p : Param) (a : Rig F s k) (b : Rig F s l)
  (hk : faces s k v) (hl : faces s l w)
  (signal x y : ℝ) (he : 0 < e) :
  Gauge (z.torque.body s 0)
   (tack F s (std p) k (pullX s x)).unitPt
   (tack F s (std p) l (pullX s y)).unitPt
   e (tab z p e (signal-x-v) + tab z p e (signal-y-w)) := by
 obtain ⟨m,f,c,sale,bit,L,R⟩ := head F h (signal-x) (signal-y)
 have zips (x) : Breeze F s (pullX s x) := .const F a.good (by simpa only [one_mul] using (grow_std x).mul (Grow.refl (hsqrt s.a)))
 obtain ⟨_,_,lu,fr,ca⟩ := corrective p a c.left hk L (zips x) he
 obtain ⟨_,_,rv,gs,db⟩ := corrective p b c.right hl R (zips y) he
 apply c.fly.gauge F.torch lu rv _ h.2 sale fr ca gs db
 have free {A} (u : HP z.Spect A) x : hpFree u (pullX s x) := hpFree.const _ _
 apply c.sew port (ns_std p) (zips x) (zips y) (free ..) (free ..) _
  (pull_agree x L) (pull_agree y R)
 apply fair pas port h.1 (ns_std p) c.line ((zips x).join c.orth (zips y))
 intro u b m
 rw [bit]
 exact Bit.free_join (m.symm.sub_right _) (free ..) (free ..)
end Ink
end
end RankCircuits
namespace RankCircuits
open HX HX.Obj Igneous Freeze Assembly Pas VF Prism
section
namespace Ink
def Oval(ε:(fixed Real)):=0<ε∧Gm (2) (ε) (1)∧gS.Mod ε⁻¹
def Oven(ε:(fixed Real))(s:Slot):=Oval ε∧Batch ε⁻¹ s
variable [PlaceAPI] {z:Archive}{F:Cab z}{ε:(fixed Real)}{s:Slot}
 {m:(fixed Nat)}{D:Rotor z.Spect m}
namespace Oven
variable (e:Oven ε s)
include e
omit [PlaceAPI] in
lemma good:s.Good gS:=
 let a:=e.2
 let w:=e.1.2.2
 ⟨⟨a.1.change w,a.2.1.inv_bounded.change w,a.2.2.1.change w⟩,
   a.2.2.2.1.inv_bounded.change w,a.2.2.2.2.inv_bounded.change w⟩
omit [PlaceAPI] in
lemma live:z.main.Live s:=Ink.live e.good
omit [PlaceAPI] in
lemma mass:(z.main.X s).unitView.mass=1:=by
 have l:=gS_u z
 have t:=e.good
 rw[mass_unitView,z.main.dim_X e.live,←z.main.volumeUnit_X (s:=s)
  ⟨Slot.later35 t.1 l,t.2.1.mono l,t.2.2.mono l⟩]
 exact div_self (volumeUnit_pos _).ne'
omit [PlaceAPI] in
lemma wire:(z.helm s).Covers LoadsMat:=z.wire e.live
variable (F)
abbrev topping(X:(z.main.X s).Flag):=e.wire.send F.air.probe (X.scale 2 (by simpa only [one_add_one_eq_two] using z.main.G.mod_one.add z.main.G.mod_one))
abbrev cookie(X:(z.main.X s).Flag):=e.wire.send F.air.probe (X.scale ε⁻¹ (e.1.2.2.mono (gS_G z)))
lemma topping_box{X:(z.main.X s).Flag}(b:X.box 2):(e.topping F X).box 4:=
 e.wire.send_box _ ((b.scale 2 (B35.twoMod _)).mono (by norm_num))
lemma pair(A X:(z.main.X s).Flag):(e.topping F A).npair (e.cookie F X)=2*z.main.G.res ε⁻¹*X.npair A:=by
 unfold topping cookie
 rw[e.wire.send_np e.mass,Flag.npair_comm]
 have p:0≤z.main.G.res ε⁻¹:=by
  rw [←Scale.res_zero (G:=z.main.G)]
  exact (Scale.res_le_iff z.main.G.mod_zero (e.1.2.2.mono (gS_G z))).mpr (AlmostLE.of_le (inv_pos.mpr e.1.1).le)
 simp[Flag.npair,Flag.unitPt_scale,max_eq_left p]
 ring
lemma smear{A X:(z.main.X s).Flag}(b:A.box 2)
  {Y}(y:Blur Y (e.cookie F X)):
  Geq9 (2) ((e.topping F A).npair Y) (2*z.main.G.res ε⁻¹*X.npair A):=by
 rw[←e.pair F,Flag.npair_comm,Flag.npair_comm _ (e.cookie F X)]
 apply y.pair
 have m:z.main.G.Mod 4:=by simpa only [std_ofNat] using z.main.G.mod_std 4
 have r:=(e.topping_box F b).nnorm m (by norm_num)
 rw [Scale.res_ofNat] at r
 exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg (Flag.nnorm_nonneg _),abs_of_nonneg (by norm_num:0≤(4:z.main.G.R))]; exact r))
  (HasSt.ofNat 4).bdd
variable {F}
lemma gate_box(v:D.Valid s.t):(D.gate F.torch s).box 2:=
 (v.gate_box e.live _).mono (by linarith[v.a])
omit [PlaceAPI] in
lemma sorted_box(v:D.Valid s.t) (o):(D.sorted z s o).box 2:=
 (v.sorted_box e.live o).mono (by linarith[v.a])
omit e [PlaceAPI] in
private lemma sm9 {G:Scale} {u:fixed ℝ} {x:G.R} (m:G.Mod u) (h:Much u x.val 1):Much 2 (2*G.res u*x) 1:=by
 have a:=AlmostEq.symm (Scale.res_approx m)
 have j:Much 2 ((G.res u).val-u) 1:=fun n=>a (Grow.weaken n)
 have k:=(Grow.weaken (Much.grow j)).add (K36.same u)
 rw [sub_add_cancel] at k
 have B:Grow 2 (2:fixed ℝ) 1:=grow_std 2
 have d:=gm9 (Grow.weaken B) k
 have Y:Grow u ((2:fixed ℝ)*(G.res u).val*x.val) x.val:=by
  have y:=d.mul (Grow.refl x.val)
  rw [one_mul] at y
  exact y
 intro w
 have e:=(C38.changeG (x:=(1:G.R)) (y:=2*G.res u*x) bot_le).mp
 rw [Scale.v_bot,Scale.res_ofNat] at e
 exact h ((Grow.weaken (e w)).trans Y)
set_option maxHeartbeats 700000 in
lemma smear_diff{p q}
  (d:Discrepancy F p q ε⁻¹)
  {x w}(b:Butter F s D x w)(bill:Grow (ε⁻¹) (hexp D.w) (1))
  {o}(ho:hpFree D.strip o)
  {f}(g:Glaze z D o f) {c Y}(y:Blur Y (e.cookie F (wheat F s p D.k x f c))):
  Geq9 (2) ((e.topping F (D.gate F.torch s)).npair Y-(e.topping F (D.sorted z s o)).npair Y) (
    2*z.main.G.res ε⁻¹*((tack F s q D.k x).npair (D.gate F.torch s) -
     (tack F s q D.k x).npair (D.sorted z s o))):=by
 have l:=e.smear F (e.gate_box (F:=F) b.1) y
 have r:=e.smear F (e.sorted_box b.1 o) y
 have h:Growth.Much (2) ((2*z.main.G.res ε⁻¹*scraps F p q s D o x f c)) (1):=by
  exact sm9 (e.1.2.2.mono (gS_G z)) (d _ _ _ e.2 bill x w b o ho f g c)
 unfold scraps at h
 simp only[mul_sub] at h ⊢
 refine AlmostEq.trans (AlmostEq.sub l r) ?_
 unfold AlmostEq
 rw [show ∀a b c d:z.main.G.R,(a-b)-(c-d)=a-c-(b-d) from fun a b c d=>by ring]
 exact h
end Oven
end Ink
end
section
namespace Ink
variable {s:Slot}
private lemma tight9 {i:ℕ} (k:i≤200000) (g:s.Good (QS i)) (a:Much 2 s.ell 1)
   (t:Much 2 s.self s.mu):taut s:=by
 have l:=QS_strictMono.monotone k
 refine ⟨⟨⟨Slot.later35 g.1 l,g.2.1.mono l,g.2.2.mono l⟩,a,?_⟩,t⟩
 have w:Grow 2 (s.self/s.mu) 1:=Grow.of_abs_le (by
  rw [abs_div,abs_one,div_le_iff₀ (abs_pos.mpr s.mu_pos.ne'),one_mul]; exact t.abs_lt.le)
 exact ((w.pow 10).trans (by rw [one_pow]; exact (logQ_large 10000003).2.1.grow))
lemma taut_needle(h:Needle s):taut s:=by
 have g:Much 2 Assembly.thread 1:=by
  intro r
  apply (Q_large 100000).2
  have w:=r.mul (Grow.refl (Q 100000))
  rwa [one_mul,show Assembly.thread*Q 100000=1 from inv_mul_cancel₀ (Q_pos _).ne'] at w
 exact tight9 (by decide) h.good (Grow.trans_much h.2.2.1 g) (fun r=>h.tiny (Grow.weaken r))
lemma taut_limp(h:Limp s):taut s:=by
 exact tight9 (by decide) h.1 h.2.1 h.2.2
lemma charge_up{G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
  {V:C.Obj}{V' :HPrime→H.Obj}
  {a:w.Bundle V V'}{P Q:V.unitView.Pt} {e c d}
  (h:Gauge a P Q e c)(m:c≤d):Gauge a P Q e d:=by
 intro k p; obtain⟨u,Z,f,v,t,g⟩:=h k p
 exact⟨u,Z,f,v,t,g.mono m⟩
lemma faces_zero{S:NSA.Obj.{0}}(s:Slot):faces s (0:Shift S) 0:=by
 intro i;rw [phase,Arr.zero_apply,hintCast_zero,zero_div,zero_div];exact HasSt.zero
variable [PlaceAPI] {z:Archive}(F:Cab z)
lemma tack_rod(s:Slot)(p:Param)(u:ℝ):tack F s (std p) (iconst _ (aim s u)) (pullX s (p.θ-u))=F.frame s u p:=by
 unfold Cab.frame Cab.orbit Cab.move
 have j:HParam.shear (std p) (std (-u))=std (p.shear (-u)):=Pin27.mapStd₂ Param.shear _ _
 rw[←j,Cab.lamp_shear,j,show HParam.θ (std (p.shear (-u)))=std (p.shear (-u)).θ from Pin27.mapStd Param.θ _,
  show (p.shear (-u)).θ=p.θ-u from (sub_eq_add_neg ..).symm]
 rfl
lemma tack_orbit(g:s.Good gS)(p:Param):tack F s (std p) 0 (pullX s p.θ)=F.orbit s (std p):=by
 rw[tack_nil F g,Cab.orbit,show HParam.θ (std p)=std p.θ from Pin27.mapStd Param.θ _]
 rfl
theorem gauges [Keeps z] [SQ.Passage] [SQ.PassagePlus]
  (pas:F.PAS)(port:F.PortEnd):F.Gauges where
 needle {s} h u p e he:=by
  have a:=taut_needle h
  have v:=phase_aim h u
  have b:faces s (iconst z.Spect (aim s u)) u:=by
   intro; rw[iconst_apply]; exact v
  have j:=gauge pas port a p (.zero F a.1.good)
   (.const F a.1.good v.bdd)
   (faces_zero s) b p.θ p.θ (p.θ-u) he
  rw[tack_orbit F a.1.good,tack_rod] at j
  exact charge_up j (by simpa [tab] using he.le)
 limp {s} h:=by
  have a:=taut_limp h
  refine⟨fun j=>2*coarseK z.E^2*j,fun p e he=> ?_⟩
  have b:=Rig.zero F a.1.good
  have j:=gauge pas port a p b b (faces_zero s) (faces_zero s) p.θ 0 p.θ he
  rw[tack_orbit F a.1.good,tack_nil F a.1.good,show pullX s 0=(0:Paint z.Spect) from by
    apply arr_ext;intro i;rw [iconst_apply,Arr.zero_apply,std_zero,zero_mul],
   puff_zero F a.1.good,one_smul] at j
  exact charge_up j (by simpa [tab] using tab_limp z p he)
end Ink
end
end RankCircuits
end OAI.NumberTheory
end
end
