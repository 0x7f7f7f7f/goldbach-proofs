import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Gauge
import Conjectures.Bsd.ClosureC08Persistence
import Conjectures.Bsd.ClosureStCosetService.CosetProof
import Conjectures.Bsd.ClosureStFinishService.StFinish
import Conjectures.Bsd.ClosureStRankinService
import Conjectures.Bsd.ClosureP06PushThm
import Conjectures.Bsd.ClosureC04RfTransport
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Construction
import Conjectures.Bsd.ClosureC04SlotTheory
import Conjectures.Bsd.ClosureC07KernelTheory
import Conjectures.Bsd.ClosureC07PrslotTheory
import Conjectures.Bsd.ClosureStCheapService

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Mix/{Frame,Defs,Basic,Copies,Energy}, C13/BuildMix/Reference,
   Hub/Spine and C15/{Align,StageProof}. -/

noncomputable section
namespace Conjectures.Bsd.S3MixV5Bridge

open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedEcTower (Tower HMat QMat color)
open TowerUnified (Pen)
open MegaC14C15 (GaugeSpec HorizontalData LitMult Mix)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open SeedC10C13.Mix
open SpineP677
open RankLowerIndependentRational
open LowerDirectFasttrack

variable {T : Tower} {W : Coh} {a : ℕ} {P : GoodSet}

/-- Mix/Defs on the original frames. -/
structure MixV5 (T : Tower) (W : Coh) (a : ℕ) where
  pen : Frame a → Pen T W.C
  act : Frame a → HMat ℕ → HMat ℕ → LitMult T.E → W.G.Arr
  act_typed (b Q R m) :
    SeedC03.Sheet.Arr.On (act b Q R m) (W.η.ob ((pen b).obj Q)) (W.η.ob ((pen b).obj R))

namespace MixV5

theorem encoding (l : Lane a) (j : Fin 4) :
    μ l j = 8 * Encodable.encode (l, j) + 2 := rfl

theorem separated (b c : Frame a) :
    b.Apart c ↔ b.Valid ∧ c.Valid ∧ Disjoint b.axes c.axes :=
  Frame.apart_iff

/- Reserve copies five through nine for the five rows. Above that
   only odd copies carry lanes. Even copies remain available for
   all other even axes. This assignment is independent of the frame. -/
def slot (l : Lane a) : Lane a :=
  (l.1, if l.2 < 5 then l.2 + 5 else 2 * l.2 + 1)

theorem slot_inj : Function.Injective (slot (a := a)) := by
  intro l k e
  have h := congrArg Prod.snd e
  have he := congrArg Prod.fst e
  refine Prod.ext he ?_
  simp only [slot] at h
  split_ifs at h <;> omega

private def spare (ha : 0 < a) (n : ℕ) : Lane a := (⟨0,ha⟩, 2*n + 10)

private def keep (a n : ℕ) : Prop := n % 2 ≠ 0 ∨ (n % 8 = 0 ∧ n < 40 * a)

open scoped Classical in
private def other (a n : ℕ) : ℕ :=
  if ha : 0 < a then if keep a n then n else Mix.mu (spare ha n) 0 else n

private theorem kept_ne {n : ℕ} (h : keep a n) {l : Lane a} (large : 5 ≤ l.2)
    (j : Fin 4) : n ≠ Mix.mu l j := by
  have := Nat.mul_le_mul_left a large
  unfold keep at h
  unfold Mix.mu
  omega

private theorem other_inj : Function.Injective (other a) := by
  intro n m e
  unfold other at e
  split at e
  · rename_i ha
    split_ifs at e with h k k
    · exact e
    · exact (kept_ne h (l := spare ha m) (by simp [spare]) 0 e).elim
    · exact (kept_ne k (l := spare ha n) (by simp [spare]) 0 e.symm).elim
    · have eq := congrArg Prod.snd (Seeding.mu_inj e).1
      simp only [spare] at eq
      omega
  · exact e

private theorem other_ne (n : ℕ) (l : Lane a) (j : Fin 4) :
    other a n ≠ Mix.mu (slot l) j := by
  unfold other
  rw [dite_eq_left l.1.pos]
  split
  · rename_i h
    exact kept_ne h (l := slot l) (by unfold slot; dsimp; split <;> omega) j
  · intro e
    have eq := congrArg Prod.snd (Seeding.mu_inj e).1
    simp only [spare,slot] at eq
    split_ifs at eq <;> omega

/-- A single colour preserving injection on the ambient coordinates. -/
def route (a : ℕ) : ℕ → ℕ :=
  Function.extend (Function.uncurry (μ (a := a)))
    (fun p => Mix.mu (slot p.1) p.2) (other a)

theorem route_mu (l : Lane a) (j : Fin 4) :
    route a (μ l j) = Mix.mu (slot l) j := by
  have inj : Function.Injective (Function.uncurry (μ (a := a))) := by
    rintro ⟨i,r⟩ ⟨k,t⟩ h
    exact Prod.ext (μ_inj.mp h).1 (μ_inj.mp h).2
  exact inj.extend_apply _ _ (l,j)

private theorem cases_route (a n : ℕ) :
    (∃ (l : Lane a) (j : Fin 4), n = μ l j) ∨ route a n = other a n := by
  by_cases h : ∃ p, Function.uncurry (μ (a := a)) p = n
  · obtain ⟨⟨l,j⟩,e⟩ := h
    exact Or.inl ⟨l,j,e.symm⟩
  exact Or.inr (Function.extend_apply' _ _ _ h)

theorem injective (a : ℕ) : Function.Injective (route a) := by
  intro n m e
  rcases cases_route a n with ⟨l,j,rfl⟩ | hn <;>
    rcases cases_route a m with ⟨k,t,rfl⟩ | hm
  · rw [route_mu,route_mu] at e
    exact μ_inj.mpr ⟨slot_inj (Seeding.mu_inj e).1,(Seeding.mu_inj e).2⟩
  · rw [route_mu,hm] at e
    exact (other_ne m l j e.symm).elim
  · rw [hn,route_mu] at e
    exact (other_ne n k t e).elim
  · exact other_inj (hn.symm.trans (e.trans hm))

private theorem color_iff (i : ℕ) : SeedC03.color i = .E ↔ color i = .E := by
  by_cases h : i % 2 = 0 <;> simp [SeedC03.color,color,h]

theorem route_color (a n : ℕ) : color (route a n) = color n := by
  rcases cases_route a n with ⟨l,j,rfl⟩ | hn
  · rw [route_mu,Seeding.lane_color]
    exact ((color_iff _).mp (color_μ l j)).symm
  rw [hn]
  unfold other
  split_ifs with ha h
  · rfl
  · have even : n % 2 = 0 := by unfold keep at h; omega
    rw [Seeding.lane_color]
    simp [color,even]
  · rfl

theorem route_marker {n : ℕ} (hn : n < 5 * a) : route a (ξ n) = ξ n := by
  rcases cases_route a (ξ n) with ⟨l,j,h⟩ | h
  · exact (ξ_ne_μ n l j h).elim
  rw [h, other, dite_eq_left (show 0 < a by omega), ite_eq_left]
  exact Or.inr (by unfold ξ; omega)

/-- The image of an entire frame, including arbitrary marker axes. -/
def imageFrame (b : Frame a) : Mix.Frame a :=
  ⟨b.mark.image (route a), b.slots.image slot⟩

theorem image_aux (b : Frame a) :
    (imageFrame b).aux = b.aux.image (route a) := by
  ext n
  constructor
  · intro h
    obtain ⟨l,hl,u⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp u
    exact Finset.mem_image.mpr ⟨μ k j,Frame.μ_mem_aux.mpr hk,route_mu k j⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,hl,j,rfl⟩ := mem_μsupp.mp hx
    rw [route_mu]
    exact Finset.mem_biUnion.mpr ⟨slot l,Finset.mem_image_of_mem slot hl,
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem image_axes (b : Frame a) :
    (imageFrame b).axes = b.axes.image (route a) := by
  rw [Mix.Frame.axes,image_aux,Frame.axes,Finset.image_union]
  rfl

theorem image_sup (b c : Frame a) : imageFrame (b ⊔ c) = imageFrame b ⊔ imageFrame c := by
  unfold imageFrame
  rw [Frame.mark_sup,Frame.slots_sup,Finset.image_union,Finset.image_union]
  rfl

private theorem disjoint_image {s t : Finset ℕ} :
    Disjoint (s.image (route a)) (t.image (route a)) ↔ Disjoint s t := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · exact fun h i hs ht => h (Finset.mem_image_of_mem _ hs) (Finset.mem_image_of_mem _ ht)
  intro h i hs ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp ht
  exact h hx (injective a e ▸ hy)

theorem valid_iff {b : Frame a} : (imageFrame b).Valid ↔ b.Valid := by
  constructor
  · intro h
    refine ⟨fun i hi => (color_iff _).mpr ((route_color a i).symm.trans
      (h.color_mark _ (Finset.mem_image_of_mem _ hi))),?_⟩
    have hd := h.disj
    rw [image_aux] at hd
    exact disjoint_image.mp hd
  intro h
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact (route_color a x).trans ((color_iff _).mp (h.color_mark x hx))
  rw [image_aux]
  exact disjoint_image.mpr h.disj

theorem apart_iff {b c : Frame a} :
    b.Apart c ↔ (imageFrame b).Valid ∧ (imageFrame c).Valid ∧
      (imageFrame b).Apart (imageFrame c) := by
  rw [Frame.apart_iff,valid_iff,valid_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    constructor
    rw [image_axes,image_axes]
    exact disjoint_image.mpr h
  intro h
  have d := h.disj
  rw [image_axes,image_axes] at d
  exact disjoint_image.mp d

/-- Mix/Defs with the tower Hermitian type. The earlier frame library
    uses the same colours but a different Hermitian type for its OK. -/
structure OK (b : Frame a) (Q : HMat ℕ) : Prop where
  valid : b.Valid
  width : Q.Width b.axes
  pd : Q.PosDefOn b.mark

theorem image_ok {b : Frame a} {Q : HMat ℕ} (h : OK b Q) :
    (imageFrame b).OK (Q.ren (route a)) := by
  refine ⟨valid_iff.mpr h.valid,?_,h.pd.ren (injective a)⟩
  rw [image_axes]
  exact h.width.ren (fun i _ => route_color a i)

def incidence (b : Frame a) : QMat ℕ (Fin a × Fin 4) :=
  ∑ l ∈ b.slots, ∑ j : Fin 4, QMat.single (μ l j) (l.1, j) 1

def gram (b : Frame a) : HMat ℕ := (incidence b).cov

theorem image_incidence (b : Frame a) :
    (incidence b).renL (route a) = (imageFrame b).incidence := by
  unfold incidence Mix.Frame.incidence imageFrame
  rw [Finset.sum_image slot_inj.injOn]
  simp only [QMat.renL_sum,QMat.renL_single,route_mu]
  rfl

theorem image_gram (b : Frame a) :
    (gram b).ren (route a) = (imageFrame b).gram := by
  rw [gram,← QMat.cov_renL,image_incidence]
  rfl


structure Post (a : ℕ) where
  idx : ℕ
  lane : Lane a
deriving DecidableEq

namespace Post
variable (p : Post a)
def z := ξ p.idx
def u := μ p.lane 0
def fr := Frame.unary p.idx p.lane
def Apart (q : Post a) : Prop := p.fr.Apart q.fr
def sq : HMat ℕ := (QMat.unitRow p.z).sq
def ray (c : ℚ) : HMat ℕ := (QMat.unitRow p.z - c • QMat.unitRow p.u).sq
end Post

/-- The actual posts in C15/StageProof, before applying the injection. -/
def sourcePost (n : ℕ) (i : Fin a) : Post a := ⟨i + a*n, (i,n)⟩

theorem source_valid (n : ℕ) (i : Fin a) : (sourcePost n i).fr.Valid :=
  Frame.valid_unary ..

theorem source_apart {n m : ℕ} {i j : Fin a} (h : n ≠ m ∨ i ≠ j) :
    (sourcePost n i).Apart (sourcePost m j) := by
  apply Frame.apart_unary.mpr
  constructor
  · intro e
    change i.val + a * n = j.val + a * m at e
    have rem (k : Fin a) (r : ℕ) : (k.val + a*r) % a = k.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    have eq : i = j := Fin.ext ((rem i n).symm.trans ((congrArg (· % a) e).trans (rem j m)))
    subst j
    exact h.elim (fun f => f (Nat.mul_left_cancel i.pos (Nat.add_left_cancel e))) (· rfl)
  intro e
  exact h.elim (fun f => f (congrArg Prod.snd e)) (fun f => f (congrArg Prod.fst e))

private theorem idx_lt (n : Fin 5) (i : Fin a) : i.val + a*n.val < 5*a := by
  have := Nat.mul_le_mul_left a (show n.val ≤ 4 by omega)
  omega

theorem image_post (n : Fin 5) (i : Fin a) :
    imageFrame (sourcePost n i).fr = (post n i).fr := by
  change Mix.Frame.mk (({ξ (i.val + a*n.val)} : Finset ℕ).image (route a))
    (({(i,n.val)} : Finset (Lane a)).image slot) = _
  rw [Finset.image_singleton,Finset.image_singleton, route_marker (idx_lt n i)]
  have eq : slot (i,n.val) = (i,n.val+5) := by simp [slot,n.isLt]
  rw [eq,Nat.add_comm i.val]
  rfl

theorem image_ray (n : Fin 5) (i : Fin a) (c : ℚ) :
    ((sourcePost n i).ray c).ren (route a) = (post n i).ray c := by
  rw [Post.ray,← QMat.sq_renR,QMat.renR_sub,QMat.renR_rat_smul,
    QMat.renR_unitRow,QMat.renR_unitRow,Post.z,Post.u,route_mu]
  change (QMat.unitRow (route a (ξ (i.val + a*n.val))) -
    c • QMat.unitRow (Mix.mu (slot (i,n.val)) 0)).sq = _
  have eq : slot (i,n.val) = (i,n.val+5) := by simp [slot,n.isLt]
  rw [route_marker (idx_lt n i),eq,Nat.add_comm i.val]
  rfl

/-- Renaming includes the arrow on sections and the action on both
    widths. All use the same injection, even across a tensor split. -/
def pull (M : Mix T W a) : MixV5 T W a where
  pen b := renamed (M.pen (imageFrame b)) b.axes (route a)
  act b Q R m := M.act (imageFrame b) (Q.ren (route a)) (R.ren (route a)) m
  act_typed b Q R m := M.act_typed (imageFrame b) (Q.ren (route a)) (R.ren (route a)) m

variable (M : Mix T W a)

theorem pull_domain [W.Strict] [Mix.Laws M] {b : Frame a} (hb : b.Valid) (Q : HMat ℕ) :
    Q ∈ ((pull M).pen b).dom ↔ OK b Q := by
  change Q.Width b.axes ∧ Q.ren (route a) ∈ (M.pen (imageFrame b)).dom ↔ _
  constructor
  · rintro ⟨hw,h⟩
    have hd := Seeding.MixAux.ok_of_mem M (valid_iff.mpr hb) h
    exact ⟨hb,hw,(HMat.posDefOn_ren (injective a)).mp hd.pd⟩
  exact fun h => ⟨h.width, Seeding.MixAux.mem_of_ok M (image_ok h)⟩

private theorem width_add_map (Q R : HMat ℕ) :
    (Q+R).ren (route a) = Q.ren (route a) + R.ren (route a) :=
  map_add (HMat.renLinear (route a)) Q R

theorem pull_tensor [W.Strict] [Mix.Laws M] {b c : Frame a} {Q R : HMat ℕ}
    (h : b.Apart c) (hq : OK b Q) (hr : OK c R) :
    ((pull M).pen (b ⊔ c)).obj (Q + R) =
      ((pull M).pen b).obj Q * ((pull M).pen c).obj R := by
  change M.obj (imageFrame (b ⊔ c)) ((Q + R).ren (route a)) = _
  rw [image_sup,width_add_map (a := a)]
  exact Mix.Laws.obj_add (M := M) (apart_iff.mp h).2.2 (image_ok hq) (image_ok hr)

theorem pull_map [T.Laws] [W.Strict] [Mix.Laws M] {b c : Frame a}
    {Q R Q' R' : HMat ℕ} {s t : T.A}
    (h : b.Apart c) (hq : OK b Q) (hq' : OK b Q') (hr : OK c R) (hr' : OK c R')
    (hs : s ∈ T.H (Q'-Q)) (ht : t ∈ T.H (R'-R)) :
    ((pull M).pen (b ⊔ c)).map (Q+R) (Q'+R') (s*t) =
      ((pull M).pen b).map Q Q' s * ((pull M).pen c).map R R' t := by
  change (M.pen (imageFrame (b ⊔ c))).map ((Q+R).ren (route a)) ((Q'+R').ren (route a))
    (T.ren (route a) (s*t)) = _
  rw [image_sup,width_add_map (a := a),width_add_map (a := a),T.ren_mul hs ht]
  have hs' := T.ren_mem hs (route_color a)
  have ht' := T.ren_mem ht (route_color a)
  rw [HMat.ren_sub] at hs' ht'
  exact Mix.Laws.map_mul (M := M) (apart_iff.mp h).2.2 (image_ok hq) (image_ok hq')
    (image_ok hr) (image_ok hr') hs' ht'

def LaneCopies (A : Lane a → Pen T W.C) : Prop :=
  ∀ ⦃l m : Lane a⦄, l.1 = m.1 → ∀ ⦃f : ℕ → ℕ⦄, (∀ j, f (μ l j) = μ m j) →
    ∃ e, (A l).IsoOn (renamed (A m) (μsupp {l}) f) e (Pen.all (μsupp {l}))

class Copies (N : MixV5 T W a) : Prop where
  lanes : LaneCopies fun l => N.pen ⟨∅,{l}⟩


private theorem image_single (l : Lane a) :
    imageFrame ⟨∅,{l}⟩ = ⟨∅,{slot l}⟩ := by simp [imageFrame]

private theorem singleton_pen (l : Lane a) :
    (pull M).pen ⟨∅,{l}⟩ =
      renamed (M.pen ⟨∅,{slot l}⟩) (μsupp {l}) (route a) := by
  simp only [pull,image_single,Frame.axes_mk,Finset.empty_union]

private theorem width_lane {Q : HMat ℕ} {l : Lane a} (h : Q.Width (μsupp {l})) :
    (Q.ren (route a)).Width (Mix.muSupp {slot l}) := by
  apply h.ren_of_mapsTo (fun i _ => route_color a i)
  intro i hi
  obtain ⟨k,hk,j,rfl⟩ := mem_μsupp.mp hi
  obtain rfl := Finset.mem_singleton.mp hk
  rw [route_mu]
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_singleton_self _,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private theorem commute [T.Laws] (F : Pen T W.C) {l m : Lane a} {f g : ℕ → ℕ}
    (hf : ∀ j, f (μ l j) = μ m j)
    (hg : ∀ j, g (Mix.mu (slot l) j) = Mix.mu (slot m) j) :
    (renamed (renamed F (μsupp {m}) (route a)) (μsupp {l}) f).EqOn
      (renamed (renamed F (Mix.muSupp {slot l}) g) (μsupp {l}) (route a))
      (Pen.all (μsupp {l})) := by
  have comm : Set.EqOn (route a ∘ f) (g ∘ route a) (μsupp {l}) := by
    intro i hi
    obtain ⟨k,hk,j,rfl⟩ := mem_μsupp.mp hi
    obtain rfl := Finset.mem_singleton.mp hk
    rw [Function.comp_apply,hf,route_mu,Function.comp_apply,route_mu,hg]
  have cf (i) (hi : i ∈ μsupp {l}) : color (f i) = color i := by
    obtain ⟨k,hk,j,rfl⟩ := mem_μsupp.mp hi
    obtain rfl := Finset.mem_singleton.mp hk
    rw [hf,(color_iff _).mp (color_μ ..),(color_iff _).mp (color_μ ..)]
  have cg (i) (hi : i ∈ μsupp {l}) : color (g (route a i)) = color (route a i) := by
    have eq : route a (f i) = g (route a i) := comm hi
    rw [← eq,route_color,route_color,cf i hi]
  have x := Seeding.rename_eq F (μsupp {m}) cf (fun _ _ => route_color a _) comm
  have y := Seeding.rename_eq F (Mix.muSupp {slot l})
    (fun i (_ : i ∈ μsupp {l}) => route_color a i) cg (Set.eqOn_refl _ _)
  exact ⟨fun hu => (x.obj hu).trans (y.obj hu).symm,
    fun hu hv hs => (x.map hu hv hs).trans (y.map hu hv hs).symm⟩

/-- Conjugate the actual copies isomorphism on every width and section.
    The renaming supplied by the consumer is arbitrary off its quartet. -/
theorem pull_copies [T.Laws] (h : SpineP677.Copies M) : Copies (pull M) := by
  constructor
  intro l m eq f hf
  dsimp only
  rw [singleton_pen,singleton_pen]
  let g := Function.extend (Mix.mu (slot l)) (Mix.mu (slot m)) id
  have hg (j) : g (Mix.mu (slot l) j) = Mix.mu (slot m) j := by
    have hinj : Function.Injective (Mix.mu (slot l)) := fun _ _ e => (Seeding.mu_inj e).2
    exact hinj.extend_apply _ _ j
  obtain ⟨e,iso⟩ := h (l := slot l) (m := slot m) eq hg
  have k := commute (M.pen ⟨∅,{slot m}⟩) hf hg
  refine ⟨fun Q => e (Q.ren (route a)), ?_⟩
  constructor
  · constructor
    · intro u hu
      rw [k.obj hu]
      exact iso.on (width_lane hu)
    intro u v s hu hv hs
    rw [k.map hu hv hs]
    have mem := T.ren_mem hs (route_color a)
    rw [HMat.ren_sub] at mem
    exact iso.natural (width_lane hu) (width_lane hv) mem
  intro u hu
  exact iso.isIso (width_lane hu)

open SpineP677.Seeding (Spectrum SpectrumLaws Realizes)
open DirectC13C15 (encodedRow encodedRow_mu)

theorem pull_spectrum [W.Strict] [W.C.Linear SeedC03.KB] [Mix.Laws M]
    {S : Spectrum T W a} (laws : SpectrumLaws S) (real : Realizes M S)
    (b : Frame a) (hm : b.mark = ∅) :
    S.Shows ((pull M).pen b) (encodedRow a) := by
  have empty : (imageFrame b).mark = ∅ := by simp [imageFrame,hm]
  have col (i) (hi : i ∈ b.axes) := (color_iff i).mp
    ((show b.Valid from ⟨by simp [hm], by simp [hm]⟩).color_axes i hi)
  have mem (i) (hi : i ∈ b.axes) : route a i ∈ (M.pen (imageFrame b)).supp := by
    rw [Mix.Laws.supp (M := M) (Seeding.MixAux.valid_aux empty),image_axes]
    exact Finset.mem_image_of_mem _ hi
  refine laws.congr (laws.ren (real empty) col mem) ?_
  intro i hi
  change i ∈ b.axes at hi
  rw [Frame.axes,hm,Finset.empty_union] at hi
  obtain ⟨l,_,j,rfl⟩ := mem_μsupp.mp hi
  rw [Function.comp_apply,route_mu,Seeding.row_mu,encodedRow_mu]
  rfl

end MixV5

open SpineP677.P709 (JointAt Joint jointAt jointOfMixedCopies)
open SpineP677.Seeding (Spectrum SpectrumLaws Realizes)
open S3VerbatimGauge (gauge)

/-- A mixed system with its original gauge and restored core, and the
    copies on the encoded coordinates of this very same system. -/
def encoded (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : MegaC14C15.Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : MegaC14C15.Coh.RRegular D Ps)
    (gs : GaugeSpec T.E) (hd : HorizontalData D T.E) (M : Mix T D a),
    JointAt Ps gs hd M ∧ MixV5.Copies (MixV5.pull M)

def afterEncoding (goal : ∀ (T : Tower) [T.Bridge], GoodSet → ℕ → Prop)
    (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  encoded T Ps a → goal T Ps a

/-- Retain the entire room for a downstream construction. The same
    prime set supplies the C07 tests and the mixed copies. -/
theorem useTasks (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask)
    {goal : ∀ (U : Tower) [U.Bridge], GoodSet → ℕ → Prop}
    (step : P709.ForRooms (afterEncoding goal))
    [T.Laws] [T.Levels] [T.Bridge] (ha : 0 < a)
    (ord : BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ Ps, goal T Ps a := by
  obtain ⟨ev,up,supply,stage,law,bridgePrice,prices⟩ := front
  have data := realizeRoom law rooms ha (rampOfOrder trace (E := T.E) ord) (prepare supply T)
  obtain ⟨D,dc,dense,trim,monster,tor,scale,Ps,reg,Y,K,G,R,F,r,
    book,sep,input,full,haar,trc,ready,unit,fixed,tapes,same,good⟩ := data
  have out : MixedCopies T Ps a := @calibration ev up T _ _ _ a ha D dc dense trim monster
    tor scale Ps reg Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  have finish := @step ev up T _ _ _ a ha D dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  obtain ⟨U,uc,ut,us,ur,gs,hd,M,j⟩ := jointOfMixedCopies input ha out
  exact ⟨Ps,finish ⟨U,uc,ut,us,ur,gs,hd,M,j,MixV5.pull_copies M j.2.2.2.1⟩⟩

theorem encodedOfTasks (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask)
    [T.Laws] [T.Levels] [T.Bridge] (ha : 0 < a)
    (ord : BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ Ps, encoded T Ps a := by
  apply useTasks front rooms calibration trace (goal := encoded) _ ha ord
  intro ev up U laws levels bridge k hk D dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good result
  exact result

theorem jointOfTasks (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask)
    [T.Laws] [T.Levels] [T.Bridge] (ha : 0 < a)
    (ord : BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ Ps, Joint T Ps a := by
  obtain ⟨Ps,D,dc,dt,ds,dr,g,h,N,j,_⟩ := encodedOfTasks front rooms calibration trace ha ord
  exact ⟨Ps,D,dc,dt,ds,dr,g,h,N,j⟩

theorem mixedCopiesOfTasks (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask)
    [T.Laws] [T.Levels] [T.Bridge] (ha : 0 < a)
    (ord : BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ Ps, MixedCopies T Ps a := by
  obtain ⟨Ps,h⟩ := jointOfTasks front rooms calibration trace ha ord
  exact ⟨Ps,h.mixedCopies⟩


section Arithmetic
open SeedEcTower (Curve)
open SeedEcTower.AG (Line)
open SeedC03 (Abs RP)
open MegaC14C15
open Filter

/-- Only arithmetic comparisons used by the original core and W32.
    No equality of gauges, deck fields or wall costs is required. -/
structure Agreement {E : Curve} (g : GaugeSpec E) : Prop where
  field : ∀ F s, g.isOver F s ↔ s.Over F
  bound : ∀ (L : Line (Ec.world E)) {r : RP} (v : Abs r) s B,
    LitMult.LineLE g L v s B ↔ L.LE v s B
  scale : g.normScale .E = (gauge E).normScale .E
  denominator : ∀ x, LitMult.RationalLabel x → g.denom x = (gauge E).denom x
  wall : ∀ v (p : Ec.dyadic E) (r : ℚ), 0 ≤ r →
    LitMult.wall E g .E v p.val r = LitMult.wall E (gauge E) .E v p.val r

theorem agreement_self (E : Curve) : Agreement (gauge E) where
  field _ _ := Iff.rfl
  bound L _ v s B := S3VerbatimGauge.le_iff (gauge E) v L s B
  scale := rfl
  denominator _ _ := rfl
  wall _ _ _ _ := rfl

namespace Agreement
variable {E : Curve} {g : GaugeSpec E} (h : Agreement g)
include h

theorem line (L : Line (Ec.world E)) {r : RP} (v : Abs r) s B :
    LitMult.LineLE g L v s B ↔ LitMult.LineLE (gauge E) L v s B :=
  (h.bound L v s B).trans ((agreement_self E).bound L v s B).symm

theorem good (d : HMat ℕ) (m : LitMult E) (c : ℝ) :
    LitMult.Good g d m c ↔ LitMult.Good (gauge E) d m c := by
  rw [S3VerbatimGauge.gauge_good_iff]
  constructor
  · rintro ⟨ha,hm,ho,hb⟩
    exact ⟨ha,hm,by simpa only [h.field] using ho,by simpa only [h.bound] using hb⟩
  rintro ⟨ha,hm,ho,hb⟩
  exact ⟨ha,hm,by simpa only [h.field] using ho,by simpa only [h.bound] using hb⟩

theorem adm (d : HMat ℕ) (m : LitMult E) :
    LitMult.Adm g d m ↔ LitMult.Adm (gauge E) d m :=
  exists_congr fun c => h.good d m c

theorem coord {a : ℕ} (tests : TestAdmissible a g) : TestAdmissible a (gauge E) := by
  intro i d x hx
  have q := (h.adm _ _).mp (tests i d x hx)
  simpa only [LitMult.Coord.ell,LitMult.Coord.form,LitMult.Coord.un,
    LitMult.Coord.factor,h.scale,h.denominator x hx] using q

theorem stable {m : LitMult E} (q : Stable g a m) : Stable (gauge E) a m := by
  constructor
  · intro w F
    simpa only [h.field,(agreement_self E).field] using q.fieldOfDef w F
  intro w
  simpa only [h.line] using q.size w

end Agreement

variable [T.Bridge] [MegaC14C15.Coh.Coords W] {gs : GaugeSpec T.E} {hd : HorizontalData W T.E} {M : Mix T W a}

theorem changeCenter (h : Agreement gs) (c : CenterBounds T a gs) :
    CenterBounds T a (gauge T.E) := by
  have half (i : Bool) : halves T a gs i = halves T a (gauge T.E) i := by
    funext D
    simp only [halves,truncateX,L.head,L.scale,h.scale]
  constructor
  · intro i
    simpa only [half,h.field,(agreement_self T.E).field] using c.definedOver i
  · simpa only [half,h.line] using c.cost
  intro i
  rw [← half]
  exact h.stable (c.stable i)

theorem changeRules (h : Agreement gs) (r : AdmissibleRules gs (canonical T)) :
    AdmissibleRules (gauge T.E) (canonical T) := by
  apply S3VerbatimGauge.rulesOfBase
  intro A s ha hs
  obtain ⟨c,hc⟩ := r.base ha hs
  exact ⟨c,(S3VerbatimGauge.gauge_good_iff T.E _ _ _).mp ((h.good _ _ _).mp hc)⟩

/-- One direction suffices for every field of the core. Only increments
    that fit a frame need to be priced. -/
def costAt {E : Curve} (g : GaugeSpec E) (a : ℕ) : Prop :=
  ∀ {b : Mix.Frame a} {Q d : HMat ℕ} {m : LitMult E} {c : ℝ},
    b.Fits Q d → S3VerbatimGauge.Good d m c → LitMult.Good g d m c

theorem admAt {E : Curve} {g : GaugeSpec E} (h : costAt g a) {b : Mix.Frame a}
    {Q d : HMat ℕ} {m : LitMult E} (fit : b.Fits Q d)
    (ad : LitMult.Adm (gauge E) d m) : LitMult.Adm g d m := by
  obtain ⟨c,hc⟩ := ad
  exact ⟨c,h fit ((S3VerbatimGauge.gauge_good_iff E d m c).mp hc)⟩

/-- No change of the core, the horizontal data, or the literal action. -/
theorem coreOfCosts (h : costAt gs a) (k : Mix.Core M gs hd (canonical T)) :
    Mix.Core M (gauge T.E) hd (canonical T) where
  toLaws := k.toLaws
  toLinear := k.toLinear
  integral hf hg := k.integral hf (h hf ((S3VerbatimGauge.gauge_good_iff T.E _ _ _).mp hg))
  mult_congr hf ad := k.mult_congr hf (admAt h hf ad)
  mult_one := k.mult_one
  mult_mul hf he am an := k.mult_mul hf he (admAt h hf am) (admAt h he an)
  mult_zero := k.mult_zero
  mult_add hf am an := k.mult_add hf (admAt h hf am) (admAt h hf an)
  mult_natural hf hr am := k.mult_natural hf hr (admAt h hf am)
  mult_tensor ha hf he am an := k.mult_tensor ha hf he (admAt h hf am) (admAt h he an)
  pen_marker := k.pen_marker
  mult_marker hf he am := k.mult_marker hf he (admAt h hf am)
  mult_baseMult := k.mult_baseMult

theorem changeCore (h : Agreement gs) (k : Mix.Core M gs hd (canonical T)) :
    Mix.Core M (gauge T.E) hd (canonical T) := by
  refine coreOfCosts ?_ k
  intro b Q d m c _ hm
  exact (h.good _ _ _).mpr ((S3VerbatimGauge.gauge_good_iff T.E d m c).mpr hm)

omit [T.Bridge] in
theorem changeTransfer (h : Agreement gs) (tr : Mix.Transfer M gs) :
    Mix.Transfer M (gauge T.E) where
  im_le hf ad he at' inc :=
    tr.im_le hf ((h.adm _ _).mpr ad) he (fun i => (h.adm _ _).mpr (at' i)) inc
  wall_mono p row hr hf := by
    unfold Mix.wallMult
    rw [← h.wall _ p _ hr]
    exact tr.wall_mono p row hr hf
  im_le_at good pos hf ad he at' inc := by
    refine tr.im_le_at good pos hf ((h.adm _ _).mpr ad) he
      (fun i => (h.adm _ _).mpr (at' i)) ?_
    intro v hv
    simpa only [LitMult.ImgLEAt,LitMult.LineSmall,h.line] using inc v hv
  wall_red_mono p good hh row hr hf := by
    rw [← h.wall _ p _ hr]
    exact tr.wall_red_mono p good hh row hr hf

theorem changeJoint [T.Laws] (h : Agreement gs) (j : JointAt P gs hd M) :
    JointAt P (gauge T.E) hd M := by
  obtain ⟨k,en,tr,copies,cfg,rules,center,test,_⟩ := j
  exact jointAt (changeCore h k) en (changeTransfer h tr) copies cfg
    (changeRules h rules) (changeCenter h center) (h.coord test)

end Arithmetic


namespace MixV5

open Filter
open SeedC03 (KB)
open SeedC03.HeckeWeil.AR
open MegaC14C15.Sheet (Back arrBack)
open MegaC14C15.LitMult (Coord RationalLabel)

variable (N : MixV5 T W a)

abbrev obj (b : Frame a) := (N.pen b).obj

def mult (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) :=
  N.act b (Q-d) Q m

def short (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) : (Back W.G).Arr :=
  arrBack (N.mult b Q d m)

def startPost (i : Fin a) : Post a := ⟨i,(i,0)⟩

/-- C15/Align at the specified whole section gauge. -/
abbrev test (p : Post a) (A : HMat ℕ) (d : Coord) (x : Option KB) (r : ℚ) :=
  N.short p.fr A (d.width p.z r) (d.ell T.E (gauge T.E) p.z x r)

def SupportedAt (p : Post a) (R : ℝ) (c : ℚ) : Prop :=
  ∃ x : Coord → Option KB, (∀ d, RationalLabel (x d)) ∧
    ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, k ≤ m ∧ m ≤ 2*k ∧
      let A := (m : ℚ) • p.ray c
      ∃ U : (Back W.G).Cut, MegaC14C15.Coh.Regular W (N.obj p.fr A) U ∧ U ≠ ⊥ ∧
        MegaC14C15.Coh.cost W (N.obj p.fr A) U ≤ R * m * len U ∧
        ∀ d, U ≤ (N.test p A d (x d) 2).ker

def Supported : Prop :=
  ∀ R₀ : ℝ, ∃ R ≥ R₀, ∀ i : Fin a, ∃ c : ℚ,
    200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧ N.SupportedAt (startPost i) R c

variable (M : Mix T W a)

theorem marker_fixed (i : Fin a) (n : Fin 5) :
    route a (sourcePost n i).z = (sourcePost n i).z :=
  route_marker (idx_lt n i)

theorem marker_eq (i : Fin a) (n : Fin 5) :
    (sourcePost n i).z = (post n i).z := by
  change ξ (i.val + a * n.val) = _
  rw [Nat.add_comm]
  rfl

theorem image_width (n : Fin 5) (i : Fin a) (d : Coord) (r : ℚ) :
    (d.width (sourcePost n i).z r).ren (route a) = d.width (post n i).z r := by
  rw [Coord.width,HMat.ren_rat_smul,← QMat.sq_renR,QMat.renR_unitRow,marker_fixed,marker_eq]
  rfl

theorem test_eq (n : Fin 5) (i : Fin a) (A : HMat ℕ) (d : Coord) (x : Option KB) (r : ℚ) :
    (pull M).test (sourcePost n i) A d x r =
      M.test (gauge T.E) (post n i) (A.ren (route a)) d x r := by
  simp only [test,short,mult,pull,HMat.ren_sub,image_post,image_width]
  rw [marker_eq]
  rfl

theorem obj_eq (n : Fin 5) (i : Fin a) (w c : ℚ) :
    (pull M).obj (sourcePost n i).fr (w • (sourcePost n i).ray c) =
      M.obj (post n i).fr (w • (post n i).ray c) := by
  change M.obj (imageFrame (sourcePost n i).fr) ((w • (sourcePost n i).ray c).ren (route a)) = _
  rw [image_post,HMat.ren_rat_smul,image_ray]

theorem test_ray (n : Fin 5) (i : Fin a) (w c : ℚ) (d : Coord) (x : Option KB) (r : ℚ) :
    (pull M).test (sourcePost n i) (w • (sourcePost n i).ray c) d x r =
      M.test (gauge T.E) (post n i) (w • (post n i).ray c) d x r := by
  rw [test_eq,HMat.ren_rat_smul,image_ray]

/-- Labels, every large window, the cut, cost and all its tests are unchanged. -/
theorem supportedAt_iff (n : Fin 5) (i : Fin a) (R : ℝ) (c : ℚ) :
    (pull M).SupportedAt (sourcePost n i) R c ↔
      M.SupportedAt (gauge T.E) (post n i) R c := by
  simp only [SupportedAt,Mix.SupportedAt,obj_eq,test_ray]

theorem start (i : Fin a) : startPost i = sourcePost (0 : Fin 5) i := by
  simp [sourcePost,startPost]

theorem all_scales :
    (pull M).Supported ↔ ∀ R₀ : ℝ, ∃ R ≥ R₀, ∀ i : Fin a, ∃ c : ℚ,
      200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧ M.SupportedAt (gauge T.E) (post 0 i) R c := by
  simp only [Supported,start,supportedAt_iff]

theorem toRows (h : (pull M).Supported) : MegaC14C15.Endpoint.W32.Supported (gauge T.E) M := by
  obtain ⟨R,hR,all⟩ := (all_scales M).mp h 1
  exact ⟨R,zero_lt_one.trans_le hR,all⟩

theorem ofEstimates [MegaC14C15.Coh.Zonal W] [W.C.Linear KB] [Mix.Laws M]
    [Mix.Energy M] {S : Spectrum T W a} (hs : SpectrumLaws S) (real : Realizes M S)
    (data : DirectC13C15.estimates S (gauge T.E) M P) : (pull M).Supported := by
  apply (all_scales M).mpr
  intro B
  obtain ⟨R,big,_,all⟩ := DirectC13C15.supportsAbove hs real data B
  exact ⟨R,big.le,all⟩

end MixV5


section Selection
open MegaC14C15
open DirectC13C15
open MixStage

variable [Coh.Zonal W] {M : Mix T W a}

/-- A single actual return market per direction, at one prime and
    common scale. No prices for extraneous markets, no input spectrum.
    Each market already includes its nonzero return and cost bound. -/
def picked (M : Mix T W a) (Ps : GoodSet) : Prop :=
  ∃ p ∈ Ps, ∀ B : ℝ, ∃ R > B, ∀ i : Fin a,
    ∃ L : Market (gauge T.E) M, L.v = W.place (some p) ∧ L.r = post 1 i ∧ L.R = R ∧
      200 * (a : ℝ) * L.R ≤ (L.c : ℝ)^2 ∧
      (∃ H Y, Selection.cutBounds L H ∧ Selection.inside L H Y ∧ Selection.paid L H) ∧
      M.Comparable (gauge T.E) L.v L.R L.c (post 3 i) (post 4 i) ∧
      ∀ b : M.Found (gauge T.E) L.v L.R L.c (post 0 i) (post 2 i) (post 3 i) (post 4 i),
        Support.Tests b

/- Derive the whole simultaneous assertion, retaining the unbounded
    scale quantifier of C15/Align before entering the W32 endpoint. -/
set_option maxRecDepth 4096 in
theorem supportPicked [Mix.Energy M] (h : picked M P) :
    (MixV5.pull M).Supported := by
  obtain ⟨p,_,data⟩ := h
  apply (MixV5.all_scales M).mpr
  intro B
  obtain ⟨R,big,all⟩ := data B
  refine ⟨R,big.le,fun i => ?_⟩
  obtain ⟨L,_,posteq,eq,large,⟨H,Y,bounds,inside,paid⟩,cmp,tests⟩ := all i
  have pairs : List.Pairwise Mix.Post.Twin
      [L.r,post 0 i,post 2 i,post 3 i,post 4 i] := by rw [posteq]; exact five i
  obtain ⟨b⟩ := Selection.found L H Y bounds inside paid (row_valid i 0) (row_valid i 2)
    (row_valid i 3) (row_valid i 4) pairs
  rw [← eq]
  exact ⟨L.c,large,Support.finish b (tests b) L.pos (twin (by decide) i).apart cmp⟩

set_option maxRecDepth 4096 in
theorem pickOfEstimates [W.C.Linear SeedC03.KB] [Mix.Laws M] {S : Spectrum T W a}
    (hs : SpectrumLaws S) (real : Realizes M S)
    (data : estimates S (gauge T.E) M P) : picked M P := by
  obtain ⟨C,one,bank,p,hp,supply,beam,prices,tests⟩ := data
  refine ⟨p,hp,fun B => ?_⟩
  let D := max (max B (200 * (a : ℝ)))
    (max (max 1 ((gauge T.E).wallCost / Market.δ)) (10^93*C))
  obtain ⟨R,hR,c,ret⟩ := simultaneous hs real bank supply D (post 1) (fun i => row_valid i 1)
  obtain ⟨small,large⟩ := max_lt_iff.mp hR
  have ca : 200 * (a : ℝ) ≤ D := (le_max_right ..).trans (le_max_left ..)
  have pos : 0 < R := lt_of_le_of_lt ((by positivity : 0 ≤ 200 * (a : ℝ)).trans ca) hR
  have cost : (gauge T.E).wallCost / Market.δ ≤ R :=
    (le_max_right ..).trans ((le_max_left ..).trans large.le)
  have bound := (div_le_iff₀ (by exact_mod_cast Market.δ_pos)).mp cost
  refine ⟨R,(max_lt_iff.mp small).1,fun i => ?_⟩
  obtain ⟨far,w,X,entry⟩ := ret i
  let L : Market (gauge T.E) M :=
    ⟨W.place (some p),W.place_weight _,W.extended _,R,pos,bound,c i,post 1 i,w,X,entry⟩
  refine ⟨L,rfl,rfl,rfl,?_,prices i L rfl rfl,
    comparison hs real bank one hp beam ((le_max_right ..).trans large.le) (c i) i,
    tests i pos⟩
  change 200 * (a : ℝ) * R ≤ (((c i : ℤ) : ℚ) : ℝ)^2
  rw [Rat.cast_intCast]
  exact (mul_le_mul_of_nonneg_right ca pos.le).trans far.le

end Selection


section Change
open MegaC14C15
open SpineP677.P709 (WallAdmissible MarkerTransfer transfer_iff_marker)
variable [T.Bridge] [Coh.Coords W] {gs : GaugeSpec T.E} {hd : HorizontalData W T.E}
  {M : Mix T W a}

def baseGood (T : Tower) [T.Bridge] : Prop :=
  ∀ {A : HMat ℕ} {s : T.A}, A.Allowed → s ∈ T.H A →
    ∃ c, S3VerbatimGauge.Good A ((canonical T).baseMult A s) c

/-- The first branch reuses all arithmetic evidence. The second
    requires one way prices, literal base and center checks, coordinate
    tests, admissible walls and transfer on the marker frames only. -/
def reprice (gs : GaugeSpec T.E) (M : Mix T W a) : Prop :=
  Agreement gs ∨ (costAt gs a ∧ baseGood T ∧ CenterBounds T a (gauge T.E) ∧
    TestAdmissible a (gauge T.E) ∧ WallAdmissible (gauge T.E) a ∧
    MarkerTransfer M (gauge T.E))

theorem atGauge [T.Laws] (joint : JointAt P gs hd M) (h : reprice gs M) :
    JointAt P (gauge T.E) hd M := by
  rcases h with eq | ⟨cost,hb,center,test,wall,mark⟩
  · exact changeJoint eq joint
  obtain ⟨k,en,_,copies,cfg,_⟩ := joint
  let core := coreOfCosts cost k
  let : Mix.Core M (gauge T.E) hd (canonical T) := core
  let : Mix.Energy M := en
  have rules := S3VerbatimGauge.rulesOfBase T hb
  have transfer := (transfer_iff_marker (M := M) (hd := hd) cfg.sat rules wall).mpr mark
  exact jointAt core en transfer copies cfg rules center test

theorem atRows [T.Laws] (joint : JointAt P gs hd M) (h : reprice gs M)
    (data : picked M P) :
    JointAt P (gauge T.E) hd M ∧ (MixV5.pull M).Supported ∧
      Endpoint.W32.Supported (gauge T.E) M := by
  let : Mix.Energy M := joint.2.1
  have support := supportPicked data
  exact ⟨atGauge joint h,support,MixV5.toRows M support⟩

theorem independentAt [T.Laws] [T.Levels] (joint : JointAt P gs hd M)
    (h : reprice gs M) (data : picked M P) :
    ∃ Q : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • Q i) = 0 → v = 0 := by
  obtain ⟨fixed,_,support⟩ := atRows joint h data
  exact S3VerbatimGauge.pointsAtRows fixed support

/-- Only the generic fibre part is used for the last descent. -/
theorem fibresAt (j : JointAt P gs hd M) (cost : costAt gs a) :
    Fibres M (gauge T.E) (canonical T) where
  base hf hx := j.1.mult_baseMult hf hx
  image hf ad he at' inc :=
    j.2.2.1.im_le hf (admAt cost hf ad) he (fun i => admAt cost (he i) (at' i)) inc
  semi hf := j.2.1.semi hf

def cutChecks (gs : GaugeSpec T.E) (M : Mix T W a) (Ps : GoodSet) : Prop :=
  costAt gs a ∧ baseGood T ∧ CenterBounds T a (gauge T.E) ∧
    TestAdmissible a (gauge T.E) ∧ picked M Ps

theorem checksOfReprice [T.Laws] (j : JointAt P gs hd M)
    (price : reprice gs M) (data : picked M P) : cutChecks gs M P := by
  rcases price with eq | ⟨cost,hb,center,test,_⟩
  · obtain ⟨_,_,_,_,_,rules,center,test,_⟩ := changeJoint eq j
    refine ⟨?_,(S3VerbatimGauge.rules_iff T).mp rules,center,test,data⟩
    intro b Q d m c _ hm
    exact (eq.good _ _ _).mpr ((S3VerbatimGauge.gauge_good_iff T.E d m c).mpr hm)
  exact ⟨cost,hb,center,test,data⟩

/-- The original transfer gives the image inclusion. The new gauge
    needs no new transfer proof on the finite fibres for this branch. -/
theorem pointsFromCuts [T.Laws] [T.Levels] (j : JointAt P gs hd M)
    (h : cutChecks gs M P) :
    ∃ Q : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • Q i) = 0 → v = 0 := by
  obtain ⟨cost,hb,center,test,data⟩ := h
  let core := coreOfCosts cost j.1
  let : Mix.Laws M := core.toLaws
  let : Mix.Action M (gauge T.E) := core.toAction
  let : Mix.Energy M := j.2.1
  let : Fibres M (gauge T.E) (canonical T) := fibresAt j cost
  exact DirectC13C15.pointsOfSupport (M := M) j.2.2.2.2.1.pos
    (S3VerbatimGauge.rulesOfBase T hb) center test (MixV5.toRows M (supportPicked data))

end Change


section Assembly
open MegaC14C15

/-- Work on the selected output. The producer is not given the analytic
    order as an oracle. In the spectrum branch the prime set, coefficient
    system and horizontal data are fixed before the new seed is chosen. -/
def spectrumAt (T : Tower) [T.Bridge] {D : Coh} [Coh.Coords D]
    (Ps : GoodSet) (a : ℕ) (hd : HorizontalData D T.E) : Prop :=
  ∃ S : Spectrum T D a, SpectrumLaws S ∧ baseGood T ∧ CenterBounds T a (gauge T.E) ∧
    TestAdmissible a (gauge T.E) ∧ S3VerbatimGauge.extendAt S Ps hd

/-- The two local ways of completing the arithmetic and place data. -/
def finishAt (Ps : GoodSet) [T.Bridge] [Coh.Coords W] (gs : GaugeSpec T.E)
    (hd : HorizontalData W T.E) (M : Mix T W a) : Prop :=
  (reprice gs M ∧ picked M Ps) ∨ spectrumAt T Ps a hd

/-- The remaining uniform construction, with full access to the
    calibration output and the encoded copies. It is an explicit premise. -/
def LocalStep : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (D : Coh) [Coh.Coords D]
    [D.TorComplete] [D.Scaled] (Ps : GoodSet) [Coh.RRegular D Ps] (a : ℕ)
    (gs : GaugeSpec T.E) (hd : HorizontalData D T.E) (M : Mix T D a),
    JointAt Ps gs hd M → MixV5.Copies (MixV5.pull M) → finishAt Ps gs hd M

variable [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
  {gs : GaugeSpec T.E} {hd : HorizontalData W T.E} {M : Mix T W a}

/-- The spectrum path returns actual pencils on arbitrary encoded
    auxiliary frames, together with the original simultaneous support. -/
theorem spectrumRows (j : JointAt P gs hd M) (s : spectrumAt T P a hd) :
    ∃ (S : Spectrum T W a) (N : Mix T W a), SpectrumLaws S ∧
      JointAt P (gauge T.E) hd N ∧ Realizes N S ∧ MixV5.Copies (MixV5.pull N) ∧
      (∀ b : Frame a, b.mark = ∅ →
        S.Shows ((MixV5.pull N).pen b) (DirectC13C15.encodedRow a)) ∧
      (MixV5.pull N).Supported ∧ Endpoint.W32.Supported (gauge T.E) N := by
  obtain ⟨S,hs,hb,center,test,ext⟩ := s
  have cfg := j.2.2.2.2.1
  obtain ⟨N,fixed,real,prices⟩ :=
    S3VerbatimGauge.fromSpectrum S hs cfg hd hb center test ext
  let : Mix.Laws N := fixed.1.toLaws
  let : Mix.Energy N := fixed.2.1
  exact ⟨S,N,hs,fixed,real,MixV5.pull_copies N fixed.2.2.2.1,
    MixV5.pull_spectrum N hs real,MixV5.ofEstimates N hs real prices,
    S3VerbatimGauge.supportAtRows fixed hs real prices⟩

theorem completeAt (j : JointAt P gs hd M) (copies : MixV5.Copies (MixV5.pull M))
    (work : finishAt P gs hd M) :
    ∃ N : Mix T W a, JointAt P (gauge T.E) hd N ∧ MixV5.Copies (MixV5.pull N) ∧
      (MixV5.pull N).Supported ∧ Endpoint.W32.Supported (gauge T.E) N := by
  rcases work with ⟨price,markets⟩ | s
  · obtain ⟨fixed,source,support⟩ := atRows j price markets
    exact ⟨M,fixed,copies,source,support⟩
  obtain ⟨_,N,_,fixed,_,cp,_,source,support⟩ := spectrumRows j s
  exact ⟨N,fixed,cp,source,support⟩

theorem rowsOfTasks (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (work : LocalStep)
    (ha : 0 < a) (ord : BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ (Ps : GoodSet) (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
      (_ : Coh.RRegular D Ps) (h : HorizontalData D T.E) (N : Mix T D a),
      JointAt Ps (gauge T.E) h N ∧ MixV5.Copies (MixV5.pull N) ∧
      (MixV5.pull N).Supported ∧ Endpoint.W32.Supported (gauge T.E) N := by
  obtain ⟨Ps,D,dc,dt,ds,dr,g,h,N,j,cp⟩ := encodedOfTasks front rooms calibration trace ha ord
  exact ⟨Ps,D,dc,dt,ds,dr,h,completeAt j cp (work T D Ps a g h N j cp)⟩

theorem rankOfTasks (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (work : LocalStep) :
    RankLowerIndependentRationalProp := by
  apply S3VerbatimGauge.rankOfRows
  intro U laws levels bridge n hn ord
  obtain ⟨Ps,D,dc,_,_,_,h,N,j,_,_,supp⟩ :=
    rowsOfTasks front rooms calibration trace work hn ord
  exact ⟨Ps,D,dc,h,N,j,supp⟩

theorem lowerOfTasks (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (work : LocalStep) :
    RankLowerRationalProp :=
  lowerOfIndependent (rankOfTasks front rooms calibration trace work)

/-- A spectrum provider can also enter the order endpoint directly. -/
def SpectrumStep : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (D : Coh) [Coh.Coords D]
    [D.TorComplete] [D.Scaled] (Ps : GoodSet) [Coh.RRegular D Ps] (a : ℕ)
    (gs : GaugeSpec T.E) (hd : HorizontalData D T.E) (M : Mix T D a),
    JointAt Ps gs hd M → MixV5.Copies (MixV5.pull M) → spectrumAt T Ps a hd

theorem rankViaOrder (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (work : SpectrumStep) :
    RankLowerIndependentRationalProp ∧ RankLowerRationalProp := by
  suffices independent : RankLowerIndependentRationalProp from
    ⟨independent,lowerOfIndependent independent⟩
  apply S3VerbatimGauge.rankOfOrder
  intro U laws levels bridge n hn ord
  obtain ⟨Ps,D,dc,dt,ds,dr,g,h,N,j,cp⟩ := encodedOfTasks front rooms calibration trace hn ord
  obtain ⟨S,hs,hb,center,test,ext⟩ := work U D Ps n g h N j cp
  exact ⟨Ps,D,dc,dt,ds,dr,S,h,hs,j.2.2.2.2.1,hb,center,test,ext⟩

/-- It suffices to certify one output on the selected prime set. -/
def certified (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D Ps) (g : GaugeSpec T.E) (h : HorizontalData D T.E) (N : Mix T D a),
    JointAt Ps g h N ∧ MixV5.Copies (MixV5.pull N) ∧
      (cutChecks g N Ps ∨ spectrumAt T Ps a h)

/-- The room, including its rotation, calibration tests and tapes,
    stays available. This step never takes an order hypothesis. -/
def CutStep : Prop := P709.ForRooms (afterEncoding certified)

theorem CutStep.ofLocal (work : LocalStep) : CutStep := by
  intro ev up U laws levels bridge k hk D dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good result
  obtain ⟨Z,zc,zt,zs,zr,g,h,N,j,cp⟩ := result
  refine ⟨Z,zc,zt,zs,zr,g,h,N,j,cp,?_⟩
  rcases work U Z Ps k g h N j cp with ⟨p,d⟩ | s
  · exact Or.inl (checksOfReprice j p d)
  exact Or.inr s

theorem rankViaCuts (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (work : CutStep) :
    RankLowerIndependentRationalProp ∧ RankLowerRationalProp := by
  suffices independent : RankLowerIndependentRationalProp from
    ⟨independent,lowerOfIndependent independent⟩
  apply independentOfSeed
  intro A B h k hk ord
  obtain ⟨U,eq,laws,levels,⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower ⟨A,B,h⟩
  have hU : BridgeLowerMega.HasOrder U.E.a U.E.b k := by rw [eq]; exact ord
  obtain ⟨Ps,D,dc,dt,ds,dr,g,hd,N,j,_,checks⟩ :=
    useTasks front rooms calibration trace (goal := certified) work hk hU
  have fam : ∃ Q : Fin k → U.E.Point ℚ, ∀ v : Fin k → ℤ, (∑ i, v i • Q i) = 0 → v = 0 := by
    rcases checks with cuts | s
    · exact pointsFromCuts j cuts
    obtain ⟨_,_,_,fixed,_,_,_,_,supp⟩ := spectrumRows j s
    exact S3VerbatimGauge.pointsAtRows fixed supp
  rw [eq] at fam
  exact fam

end Assembly
end Conjectures.Bsd.S3MixV5Bridge
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C15/Align, C15/StageProof, Cat/Builder/Mirror,
   Mix/Defs, Mix/Copies, Mix/Transfer and Pencil/Core. -/

noncomputable section
namespace Conjectures.Bsd.S3MixV5Bridge

open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedEcTower (Tower HMat)
open MegaC14C15 (GaugeSpec HorizontalData Mix LitMult)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open SpineP677
open RankLowerIndependentRational
open S3VerbatimGauge (gauge)
open LowerDirectFasttrack

variable {T : Tower} {W : Coh} {a : ℕ} {P : GoodSet}

/-- A single positive common scale on the original encoded rows suffices. -/
theorem onEncodedRows (M : Mix T W a) :
    MegaC14C15.Endpoint.W32.Supported (gauge T.E) M ↔
      ∃ R : ℝ, 0 < R ∧ ∀ i : Fin a, ∃ c : ℚ,
        200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧
          (MixV5.pull M).SupportedAt (MixV5.startPost i) R c := by
  simp only [MegaC14C15.Endpoint.W32.Supported,MixV5.start,MixV5.supportedAt_iff]

namespace Costs
open Filter
open SeedEcTower (KB divFilter)
open scoped Classical

/- Count the scalar observations needed by a fixed calibration.
   Include all constant sequences, both halves and every coordinate
   test. Each new level also includes products and differences. -/
variable (u : ℕ → ℕ → KB)

private def atoms (k : ℕ) : Finset KB :=
  ((Finset.range (4^k)) ×ˢ (Finset.range (4^k))).image fun p => u p.1 p.2

private def values : ℕ → Finset KB
  | 0 => atoms u 0
  | k+1 =>
    let s := values k
    let t := s ×ˢ s
    atoms u (k+1) ∪ s ∪ t.image (fun p => p.1 * p.2) ∪ t.image (fun p => p.1 - p.2)

private theorem atoms_sub (k : ℕ) : atoms u k ⊆ values u k := by
  cases k with
  | zero => exact Finset.Subset.refl _
  | succ k =>
    rw [values]
    exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)

private theorem values_mono : Monotone (values u) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [values]
  exact Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)

private theorem atoms_card (k : ℕ) : (atoms u k).card ≤ 16^k := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_range,← mul_pow]
  exact le_rfl

private theorem values_card (k : ℕ) : (values u k).card ≤ 2^(8 * 4^k) := by
  induction k with
  | zero => exact (atoms_card u 0).trans (by decide)
  | succ k ih =>
    let b : ℕ := 2^(8 * 4^k)
    have large : 16^(k+1) ≤ b := by
      change (2^4 : ℕ)^(k+1) ≤ _
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.lt_two_pow_self (n := k)
      have : 2^k ≤ (4:ℕ)^k := Nat.pow_le_pow_left (by decide) _
      omega
    have hb : 4 ≤ b := le_trans (show 4 ≤ 16^(k+1) by
      rw [pow_succ]
      have : 0 < (16:ℕ)^k := by positivity
      omega) large
    have mul : (values u k ×ˢ values u k).card ≤ b*b := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul ih ih
    rw [pow_succ 4,← mul_assoc, pow_mul,values]
    refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ((atoms_card u _).trans large) ih))
        (Finset.card_image_le.trans mul))) (Finset.card_image_le.trans mul)) ?_)
    change b+b+b*b+b*b ≤ b^4
    have h : 4 ≤ b^2 := (show 4 ≤ 4^2 by decide).trans (Nat.pow_le_pow_left hb 2)
    nlinarith [Nat.mul_le_mul_right (b^2) h, Nat.mul_le_mul_right b hb]

private theorem member (i D k : ℕ) (hi : i < 4^k) (hd : D < 4^k) :
    u i D ∈ values u k :=
  atoms_sub u k (Finset.mem_image.mpr ⟨(i,D),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hd⟩,rfl⟩)

private theorem threshold (b D : ℕ) (hb : 2 ≤ b) (hD : 0 < D) :
    ∃ k : ℕ, D < b^k ∧ b^k ≤ b*D := by
  have ex : ∃ k : ℕ, D < b^k :=
    ⟨D, (Nat.lt_two_pow_self (n := D)).trans_le (Nat.pow_le_pow_left hb _)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => simp only [pow_zero]; exact Nat.mul_pos (by omega) hD
  | succ k =>
    have le : b^k ≤ D := Nat.le_of_not_lt (Nat.find_min ex (show k < Nat.find ex by omega))
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ le

variable (cover : ∀ x : KB, ∃ i, u i 0 = x)
include cover

private theorem appears (x : KB) : ∃ k, x ∈ values u k := by
  obtain ⟨i,rfl⟩ := cover x
  exact ⟨i, member u i 0 i ((Nat.lt_two_pow_self (n := i)).trans_le
    (Nat.pow_le_pow_left (by decide) i)) (by positivity)⟩

private def height (x : KB) : ℝ :=
  (16:ℝ) ^ Nat.find (appears u cover x)

private theorem height_le {x : KB} {k : ℕ} (h : x ∈ values u k) :
    height u cover x ≤ (16:ℝ)^k :=
  pow_le_pow_right₀ (by norm_num) (Nat.find_min' (appears u cover x) h)

private theorem height_ops (x y : KB) :
    height u cover (x*y) ≤ 16 * max (height u cover x) (height u cover y) ∧
    height u cover (x-y) ≤ 16 * max (height u cover x) (height u cover y) := by
  let k := max (Nat.find (appears u cover x)) (Nat.find (appears u cover y))
  have pair : (x,y) ∈ values u k ×ˢ values u k :=
    Finset.mem_product.mpr ⟨values_mono u (le_max_left ..) (Nat.find_spec (appears u cover x)),
      values_mono u (le_max_right ..) (Nat.find_spec (appears u cover y))⟩
  have he : 16 * max (height u cover x) (height u cover y) = (16:ℝ)^(k+1) := by
    have h : Monotone (fun n : ℕ => (16:ℝ)^n) :=
      fun _ _ h => pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ', show (16:ℝ)^k = max (height u cover x) (height u cover y) from h.map_max ..]
  rw [he]
  constructor
  · apply height_le
    rw [values]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),pair,rfl⟩))
  · apply height_le
    rw [values]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),pair,rfl⟩)

private theorem height_gen (i : ℕ) :
    ∀ᶠ D in divFilter, height u cover (u i D) ≤ 16 * (D:ℝ)^2 := by
  filter_upwards [(eventually_gt_atTop i).filter_mono divFilter.le_atTop] with D big
  obtain ⟨k,left,right⟩ := threshold 4 D (by decide) (by omega)
  apply (height_le u cover (member u i D k (big.trans left) left)).trans
  have h : (4:ℝ)^k ≤ 4 * D := by exact_mod_cast right
  calc
    (16:ℝ)^k = ((4:ℝ)^k)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    _ ≤ (4 * (D:ℝ))^2 := by gcongr
    _ = _ := by ring

omit cover in
private theorem escape (s : Finset KB) : ∃ n : ℕ, n ≤ s.card ∧ (n:KB) ∉ s := by
  by_contra h
  have sub : (Finset.range (s.card+1)).image (fun i : ℕ => (i:KB)) ⊆ s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Classical.byContradiction fun hn => h ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),hn⟩
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := KB)),Finset.card_range] at this
  omega

private theorem expensive {D : ℕ} (hD : 0 < D) :
    ∃ n : ℕ, n ≤ 2^(32*D^2) ∧ (D:ℝ)^4 ≤ height u cover n := by
  obtain ⟨k,left,right⟩ := threshold 2 D (by decide) hD
  obtain ⟨n,hn,no⟩ := escape (values u k)
  refine ⟨n, hn.trans ((values_card u k).trans ?_), ?_⟩
  · apply Nat.pow_le_pow_right (by decide)
    have h : 4^k ≤ (2*D)^2 := by
      rw [show (4:ℕ) = 2^2 from rfl, ← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left right 2
    nlinarith
  have high : k ≤ Nat.find (appears u cover (n:KB)) :=
    le_of_not_ge fun small => no (values_mono u small (Nat.find_spec (appears u cover (n:KB))))
  have h : (D:ℝ) ≤ 2^k := by exact_mod_cast left.le
  calc
    (D:ℝ)^4 ≤ ((2:ℝ)^k)^4 := by gcongr
    _ = (16:ℝ)^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) high

end Costs
namespace Costs
open Filter
open SeedEcTower (KB Curve divFilter)
open SeedEcTower.AG (Line LR)
open MegaC14C15
open MegaC14C15.Endpoint (z)
open MegaC14C15.LitMult (Coord Adm Good LineLE)
open SeedC03 (Abs RP)
open scoped Classical

section
open Cardinal in
local instance : Countable KB := mk_le_aleph0_iff.mp <| by
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ KB

variable {E : Curve} {g : GaugeSpec E} {p : KB → ℝ}

def bounded (p : KB → ℝ) (m : LitMult E) : Prop :=
  ∃ C : ℝ, ∀ᶠ D in divFilter, p (atO (m D)) ≤ C * (D:ℝ)^2

structure Control (T : Tower) [T.Bridge] (a : ℕ) (g : GaugeSpec T.E) (p : KB → ℝ) : Prop where
  ops (x y : KB) : p (x*y) ≤ 16 * max (p x) (p y) ∧ p (x-y) ≤ 16 * max (p x) (p y)
  center (i : Bool) : ∀ᶠ D in divFilter, p (atO (halves T a g i D)) ≤ 16 * (D:ℝ)^2
  test (i : Fin a) (d : Coord) (x : Option KB) : bounded p (d.ell T.E g (z i) x 2)
  full (i : Fin a) (d : Coord) (x : Option KB) : bounded p (d.ell T.E (gauge T.E) (z i) x 2)
  large {D : ℕ} : 0 < D → ∃ n : ℕ, n ≤ 2^(32*D^2) ∧ (D:ℝ)^4 ≤ p n

theorem control (T : Tower) [T.Bridge] (a : ℕ) (g : GaugeSpec T.E) :
    ∃ p, Control T a g p := by
  let I := KB ⊕ Bool ⊕ Bool × Fin a × Coord × Option KB
  let data : I → ℕ → KB
    | .inl x, _ => x
    | .inr (.inl i), D => atO (halves T a g i D)
    | .inr (.inr (false,i,d,x)), D => atO (d.ell T.E g (z i) x 2 D)
    | .inr (.inr (true,i,d,x)), D => atO (d.ell T.E (gauge T.E) (z i) x 2 D)
  let : Nonempty I := ⟨.inl 0⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat I
  let v := data ∘ e
  have cover : ∀ x : KB, ∃ i, v i 0 = x := by
    intro x
    obtain ⟨i,hi⟩ := onto (.inl x)
    exact ⟨i,by rw [show v i = data (e i) from rfl,hi]⟩
  have bound (j : I) : ∀ᶠ D in divFilter, height v cover (data j D) ≤ 16 * (D:ℝ)^2 := by
    obtain ⟨i,rfl⟩ := onto j
    exact height_gen v cover i
  exact ⟨height v cover,height_ops v cover,fun i => bound (.inr (.inl i)),
    fun i d x => ⟨16,bound (.inr (.inr (false,i,d,x)))⟩,
    fun i d x => ⟨16,bound (.inr (.inr (true,i,d,x)))⟩,fun h => expensive v cover h⟩

theorem bounded_const {m : LitMult E} {x : KB}
    (h : ∀ᶠ D in divFilter, atO (m D) = x) : bounded p m := by
  refine ⟨|p x|,?_⟩
  filter_upwards [h, divFilter.eventually_pos] with D eq pos
  rw [eq]
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
    (one_le_pow₀ (by exact_mod_cast pos)))

theorem bounded_base [T.Levels] [T.Bridge] {A : HMat ℕ} {x : T.A} (hx : x ∈ T.H A) :
    bounded p ((canonical T).baseMult A x) := by
  obtain ⟨D,hD,mem⟩ := (divFilter.eventually_pos.and (T.eventually_level hx)).exists
  apply bounded_const (x := atO (T.levelSection D A x))
  filter_upwards [divFilter.eventually_dvd hD,divFilter.eventually_pos] with d dvd pos
  obtain ⟨k,rfl⟩ := dvd
  change atO (T.levelSection (D*k) A x) = _
  rw [T.levelSection_transition (Nat.pos_of_mul_pos_left pos) mem,CenterProof.pullNO]

theorem bounded_ops [T.Bridge] {g : GaugeSpec T.E} (ctrl : Control T a g p)
    {m n : LitMult T.E} (hm : bounded p m) (hn : bounded p n) :
    bounded p (m*n) ∧ bounded p (m-n) := by
  obtain ⟨c,hc⟩ := hm
  obtain ⟨b,hb⟩ := hn
  have pair : ∀ᶠ D in divFilter, 16 * max (p (atO (m D))) (p (atO (n D))) ≤
      (16 * max c b) * (D:ℝ)^2 := by
    filter_upwards [hc,hb] with D u v
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le
      (u.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)))
      (v.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))) (by norm_num)
  exact ⟨⟨_, pair.mono fun D h => (ctrl.ops (atO (m D)) (atO (n D))).1.trans h⟩,
    ⟨_, pair.mono fun D h => (ctrl.ops (atO (m D)) (atO (n D))).2.trans h⟩⟩
end

section
variable {E : Curve} {g : GaugeSpec E} {p : KB → ℝ} {A : HMat ℕ} {m : LitMult E} {c : ℝ}

/-- Keep every field and every finite place. At an infinite place the
    additional bound depends only on the value at the geometric origin. -/
def refineGauge (g : GaugeSpec E) (p : KB → ℝ) : GaugeSpec E :=
  {g with size := fun {r} v L s {_} x =>
    if r = none then max (g.size v L s x) (Real.exp (p (atO s))) else g.size v L s x}

theorem forgetLine {L : Line (Ec.world E)} {r : RP} {v : Abs r} {s : (Ec.world E).Fn}
    {b : ℝ} (h : LineLE (refineGauge g p) L v s b) : LineLE g L v s b := by
  intro R x
  specialize h x
  simp only [refineGauge] at h
  split at h
  · exact (le_max_left ..).trans h
  exact h

theorem forget (h : Good (refineGauge g p) A m c) : Good g A m c := by
  obtain ⟨n,hn,high⟩ := h.bound
  exact ⟨h.allowed,h.mem,h.isOver,n,hn,high.mono fun _ H _ v => forgetLine (H v)⟩

theorem restrictAdm (h : Adm (refineGauge g p) A m) : Adm g A m :=
  h.imp fun _ => forget

theorem boundOfAdm (h : Adm (refineGauge g p) A m) : bounded p m := by
  obtain ⟨c,H⟩ := h
  obtain ⟨n,hn,high⟩ := H.bound
  let v : Abs none := Classical.choice inferInstance
  refine ⟨(n:ℝ) + c,?_⟩
  filter_upwards [high,divFilter.eventually_pos] with D hD hd
  have b := hD v (R := LR.self KB) 0
  simp only [refineGauge, ite_true, kCost, archLoss] at b
  have e : (1:ℝ) ≤ (D:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hd)
  apply Real.exp_le_exp.mp
  rw [add_mul,Real.exp_add]
  refine (le_max_right ..).trans (b.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
  exact (le_mul_of_one_le_right (Nat.cast_nonneg n) e).trans
    (by linarith [Real.add_one_le_exp ((n:ℝ)*D^2)])

theorem liftGood {b : ℝ} (h : Good g A m c)
    (bound : ∀ᶠ D in divFilter, p (atO (m D)) ≤ b * (D:ℝ)^2) :
    Good (refineGauge g p) A m (max c b) := by
  obtain ⟨n,hn,high⟩ := h.bound
  refine ⟨h.allowed,h.mem,h.isOver,n,hn,?_⟩
  filter_upwards [high,bound] with D hD le
  intro r v R x
  cases r with
  | some q => exact hD v x
  | none =>
    apply max_le
    · refine (hD v x).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)))
        (Nat.cast_nonneg _)
    · exact (Real.exp_le_exp.mpr (le.trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (S3VerbatimGauge.one_le_kCost _ hn))

theorem liftAdm (h : Adm g A m) (u : bounded p m) : Adm (refineGauge g p) A m := by
  obtain ⟨_,hc⟩ := h
  obtain ⟨_,hb⟩ := u
  exact ⟨_,liftGood hc hb⟩

theorem liftStable (h : Stable g a m) : Stable (refineGauge g p) a m := by
  refine ⟨h.fieldOfDef,fun w => ?_⟩
  filter_upwards [h.size w] with D step
  intro r v b old R x
  have o := step v b (forgetLine old) x
  have i := old (R := LR.self KB) 0
  cases r with
  | some q => exact o
  | none =>
    simp only [refineGauge,ite_true,LitMult.pull,CenterProof.pullO] at i ⊢
    exact max_le o ((le_max_right ..).trans i)

section
variable [T.Bridge] {gs : GaugeSpec T.E}

theorem liftRules [T.Levels] (ctl : Control T a gs p) (h : AdmissibleRules gs (canonical T)) :
    AdmissibleRules (refineGauge gs p) (canonical T) where
  base hw hx := liftAdm (h.base hw hx) (bounded_base hx)
  product u v := liftAdm (h.product (restrictAdm u) (restrictAdm v))
    (bounded_ops ctl (boundOfAdm u) (boundOfAdm v)).1
  difference u v := liftAdm (h.difference (restrictAdm u) (restrictAdm v))
    (bounded_ops ctl (boundOfAdm u) (boundOfAdm v)).2

theorem liftCenter [T.Laws] [T.Levels] (ctl : Control T a gs p) (h : CenterBounds T a gs) :
    CenterBounds T a (refineGauge gs p) := by
  obtain ⟨C,high⟩ := h.cost
  refine ⟨h.definedOver,⟨max C 16, fun i => ?_⟩,fun i => liftStable (h.stable i)⟩
  have old : Good gs (MegaC14C15.Endpoint.center a) (halves T a gs i) C :=
    ⟨(HMat.Graded.diagId _).nsmul _, Eventually.of_forall
      (fun D => CenterProof.half_mem a D T gs i),h.definedOver i, high i⟩
  exact (liftGood old (ctl.center i)).bound

theorem liftTests (ctl : Control T a gs p) (h : TestAdmissible a gs) :
    TestAdmissible a (refineGauge gs p) :=
  fun i d x hx => liftAdm (h i d x hx) (ctl.test i d x)

end
end

section
open S3VerbatimGauge (dLine_zero kCost_one)
open SeedEcTower.AG.Space (Fn)
open SeedC03.Sheet (Ob)
variable {E : Curve} {p : KB → ℝ} {m : LitMult E}

/-- An integer of at most 32 D² bits is an admissible scalar in the
    specified whole section gauge, with a common field and loss one. -/
theorem scalarGood (n : ℕ → ℕ) (hn : ∀ D, 0 < D → n D ≤ 2^(32*D^2)) :
    S3VerbatimGauge.Good 0 (fun D => (n D : KB) • (1 : (Ec.world E).Fn)) (32*Real.log 2) := by
  refine ⟨.zero,Eventually.of_forall (fun D => ?_),⟨⊥,Eventually.of_forall (fun D => ?_)⟩,
    1,one_pos,?_⟩
  · rw [dLine_zero]
    exact ((0 : Line (Ec.world E)).sects).smul_of_tower_mem (n D : KB) Line.one_mem
  · exact Fn.Over.one.smul (natCast_mem _ _)
  filter_upwards [divFilter.eventually_pos] with D hD
  intro r v x
  rw [dLine_zero,Line.size_smul,Line.size_one,Line.gauge_zero,mul_one,kCost_one,one_mul]
  cases r with
  | some q => exact v.nonarch.apply_natCast_le_one (by simp) (map_one _)
  | none =>
    rw [v.nat_none,archLoss,show 32 * Real.log 2 * D^2 =
      ((32*D^2 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast hn D hD

theorem unboundedOfLarge
    (h : ∀ᶠ D : ℕ in divFilter, (D:ℝ)^4 ≤ p (atO (m D))) : ¬ bounded p m := by
  rintro ⟨C,ev⟩
  obtain ⟨B,hB⟩ := exists_nat_gt C
  obtain ⟨D,le,hi,big⟩ := (h.and (ev.and
    ((eventually_gt_atTop B).filter_mono divFilter.le_atTop))).exists
  have pos : 0 < (D:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt big
  have lt : C < (D:ℝ)^2 := hB.trans_le (by exact_mod_cast
    (big.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) D)))
  exact (mul_lt_mul_of_pos_right lt (sq_pos_of_pos pos)).not_ge
    ((show (D:ℝ)^2 * D^2 = D^4 by ring).le.trans (le.trans hi))

/-- The two representatives agree at every positive level and are
    accepted by the prescribed gauge. Both exceed the added bound. -/
theorem pair [T.Bridge] {gs : GaugeSpec T.E} (ctl : Control T a gs p) :
    ∃ m n : LitMult T.E, m 0 = 0 ∧ n 0 = 1 ∧ m =ᶠ[divFilter] n ∧
      S3VerbatimGauge.Good 0 m (32*Real.log 2) ∧ S3VerbatimGauge.Good 0 n (32*Real.log 2) ∧
      ¬ bounded p m ∧ ¬ bounded p n := by
  let f (b D : ℕ) := if h : 0 < D then (ctl.large h).choose else b
  let v (b : ℕ) : LitMult T.E := fun D => (f b D : KB) • (1 : (Ec.world T.E).Fn)
  have good (b : ℕ) : S3VerbatimGauge.Good 0 (v b) (32*Real.log 2) := by
    apply scalarGood
    intro D hd
    simpa only [f,dite_eq_left hd] using (ctl.large hd).choose_spec.1
  have high (b : ℕ) : ¬ bounded p (v b) := by
    apply unboundedOfLarge
    filter_upwards [divFilter.eventually_pos] with D hd
    change (D:ℝ)^4 ≤ p ((f b D : KB) * 1)
    simp only [mul_one,f,dite_eq_left hd]
    exact (ctl.large hd).choose_spec.2
  exact ⟨v 0,v 1,by simp [v,f],by simp [v,f],
    divFilter.eventually_pos.mono (fun D h => by simp [v,f,h]),good 0,good 1,high 0,high 1⟩

theorem emptyFits (a : ℕ) : (⊥ : Mix.Frame a).Fits 0 0 := by
  have ok : (⊥ : Mix.Frame a).OK 0 := by
    refine ⟨⟨fun i hi => (Finset.notMem_empty i hi).elim,Finset.disjoint_empty_left _⟩,
      ⟨HMat.Graded.zero,?_,?_⟩,?_⟩
    · intro i j h
      exact (h rfl).elim
    · intro i j h
      exact (h rfl).elim
    intro x hx ne
    exact (ne (SeedEcTower.QMat.ext fun i j => by
      rw [SeedEcTower.QMat.zero_apply]
      exact not_ne_iff.mp fun nz => Finset.notMem_empty i (hx nz))).elim
  exact ⟨ok,by simpa using ok,HMat.on_zero _⟩

theorem differentPrice [T.Bridge] {gs : GaugeSpec T.E} (ctl : Control T a gs p) :
    ¬ costAt (refineGauge gs p) a := by
  obtain ⟨m,_,_,_,_,hm,_,bad,_⟩ := pair ctl
  exact fun h => bad (boundOfAdm ⟨_,h (emptyFits a) hm⟩)
end

section
open SeedC03.Sheet (Ob Cut)
open SeedC03.HeckeWeil.AR (len)
variable {p : KB → ℝ} {gs : GaugeSpec T.E} [Coh.Coords W]

/-- On the horizontal maps retain all bounded observations. The
    calibration gives no congruence requirement on the other literals. -/
def horizontal (p : KB → ℝ) {E : Curve} (h : HorizontalData W E) : HorizontalData W E :=
  { h with
    hsend := fun A B f => h.hsend A B
      (if bounded (E := E) p (fun D => f D 1) then f else fun _ => f 0)
    hsend_on := fun _ _ _ => h.hsend_on .. }

theorem horizontal_act {E : Curve} (h : HorizontalData W E) (A B : HMat ℕ) (m : LitMult E) :
    (horizontal p h).act A B m =
      if bounded p m then h.act A B m else h.act A B (fun _ => m 0) := by
  have e : (fun D => LinearMap.mulLeft KB (m D) 1) = m :=
    funext fun D => mul_one _
  unfold HorizontalData.act horizontal
  dsimp only
  rw [e]
  split <;> rfl

variable [T.Bridge] {hd : HorizontalData W T.E} {M : Mix T W a}

theorem scalarSeparation [T.Laws] (ctl : Control T a gs p) (h : Mix.Core M gs hd (canonical T))
    (rules : AdmissibleRules gs (canonical T)) :
    ∃ m n : LitMult T.E, m =ᶠ[divFilter] n ∧
      Good (gauge T.E) 0 m (32*Real.log 2) ∧ Good (gauge T.E) 0 n (32*Real.log 2) ∧
        (horizontal p hd).act 0 0 m ≠ (horizontal p hd).act 0 0 n := by
  obtain ⟨m,n,m0,n0,same,gm,gn,hm,hn⟩ := pair ctl
  refine ⟨m,n,same,(S3VerbatimGauge.gauge_good_iff ..).mpr gm,
    (S3VerbatimGauge.gauge_good_iff ..).mpr gn,?_⟩
  rw [horizontal_act, horizontal_act, ite_eq_right hm, ite_eq_right hn, m0, n0]
  change hd.act 0 0 0 ≠ hd.act 0 0 1
  have fit := emptyFits a
  have zero : M.mult ⊥ 0 0 0 = hd.act 0 0 0 := by
    have unit := unitAdm rules
    have az : Adm gs 0 0 := by simpa using rules.difference unit unit
    simpa using h.mult_marker fit rfl az
  intro eq
  have bot : (W.η.ob 1).zero (W.η.ob 1) = (W.η.ob 1).id := by
    have o := h.mult_marker fit rfl (unitAdm rules)
    rw [h.mult_one fit.ok,sub_zero,h.unit] at o
    rw [h.mult_zero fit,sub_zero,h.unit] at zero
    exact zero.trans (eq.trans o.symm)
  have k := congrArg (fun f : W.G.Arr => f.ker) bot
  rw [Ob.ker_zero,Ob.ker_id] at k
  have r : (W.η.ob 1).rk = 0 := by
    change len (W.η.ob 1).full = 0
    rw [k,Cut.len_bot]
  have unit : W.η.ob 1 = 1 := by
    simpa only [(W.place none).zero] using ((W.place none).isLine 0).eta
  rw [unit,Ob.rk_one] at r
  exact one_ne_zero r
end

section
open TowerUnified (Pen)
open SpineP677.P709 (JointAt jointAt)
variable [T.Bridge] [Coh.Coords W] {gs : GaugeSpec T.E}
    {hd : HorizontalData W T.E} {M : Mix T W a} (k : Mix.Core M gs hd (canonical T)) (p : KB → ℝ)

/-- Keep the actual objects and the maps on tower sections. The
    marker pencil uses the new horizontal specification at all inputs. -/
def penAt (b : Mix.Frame a) : Pen T W.C :=
  { M.pen b with
    map := if b.Valid ∧ b.slots = ∅ then
      ((horizontal p hd).marker T (canonical T).baseMult b.mark).map else (M.pen b).map
    map_on := by
      intro A B x
      split
      · rename_i h
        rw [k.pen_marker h.1 h.2]
        exact ((horizontal p hd).marker T (canonical T).baseMult b.mark).map_on A B x
      exact (M.pen b).map_on A B x }

theorem penAt_marker {b : Mix.Frame a} (hb : b.Valid) (hs : b.slots = ∅) :
    penAt k p b = (horizontal p hd).marker T (canonical T).baseMult b.mark := by
  simp only [penAt,ite_eq_left (And.intro hb hs),k.pen_marker hb hs]
  rfl

theorem penAt_aux {b : Mix.Frame a} (hs : b.slots ≠ ∅) : penAt k p b = M.pen b := by
  simp only [penAt,ite_eq_right (show ¬ (b.Valid ∧ b.slots = ∅) from fun h => hs h.2)]

variable [T.Levels]

theorem penAt_map {b : Mix.Frame a} {A B : HMat ℕ} {x : T.A} (hx : x ∈ T.H (B-A)) :
    (penAt k p b).map A B x = (M.pen b).map A B x := by
  by_cases h : b.Valid ∧ b.slots = ∅
  · rw [penAt_marker k p h.1 h.2,k.pen_marker h.1 h.2]
    change W.lift _ _ ((horizontal p hd).act A B ((canonical T).baseMult (B-A) x)) =
      W.lift _ _ (hd.act A B ((canonical T).baseMult (B-A) x))
    rw [horizontal_act,ite_eq_left (bounded_base hx)]
    rfl
  simp only [penAt,ite_eq_right h]

variable [T.Laws]

theorem penAt_ex {b : Mix.Frame a} (hb : b.Valid) : PenExt.Ex (penAt k p b) := by
  have h := k.ex hb
  have jump {A d : HMat ℕ} {s : T.A} (hs : s ∈ T.H d) :
      (penAt k p b).map A (A+d) s = (M.pen b).map A (A+d) s :=
    penAt_map k p (by rwa [add_sub_cancel_left])
  have col {A d : HMat ℕ} {s t : T.A} (hp : T.Pencil d s t) :
      (penAt k p b).col A d s t = (M.pen b).col A d s t := by
    rw [Pen.col,Pen.col,jump hp.left,
      jump hp.right]
  have row {A d : HMat ℕ} {s t : T.A} (hp : T.Pencil d s t) :
      (penAt k p b).row A d s t = (M.pen b).row A d s t := by
    rw [Pen.row,Pen.row,jump hp.right,
      jump hp.left]
  refine { toDomain := h.toDomain, map_one := ?_, map_add := ?_, map_comp := ?_, lexAt := ?_, epi := ?_ }
  · intro u hu
    rw [penAt_map k p (A := u) (B := u) (x := 1) (by rw [sub_self]; exact T.one_mem)]
    exact h.map_one hu
  · intro u v s t hu hv hs ht
    rw [penAt_map k p (Submodule.add_mem _ hs ht),penAt_map k p hs,penAt_map k p ht]
    exact h.map_add hu hv hs ht
  · intro u v w s t hu hv hw hs ht
    have mem : t*s ∈ T.H (w-u) := by
      simpa only [sub_add_sub_cancel] using T.mul_mem ht hs
    rw [penAt_map k p hs,penAt_map k p ht,penAt_map k p mem]
    exact h.map_comp hu hv hw hs ht
  · intro u d s t hu ho hd hp
    have old := h.lexAt hu ho hd hp
    constructor
    · rw [col hp]
      exact old.mono
    rw [col hp,row hp]
    exact old.exact
  intro u d s t hu ho hs hp
  rw [row hp]
  exact h.epi hu ho hs hp
end

section
open TowerUnified (Pen)
open SpineP677.P709 (JointAt jointAt)
variable [T.Bridge] [Coh.Coords W] {gs : GaugeSpec T.E}
    {hd : HorizontalData W T.E} {M : Mix T W a} (k : Mix.Core M gs hd (canonical T)) (p : KB → ℝ)

def onMarkers : Mix T W a where
  pen := penAt k p
  act := M.act
  act_typed := M.act_typed

variable [T.Levels] [T.Laws]

theorem core : Mix.Core (onMarkers k p) (refineGauge gs p) (horizontal p hd) (canonical T) where
  supp hb := k.supp hb
  dom hb := k.dom hb
  ex := penAt_ex k p
  bundle hb := k.bundle hb
  colors hb := k.colors hb
  unit := k.unit
  obj_add h hb hc := k.obj_add h hb hc
  map_mul {b c Q Q' R R' s t} h hb hb' hc hc' hs ht := by
    have st : s*t ∈ T.H (Q'+R'-(Q+R)) := by
      rw [add_sub_add_comm]
      exact T.mul_mem hs ht
    simp only [onMarkers,penAt_map k p st,penAt_map k p hs,penAt_map k p ht]
    exact k.map_mul h hb hb' hc hc' hs ht
  linear {b} hb := by
    constructor
    intro u hu x
    have hx : algebraMap KB T.A x ∈ T.H (u-u) := by rw [sub_self]; exact T.scalar_mem x
    simp only [onMarkers,penAt_map k p hx]
    exact (k.linear hb).map_sca hu x
  integral f h := k.integral f (forget h)
  mult_congr f h := k.mult_congr f (restrictAdm h)
  mult_one := k.mult_one
  mult_zero := k.mult_zero
  mult_mul f j u v := k.mult_mul f j (restrictAdm u) (restrictAdm v)
  mult_add f u v := k.mult_add f (restrictAdm u) (restrictAdm v)
  mult_natural {b Q R d m s} f j v hs := by
    have hs' : s ∈ T.H (R-d-(Q-d)) := by rwa [sub_sub_sub_cancel_right]
    simp only [onMarkers,penAt_map k p hs,penAt_map k p hs']
    exact k.mult_natural f j (restrictAdm v) hs
  mult_tensor h f j u v := k.mult_tensor h f j (restrictAdm u) (restrictAdm v)
  pen_marker := penAt_marker k p
  mult_marker f e u := by
    rw [horizontal_act,ite_eq_left (boundOfAdm u)]
    exact k.mult_marker f e (restrictAdm u)
  mult_baseMult {b Q d x} f hx := by
    have hx' : x ∈ T.H (Q-(Q-d)) := by rwa [sub_sub_cancel]
    simp only [onMarkers,penAt_map k p hx']
    exact k.mult_baseMult f hx

omit [T.Levels] [T.Laws] in
theorem transfer (tr : Mix.Transfer M gs) : Mix.Transfer (onMarkers k p) (refineGauge gs p) where
  im_le hf ad he at' inc := tr.im_le hf (restrictAdm ad) he (fun i => restrictAdm (at' i)) inc
  wall_mono := tr.wall_mono
  im_le_at good pos hf ad he at' inc :=
    tr.im_le_at good pos hf (restrictAdm ad) he (fun i => restrictAdm (at' i)) inc
  wall_red_mono := tr.wall_red_mono

omit [T.Levels] [T.Laws] in
theorem copies (h : Copies M) : Copies (onMarkers k p) := by
  intro l m eq f hf
  have aux (j : Mix.Lane a) : (onMarkers k p).pen ⟨∅,{j}⟩ = M.pen ⟨∅,{j}⟩ :=
    penAt_aux k p (Finset.singleton_ne_empty _)
  rw [aux, aux]
  exact h eq hf

theorem adapted (ctl : Control T a gs p) (j : JointAt P gs hd M) :
    JointAt P (refineGauge gs p) (horizontal p hd) (onMarkers k p) := by
  obtain ⟨_,en,tr,cp,cfg,rules,center,test,_⟩ := j
  exact jointAt (core k p) ⟨en.rank,en.semi⟩ (transfer k p tr) (copies k p cp) cfg
    (liftRules ctl rules) (liftCenter ctl center) (liftTests ctl test)
end

section
open SpineP677.P709 (JointAt jointAt)
variable {p : KB → ℝ} {gs : GaugeSpec T.E} {M : Mix T W a}

/-- On frames with no marker a literal outside the allowed domain
    can be evaluated at the initial level. No wall uses such a frame. -/
def initial (M : Mix T W a) (p : KB → ℝ) : Mix T W a :=
  { M with
    act := fun b Q R m => M.act b Q R
      (if b.mark = ∅ ∧ ¬ bounded p m then fun _ => m 0 else m)
    act_typed := fun _ _ _ _ => M.act_typed .. }

variable {b : Mix.Frame a} {Q d : HMat ℕ} {m : LitMult T.E}

theorem initial_mult (h : bounded p m) :
    (initial M p).mult b Q d m = M.mult b Q d m := by
  simp only [Mix.mult,initial,h,not_true_eq_false,and_false,ite_false]

theorem row_mark {v} (row : b.Row v) : b.mark ≠ ∅ := by
  intro e
  apply row.ne
  apply SeedEcTower.QMat.ext
  intro i j
  rw [SeedEcTower.QMat.zero_apply]
  exact not_ne_iff.mp fun nz => Finset.notMem_empty j (e ▸ row.cols nz)

theorem bounded_same {n : LitMult T.E} (u : bounded p m) (e : m =ᶠ[divFilter] n) :
    bounded p n := by
  obtain ⟨c,h⟩ := u
  refine ⟨c,?_⟩
  filter_upwards [e,h] with D eq b
  rwa [← eq]

set_option maxHeartbeats 500000 in
theorem initial_transfer [Coh.Zonal W] (tr : Mix.Transfer M (refineGauge gs p)) :
    Mix.Transfer (initial M p) (refineGauge gs p) where
  im_le f u h t step := by
    have le := tr.im_le f u h t step
    rw [initial_mult (boundOfAdm u)]
    refine le.trans (le_of_eq (Finset.sup_congr rfl ?_))
    intro i _
    rw [initial_mult (boundOfAdm (t i))]
  wall_mono P r hr hf := by
    simp only [Mix.wallMult,Mix.mult,initial,row_mark r,false_and,ite_false]
    exact tr.wall_mono P r hr hf
  im_le_at hp hh f u h t step := by
    have le := tr.im_le_at hp hh f u h t step
    simp only [Mix.redMult,initial_mult (boundOfAdm u)]
    refine le.trans (le_of_eq (Finset.sup_congr rfl ?_))
    intro i _
    rw [initial_mult (boundOfAdm (t i))]
    rfl
  wall_red_mono P hp hh r hr hf := by
    simp only [Mix.redMult,Mix.mult,initial,row_mark r,false_and,ite_false]
    exact tr.wall_red_mono P hp hh r hr hf

section
variable [T.Bridge] [Coh.Coords W] {hd : HorizontalData W T.E}

theorem initial_core [T.Levels] (k : Mix.Core M (refineGauge gs p) hd (canonical T))
    (rules : AdmissibleRules (refineGauge gs p) (canonical T)) :
    Mix.Core (initial M p) (refineGauge gs p) hd (canonical T) where
  supp := k.supp
  dom := k.dom
  ex := k.ex
  bundle := k.bundle
  colors := k.colors
  unit := k.unit
  obj_add := k.obj_add
  map_mul := k.map_mul
  linear := k.linear
  integral f u := by
    rw [initial_mult (boundOfAdm ⟨_,u⟩)]
    exact k.integral f u
  mult_congr f u h := by
    rw [initial_mult (boundOfAdm u),initial_mult (bounded_same (boundOfAdm u) h)]
    exact k.mult_congr f u h
  mult_one f := by
    rw [initial_mult (m := (1 : LitMult T.E)) (bounded_const (x := 1) (.of_forall fun _ => rfl))]
    exact k.mult_one f
  mult_mul f j u v := by
    rw [initial_mult (boundOfAdm (rules.product u v)),initial_mult (boundOfAdm u),
      initial_mult (boundOfAdm v)]
    exact k.mult_mul f j u v
  mult_zero f := by
    rw [initial_mult (m := (0 : LitMult T.E)) (bounded_const (x := 0) (.of_forall fun _ => rfl))]
    exact k.mult_zero f
  mult_add {b Q d m n} f u v := by
    have add : Adm (refineGauge gs p) d (m+n) := by
      simpa only [sub_self,zero_sub,sub_neg_eq_add] using
        rules.difference u (rules.difference (rules.difference v v) v)
    rw [initial_mult (boundOfAdm add),initial_mult (boundOfAdm u),initial_mult (boundOfAdm v)]
    exact k.mult_add f u v
  mult_natural f j u h := by
    rw [initial_mult (boundOfAdm u),initial_mult (boundOfAdm u)]
    exact k.mult_natural f j u h
  mult_tensor ap f j u v := by
    rw [initial_mult (boundOfAdm (rules.product u v)),initial_mult (boundOfAdm u),
      initial_mult (boundOfAdm v)]
    exact k.mult_tensor ap f j u v
  pen_marker := k.pen_marker
  mult_marker f e u := by
    rw [initial_mult (boundOfAdm u)]
    exact k.mult_marker f e u
  mult_baseMult f hx := by
    rw [initial_mult (bounded_base hx)]
    exact k.mult_baseMult f hx

theorem initial_joint [T.Laws] [T.Levels] (j : JointAt P (refineGauge gs p) hd M) :
    JointAt P (refineGauge gs p) hd (initial M p) := by
  obtain ⟨k,en,tr,cp,cfg,rules,center,test,_⟩ := j
  exact jointAt (initial_core k rules) ⟨en.rank,en.semi⟩ (initial_transfer tr) cp cfg
    rules center test

end
end

section
open SeedC03.Sheet (Ob Cut)
open SeedC03.HeckeWeil.AR (len)

open SpineP677.P709 (JointAt jointAt)
variable [T.Bridge] [T.Laws] [T.Levels] [Coh.Coords W]
    {p : KB → ℝ} {gs : GaugeSpec T.E} {hd : HorizontalData W T.E} {M : Mix T W a}

omit [T.Levels] in
theorem horizontal_test (ctl : Control T a gs p) (j : JointAt P gs hd M) :
    ∀ N : Mix T W a, ¬ Mix.Core N (gauge T.E) (horizontal p hd) (canonical T) := by
  obtain ⟨m,n,eq,gm,gn,diff⟩ := scalarSeparation ctl j.1 j.2.2.2.2.2.1
  intro N k
  have f := emptyFits a
  have e := k.mult_congr f ⟨_,gm⟩ eq
  rw [k.mult_marker f rfl ⟨_,gm⟩, k.mult_marker f rfl ⟨_,gn⟩,sub_zero] at e
  exact diff e

omit [T.Laws] [T.Levels] in
theorem action_test (ctl : Control T a gs p) (j : JointAt P gs hd M) :
    ¬ Mix.Action (initial (onMarkers j.1 p) p) (gauge T.E) := by
  intro act
  obtain ⟨m,n,m0,n0,eq,h,_,hm,hn⟩ := pair ctl
  have f := emptyFits a
  have e := act.mult_congr f ⟨_,(S3VerbatimGauge.gauge_good_iff ..).mpr h⟩ eq
  simp only [Mix.mult,initial,show (⊥ : Mix.Frame a).mark = ∅ from rfl,
    true_and,ite_eq_left hm,ite_eq_left hn,m0,n0,onMarkers] at e
  change M.mult ⊥ 0 0 0 = M.mult ⊥ 0 0 1 at e
  rw [j.1.mult_zero f,j.1.mult_one f.ok,sub_zero,j.1.unit] at e
  have k := congrArg (fun f : W.G.Arr => f.ker) e
  rw [Ob.ker_zero,Ob.ker_id] at k
  have r : (W.η.ob 1).rk = 0 := by
    change len (W.η.ob 1).full = 0
    rw [k,Cut.len_bot]
  have unit : W.η.ob 1 = 1 := by
    simpa only [(W.place none).zero] using ((W.place none).isLine 0).eta
  rw [unit,Ob.rk_one] at r
  exact one_ne_zero r
end

end Costs
section
open Filter
open SeedEcTower (KB Curve)
open MegaC14C15
open MegaC14C15.Sheet (arrBack)
open MegaC14C15.Endpoint (z)
open MegaC14C15.LitMult (Coord RationalLabel Adm ImgLE)
open SpineP677.P709 (JointAt)

/-- Any two normalizations of the same label differ by a nonzero
    scalar before baking. This is an identity of full sections. -/
theorem formRatio {E : Curve} (g h : GaugeSpec E) (d : Coord) (i : ℕ) (x : Option KB) :
    d.form E g i x = (d.factor E g x / d.factor E h x) • d.form E h i x := by
  have a : (h.normScale .E : KB) ≠ 0 := Nat.cast_ne_zero.mpr (h.normScale_pos _).ne'
  have b : (h.denom x : KB) ≠ 0 := Nat.cast_ne_zero.mpr (h.denom_pos _).ne'
  have c : d.factor E h x ≠ 0 := mul_ne_zero (pow_ne_zero _ a) b
  rw [Coord.form,Coord.form,Coord.un,Coord.un,← map_smul,smul_smul,div_mul_cancel₀ _ c]

theorem testImage {E : Curve} (g h : GaugeSpec E) (d : Coord) (i : ℕ) (x : Option KB)
    (A : HMat ℕ) (r : ℚ) :
    ImgLE A (d.width i r) (d.ell E g i x r) (fun _ : Unit => d.width i r)
      (fun _ => d.ell E h i x r) := by
  apply Eventually.of_forall
  intro D f hf
  let q := d.factor E g x / d.factor E h x
  refine ⟨fun _ => (q ^ LitMult.k r D) • f,fun _ =>
    (Ec.dLine E D (A - d.width i r)).sects.smul_of_tower_mem _ hf,?_⟩
  simp only [Coord.ell,LitMult.bake,formRatio g h d i x,smul_pow,smul_mul_assoc,
    mul_smul_comm,Finset.univ_unique,Finset.sum_singleton,q]

variable [T.Bridge] [Coh.Coords W] {gs : GaugeSpec T.E}
    {hd : HorizontalData W T.E} {M : Mix T W a}

/-- The original transfer, restricted to a single test, suffices.
    Only admissibility of the specified representative is needed. -/
theorem testKer (j : JointAt P gs hd M) (i : Fin a) (c : ℚ) (m : ℕ) (hm : 10 < m)
    (d : Coord) (x : Option KB) (hx : RationalLabel x)
    (ad : Adm gs (d.width (z i) 2) (d.ell T.E (gauge T.E) (z i) x 2)) :
    (M.test (gauge T.E) (post 0 i) ((m : ℚ) • (post 0 i).ray c) d x 2).ker ≤
    (M.test gs (post 0 i) ((m : ℚ) • (post 0 i).ray c) d x 2).ker := by
  let b := (post 0 i).fr
  let A := (m : ℚ) • (post 0 i).ray c
  let D := d.width (z i) 2
  let f (g : GaugeSpec T.E) := M.mult b A D (d.ell T.E g (z i) x 2)
  have fit := TicketProof.axisFits i c m hm d
  have step := testImage gs (gauge T.E) d (z i) x (hmatOnSet (b.mark : Set ℕ) A) 2
  have tests : TestAdmissible a gs := j.2.2.2.2.2.2.2.1
  have le : (f gs).im ≤ (f (gauge T.E)).im := by
    have inc := j.2.2.1.im_le fit (tests i d x hx) (fun _ : Unit => fit) (fun _ => ad) step
    exact inc.trans (Finset.sup_le fun _ _ => le_rfl)
  have laws := WavebC14BackRules.mirror_laws W.G
  have e (g : GaugeSpec T.E) :
      MegaC14C15.Sheet.obPerp (W.η.ob (M.obj b A)) (f g).im = (arrBack (f g)).ker := by
    have tgt : (f g).tgt = W.η.ob (M.obj b A) := (M.act_typed _ _ _ _).tgt
    rw [← tgt]
    exact laws.toLaws.perp_im (f g)
  simp only [Mix.test,Mix.short,marker]
  change (arrBack (f (gauge T.E))).ker ≤ (arrBack (f gs)).ker
  rw [← e,← e]
  exact laws.perp_anti _ le

end
section
open Filter
open SeedEcTower (KB)
open MegaC14C15
open MegaC14C15.Sheet (Back)
open MegaC14C15.Endpoint (z)
open MegaC14C15.LitMult (Coord RationalLabel Adm)
open SeedC03.HeckeWeil.AR (len)
open SpineP677.P709 (JointAt)

/-- At a single common positive scale, request admissibility in the
    calibration only for the two full-section tests at each chosen label.
    The windows, costs and kernels are on the encoded rows. -/
def labelled (gs : GaugeSpec T.E) (M : Mix T W a) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ i : Fin a, ∃ c : ℚ, 200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧
    ∃ x : Coord → Option KB, (∀ d, RationalLabel (x d)) ∧
      (∀ d : Coord, Adm gs (d.width (z i) 2) (d.ell T.E (gauge T.E) (z i) (x d) 2)) ∧
      ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, k ≤ m ∧ m ≤ 2*k ∧
        let p := MixV5.startPost i
        let A := (m : ℚ) • p.ray c
        ∃ U : (Back W.G).Cut, Coh.Regular W ((MixV5.pull M).obj p.fr A) U ∧ U ≠ ⊥ ∧
          Coh.cost W ((MixV5.pull M).obj p.fr A) U ≤ R * m * len U ∧
          ∀ d, U ≤ ((MixV5.pull M).test p A d (x d) 2).ker

variable {gs : GaugeSpec T.E} {M : Mix T W a}

theorem labelled.canonical (h : labelled gs M) : Endpoint.W32.Supported (gauge T.E) M := by
  obtain ⟨R,pos,all⟩ := h
  refine (onEncodedRows M).mpr ⟨R,pos,fun i => ?_⟩
  obtain ⟨c,big,x,rat,_,cuts⟩ := all i
  exact ⟨c,big,x,rat,cuts⟩

variable [T.Bridge] [Coh.Coords W] {hd : HorizontalData W T.E}

theorem labelled_iff (j : JointAt P (gauge T.E) hd M) :
    labelled (gauge T.E) M ↔ Endpoint.W32.Supported (gauge T.E) M := by
  refine ⟨labelled.canonical,fun s => ?_⟩
  obtain ⟨R,pos,all⟩ := (onEncodedRows M).mp s
  refine ⟨R,pos,fun i => ?_⟩
  obtain ⟨c,big,x,rat,cuts⟩ := all i
  have tests : TestAdmissible a (gauge T.E) := j.2.2.2.2.2.2.2.1
  exact ⟨c,big,x,rat,fun d => tests i d _ (rat d),cuts⟩

theorem calibratedSupport (j : JointAt P gs hd M) (h : labelled gs M) :
    Endpoint.W32.Supported gs M := by
  simp only [labelled,MixV5.start,MixV5.obj_eq,MixV5.test_ray] at h
  obtain ⟨R,pos,all⟩ := h
  refine ⟨R,pos,fun i => ?_⟩
  obtain ⟨c,big,x,rat,ad,cuts⟩ := all i
  refine ⟨c,big,x,rat,?_⟩
  filter_upwards [cuts,eventually_gt_atTop 10] with k cut large
  obtain ⟨m,lo,hi,U,reg,ne,cost,ker⟩ := cut
  exact ⟨m,lo,hi,U,reg,ne,cost,fun d =>
    (ker d).trans (testKer j i c m (large.trans_le lo) d (x d) (rat d) (ad d))⟩

theorem pointsAtLabels [T.Laws] [T.Levels] (j : JointAt P gs hd M) (s : labelled gs M) :
    ∃ Q : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • Q i) = 0 → v = 0 :=
  DirectC13C15.pointsAtRows j (calibratedSupport j s)

end
section
open MegaC14C15
open SeedEcTower (KB)
open MegaC14C15.LitMult (Coord Adm)
open MegaC14C15.Endpoint (z)
open Costs
open SpineP677.P709 (JointAt)
variable [T.Bridge] [Coh.Coords W] {gs : GaugeSpec T.E}
    {hd : HorizontalData W T.E} {M : Mix T W a} {p : KB → ℝ}

/-- The change of representative can preserve all the data used by
    the positive row argument, even its specified test admissions. -/
theorem keepLabels (j : JointAt P gs hd M) (ctl : Control T a gs p) :
    labelled gs M ↔ labelled (refineGauge gs p) (initial (onMarkers j.1 p) p) := by
  have eq (i : Fin a) (d : Coord) (x : Option KB) :
      Adm (refineGauge gs p) (d.width (z i) 2) (d.ell T.E (gauge T.E) (z i) x 2) ↔
      Adm gs (d.width (z i) 2) (d.ell T.E (gauge T.E) (z i) x 2) :=
    ⟨restrictAdm,fun h => liftAdm h (ctl.full i d x)⟩
  have act (i : Fin a) (A : HMat ℕ) (d : Coord) (x : Option KB) :
      (initial (onMarkers j.1 p) p).test (gauge T.E) (post 0 i) A d x 2 =
       M.test (gauge T.E) (post 0 i) A d x 2 := by
    have ne : (post 0 i).fr.mark ≠ ∅ := Finset.singleton_ne_empty _
    simp only [Mix.test,Mix.short,Mix.mult,initial,onMarkers,ne,false_and,ite_false]
  have obj (b : Mix.Frame a) : (initial (onMarkers j.1 p) p).obj b = M.obj b := rfl
  simp only [labelled,MixV5.start,MixV5.obj_eq,MixV5.test_ray,eq,act,obj]

end
section
open MegaC14C15
open SpineP677.P709 (JointAt)
open Costs
variable [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    {gs : GaugeSpec T.E} {hd : HorizontalData W T.E} {M : Mix T W a}

/-- On precisely the same tower, prime set, and coefficient system,
    keep every section map and every marked action. The output still
    satisfies the whole calibration contract, including encoded copies.
    Neither retaining this action nor retaining these horizontal maps
    works for the prescribed gauge. -/
theorem alternative (j : JointAt P gs hd M) :
    ∃ (g : GaugeSpec T.E) (h : HorizontalData W T.E) (N : Mix T W a),
      JointAt P g h N ∧ MixV5.Copies (MixV5.pull N) ∧
      (∀ b A B x, x ∈ T.H (B-A) → (N.pen b).map A B x = (M.pen b).map A B x) ∧
      (∀ b : Mix.Frame a, b.mark ≠ ∅ → N.act b = M.act b) ∧
      (labelled gs M ↔ labelled g N) ∧
      ¬ costAt g a ∧ ¬ Mix.Action N (gauge T.E) ∧
      (∀ X : Mix T W a, ¬ Mix.Core X (gauge T.E) h (canonical T)) ∧
      ¬ finishAt P g h N ∧ ¬ (cutChecks g N P ∨ spectrumAt T P a h) := by
  obtain ⟨p,ctl⟩ := control T a gs
  have out := initial_joint (adapted j.1 p ctl j)
  have nc := differentPrice ctl
  have no := horizontal_test ctl j
  have ns : ¬ spectrumAt T P a (horizontal p hd) := by
    intro s
    obtain ⟨_,N,_,k,_⟩ := spectrumRows out s
    exact no N k.1
  refine ⟨_,_,_,out,MixV5.pull_copies _ out.2.2.2.1,?_,?_,keepLabels j ctl,nc,
    action_test ctl j,no,?_,?_⟩
  · exact fun _ _ _ _ hx => penAt_map j.1 p hx
  · intro b e
    funext A B m
    simp only [initial,onMarkers,e,false_and,ite_false]
  · exact fun hyp => hyp.elim (fun d => nc (checksOfReprice out d.1 d.2).1) ns
  · exact fun hyp => hyp.elim (fun cuts => nc cuts.1) ns

omit [Coh.Coords W] in
theorem noUniform (e : encoded T P a) : ¬ LocalStep ∧ ¬ SpectrumStep := by
  obtain ⟨D,dc,dt,ds,dr,_,_,_,j,_⟩ := e
  obtain ⟨g,h,N,k,cp,_,_,_,_,_,_,bad,other⟩ := alternative j
  exact ⟨fun u => bad (u T D P a g h N k cp),
    fun u => other (.inr (u T D P a g h N k cp))⟩

omit [Coh.Coords W] in
theorem atInput (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (ha : 0 < a)
    (ord : BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ Ps, encoded T Ps a ∧ ¬ LocalStep ∧ ¬ SpectrumStep := by
  obtain ⟨Ps,e⟩ := encodedOfTasks front rooms calibration trace ha ord
  exact ⟨Ps,e,noUniform e⟩

end
section
open MegaC14C15
open SpineP677.P709 (JointAt ForRooms)

/-- This strengthens the conclusion delivered in every actual room,
    without adding any parameters to the room. -/
def incompatible (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D Ps) (g : GaugeSpec T.E) (h : HorizontalData D T.E) (N : Mix T D a),
    JointAt Ps g h N ∧ MixV5.Copies (MixV5.pull N) ∧
      ¬ costAt g a ∧ ¬ Mix.Action N (gauge T.E) ∧
      (∀ X : Mix T D a, ¬ Mix.Core X (gauge T.E) h (canonical T)) ∧
      ¬ finishAt Ps g h N ∧ ¬ (cutChecks g N Ps ∨ spectrumAt T Ps a h)

theorem calibration_iff_incompatible : CalibrationTask ↔ ForRooms incompatible := by
  rw [P709.calibration_iff_joint]
  constructor
  · intro cal ev up U laws levels bridge k hk D dc dense trim monster tor scale Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
    obtain ⟨Z,zc,zt,zs,zr,_,_,_,j⟩ := @cal ev up U laws levels bridge k hk D dc dense trim
      monster tor scale Ps reg Y K book sep input G R F full haar trc ready unit fixed tapes r same good
    obtain ⟨g,h,N,out,cp,_,_,_,bad⟩ := alternative j
    exact ⟨Z,zc,zt,zs,zr,g,h,N,out,cp,bad⟩
  intro cal ev up U laws levels bridge k hk D dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  obtain ⟨Z,zc,zt,zs,zr,g,h,N,j,_⟩ := @cal ev up U laws levels bridge k hk D dc dense trim
    monster tor scale Ps reg Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  exact ⟨Z,zc,zt,zs,zr,g,h,N,j⟩

theorem incompatibleAtOrder (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask)
    [T.Laws] [T.Levels] [T.Bridge] (ha : 0 < a)
    (ord : BridgeLowerMega.HasOrder T.E.a T.E.b a) :
    ∃ Ps, incompatible T Ps a := by
  apply useTasks front rooms calibration trace (goal := incompatible) _ ha ord
  intro ev up U laws levels bridge k hk D dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good result
  obtain ⟨Z,zc,zt,zs,zr,_,_,_,j,_⟩ := result
  obtain ⟨g,h,N,out,cp,_,_,_,bad⟩ := alternative j
  exact ⟨Z,zc,zt,zs,zr,g,h,N,out,cp,bad⟩

end
section
open MegaC14C15
open SpineP677.P709 (JointAt ForRooms)

/-- Select one output in the actual room. The canonical tests can be
    checked on this system without repricing its entire arithmetic. -/
def chosen (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D Ps) (g : GaugeSpec T.E) (h : HorizontalData D T.E) (N : Mix T D a),
    JointAt Ps g h N ∧ MixV5.Copies (MixV5.pull N) ∧ labelled g N

def RowStep : Prop := ForRooms (afterEncoding chosen)

theorem rankOfChosen (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (work : RowStep) :
    RankLowerIndependentRationalProp ∧ RankLowerRationalProp := by
  suffices independent : RankLowerIndependentRationalProp from
    ⟨independent,lowerOfIndependent independent⟩
  apply independentOfSeed
  intro A B h k hk ord
  obtain ⟨U,eq,laws,levels,⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower ⟨A,B,h⟩
  have hU : BridgeLowerMega.HasOrder U.E.a U.E.b k := by rw [eq]; exact ord
  obtain ⟨Ps,D,dc,dt,ds,dr,g,hd,N,j,_,s⟩ :=
    useTasks front rooms calibration trace (goal := chosen) work hk hU
  have fam := pointsAtLabels j s
  rw [eq] at fam
  exact fam

/-- The stronger selection delivers the joint witness on the exact
    gauge. Its direct branch needs just one scale, and the spectrum
    branch is free to choose the horizontal maps in this room. -/
def aligned (T : Tower) [T.Bridge] (Ps : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D Ps) (g : GaugeSpec T.E) (h : HorizontalData D T.E) (N : Mix T D a),
    JointAt Ps g h N ∧ MixV5.Copies (MixV5.pull N) ∧
    ((reprice g N ∧ ∃ R : ℝ, 0 < R ∧ ∀ i : Fin a, ∃ c : ℚ,
      200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧
        (MixV5.pull N).SupportedAt (MixV5.startPost i) R c) ∨ spectrumAt T Ps a h)

def AlignedStep : Prop := ForRooms (afterEncoding aligned)

theorem alignedRows [T.Bridge] [T.Laws] [T.Levels] (out : aligned T P a) :
    ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
      (_ : Coh.RRegular D P) (h : HorizontalData D T.E) (N : Mix T D a),
      JointAt P (gauge T.E) h N ∧ MixV5.Copies (MixV5.pull N) ∧
        Endpoint.W32.Supported (gauge T.E) N := by
  obtain ⟨D,dc,dt,ds,dr,g,h,N,j,cp,work⟩ := out
  rcases work with ⟨price,s⟩ | spec
  · exact ⟨D,dc,dt,ds,dr,h,N,atGauge j price,cp,(onEncodedRows N).mpr s⟩
  obtain ⟨_,X,_,k,_,cx,_,_,supp⟩ := spectrumRows j spec
  exact ⟨D,dc,dt,ds,dr,h,X,k,cx,supp⟩

theorem AlignedStep.toRows (work : AlignedStep) : RowStep := by
  intro ev up U laws levels bridge k hk D dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good result
  have out := @work ev up U laws levels bridge k hk D dc dense trim monster tor scale Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good result
  obtain ⟨Z,zc,zt,zs,zr,h,N,j,cp,s⟩ := alignedRows out
  exact ⟨Z,zc,zt,zs,zr,gauge U.E,h,N,j,cp,(labelled_iff j).mpr s⟩

theorem rankOfAligned (front : FrontTask) (rooms : RoomTask)
    (calibration : CalibrationTask) (trace : TraceTask) (work : AlignedStep) :
    RankLowerIndependentRationalProp ∧ RankLowerRationalProp := by
  suffices independent : RankLowerIndependentRationalProp from
    ⟨independent,lowerOfIndependent independent⟩
  apply S3VerbatimGauge.rankOfRows
  intro U laws levels bridge k hk ord
  obtain ⟨Ps,out⟩ := useTasks front rooms calibration trace (goal := aligned) work hk ord
  obtain ⟨Z,zc,_,_,_,h,N,j,_,s⟩ := alignedRows out
  exact ⟨Ps,Z,zc,h,N,j,s⟩

end

end Conjectures.Bsd.S3MixV5Bridge
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM,
   and the local proofs S3_12B_Front, S3_12D_10 and S3V5C07ProdAct. -/

/- SPDX-License-Identifier: Apache-2.0
   From Conjectures.Bsd.ClosureStDensityAndShape, adapted from openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM/ST/Shape.
   Use the optimizer and energy implementations of the window, the
   group topology and inversion that are already in the fixed spine.
   Only the real parts, moment and shape arguments are needed here. -/

noncomputable section
open MeasureTheory
namespace Conjectures.Bsd.SeedC07

private lemma shape_integral_kappa {G : QGroup} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Z G → E} (hf : Integrable f (kappa G)) :
    ∫ z, f z ∂kappa G = ∫ t, ∫ g, f ⟨t,g⟩ ∂G.haar :=
  (Z.equivProd.symm.toHomeomorph.measurableEmbedding.integral_map f).trans
    (integral_prod _ ((kappa_fromProd G).integrable_comp_of_integrable hf))

end Conjectures.Bsd.SeedC07
end

noncomputable section
open scoped Quaternion

namespace Conjectures.Bsd.SeedC07

open scoped RealInnerProductSpace

def qb : OrthonormalBasis (Fin 4) ℝ ℍ :=
  .ofRepr Quaternion.linearIsometryEquivTuple


lemma re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [mul_comm]

lemma real_inner_quat_def' (p q : ℍ) : ⟪p, q⟫ = (star p * q).re :=
  (real_inner_comm q p).trans (re_mul_comm q (star p))

lemma qRe_inner (p : ℍ) : ⟪p, (1 : ℍ)⟫ = p.re := by simp [Quaternion.inner_def]

lemma qRe_le (p : ℍ) : |p.re| ≤ ‖p‖ := by
  simpa [qRe_inner] using abs_real_inner_le_norm p 1


end Conjectures.Bsd.SeedC07
end
noncomputable section
open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace Conjectures.Bsd.SeedC07.QGroup

variable {G : QGroup}

lemma re_le_one (g : G) : (g : ℍ).re ≤ 1 :=
  le_trans (le_abs_self _) (by simpa using qRe_le (g : ℍ))

lemma re_lt_one (g : G) (h : g ≠ 1) : (g : ℍ).re < 1 := by
  have hp : 0 < ‖(g : ℍ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (Subtype.ext e))
  have hp' := sq_pos_of_pos hp
  rw [norm_sub_sq_real, qRe_inner, norm_coe, norm_one] at hp'
  linarith

lemma re_mul_pair (x : ℍ) (g : G) :
    (x * (g : ℍ)).re + (x * (g : ℍ)⁻¹).re = 2 * (g : ℍ).re * x.re := by
  rw [inv_coe_eq_star]
  simp
  ring

/-- In an infinite phase group one can move continuously *in real part* towards zero.
No Lie group structure theory is needed. -/
lemma exists_re_mul [Infinite G] (x : ℍ) {a : ℝ} (ha : 0 ≤ a) (hx : a ≤ x.re) :
    ∃ g : G, (x * (g : ℍ)).re = a := by
  let f (g : G) := (x * (g : ℍ)).re
  have hf : Continuous f := Quaternion.continuous_re.comp (continuous_const.mul continuous_subtype_val)
  obtain ⟨g, hg, hmin⟩ := (isClosed_le continuous_const hf).isCompact.exists_isMinOn
    (show {g | a ≤ f g}.Nonempty from ⟨1, by simpa [f]⟩) hf.continuousOn
  refine ⟨g, ?_⟩
  by_contra h
  have hlt : a < f g := lt_of_le_of_ne hg (Ne.symm h)
  let U := {k | a < f (g * k) ∧ a < f (g * k⁻¹)}
  have ho : IsOpen U := by
    rw [show U = _ from ofPred_and]
    apply IsOpen.inter <;> exact isOpen_lt continuous_const (by fun_prop)
  have eq : U = {1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (by simp [U, hlt]))
    rintro k ⟨h₁,h₂⟩
    by_contra hk
    have p : f (g*k) + f (g*k⁻¹) = 2 * (k : ℍ).re * f g := by
      simpa only [mul_assoc] using! re_mul_pair (x * (g : ℍ)) k
    have H₁ : f g ≤ f (g*k) := hmin h₁.le
    have H₂ : f g ≤ f (g*k⁻¹) := hmin h₂.le
    linarith [mul_lt_mul_of_pos_right (re_lt_one k hk) (lt_of_le_of_lt ha hlt)]
  have : DiscreteTopology G := discreteTopology_iff_isOpen_singleton_one.mpr (eq ▸ ho)
  exact (not_finite_iff_infinite.mpr ‹Infinite G›) finite_of_compact_of_discrete

lemma exists_re [Infinite G] {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ g : G, (g : ℍ).re = a := by
  simpa using exists_re_mul (G := G) 1 ha ha'

lemma sq_of_re_zero (g : G) (h : (g : ℍ).re = 0) : (g : ℍ)^2 = -1 := by
  have e := Quaternion.star_mul_self (g : ℍ)
  rw [Quaternion.star_eq_neg.mpr h, neg_mul, ← pow_two, normSq_coe,
    Quaternion.coe_one, neg_eq_iff_eq_neg] at e
  exact e

lemma neg_one_mem_of_infinite (G : QGroup) [Infinite G] : (-1 : ℍ) ∈ G := by
  obtain ⟨g, hg⟩ := exists_re (G := G) le_rfl zero_le_one
  rw [← sq_of_re_zero g hg]
  exact pow_mem g.property _

end Conjectures.Bsd.SeedC07.QGroup
end


/-
Adapted from OpenAI math, licensed under Apache 2.0.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/ST/Shape/Moment.lean
-/
/-!
# Minimal second moment gives fullness
-/

noncomputable section

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace Conjectures.Bsd.SeedC07.QGroup

open scoped RealInnerProductSpace

variable (G : QGroup)

/-- Second moment of the real part. -/
def moment : ℝ := ∫ g : G, (g : ℍ).re ^ 2 ∂G.haar

private lemma Mint (x : ℍ) :
    Integrable (fun g : G => ⟪(g : ℍ), x⟫ • (g : ℍ)) G.haar :=
  Continuous.integrable_of_hasCompactSupport
    ((show Continuous (fun g : G => ⟪(g : ℍ), x⟫) from
       continuous_subtype_val.inner continuous_const).smul continuous_subtype_val)
    (.of_compactSpace _)

private def M : ℍ →ₗ[ℝ] ℍ where
  toFun x := ∫ g : G, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂G.haar
  map_add' x y := by
    simp only [inner_add_right, add_smul, integral_add (Mint G x) (Mint G y)]
  map_smul' c x := by simp only [real_inner_smul_right, mul_smul, integral_smul, RingHom.id_apply]

private lemma inner_M (y x : ℍ) :
    ⟪y, M G x⟫ = ∫ g : G, ⟪x, (g : ℍ)⟫ * ⟪y, (g : ℍ)⟫ ∂G.haar := by
  refine ((innerSL ℝ y).integral_comp_comm (Mint G x)).symm.trans ?_
  congr 1 with g
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm x]

private lemma diag_M (x : G) :
    ⟪M G x, (x : ℍ)⟫ = moment G := by
  rw [real_inner_comm, inner_M, moment]
  symm
  rw [← integral_mul_left_eq_self _ x⁻¹]
  congr 1 with g

  rw [real_inner_quat_def', ← inv_coe_eq_star, pow_two]
  rfl

private lemma hs_M (T : ℍ →ₗ[ℝ] ℍ) :
    ∑ i, ⟪T (qb i), M G (qb i)⟫ = ∫ g : G, ⟪T g, (g : ℍ)⟫ ∂G.haar := by
  simp only [inner_M]
  rw [← integral_finsetSum]
  · congr 1 with g
    have h : ∑ i, ⟪qb i, (g : ℍ)⟫ • T (qb i) = T g := by
      simpa using congrArg T (qb.sum_repr' (g : ℍ))
    rw [← h, sum_inner]
    simp only [real_inner_smul_left]
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_const.inner continuous_subtype_val).mul (continuous_const.inner continuous_subtype_val))
      (.of_compactSpace _)

private lemma hs_trace :
    ∑ i, ⟪qb i, M G (qb i)⟫ = 1 := by
  simpa [real_inner_self_eq_norm_sq] using hs_M G LinearMap.id

private lemma hs_norm :
    ∑ i, ‖M G (qb i)‖ ^ 2 = moment G := by
  simpa [real_inner_self_eq_norm_sq, diag_M] using hs_M G (M G)

private lemma frob_diff :
    ∑ i, ‖(4⁻¹ : ℝ) • qb i - M G (qb i)‖ ^ 2 = moment G - 1/4 := by
  simp only [norm_sub_sq_real, norm_smul, qb.orthonormal.1, mul_one, real_inner_smul_left,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_norm, hs_trace]
  norm_num
  ring

lemma le_moment : 1/4 ≤ moment G := by
  rw [← sub_nonneg, ← frob_diff]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma covariance (h : moment G ≤ 1/4) (x : ℍ) :
    M G x = (4⁻¹ : ℝ) • x := by
  have e : M G = (4⁻¹ : ℝ) • LinearMap.id := by
    apply qb.toBasis.ext
    intro i
    change M G (qb i) = (4⁻¹ : ℝ) • qb i
    have hz := frob_diff G
    rw [le_antisymm h (le_moment G), sub_self] at hz
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i
      (Finset.mem_univ _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm
  rw [e]
  rfl

private def SumRep (x : ℍ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ g : Fin n → G, ∑ i, (g i : ℍ) = x

variable {G}

private lemma sum_unit (x : G) : SumRep G x :=
  ⟨1, by decide, fun _ => x, by simp⟩

private lemma SumRep.add {x y : ℍ} (hx : SumRep G x) (hy : SumRep G y) :
    SumRep G (x + y) := by
  obtain ⟨n,hn,f,rfl⟩ := hx
  obtain ⟨m,hm,g,rfl⟩ := hy
  exact ⟨n+m, by omega, Fin.append f g, by simp [Fin.sum_univ_add]⟩

private lemma SumRep.left {x : ℍ} (hx : SumRep G x) (g : G) :
    SumRep G ((g : ℍ) * x) := by
  obtain ⟨n,hn,f,rfl⟩ := hx
  exact ⟨n, hn, fun i => g * f i, by simp [Finset.mul_sum]⟩

variable [Infinite G]

private lemma SumRep.neg {x : ℍ} (hx : SumRep G x) : SumRep G (-x) := by
  simpa using hx.left ⟨_, G.neg_one_mem_of_infinite⟩

private lemma sum_zero : SumRep G 0 := by
  have h := sum_unit (1 : G)
  simpa using h.add h.neg

private lemma SumRep.zsmul {x : ℍ} (hx : SumRep G x) (n : ℤ) : SumRep G (n • x) := by
  induction n using Int.induction_on with
  | zero => simpa using (sum_zero (G := G))
  | succ n ih => simpa [add_smul] using ih.add hx
  | pred n ih => simpa [sub_smul, sub_eq_add_neg, add_smul] using ih.add hx.neg

private lemma SumRep.scale {x : ℍ} (hx : SumRep G x) (a : ℝ) :
    SumRep G (a • x) := by
  obtain ⟨g,hg⟩ := exists_re (G := G) (a := Int.fract a / 2)
    (by linarith [Int.fract_nonneg a]) (by linarith [Int.fract_lt_one a])
  have hs := (hx.left g).add (hx.left g⁻¹)
  have e : 2 * (g : ℍ).re = Int.fract a := by rw [hg]; ring
  rw [← add_mul, coe_inv, inv_coe_eq_star, Quaternion.self_add_star,
    show (2 : ℍ) = ((2 : ℝ) : ℍ) from (map_ofNat (algebraMap ℝ ℍ) 2).symm,
    ← Quaternion.coe_mul, e, Quaternion.coe_mul_eq_smul] at hs
  rw [← Int.floor_add_fract a, add_smul, Int.cast_smul_eq_zsmul]
  exact (hx.zsmul _).add hs

private def sums (G : QGroup) [Infinite G] : Submodule ℝ ℍ := {
  carrier := {x | SumRep G x}
  zero_mem' := sum_zero, add_mem' := SumRep.add
  smul_mem' a _ hx := SumRep.scale hx a }

lemma full_of_moment (h : moment G ≤ 1/4) : G.Full where
  neg_one_mem := G.neg_one_mem_of_infinite
  integral_coe := by
    have e := integral_mul_left_eq_self (μ := G.haar) (fun g : G => (g : ℍ))
      ⟨_, G.neg_one_mem_of_infinite⟩
    simp [integral_neg] at e
    exact neg_eq_self.mp e
  cov := covariance G h
  sum y := by
    change y ∈ sums G
    suffices sums G = ⊤ by rw [this]; trivial
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro x hx
    have p (g : G) : ⟪(g : ℍ), x⟫ = 0 := hx _ (sum_unit g)
    have e : M G x = 0 := by simp [M, p]
    rw [covariance G h, smul_eq_zero] at e
    exact e.resolve_left (by norm_num)

end Conjectures.Bsd.SeedC07.QGroup
end
noncomputable section
open Filter Set Topology MeasureTheory
open scoped Quaternion
namespace Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.SeedC07

namespace Shape

variable {G : QGroup} {B : EvalBase} {R : Rotation B G} {a : Nat.Primes → ℤ}

private lemma phase_ne_one (tr : R.Trace a) (p : B.good) (ω : B.Ω p) :
    R.h p ω ≠ 1 := by
  intro e
  have he := tr p ω
  rw [e] at he
  simp only [OneMemClass.coe_one, Quaternion.re_one, mul_one] at he
  apply p.val.property.irrational_sqrt
  exact ⟨(a p : ℚ)/2, by push_cast; linarith⟩

private lemma infinite (haar : R.Haar) (tr : R.Trace a) : Infinite G := by
  rw [← not_finite_iff_infinite]
  intro h
  let U := (Z.g ⁻¹' ({1} : Set G)) ∩ Metric.ball 1 1
  have hop : IsOpen U := ((isOpen_discrete _).preimage Z.continuous_g).inter Metric.isOpen_ball
  obtain ⟨f,hzero,hone,hbound⟩ := exists_continuous_zero_one_of_isClosed hop.isClosed_compl
    (isClosed_singleton (x := (1 : Z G))) (by simp [U])
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (1 : Z G) 1)
    intro z hz
    have : z ∈ U := by_contra fun hn => hz (hzero hn)
    exact Metric.ball_subset_closedBall this.2
  let _ : (kappa G).IsOpenPosMeasure :=
    Z.equivProd.symm.continuous.isOpenPosMeasure_map Z.equivProd.symm.surjective
  have hpos : 0 < ∫ z, f z ∂(kappa G) :=
    integral_pos_of_integrable_nonneg_ne_zero f.continuous
      (f.continuous.integrable_of_hasCompactSupport hc)
      (fun z => (hbound z).1)
      (by rw [show f 1 = 1 from hone rfl]; norm_num)
  obtain ⟨n,hn⟩ := ((haar _ f.continuous hc).eventually (lt_mem_nhds hpos)).exists
  have e (p : B.good) (ω) : f (R.θ n ⟨p,ω⟩) = 0 :=
    hzero (fun h => phase_ne_one tr p ω h.1)
  exact hn.ne (by rw [R.integral_window (f.continuous.integrable_of_hasCompactSupport hc)]; simp [e])

private lemma taper {a : ℝ} (ha : a < 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, f t ≤ 1) ∧ (∀ t, t ∉ Ioo 0 1 → f t = 0) ∧
      a < ∫ t, f t := by
  let δ := (1-a)/3
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨f,hzero,hone,hbound⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isClosed_compl
    (isClosed_Icc (a := δ) (b := 1-δ))
    (Set.disjoint_left.mpr fun _ h ht => h ⟨lt_of_lt_of_le hδ ht.1, by linarith [ht.2]⟩)
  have hc : HasCompactSupport f :=
    .of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 1)) fun t ht =>
      Ioo_subset_Icc_self (by_contra fun hn => ht (hzero hn))
  refine ⟨f, f.continuous, fun t => (hbound t).2, fun _ h => hzero h, ?_⟩
  apply lt_of_lt_of_le _ (setIntegral_le_integral (s := Icc δ (1-δ))
    (f.continuous.integrable_of_hasCompactSupport hc) (.of_forall fun t => (hbound t).1))
  rw [setIntegral_congr_fun measurableSet_Icc hone]
  simp only [Pi.one_apply, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one]
  exact lt_of_lt_of_le (by unfold δ; linarith) (le_max_left _ _)

private def test (f : ℝ → ℝ) (z : Z G) : ℝ := f z.t * 4 * (z.g : ℍ).re ^ 2

private lemma at_prime (tr : R.Trace a) (p : B.good) (n : ℝ) (f : ℝ → ℝ) :
    pWeight p * (∫ ω, test f (R.θ n ⟨p,ω⟩) ∂(B.μ p)) =
    f (logPrime p - n) * (logPrime p * ((a p : ℝ) / p.val.val) ^ 2) := by
  have hpos : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
  rw [← integral_const_mul]
  have e (ω : B.Ω p) :
      pWeight p * test f (R.θ n ⟨p,ω⟩) =
      f (logPrime p - n) * (logPrime p * ((a p : ℝ) / p.val.val) ^ 2) := by
    rw [← tr p ω]
    simp only [pWeight, test, Rotation.θ_t, Rotation.θ_g, div_pow, mul_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  simp_rw [e]
  simp

private lemma window_le (tr : R.Trace a) (n : ℝ)
    {f : ℝ → ℝ} (hb : ∀ t, f t ≤ 1) (hz : ∀ t, t ∉ Ioo 0 1 → f t = 0)
    (hi : Integrable (test f) (R.window n)) :
    ∃ s : Finset Nat.Primes, (∀ p ∈ s, logPrime p ∈ Ioo n (n+1)) ∧
      (∫ z, test f z ∂(R.window n)) ≤ ∑ p ∈ s, logPrime p * ((a p : ℝ)/p.val)^2 := by
  classical
  let s := (B.bandPrimes n 0 1).filter (fun p : B.good => logPrime p - n ∈ Ioo 0 1)
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro _ hp0
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hp0
    obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp hp).2
    change logPrime p ∈ Ioo _ _
    constructor <;> linarith
  rw [Finset.sum_map, R.integral_window hi]
  simp_rw [at_prime tr]
  rw [tsum_eq_sum (s := s)]
  · exact Finset.sum_le_sum fun p _ => mul_le_of_le_one_left
      (mul_nonneg (logPrime_pos p).le (sq_nonneg _)) (hb _)
  · intro p hp
    rw [hz, zero_mul]
    intro h
    exact hp (Finset.mem_filter.mpr ⟨(B.mem_bandPrimes).mpr (Ioo_subset_Icc_self h), h⟩)

end Shape
open Shape

theorem shape.{u} : Shape.{u} := by
  intro B G R a haar tr rankin
  have := infinite haar tr
  apply QGroup.full_of_moment
  by_contra! h
  obtain ⟨f, hf, hb, hz, ht⟩ := taper (a := 1 / (4 * G.moment))
    ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have cont : Continuous (test (G := G) f) := by
    exact ((hf.comp Z.continuous_t).mul continuous_const).mul
      ((Quaternion.continuous_re.comp (continuous_subtype_val.comp Z.continuous_g)).pow 2)
  have hc : HasCompactSupport (test (G := G) f) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (Z.isCompact_t (isCompact_Icc (a := 0) (b := 1)))
    intro z h
    apply Ioo_subset_Icc_self
    by_contra hn
    exact h (by simp [test, hz z.t hn])
  have hlim : 1 < ∫ z, test f z ∂(kappa G) := by
    rw [shape_integral_kappa (cont.integrable_of_hasCompactSupport hc)]
    simp only [test, integral_const_mul]
    rw [integral_mul_const, integral_mul_const, mul_assoc]
    exact (div_lt_iff₀ (by linarith : 0 < 4*G.moment)).mp ht
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hlim
  apply rankin c hc₁
  filter_upwards [((haar _ cont hc).comp tendsto_natCast_atTop_atTop).eventually
    (lt_mem_nhds hc₂)] with n hn
  obtain ⟨s,hs,hle⟩ := window_le tr n hb hz (cont.integrable_of_hasCompactSupport hc)
  exact ⟨s,hs,le_trans (le_of_lt hn) hle⟩

end Conjectures.Bsd.RadcomSt
end

noncomputable section
namespace Conjectures.Bsd.P709Front

open Conjectures.Bsd SeedC03 SeedC04 SeedC07 RadcomC06Faithful RadcomMegaC07C08

theorem full_of_trace {T : SeedEcTower.Tower} {B : EvalBase} {G : QGroup}
    {R : Rotation B G} (h : R.Haar) (tr : R.Trace (curveTr T.E)) : G.Full :=
  RadcomSt.shape R _ h tr (ClosureStRankinService.bound T.E)

end Conjectures.Bsd.P709Front

noncomputable section
namespace Conjectures.Bsd.P709Front

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular CurveGood R rf rack rpack)
open RadcomC08Spine (PhasePriceTheory)
open RadcomMegaC07C08
open SpineP677
open SpineP677.ProdActV5 (CalibrationV5)

open Filter Topology
open SeedC07 (EvalBase Z)
open ClosureC08PersistenceAux (haar_exists_germ z_continuous_g)
open scoped Quaternion

section
variable {B : EvalBase.{1}} {G : QGroup} {r : Rotation B G}

/-- Any closed condition on the phase that holds at every site holds on the whole group. -/
theorem closed_on_group (hr : r.Haar) {s : Set ℍ} (hs : IsClosed s)
    (site : ∀ p ω, (r.h p ω : ℍ) ∈ s) (g : G) : (g : ℍ) ∈ s := by
  obtain ⟨a, _, eq⟩ := haar_exists_germ hr (Ultrafilter.of_le (atTop : Filter ℝ)) ⟨0, g⟩
  have lim := ((continuous_subtype_val.comp z_continuous_g).tendsto a.z).comp a.tendsto
  have mem := hs.mem_of_tendsto lim (Eventually.of_forall fun i => site i.2.1 i.2.2)
  change (a.z.g : ℍ) ∈ s at mem
  rwa [eq] at mem

theorem generated (hr : r.Haar) (H : QGroup)
    (site : ∀ p ω, (r.h p ω : ℍ) ∈ H) : G ≤ H :=
  fun g hg => closed_on_group hr H.isClosed site ⟨g,hg⟩

end

section
open ClosureC08PersistenceAux
open MeasureTheory
variable [EvalTheory] {W V : Coh} [W.Here] [V.Here]
    {P : GoodSet} {G : QGroup} (r : Rotation (W.evalBase P) G)
    (f : W.Strong V) [f.toMap.Here]

theorem window_eq (n : ℝ) : (r.push f).window n = r.window n := by
  unfold Rotation.window
  conv_rhs => rw [← map_map_site (P := P) f.toMap, Measure.map_map
    (rot_measurable_θ r n) (map_measurable_site f.toMap)]
  rfl

theorem push_haar : (r.push f).Haar ↔ r.Haar := by
  rw [Rotation.Haar, Rotation.Haar, funext (window_eq r f)]

theorem push_trace {t : Nat.Primes → ℤ} (h : r.Trace t) :
    (r.push f).Trace t :=
  fun p ω => h p (f.toMap.eval (some p.val) ω)

theorem push_generated (h : r.Haar) (H : QGroup)
    (site : ∀ p ω, ((r.push f).h p ω : ℍ) ∈ H) : G ≤ H :=
  generated ((push_haar r f).mpr h) H site

end

section

open Conjectures.Bsd SeedC03 SeedC04 SeedC07 RadcomC06Faithful RadcomMegaC07C08
open TowerUnified

theorem diagDP (s : Finset ℕ) : hmatDP (SeedEcTower.HMat.diagId s) s := by
  refine ⟨SeedEcTower.HMat.Width.diagId _, SeedEcTower.HMat.posDefOn_diagId _, ?_⟩
  intro i j hij
  rw [SeedEcTower.HMat.mat_diagId, SeedEcTower.QMat.diagId_apply, if_neg (fun h => hij h.2)]

theorem diagRat (s : Finset ℕ) : (WallDom.rat s).Valid (SeedC03.HMat.diagId s) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    by_contra hi
    apply h
    rw [SeedC03.HMat.mat_diagId, SeedC03.QMat.diagId_apply, if_neg (fun he => hi he.1)]
  · intro i j h
    by_contra hj
    apply h
    rw [SeedC03.HMat.mat_diagId, SeedC03.QMat.diagId_apply, if_neg]
    rintro ⟨hi, rfl⟩
    exact hj hi
  · intro i j
    rw [SeedC03.HMat.mat_diagId, SeedC03.QMat.diagId_apply]
    split
    · exact one_mem SeedC04.qRat
    · exact zero_mem SeedC04.qRat

theorem diagDet (s : Finset ℕ) : hmatDetPFixed (SeedC03.HMat.diagId s) s = 1 := by
  let A := restrictForm (SeedC03.HMat.diagId s) s
  have he : HMatEquiv s A = 1 := by
    unfold A restrictForm
    rw [Equiv.apply_symm_apply, hmatEquiv_diagId, SeedEcTower.HMat.restr_diagId]
  have hp : A.PosDef := by
    intro x hx
    have hx' : QMatEquiv s Unit x ≠ 0 := by
      intro heq
      apply hx
      apply (QMatEquiv s Unit).injective
      rw [heq]
      rfl
    have h : (HMatEquiv s A).PosDef := he ▸ SeedEcTower.HMat.posDef_one
    have ht := h hx'
    change 0 < ((QMatEquiv s Unit x).adj * (HMatEquiv s A).mat * QMatEquiv s Unit x).tr at ht
    rw [hmatEquiv_mat, ← qmatEquiv_adj, ← qmatEquiv_mul, ← qmatEquiv_mul] at ht
    exact ht
  have hm : A.mat = 1 := by
    apply (QMatEquiv s s).injective
    rw [← hmatEquiv_mat, he]
    rfl
  have hi : A.mat.colMap = LinearMap.id := by
    rw [hm]
    exact LinearMap.ext fun x => SeedC03.QMat.one_mul x
  change A.detP = 1
  rw [hp.detP_eq, SeedC03.HMat.det, SeedC03.QMat.gdet, hi, LinearMap.det_id, abs_one,
    Real.sqrt_one, Real.sqrt_one]

variable [EvalTheory] {T : SeedEcTower.Tower} [T.CoreBridge]
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {G : QGroup}
    {Y : TowerUnified.Tests T (cohN W)} {K : ℝ} {R : Rotation (W.evalBase P) G}

theorem unitPhase (h : FixedAllDet Y K R) :
    ∃ F : PhaseRF W P G, F.Ready R ∧ F.fam.ρ = 1 := by
  let s : Finset ℕ := {4}
  have hs : PhaseV.Axes s := ⟨by simp [s], by simp [s]⟩
  obtain ⟨v, hv⟩ := h.primed hs
  refine ⟨v.phase (SeedEcTower.HMat.diagId s), hv.ready (diagDP s), ?_⟩
  change (rf W (v.q.X ((HMatEquiv ℕ).symm (SeedEcTower.HMat.diagId s)))).ρ = 1
  rw [← hmatEquiv_diagId, Equiv.symm_apply_apply]
  refine ((rpack W P).rho _).symm.trans ((hv.full.wall.2.2 (diagRat s)).trans ?_)
  rw [diagDet, one_mul]

end

open Conjectures.Bsd SeedC03 SeedC04 SeedC07 RadcomC06Faithful RadcomMegaC07C08

variable [EvalTheory]

open Conjectures.Bsd.ClosureStCosetService.LocalAux in
theorem finishService : RadcomSt.FinishService := by
  let : SlotTheory := slotTheory
  let : LocalTheory := localTheory
  let : KernelTheory := kernelTheory
  let : PrSlotTheory := prSlotTheory
  let : CheapService := cheapProof
  refine StFinishAssembly.finishService_of_providers ?_ ?_
    ClosureStCosetService.CosetProof.provide
  · intro W _ S G F R h w hw
    have t := valid_tapeLaws h.toValid hw
    exact ⟨t.width_pos, t.ρ_pos, t.bot, t.sup, t.lip, t.frame, t.separate⟩
  · intro W _ S G F R h U hU w hw P hP b hb hsupp ε hε
    exact CheapService.cheap h hU hw P hP b hb hsupp ε hε

end Conjectures.Bsd.P709Front
end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM,
   and the local proofs S3_12B_Front, S3_12D_10 and S3V5C07ProdAct. -/

noncomputable section
namespace Conjectures.Bsd.P709Front

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular CurveGood R rf rack rpack)
open RadcomC08Spine (PhasePriceTheory)
open RadcomMegaC07C08
open SpineP677
open SpineP677.ProdActV5 (CalibrationV5)


open SeedC03 SeedC04 SeedC07 RadcomC06Faithful TowerUnified
open scoped Quaternion

variable [EvalTheory]

theorem upgradeService : RadcomMegaC04C06.UpgradeService := by
  letI : RadcomMegaC04C06.SlotTheory := ClosureC04SlotTheory
  letI : RadcomProviders2.PhaseRF.KernelTheory := ClosureC07KernelTheory
  letI : RadcomProviders2.PhaseRF.PrSlotTheory := ClosureC07PrslotTheory
  letI : RadcomMegaC04C06.CheapService := ClosureStCheapService
  exact upgradeProof

def SeedFamily {T : SeedEcTower.Tower} [T.CoreBridge] {W : Coh} [Coords W]
    {P : GoodSet} [RRegular W P] {G : QGroup} (Y : TowerUnified.Tests T (cohN W))
    (K : ℝ) (R : Rotation (W.evalBase P) G) : Prop :=
  ∀ ⦃ys : Finset ℕ⦄, PhaseV.Axes ys → ∃ v : PhaseV T W P G,
    PhaseVValidFixed v ys 1 K ∧ v.Masks ys ∧ CalibrationV5 v Y ys 1 ∧
    ∀ ⦃A⦄, hmatDP A ys → (v.phase A).Seeded R

def SeedRotations : Prop :=
  ∀ {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : TowerUnified.Tests T (cohN W)} {K : ℝ},
    C07InputFixed P Y K →
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G),
      R.Trace (curveTr T.E) ∧
        (∀ H : QGroup, (∀ p ω, (R.h p ω : Quaternion ℝ) ∈ H) → G ≤ H) ∧
        SeedFamily Y K R

section
variable {T : SeedEcTower.Tower} [T.CoreBridge] {P : GoodSet}
    {W : Coh} [Coords W] [RRegular W P] {G : QGroup}
    {Y : TowerUnified.Tests T (cohN W)} {K : ℝ} {R : Rotation (W.evalBase P) G}

theorem isRF (v : PhaseV T W P G) (A : SeedEcTower.HMat ℕ) : (v.phase A).fam.IsRF P :=
  ((rack W P).range _).mp ⟨v.q.X ((TowerUnified.HMatEquiv ℕ).symm A), rfl⟩

theorem seeds_of_all (h : FixedAllDet Y K R) : SeedFamily Y K R := by
  intro ys hy
  obtain ⟨v,hv⟩ := h.primed hy
  exact ⟨v,hv.toPhaseVValidFixed,hv.toMasks,hv.calibration,
    fun {_} ha => (hv.ready ha).toSeeded⟩

theorem all_of_seeds (good : TestsExt.Good Y) (ha : R.Haar)
    (all : SeedFamily Y K R) : FixedAllDet Y K R := by
  refine ⟨good, ?_⟩
  intro ys hy
  obtain ⟨v,hv,hm,hc,hseed⟩ := all hy
  refine ⟨v, hv, hm, ?_, fun {_ _ _ _ _ _ _} p m w => hc.cross p m w⟩
  intro A hA
  exact ⟨upgradeService.prefull (hseed hA) ha,isRF v A⟩

theorem all_iff : FixedAllDet Y K R ↔ TestsExt.Good Y ∧ R.Haar ∧ SeedFamily Y K R := by
  constructor
  · intro h
    obtain ⟨F,ready,_⟩ := unitPhase h
    exact ⟨h.good,ready.rotation_haar,seeds_of_all h⟩
  · rintro ⟨g,r,s⟩
    exact all_of_seeds g r s

theorem haar_of_seeds [W.TorComplete] [W.Scaled] (all : SeedFamily Y K R) (tr : R.Trace (curveTr T.E))
    (minimal : ∀ H : QGroup, (∀ p ω, (R.h p ω : ℍ) ∈ H) → G ≤ H) : R.Haar := by
  let s : Finset ℕ := {4}
  have hs : PhaseV.Axes s := ⟨by simp [s], by simp [s]⟩
  obtain ⟨v,_,_,_,seed⟩ := all hs
  exact finishService.haar (seed (diagDP s)) (isRF v _) tr minimal

end

/-- Transport only has to produce some calibrated family for each pushed input.
    Neither trace nor any extension of the given marker is assumed in this step. -/
def SeedLift : Prop :=
  ∀ {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge] {P : GoodSet}
    {W : Coh} [Coords W] [RRegular W P] [W.Scaled] [W.TorComplete]
    {V : Coh} [Coords V] [RRegular V P] [V.Scaled] [V.TorComplete]
    {G : QGroup} {Y : TowerUnified.Tests T (cohN W)} {R : Rotation (W.evalBase P) G} {K : ℝ},
    TestsExt.Good Y → R.Haar → SeedFamily Y K R → (∀ p ∈ P, CurveGood T.E p) →
    ∀ (f : W.Strong V) [f.toMap.Here] [MapCoords f.toMap],
      TestsExt.Good (Y.push (strongN f)) ∧ SeedFamily (Y.push (strongN f)) K (R.push f)

theorem stage_iff : C07StageFixed ↔ SeedRotations ∧ SeedLift := by
  constructor
  · intro stage
    constructor
    · intro T _ _ _ W _ _ _ _ _ _ P _ Y K inp
      obtain ⟨G,R,F,_,ha,tr,_,_,h⟩ := stage.build inp
      exact ⟨G,R,tr,generated ha,seeds_of_all h⟩
    · intro T _ _ _ P W _ _ _ _ V _ _ _ _ G Y R K good ha all primes f _ _
      have out := stage.push (all_of_seeds good ha all) primes f
      exact ⟨out.good,seeds_of_all out⟩
  · rintro ⟨choose,lift⟩
    constructor
    · intro T _ _ _ W _ _ _ _ _ _ P _ Y K inp
      obtain ⟨G,R,tr,minimal,all⟩ := choose inp
      have ha := haar_of_seeds all tr minimal
      have primed := all_of_seeds inp.good ha all
      obtain ⟨F,hF,rho⟩ := unitPhase primed
      exact ⟨G,R,F,full_of_trace (T := T) ha tr,ha,tr,hF,rho,primed⟩
    · intro T _ _ _ P W _ _ _ _ V _ _ _ _ G Y R K h primes f _ _
      obtain ⟨good,ha,all⟩ := all_iff.mp h
      obtain ⟨good',all'⟩ := lift good ha all primes f
      exact all_of_seeds good' ((push_haar R f).mpr ha) all'

end Conjectures.Bsd.P709Front
end
end
