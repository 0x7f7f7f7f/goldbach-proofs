import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHinge
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHuge
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase25
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGOrd

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Gate.RunInitial -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum ANG

variable [WAPI] [PrismAPI]

theorem Script.play {t : Script} (h : t.toTheater.House) :
    ∃ r, Nonempty (Play t r) := by
  obtain ⟨_,⟨m⟩⟩ := Mist.fill h.rolling (fun u => Mask.initial h (t.item u))
    (fun _ => ⟨_, t.fountain_e _, t.fountain_ht _⟩)
  exact m.play h.rolling
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Move.Machine -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open IPC

variable (t : Theater) (r : Shard)

def machine : Machine (t.lab r) (t.g r) where
  Typed := t.Tune
  dummy := t.spring
  F := t.Oil r
  fuel := t.refinery r
  delay := t.v⁻¹
  T := t.pass

theorem works : (t.machine r).Works where
  typed_pi := Tune.pi
  typed_map h e := Tune.map h e
  capacity _ _ h _ _ j τ := (Tune.cheap h).climb τ j
  dummy_rate a := (t.spring_open a).rate
  dummy_ht a := by
    change (t.lab r).ht (t.spring a) = 0
    rw [Env.ht,(t.spring_open a).height,zero_div]
  dummy_typed a := t.spring_tune a
  fuel_ht := t.refinery_height r
  translate _ _ _ := Tune.pass _
  symmetry π _ _ _ _ := pass_perm _ π
  known _ _ _ h _ := pass_live _ h (.le Test.fst_le) (.le Test.snd_le)
  linearity w _ _ _ h e d _ := may fun R _ => (Realm.has_tap d).mpr (pass_map w h e R _)

theorem forward (a) (h : a.vol ≤ t.I.H) :
    (t.machine r).Forward a t.I.dust := by
  intro w f tune d b τ
  refine (pass_fee w tune d b τ).mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (mul_le_mul (t.spow1 (by decide)) h a.vol_nonneg t.s_pos.le).trans (by simpa using t.sprod (by decide : 1+1 ≤ 10000))

set_option maxRecDepth 8192 in
theorem active (s : Spirit (t.space r)) (a) (h : a.vol ≤ t.I.H) :
    (t.machine r).Active a (t.I.fee a.vol) := by
  intro w z ne
  change t.Motor r at w
  change (t.lab r).Seat (t.spring a) at z
  have small : a.vol ≤ t.I.H ^ 2 := h.trans (by exact le_self_pow₀ t.H1 (by decide))
  have i := pass_high w s small (t.spring_tune a z) (z.good 0) .refl (by simpa)
  rw [H_self,(t.spring_open a).rate,start_enlarge,Finset.union_comm,Finset.singleton_union] at i
  refine i.trans (add_le_add le_rfl ?_)
  exact (t.cut_room a.vol_nonneg).trans
    ((div_le_div_of_nonneg_left a.vol_nonneg (pow_pos t.I.G_real 64)
      (pow_le_pow_right₀ t.I.G_one (by decide : 64 ≤ 100))).trans (le_add_of_nonneg_left t.dust0.le))
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Wave.Basic -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable (t : Theater) (r : Shard)

abbrev Spark := r.label → t.stock.Y → Dig
def pump : Station t.C (t.Spark r) :=
  Apex.Drum.fuel (t.space r) (t.fire 0) _

abbrev Mic := (t.lab r).Seat (t.pump r)

lemma pump_height : (t.lab r).ht (t.pump r) = 0 := by
  have e : (t.pump r).ready.ht = 0 := (Apex.Drum.fuel_open (t.space r) (t.fire 0) r.label).height
  rw [LEX.Env.ht,e,zero_div]

variable {r} (w : t.Mic r)

abbrev mic (i : t.RowLabel r) (y : t.stock.Y) : t.Ω r → Dig :=
  fun u => w.sym u i.1 y

lemma mic_typed (i y) : Typed (t.burner y) (t.mic w i y) :=
  Apex.Drum.fuel_typed (A := t.fire 0) w i.1 y

abbrev Note (r : Shard) := t.Ω r → (t.S r).Label

abbrev hall (i : t.RowLabel r) (z) := t.site i.2 (t.stock.color z)

def wave (a : t.stock.Table) (f : t.Note r) : t.Note r :=
  fun u => (t.see _).symm fun (i,(z,k)) =>
    (∑ᶠ y, ∑ᶠ x, a z x y • beam (t.hall i z) (t.ear _ (i,x,k) f) (t.mic w i y)) u

lemma wave_note (a) (f : t.Note r) (i z k) :
    t.ear _ (i,z,k) (t.wave w a f) =
      ∑ᶠ y, ∑ᶠ x, a z x y • beam (t.hall i z) (t.ear _ (i,x,k) f) (t.mic w i y) := by
  funext; unfold ear wave; rw [AddEquiv.apply_symm_apply]

variable {t} {a : t.stock.Table} {f g : t.Note r}

lemma Tune.wave (h : t.Tune _ f) : t.Tune _ (t.wave w a f) := by
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine typed_fin fun y => typed_fin fun x => ?_
  exact (beam.typed _ (h.color _) (t.mic_typed w _ _).color).map (a z x y • ·)

lemma wave_live (h : t.Tune _ f) {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (l : τ.Live G f) (m : τ.Live G w.sym) :
    τ.Live G (t.wave w a f) := by
  refine ear_live ?_
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine live_fin fun y => live_fin fun x => ?_
  exact (beam.live _ (h.color _) (t.mic_typed w _ _).color
    (live_ear l _) (m.map fun q => q i.1 y)).map (a z x y • ·)

lemma wave_perm (π : (t.lab r).Perm) :
    t.wave (w.perm π) a (f ∘ π.act) = t.wave w a f ∘ π.act := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.stock.Y
  funext u
  unfold wave
  rw [Function.comp_apply]
  congr 1
  apply funext
  rintro ⟨i,z,k⟩
  simp only [finsum_eq_sum_of_fintype,Finset.sum_apply,Pi.smul_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (a z x y • ·) (congrFun (proj_perm (t.hall i z)
    (t.ear _ (i,x,k) f * lamp t.k (t.mic w i y)) π).symm u)

lemma wave_thrust (h : t.Tune _ f) (ha : Gate t.stock a)
    {d e c : ℝ} (eq : ∀ q ∈ Set.Icc (0:ℝ) (2*t.delta), c ≤ d*(1-q) + e*q)
    {R : Realm (t.space r)} (l : R.Held f d) (m : R.Held w.sym e) :
    R.Held (t.wave w a f) c := by
  refine ear_held ?_
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine holds_fin fun y => holds_fin fun x => ?_
  by_cases hx : a z x y = 0
  · rw [hx,zero_smul]; exact .zero
  refine (beam.holds _ (h _) (t.mic_typed w _ _) (held_ear l _) (m.map fun z => z i.1 y) ?_).map (a z x y • ·)
  intro p hp q hq hz u
  have r := (ha.range t.valid t.fits (t.offset_le _) hx hp hq hz u).2
  have j := eq _ ⟨Sector.nonneg hq, le_trans r <| mul_le_mul_of_nonneg_right
    (by linarith only [t.s_half (by decide : 1 ≤ 8)]) t.valid.delta_pos.le⟩
  change p none + q none = 1 at u
  rwa [← u,add_sub_cancel_right] at j

lemma wave_fee (h : t.Tune _ f) (ha : Gate t.stock a) (d e : ℝ) (τ : (t.lab r).Trace) :
    τ.May (tap (t.wave w a f) d) (tap f d + tap w.sym e) (|d-e| * t.leak) := by
  let c := d - |d-e| *(2*t.delta)
  have eq : ∀ q ∈ Set.Icc (0:ℝ) (2*t.delta), c ≤ d*(1-q) + e*q := by
    intro q hq
    dsimp [c]
    linarith only [mul_le_mul (le_abs_self (d-e)) hq.2 hq.1 (abs_nonneg _)]
  have low : c ≤ d := by exact sub_le_self _ (mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) t.valid.delta_pos.le))
  refine (((h.wave (a := a) w).cheap.climb τ low).trans (may ?_)).mono ?_
  · simp only [tap,Realm.has_add,Realm.has_tap]
    exact fun _ m => wave_thrust w h ha eq m.1 m.2
  · rw [show d - c = |d-e| *(2*t.delta) by dsimp [c]; ring]
    have u : 2*(t.S r).vol ≤ t.I.H := by
      apply (mul_le_mul_of_nonneg_left (t.S_rate r) (by norm_num : (0:ℝ) ≤ 2)).trans
      apply (mul_le_mul_of_nonneg_right t.I.G_two (sq_nonneg _)).trans
      rw [← pow_succ']
      exact (t.GM (by decide)).trans t.MleH
    rw [Stage.leak]
    linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg (abs_nonneg (d-e)) t.valid.delta_pos.le)]

lemma leak_small (t : Theater) : t.leak ≤ t.s^5 := by
  have h := t.Hs (by decide : 1 ≤ 10000)
  rw [pow_one, ← one_div, le_div_iff₀ t.s_pos] at h
  unfold Stage.leak Housing.Env.delta
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.eps1 t.I.H_pos.le)
    (pow_pos t.s_pos 20).le, mul_le_mul_of_nonneg_right h (pow_pos t.s_pos 19).le,
    t.spow (by decide : 5 ≤ 19)]
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Wave.Effects -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

lemma wave_sum (a b : t.stock.Table) :
    t.wave w (a+b) f = t.wave w a f + t.wave w b f := by
  funext u
  apply (t.see _).injective
  apply funext
  rintro ⟨i,z,k⟩
  change t.ear _ _ _ u = t.ear _ (i,z,k) (t.wave w a f + t.wave w b f) u
  rw [ear_add,wave_note,wave_note,wave_note]
  simp only [Pi.add_apply,add_smul,fin_add]

lemma wave_sub (h : t.Tune _ f) (j : t.Tune _ g) :
    Agree (t.wave w a (f-g)) (t.wave w a f - t.wave w a g) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [ear_sub,wave_note,wave_note,wave_note,← fin_sub]
  refine agree_fin fun y => ?_
  rw [← fin_sub]
  refine agree_fin fun x => ?_
  rw [← smul_sub,ear_sub]
  refine agree_smul _ ?_
  rw [beam,sub_mul]
  have c := color_lamp t.k (t.mic_typed w i y).color
  exact proj_sub _ ((h.color _).mul c) ((j.color _).mul c)

lemma wave_nil : Agree (t.wave w a 0) 0 := by
  simpa using wave_sub w (a := a) .zero .zero

abbrev chime (f : t.Note r) (i : t.RowLabel r) (j : Sector (Axis t.d)) (k : t.D) (y x) :=
  beam j (t.ear _ (i,x,k) f) (t.mic w i y)

lemma chime_color (h : t.Tune _ f) (i j k y x) :
    Colorful (chime w f i j k y x) :=
  (beam.typed j (h.color _) (t.mic_typed w _ _).color).color

lemma wave_proj (h : t.Tune _ f) (i z k) {j} (e : j ≤ t.hall i z) :
    Agree (proj j (t.ear _ (i,z,k) (t.wave w a f)))
      (∑ᶠ y, ∑ᶠ x, a z x y • chime w f i j k y x) := by
  rw [wave_note]
  have c y x := color_smul (a z x y) (chime_color w h i (t.hall i z) k y x)
  refine (proj_fin j (fun y => color_fin (c y))).trans (agree_fin fun y => ?_)
  refine (proj_fin j (c y)).trans (agree_fin fun x => ?_)
  exact (proj_smul _ _ (chime_color w h ..)).trans
    (agree_smul _ (proj_beam _ e (h.color _) (t.mic_typed w _ _).color))

lemma wave_after (h : t.Tune _ f) (i z k) {b} (hb : Colorful b) (j) :
    Agree (beam j (t.ear _ (i,z,k) (t.wave w a f)) b)
      (∑ᶠ y, ∑ᶠ x, a z x y • beam j (chime w f i (t.hall i z) k y x) b) := by
  rw [wave_note]
  have c y x := color_smul (a z x y) (chime_color w h i (t.hall i z) k y x)
  refine (beam.fin j (fun y => color_fin (c y)) hb).trans (agree_fin fun y => ?_)
  refine (beam.fin j (c y) hb).trans (agree_fin fun x => ?_)
  exact beam_smul _ _ (chime_color w h ..) hb

abbrev dais (t : Theater) (i : t.RowLabel r) (z) := t.trimSite i.2 (t.stock.color z)

lemma burner_disjoint (t : Theater) (i : t.RowLabel r) (z v) :
    DisjointSlope (t.burner v) (t.dais i z) :=
  ((t.fits.bricks v).disjoint t.valid (t.goodNode ..)).mono_right (t.trim_le ..)
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Song.Center -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}

lemma edge {x : t.Ω r → t.R} {k j : Sector (Housing.Axis t.d)}
    (m : j ≤ k) (ty : Typed k x) (dark : Black (proj j x))
    (l : F.τ.Live F.deck x) :
    F.τ.H F.deck x + t.cap r j ≤ t.cap r k := by
  obtain ⟨w,n⟩ := Seat.exists_fresh (sectorStation t.C t.frame j t.R) F.τ.roots
  have h : Typed j w.sym := (fresh_hue _ _ _ _).seat w
  have cost : OpenAir (t.space r) (sectorStation t.C t.frame j t.R) (t.cap r j) := by
    rw [Stage.cap,div_eq_mul_inv,← t.DZ]
    exact .sector ..
  rw [← cost.rate,← H_fresh w F.good n l]
  have y := ty.add (h.mono m)
  have g := w.add_good F.good n 0
  let L := l.enlarge_left {w.root} (tap w.sym)
  let M : (F.τ.enlarge {w.root}).Live (F.deck+tap w.sym) w.sym := .le Test.snd_le
  have S : (F.τ.enlarge {w.root}).Live (F.deck+tap w.sym) (x+w.sym) := L.map₂ M (·+·)
  refine le_trans ?_ ((cheap_cap y).H g S)
  rw [← add_zero ((F.τ.enlarge _).H _ (x+w.sym))]
  refine g.H_compare (L.pair M) S (.up (may ?_) Test.snd_le)

  intro R; simp only [tap,Realm.has_tap]; intro u
  have e : Agree (proj j (x+w.sym)) w.sym :=
    (proj_add _ ty.color h.color).trans (by simpa using (agree_zero.mpr dark).add (proj_of_typed h))
  have p := e.holds (proj_holds _ y.color u)
  exact (by simpa using u.sub p : R.Held x 1).pair p

namespace Track
variable {a : Shape (t.g r)}

abbrev ear (x : F.Track a) (i) := t.ear a i x.sig

def Dark (x : F.Track a) : Prop :=
  ∀ i, Black (proj (t.focus a i) (x.ear i))

lemma edge_cap {x : F.Track a} (h : x.Dark) : x.H ≤ t.s^3 * a.vol := by
  let := Fintype.ofFinite (t.Wire a)
  refine (F.good.H_mono (x.live.map (t.see a)) (fun _ _ h => (t.see a).injective h)).trans ?_
  refine (F.good.H_pi (live_ear x.live)).trans ?_
  rw [← t.caps a,finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have e := edge (t.trim_le ..) (x.tune i) (h i) (live_ear x.live i)
  have j : (1-t.s^3)*t.cap r (t.air a i) ≤ t.cap r (t.focus a i) := by
    rw [Stage.cap,Stage.cap,← mul_div_assoc,← mul_assoc,t.log_ring]
    have := t.E_pos r
    gcongr
    exact t.trim_mass ..
  change _ + t.cap r (t.focus a i) ≤ _ at e
  linarith only [e,j]

def Center (x : F.Track a) : Prop :=
  ∀ i, Typed (t.focus a i) (x.ear i)

lemma crop (x : F.Track a) : ∃ y, y.Center ∧ (x-y).H ≤ t.s^3 * a.vol := by
  let z u := (t.see a).symm (fun i => proj (t.focus a i) (x.ear i) u)
  have e (i) : t.ear a i z = proj (t.focus a i) (x.ear i) := by
    funext; simp [Theater.ear,z]
  have h (i) : Typed (t.focus a i) (t.ear a i z) := by
    rw [e]; exact proj_typed _ (x.tune.color i)
  have j : F.τ.Live F.deck z := ear_live fun i => by
    rw [e]; exact proj_live _ (x.tune.color i) (live_ear x.live i)
  let y : F.Track a := ⟨z,fun i => (h i).mono (t.trim_le ..),j⟩
  refine ⟨y,h,edge_cap fun i => ?_⟩
  change Black (proj _ (t.ear a i (x.sig-z)))
  rw [ear_sub]
  refine agree_zero.mp ((proj_sub _ (x.tune.color i) (h i).color).trans ?_)
  rw [← e]
  exact agree_zero.mpr (proj_of_typed (h i)).symm

lemma crop_compare {x y : F.Track a}
    (h : ∀ i, Agree (proj (t.focus a i) (x.ear i)) (proj (t.focus a i) (y.ear i))) :
    (x-y).H ≤ t.s^3 * a.vol := by
  refine edge_cap fun i => ?_
  change Black (proj _ (t.ear a i (x.sig-y.sig)))
  rw [ear_sub]
  exact (proj_sub _ (x.tune.color i) (y.tune.color i)).symm.black (h i)

def Loss {b : Shape (t.g r)} (f : F.Track a → F.Track b) (d : ℝ) :=
  ∀ x y, (f x - f y).H ≤ (x-y).H + d

lemma Loss.comp {b c : Shape (t.g r)} {f : F.Track a → F.Track b}
    {g : F.Track b → F.Track c} {d e} (h : Loss g e) (i : Loss f d) :
    Loss (fun x => g (f x)) (d+e) :=
  fun x y => by rw [← add_assoc]; exact (h _ _).trans (add_le_add (i x y) le_rfl)

lemma crop_cross {f g : F.Track a → F.Track a} {d e}
    (h : Loss f d) (j : Loss g e)
    (eq : ∀ x, x.Center → ∀ i,
      Agree (proj (t.focus a i) ((f x).ear i)) (proj (t.focus a i) ((g x).ear i))) (x) :
    (f x-g x).H ≤ 3*(t.s^3 * a.vol) + d + e := by
  obtain ⟨y,c,m⟩ := crop x
  linarith only [crop_compare (eq y c),m,
    dist_triangle (f x) (f y) (g x), dist_triangle (f y) (g y) (g x),
    dist_symm y x, h x y, j y x]
end Track
end Frame
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Wave.Square -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

lemma wave_double (h : t.Tune _ f) (a b) (i z k) :
    Agree (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w a (t.wave w b f))))
      (∑ᶠ v, ∑ᶠ y, ∑ᶠ x, ∑ᶠ u,
        (a z u v * b u x y) • beam (t.dais i z)
          (chime w f i (t.hall i u) k y x) (t.mic w i v)) := by
  refine (wave_proj w (h.wave w) i z k (t.trim_le ..)).trans (agree_fin fun v => ?_)
  refine (agree_fin (fun u => agree_smul _ (wave_after w h i u k (t.mic_typed w _ _).color _))).trans ?_
  refine Agree.of_eq ?_
  simp only [smul_fin,← mul_smul]
  rw [FSum.comm]
  exact finsum_congr fun _ => FSum.comm _

variable {F : t.Frame r} {X : F.Track (t.S r)}

lemma diamond_side {a b} {p : t.stock.Y → t.stock.Y → t.stock.slot → ℤ} (i z k)
    (vote : ∀ v y x, Vote t.toEnv t.stock a b z x v y (p v y x))
    (h : X.Center) :
    Agree (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w a (t.wave w b X.sig))))
      (∑ᶠ v, ∑ᶠ y, ∑ᶠ x,
        p v y x • beam (t.dais i z)
          (X.ear (i,x,k) * lamp t.k (t.mic w i y)) (t.mic w i v)) := by
  refine (wave_double w X.tune a b i z k).trans ?_
  refine agree_fin fun v => agree_fin fun y => agree_fin fun x => ?_
  specialize vote v y x
  refine routed_trip _ (t.hall i) (h _) (t.mic_typed w _ _) (t.mic_typed w _ _)
    (t.burner_disjoint ..) _ _ ?_ ?_ ?_
  · intro u g
    exact vote.agrees _ (left_ne_zero_of_mul g) (right_ne_zero_of_mul g)
  · intro u n ne d e
    exact (t.goodNode ..).apart t.valid (t.goodNode ..)
      (vote.apart u n ne (left_ne_zero_of_mul d) (right_ne_zero_of_mul d)
        (left_ne_zero_of_mul e) (right_ne_zero_of_mul e))
  · intro pne h₁ m₁ h₂ m₂ h₃ m₃ m n
    obtain ⟨u,g,e,d⟩ := vote.cover pne _ (t.offset_le i.2) _ _ _ (t.trim_tag _ _ _ m₁)
      (((t.fits.bricks y).cone t.valid).mp m₂)
      (((t.fits.bricks v).cone t.valid).mp m₃)
      (t.trim_tag _ _ _ m) n
    exact ⟨u,mul_ne_zero g e,((t.goodNode ..).cone t.valid).mpr d⟩

lemma diamond {a b c d}
    (sq : Square t.toEnv t.stock a b c d) (h : X.Center) (i z k) :
    Agree (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w a (t.wave w b X.sig))))
      (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w c (t.wave w d X.sig)))) := by
  choose p v₁ v₂ using sq z
  refine (diamond_side w i z k (p := fun v y x => p x v y)
    (fun _ _ _ => v₁ ..) h).trans ?_
  refine Agree.symm <| (diamond_side w i z k (p := fun v y x => p x y v)
    (fun _ _ _ => v₂ ..) h).trans (Agree.of_eq ?_)
  rw [FSum.comm]
  refine finsum_congr fun _ => finsum_congr fun _ => finsum_congr fun _ => ?_
  unfold beam
  rw [mul_right_comm]
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Wave.Cross -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

set_option maxRecDepth 8192 in
lemma gas_disjoint (t : Theater) (i : t.RowLabel r) (z) :
    DisjointSlope (t.fuelSite i.2) (t.dais i z) := by
  refine Set.disjoint_left.mpr fun {q} h e => ?_
  have b := (t.goodNode i.2 _).slope_tag t.valid (t.trim_le _ _ e) 0
  have c := (t.fuel_cone ((Sector.dir_mem_cone _).mpr h)).2 t.Haxis
  rw [dir_none,dir_some,Stage.hop,ite_eq_left rfl] at c
  change |q t.Haxis| ≤ _ at b
  have a := abs_sub_abs_le_abs_sub (1/t.v*(2*t.offset i.2)) (q t.Haxis)
  rw [abs_sub_comm] at c
  have h := a.trans c
  rw [abs_mul, abs_of_pos (one_div_pos.mpr t.v_pos), abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2), t.offset_abs] at h
  have z := mul_le_mul_of_nonneg_left h t.v_pos.le
  simp only [one_div, mul_sub, ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ t.v_pos.ne',one_mul] at z
  have m : t.margin ≤ 1 := pow_le_one₀ t.s_pos.le t.s1
  have e : t.eps ≤ t.half := (le_div_iff₀ (pow_pos t.s_pos 100)).mpr (mul_le_of_le_one_right t.eps_pos.le m)
  have ds : (t.d:ℝ)*t.s ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (t.d:ℝ) ≤ (t.d:ℝ)^2 by nlinarith only [t.d_large]) t.s_pos.le).trans t.valid.s_hi
  have du := mul_le_mul_of_nonneg_left (t.ssmall_mul (by decide : 1<1000000)
    (by norm_num : (4:ℝ)≤1000000)) (Nat.cast_nonneg (α:=ℝ) t.d)
  rw [pow_one] at du
  have dv : 2*(t.d:ℝ)*t.v ≤ t.eps/2 := by
    unfold Dial.v
    linarith only [mul_le_mul_of_nonneg_right (du.trans ds) t.eps_pos.le]
  linarith only [z, mul_le_mul_of_nonneg_left b t.v_pos.le, dv, e,
    mul_le_of_le_one_right t.eps_pos.le m, t.eps_pos]

variable {F : t.Frame r} {X : F.Track (t.S r)} (m : t.Motor r)

abbrev backRow (i : t.RowLabel r) : t.RowLabel r := (i.1,t.prev i.2)

lemma pass_wave_path (ha : Gate t.stock a) (h : X.Center)
    {z x y} (ne : a z x y ≠ 0) (i k) :
    Agree (beam (t.dais i z)
        (beam (t.hall (backRow i) z) (X.ear (backRow i,x,k)) (t.mic w i y)) (t.gas m i))
      (beam (t.dais i z)
        (beam (t.hall i x) (X.ear (backRow i,x,k)) (t.gas m i)) (t.mic w i y)) := by
  refine (mirror_trip (t.dais i z) (t.hall (backRow i) z) (h (backRow i,x,k))
    (t.mic_typed w i y) (t.gas_typed m i) (t.gas_disjoint ..)
    (fun p hp r hr q hq hz hu =>
      (t.intermediate ha ne hp hq hr (by rwa [add_right_comm]) (by rwa [add_right_comm])).2)).trans ?_
  refine Agree.symm <| (mirror_trip (t.dais i z) (t.hall i x) (h (backRow i,x,k))
    (t.gas_typed m i) (t.mic_typed w i y) (t.burner_disjoint ..)
    (fun p hp q hq r hr hz hu => (t.intermediate ha ne hp hq hr hz hu).1)).trans ?_
  unfold beam
  rw [mul_right_comm]
  exact Agree.refl _

lemma pass_wave (ha : Gate t.stock a) (h : X.Center) (i z k) :
    Agree (proj (t.dais i z)
        (t.ear _ (i,z,k) (t.wave w a (t.pass m _ X.sig))))
      (proj (t.dais i z)
        (t.ear _ (i,z,k) (t.pass m _ (t.wave w a X.sig)))) := by
  refine (wave_proj w (X.tune.pass m) i z k (t.trim_le ..)).trans ?_
  rw [pass_ear]
  split
  next he =>
    refine Agree.trans (y := 0) ?_ (agree_zero.mpr (proj_zero _)).symm
    rw [show (0 : t.Ω r → t.R) = ∑ᶠ _ : t.stock.Y, ∑ᶠ _ : t.stock.slot, 0 by simp]
    refine agree_fin fun y => agree_fin fun x => ?_
    rw [chime,pass_ear,ite_eq_left he]
    exact (agree_smul _ (beam.zero _)).trans (Agree.of_eq (smul_zero _))
  next he =>
    refine Agree.symm <| (proj_beam _ (t.trim_le ..) ((X.tune.wave w).color _) (t.gas_typed m _).color).trans ?_
    refine (wave_after w X.tune (backRow i) z k (t.gas_typed m i).color _).trans ?_
    refine agree_fin fun y => agree_fin fun x => ?_
    by_cases ne : a z x y = 0
    · rw [ne,zero_smul,zero_smul]
      exact Agree.refl 0
    unfold chime
    rw [pass_ear,ite_eq_right he]
    exact agree_smul _ (pass_wave_path w m ha h ne i k)
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Song.Band -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}
open Housing Track
abbrev Line (F : t.Frame r) := F.Track (t.S r)

structure Band (F : t.Frame r) where
  mic : t.Mic r
  live : F.τ.Live F.deck mic.sym

namespace Band
variable (o : F.Band) {a b c d : t.stock.Table}

def play (a : t.stock.Table) (x : F.Line) : F.Line :=
  ⟨_,x.tune.wave (a := a) _,wave_live o.mic x.tune x.live o.live⟩

lemma sub (x y : F.Line) :
    Agree (o.play a (x-y)).sig (o.play a x - o.play a y).sig :=
  wave_sub o.mic (a := a) x.tune y.tune

lemma listen (ha : Gate t.stock a) (x : F.Line) :
    (o.play a x).Listen (t.s^5) x := by
  have h := (wave_fee o.mic x.tune ha 1 0 F.τ).trans
    ((May.le Test.snd_le).add ((o.live.at_depth 0).up Test.fst_le))
  simp at h
  exact h.mono (t.leak_small)

lemma listen_sub (ha : Gate t.stock a) (x y : F.Line) :
    (o.play a x-o.play a y).Listen (t.s^5) (x-y) :=
  (o.listen ha _).change (o.sub x y)

lemma loss (ha : Gate t.stock a) : Loss (o.play a) (t.s^5) :=
  fun x y => (o.listen_sub ha x y).entropy

lemma set_budget (t : Theater) (r : Shard) :
    3*(t.s^3 * (t.S r).vol) + (t.s^5+t.s^5) + (t.s^5+t.s^5) ≤ t.s^2 := by
  have v := (t.S_rate r).trans ((t.GM (by decide)).trans t.MleH)
  have a : 6*(t.S r).vol ≤ t.s⁻¹ :=
    (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 6)).trans
      (by simpa using t.sabsorb (by decide : 1 < 10000) (by norm_num : (6:ℝ) ≤ 1000000))
  have u := t.s_shift (by decide : 1+2≤3)
  rw [pow_one] at u
  linarith only [mul_le_mul_of_nonneg_left a (pow_pos t.s_pos 3).le, u,
    t.scut (by decide : 2<5) (by norm_num : (8:ℝ) ≤ 1000000)]

lemma square (ha : Gate t.stock a) (hb : Gate t.stock b)
    (hc : Gate t.stock c) (hd : Gate t.stock d)
    (sq : Square t.toEnv t.stock a b c d) (x : F.Line) :
    (o.play a (o.play b x)-o.play c (o.play d x)).H ≤ t.s^2 :=
  (crop_cross ((o.loss ha).comp (o.loss hb)) ((o.loss hc).comp (o.loss hd))
    (fun _ h i => diamond o.mic sq h i.1 i.2.1 i.2.2) x).trans (set_budget ..)

lemma cross (g : F.Gear) (ha : Gate t.stock a) (x : F.Line) :
    (o.play a (g.go x)-g.go (o.play a x)).H ≤ t.s^2 := by
  have p : Loss (a := t.S r) g.go (t.s^5) := fun x y =>
    (g.go_dist x y).trans (add_le_add le_rfl (by 
      have v := (t.S_rate r).trans ((t.GM (by decide)).trans t.MleH)
      have a : (t.S r).vol ≤ t.s⁻¹ := v.trans (by simpa using t.Hs (by decide : 1 ≤ 10000))
      exact (mul_le_mul_of_nonneg_left a (pow_pos t.s_pos 8).le).trans
        (by simpa using t.s_shift (by decide : 1+5≤8))))
  exact (crop_cross ((o.loss ha).comp p) (p.comp (o.loss ha))
    (fun _ h i => pass_wave o.mic g.motor ha h i.1 i.2.1 i.2.2) x).trans (set_budget ..)

def graph (a : t.stock.Table) (x : F.Line) := x.pair (o.play a x)

lemma graph_cap (ha : Gate t.stock a) (x : F.Line) :
    (o.graph a x).H ≤ x.H + t.s^5 := by
  simpa [graph] using (Listen.self.pair (o.listen ha x)).entropy

lemma absorb (g : F.Gear) (ha : Gate t.stock a) (x y : F.Line) :
    (o.graph a x - g.go (o.graph a y)).H ≤ (t.S r).vol + t.I.dust := by
  let e := o.play a (g.go y) - g.go (o.play a y)
  let w := o.play a x - o.play a (g.go y)
  rw [graph,graph,g.go_pair]
  change ((x - g.go y).pair (o.play a x - g.go (o.play a y))).H ≤ _
  rw [show o.play a x - g.go (o.play a y) = w + e from (sub_add_sub_cancel ..).symm]
  have bound : ((x-g.go y).pair w).H ≤ (x-g.go y).H + (0+t.s^5) :=
    (Listen.self.pair (o.listen_sub ha x (g.go y))).entropy
  have read : ((x-g.go y).pair (w+e)).H ≤ ((x-g.go y).pair w).H + e.H :=
    pair_bound (fun _ _ => congrArg₂
      (fun (p : ((t.S r).prod (t.S r)).Label) (q : (t.S r).Label) i =>
        ((p i).1, (p i).2+q i)))
  have c : e.H ≤ t.s^2 := o.cross g ha y
  have small : t.s^5 + t.s^2 ≤ t.I.dust := by 
    linarith only [t.spow (by decide : 2≤5),t.scut (by decide : 1<2) (by norm_num : (2:ℝ) ≤ 1000000),
      t.sH (by decide : 1≤10000)]
  exact read.trans <| (add_le_add (bound.trans (add_le_add (cap _) le_rfl)) c).trans <| by
    rw [zero_add,add_assoc]
    exact add_le_add le_rfl small
end Band
end Frame
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Trip.Lineup -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Housing

abbrev horn (t : Script) (r : Shard) : t.Mic r := ⟨0⟩
abbrev y (t : Script) (r : Shard) := (horn t r).root

def fix (a : t.stock.Table) := if Gate t.stock a then a else 0

lemma fixed (a : t.stock.Table) : Gate t.stock (fix a) := by
  unfold fix
  split
  · assumption
  · constructor <;> simp

abbrev GateSeat (t : Script) (r : Shard) := (t.sourcePile r).Seat

abbrev Seat (s : (t.cat r).Slot) := Player r (q.cast.packet s)

def duplex (a : t.stock.Table) (x : GateSeat t r) : t.Ω r → (t.Pair r).Label :=
  fun w i => (x.note w i,t.wave (horn t r) (fix a) x.note w i)

def issue : (s : (t.cat r).Slot) → q.Seat s → t.Ω r → (t.cat r).Sym s
  | .key (.mark (.gate a)) => duplex a
  | _ => fun x => x.note

lemma plain {s} (p : t.plain r s) (x : q.Seat s) : q.issue s x = x.note := by
  match s with
  | .key (.mark (.mask _)) => rfl
  | .key (.mark (.gate _)) => exact False.elim p
  | .key (.win _) => rfl
  | .key (.nil _) => rfl
  | .aux _ => rfl

lemma loud {s} (p : ¬ t.plain r s) : ∃ a, s = .key (.mark (.gate a)) := by
  unfold Script.plain at p
  split at p
  · exact ⟨_,rfl⟩
  · exact (p trivial).elim

lemma loud_key {k} (p : ¬ t.plain r (.key k)) : ∃ a, k = .mark (.gate a) :=
  (loud p).imp fun _ e => by injection e

abbrev pal (m : q.cast.Meets) := q.cast.palette m

def trip (m) : Expedition (t.lab r) (q.pal m) where
  machine := t.machine r
  place := ⟨Subtype.val, Subtype.val_injective⟩
  ports_eq _ := rfl
  y := y t r
  leak := t.leak
  Base _ := _
  raw s := Kit.st (q.cast.packet s).desk.2
  issue := q.issue

lemma issue_typed (k x) :
    t.Tune ((t.cat r).shape k) (q.issue (.key k) x) := by
  by_cases p : t.plain r (.key k)
  · rw [q.plain p]; exact x.tune (q.supplier k).tone
  obtain ⟨a,rfl⟩ := loud_key p
  change GateSeat t r at x
  exact x.tuned.prod (x.tuned.wave (a := fix a) (horn t r))

lemma perm_note {A} {p : t.Packet A} (x : Player r p) (π : (t.lab r).Perm) :
    Player.note (p := p) (x.perm π) = x.note ∘ π.act :=
  congrArg (p.signal ∘ ·) (x.sym_perm π)

lemma issue_perm (π : (t.lab r).Perm) (h : π.root (y t r) = y t r) (s) (x : q.Seat s) :
    q.issue s (x.perm π) = q.issue s x ∘ π.act := by
  by_cases p : t.plain r s
  · rw [q.plain p,q.plain p]
    exact perm_note x π
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  change duplex a (x.perm π) = duplex a x ∘ _
  have e : (horn t r).perm π = horn t r := Env.Seat.root_injective h
  have l := wave_perm (horn t r) (a := fix a) (f := x.note) π
  rw [e] at l
  unfold duplex
  rw [perm_note x π,l]
  rfl

lemma issue_raw (s) (x : q.Seat s) : ∃ r, x.sym = r ∘ q.issue s x := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    have : Nonempty (t.P.flow.Sym (q.cast.packet s).desk) := ⟨x.sym (Classical.ofNonempty)⟩
    exact ⟨Function.invFun (q.cast.packet s).signal,funext fun _ => (Function.leftInverse_invFun (q.cast.packet s).inj _).symm⟩
  obtain ⟨a,rfl⟩ := loud p
  exact ⟨fun z i => (z i).1,rfl⟩

lemma leak_nn (t : Script) : 0 ≤ t.leak := by exact mul_nonneg t.I.H_pos.le t.valid.delta_pos.le

lemma issue_fee (s) (x : q.Seat s) (d e : ℝ) (τ : (t.lab r).Trace) :
    τ.May (tap (q.issue s x) d) (tap x.sym d + tap (y t r).sym e)
      (|d-e| * t.leak) := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    exact (May.le ((x.from_sym d).trans Test.fst_le)).mono (mul_nonneg (abs_nonneg _) (leak_nn t))
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  change τ.May (tap (duplex a x) d) (tap x.sym d + _) _
  have i := (May.le Test.fst_le).add (wave_fee (horn t r) x.tuned (fixed a) d e τ)
  rw [zero_add] at i
  refine (i.up (add_le_add (x.from_sym _) ((horn t r).from_root _))).down ?_
  simp only [tap,Test.exact_le]
  intro u v h
  exact funext fun _ => Prod.ext (congrFun (h.eq Test.fst_le) _) (congrFun (h.eq Test.snd_le) _)

lemma issue_live (s) (x : q.Seat s) (τ : (t.lab r).Trace) :
    τ.Live (tap x.sym + tap (y t r).sym) (q.issue s x) := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    exact .le ((x.from_sym _).trans Test.fst_le)
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  have l : τ.Live (tap x.sym + tap (y t r).sym) x.note :=
    .le ((x.from_sym _).trans Test.fst_le)
  exact (l.pair (wave_live (a := fix a) (horn t r) x.tuned l
    (.le (((horn t r).from_root _).trans Test.snd_le)))).map
    (fun z i => (z.1 i,z.2 i))
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Direct -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck Test)
open Gems OAI.NumberTheory.EllipticRank.Inv

variable {t : Script} {r : Shard}

section
variable {W W' : Type*} {α : W → Type} {β : W' → Type} {K : Gems.Clock}
variable {I Ω : Type} [Fintype I] {l l' : I → W}
variable (p : Db α K)

abbrev siteCtx (l : I → W) (e : Ω ≃ ∀ i, α (l i)) : Ctx α where
  I := I
  slot := l
  Ω := Ω
  symbols := e

lemma site_eq {e : Ω ≃ ∀ i, α (l i)} {e' : Ω ≃ ∀ i, α (l' i)}
    (h : ∀ i, l i = l' i)
    (k : ∀ i x, cast (congrArg α (h i)) (e x i) = e' x i)
    (v s u) :
    p ⟨siteCtx l e, v, s, u⟩ = p ⟨siteCtx l' e', v, s, u⟩ := by
  cases funext h
  cases show e = e' from Equiv.ext (fun x => funext fun i => k i x)
  rfl

lemma site_prod (m : Rename β α) (c d : Ctx β) (v s u) :
    p ⟨(m.ctx c).prod (m.ctx d), v, s, u⟩ =
      p ⟨m.ctx (c.prod d), v, s, u⟩ :=
  site_eq p (l := ((m.ctx c).prod (m.ctx d)).slot)
    (l' := (m.ctx (c.prod d)).slot) (by intro i; cases i <;> rfl)
    (by intro i x; cases i <;> rfl) v s u

end

namespace Cast
variable (x : Cast t r)

abbrev raw (c : Ctx (t.cat r).Sym) :=
  (Deck.mk (x.cues c) 0 (x.messages c))

lemma raw_single (s) : x.raw (.single _ s) = (x.packet s).deck := by
  refine Deck.reindex _ _ (.refl _)
    { toFun := fun w => w ()
      invFun := fun v _ => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma raw_prod (c d : Ctx (t.cat r).Sym) :
    x.raw (c.prod d) = (x.raw c).prod (x.raw d) := by
  rw [raw,raw,raw,Deck.prod_mk]
  let e : (x.cues (c.prod d)).Ω ≃ (x.cues c).Ω × (x.cues d).Ω :=
    Equiv.sumPiEquivProdPi
      (fun i => ((x.packet ((c.prod d).slot i)).desk.1))
  refine Deck.reindex _ _ (.refl _) e ?_ ?_ ?_ (fun _ => rfl)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> intro <;> rfl
  · intro i; cases i <;> rfl

lemma physical_ent (c : Ctx (t.cat r).Sym) {A : Type} (f : c.Ω → A) :
    x.physical.ent c f = ((x.raw c).push f).ent / t.E r := by
  rw [raw,Deck.push_mk,Deck.ent_mk]
  simp only [Db.ent,physical,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have e := Kit.cold_scale (x.cues c) 0 (Test.exact 1 (f ∘ x.messages c)) t.n_pos.le
  calc
    _ = (t.n : ℝ) * (x.cues c).ent (f ∘ x.messages c) / t.Z r :=
      congrArg (· / t.Z r) e
    _ = _ := by
      rw [Stage.Z]
      field_simp [t.n_pos.ne']

lemma physical_rate (s) : x.physical.rate s = x.rate s := by
  rw [Db.rate,physical_ent,raw_single]
  rw [Deck.push_id, Flow.Packet.ent_deck]

end Cast

namespace Script.Play
variable (q : Play t r) (j : t.J)

abbrev role (t : Script) (j : t.J) (r : Shard) : Ctx (t.cat r).Sym :=
  .single _ (.key (.win j))

abbrev fog := (q.cast.award j).noise.ctx

lemma role_raw : q.cast.raw (role t j r) = (q.win j).pile :=
  q.cast.raw_single _

lemma fog_raw : q.cast.raw (q.fog j) = (q.m.bill j).haze := by
  rw [Bill.haze_stack]
  rfl

lemma ray_price (i) :
    q.cast.physical.ent ((role t j r).prod (q.fog j))
      (fun z u => (q.cast.award j).test i (z.1 u,z.2 u))
      = (q.m.bill j).receipt.ask i (q.win j) := by
  rw [Cast.physical_ent,Cast.raw_prod,role_raw,fog_raw,Receipt.ask,← Bill.eat_deck]
  rfl

lemma role_small : (role t j r).size ≤ t.I.M ^ 5 := by
  change Fintype.card Unit ≤ _
  rw [Fintype.card_unit]
  exact t.I.menu_bound t.I.M_pos

lemma fog_small : ((role t j r).prod (q.fog j)).size ≤ t.I.M ^ 5 := by
  change Fintype.card (Unit ⊕ (t.demand j).noise.I) ≤ _
  rw [Fintype.card_sum,Fintype.card_unit]
  change 1 + (t.demand j).noise.size ≤ _
  exact t.I.pair_bound le_rfl t.I.M_pos (t.demand j).noise_le

variable (p : t.Price r)
variable (h : ∀ (w : Query (t.cat r).Sym t.clock), w.c.size ≤ t.I.M ^ 5 →
  (∀ i, t.plain r (w.c.slot i)) → p ((t.cat r).offer.query w) = q.cast.physical w)

include h

lemma role_rate : p.rkey (.seed (.win j)) = (q.win j).e :=
  (h ⟨role t j r, none, 0, .exact 1 id⟩ (role_small j) (fun _ => trivial)).trans
    (q.cast.physical_rate (.key (.win j)))

lemma ask :
    (q.cast.award j).ask (t.cat r).offer p (.single (t.cat r).tokens (.seed (.win j))) =
      (q.m.bill j).receipt.toll (q.win j) := by
  refine Finset.expect_congr rfl (fun i _ => ?_)
  let c := (role t j r).prod (q.fog j)
  let f := fun (z : c.Ω) u => (q.cast.award j).test i (z.1 u,z.2 u)
  have plain (k) : t.plain r (c.slot k) := by cases k <;> trivial
  exact (site_prod p (t.cat r).offer (role t j r) (q.fog j)
    none 0 (.exact 1 f)).trans <|
    (h ⟨c, none, 0, .exact 1 f⟩ (q.fog_small j) plain).trans (q.ray_price j i)

lemma direct : q.cast.Direct p where
  plain := h
  winner j := by
    rw [q.ask j p h,q.role_rate j p h]
    apply (q.near j).trans
    exact add_le_add ((q.m.bill j).receipt.merit_le_score _) (by exact t.dust_le (by decide))
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Trip.Direct -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

variable (m : q.cast.Meets)
variable (c : Ctx (t.cat r).Sym)

lemma allowed (b : (q.pal m).Menu) (s : c.size ≤ t.I.M ^ 5) :
    b.fits ((t.cat r).offer.ctx c).toSlotList := by
  refine ⟨s,fun i => ?_⟩
  change Catalog.Slot.All _ ((q.pal m).C.offer.slot (c.slot i))
  cases c.slot i with
  | key => exact Or.inr ⟨_,rfl⟩
  | aux => exact trivial

variable (z : (t.lab r).Roster (q.cast.cues c))

lemma label_msg (h : ∀ i, t.plain r (c.slot i)) :
    (q.trip m).label c z = q.cast.messages c ∘ z.vec :=
  funext fun _ => congrArg c.symbols.symm
    (funext fun i => congrFun (q.plain (h i) (z.seat i)) _)

abbrev renamed := (t.cat r).offer.ctx c

lemma msg_coord (i) (x) :
    (renamed c).sym i (q.cast.messages c x) =
      (t.cat r).offer.alphabet (c.slot i) ((q.cast.packet (c.slot i)).signal (x i)) :=
  congrArg _ (congrFun (c.symbols.apply_symm_apply _) i)

lemma rv_match (P : Flow.Ports) (s) :
    let X := ((renamed c).reveals (P := P) s).pull (q.cast.messages c)
    let Y := (q.cast.cues c).reveals (P := P) s
    X ≤ Y ∧ Y ≤ X := by
  simp only [Ctx.reveals,Flow.Ctx.reveals,Test.sum_pull,Test.exact_pull]
  constructor
  · refine Finset.sum_le_sum fun i _ => Test.exact_le.mpr fun x y e => ?_
    rw [Function.comp_apply,Function.comp_apply,q.msg_coord,q.msg_coord]
    have e : x i = y i := e.eq le_rfl
    rw [e]
  · refine Finset.sum_le_sum fun i _ => Test.exact_le.mpr fun x y e => ?_
    have e := e.eq le_rfl
    rw [Function.comp_apply,Function.comp_apply,q.msg_coord,q.msg_coord] at e
    exact (q.cast.packet (c.slot i)).inj ((Equiv.injective _) e)

variable (v : Option t.clock.V) (s : c.I → ℝ) (T : Test (t.clock.ports v) c.Ω)

abbrev played :=
  ((q.trip m).test v ((renamed c).reveals s + T)).pull ((q.trip m).label c z)

lemma start_price (h : ∀ i, t.plain r (c.slot i)) :
    let τ := start z.roots
    let mode := (q.trip m).mode v
    let X := q.played m c z v s T
    τ.Valid mode X ∧ τ.q mode X = q.cast.physical ⟨c,v,s,T⟩ := by
  let E := t.lab r
  let mode := (q.trip m).mode v
  let U := (q.trip m).test v T
  let V := U.pull (q.cast.messages c)
  let Y := (q.cast.cues c).reveals s + V
  have f : (q.trip m).test v ((renamed c).reveals s + T) =
      (renamed c).reveals s + U := by cases v <;> rfl
  dsimp only [played]
  rw [q.label_msg _ _ _ h,f,← Test.pull_pull,Test.add_pull]
  obtain ⟨l,r'⟩ := q.rv_match c (E.port mode) s
  have g := Test.pull_mono (add_le_add l (le_refl V)) z.vec
  have i := Test.pull_mono (add_le_add r' (le_refl V)) z.vec
  have w := (z.start_raw mode s (T := Y) Test.fst_le).1
  refine ⟨w.equivalent (Test.stamp_mono _ g) (Test.stamp_mono _ i),
    (w.q_congr i g).symm.trans ((z.start_price mode s V).trans ?_)⟩
  let a (i) := q.cast.packet (c.slot i)
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl
    (fun i _ => congrArg (s i * ·) (packet_rate r (a i))))
  unfold V
  rw [Test.pull_dil]
  cases v <;> rfl

lemma price_readout {b p} (k : (q.trip m).Quote b p) : q.cast.Direct p := by
  apply q.direct
  rintro ⟨c,v,s,T⟩ len h
  obtain ⟨τ,_,_,w,_,u⟩ := k.fresh v
  obtain ⟨z,d⟩ : ∃ z : (t.lab r).Roster (q.cast.cues c), Disjoint τ.roots z.roots :=
    Batch.exists_fresh _ _
  obtain ⟨l,g⟩ := q.start_price m c z v s T h
  exact (u c (q.allowed m c b len) z d s T).2.trans
    (sub_eq_iff_eq_add'.mpr ((w.enlarge_q l d).trans (congrArg (_ + ·) g)))
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Wave.Festival -/
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}
open Apex.Drum

def fan (t : Theater) (r : Shard) (a : t.stock.Table) :
    (t.Bis → (t.S r).Label) ≃ X (t.fire a) r.label t.Bis t.k where
  toFun f l h x := t.see _ (f h) (t.activeWires r a (l,x))
  invFun g h := (t.see _).symm (fun z =>
    g ((t.activeWires r a).symm z).1 h ((t.activeWires r a).symm z).2)
  left_inv _ := by
    funext
    simp
  right_inv _ := by
    funext
    simp


variable {L : ℝ}

lemma fan_output (H : Housing.Ready t.toEnv t.stock L a)
    (f : t.Bis → t.Note r) :
    output (t.fire a) (fun u => t.fan r a (fun b => f b u)) w.sym =
      fun u => t.fan r a (fun b => t.wave w a (f b) u) := by
  funext u l b z
  rcases z with ⟨z,k,i⟩
  change _ = t.ear _ ((l,i),z,k) (t.wave w a (f b)) u
  rw [wave_note]
  unfold output Problem.slot
  refine congrFun ?_ u
  rw [FSum.comm]
  refine finsum_congr fun y => ?_
  erw [FSum.prod (I := t.stock.slot) (J := t.Shift)]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_single _ (k,i)]
  · by_cases h : a z x y = 0
    · rw [ite_eq_right (fun g => g.2 h),h,zero_smul]
    have nn := H.nonneg z x y
    have tr := (le_abs_self _).trans (H.gate.trit z x y)
    rw [ite_eq_left ⟨rfl,h⟩,show a z x y = 1 by omega,one_smul]
    rfl
  · intro d ne; exact ite_eq_right fun g => ne g.1

variable {τ : (t.lab r).Trace} {A : Exact (t.Ω r)} {rank : ℝ}

abbrev Spring (t : Theater) (r : Shard) := (t.lab r).Seat (t.spring (t.S r))

lemma festival (s : Spirit (t.space r))
    (H : Housing.Ready t.toEnv t.stock L a) (nn : 0 ≤ L)
    (h : τ.Good A) (l : τ.Live A w.sym)
    (mic : (t.lab r).rate (t.pump r) ≤ τ.H A w.sym + t.I.H * t.leak)
    (cap : ∀ x : t.Spring r, x.root ∉ τ.roots →
      Hw τ A {x.root} (t.wave w a x.sym) ≤ rank) :
    (t.S r).vol ≤ rank + (L*(t.S r).vol + t.s) := by
  obtain ⟨b,d⟩ := Batch.exists_fresh (fun _ : t.Bis => t.spring (t.S r)) τ.roots
  let F := t.fan r a ∘ b.sym
  have f : L₀ b.roots F := (L₀_batch b).map _
  have good := good_wings h d
  have full : xCap (t.space r) (t.fire a) r.label t.Bis t.k ≤ H₀ b.roots F := by
    have e := (good_roots ..).H_mono f
      (h := b.sym) (fun _ _ h => (t.fan r a).injective h)
    rw [t.xCapGate]
    refine le_trans ?_ e
    change _ ≤ H₀ _ _
    rw [H₀_batch_rate]
    simp [(t.spring_open (t.S r)).rate, Nat.card_eq_fintype_card]
  have mic_eq : (t.lab r).rate (t.pump r) = yCap (t.space r) (t.fire a) r.label :=
    (fuel_open (t.space r) (t.fire a) _).rate
  apply t.billGate
  rw [← t.xCapGate r a]
  have typed : XTyped F := fun l i x => t.spring_tune _ (b.seat i) (t.activeWires r a (l,x))
  refine ((t.warmGate H nn).bound s t.bis_few good (right_Lw f) (left_Lw l)
    typed (fuel_typed w) (L := t.I.H*t.leak) ?_).trans (add_le_add ?_ le_rfl)
  · erw [H_symm good (right_Lw f) (left_Lw l)]
    change _ - Hw _ _ _ _ ≤ _
    rw [H₀_splice h d l f,← mic_eq,sub_le_iff_le_add',add_comm (τ.H ..),add_assoc]
    exact add_le_add full mic
  · let out i := t.wave w a (b.seat i).sym
    rw [show output (t.fire a) F w.sym = fun u => t.fan r a (fun i => out i u) from
      fan_output w H (fun i => (b.seat i).sym)]
    have live (s) (i) (m : (b.seat i).root ∈ s) : Lw τ A s (out i) :=
      wave_live _ (t.spring_tune _ (b.seat i)) (right_Lw (L₀_mem (b.seat i) m)) (left_Lw l)
    have live' (i) := live _ i (b.mem i)
    refine (good.H_mono (Live.pi live') (fun _ _ => congrArg (t.fan r a))).trans ?_
    refine (good.H_pi live').trans ?_
    rw [← finsum_eq_sum_of_fintype]
    refine FSum.upper _ fun i => ?_
    exact (Hw_subset h d (Finset.singleton_subset_iff.mpr (b.mem i))
      (live _ i (Finset.mem_singleton_self _))).trans_le
        (cap (b.seat i) (Finset.disjoint_right.mp d (b.mem i)))
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Encore.Soloist -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Arrow Housing

abbrev Names (t : Script) (r : Shard) := aln (t.S r) t.Mark

abbrev rename (t : Script) (r : Shard) : Rename (Names t r) (t.cat r).Sym where
  slot m := .key (.mark m)
  alphabet _ := .refl _

abbrev marks (c : Ctx (Names t r)) := (rename t r).ctx c

abbrev Casts (c : Ctx (Names t r)) := (t.lab r).Roster (q.cast.cues (marks c))
abbrev roleSeat (a) := q.Seat (.key (.mark a))
abbrev part (a) (x : q.roleSeat a) : t.Ω r → (t.Pair r).Label :=
  q.issue (.key (.mark a)) x

def line (c : Ctx (Names t r)) (z : q.Casts c) : t.Ω r → c.Ω :=
  fun u => c.symbols.symm fun i => q.part (c.slot i) (z.seat i) u

structure Chorus (p : t.Price r) (F : t.Frame r) : Prop where
  live : F.τ.Live F.deck (horn t r).sym
  rich : (t.lab r).rate (t.pump r) ≤ F.τ.H F.deck (horn t r).sym + t.I.H * t.leak
  ent (c : Ctx (Names t r)) (len : c.size ≤ t.I.M^5)
    (z : q.Casts c) (d : Disjoint F.τ.roots z.roots) {A : Type} (f : c.Ω → A) :
    (t.lyr r p).ent c f = Hw F.τ F.deck z.roots (f ∘ q.line c z)

variable {F : t.Frame r}

lemma part_live (l : F.τ.Live F.deck (horn t r).sym)
    (a) (x : q.roleSeat a) {s} (j : x.root ∈ s) :
    Lw F.τ F.deck s (q.part a x) :=
  (q.issue_live _ x _).trans ((right_Lw (L₀_mem _ j)).add
    ((left_Lw (Knows.le ((horn t r).to_root _) |>.trans l))))

variable (c : Ctx (Names t r)) (z : q.Casts c)

abbrev startRead : Exact (t.Ω r) :=
  ∑ i, tap (q.part (c.slot i) (z.seat i))

lemma read_reveal :
    (((t.read r).ctx c).reveals 0).pull (q.line c z) = q.startRead c z := by
  rw [Ctx.reveals,Test.sum_pull]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Test.exact_pull]
  exact congrArg (Test.exact 0) (funext fun u =>
    congrFun (c.symbols.apply_symm_apply (fun j => q.part (c.slot j) (z.seat j) u)) i)

lemma wings_to : rootsTest z.roots 0 ≤ q.startRead c z := by
  refine (z.to_roots _).trans (Test.exact_le.mpr fun u v e => funext fun i => ?_)
  obtain ⟨g,h⟩ := q.issue_raw (.key (.mark (c.slot i))) (z.seat i)
  change (z.seat i).sym u = (z.seat i).sym v
  rw [h]
  exact congrArg g (e.eq (Test.le_sum (T := fun i => tap (q.part (c.slot i) (z.seat i))) (Finset.mem_univ i)))

lemma wings_price {A : Type} (f : c.Ω → A)
    (l : F.τ.Live F.deck (horn t r).sym) (s : F.deck.stamp 0 = F.deck)
    (d : Disjoint F.τ.roots z.roots) :
    Hw F.τ F.deck z.roots (f ∘ q.line c z) =
      (F.τ.enlarge z.roots).p (F.deck +
        ((((t.read r).ctx c).reveals 0) + Test.exact 1 f : Exact c.Ω).pull (q.line c z)) := by
  have j (i) := q.part_live l (c.slot i) (z.seat i) (z.mem i)
  have live : Lw F.τ F.deck z.roots (q.line c z) :=
    (Live.pi (f := fun u i => q.part (c.slot i) (z.seat i) u) j).map _
  let τ := F.τ.enlarge z.roots
  have a : τ.Knows (F.deck + q.startRead c z) (wings F.deck z.roots) :=
    .add (.le Test.fst_le) (.sum (fun _ _ => j _))
  have b := Knows.le (τ := τ) (add_le_add (le_refl F.deck) (q.wings_to c z))
  have g := good_wings F.good d
  refine (H_congr g (g.transfer a b) (live.map f) b a).trans ?_
  rw [H,Test.add_stamp,s,
    (show (q.startRead c z).stamp 0 = q.startRead c z by simp [startRead,tap])]
  rw [Test.add_pull,q.read_reveal,add_assoc]; rfl

lemma chorus (m) {b p} (k : (q.trip m).Quote b p) :
    ∃ F, q.Chorus p F := by
  obtain ⟨τ,_,_,_,u,read⟩ := k.fresh none
  obtain ⟨G,rfl,s,g,h⟩ := u rfl
  let F : t.Frame r := ⟨τ,tap (y t r).sym + G,g⟩
  have l : τ.Live F.deck (horn t r).sym :=
    .le (((horn t r).from_root _).trans Test.fst_le)
  refine ⟨F,l,?_,?_⟩
  · have j := rebate g s
    have e := g.H_mono l (h := (q.trip m).y.sym) (fun _ _ e => (horn t r).read.injective e)
    change _ ≤ τ.H _ _ + (q.pal m).s.H * (q.trip m).leak
    rw [← (horn t r).e]
    change (q.trip m).y.e ≤ τ.H (tap (q.trip m).y.sym + G) _ + _
    linarith only [j,e,h]
  · intro c len z d A f
    have e := (read (marks c) (q.allowed m _ b len) z d 0 (Test.exact 1 f)).2
    let T := ((((t.read r).ctx c).reveals 0) + Test.exact 1 f : Exact c.Ω).pull (q.line c z)
    change (t.lyr r p).ent c f =
      (τ.enlarge z.roots).p (widen (J := DeskTheory.plain) (tap (y t r).sym) + widen (J := DeskTheory.plain) G + T) -
      τ.p (widen (J := DeskTheory.plain) (tap (y t r).sym) + widen (J := DeskTheory.plain) G) at e
    have s' : F.deck.stamp 0 = F.deck := by simp [F,tap,s]
    have p0 : τ.p (tap (y t r).sym + G) = 0 := (congrArg τ.p s'.symm).trans F.good.zero
    rw [Test.widen_plain,Test.widen_plain,p0,sub_zero] at e
    exact e.trans (q.wings_price c z f l s' d).symm
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Song.Echo -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}
open Housing Track Arrow Lyric
local instance {t : Stage} {r : Shard} (a : Shape (t.g r)) : Module (t.g r).𝕜 a.Sig := Theater.stringMod a
abbrev Duet (F : t.Frame r) := F.Track (Duo (t.S r))

namespace Band
variable (o : F.Band) {a b c d : t.stock.Table}

def render (L : Lyric (t.S r)) (x y a b c d : F.Duet) : F.Track (Report (t.S r)) :=
  let sa := a.fst - x.map L.ua
  let sb := b.fst - x.map L.ub
  let sc := c.fst - (x.map L.uc + a.snd.map L.ac)
  let sd := d.fst - b.snd
  let out := x.map L.x + a.snd.map L.a + b.snd.map L.b + c.snd.map L.c + d.snd.map L.d
  ((sa.pair sb).pair (sc.pair sd)).pair (y + out)

lemma render_eq (L : Lyric (t.S r)) (x y a b c d : F.Duet) (u i) :
    (render L x y a b c d).sig u i =
      L.matrix (Col.tuple (x.sig u i) (y.sig u i) (a.sig u i) (b.sig u i) (c.sig u i) (d.sig u i)) :=
  rfl

def response (L : Lyric (t.S r)) (a b c d : t.stock.Table) (x : F.Duet) : F.Duet :=
  let u := o.play a (x.map L.ua)
  let v := o.play b (x.map L.ub)
  let w := o.play c (x.map L.uc + u.map L.ac)
  let z := o.play d v
  x.map L.x + u.map L.a + v.map L.b + w.map L.c + z.map L.d

lemma render_cap (L : Lyric (t.S r))
    (ha : Gate t.stock a) (hb : Gate t.stock b) (hc : Gate t.stock c) (hd : Gate t.stock d)
    (x y : F.Duet) (p q m n : F.Line) :
    (render L x y (o.graph a p) (o.graph b q) (o.graph c m) (o.graph d n)).H
      ≤ 4*(t.S r).vol + (y + o.response L a b c d x).H + 6*t.s^5 := by
  let P := o.play a p
  let Q := o.play b q
  let M := o.play c m
  let N := o.play d n
  let u := o.play a (x.map L.ua)
  let v := o.play b (x.map L.ub)
  let w := o.play c (x.map L.uc + u.map L.ac)
  let z := o.play d v
  let sy := ((p-x.map L.ua).pair (q-x.map L.ub)).pair
    ((m-(x.map L.uc + P.map L.ac)).pair (n-Q))
  let ans := y + (x.map L.x + u.map L.a + v.map L.b + w.map L.c + z.map L.d)
  let s := sy.pair ans
  let val := y + (x.map L.x + P.map L.a + Q.map L.b + M.map L.c + N.map L.d)
  change (sy.pair val).H ≤ 4*(t.S r).vol + ans.H + 6*t.s^5
  have pay : s.H ≤ 4*(t.S r).vol + ans.H := by
    refine (sy.pair_cap _).trans (add_le_add (sy.cap.trans ?_) le_rfl)
    simp only [Shape.vol_prod]; exact le_of_eq (by ring)
  suffices h : val.Listen (6*t.s^5) s by
    exact (Listen.self.fst.pair h).entropy.trans (add_le_add pay (zero_add _).le)
  have h : sy.Listen 0 s := Listen.self.fst
  have aa : (P-u).Listen (0+t.s^5) s :=
    h.fst.fst.chain (o.listen_sub ha p (x.map L.ua))
  have bb : (Q-v).Listen (0+t.s^5) s :=
    h.fst.snd.chain (o.listen_sub hb q (x.map L.ub))
  have cc : (M-w).Listen ((0+(0+t.s^5))+t.s^5) s := by
    refine Listen.chain ?_ (o.listen_sub hc m (x.map L.uc + u.map L.ac))
    rw [show m-(x.map L.uc + u.map L.ac) =
        (m-(x.map L.uc + P.map L.ac)) + (P-u).map L.ac by rw [sub_map]; abel]
    exact h.snd.fst.add (aa.map _)
  have dd : (N-z).Listen ((0+(0+t.s^5))+t.s^5) s := by
    refine Listen.chain ?_ (o.listen_sub hd n v)
    rw [← sub_add_sub_cancel n Q v]
    exact h.snd.snd.add bb
  rw [show val = ans + (P-u).map L.a + (Q-v).map L.b + (M-w).map L.c + (N-z).map L.d by
    rw [sub_map,sub_map,sub_map,sub_map]; unfold val ans; abel]
  have hi : ans.Listen 0 s := Listen.self.snd
  exact ((((hi.add (aa.map _)).add (bb.map _)).add (cc.map _)).add (dd.map _)).mono
    (le_of_eq (by ring))
end Band
end Frame
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Wave.Actions -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

lemma wave_missing (h : t.Tune _ f) (m : Missing t.toEnv t.stock a) :
    Agree (t.wave w a f) 0 := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [wave_note,ear_zero]
  rw [show (0 : t.Ω r → t.R) = ∑ᶠ _ : t.stock.Y, ∑ᶠ _ : t.stock.slot, 0 by simp]
  refine agree_fin fun y => agree_fin fun x => ?_
  by_cases ne : a z x y = 0
  · rw [ne,zero_smul]
    exact Agree.refl 0
  refine (agree_smul _ (agree_zero.mpr ?_)).trans (Agree.of_eq (smul_zero _))
  refine product_missing (h _) (typed_lamp _ (t.mic_typed w _ _)) ?_
  intro p hp q hq hz u
  exact ne (m z x y _ (t.offset_le _) _ _ (t.site_cellCone (interior_subset hp))
    (((t.fits.bricks y).cone t.valid).mp (interior_subset hq))
    (t.site_cellCone (interior_subset hz)) u)

abbrev transpose (e : (t.S r).Hom (t.S r)) (f : t.Note r) : t.Note r :=
  fun u i => e (f u i)

lemma ear_lane (L) (i z k) :
    t.ear _ (i,z,k) (transpose (t.laneMul r L) f) =
      ∑ᶠ l, L k l • t.ear _ (i,z,l) f := by
  funext u
  let := Fintype.ofFinite t.D
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  exact t.laneMul_coord ..

lemma wave_lane (h : t.Tune _ f) (L) :
    Agree (t.wave w a (transpose (t.laneMul r L) f))
      (transpose (t.laneMul r L) (t.wave w a f)) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [ear_lane,wave_note]
  conv_rhs => enter [1,l]; rw [wave_note]; simp only [smul_fin]
  conv_rhs => rw [FSum.comm]
  refine agree_fin fun y => ?_
  conv_rhs => rw [FSum.comm]
  refine agree_fin fun x => ?_
  rw [ear_lane]
  have c := (t.mic_typed w i y).color
  refine (agree_smul _ (beam.fin _ (fun _ => color_smul _ (h.color _)) c)).trans ?_
  rw [smul_fin]
  exact agree_fin fun _ =>
    (agree_smul _ (beam_smul _ _ (h.color _) c)).trans (Agree.of_eq (smul_comm ..))

variable {s : t.stock.Scalar}

lemma ear_slot (hs : Scalar t.stock s) (i z k) :
    t.ear _ (i,z,k) (transpose (t.slotMul r s) f) =
      ∑ᶠ x, s z x • t.ear _ (i,x,k) f := by
  funext u
  let := Fintype.ofFinite t.stock.slot
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  exact t.slotMul_coord _ hs ..

lemma wave_post (hs : Scalar t.stock s) :
    Agree (t.wave w (t.stock.post s a) f)
      (transpose (t.slotMul r s) (t.wave w a f)) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [ear_slot hs,wave_note]
  refine Agree.of_eq ?_
  conv_rhs => enter [1,u]; rw [wave_note]; simp only [smul_fin]
  conv_rhs => rw [FSum.comm]
  refine finsum_congr fun y => ?_
  conv_rhs => rw [FSum.comm]
  refine finsum_congr fun x => ?_
  rw [Stock.post,fin_smul]
  refine finsum_congr fun u => ?_
  rw [mul_smul]
  by_cases ne : s z u = 0
  · rw [ne,zero_smul,zero_smul]
  unfold hall
  rw [hs.color ne]

lemma wave_pre (hs : Scalar t.stock s) (h : t.Tune _ f) :
    Agree (t.wave w a (transpose (t.slotMul r s) f))
      (t.wave w (t.stock.pre a s) f) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [wave_note,wave_note]
  refine agree_fin fun y => ?_
  simp only [Stock.pre,fin_smul,mul_smul]
  conv_rhs => rw [FSum.comm]
  refine agree_fin fun u => ?_
  rw [ear_slot hs,← smul_fin]
  have c := (t.mic_typed w i y).color
  exact agree_smul _ ((beam.fin _ (fun _ => color_smul _ (h.color _)) c).trans
    (agree_fin fun _ => beam_smul _ _ (h.color _) c))
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Song.Response -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}
open Housing Track Arrow Lyric
local instance {t : Stage} {r : Shard} (a : Shape (t.g r)) : Module (t.g r).𝕜 a.Sig := Theater.stringMod a
namespace Band
variable (o : F.Band) {a b c d : t.stock.Table}

def Quiet (L : Lyric (t.S r)) (a b c d) :=
  ∀ x, (o.response L a b c d x).H ≤ t.s^2

lemma quiet_square (ha : Gate t.stock a) (hb : Gate t.stock b)
    (hc : Gate t.stock c) (hd : Gate t.stock d)
    (sq : Square t.toEnv t.stock c a d b) :
    o.Quiet (Lyric.square _) a b c d := by
  intro x
  simp only [response,Lyric.square,map_zero,map_neg,zero_add]
  rw [← sub_eq_add_neg,← sub_map]
  exact (map_cap ..).trans (o.square hc ha hd hb sq _)

lemma quiet_add : o.Quiet (Lyric.add _) a b (a+b) d := by
  intro x
  simp only [response,Lyric.add,map_zero,map_neg,zero_add,add_zero]
  have h (z : F.Line) : o.play a z + o.play b z = o.play (a+b) z :=
    Subtype.ext (wave_sum o.mic a b).symm
  rw [← add_map,h,add_neg_cancel,Track.zero]
  exact sq_nonneg _

lemma quiet_slide {s m : (t.S r).Hom (t.S r)}
    (h : ∀ f : t.Note r, t.Tune _ f →
      Agree (t.wave o.mic b (transpose m f)) (transpose s (t.wave o.mic a f))) :
    o.Quiet (slide s m) a b c d := by
  intro x
  simp only [response,slide,map_zero,map_neg,zero_add,add_zero]
  rw [← sub_eq_add_neg,Track.map_comp (b := t.S r),← sub_map]
  refine (map_cap ..).trans ?_
  refine (change_le (y := 0) ?_).trans (by rw [Track.zero]; exact sq_nonneg _)
  exact agree_zero.mpr (h _ x.fst.tune).symm

lemma quiet_lane (L) :
    o.Quiet (slide (t.laneMul r L) (t.laneMul r L)) a a c d :=
  quiet_slide _ (fun _ hf => wave_lane o.mic hf L)

lemma quiet_post {s} (hs : Scalar t.stock s) :
    o.Quiet (slide (t.slotMul r s) LinearMap.id) a (t.stock.post s a) c d :=
  quiet_slide _ (fun f _ => wave_post o.mic (a := a) (f := f) hs)

lemma quiet_pre {s} (hs : Scalar t.stock s) :
    o.Quiet (slide LinearMap.id (t.slotMul r s)) (t.stock.pre a s) a c d :=
  quiet_slide _ (fun _ hf => wave_pre o.mic (a := a) hs hf)

lemma quiet_missing (h : Missing t.toEnv t.stock a) :
    o.Quiet (slide LinearMap.id 0) a a c d :=
  quiet_slide _ (fun _ hf => (wave_nil (a := a) o.mic).trans (wave_missing o.mic hf h).symm)

lemma response_mask (x : F.Duet) :
    o.response (mask _) a b c d x = (o.play a x.fst).pair (o.play b x.snd) := by
  simp only [response,mask,map_zero,zero_add,add_zero]
  refine Track.ext fun u i => ?_
  let p := (o.play a x.fst).sig u i
  let q := (o.play b x.snd).sig u i
  change (p,0) + (0,q) = (p,q)
  simp
end Band
end Frame
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Seal -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater

def face (t : Theater) := (t.N:ℝ)^10 * (3/4)
def edge (t : Theater) := t.s^5 * (3/4)

lemma face_lo {b} (h : b ≤ 1) (i : t.Row) : t.room b i ≤ t.face := by
  have a : (i.val:ℝ)*(t.N:ℝ)^8 ≤ (t.N:ℝ)^10 / 4 := by 
    have hi : (i.val:ℝ) ≤ 2*(t.N:ℝ) := by exact_mod_cast i.isLt.le
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (t.N:ℝ)^8),
      t.Npow (by decide : 9<10) (by norm_num : (8:ℝ) ≤ 1000000)]
  have c : 1 ≤ (t.N:ℝ)^10 / 4 := by 
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      ((le_trans (by norm_num) t.N_large).trans (le_self_pow₀ t.N1 (by decide)))
  unfold Stage.room face
  linarith only [h,a,c]

lemma edge_lo (i : t.Row) : t.tagTrim i ≤ t.edge := by
  have a : (i.val:ℝ)*t.s^6 ≤ t.s^5 / 2 := by 
    have hi : (i.val:ℝ) ≤ 2*(t.N:ℝ) := by exact_mod_cast i.isLt.le
    have hx : 4*(t.N:ℝ)*t.s ≤ 1 := by
      apply (mul_le_mul_of_nonneg_right _ t.s_pos.le).trans (t.Ns (by decide : 2≤10000))
      simpa using t.Npow (by decide : 1<2) (by norm_num : (4:ℝ) ≤ 1000000)
    linarith only [mul_le_mul_of_nonneg_right hi (pow_pos t.s_pos 6).le,
      mul_le_mul_of_nonneg_right hx (pow_pos t.s_pos 5).le]
  unfold Stage.tagTrim edge
  linarith only [a]

variable {F : t.Frame r}

def Seal (A : t.Item) (x : F.Track (t.Pair r)) :=
  ∀ (i : t.RowLabel r) z,
    A.Ink F (t.area i z) t.face t.edge (t.block i z ∘ x.sig)

lemma Item.Entry.seal [WAPI] (est : Estate t.kit) {A : t.Item} (p : A.Entry r)
    (w : p.x.Seat) (l : F.τ.Live F.deck w.note) :
    t.Seal A (F := F) ⟨w.note,w.tuned,l⟩ := by
  have m : A.Marked (fun _ => t.face) (fun _ => t.edge) p.x := fun i z =>
    (p.tag i z).mono (face_lo p.le _) (edge_lo _)
  exact m.ink est (fun _ => by unfold face; exact mul_le_of_le_one_right (by positivity) (by norm_num)) w l

lemma edge_hi (t : Theater) : t.edge + 2*t.eps ≤ t.s^5 := by
  have e : 2*t.eps ≤ t.s^5/4 := by linarith only [t.ssmall_mul (by decide : 5<1000000) (by norm_num : (8:ℝ) ≤ 1000000)]
  unfold edge; linarith only [e]

def bulk (t : Theater) := Real.exp (t.face + t.N/2)

lemma face_bulk (t : Theater) : Real.exp t.face ≤ t.bulk :=
  Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))

lemma bulk_hi (t : Theater) :
    Real.exp t.face + t.eps⁻¹*t.bulk ≤ Real.exp ((t.N:ℝ)^10) := by
  have eps : 1+t.eps⁻¹ ≤ (t.eps⁻¹)^2 := by nlinarith only [t.loweps]
  have n : 2*Real.log t.eps⁻¹ + (t.N:ℝ)/2 ≤ (t.N:ℝ)^10/4 := by
    have pos : 0 ≤ Real.log t.eps⁻¹ := Real.log_nonneg (by exact t.loweps1)
    have h : Real.log t.eps⁻¹ ≤ t.N := by
      rcases le_total (Real.log t.eps⁻¹) 1 with u|u
      · exact u.trans t.N1
      · exact (le_self_pow₀ u (by decide : (10000:ℕ) ≠ 0)).trans t.eps_N
    linarith only [h,t.Npow (by decide : 1<10) (by norm_num : (10:ℝ) ≤ 1000000)]
  refine (add_le_add t.face_bulk le_rfl).trans ?_
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right eps (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_log (inv_pos.mpr t.eps_pos), ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp]
  unfold face; push_cast
  linarith only [n]

def Poster (A : t.Item) (x : F.Track (t.Pair r)) :=
  ∀ (i : t.RowLabel r) z,
    A.Draft F (t.area i z) (t.edge + 2*t.eps) (t.eps⁻¹*t.bulk) (t.eps⁻¹*t.mist r)
      (t.block i z ∘ x.sig)

private lemma mist_fee_bound {x z : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hz : 0 ≤ z)
    (n m : ℕ) (h : m+1 ≤ n) : x⁻¹ * (x^n*z) ≤ x^m*z := by
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  rw [inv_mul_le_iff₀ hx, ← pow_succ']
  exact pow_le_pow_of_le_one hx.le hx1 h

lemma Poster.fee [WAPI] [PrismAPI] (est : Estate t.kit)
    {A : t.Item} {x y : F.Track (t.Pair r)} (hx : Poster A x) (hy : Seal A y)
    {b} (lim : t.Limit r A b) : (y+x).H ≤ b + t.eps^16 := by
  have m : A.Manuscript F (fun _ => (t.N:ℝ)^10) (fun _ => t.s^5) (y+x).sig := by
    intro i z
    rw [show t.block i z ∘ (y+x).sig = (t.block i z ∘ y.sig) + t.block i z ∘ x.sig from
      funext fun _ => map_add ..]
    have j := (hy i z).draft.mono
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤2) t.eps_pos.le)) le_rfl le_rfl
    refine (j.add (hx i z) F.good).mono t.edge_hi t.bulk_hi ?_
    rw [zero_add,mist,fog,t.DZ]
    have he : t.eps ≤ 1 :=
      t.eps_s.trans (pow_le_one₀ t.s_pos.le (t.s_small.trans (by norm_num)))
    exact mist_fee_bound t.eps_pos he (inv_nonneg.mpr (t.E_pos r).le)
      100000 10000 (by decide)
  obtain ⟨p,tag,_,e⟩ := A.publish F est (by norm_num) (one_mul _).symm (fun _ => le_rfl)
    (y+x).live m
  rw [one_mul] at e
  exact e.trans (add_le_add (lim p.packet ⟨p.tone,fun i z => (tag i z).fit⟩) le_rfl)

abbrev Glyph (A : t.Item) (F : t.Frame r) (k) :=
  A.Draft F k (t.edge + 2*t.eps) t.bulk (t.mist r)

variable {A : t.Item} {k : Sector (Housing.Axis t.d)}

lemma glyph_trit {n : ℤ} (trit : |n| ≤ 1) {x} (h : n ≠ 0 → Glyph A F k x) :
    Glyph A F k (n • x) := by
  rw [abs_le] at trit
  rcases show n = 0 ∨ n = 1 ∨ n = -1 by omega with rfl|rfl|rfl
  · rw [zero_smul]
    exact (Shaded.zero F.good).mono le_rfl (Real.exp_pos _).le (t.mist_nn _)
  · rw [one_smul]
    exact h (by decide)
  · rw [neg_smul,one_smul]
    exact (h (by decide)).neg F.good

lemma glyph_sum {I : Type} [Finite I]
    (card : (Nat.card I : ℝ) ≤ t.eps⁻¹) {x : I → t.Ω r → t.Lane → t.R} (h : ∀ i : I, Glyph A F k (x i)) :
    A.Draft F k (t.edge+2*t.eps) (t.eps⁻¹*t.bulk) (t.eps⁻¹*t.mist r) (∑ᶠ i, x i) :=
  (Shaded.finsum F.good x h).mono le_rfl
    (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right card (t.mist_nn r))
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Poster -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

open Housing
namespace Theater

variable {F : t.Frame r}

abbrev slotPlay (s) (x : F.Duet) :=
  (x.fst.map (t.slotMul r s)).pair (x.snd.map (t.slotMul r s))

abbrev playPair (b : F.Band) (a) (x : F.Duet) :=
  (b.play a x.fst).pair (b.play a x.snd)

lemma slotBlock {s} (hs : Scalar t.stock s) (x : F.Duet) (i z) :
    t.block i z ∘ (slotPlay s x).sig =
      ∑ᶠ u, s z u • (t.block i u ∘ x.sig) := by
  let := Fintype.ofFinite t.stock.slot
  funext v a
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  cases a with
  | inl k => exact t.slotMul_coord r hs (x.fst.sig v i) z k
  | inr k => exact t.slotMul_coord r hs (x.snd.sig v i) z k

lemma playBlock (b : F.Band) (a) (x : F.Duet) (i z) :
    t.block i z ∘ (playPair b a x).sig =
      ∑ᶠ v : t.stock.Y × t.stock.slot, a z v.2 v.1 •
        Item.blot (t.area i z) (t.block i v.2 ∘ x.sig) (t.mic b.mic i v.1) := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.stock.Y
  rw [FSum.prod]
  funext v j
  rcases j with k|k
  · change t.ear _ (i,z,k) (t.wave b.mic a x.fst.sig) v = _
    rw [wave_note]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl
  · change t.ear _ (i,z,k) (t.wave b.mic a x.snd.sig) v = _
    rw [wave_note]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl

variable {A : t.Item} {x : F.Duet} [PrismAPI]

lemma poster_slot (h : Seal A x) {s} (hs : Scalar t.stock s) :
    Poster A (slotPlay s x) := by
  intro i z
  rw [slotBlock hs]
  have c : (Nat.card t.stock.slot : ℝ) ≤ t.eps⁻¹ := by 
    exact t.fits.count_slot.trans ((le_self_pow₀ (le_trans (by norm_num) t.M_large) (by decide)).trans t.M_eps')
  refine glyph_sum c fun u => glyph_trit (hs.trit ..) fun n => ?_
  rw [Stage.area, hs.color n]
  exact (h i u).draft.mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) t.eps_pos.le)) t.face_bulk (t.mist_nn _)

lemma poster_play [WAPI] (est : Estate t.kit)
    (h : Seal A x) (b : F.Band) {a} (ha : Gate t.stock a) :
    Poster A (playPair b a x) := by
  intro i z
  rw [playBlock]
  have c : (Nat.card (t.stock.Y × t.stock.slot) : ℝ) ≤ t.eps⁻¹ := by
    rw [Nat.card_prod]
    push_cast
    have hv := mul_le_mul t.fits.count_brick t.fits.count_slot (Nat.cast_nonneg _) (le_trans (by norm_num) t.M_large)
    rw [←sq] at hv
    exact hv.trans ((pow_le_pow_right₀ (le_trans (by norm_num) t.M_large) (by decide)).trans t.M_eps')
  refine glyph_sum c fun v => glyph_trit (ha.trit ..) fun n => ?_
  refine (h i v.2).dye est (fuel_flake (A := t.fire 0) est b.mic i.1 v.1)
    (b.live.map fun y => y i.1 v.1) (grazes_slice ?_)
  intro p hp q hq hz s
  exact (ha.range t.valid t.fits (t.offset_le _) n hp hq hz s).2.trans (by 
    have m : 1+t.s^8 ≤ 2 := by linarith only [t.s_half (by decide : 1≤8)]
    have a := mul_le_mul_of_nonneg_right m t.valid.delta_pos.le
    unfold Housing.Env.delta at a ⊢
    linarith only [a, mul_le_mul_of_nonneg_left (t.s_half (by decide : 1≤20)) t.eps_pos.le])
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Encore.Stage -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Arrow Housing

namespace Chorus
variable {q} {p : t.Price r} {F : t.Frame r} (k : q.Chorus p F)

variable {s : Finset (t.lab r).Root} (d : Disjoint F.τ.roots s)

abbrev hall : t.Frame r :=
  ⟨_,_,good_wings F.good d⟩

abbrev band : (hall d).Band :=
  ⟨horn t r,left_Lw k.live⟩

abbrev sing (a) (x : q.roleSeat a) (m : x.root ∈ s) : (hall d).Duet :=
  ⟨q.part a x,q.issue_typed (.mark a) x,q.part_live k.live a x m⟩

include k

lemma solo (a) (x : q.roleSeat a) (fresh : x.root ∉ F.τ.roots)
    {A : Type} (f : (t.Pair r).Label → A) :
    (t.lyr r p).ent (.single _ a) f = Hw F.τ F.deck {x.root} (f ∘ q.part a x) := by
  let c := Ctx.single (Names t r) a
  let z : q.Casts c := ⟨fun _ => x,fun _ _ _ => rfl⟩
  have : Finite (q.cast.cues (marks c)).I := inferInstanceAs (Finite Unit)
  have e : z.roots = {x.root} := by
    ext; rw [Batch.mem_iff]
    rw [Finset.mem_singleton]
    exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨(),h.symm⟩⟩
  rw [← e]
  have len : c.size ≤ t.I.M^5 := by
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    exact t.I.menu_bound t.I.M_pos
  exact k.ent c len z (by rw [e];simpa) f

lemma rate (a) (x : q.roleSeat a) (m : x.root ∈ s) :
    (k.sing d a x m).H = (t.lyr r p).rate a :=
  (Hw_subset F.good d (Finset.singleton_subset_iff.mpr m)
      (q.part_live k.live a x (Finset.mem_singleton_self _))).trans
    (k.solo a x (Finset.disjoint_right.mp d m) id).symm

lemma sealed [WAPI] (est : Estate t.kit)
    (u) (x : q.roleSeat (.mask (some u))) (m : x.root ∈ s) :
    Seal (t.item u) (k.sing d _ x m) :=
  (q.m.set u).seal est x (k.sing d _ x m).live

variable {a : t.stock.Table}

lemma sing_graph (ha : Gate t.stock a) (x : q.roleSeat (.gate a)) (m : x.root ∈ s) :
    k.sing d _ x m = (k.band d).graph a (k.sing d _ x m).fst := by
  calc
    _ = (k.band d).graph (fix a) (k.sing d _ x m).fst := rfl
    _ = _ := by rw [fix,ite_eq_left ha]

lemma graph (ha : Gate t.stock a) : IsGraph (t.lyr r p) t.s (.gate a) := by
  obtain ⟨x,fresh⟩ := Pile.Seat.fresh (t.sourcePile r) F.τ.roots
  have d' : Disjoint F.τ.roots {x.root} := by simpa
  have m : x.root ∈ ({x.root} : Finset _) := Finset.mem_singleton_self _
  constructor
  · rw [← k.rate d' (.gate a) x m,k.sing_graph d' ha x m]
    exact ((k.band d').graph_cap ha _).trans (add_le_add (Track.cap _) (by exact t.spow1 (by decide)))
  · rw [Arrow.face,k.solo (.gate a) x fresh]
    exact ((Hw_mem x F.good d' m).trans (t.spring_open _).rate).ge.trans
      (le_add_of_nonneg_right (show 0 ≤ t.s from by exact t.s_pos.le))

set_option maxRecDepth 8192 in
lemma active (sp : Spirit (t.space r)) {tol} (nn : 0 ≤ tol)
    (h : Housing.Ready t.toEnv t.stock tol a) :
    Active (t.lyr r p) (tol*(t.S r).vol + t.s) (.gate a) := by
  apply festival _ sp h nn F.good k.live k.rich
  intro x fresh
  rw [Arrow.face,k.solo (.gate a) x fresh]
  change _ ≤ Hw _ _ _ (t.wave _ (fix a) x.sym)
  rw [fix,ite_eq_left h.gate]
  exact le_rfl
end Chorus
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Encore.End -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Arrow Housing

namespace Chorus
variable {q} {p : t.Price r} {F : t.Frame r} (k : q.Chorus p F)

open Mark

abbrev Lot (q : Play t r) (c : Ctx (Names t r)) :=
  (t.lab r).Batch (fun i : c.I => Kit.st (q.cast.packet (.key (.mark (c.slot i)))).desk.2)

section
open Lyric (Col ctx)

variable {a b c d : t.stock.Table}

include k

lemma echo (L : Lyric (t.S r)) (X Y : t.Mark)
    (ha : Gate t.stock a) (hb : Gate t.stock b) (hc : Gate t.stock c) (hd : Gate t.stock d)
    (err : ℝ) (play : ∀ s (dis : Disjoint F.τ.roots s)
      (x : q.roleSeat X) (y : q.roleSeat Y) (hx : x.root ∈ s) (hy : y.root ∈ s),
      (k.sing dis Y y hy + (k.band dis).response L a b c d (k.sing dis X x hx)).H +
        6*t.s^5 ≤ (t.lyr r p).rate Y + err) :
    L.Echo (t.lyr r p) err X Y (gate a) (gate b) (gate c) (gate d) := by
  let row := ctx (t.S r) (Col.tuple X Y (gate a) (gate b) (gate c) (gate d))
  obtain ⟨z,dis⟩ : ∃ z : Lot q row, Disjoint F.τ.roots z.roots := Batch.exists_fresh _ _
  let w (i) := k.sing dis (row.slot i) (z.seat i) (z.mem i)
  have len : row.size ≤ t.I.M^5 := by
    change Fintype.card Col ≤ _
    rw [show Fintype.card Col = 6 by decide]
    exact t.I.menu_bound (le_trans (by decide) t.I.M_lower)
  unfold Lyric.Echo Lyric.ent
  rw [k.ent row len z dis]
  change (Band.render L (w .x) (w .y) (w .a) (w .b) (w .c) (w .d)).H ≤ _
  let g (a) (i) := (k.band dis).graph a (w i).fst
  rw [show w .a = g a .a from k.sing_graph dis ha (z.seat .a) _,
      show w .b = g b .b from k.sing_graph dis hb (z.seat .b) _,
      show w .c = g c .c from k.sing_graph dis hc (z.seat .c) _,
      show w .d = g d .d from k.sing_graph dis hd (z.seat .d) _]
  apply ((k.band dis).render_cap L ha hb hc hd _ _ _ _ _ _).trans
  rw [add_assoc,add_assoc]
  exact add_le_add le_rfl (play _ dis (z.seat .x) (z.seat .y) (z.mem .x) (z.mem .y))

lemma quiet (L : Lyric (t.S r)) (X Y : t.Mark)
    (ha : Gate t.stock a) (hb : Gate t.stock b) (hc : Gate t.stock c) (hd : Gate t.stock d)
    (play : ∀ {F : t.Frame r} (o : F.Band), o.Quiet L a b c d) :
    L.Echo (t.lyr r p) t.s X Y (gate a) (gate b) (gate c) (gate d) := by
  apply k.echo L X Y ha hb hc hd
  intro s dis x y hx hy
  rw [← k.rate dis Y y hy]
  apply (add_le_add ((Track.triangle ..).trans
    (add_le_add le_rfl (play (k.band dis) _))) le_rfl).trans
  rw [add_assoc]
  exact add_le_add le_rfl (by linarith only [t.spow (by decide : 2≤5),t.scut (by decide : 1<2) (by norm_num : (7:ℝ) ≤ 1000000)])

end

include k

theorem voice [WAPI] [PrismAPI] (h : t.toTheater.House) : t.Voice r p where
  graph _ := k.graph
  active _ _ := k.active (h.atSpace _)
  playAdd _ _ a b c := k.quiet _ _ _ a b c a (fun o => o.quiet_add)
  lane _ L a := k.quiet _ _ _ a a a a (fun o => o.quiet_lane L)
  post _ _ s a b := k.quiet _ _ _ a b a a (fun o => o.quiet_post s)
  pre _ _ s b a := k.quiet _ _ _ a b a a (fun o => o.quiet_pre s)
  missing _ a m := k.quiet _ _ _ a a a a (fun o => o.quiet_missing m)
  square _ _ _ _ a b c d eq := k.quiet _ _ _ a b c d (fun o => o.quiet_square a b c d eq)
  keeps _ a u _ lim := by
    apply k.echo _ _ _ a a a a
    intro s dis x y hx hy
    rw [Band.response_mask,← add_assoc,add_sub_cancel]
    apply (add_le_add (Poster.fee h.estate
      (poster_play h.estate (k.sealed dis h.estate u x hx) (k.band dis) a)
      (k.sealed dis h.estate u y hy) lim) le_rfl).trans
    rw [add_assoc]
    exact add_le_add le_rfl (by 
      have a := (pow_le_of_le_one t.eps_pos.le t.eps1 (by decide : (16:ℕ) ≠ 0)).trans (t.eps_hi (by decide : 2≤1000000))
      linarith only [a, t.spow (by decide : 2≤5),t.scut (by decide : 1<2) (by norm_num : (7:ℝ) ≤ 1000000)])
  keepsSlot s hs u b lim := by
    let c := Ctx.single (Names t r) (mask (some u))
    have len : (c.prod c).size ≤ t.I.M^5 := by
      change Fintype.card (Unit ⊕ Unit) ≤ _
      rw [Fintype.card_sum,Fintype.card_unit]
      exact t.I.menu_bound t.I.two_le_M
    obtain ⟨z,d⟩ : ∃ z : Lot q (c.prod c), Disjoint F.τ.roots z.roots :=
      Batch.exists_fresh _ _
    dsimp only [PlainSum]
    rw [k.ent _ len z d]
    exact (Poster.fee h.estate
      (poster_slot (k.sealed d h.estate u (z.seat (.inl ())) (z.mem _)) hs)
      (k.sealed d h.estate u (z.seat (.inr ())) (z.mem _)) lim).trans
        (add_le_add le_rfl (by exact (pow_le_of_le_one t.eps_pos.le t.eps1 (by decide)).trans t.eps_le_s))
end Chorus
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Trip.Cash -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

variable (m : q.cast.Meets)
open OAI.NumberTheory.EllipticRank.Inv

lemma cost {F : t.Frame r} {a : Shape (t.g r)} {x : F.Track a} {p}
    (l : Matched x p) : p.ht ≤ (q.trip m).spent F.τ := by
  apply le_sub_iff_add_le.mpr
  change p.ht + ∑ v : t.retain, wt t.K * F.τ.earned v.val ≤ _
  rw [← Finset.mul_sum,Finset.sum_coe_sort]
  exact l.cost t.retain

def Soft (d : Coupon (t.cat r) t.roll) := ∀ i, t.plain r (d.noise.slots.slot i)

lemma soft {d} (h : q.cast.Accept d) : Soft d := by
  cases h with
  | award => exact fun _ => trivial
  | pad => exact nofun

variable (d : Coupon (t.cat r) t.roll) (s : Soft d)
include s

lemma listen_msg (z : (q.trip m).Fresh d.noise.slots) (w) :
    (q.trip m).label d.noise.ctx z w = q.supplier.msg d (z.sym w) :=
  congrArg d.noise.ctx.symbols.symm
    (funext fun i => congrFun (q.plain (s i) (z.seat i)) w)

lemma point_cash {F : t.Frame r} (x : F.Track d.src)
    (z : (q.trip m).Fresh d.noise.slots) (fresh : Disjoint F.τ.roots z.roots)
    {p} (l : Matched x p) (i) :
    (q.supplier.invoice d).ask i p ≤
      (F.τ.enlarge z.roots).H (F.deck + tap z.sym)
        (fun w r => d.test i (x.sig w r, (q.trip m).label d.noise.ctx z w r)) := by
  let b := q.supplier.bill d
  let w : b.Screen := z
  simp only [q.listen_msg m d s]
  change b.receipt.ask i p ≤
      (F.τ.enlarge z.roots).H _ (fun u => b.eat i (x.sig u,w.fog u))
  rw [← Hw_batch z F.good fresh ((left_Lw x.live).map₂ (right_Lw w.display.live)
      (fun u v => b.eat i (u,v))), Receipt.ask,← b.eat_deck]
  exact l.fee w.display fresh _

omit s in
private lemma settle {L H c u v S fee spent : ℝ} (nn : 0 ≤ 2*L)
    (h : -c + L*H - 2*L*u ≤ S + fee) (e : u ≤ v) (p : c ≤ spent) :
    L*H - 2*L*v - S - fee ≤ spent := by
  linarith only [h,p,mul_le_mul_of_nonneg_left e nn]

lemma pay {fee}
    (h : ∀ p, (q.supplier.invoice d).score p ≤ d.S + fee)
    (F : t.Frame r) :
    (q.trip m).Pay F.τ F.deck d fee := by
  intro f tune live z fresh
  let x : F.Track d.src := ⟨f,tune,live⟩
  obtain ⟨p,l⟩ := Matched.obtain x
  have i := h p
  rw [Receipt.score,l.entropy] at i
  exact settle (L := t.I.L) (by exact t.L20) i
    (Finset.expect_le_expect fun _ _ => q.point_cash m d s x z fresh l _)
    (q.cost m l)

omit s

lemma pay_lot [WAPI] [PrismAPI] (h : t.toTheater.House)
    (l : SlotList (Coupon (t.cat r) t.roll)) (good : l.All q.cast.Accept)
    (len : (l.size : ℝ) ≤ t.I.H)
    (F : t.Frame r) :
    (q.trip m).Pay F.τ F.deck (Coupon.pi l.slot)
      (l.total fun d => t.I.fee d.src.vol) :=
  q.pay m (Coupon.pi l.slot) (fun i => q.soft (good i.1) i.2)
    (q.supplier.ledger h.rolling h.social l.slot (by exact_mod_cast len)
      (fun j => q.honors (good j))) F
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Trip.Steady -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

private lemma clean4 {E : LEX.Env} {A B C D}
    {a : Station E.C A} {b : Station E.C B} {c : Station E.C C}
    (w : E.Root) (x : E.Seat a) (y : E.Seat b) (z : E.Seat c)
    (n : [w,x.root,y.root,z.root].Nodup)
    {f : E.Ω → D} (l : L₀ {w,x.root,y.root,z.root} f) :
    (start {w,x.root,y.root,z.root}).H
      (tap w.sym + tap x.sym + tap y.sym + tap z.sym) f = H₀ {w,x.root,y.root,z.root} f := by
  let s := ({w,x.root,y.root,z.root} : Finset _)
  have e : rootsTest s 0 =
      tap w.sym + tap x.root.sym + tap y.root.sym + tap z.root.sym := by
    simp at n
    unfold s
    rw [rootsTest_insert,rootsTest_insert,rootsTest_insert,rootsTest_singleton]
    · abel
    all_goals simp; tauto
  let t := tap w.sym + tap x.sym + tap y.sym + tap z.sym
  have a : (start s).Knows t (rootsTest s 0) :=
    .le (e.symm ▸ add_le_add (add_le_add (add_le_add le_rfl (x.from_root _))
      (y.from_root _)) (z.from_root _))
  have b : (start s).Knows (rootsTest s 0) t :=
    .le (e.symm ▸ add_le_add (add_le_add (add_le_add le_rfl (x.to_root _))
      (y.to_root _)) (z.to_root _))
  have h := good_roots s 0
  exact (H_congr h (h.transfer a b) l b a).symm

set_option maxHeartbeats 400000 in
lemma absorb [WAPI] [PrismAPI] (h : t.toTheater.House)
    (k) (x z : q.Seat (.key k)) (f : t.Motor r)
    (n : [y t r,x.root,z.root,f.root].Nodup) :
    (start {y t r,x.root,z.root,f.root}).H (tap (y t r).sym + tap x.sym + tap z.sym + tap f.sym)
      (@Sub.sub (t.Ω r → ((t.cat r).shape k).Label) _ (q.issue (.key k) x)
        (t.pass f ((t.cat r).shape k) (q.issue (.key k) z)))
      ≤ q.cast.rate (.key k) + t.I.dust := by
  let s : Finset _ := {y t r,x.root,z.root,f.root}
  have mx : x.root ∈ s := by simp [s]
  have mz : z.root ∈ s := by simp [s]
  have mf : f.root ∈ s := by simp [s]
  by_cases p : t.plain r (.key k)
  · rw [q.plain p,q.plain p]
    let u : t.Ω r → ((t.cat r).shape k).Label := Player.note x
    let v : t.Ω r → ((t.cat r).shape k).Label := t.pass f ((t.cat r).shape k) (Player.note z)
    change (start s).H (tap (y t r).sym + tap x.sym + tap z.sym + tap f.sym)
      (u - v) ≤ q.cast.rate (.key k) + t.I.dust
    rw [sub_eq_add_neg]
    let w : Hinge (q.supplier k) :=
      ⟨z,x,f,by simp at n; exact Ne.symm n.2.1.1, by simp at n; exact n.2.2,
        by simp at n; exact n.2.1.2, false⟩
    have e : w.roots ⊆ s := Finset.union_subset (Finset.union_subset
      (Finset.singleton_subset_iff.mpr mz) (Finset.singleton_subset_iff.mpr mx))
      (Finset.singleton_subset_iff.mpr mf)
    exact le_trans ((clean4 _ x z f n (L₀_sub e w.z.live)).trans
      (H₀_subset e w.z.live)).le (sub_le_iff_le_add'.mp (q.steady h p w))
  obtain ⟨a,rfl⟩ := loud_key p
  change GateSeat t r at x z
  let o : (t.clean r s).Band := ⟨horn t r,L₀_mem _ (show y t r ∈ s by simp [s])⟩
  let g : (t.clean r s).Gear := ⟨f,L₀_mem _ mf⟩
  let d := o.graph (fix a) (x.sing mx) - g.go (o.graph (fix a) (z.sing mz))
  rw [(q.quality h.rolling).gate_rate]
  exact (clean4 _ x z f n d.live).le.trans (o.absorb g (fixed a) _ _)
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Trip.Ready -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

theorem ready [WAPI] [PrismAPI] (h : t.toTheater.House) (m) : (q.trip m).Ready where
  weights _ := rfl
  works := t.works r
  forward := t.forward r
  active := t.active r (h.atSpace r)
  y_ht := (horn t r).ht.trans (t.pump_height r)
  leak_nn := leak_nn t
  cost s := (packet_ht r (q.cast.packet s)).le
  rate s := packet_rate r (q.cast.packet s)
  issue_typed := q.issue_typed
  issue_perm := q.issue_perm
  issue_raw := q.issue_raw
  issue_live := q.issue_live
  issue_price s x d τ :=
    (q.issue_fee s x d 0 τ).mono (by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (t.leak_small.trans
        (show t.s^5 ≤ t.I.dust from by exact (t.spow1 (by decide)).trans (by simpa using t.sH (by decide : 1≤10000)))) (abs_nonneg _))
  issue_leak s x τ := (q.issue_fee s x 0 (-1) τ).mono (by simp; exact le_rfl)
  absorb := q.absorb h
  cash l good len _ _ _ _ g := q.pay_lot m h l good len ⟨_,_,g⟩
end Script.Play
end OAI.NumberTheory.EllipticRank.Gate
end
end
