import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase19
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase20
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Logic.Equiv.Fintype

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Short -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B : Type} {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι}
variable {d : Station C α} {u : Config S K α} {k l : Sector ι}

/-- Given full datum at some cost, transmit also its reduction at an
apex for the mass cost minus a rise rebate. -/
lemma together {f : α → A} {g : α → B} (e : ∀ x y, f x = f y → g x = g y)
    (h : Hue a d k g)
    {c : ℝ} (i : Offer (cold d) 0 (tap a f p) c)
    {L} (lg : rangeLog g ≤ L)
    {z : ℝ} (hz : 0 ≤ z) (top : ∀ s ∈ k, p (dir s) ≤ z) :
    d.reel.price .cold (tap a f p + tap a g (z • coord none)) ≤
      c + (z * k.mass - rise k p) * L := by
  let q : Face ι := z • coord none
  have later : Offer (cold d) (0 + tap a f p) (tap a g q) ((z * k.mass - rise k p) * L) := by
    apply (offer_sharp h.faces (Finset.insert_nonempty p {0})
      (Finset.subset_insert q _) (Finset.mem_insert_self ..) ?_).weaken
    · simp only [faceTop_sup (Finset.insert_nonempty ..),
        Finset.sup'_insert (Finset.insert_nonempty ..),
        Finset.sup'_insert (Finset.singleton_nonempty _),
        Finset.sup'_singleton, zero_apply]
      rw [setIntegral_congr_fun k.compact.measurableSet
        (g := fun s => z - max (p (dir s)) 0) (fun s m => by
          rw [show q (dir s) = z by simp [q], sup_eq_left.mpr (sup_le (top s m) hz)])]
      apply (mul_le_mul_of_nonneg_left lg (setIntegral_nonneg k.compact.measurableSet
        (fun s m => sub_nonneg.mpr (max_le (top s m) hz)))).trans
      rw [integral_sub (integrable_const _)
        ((show Continuous (fun s => max (p (dir s)) 0) from (p.continuous.comp continuous_dir).max continuous_const).continuousOn.integrableOn_compact
          k.compact), setIntegral_const, smul_eq_mul, mul_comm _ z]
      exact le_rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl|rfl)
      · exact (Offer.read holds_record.add_left).by_eq e
      · exact Offer.base
  have j := i.step later
  have t := j.cost good_zero
  rw [zero_add,cold_q _ j.good, cold_q _ good_zero,d.ready.roll.cold_zero,zero_add] at t
  exact t

lemma Hue.offer {f : α → A} (h : Hue a d k f) (p) {L} (lg : rangeLog f ≤ L) :
    Offer (cold d) u (tap a f p) (rise k p * L) := by
  refine (Offer.base.copy p).weaken ?_
  rw [zero_add, sub_zero]
  exact (h.solo_le_rise p).trans (mul_le_mul_of_nonneg_left lg (rise_nonneg ..))

/-- Information cheap on one side, plus a main term; transmit a
small increase in alphabet-size. -/
structure Tilt (a : Chart S ι) (d : Station C α) (k : Sector ι)
    (r : α → A) (L H : ℝ) (q : Face ι) : Prop where
  via :
    ∃ (l : Sector ι), l.carrier ⊆ side q ∧
    ∃ (U V : Type) (u : α → U) (v : α → V),
      Hue a d l u ∧ rangeLog u ≤ L ∧
      Hue a d k v ∧ rangeLog v ≤ L + 2/H^2 ∧
      ∀ x y, u x = u y → v x = v y → r x = r y

variable {r : α → A} {L H : ℝ}

def spillage (L H : ℝ) := (2 * L + 8) / H

lemma Tilt.offer (hq : Tilt a d k r L H q) (hl : 0 ≤ L) (hh : 1 ≤ H)
    {t : ℝ} (ht : 0 ≤ t) (size : t * ‖dual ι q‖ = H)
    (e : p = t • q + coord none) :
    Offer (cold d) u (tap a r p) (rise k p * L + spillage L H) := by
  obtain ⟨l,m,_,_,_,_,i,o,j,s,b⟩ := hq.via
  refine ((i.offer p o).fetch₂ (j.offer p s) b).weaken ?_
  have hpos : 0 < H := by positivity
  have vert : ‖dual ι (coord none)‖ = 1 := by simp [Scene.up]
  have big : ‖dual ι (t • q)‖ = H := by rw [map_smul,norm_smul,Real.norm_of_nonneg ht,size]
  have small : rise l p ≤ 2 / H := by
    have sub : l.carrier ⊆ side (t • q) :=
      fun _ x => mul_nonpos_of_nonneg_of_nonpos ht (m x)
    rw [le_div_iff₀ hpos,mul_comm _ H,e,← big]
    exact (rise_quadratic sub (coord none)).trans (by rw [vert]; norm_num)
  have bound : rise k p ≤ 4 * H := by
    apply (rise_le k p).trans
    rw [e,map_add]
    linarith only [norm_add_le (dual ι (t • q)) (dual ι (coord none)), vert, big, hh]
  rw [mul_add, spillage,add_left_comm]
  refine add_le_add le_rfl ((add_le_add
    (mul_le_mul_of_nonneg_right small hl)
    (mul_le_mul_of_nonneg_right bound (by positivity))).trans ?_)
  exact le_of_eq (by field_simp; ring)

lemma short {f : α → B} (e : ∀ x y, r x = r y → f x = f y)
    (h : Hue a d k f) (lg : rangeLog f ≤ L)
    (hl : 0 ≤ L) (hh : 1 ≤ H)
    (ne : q ≠ 0)
    (left : Tilt a d k r L H q) (right : Tilt a d k r L H (-q)) :
    ∃ z : ℝ, 0 ≤ z ∧
      d.reel.price .cold (send 1 r + send z f) ≤
        spillage L H + z * (k.mass * L) := by
  let t := H / ‖dual ι q‖
  have pos : 0 < ‖dual ι q‖ := norm_pos_iff.mpr (by simpa)
  have ht : 0 ≤ t := by unfold t; positivity
  have size : t * ‖dual ι q‖ = H := div_mul_cancel₀ _ pos.ne'
  let p := t • q + coord none
  let s := t • (-q) + coord none
  have high (w : Face ι) : ∀ᶠ z : ℝ in atTop, ∀ u ∈ k, w (dir u) ≤ z := by
    obtain ⟨z,m⟩ := k.compact.bddAbove_image
      (show Continuous (fun u => w (dir u)) from w.continuous.comp continuous_dir).continuousOn
    exact (eventually_ge_atTop z).mono fun _ le u mu => (m ⟨u,mu,rfl⟩).trans le
  obtain ⟨z,hz,m,n⟩ := ((eventually_ge_atTop 0).and ((high p).and (high s))).exists
  refine ⟨z,hz,?_⟩
  have i := together e h (left.offer hl hh ht size rfl) lg hz m
  have j := together e h (right.offer hl hh ht (by simpa using size) rfl) lg hz n
  have v := (cold d).convex (good_record.add good_record) (good_record.add good_record)
    (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    ((mix_tap a r p s).add (.refl (tap a f (z • coord none))))
  rw [cold_q _ (good_record.add good_record),cold_q _ (good_record.add good_record),
    cold_q _ (good_record.add good_record),
    show (1 - (1/2:ℝ)) • p + (1/2:ℝ) • s = (1:ℝ) • coord none by dsimp [p,s]; module] at v
  rw [← show tap (K := K) a r ((1:ℝ) • coord none) = send 1 r by rw [tap,here_vertical],
    ← show tap (K := K) a f (z • coord none) = send z f by rw [tap,here_vertical]]
  apply v.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left i (by norm_num))
    (mul_le_mul_of_nonneg_left j (by norm_num))).trans (le_of_eq (by ring))

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Pivot -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B : Type} {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {x : Station C α} {b : Booth C α} {u : Config S K α} {k l : Sector ι}

lemma rangeLog_nonneg (f : α → A) : 0 ≤ rangeLog f := by
  unfold rangeLog
  cases Nat.card (Set.range f) with
  | zero => simp
  | succ _ => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)

namespace Offer

lemma mix {s c d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Offer b u (tap a f p) c) (j : Offer b u (tap a f q) d) :
    Offer b u (tap a f ((1-s) • p + s • q)) ((1-s)*c + s*d) := by
  refine ⟨good_record, fun {_} hz =>
    (b.convex (hz.add good_record) (hz.add good_record) hs
      (.add (.refl _) (mix_tap ..))).trans ?_⟩
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (h.le hz) (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (j.le hz) hs.1)).trans
  exact le_of_eq (by ring)

lemma mix_free {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Knows b u a f p) (j : Knows b u a f q) :
    Knows b u a f ((1-s) • p + s • q) :=
  (h.mix hs j).weaken (by simp)

lemma discount {c : ℝ} {v : Config S K α} (h : Offer b u v c) (d : ℝ)
    (dec : ∀ e > d, Offer b u v e → ∃ e' < e, Offer b u v e') :
    Offer b u v d := by
  by_cases z : Offer b u v d
  · exact z
  let F := {e | Offer b u v e}
  have bound : d ∈ lowerBounds F :=
    fun e m => le_of_not_gt fun q => z (weaken m q.le)
  have ne : F.Nonempty := ⟨_,h⟩
  have k : Offer b u v (sInf F) := by
    refine of_le_all fun _ j => ?_
    obtain ⟨_,m,lt⟩ := exists_lt_of_csInf_lt ne j
    exact weaken m lt.le
  apply k.weaken
  by_contra! r
  obtain ⟨_,lt,m⟩ := dec _ r k
  exact lt.not_ge (csInf_le ⟨_,bound⟩ m)

private lemma small (tf : Hue a b.x k f) (r : Face ι) (ne : r ≠ 0)
    (m : k.carrier ⊆ side r) (p : Face ι) (e : ℝ) (ep : 0 < e) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, solo b.x a f (r + s • p) < s * e := by
  have pos : 0 < ‖dual ι r‖ := norm_pos_iff.mpr (by simpa)
  have t : Tendsto (fun s => s * (2 * ‖dual ι p‖^2 * rangeLog f)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (2 * ‖dual ι p‖^2 * rangeLog f))
  obtain ⟨s,hs,j⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
    (t.eventually (gt_mem_nhds (mul_pos pos ep)))).exists
  refine ⟨s,hs, lt_of_le_of_lt (tf.solo_le_rise _) ?_⟩
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [← mul_assoc]
  apply lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (rise_quadratic m _) (rangeLog_nonneg f))
  rw [map_smul,norm_smul,Real.norm_of_nonneg hs.1.le]
  convert mul_lt_mul_of_pos_left j hs.1 using 1 <;> ring

variable [AddCommGroup A] {g : α → A}

/-- Two taps of the sum at a displacement pointing towards one sector.
Contract any proposed positive price to tap f alone; a small extra
displacement of f in the return leg costs quadratically. -/
private lemma tilted
    (tf : Hue a b.x k f) (tg : Hue a b.x l g)
    (r : Face ι) (ne : r ≠ 0)
    (kf : k.carrier ⊆ side r) (lg : ∀ s ∈ l, 0 ≤ r (dir s))
    (h : Knows b u a (f+g) p) (j : Knows b u a (f+g) (p+r)) :
    Knows b u a f p := by
  refine (base.copy _).discount _ fun e ep rt => ?_
  obtain ⟨s,hs,low⟩ := small tf r ne kf p e ep
  have o := mix ⟨hs.1.le, hs.2.le⟩ rt base
  rw [smul_zero,add_zero,mul_zero,add_zero] at o
  have t := o.copy (p+r)
  rw [show p + r - (1-s) • p = r + s • p by rw [sub_smul (1:ℝ) s p,one_smul]; abel] at t
  have back := (t.fetch₂ (k := g) j (fun _ _ l m => by
    simpa using congrArg₂ (fun (a b : A) => b-a) l m)).move (q := p) tg
    (fun s m => by rw [add_apply]; exact le_add_of_nonneg_right (lg s m))
  refine ⟨_, ?_, back.fetch₂ h (fun _ _ l m => by
    simpa using congrArg₂ (fun (a b : A) => b-a) l m)⟩
  linarith only [low]

lemma pivot
    (tf : Hue a b.x k f) (tg : Hue a b.x l g)
    (r : Face ι) (ne : r ≠ 0)
    (kf : ∀ s ∈ k, r (dir s) ≤ 0) (lg : ∀ s ∈ l, 0 ≤ r (dir s))
    (h : Knows b u a (f+g) p) :
    Knows b u a f p := by
  obtain ⟨B,bound⟩ := l.compact.bddAbove_image
    (show Continuous (fun s => r (dir s)) from r.continuous.comp continuous_dir).continuousOn
  let w : Face ι := -(max B 0) • coord none
  have w0 (s) : w (dir s) ≤ 0 := by simp [w]
  have lo (v : Face ι)
      (m : ∀ s ∈ k, v (dir s) ≤ 0) (n : ∀ s ∈ l, v (dir s) ≤ 0) :
      Knows b u a (f+g) v :=
    ((tf.knows m).fetch₂ (tg.knows n) (fun _ _ => congrArg₂ (·+·))).weaken (by simp)
  have here := lo w (fun s _ => w0 s) (fun s _ => w0 s)
  have there := lo (w+r)
    (fun s m => by rw [add_apply]; exact add_nonpos (w0 s) (kf s m))
    (fun s m => by simpa [w] using (bound ⟨s,m,rfl⟩).trans (le_max_left B 0))
  have t : Tendsto (fun s => s * solo b.x a f (p-w)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (solo b.x a f (p-w)))
  apply Offer.close t
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have h' := mix_free ⟨hs.1.le,hs.2.le⟩ h there
  rw [smul_add, ← add_assoc] at h'
  have m := tilted tf tg (s • r) (smul_ne_zero hs.1.ne' ne)
    (fun z hz => by
      change (s • r) (dir z) ≤ 0
      simpa using mul_nonpos_of_nonneg_of_nonpos hs.1.le (kf z hz))
    (fun z hz => by simpa using mul_nonneg hs.1.le (lg z hz))
    (mix_free ⟨hs.1.le,hs.2.le⟩ h here) h'
  apply (m.copy p).weaken
  rw [zero_add, show p - ((1-s) • p + s • w) = s • (p-w) by
        rw [sub_smul (1:ℝ) s p,one_smul,smul_sub]; abel,
      solo_smul _ _ _ hs.1.le]

end Offer
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Multi -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Block attachment of many scales to a reel (cf. DeskTheory.Attach). -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

namespace Reel
variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- Attachment on n slow scales, with a final change of port and origin. -/
structure Multi (C : Costs S K) (α β : Type) where
  n : ℕ
  cue : Clock → Shot C α
  depth : Clock → ℝ
  out : α → β

namespace Multi
variable (m : Multi C α β)

/-- Play the attachment before changing port. -/
def pre (x : Reel C Ω α) : Reel C Ω α where
  port := x.port
  shot s := x.shot (drop m.n s) + Shot.pull x.port (m.cue s)

/-- Reel after the attachment and port switch. -/
def emit (x : Reel C Ω α) : Reel C Ω β :=
  (m.pre x).rebase m.out (-m.depth)

def script (s : Clock) : Script S K α :=
  ⟨(m.cue s).cfg, (m.cue s).q, m.depth s⟩

variable {m} {x : Reel C Ω α}

@[simp] lemma emit_port : (m.emit x).port = m.out ∘ x.port := rfl

lemma play (s : Clock) :
    Play x (m.emit x) (m.script s) (drop m.n s) s where
  cfg := by simp [script,emit,pre,shift_shift]
  q := rfl

variable [Finite Ω] [Nonempty Ω]

structure Booked (m : Multi C α β) (x : Reel C Ω α) : Prop where
  stock : x.Stock
  cue : Short m.n m.cue
  depth : Short m.n m.depth
  good (s) : (m.cue s).cfg.Good
  depth_pos {s} : 0 ≤ s → 0 ≤ m.depth s
  depth_add (s t) : m.depth (s+t) = m.depth s + m.depth t
  depth_smul (r : ℝ) (s) : m.depth (r • s) = r * m.depth s
  adv (s t) : (m.cue s).Adv (m.cue t) (m.cue (s+t))
  hom {r : ℝ} : 0 ≤ r → ∀ s, m.cue (r • s) = Shot.scale r (m.cue s)
  onto : Function.Surjective m.out
  held (s) : (m.cue s).cfg.Holds (S.core (m.depth s)) m.out
  capture (a : Clock) :
    Tendsto (fun s => x.price .cold (m.cue (s-a)).cfg - (m.cue (s-a)).q)
      horizon (𝓝 0)

lemma pre_bill (v : Flavor K) (s : Clock) :
    ((m.pre x).shot s).bill v =
      (x.trial (m.cue s).cfg (drop m.n s)).bill v - (m.cue s).q := by
  simp [pre,Shot.bill,sub_add_eq_sub_sub]

namespace Booked
variable (h : m.Booked x)
include h

lemma pre : (m.pre x).Stock where
  light := (h.stock.light.drop m.n).combine h.cue.light (fun u v => u + Shot.pull x.port v)
  valid hs := (h.stock.valid (drop_nonneg _ hs)).add ((good_pull _).mpr (h.good _))

  capture a := by
    refine tendsto_graft (n := m.n) ?_ (h.capture a)
    refine .of_forall fun s => ?_
    refine ((h.stock.roll.tendsto_sub _ (h.good (s-a)) (drop m.n a)).sub_const _).congr fun t => ?_
    have e : m.cue (graft m.n s t - a) = m.cue (s-a) := h.cue _ _ fun i hi =>
      congrArg (· - a i) (graft_lt _ _ _ hi)
    rw [pre_bill,e,drop_sub,drop_graft]
  onto := h.stock.onto
  ported _ hs := (h.stock.ported (drop_nonneg _ hs)).add
  joined := by
    refine ⟨rfl,rfl,fun {s t} hs ht => ?_⟩
    simp only [Multi.pre,drop_add]
    exact (h.stock.joined.adv (drop_nonneg _ hs) (drop_nonneg _ ht)).add
      ((h.adv s t).pull _)
  hom := by
    intro r hr s hs
    simp only [Multi.pre,drop_smul,h.hom hr,h.stock.hom hr (drop_nonneg _ hs),
      Shot.pull_scale,map_add]

lemma emit : (m.emit x).Stock := by
  refine h.pre.rebase h.onto (h.depth.light.map (-·)) ?_
    (fun _ _ => by simp [h.depth_add]; exact add_comm .. ) (fun _ _ => by simp [h.depth_smul])
  intro s _
  have t : ((m.pre x).shot s).cfg.Holds (S.core (m.depth s)) (m.out ∘ x.port) :=
    ((h.held s).pull _).add_left
  simpa [Scene.shift_core] using! t.shift (-m.depth s)

lemma play_graft (s t) :
    Play x (m.emit x) (m.script s) t (graft m.n s t) := by
  simpa only [drop_graft,script,h.cue.graft_eq,h.depth.graft_eq] using
    play (m := m) (x := x) (graft m.n s t)

lemma playable {s} (hs : 0 ≤ s) : OpenScript x (m.emit x) (m.script s) where
  good := h.good s
  pos := h.depth_pos hs
  play ht := ⟨_,graft_nonneg _ hs ht,h.play_graft ..⟩

lemma scripted : Scripted x (m.emit x) m.out where
  port := rfl
  cover ht := ⟨_,h.playable ht,_, drop_nonneg _ ht,play _⟩
  zero := by
    refine ⟨(m.cue 0).cfg,?_⟩
    have p := h.playable (s := (0 : ℝ) • (0 : Clock)) (by simp)
    simpa only [script,h.hom le_rfl,h.depth_smul,Shot.cfg_scale,Shot.q_scale,zero_mul] using p

/-- Compute post-attachment price by a limit. -/
lemma price (v : Flavor K) {T : Config S K β} (hT : T.Good) {r : ℝ}
    (tr : Tendsto (fun s =>
      x.price v ((m.cue s).cfg + pull m.out (shift (m.depth s) T)) - (m.cue s).q)
      horizon (𝓝 r)) :
    (m.emit x).price v T = r := by
  refine tendsto_nhds_unique (h.emit.roll.tendsto v hT) (tendsto_graft (n := m.n) ?_ tr)
  filter_upwards [eventually_ge 0] with s hs
  refine ((h.stock.roll.tendsto v
    ((h.good s).add ((good_pull _).mpr ((good_shift _).mpr hT)))).sub_const _).congr' ?_
  filter_upwards [eventually_ge 0] with t ht
  exact ((h.play_graft s t).bill emit_port h.emit.toPulse (graft_nonneg _ hs ht) v hT).symm

lemma duet {γ : Type} [Finite Ω'] [Nonempty Ω'] {z : Reel C Ω' γ} (hz : z.Ready)
    {s} (hs : 0 ≤ s) (v : Flavor K)
    {T : Config S K (β × γ)} (hT : T.Good) :
    ((m.emit x).prod z).price v T ≤
      (x.prod z).price v (send (m.depth s) Prod.snd + (m.script s).augment m.out T)
      - (m.depth s * z.e + (m.cue s).q) := by
  let p := h.playable hs
  rw [h.stock.roll.move_snd hz (h.depth_pos hs) v (p.good_aug _ hT),sub_add_eq_sub_sub,add_sub_cancel_right]
  exact p.le_duet emit_port h.stock.roll h.emit.roll hz.roll v hT

end Booked
end Multi

end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Glance -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Carrying to a multi-shot. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}
open Spectrum
variable {v : FinPlace K} [World.Rules S v.1]
variable [Finite Ω] [Nonempty Ω]
variable {R : Arena C v.2}

lemma Sees.carries_graft [Finite β]
    {y : Clock → Session S v Ω} {k} {b : Ω → β}
    {u : World S v.1 β} {w : World S v.1 α} (hy : Sees R y k b u)
    (light : Light y) (n : ℕ) {X : Type} {f : α → X} {g : β → X}
    (step : ∀ t u', Sees R (fun s => y (graft n t s)) k b u' → w.Carries f u' g) :
    w.Carries f u g := by
  induction n generalizing y u with
  | zero => exact step 0 u hy
  | succ n ih =>
    exact hy.carries_cons light fun a _ z =>
      ih z (light.partial_left a) (fun t => step (cons a t))

namespace Reel

lemma Multi.Booked.carries
    {m : Multi C α β} {x : Reel C Ω α} (h : m.Booked x)
    {w u} (wx : x.Watches R w) (wy : (m.emit x).Watches R u) :
    w.Carries m.out u id := by
  have := h.emit.finite
  apply wy.carries_graft h.emit.bare_light m.n
  intro t _ z
  refine wx.carries z (g := id) (m := -m.depth t) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id]
  simp only [bare,Multi.emit,Multi.pre,rebase_shot, Pi.neg_apply, h.depth.graft_eq, drop_graft,
    Shot.cfg_shift, Shot.cfg_add, map_add]
  exact ⟨_,rfl⟩

end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Blank -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Hiding the port of a spectator. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Credit
variable {R : Type*} [AddCommMonoid R] {B m : R → ℝ}

/-- Revenue lower bound through a catalyst. Cf. Credit.mono. -/
lemma floor (h : Credit B m) {x} {r} (hB : ∀ z, r + B z ≤ B (x+z)) : r ≤ m x := by
  have g (n : ℕ) (z : R) : n*r + m z ≤ B (n • x + z) := by
    induction n with
    | zero => simpa using h.le z
    | succ n ih =>
      rw [succ_nsmul', add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _) r, add_assoc]
      exact (add_le_add le_rfl ih).trans (hB _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,z,pos,t⟩ := h.tight x ε hε
  exact le_of_mul_le_mul_left (le_of_add_le_add_right ((g n z).trans t.le))
    (Nat.cast_pos.mpr pos)

end Credit

namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}

lemma Roll.right_price (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : Config S K β} (g : T.Good) :
    (x.prod y).price v (pull Prod.snd T) = x.price v 0 + y.price v T := by
  simpa [Config.prod] using hx.price_prod hy v good_zero g

lemma Roll.budget_void [Unique α] (hx : x.Roll) (hy : y.Roll) :
    x.pot 0 + y.budget ≤ (x.prod y).budget := by
  apply le_budget
  intro T g
  let u (b : β) := ((default : α),b)
  have eu : pull Prod.snd (pull u T) = T := by
    rw [pull_pull, show u ∘ Prod.snd = id by ext b; exact Subsingleton.elim ..; rfl, pull_id]
  have k := (good_pull u).mpr g
  apply le_pot
  intro s
  have eq : (x.prod y).profile T = x.profile 0 + y.profile (pull u T) := by
    funext v
    simpa only [eu] using! hx.right_price hy v k
  rw [eq,flux_add]
  exact add_le_add (hx.pot_le good_zero _) ((hy.budget_le k).trans (hy.pot_le k _))

lemma Ready.ht_void [Unique α] (hx : x.Ready) : hx.ht = 0 := by
  apply le_antisymm _ hx.ht_nonneg
  apply sub_nonpos.mpr
  apply Classes.credit.floor
  intro z
  obtain ⟨_,rfl⟩ := Classes.exists_rep z
  rename_i b
  exact hx.roll.budget_void b.st.ready.roll

/-- Replacing port without changing base shots. -/
def screen (x : Reel C Ω α) (f : α → β) : Reel C Ω β :=
  ⟨x.shot, f ∘ x.port⟩

def blank (x : Reel C Ω α) := x.screen (fun _ => ())

lemma Stock.blank (hx : x.Stock) : x.blank.Ready := by
  let f : α → Unit := fun _ => ()
  let d (a : ℝ) : Clock → ℝ := fun _ => -a
  have ex : x.rebase f (d 0) = x.blank := by
    apply Reel.ext
    · funext s; simp [d, Reel.blank, screen]
    · rfl
  have onto : Function.Surjective f :=
    fun _ => ⟨x.port Classical.ofNonempty,rfl⟩
  have h : Rail x.blank (fun a => x.rebase f (d a)) 0 := by
    rw [← ex]
    exact hx.rail.rebase onto d (fun _ => .const _)
      (fun _ _ _ _ _ _ => Subsingleton.elim ..)
      (fun _ _ _ _ => neg_add ..)
      (fun _ _ _ => (mul_neg ..).symm)
  have m : Mobile x.blank (fun a => x.rebase f (d a)) 0 := by
    refine ⟨h,fun _ => .of_forall fun _ => ?_⟩
    exact (RD.holds (fun _ _ _ => Subsingleton.elim ..)).cert
  exact m.ready fun _ _ ne => (ne rfl).elim

/-- Same increment prices. -/
structure Echo (x : Reel C Ω α) (y : Reel C Ω' α) : Prop where
  left : x.Ready
  right : y.Ready
  height : left.ht ≤ right.ht
  up (v : Flavor K) {T : Config S K α} (g : T.Good) :
    x.up v T = y.up v T
  joint {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ}
    (hz : z.Roll) {T : Config S K (α × γ)} (g : T.Good) :
    (x.prod z).price .cold T = (y.prod z).price .cold T

lemma Iso.echo {Γ δ : Type} [Finite Γ] [Nonempty Γ]
    {z : Reel C Γ δ} {e E}
    (i : z.Iso (x.prod y) e E) (hx : x.Stock) (hy : y.Ready) :
    (z.screen (Prod.snd ∘ e)).Echo y := by
  let u := z.screen (Prod.snd ∘ e)
  let j : u.Iso (x.blank.prod y) (Equiv.punitProd β).symm E :=
    ⟨i.shot, by
      funext a
      have h := congrArg Prod.snd (i.comm a)
      exact Prod.ext rfl h⟩
  have h := hx.blank.prod hy
  have r := j.ready h
  refine ⟨r,hy,?_,?_,?_⟩
  · rw [r.ht_iso h j]
    exact (hx.blank.ht_prod hy).trans (by rw [hx.blank.ht_void,zero_add])

  · intro v T g
    have p := j.symm.up r.roll v g
    refine p.symm.trans ?_
    unfold Reel.up
    change (x.blank.prod y).price v (pull Prod.snd T) - _ = _
    rw [hx.blank.roll.right_price hy.roll v g,hx.blank.roll.base_prod hy.roll]
    ring
  · intro Ω'' γ _ _ z hz T g
    have k := (j.prod (Iso.refl z)).trans (prod_assoc_iso ..)
    refine (k.symm.price (r.roll.prod hz) .cold g).symm.trans ?_
    change (x.blank.prod _).price _ (pull Prod.snd T) = _
    rw [hx.blank.roll.right_price (hy.roll.prod hz) _ g,hx.blank.roll.cold_zero,zero_add]

lemma price_screen {f : α → β} (hx : x.Roll) (hy : (x.screen f).Roll)
    (v : Flavor K) {T : Config S K β} (g : T.Good) :
    (x.screen f).price v T = x.price v (pull f T) := by
  refine tendsto_nhds_unique (hy.tendsto v g)
    ((hx.tendsto v ((good_pull f).mpr g)).congr fun s => ?_)
  simp [Shot.bill,pull_pull,screen]

end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Env -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

/-- The price system and menu of splitting declarations. -/
structure Env where
  K : Type
  [field : Field K]
  [num : NumberField K]
  S : Scene
  C : Config.Costs S K
  kit : Kit C
  /-- Unit of depth. -/
  D : ℝ
  D_pos : 0 < D
  /-- Unit of price. -/
  Z : ℝ
  Z_pos : 0 < Z
  Kind : Type
  Arg : Kind → Type
  Pad : Kind → Type
  pad (k : Kind) : Station C (Pad k)
  Out : Kind → Type
  residual (k : Kind) : Arg k → Pad k → Out k

instance (x : Env) : Field x.K := x.field
instance (x : Env) : NumberField x.K := x.num

namespace Env
variable (E : Env)

abbrev Place := FinPlace E.K
abbrev Mode := Option E.Place
abbrev port (v : E.Mode) := DeskTheory.ports E.S v

abbrev P := E.kit.setup
abbrev flow := E.kit.flow

instance (k : E.Kind) : Nonempty (E.Pad k) := (E.pad k).nonempty
instance (k : E.Kind) : Finite (E.Pad k) := (E.pad k).finite

/-- Palette of ordinary desks. -/
structure Color where
  n : ℕ
  h : ℕ
  reel : Reel E.C (Fin (h + 1)) (Fin (n + 1))
  ready : reel.Ready

variable {E}

abbrev Color.Sym (c : E.Color) := Fin (c.n + 1)

def Color.st (c : E.Color) : Station E.C c.Sym := c.ready.box

variable (E)

/-- Non-declaration input spots. -/
structure Root where
  color : E.Color
  index : ℕ

theorem Root.ext {E : Env} {x y : Root E}
    (h1 : x.color = y.color) (h2 : x.index = y.index) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

variable {E}

abbrev Root.Sym (r : E.Root) := r.color.Sym

abbrev Root.st (r : E.Root) : Station E.C r.Sym := r.color.st

/-! ## Universal product

Level-recursive key form for splits by extensional argument equality.
A split uses the first level that works.
Include all possible keys, not restricting here to finite dependence
or legal applicability.
-/

/-- Key names at level n, by their function arguments. -/
def Name (E : Env) (n : ℕ) (k : E.Kind) : Type :=
  ((∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)) → E.Arg k
termination_by n
decreasing_by exact Fin.isLt i

/-- Lower level data. -/
abbrev Levels (E : Env) (n : ℕ) :=
  (∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)

def Name.equiv (n : ℕ) (k : E.Kind) : E.Name n k ≃ (E.Levels n → E.Arg k) :=
  Equiv.cast (by rw [Env.Name])

/-- A potential splitting declaration. -/
structure Key (E : Env) where
  n : ℕ
  kind : E.Kind
  name : E.Name n kind

/-- All spots: roots and keys. -/
inductive Spot (E : Env)
  | root (r : E.Root)
  | key (a : E.Key)

namespace Spot

def level : E.Spot → ℕ
  | root _ => 0
  | key a => a.n + 1

abbrev Sym : E.Spot → Type
  | root r => r.Sym
  | key a => E.Pad a.kind

def st : (p : E.Spot) → Station E.C p.Sym
  | root r => r.st
  | key a => E.pad a.kind

abbrev bundle (p : E.Spot) : E.flow.Desk := ⟨p.Sym, E.kit.box p.st⟩

instance (p : E.Spot) : Nonempty p.Sym := p.st.nonempty
instance (p : E.Spot) : Finite p.Sym := p.st.finite

end Spot

/-- Universal signal domain. -/
def Ω (E : Env) := ∀ p : E.Spot, p.Sym

instance : Nonempty E.Ω := inferInstanceAs (Nonempty (∀ p : E.Spot, p.Sym))

def Spot.sym (p : E.Spot) (ω : E.Ω) : p.Sym := ω p

def Root.sym (r : E.Root) : E.Ω → r.Sym := (Spot.root r).sym

def Key.pad (a : E.Key) : E.Ω → E.Pad a.kind := (Spot.key a).sym

def levels (n : ℕ) (ω : E.Ω) : E.Levels n :=
  ⟨fun r => r.sym ω, fun i k name => ω (.key ⟨i,k,name⟩)⟩

def Key.arg (a : E.Key) : E.Ω → E.Arg a.kind :=
  Name.equiv _ _ a.name ∘ levels _

def Key.res (a : E.Key) (ω : E.Ω) : E.Out a.kind :=
  E.residual _ (a.arg ω) (a.pad ω)

/-- Eligible to furnish a split signal at argument f (argument nonconstant,
minimal possible level). Not requiring legality yet. -/
def First {k : E.Kind} (f : E.Ω → E.Arg k) (n : ℕ) (name : E.Name n k) : Prop :=
  (∃ x y, f x ≠ f y) ∧
  (Key.mk n k name).arg = f ∧
  ∀ m (b : E.Name m k), (Key.mk m k b).arg = f → n ≤ m

open Classical in
/-- The canonical split pad. Returns a constant in the absence of a `First` name.
In particular returns a constant for constant f. -/
def split (E : Env) (k : E.Kind) (f : E.Ω → E.Arg k) : E.Ω → E.Pad k :=
  if h : ∃ n, ∃ a, First f n a then (Key.mk h.choose k h.choose_spec.choose).pad
  else fun _ ↦ Classical.ofNonempty

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Support -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Finite and certified support for LEX signals. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

abbrev Chart (E : Env) := Finset E.Spot

/-- Ordinary dependence on spots, not closing under split arguments. -/
def Uses (s : Set E.Spot) {A : Type} (f : E.Ω → A) : Prop :=
  ∀ ⦃x y⦄, (∀ p ∈ s, p.sym x = p.sym y) → f x = f y

namespace Chart

def ctx (c : E.Chart) : Ctx E.flow :=
  .ofFamily fun p : c => p.val.bundle

def read (c : E.Chart) (ω : E.Ω) : c.ctx.Ω :=
  fun p => ω p

open Classical in
/-- Fill in default values outside the chart. -/
def emb (c : E.Chart) (x : c.ctx.Ω) : E.Ω :=
  fun p => if h : p ∈ c then x ⟨p, h⟩ else Classical.ofNonempty

end Chart

/-- Station entropy and height, in our units. -/
def rate (E : Env) {α} (d : Station E.C α) : ℝ := d.reel.e * (E.D / E.Z)
def ht (E : Env) {α} (d : Station E.C α) : ℝ := d.ready.ht / E.Z

def Root.e (r : E.Root) := E.rate r.st
def Root.ht (r : E.Root) := E.ht r.st
def Spot.e (p : E.Spot) := E.rate p.st
def Key.e (a : E.Key) := E.rate (E.pad a.kind)

/-- Certification of a split declaration.

Directly require the two price estimates, on every ordinary chart carrying the
argument and the key. Contexts for recovery include hot probes. Units here
are original (not normalized).
-/
structure Key.Legal (a : E.Key) : Prop where
  nonconst : ∃ x y, a.arg x ≠ a.arg y
  height : (E.pad a.kind).ready.ht = 0
  capacity (c : E.Chart) : Uses c a.arg → Spot.key a ∈ c →
    c.ctx.ent (a.res ∘ c.emb) ≤ (E.pad a.kind).reel.e
  recover (c : E.Chart) : Uses c a.arg → Spot.key a ∈ c →
    ∀ (v : E.Mode) (u d : ℝ) (T : Test (E.port v) c.ctx.Ω),
    c.ctx.Q v (fun _ => u)
      (T + .exact d (a.arg ∘ c.emb) + .exact d (a.res ∘ c.emb) + .exact d (a.pad ∘ c.emb))
      ≤ c.ctx.Q v (fun _ => u) (T + .exact d (a.arg ∘ c.emb) + .exact d (a.res ∘ c.emb))

/-- A chart of legal splits closed under their arguments. -/
def Chart.Sound (c : E.Chart) : Prop :=
  ∀ a, Spot.key a ∈ c → a.Legal ∧ Uses c a.arg

/-- Cofinal sound chart filter. -/
def charts (E : Env) : Filter E.Chart :=
  Filter.map Subtype.val (atTop (α := {c : E.Chart // c.Sound}))

def Chart.Within (c : E.Chart) (s : Set E.Root) : Prop :=
  ∀ r, Spot.root r ∈ c → r ∈ s

/-- A signal supported on roots s via some finitely many legal splits. -/
def On (s : Set E.Root) {A : Type} (f : E.Ω → A) : Prop :=
  ∃ c : E.Chart, c.Sound ∧ c.Within s ∧ Uses c f

def Based (s : Set E.Root) {P : Flow.Ports} (T : Test P E.Ω) : Prop :=
  ∀ r ∈ T, On s r.fn

def Scoped (s : Set E.Spot) {P : Flow.Ports} (T : Test P E.Ω) : Prop :=
  ∀ r ∈ T, Uses s r.fn

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Canvas -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Support and charts API. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open Classical

variable {A B C : Type} {f : E.Ω → A} {g : E.Ω → B}
variable {c d : E.Chart} {p : E.Spot} {a : E.Key} {r : E.Root}
  {s t : Set E.Root} {u v : Set E.Spot} {ι : Type*}

namespace Uses

lemma mono (h : Uses u f) (l : u ⊆ v) : Uses v f :=
  fun _ _ hh ↦ h fun _ hm ↦ hh _ (l hm)

lemma const (x : A) : Uses u (fun _ => x) := fun _ _ _ => rfl

lemma spot (m : p ∈ u) : Uses u p.sym := fun _ _ h => h _ m

lemma root (m : Spot.root r ∈ u) : Uses u r.sym := spot m

lemma pad (m : Spot.key a ∈ u) : Uses u a.pad := spot m

lemma of (h : Uses u f) (k : ∀ x y, f x = f y → g x = g y) : Uses u g :=
  fun x y hh => k x y (h hh)

lemma map (h : Uses u f) (k : A → B) : Uses u (k ∘ f) :=
  h.of fun _ _ e => congrArg k e

lemma map₂ (h : Uses u f) (j : Uses u g) (k : A → B → C) :
    Uses u (fun ω => k (f ω) (g ω)) :=
  fun _ _ hh => congrArg₂ k (h hh) (j hh)

lemma pi {I : Type} {A : I → Type} {f : (i : I) → E.Ω → A i}
    (h : ∀ i, Uses u (f i)) : Uses u (fun ω i => f i ω) :=
  fun _ _ hh => funext fun i => h i hh

lemma inter (h : Uses u f) (j : Uses v f) : Uses (u ∩ v) f := by
  intro x y hh
  let z : E.Ω := fun p => if p ∈ u then x p else y p
  refine (h (y := z) ?_).trans (j ?_)
  · intro p m
    simp [Spot.sym,z,m]
  intro p m
  by_cases hp : p ∈ u
  · simpa [Spot.sym,z,hp] using hh p ⟨hp,m⟩
  · simp [Spot.sym,z,hp]

lemma levels (n) : Uses {p : E.Spot | p.level ≤ n} (Env.levels n) :=
  fun _ _ h => Prod.ext
    (funext fun r => h (.root r) (Nat.zero_le _))
    (funext fun _ => funext fun _ => funext fun _ => h (.key ⟨_,_,_⟩) (Fin.isLt _))

lemma arg (a : E.Key) : Uses {p : E.Spot | p.level ≤ a.n} a.arg :=
  (levels _).map _

lemma level (h : Uses u a.arg) (k : ∀ p ∈ u, p.level ≤ a.n → p ∈ v) :
    Uses v a.arg :=
  (h.inter (arg a)).mono fun p m => k p m.1 m.2

lemma res (h : Uses u a.arg) (m : Spot.key a ∈ u) : Uses u a.res :=
  h.map₂ (pad m) _

end Uses

namespace Chart

lemma emb_at (m : p ∈ c) (x) : p.sym (c.emb x) = x ⟨p,m⟩ :=
  dite_eq_left m

@[simp] lemma read_emb (c : E.Chart) (x) : c.read (c.emb x) = x :=
  funext fun p => emb_at p.2 _

lemma uses_read (c : E.Chart) : Uses c c.read :=
  fun _ _ h => funext fun p => h _ p.2

lemma sound_empty : Sound (∅ : E.Chart) := by simp [Sound]
lemma within_empty : Within ∅ s := by simp [Within]

lemma Sound.union (h : c.Sound) (j : d.Sound) : Sound (c ∪ d) := by
  intro a m
  rcases Finset.mem_union.mp m with l|r
  · exact ⟨(h _ l).1, (h _ l).2.mono (Finset.subset_union_left)⟩
  · exact ⟨(j _ r).1, (j _ r).2.mono (Finset.subset_union_right)⟩

lemma Within.union (h : c.Within s) (j : d.Within s) : Within (c ∪ d) s :=
  fun _ m => (Finset.mem_union.mp m).elim (h _) (j _)

lemma Within.mono (h : c.Within s) (l : s ⊆ t) : c.Within t :=
  fun _ m => l (h _ m)

lemma Within.down (h : d.Within s) (l : c ⊆ d) : c.Within s :=
  fun _ m => h _ (l m)

lemma Sound.inter (h : c.Sound) (j : d.Sound) : Sound (c ∩ d) := by
  intro a m
  obtain ⟨l,r⟩ := Finset.mem_inter.mp m
  exact ⟨(h _ l).1, by rw [Finset.coe_inter]; exact (h _ l).2.inter (j _ r).2⟩

lemma Sound.root_of_nonempty (h : c.Sound) (m : c.Nonempty) :
    ∃ r, Spot.root r ∈ c := by
  obtain ⟨p, mp, hp⟩ := Finset.exists_min_image c Spot.level m
  cases p with
  | root r => exact ⟨r,mp⟩
  | key a =>
    obtain ⟨leg,u⟩ := h a mp
    obtain ⟨x,y,n⟩ := leg.nonconst
    have : Uses ∅ a.arg := u.level fun p pq l => (Nat.not_lt.mpr l (by
      show a.n < p.level
      exact hp _ pq)).elim
    exact (n (this (by simp))).elim

lemma Sound.disjoint (h : c.Sound) (j : d.Sound)
    (hc : c.Within s) (hd : d.Within t) (disj : Disjoint s t) :
    Disjoint c d := by
  refine Finset.disjoint_left.mpr ?_
  intro p m n
  obtain ⟨r,mr⟩ := (h.inter j).root_of_nonempty ⟨p, Finset.mem_inter.mpr ⟨m,n⟩⟩
  exact Set.disjoint_left.mp disj (hc _ (Finset.mem_inter.mp mr).1)
    (hd _ (Finset.mem_inter.mp mr).2)

lemma Sound.sub (h : d.Sound) (sub : c ⊆ d)
    (close : ∀ a, Spot.key a ∈ c → ∀ p ∈ d, p.level ≤ a.n → p ∈ c) :
    c.Sound :=
  fun _ m => ⟨(h _ (sub m)).1, (h _ (sub m)).2.level (close _ m)⟩

lemma Sound.insert_key (h : c.Sound) (leg : a.Legal) (u : Uses c a.arg) :
    Sound (insert (.key a) c) := by
  intro b m
  rcases Finset.mem_insert.mp m with e|l
  · cases e
    exact ⟨leg,u.mono (Finset.subset_insert ..)⟩
  · exact ⟨(h _ l).1, (h _ l).2.mono (Finset.subset_insert ..)⟩

lemma Within.insert_key (h : c.Within s) : Within (insert (.key a) c) s := by
  intro r m
  exact h r (by simpa using m)

/-- Roots-only chart. -/
def roots (s : Finset E.Root) : E.Chart :=
  s.map ⟨Spot.root, fun _ _ e => Spot.root.inj e⟩

@[simp] lemma mem_roots {s : Finset E.Root} : Spot.root r ∈ roots s ↔ r ∈ s := by
  refine ⟨?_, fun h => Finset.mem_map.mpr ⟨r, h, rfl⟩⟩
  intro h
  obtain ⟨r', hr', e⟩ := Finset.mem_map.mp h
  exact Spot.root.inj e ▸ hr'

@[simp] lemma key_notMem_roots {s : Finset E.Root} : Spot.key a ∉ roots s := by
  simp [roots]

lemma sound_roots (s : Finset E.Root) : (roots s).Sound := fun _ m =>
  (key_notMem_roots m).elim

lemma within_roots (s : Finset E.Root) : (roots s).Within s :=
  fun _ m => mem_roots.mp m

end Chart

lemma Uses.emb (h : Uses c f) (x) : f (c.emb (c.read x)) = f x :=
  h fun _ m => c.emb_at m _

lemma Uses.range_emb (h : Uses c f) : Set.range (f ∘ c.emb) = Set.range f :=
  Set.Subset.antisymm (Set.range_comp_subset_range ..)
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,h.emb x⟩)

/-- Sound charts on `s`. -/
def canvas (s : Set E.Root) : Filter E.Chart :=
  Filter.map Subtype.val (atTop (α := {c : E.Chart // c.Sound ∧ c.Within s}))

lemma eventually_canvas :
    ∀ᶠ c : E.Chart in canvas s, c.Sound ∧ c.Within s :=
  eventually_map.mpr (Eventually.of_forall Subtype.property)

lemma Chart.Sound.canvas (h : c.Sound) (w : c.Within s) :
    ∀ᶠ d in Env.canvas s, c ⊆ d :=
  eventually_map.mpr
    (eventually_ge_atTop (⟨c,h,w⟩ : {c : E.Chart // c.Sound ∧ c.Within s}))

instance : (canvas s).NeBot := by
  let C := {c : E.Chart // c.Sound ∧ c.Within s}
  have : Nonempty C := ⟨⟨∅,Chart.sound_empty,Chart.within_empty⟩⟩
  have : IsDirectedOrder C :=
    ⟨fun a b => ⟨⟨a.1 ∪ b.1, a.2.1.union b.2.1, a.2.2.union b.2.2⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  change (Filter.map _ (atTop (α := C))).NeBot
  infer_instance

@[simp] lemma canvas_univ : canvas Set.univ = E.charts := by
  have e : (fun c : E.Chart => c.Sound ∧ c.Within Set.univ) = Chart.Sound := by
    ext; simp [Chart.Within]
  unfold canvas charts
  rw [e]

instance : E.charts.NeBot := canvas_univ ▸ (inferInstance : (canvas Set.univ).NeBot)

lemma eventually_sound : ∀ᶠ c : E.Chart in E.charts, c.Sound :=
  eventually_map.mpr (Eventually.of_forall Subtype.property)

lemma Chart.Sound.charts (h : c.Sound) : ∀ᶠ d in E.charts, c ⊆ d :=
  eventually_map.mpr (eventually_ge_atTop (⟨c,h⟩ : {c : E.Chart // c.Sound}))

namespace On

lemma mono (h : On s f) (l : s ⊆ t) : On t f := by
  obtain ⟨c,a,b,h⟩ := h
  exact ⟨c,a,b.mono l,h⟩

lemma iff_canvas : On s f ↔ ∀ᶠ c : E.Chart in canvas s, Uses c f := by
  constructor
  · rintro ⟨c,a,b,h⟩
    exact (a.canvas b).mono fun _ m => h.mono m
  intro h
  obtain ⟨c,⟨a,b⟩,h⟩ := (eventually_canvas.and h).exists
  exact ⟨c,a,b,h⟩

lemma canvas (h : On s f) : ∀ᶠ c : E.Chart in Env.canvas s, Uses c f := iff_canvas.mp h

lemma charts (h : On s f) : ∀ᶠ c : E.Chart in E.charts, Uses c f := by
  rw [← canvas_univ]
  exact (h.mono (Set.subset_univ _)).canvas

lemma const (x : A) : On s (fun _ => x) :=
  iff_canvas.mpr (.of_forall fun _ => .const x)

lemma root (m : r ∈ s) : On s r.sym :=
  ⟨_,Chart.sound_roots {r}, (Chart.within_roots _).mono (by simpa),
    Uses.root (Chart.mem_roots.mpr (by simp))⟩

lemma of (h : On s f) (k : ∀ x y, f x = f y → g x = g y) : On s g :=
  iff_canvas.mpr (h.canvas.mono fun _ t => t.of k)

lemma map (h : On s f) (k : A → B) : On s (k ∘ f) :=
  h.of fun _ _ e => congrArg k e

lemma map₂ (h : On s f) (j : On s g) (k : A → B → C) :
    On s (fun ω => k (f ω) (g ω)) :=
  iff_canvas.mpr ((h.canvas.and j.canvas).mono fun _ x => x.1.map₂ x.2 k)

lemma pi {I : Type} [Finite I] {A : I → Type} {f : (i : I) → E.Ω → A i}
    (h : ∀ i, On s (f i)) : On s (fun ω i => f i ω) :=
  iff_canvas.mpr ((eventually_all.mpr fun i => (h i).canvas).mono fun _ => Uses.pi)

lemma finite_range (h : On s f) : (Set.range f).Finite := by
  obtain ⟨c,_,_,h⟩ := h
  rw [← h.range_emb]
  exact Set.finite_range _

end On

variable {P : Flow.Ports} {T U : Test P E.Ω} {r' : Read P E.Ω} {d : ℝ}

namespace Scoped

lemma mono (h : Scoped u T) (l : u ⊆ v) : Scoped v T :=
  fun _ m => (h _ m).mono l

@[simp] lemma zero : Scoped u (0 : Test P E.Ω) := by simp [Scoped]

@[simp] lemma singleton_iff : Scoped u {r'} ↔ Uses u r'.fn := by simp [Scoped]

@[simp] lemma exact_iff :
    Scoped u (.exact d f : Test P E.Ω) ↔ Uses u f := singleton_iff

@[simp] lemma probe_iff {p : P.Label} {f : E.Ω → P.Val p} :
    Scoped u (.probe d p f) ↔ Uses u f := singleton_iff

@[simp] lemma add_iff : Scoped u (T + U) ↔ Scoped u T ∧ Scoped u U := by
  simp [Scoped, or_imp, forall_and]

lemma add (h : Scoped u T) (k : Scoped u U) : Scoped u (T + U) := add_iff.mpr ⟨h,k⟩

@[simp] lemma sum_iff {i : Finset ι} {T : ι → Test P E.Ω} :
    Scoped u (∑ j ∈ i, T j) ↔ ∀ j ∈ i, Scoped u (T j) := by
  induction i using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

end Scoped

namespace Based

lemma mono (h : Based s T) (l : s ⊆ t) : Based t T :=
  fun _ m => (h _ m).mono l

@[simp] lemma zero : Based s (0 : Test P E.Ω) := by simp [Based]

@[simp] lemma singleton_iff : Based s {r'} ↔ On s r'.fn := by simp [Based]

@[simp] lemma exact_iff :
    Based s (.exact d f : Test P E.Ω) ↔ On s f := singleton_iff

@[simp] lemma probe_iff {p : P.Label} {f : E.Ω → P.Val p} :
    Based s (.probe d p f) ↔ On s f := singleton_iff

@[simp] lemma add_iff : Based s (T + U) ↔ Based s T ∧ Based s U := by
  simp [Based, or_imp, forall_and]

lemma add (h : Based s T) (k : Based s U) : Based s (T + U) := add_iff.mpr ⟨h,k⟩

@[simp] lemma sum_iff {i : Finset ι} {T : ι → Test P E.Ω} :
    Based s (∑ j ∈ i, T j) ↔ ∀ j ∈ i, Based s (T j) := by
  induction i using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

end Based

namespace Scoped

@[simp] lemma retime_iff {k} : Scoped u (T.retime k) ↔ Scoped u T := by
  simp [Scoped, Read.retime]

lemma pull (h : Uses u f) (T : Test P A) : Scoped u (T.pull f) := by
  intro r m
  obtain ⟨_,_,rfl⟩ := Test.mem_pull.mp m
  exact h.map _

end Scoped

namespace Based

@[simp] lemma retime_iff {k} : Based s (T.retime k) ↔ Based s T := by
  simp [Based, Read.retime]

lemma pull (h : On s f) (T : Test P A) : Based s (T.pull f) := by
  intro r m
  obtain ⟨_,_,rfl⟩ := Test.mem_pull.mp m
  exact h.map _

end Based

lemma Scoped.emb (h : Scoped c T) : (T.pull c.emb).pull c.read = T := by
  induction T using Test.induction with
  | zero => simp
  | step r T ih =>
    rw [Scoped.add_iff, Scoped.singleton_iff] at h
    rw [Test.add_pull, Test.add_pull, ih h.2, Test.singleton_pull, Test.singleton_pull]
    have : (r.pull c.emb).pull c.read = r := by
      change (⟨r.depth,r.band,_⟩ : Read P E.Ω) = _
      exact congrArg (fun f => (⟨r.depth,r.band,f⟩ : Read P E.Ω)) (funext h.1.emb)
    rw [this]

lemma Scoped.can (h : Scoped u T) (k : T.Can r') : Uses u r'.fn := by
  induction k with
  | determined f =>
    exact fun _ _ hh => f fun _ _ _ _ m => h _ m hh
  | givenProbe _ m => have a := h _ m; exact a
  | @subProbe d p f g _ _ i j =>
     change Uses _ f at i
     change Uses _ g at j
     exact i.map₂ j (· - ·)

lemma Scoped.down (h : Scoped u T) (l : U ≤ T) : Scoped u U :=
  fun _ m => h.can (l m)

lemma Based.iff_canvas : Based s T ↔ ∀ᶠ c : E.Chart in canvas s, Scoped c T := by
  induction T using Test.induction with
  | zero => simp
  | step r T ih => simp [eventually_and, ih, On.iff_canvas]

lemma Based.canvas (h : Based s T) : ∀ᶠ c : E.Chart in Env.canvas s, Scoped c T :=
  Based.iff_canvas.mp h

lemma Based.charts (h : Based s T) : ∀ᶠ c : E.Chart in E.charts, Scoped c T := by
  rw [← canvas_univ]
  exact (h.mono (Set.subset_univ _)).canvas

lemma Based.down (h : Based s T) (l : U ≤ T) : Based s U :=
  Based.iff_canvas.mpr (h.canvas.mono fun _ j => j.down l)

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Price -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P : Ports} {Ω : Type}

def stamp (T : Test P Ω) (d : ℝ) : Test P Ω := T.retime (fun _ => d)
def dil (T : Test P Ω) (a : ℝ) : Test P Ω := T.retime (a * ·)

def solid (T : Test P Ω) : DeskTheory.Exact Ω :=
  T.reads.map (fun r => Read.exact r.depth r.fn)

end OAI.NumberTheory.RankCircuits.Flow.Test

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env

/-- Divergence filter for the first n scales of a Clock, last taken to ∞ first;
arbitrary remaining coordinates. -/
def fast : ℕ → Filter Clock
  | 0 => ⊤
  | n+1 => atTop.bind fun d => (fast n).map (Clock.cons d)

variable {E : Env}

/-- Raw price at common start u, in arena units. -/
def Chart.q (c : E.Chart) (v : E.Mode) (u : ℝ) (T : Test (E.port v) E.Ω) : ℝ :=
  c.ctx.Q v (fun _ => E.D * u) ((T.dil E.D).pull c.emb) / E.Z

def Spot.lead (w z : ℝ) : E.Spot → Exact E.Ω
  | .root r => .exact (-w) r.sym
  | .key a => .exact z a.res

def Spot.tax (w z : ℝ) : E.Spot → ℝ
  | .root r => w * r.e
  | .key a => (z + 2*w) * a.e

def Chart.lead (c : E.Chart) (w z : ℝ) : Exact E.Ω :=
  ∑ p ∈ c, p.lead w z

def Chart.tax (c : E.Chart) (w z : ℝ) : ℝ :=
  ∑ p ∈ c, p.tax w z

/-- Floor scale w and residual scale z. Raw test increment. -/
def Chart.inc (c : E.Chart) (v : E.Mode) (w z : ℝ) (T : Test (E.port v) E.Ω) : ℝ :=
  c.q v (-(2*w)) (widen (c.lead w z) + T) - c.tax w z

structure Row (E : Env) where
  taps : Exact E.Ω
  fee : ℝ

/-- Record of transactions so far: roots used, frozen rows, earnings. -/
structure Trace (E : Env) where
  roots : Finset E.Root
  rows : List E.Row
  earned : E.Place → ℝ

def tapsAt : List E.Row → Clock → Exact E.Ω
  | [], _ => 0
  | r :: l, κ => tapsAt l κ.rest + r.taps.dil κ.now

def feesAt : List E.Row → Clock → ℝ
  | [], _ => 0
  | r :: l, κ => feesAt l κ.rest + κ.now * r.fee

/-- Canonical all-root generator. -/
def rootsTest (s : Finset E.Root) (d : ℝ) : Exact E.Ω :=
  ∑ r ∈ s, Test.exact d r.sym

namespace Trace

def start (s : Finset E.Root) : E.Trace := ⟨s, [], 0⟩
def nil (E : Env) : E.Trace := start ∅

variable (τ : E.Trace)

open Classical in
def enlarge (s : Finset E.Root) : E.Trace :=
  { τ with roots := τ.roots ∪ s }

def w (κ : Clock) : ℝ := κ τ.rows.length
def z (κ : Clock) : ℝ := κ (τ.rows.length + 1)
def frozen (κ : Clock) : Exact E.Ω := tapsAt τ.rows κ
def fee (κ : Clock) : ℝ := τ.w κ * (∑ r ∈ τ.roots, r.e) + feesAt τ.rows κ
def credit : E.Mode → ℝ
  | none => 0
  | some v => τ.earned v

/-- Adjusted price, evaluated on a finite chart and at finite scales. -/
def bill (c : E.Chart) (v : E.Mode) (T : Test (E.port v) E.Ω) (κ : Clock) : ℝ :=
  c.inc v (τ.w κ) (τ.z κ) (widen (τ.frozen κ) + T) - τ.fee κ + τ.credit v

def far : Filter Clock := fast (τ.rows.length + 2)

/-- Limiting price predicate. -/
def Limit (v : E.Mode) (T : Test (E.port v) E.Ω) (p : ℝ) : Prop :=
  ∀ᶠ c in E.charts, Tendsto (τ.bill c v T) τ.far (𝓝 p)

/-- Arena price. -/
def q (v : E.Mode) (T : Test (E.port v) E.Ω) : ℝ :=
  Classical.epsilon (τ.Limit v T)

/-- Cold arena price. -/
abbrev p := τ.q none

def Supported : Prop := ∀ r ∈ τ.rows, Based τ.roots r.taps

/-- A valid test at mode v.

When all depths are set to zero, the mode price is zero even through
the Clock limit. Also, all its signals (including probe signals) there
as a package (solid and stamped at zero) have limiting cold price zero. -/
structure Valid (v : E.Mode) (T : Test (E.port v) E.Ω) : Prop where
  supported : τ.Supported
  based : Based τ.roots T
  base : τ.Limit v (T.stamp 0) 0
  solid : τ.Limit none (T.solid.stamp 0) 0

/-- A valid generator (foot). Depths ignored. -/
structure Good (X : Exact E.Ω) : Prop where
  supported : τ.Supported
  based : Based τ.roots X
  base (v) : τ.Limit v (widen (X.stamp 0)) 0

/-- Cold price probing one step ahead, with foot X. -/
def H {A : Type} (X : Exact E.Ω) (f : E.Ω → A) :=
  τ.p (X.stamp 0 + .exact 1 f)

/-- Warm gap on an exact test. -/
def gap (X : Exact E.Ω) (v : E.Place) :=
  τ.p X - τ.q (some v) (widen X)

/-- Earnings on an exact test, by the gap ray limit. -/
def gain (X : Exact E.Ω) (v : E.Place) :=
  limUnder atTop (fun s => τ.gap (X.dil s) v)

/-- Take one transaction, the exact test A + B.stamp 0, freezing A. -/
def step (A B : Exact E.Ω) : E.Trace :=
  let X := A + B.stamp 0
  ⟨τ.roots, ⟨A, τ.p X⟩ :: τ.rows, τ.earned + τ.gain X⟩

/-- Comparing two test prices amidst any other reads.
Robust to extending the trace. Useful for free reading implications.
No support restrictions. -/
def Discount (v : E.Mode) (X Y : Test (E.port v) E.Ω) (fee : ℝ) : Prop :=
  ∀ δ, fee < δ → ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T,
    τ.bill c v (X + T) κ ≤ τ.bill c v (Y + T) κ + δ

/-- X known from Y; depth-blind. -/
structure Knows (X Y : Exact E.Ω) : Prop where
  based {s : Set E.Root} : ↑τ.roots ⊆ s → Based s Y → Based s X
  free (d : ℝ) (v : E.Mode) :
    τ.Discount v (widen (X.stamp d + Y.stamp d)) (widen (Y.stamp d)) 0

/-- A live signal at foot X. -/
abbrev Live (X : Exact E.Ω) {A : Type} (f : E.Ω → A) :=
  τ.Knows (.exact 0 f) X

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Stamp -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Test operations: dilation, timestamp, solidification. -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
open DeskTheory
variable {P : Ports} {Ω A : Type} {ι : Type*}
  (T U : Test P Ω) (r : Read P Ω) (a b : ℝ)

/-- Induction for exact tests. -/

theorem plain_induction {motive : Exact Ω → Prop} (T : Exact Ω)
    (zero : motive 0)
    (exact : ∀ (A : Type) (f : Ω → A) d, motive (.exact d f))
    (add : ∀ S T, motive S → motive T → motive (S + T)) :
    motive T := by
  induction T using Test.induction with
  | zero => exact zero
  | step r T ih =>
    refine add _ _ ?_ ih
    obtain ⟨d,_|i,f⟩ := r
    · exact exact _ _ _
    exact i.elim

/-- Induction for all tests. -/

theorem four {motive : Test P Ω → Prop} (T : Test P Ω)
    (zero : motive 0)
    (exact : ∀ (A : Type) (f : Ω → A) d, motive (.exact d f))
    (probe : ∀ (p : P.Label) (f : Ω → P.Val p) d, motive (.probe d p f))
    (add : ∀ S T, motive S → motive T → motive (S + T)) :
    motive T := by
  induction T using Test.induction with
  | zero => exact zero
  | step r T ih =>
    refine add _ _ ?_ ih
    obtain ⟨d,_|_,f⟩ := r
    · exact exact _ _ _
    exact probe _ _ _

@[simp] lemma zero_stamp : (0 : Test P Ω).stamp a = 0 := rfl
@[simp] lemma singleton_stamp :
    ({r} : Test P Ω).stamp a = {r.retime (fun _ => a)} := rfl
@[simp] lemma exact_stamp (d) (f : Ω → A) :
    (exact d f : Test P Ω).stamp a = exact a f := rfl
@[simp] lemma probe_stamp (d p f) :
    (probe d p f : Test P Ω).stamp a = probe a p f := rfl
@[simp] lemma add_stamp : (T + U).stamp a = T.stamp a + U.stamp a := add_retime ..
@[simp] lemma sum_stamp (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).stamp a = ∑ i ∈ s, (T i).stamp a := sum_retime ..
@[simp] lemma pull_stamp (f : A → Ω) :
    (T.pull f).stamp a = (T.stamp a).pull f := pull_retime ..
@[simp] lemma widen_stamp (T : Exact Ω) :
    (widen (J := P) T).stamp a = widen (T.stamp a) := by
  induction T using plain_induction <;> simp [*]

@[simp] lemma zero_dil : (0 : Test P Ω).dil a = 0 := rfl
@[simp] lemma singleton_dil :
    ({r} : Test P Ω).dil a = {r.retime (a * ·)} := rfl
@[simp] lemma exact_dil (d) (f : Ω → A) :
    (exact d f : Test P Ω).dil a = exact (a*d) f := rfl
@[simp] lemma probe_dil (d p f) :
    (probe d p f : Test P Ω).dil a = probe (a*d) p f := rfl
@[simp] lemma add_dil : (T + U).dil a = T.dil a + U.dil a := add_retime ..
@[simp] lemma sum_dil (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).dil a = ∑ i ∈ s, (T i).dil a := sum_retime ..
@[simp] lemma pull_dil (f : A → Ω) :
    (T.pull f).dil a = (T.dil a).pull f := pull_retime ..
@[simp] lemma widen_dil (T : Exact Ω) :
    (widen (J := P) T).dil a = widen (T.dil a) := by
  induction T using plain_induction <;> simp [*]

@[simp] lemma dil_dil : (T.dil a).dil b = T.dil (b * a) := by
  simp [dil, Function.comp_def, mul_assoc]

@[simp] lemma dil_one : T.dil 1 = T := by
  simp only [dil, one_mul]; exact T.retime_id

@[simp] lemma dil_zero : T.dil 0 = T.stamp 0 := by simp [dil, stamp]

@[simp] lemma retime_stamp (g) : (T.retime g).stamp a = T.stamp a :=
  retime_retime ..

@[simp] lemma dil_stamp : (T.dil a).stamp b = T.stamp b := retime_stamp ..
@[simp] lemma shift_stamp : (T.shift a).stamp b = T.stamp b := retime_stamp ..
@[simp] lemma stamp_stamp : (T.stamp a).stamp b = T.stamp b := retime_stamp ..
@[simp] lemma stamp_dil : (T.stamp a).dil b = T.stamp (b * a) := retime_retime ..

lemma stamp_mono {T U : Test P Ω} (h : T ≤ U) : T.stamp a ≤ U.stamp a :=
  retime_mono (fun _ _ _ => le_rfl) h

lemma stamp_le_stamp {a b} (h : a ≤ b) : T.stamp a ≤ T.stamp b :=
  T.retime_le_retime (fun _ => h)

lemma dil_mono {T U : Test P Ω} (p : 0 ≤ a) (h : T ≤ U) : T.dil a ≤ U.dil a :=
  retime_mono (fun _ _ l => mul_le_mul_of_nonneg_left l p) h

@[simp] lemma zero_solid : (0 : Test P Ω).solid = 0 := rfl
@[simp] lemma singleton_solid : ({r} : Test P Ω).solid = exact r.depth r.fn := rfl

@[simp] lemma exact_solid (d) (f : Ω → A) :
    (exact d f : Test P Ω).solid = exact d f := rfl
@[simp] lemma probe_solid (d p f) : (probe d p f : Test P Ω).solid = exact d f := rfl
@[simp] lemma add_solid : (T + U).solid = T.solid + U.solid := Multiset.map_add ..
@[simp] lemma sum_solid (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).solid = ∑ i ∈ s, (T i).solid := by
  let h : Test P Ω →+ Exact Ω := ⟨⟨solid,rfl⟩,add_solid⟩
  exact map_sum h T s

@[simp] lemma pull_solid (f : A → Ω) : (T.pull f).solid = T.solid.pull f := by
  induction T using four <;> simp [*]

@[simp] lemma retime_solid (g) : (T.retime g).solid = T.solid.retime g := by
  induction T using four <;> simp [*]

@[simp] lemma stamp_solid : (T.stamp a).solid = T.solid.stamp a := retime_solid ..
@[simp] lemma dil_solid : (T.dil a).solid = T.solid.dil a := retime_solid ..
@[simp] lemma shift_solid : (T.shift a).solid = T.solid.shift a := retime_solid ..

@[simp] lemma widen_solid (X : Exact Ω) : (widen (J := P) X).solid = X := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_plain (X : Exact Ω) : widen X = X := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma solid_plain (X : Exact Ω) : X.solid = X := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_pull (X : Exact Ω) (f : A → Ω) :
    (widen (J := P) X).pull f = widen (X.pull f) := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_retime (X : Exact Ω) (g) :
    (widen (J := P) X).retime g = widen (X.retime g) := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_shift (X : Exact Ω) :
    (widen (J := P) X).shift a = widen (X.shift a) := widen_retime ..

lemma Agree.widen {U : Exact Ω} {a x y}
    (h : (DeskTheory.widen (J := P) U).Agree a x y) : U.Agree a x y :=
  fun _ l _ _ m => h l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)

lemma widen_mono {X Y : Exact Ω} (h : X ≤ Y) : widen (J := P) X ≤ widen Y := by
  induction X using plain_induction with
  | zero => simp
  | exact =>
    rw [widen_exact, exact_le]
    exact fun _ _ a => exact_le.mp h a.widen
  | add _ _ i j =>
    rw [map_add]
    exact add_le.mpr ⟨i (fst_le.trans h),j (snd_le.trans h)⟩

lemma le_solid : T ≤ widen T.solid := by
  induction T using four with
  | zero => exact nonneg
  | exact => exact le_rfl
  | probe => exact probe_le.mpr (.determined (exact_le.mp le_rfl))
  | add _ _ i j => rw [add_solid, map_add]; exact add_le_add i j

lemma Agree.solid {T : Test P Ω} {a x y} (h : T.solid.Agree a x y) : T.Agree a x y :=
  fun _ l _ _ m => h l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)

lemma Can.solid {T : Test P Ω} {r} (h : T.Can r) : T.solid.Determines r.depth r.fn := by
  induction h with
  | determined d => exact fun _ _ a => d a.solid
  | givenProbe l m => exact fun _ _ a => a l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)
  | @subProbe _ _ f g _ _ i j =>
    intro x y a
    change f x - g x = _
    exact congrArg₂ (· - ·) (i a) (j a)

lemma solid_mono {T U : Test P Ω} (h : T ≤ U) : T.solid ≤ U.solid := by
  intro _ m
  obtain ⟨r,m',rfl⟩ := Multiset.mem_map.mp m
  exact can_exact.mpr (h m').solid

lemma Stitch.dil {T X : Test P Ω} {Q} {Y : Test Q Ω} {a}
    (h : Stitch X Y T) (ha : 0 ≤ a) : Stitch (X.dil a) (Y.dil a) (T.dil a) := by
  induction h with
  | @give k f d e l r =>
    change Stitch _ _ {⟨a*(d+e),k,f⟩}
    rw [mul_add]
    exact .give _ _ (l.retime (g := (a * ·)) fun _ _ t => mul_le_mul_of_nonneg_left t ha)
      (dil_mono _ ha r)
  | zero => exact .zero
  | add _ _ i j => rw [add_dil]; exact i.add j
  | down _ l i => exact i.down (dil_mono _ ha l)

lemma Stitch.pair {T U X X' : Test P Ω} {Q} {Y Y' : Test Q Ω}
    (h : Stitch X Y T) (j : Stitch X' Y' U) : Stitch (X + X') (Y + Y') (T + U) :=
  (h.up fst_le fst_le).add (j.up snd_le snd_le)

lemma Stitch.parallel {Q} {s : Finset ι} {T X : ι → Test P Ω} {Y : ι → Test Q Ω}
    (h : ∀ i ∈ s, Stitch (X i) (Y i) (T i)) :
    Stitch (∑ i ∈ s, X i) (∑ i ∈ s, Y i) (∑ i ∈ s, T i) :=
  Stitch.sum fun i m => (h i m).up (le_sum m) (le_sum m)

lemma stitch_dil : Stitch (T.dil a) (T.solid.dil b) (T.dil (a+b)) := by
  induction T using Test.induction with
  | zero => exact .zero
  | step r T ih =>
    rw [add_dil, add_solid, add_dil, add_dil]
    refine Stitch.pair ?_ ih
    change Stitch _ _ {⟨(a+b)*r.depth,_,_⟩}
    rw [add_mul]
    exact .give _ _ (singleton_le.mp le_rfl) le_rfl

lemma stitch_widen_dil (X : Exact Ω) :
    Stitch (widen (J := P) (X.dil a)) (X.dil b) (widen (X.dil (a+b))) := by
  simpa using stitch_dil (widen (J := P) X) a b

end OAI.NumberTheory.RankCircuits.Flow.Test

namespace OAI.NumberTheory.EllipticRank.LEX.Env
open OAI.NumberTheory.RankCircuits Flow DeskTheory
variable {E : Env} {P : Ports} {T : Test P E.Ω} {X : Exact E.Ω} {a : ℝ}

namespace Based
variable {s : Set E.Root}

@[simp] lemma widen_iff : Based s (widen (J := P) X) ↔ Based s X := by
  induction X using Test.plain_induction <;> simp [*]

@[simp] lemma solid_iff : Based s T.solid ↔ Based s T := by
  induction T using Test.four <;> simp [*]

@[simp] lemma stamp_iff : Based s (T.stamp a) ↔ Based s T := retime_iff
@[simp] lemma dil_iff : Based s (T.dil a) ↔ Based s T := retime_iff
@[simp] lemma shift_iff : Based s (T.shift a) ↔ Based s T := retime_iff

end Based

namespace Scoped
variable {s : Set E.Spot}

@[simp] lemma widen_iff : Scoped s (widen (J := P) X) ↔ Scoped s X := by
  induction X using Test.plain_induction <;> simp [*]

@[simp] lemma solid_iff : Scoped s T.solid ↔ Scoped s T := by
  induction T using Test.four <;> simp [*]

@[simp] lemma stamp_iff : Scoped s (T.stamp a) ↔ Scoped s T := retime_iff
@[simp] lemma dil_iff : Scoped s (T.dil a) ↔ Scoped s T := retime_iff
@[simp] lemma shift_iff : Scoped s (T.shift a) ↔ Scoped s T := retime_iff

end Scoped

end OAI.NumberTheory.EllipticRank.LEX.Env
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Mix -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Stitching raw prices

Extends Kit convexity from OAI.NumberTheory.RankCircuits (same proofs with all depths varying).
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Flow.Test

variable {P : Ports} {Ω : Type} {s : ℝ} {X Y T : Test P Ω}

/-- Mix the depths. -/
inductive Mix (s : ℝ) : Test P Ω → Test P Ω → Test P Ω → Prop
  | shift (T : Test P Ω) (a b) :
      Mix s (T.shift a) (T.shift b) (T.shift ((1-s)*a + s*b))
  | add {X Y T X' Y' T'} :
      Mix s X Y T → Mix s X' Y' T' → Mix s (X + X') (Y + Y') (T + T')

lemma Mix.refl (T : Test P Ω) : Mix s T T T := by simpa using Mix.shift (s := s) T 0 0

lemma Mix.read (k : Band P) (f : Ω → k.Val) (a b) :
    Mix s {⟨a,k,f⟩} {⟨b,k,f⟩} {⟨(1-s)*a+s*b,k,f⟩} := by
  simpa [Read.retime] using Mix.shift (s := s) ({⟨0,k,f⟩} : Test P Ω) a b

lemma mix_dil (T : Test P Ω) (s a b) :
    Mix s (T.dil a) (T.dil b) (T.dil ((1-s)*a+s*b)) := by
  induction T using Test.induction with
  | zero => exact Mix.refl 0

  | step r T ih =>
    rw [add_dil, add_dil, add_dil]
    refine Mix.add ?_ ih
    simpa [Read.retime, add_mul, mul_assoc] using
      Mix.read (s := s) r.band r.fn (a*r.depth) (b*r.depth)

lemma Mix.tape (m : Mix s X Y T) :
    DeskTheory.Proof.Tape.Mix s (DeskTheory.Proof.tape X)
      (DeskTheory.Proof.tape Y) (DeskTheory.Proof.tape T) := by
  induction m with
  | shift => exact DeskTheory.Proof.tape_mix ..
  | add _ _ i j => simpa using i.add j

end Flow.Test

namespace DeskTheory.Proof

open Config Clock Filter
open scoped Topology NumberField
open Flow (Test Ctx Ports)

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω α : Type}

namespace Lab

variable {P : Flow.Ports} {v : Flavor K} {s : ℝ} {X Y T : Test P α}

omit [NumberField K] in
lemma manifest_mix (m : Test.Mix s X Y T) :
    Mix s (manifest S K X) (manifest S K Y) (manifest S K T) := by
  induction m with
  | shift => simp only [manifest_shift]; exact mix_shift_same ..
  | add _ _ i j => simpa using i.add j

variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

lemma meter_mix {x y z : Config S K Ω} {h p}
    (hx : Plug h x p) (hy : Plug h y p) (hz : Plug h z p)
    (hs : s ∈ Set.Icc 0 1) (m : Mix s x y z) (mt : Test.Mix s X Y T) :
    L.meter h z p T ≤ (1-s)*L.meter h x p X + s*L.meter h y p Y :=
  L.convex ((hx.stage _).legit _) ((hy.stage _).legit _) ((hz.stage _).legit _) hs
    (m.add ((manifest_mix mt).pull p)) (mt.tape.pull p)

lemma mount_mix {x y z : Reel C Ω α} (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z) (mt : Test.Mix s X Y T) (h : ℝ) :
    L.mount z h T ≤ (1-s)*L.mount x h X + s*L.mount y h Y := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
    (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
  filter_upwards [Clock.eventually_ge 0] with d hd
  unfold raw
  rw [w.left,w.right,w.q hd, mul_sub, mul_sub, ← add_sub_add_comm]
  exact sub_le_sub (L.meter_mix
    (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
    hs ((w.mix hd).add (.refl _)) mt) le_rfl

lemma pay_mix {x y z : Reel C Ω α} (hx : x.Run) (hy : y.Run) (hz : z.Run)
    (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (p : x.price v 0 = z.price v 0) (q : y.price v 0 = z.price v 0)
    (mt : Test.Mix s X Y T) :
    L.pay z T ≤ (1-s)*L.pay x X + s*L.pay y Y := by
  obtain ⟨h,i,j,k⟩ := (hx.anchors.and (hy.anchors.and hz.anchors)).exists
  rw [L.pay_eq hx i, L.pay_eq hy j, L.pay_eq hz k,p,q,mul_sub,mul_sub,
    ← add_sub_add_comm, ← add_mul, sub_add_cancel, one_mul]
  exact sub_le_sub (L.mount_mix hx.toRoll hy.toRoll hz.toRoll hs w mt h) le_rfl

end Lab

namespace Kit
variable {k : Kit C} (c : Ctx k.flow) (v : Option (FinPlace K))
  {X Y T : Test (ports S v) c.Ω}

lemma Q_mix {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : Test.Mix s X Y T) (a b) :
    c.Q v ((1-s) • a + s • b) T ≤ (1-s)*c.Q v a X + s*c.Q v b Y := by
  rw [Q_eq, Q_eq, Q_eq]
  exact (k.lab v).pay_mix (rig_run c a) (rig_run c b) (rig_run c _) hs
    (Reel.Blend.rename
      (Reel.Blend.pi fun i => (Reel.Blend.refl _ s).placeAt (a i) (b i)) _ _)
    (by rw [rig_base,rig_base]) (by rw [rig_base,rig_base]) m

lemma continuous_dil (T : Test (ports S v) c.Ω) (b) :
    Continuous fun a => c.Q v (a • b) (T.dil a) := by
  suffices h : ConvexOn ℝ Set.univ (fun a => c.Q v (a • b) (T.dil a)) from
    continuousOn_univ.mp (h.continuousOn isOpen_univ)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq e
  obtain rfl : p = 1 - q := eq_sub_of_add_eq e
  simpa only [smul_eq_mul, add_smul, mul_smul] using
    Q_mix c v ⟨hq, sub_nonneg.mp hp⟩ (T.mix_dil _ x y) (x • b) (y • b)

lemma mix_stitch {Y : Exact c.Ω} (h : X.Stitch Y T) {s u w : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (eu : (1-s)*u = 1) (ew : s*w = 1) :
    ∃ A B D, Test.Mix s A B D ∧ A ≤ X.dil u ∧ B ≤ widen (Y.dil w) ∧ T ≤ D := by
  induction h with
  | zero => exact ⟨_,_,_,.refl 0, Test.nonneg, Test.nonneg, le_rfl⟩
  | down _ l ih =>
    obtain ⟨_,_,_,m,a,b,t⟩ := ih
    exact ⟨_,_,_,m,a,b,l.trans t⟩

  | add _ _ i j =>
    obtain ⟨_,_,_,m,a,b,t⟩ := i
    obtain ⟨_,_,_,m',a',b',t'⟩ := j
    exact ⟨_,_,_,m.add m', Test.add_le.mpr ⟨a,a'⟩, Test.add_le.mpr ⟨b,b'⟩, add_le_add t t'⟩
  | @give k f d e l r =>
    refine ⟨_,_,_,.read k f (u*d) (w*e),
      Test.dil_mono _ hu (Test.singleton_le.mpr l), ?_, ?_⟩
    · have j : Test.exact (w*e) f ≤ widen (J := ports S v) (Y.dil w) :=
        Test.widen_mono (Test.dil_mono _ hw r)
      exact Test.singleton_le.mpr (.determined (Test.exact_le.mp j))
    · rw [← mul_assoc, ← mul_assoc s, eu, ew, one_mul, one_mul]

lemma limit_widen (Y : Exact c.Ω) (b) :
    Tendsto (fun w : ℝ => w⁻¹ * c.Q v (w • b) (widen (Y.dil w)))
      atTop (𝓝 (c.Q none b Y)) := by
  cases v with
  | some v => simpa [div_eq_inv_mul, Test.dil] using cold_limit c v b Y
  | none =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with w hw
    rw [Test.widen_plain, Test.dil, cold_scale _ _ _ hw.le, inv_mul_cancel_left₀ hw.ne']

lemma Q_stitch {Y : Exact c.Ω} (h : X.Stitch Y T) (a b) :
    c.Q v (a + b) T ≤ c.Q v a X + c.Q none b Y := by
  let p (w : ℝ) := 1 - w⁻¹
  have tp : Tendsto p atTop (𝓝 1) := by
    simpa [p] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have ti : Tendsto (fun w => (p w)⁻¹) atTop (𝓝 1) := by simpa using tp.inv₀ one_ne_zero
  have t : Tendsto (fun w => p w * c.Q v ((p w)⁻¹ • a) (X.dil (p w)⁻¹))
      atTop (𝓝 (c.Q v a X)) := by
    simpa [Function.comp_def] using tp.mul (((continuous_dil c v X a).tendsto 1).comp ti)

  apply ge_of_tendsto (t.add (limit_widen c v Y b))
  filter_upwards [tp.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with w hp hw
  change 0 < p w at hp
  obtain ⟨_,_,D,m,x,y,t⟩ := mix_stitch c v h
    (inv_nonneg.mpr hp.le) hw.le (mul_inv_cancel₀ hp.ne') (inv_mul_cancel₀ hw.ne')
  have j := Q_mix c v ⟨inv_nonneg.mpr hw.le, sub_nonneg.mp hp.le⟩ m
    ((p w)⁻¹ • a) (w • b)
  rw [smul_smul, show 1-w⁻¹ = p w from rfl,
    mul_inv_cancel₀ hp.ne', one_smul,
    smul_smul, inv_mul_cancel₀ hw.ne', one_smul] at j
  exact (mono c v _ (t.trans Test.fst_le)).trans
    (j.trans (add_le_add
      (mul_le_mul_of_nonneg_left (mono c v _ (x.trans Test.fst_le)) hp.le)
      (mul_le_mul_of_nonneg_left (mono c v _ (y.trans Test.fst_le)) (inv_nonneg.mpr hw.le))))

end Kit
end DeskTheory.Proof
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Raw -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Normalized raw chart prices. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k

lemma Spot.rate_eq (p : E.Spot) : E.flow.e p.bundle * (E.D / E.Z) = p.e :=
  congrArg (· * _) (Kit.e_eq (E.kit.box p.st))

namespace Chart
variable (c : E.Chart) (v : E.Mode) (u : ℝ)
  {T X : Test (E.port v) E.Ω} {A : Type}

@[simp] lemma q_zero : c.q v u 0 = 0 := by
  simp [q]

lemma mono (h : T ≤ X) : c.q v u T ≤ c.q v u X :=
  div_le_div_of_nonneg_right
    (c.ctx.Q_mono _ _ (Test.pull_mono (Test.dil_mono _ E.D_pos.le h) _)) E.Z_pos.le

lemma dil (T : Exact E.Ω) {r : ℝ} (h : 0 ≤ r) :
    c.q none (r*u) (T.dil r) = r * c.q none u T := by
  rw [q, q, mul_div_assoc', ← Kit.cold_scale _ _ _ h]
  rw [← Test.dil]
  simp only [Test.pull_dil, Test.dil_dil, mul_comm E.D r,
    mul_left_comm E.D r]
  rfl

lemma stitch {Y : Exact E.Ω} (b) (h : X.Stitch Y T) :
    c.q v (u+b) T ≤ c.q v u X + c.q none b Y := by
  unfold q; rw [mul_add, ← add_div]
  exact div_le_div_of_nonneg_right
    (Kit.Q_stitch c.ctx v ((h.dil E.D_pos.le).pull _) _ _) E.Z_pos.le

def e (f : E.Ω → A) := c.ctx.ent (f ∘ c.emb) * (E.D / E.Z)

lemma convex (f : E.Ω → A) (T) :
    ConvexOn ℝ Set.univ (fun d => c.q v u (T + .exact d f)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p s hp hs h
  obtain rfl := eq_sub_of_add_eq h
  unfold q
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ E.Z_pos.le
  let a : c.ctx.I → ℝ := fun _ => E.D * u
  simp only [Test.add_dil, Test.add_pull, Test.exact_dil, Test.exact_pull,
    mul_add E.D, mul_left_comm E.D (1-s), mul_left_comm E.D s]
  change c.ctx.Q v a _ ≤ _
  conv_lhs => rw [show a = (1-s) • a + s • a by rw [← add_smul, sub_add_cancel, one_smul]]
  exact Kit.Q_mix c.ctx v ⟨hs,sub_nonneg.mp hp⟩ (.add (.refl _)
    (.read (.exact _) _ _ _)) _ _

lemma cap (f : E.Ω → A) (T) {d} (h : u ≤ d) :
    c.q v u (T + .exact d f) ≤ c.q v u T + (d-u) * c.e f := by
  let x := E.D * d - E.D * u
  unfold q e
  rw [show (d-u) * (_ * _) = (x * c.ctx.ent (f ∘ c.emb)) / E.Z by dsimp [x]; ring, ← add_div]
  simp only [Test.add_dil, Test.add_pull, Test.exact_dil, Test.exact_pull]
  apply div_le_div_of_nonneg_right _ E.Z_pos.le
  apply c.ctx.Q_add_le _ _ _ le_rfl (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h E.D_pos.le))
  rw [Test.exact_shift, show E.D*d + -x = E.D*u by dsimp [x]; ring]
  exact (c.ctx.le_reveals (fun _ => le_rfl) (by simp)).trans Test.snd_le

lemma saturated (f : E.Ω → A) (T) {d z r} (h : u < d) (hz : d ≤ z) (cap : c.e f ≤ r)
    (sat : c.q v u T + (d-u)*r ≤ c.q v u (T + .exact d f)) :
    c.q v u (T + .exact z f) = c.q v u T + (z-u)*r := by
  refine le_antisymm ((c.cap _ _ _ _ (h.le.trans hz)).trans (by
    gcongr; exact sub_nonneg.mpr (h.le.trans hz))) ?_
  rcases hz.eq_or_lt with rfl | lt
  · exact sat
  have i := (c.convex v u f T).slope_mono_adjacent trivial trivial h lt
  have j : r ≤ (c.q v u (T + .exact d f) - c.q v u (T + .exact u f)) / (d-u) := by
    apply (le_div_iff₀ (sub_pos.mpr h)).mpr
    linarith only [sat, c.cap v u f T le_rfl]
  have k := (le_div_iff₀ (sub_pos.mpr lt)).mp (j.trans i)
  linarith only [sat, k]

/-- At varying starts, evaluated after charging the forward shifts. -/
def atQ (s : E.Spot → ℝ) (T : Test (E.port v) E.Ω) : ℝ :=
  c.ctx.Q v (fun i => E.D * s i.val) ((T.dil E.D).pull c.emb) / E.Z

@[simp] lemma atQ_const (T) : c.atQ v (fun _ => u) T = c.q v u T := rfl

lemma ready (T) {s : E.Spot → ℝ} (h : ∀ p ∈ c, u ≤ s p) :
    c.q v u (T + ∑ p ∈ c, Test.exact (s p) p.sym) =
      c.atQ v s T + ∑ p ∈ c, (s p - u) * p.e := by
  have reveals :
      ∑ p ∈ c, Test.exact (E.D * s p) (p.sym ∘ c.emb) =
      c.ctx.reveals (P := E.port v) (fun i => E.D * s i.val) := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show p.val.sym ∘ c.emb = c.ctx.sym p from funext (Chart.emb_at p.2)]
    rfl
  simp only [q, Test.add_dil, Test.sum_dil, Test.exact_dil,
    Test.add_pull, Test.sum_pull, Test.exact_pull, reveals]
  have l : (fun _ : c.ctx.I => E.D*u) ≤ (fun i => E.D*s i.val) :=
    fun i => mul_le_mul_of_nonneg_left (h _ i.2) E.D_pos.le
  rw [Kit.ready c.ctx v l, add_div,
    Finset.sum_div, ← Finset.sum_attach c]
  unfold atQ
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← i.val.rate_eq]
  change (_ * E.flow.e i.val.bundle) / _ = _
  ring

lemma single_price (p : E.Spot) {d} (h : u ≤ d) :
    q {p} v u (.exact d p.sym) = (d-u) * p.e := by
  simpa using ready {p} v u 0 (s := fun _ => d) (fun _ _ => h)

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Split -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Construction of split keys. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

variable {n : ℕ} {a : E.Key} {k : E.Kind} {f : E.Ω → E.Arg k} {s : Set E.Root}

namespace Levels

def embed (x : E.Levels n) : E.Ω
  | .root r => x.1 r
  | .key a =>
      if h : a.n < n then x.2 ⟨a.n,h⟩ a.kind a.name else Classical.ofNonempty

lemma left (x : E.Levels n) : levels n (embed x) = x := by
  refine Prod.ext rfl ?_
  funext i k name
  exact dite_eq_left i.isLt

lemma right (ω : E.Ω) (p : E.Spot) (h : p.level ≤ n) :
    p.sym (embed (levels n ω)) = p.sym ω := by
  cases p with
  | root => rfl
  | key a => exact dite_eq_left (show a.n < n from h)

end Levels

lemma Name.arg_inj {x y : E.Name n k} (h : (Key.mk n k x).arg = (Key.mk n k y).arg) :
    x = y := by
  apply (Name.equiv _ _).injective
  funext a
  have g := congrFun h (Levels.embed a)
  change Name.equiv _ _ x (levels _ _) = Name.equiv _ _ y (levels _ _) at g
  rwa [Levels.left] at g

lemma Uses.exists_key {c : E.Chart} (h : Uses c f) :
    ∃ n, ∃ name, (Key.mk n k name).arg = f := by
  let n := c.sup Spot.level
  refine ⟨n, (Name.equiv n k).symm (f ∘ Levels.embed), ?_⟩
  funext ω
  change Name.equiv n k ((Name.equiv n k).symm _) _ = f _
  rw [Equiv.apply_symm_apply]
  exact h fun p m => Levels.right _ _ (Finset.le_sup m)

lemma On.exists_first (h : On s f) (u : ∃ x y, f x ≠ f y) : ∃ n, ∃ name, First f n name := by
  classical
  obtain ⟨_, _, _, h⟩ := h
  have e := h.exists_key
  obtain ⟨name,e'⟩ := Nat.find_spec e
  exact ⟨_,name,u,e', fun _ _ t => Nat.find_min' e ⟨_,t⟩⟩

lemma First.split_eq {name} (h : First f n name) :
    E.split k f = (Key.mk n k name).pad := by
  have u : ∃ n, ∃ name, First f n name := ⟨_,_,h⟩
  unfold split
  rw [dite_eq_left u]
  suffices ∀ m name', First f m name' →
      (Key.mk m k name').pad = (Key.mk n k name).pad from
    this _ _ u.choose_spec.choose_spec
  intro m name' j
  obtain rfl : n = m := le_antisymm (h.2.2 _ _ j.2.1) (j.2.2 _ _ h.2.1)
  obtain rfl : name' = name := Name.arg_inj (j.2.1.trans h.2.1.symm)
  rfl

lemma split_of_const (c : ∀ x y, f x = f y) :
    E.split k f = fun _ => Classical.ofNonempty :=
  dite_eq_right (by rintro ⟨_,_,⟨x,y,n⟩,_⟩; exact n (c x y))

lemma On.key_canvas (h : On s a.arg) (leg : a.Legal) :
    ∀ᶠ c in Env.canvas s, Spot.key a ∈ c := by
  classical
  obtain ⟨c,g,w,t⟩ := h
  exact ((g.insert_key leg t).canvas w.insert_key).mono fun _ l =>
    l (Finset.mem_insert_self ..)

lemma On.pad (h : On s a.arg) (leg : a.Legal) : On s a.pad :=
  On.iff_canvas.mpr ((h.key_canvas leg).mono fun _ m => Uses.pad m)

/-- A splittable argument. -/
structure Enabled (k : E.Kind) (f : E.Ω → E.Arg k) : Prop where
  support : On Set.univ f
  legal (n name) : First f n name → (Key.mk n k name).Legal

lemma On.split (h : On s f) (e : Enabled k f) : On s (E.split k f) := by
  by_cases c : ∀ x y, f x = f y
  · rw [split_of_const c]; exact On.const _
  push Not at c
  obtain ⟨n, name, j⟩ := h.exists_first c
  rw [j.split_eq]
  exact On.pad (by rw [j.2.1]; exact h) (e.legal _ _ j)

lemma Enabled.key_charts (h : Enabled k f) {name} (j : First f n name) :
    ∀ᶠ c in E.charts, Spot.key ⟨n,k,name⟩ ∈ c := by
  rw [← canvas_univ]
  exact On.key_canvas (by rw [j.2.1]; exact h.support) (h.legal _ _ j)

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Shuffle -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Lifting root permutations to split names and to signals. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- Permutations of roots (left action). -/
def Perm (E : Env) := E.Color → Equiv.Perm ℕ

namespace Perm

instance : Group E.Perm := inferInstanceAs (Group (E.Color → Equiv.Perm ℕ))

def of (p : E.Color → Equiv.Perm ℕ) : E.Perm := p

def index (π : E.Perm) : E.Color → Equiv.Perm ℕ := π

variable (π ρ : E.Perm)

abbrev root : Equiv.Perm E.Root where
  toFun r := ⟨r.color, π.index r.color r.index⟩
  invFun r := ⟨r.color, (π.index r.color).symm r.index⟩
  left_inv _ := Root.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Root.ext rfl (Equiv.apply_symm_apply ..)

@[simp] lemma color (r) : (π.root r).color = r.color := rfl
@[simp] lemma root_mk (c n) : π.root ⟨c,n⟩ = ⟨c,π.index c n⟩ := rfl
@[simp] lemma e (r) : (π.root r).e = r.e := rfl
@[simp] lemma ht (r) : (π.root r).ht = r.ht := rfl
@[simp] lemma root_mul (r) : (π * ρ).root r = π.root (ρ.root r) := rfl
@[simp] lemma root_one (r) : (1 : E.Perm).root r = r := rfl
lemma root_inv : π⁻¹.root = π.root.symm := rfl

def name (π : E.Perm) (n : ℕ) (k : E.Kind) (a : E.Name n k) : E.Name n k :=
  (Name.equiv _ _).symm fun x =>
    Name.equiv _ _ a ⟨fun r => x.1 (π.root r), fun i j b => x.2 i j (π.name i j b)⟩
termination_by n
decreasing_by exact Fin.isLt i

lemma name_eval (n k a x) :
    Name.equiv _ _ (π.name n k a) x =
      Name.equiv _ _ a ⟨fun r => x.1 (π.root r), fun i j b => x.2 i j (π.name i j b)⟩ := by
  rw [name, Equiv.apply_symm_apply]

@[simp]
lemma name_one (n k a) : (1 : E.Perm).name n k a = a := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    apply (Name.equiv _ _).injective
    funext x
    rw [name_eval]
    simp only [fun (i : Fin n) j b => ih i i.isLt j b]
    rfl

@[simp]
lemma name_mul (n k a) : (π * ρ).name n k a = π.name n k (ρ.name n k a) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    apply (Name.equiv _ _).injective
    funext x
    rw [name_eval,name_eval,name_eval]
    simp only [fun (i : Fin n) j b => ih i i.isLt j b]
    rfl

abbrev key (a : E.Key) : E.Key :=
  ⟨a.n, a.kind, π.name _ _ a.name⟩

def mapSpot : E.Spot → E.Spot
  | .root r => .root (π.root r)
  | .key a => .key (π.key a)

@[simp] lemma key_mul (a) : (π * ρ).key a = π.key (ρ.key a) := by simp [key]
@[simp] lemma key_one (a) : (1 : E.Perm).key a = a := by simp [key]

lemma mapSpot_mul (p) : (π * ρ).mapSpot p = π.mapSpot (ρ.mapSpot p) := by
  cases p <;> simp [mapSpot]

lemma mapSpot_one (p) : (1 : E.Perm).mapSpot p = p := by
  cases p <;> simp [mapSpot]

def spot : Equiv.Perm E.Spot where
  toFun := π.mapSpot
  invFun := (π⁻¹).mapSpot
  left_inv p := by rw [← mapSpot_mul, inv_mul_cancel, mapSpot_one]
  right_inv p := by rw [← mapSpot_mul, mul_inv_cancel, mapSpot_one]

lemma spot_mul (p) : (π * ρ).spot p = π.spot (ρ.spot p) := mapSpot_mul ..

lemma spot_inv : (π⁻¹).spot = π.spot.symm := Equiv.ext fun _ => rfl

@[simp] lemma spot_root (r) : π.spot (.root r) = .root (π.root r) := rfl
@[simp] lemma spot_key (a) : π.spot (.key a) = .key (π.key a) := rfl

lemma spot_one (p) : (1 : E.Perm).spot p = p := mapSpot_one ..

@[simp] lemma spot_bundle (p) : (π.spot p).bundle = p.bundle := by cases p <;> rfl
lemma spot_sym (p) : (π.spot p).Sym = p.Sym := by cases p <;> rfl

/-- Precompose a signal by `π.act` for its relabeling by π. -/
def act (ω : E.Ω) : E.Ω
  | .root r => (π.root r).sym ω
  | .key a => (π.key a).pad ω

lemma act_at (ω : E.Ω) (p : E.Spot) :
    p.sym (π.act ω) = cast (π.spot_sym p) ((π.spot p).sym ω) := by cases p <;> rfl

@[simp] lemma root_sym (r : E.Root) : r.sym ∘ π.act = (π.root r).sym := rfl

@[simp] lemma pad (a : E.Key) : a.pad ∘ π.act = (π.key a).pad := rfl

@[simp] lemma arg (a : E.Key) : a.arg ∘ π.act = (π.key a).arg := by
  funext ω
  exact (name_eval π a.n a.kind a.name (levels _ ω)).symm

@[simp] lemma res (a : E.Key) : a.res ∘ π.act = (π.key a).res :=
  congrArg (fun (f : E.Ω → E.Arg a.kind) ω => E.residual a.kind (f ω) ((π.key a).pad ω)) (π.arg a)

lemma act_mul : (π * ρ).act = ρ.act ∘ π.act := by
  funext ω p
  cases p with
  | root => rfl
  | key a =>
      change ω (.key ⟨_,_,(π * ρ).name _ _ a.name⟩) = _
      rw [name_mul]
      rfl

@[simp] lemma act_one : (1 : E.Perm).act = id := by
  funext ω p
  cases p with
  | root => rfl
  | key a =>
      change ω (.key ⟨_,_,(1 : E.Perm).name _ _ a.name⟩) = _
      rw [name_one]
      rfl

@[simp] lemma act_inv_act : π.act ∘ (π⁻¹).act = id := by rw [← act_mul, inv_mul_cancel, act_one]
@[simp] lemma inv_act_act : (π⁻¹).act ∘ π.act = id := by rw [← act_mul, mul_inv_cancel, act_one]

lemma act_surjective : Function.Surjective π.act := Function.RightInverse.surjective
  (show Function.RightInverse (π⁻¹).act π.act from congrFun π.act_inv_act)

variable {k : E.Kind} {f : E.Ω → E.Arg k}

lemma first {n name} (h : First f n name) : First (f ∘ π.act) n (π.name n k name) := by
  obtain ⟨⟨x,y,l⟩,eq,j⟩ := h
  obtain ⟨x,rfl⟩ := π.act_surjective x
  obtain ⟨y,rfl⟩ := π.act_surjective y
  refine ⟨⟨x,y,l⟩, ?_, fun m b t => j m ((π⁻¹).name _ _ b) ?_⟩
  · exact (π.arg ⟨_,_,name⟩).symm.trans (congrArg (· ∘ _) eq)
  · refine ((π⁻¹).arg ⟨_,_,b⟩).symm.trans ?_
    rw [t, Function.comp_assoc, act_inv_act, Function.comp_id]

@[simp] lemma split (k : E.Kind) (f : E.Ω → E.Arg k) :
    E.split k f ∘ π.act = E.split k (f ∘ π.act) := by
  by_cases h : ∃ n a, First f n a
  · obtain ⟨n,a,h⟩ := h
    rw [h.split_eq,(π.first h).split_eq]
    rfl
  have h' : ¬∃ n a, First (f ∘ π.act) n a := by
    rintro ⟨n,a,t⟩
    have j := (π⁻¹).first t
    rw [Function.comp_assoc, act_inv_act, Function.comp_id] at j
    exact h ⟨_,_,j⟩
  rw [Env.split, dite_eq_right h, Env.split, dite_eq_right h']
  rfl

lemma act_congr {c : E.Chart} (hc : c.Sound)
    (agree : ∀ r, Spot.root r ∈ c → π.root r = ρ.root r) (p) (hp : p ∈ c) :
    ∀ ω, p.sym (π.act ω) = p.sym (ρ.act ω) := by
  induction p using (measure Spot.level).wf.induction with
  | h p ih =>
    cases p with
    | root r =>
      have he : π.index r.color r.index = ρ.index r.color r.index :=
        congrArg Root.index (agree _ hp)
      intro ω
      change ω (.root ⟨_, π.index _ _⟩) = _
      rw [he]; rfl
    | key a =>
      have ea : a.arg ∘ π.act = a.arg ∘ ρ.act := by
        funext ω
        exact ((hc a hp).2.inter (Uses.arg a))
          (fun _ m => ih _ (Nat.lt_succ_of_le m.2) m.1 ω)
      have en : π.name _ _ a.name = ρ.name _ _ a.name :=
        Name.arg_inj ((π.arg a).symm.trans (ea.trans (ρ.arg a)))
      intro ω
      change ω (.key ⟨_, _, π.name _ _ a.name⟩) = _
      rw [en]; rfl

end Perm

variable {A : Type} {f : E.Ω → A} {s : Set E.Root} {π ρ : E.Perm}
  {P : Flow.Ports} {T : Test P E.Ω}

lemma On.congr (h : On s f) (agree : Set.EqOn π.root ρ.root s) :
    f ∘ π.act = f ∘ ρ.act := by
  obtain ⟨c,hc,w,u⟩ := h
  funext ω
  exact u fun _ m => Perm.act_congr _ _ hc (fun r t => agree (w r t)) _ m ω

lemma On.fixed (h : On s f) (fix : Set.EqOn π.root id s) : f ∘ π.act = f :=
  (h.congr (ρ := 1) fix).trans (by simp)

lemma Based.congr (h : Based s T) (agree : Set.EqOn π.root ρ.root s) :
    T.pull π.act = T.pull ρ.act := by
  unfold Test.pull
  apply Multiset.map_congr rfl
  intro r m
  exact congrArg (fun f => (⟨r.depth,r.band,f⟩ : Read P E.Ω)) ((h _ m).congr agree)

lemma Based.fixed (h : Based s T) (fix : Set.EqOn π.root id s) : T.pull π.act = T :=
  (h.congr (ρ := 1) fix).trans (by simp)

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Seat -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Requesting ordinary desks in the universal stock. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open Function

/-- Reindex a station to a color. -/
structure Code (E : Env) {A : Type} (d : Station E.C A) where
  color : E.Color
  read : color.Sym ≃ A
  back : color.st.Ω ≃ d.Ω
  iso : color.st.reel.Iso d.reel read back

lemma succ_code (X : Type) [Finite X] [Nonempty X] : ∃ n, Nonempty (Fin (n+1) ≃ X) := by
  let := Fintype.ofFinite X
  exact ⟨_, ⟨(Fintype.equivFinOfCardEq
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := X))).symm).symm⟩⟩

def code (E : Env) {A : Type} (d : Station E.C A) : E.Code d :=
  Classical.choice (by
    have := d.finite
    have := d.nonempty
    obtain ⟨n,⟨read⟩⟩ := succ_code A
    obtain ⟨h,⟨back⟩⟩ := succ_code d.Ω
    have i := d.reel.rename_iso read back
    exact ⟨⟨⟨n,h,_,i.ready d.ready⟩,read,back,i⟩⟩)

/-- Root request (issued by number); names distinct via `Seat.root`. -/
structure Seat (E : Env) {A : Type} (d : Station E.C A) where
  index : ℕ

theorem Seat.ext {E : Env} {A : Type} {d : Station E.C A} {x y : Seat E d}
    (h1 : x.index = y.index) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Seat

variable {A : Type} {d : Station E.C A} (x : E.Seat d)

def root : E.Root := ⟨(E.code d).color,x.index⟩

def read : x.root.Sym ≃ A := (E.code d).read

/-- The requested signal. -/
def sym : E.Ω → A := x.read ∘ x.root.sym

lemma support {s : Set E.Root} (h : x.root ∈ s) : On s x.sym :=
  (On.root h).map _

lemma uses {u : Set E.Spot} (h : Spot.root x.root ∈ u) : Uses u x.sym :=
  (Uses.root h).map _

lemma iso : x.root.st.reel.Iso d.reel x.read (E.code d).back := (E.code d).iso

@[simp] lemma e : x.root.e = E.rate d :=
  congrArg (· * (E.D / E.Z)) (x.iso.e d.ready.roll)

@[simp] lemma ht : x.root.ht = E.ht d :=
  congrArg (· / E.Z) (x.root.st.ready.ht_iso d.ready x.iso)

lemma root_injective : Injective (root (d := d)) :=
  fun _ _ h => Seat.ext (congrArg Root.index h)

def perm (π : E.Perm) : E.Seat d := ⟨(π.root x.root).index⟩

@[simp] lemma root_perm (π) : (x.perm π).root = π.root x.root := rfl
@[simp] lemma sym_perm (π) : (x.perm π).sym = x.sym ∘ π.act := rfl

lemma perm_of_root (π : E.Perm) (y : E.Seat d) (h : π.root x.root = y.root) :
    x.perm π = y := root_injective h

lemma sym_of_root (π : E.Perm) (y : E.Seat d) (h : π.root x.root = y.root) :
    x.sym ∘ π.act = y.sym := congrArg sym (x.perm_of_root π y h)

end Seat

theorem Perm.exists_map {ι : Type*} [Finite ι] (x y : ι → E.Root) (hx : Injective x)
    (hy : Injective y) (same : ∀ i, (x i).color = (y i).color) :
    ∃ π : E.Perm, ∀ i, π.root (x i) = y i := by
  let parts (c : E.Color) := {i // (x i).color = c}
  have inj {c : E.Color} {z : ι → E.Root} (iz : Injective z)
      (s : ∀ i, (x i).color = (z i).color) :
      Injective (fun i : parts c => (z i.1).index) :=
    fun i j h => Subtype.ext (iz (Root.ext
      (by rw [← s, ← s, i.2, j.2]) h))
  choose π eq using fun c : E.Color => Equiv.Perm.exists_extending_pair _ _
    (@inj c x hx (fun _ => rfl)) (@inj c y hy same)
  exact ⟨Perm.of π, fun i => Root.ext (same i) (eq _ ⟨i,rfl⟩)⟩

theorem Perm.exists_map_avoiding {ι : Type*} [Finite ι] (s : Finset E.Root)
    (x y : ι → E.Root) (hx : Injective x) (hy : Injective y)
    (sx : ∀ i, x i ∉ s) (sy : ∀ i, y i ∉ s)
    (same : ∀ i, (x i).color = (y i).color) :
    ∃ π : E.Perm, (∀ i, π.root (x i) = y i) ∧ Set.EqOn π.root id s := by
  have inj {z : ι → E.Root} (h : Injective z) (m : ∀ i, z i ∉ s) :
      Injective (Sum.elim z (fun r : s => r.val)) := by
    rintro (i|a) (j|b) e
    · exact congrArg _ (h e)
    · change z i = b at e; exact (m i (e.symm ▸ b.2)).elim
    · change a.val = z j at e; exact (m j (e ▸ a.2)).elim
    · exact congrArg _ (Subtype.ext e)
  obtain ⟨π,g⟩ := Perm.exists_map _ _ (inj hx sx) (inj hy sy)
    (by rintro (i|a); exact same i; rfl)
  exact ⟨π,fun i => g (.inl i), fun r m => g (.inr ⟨r,m⟩)⟩

/-- Request a family of ordinary desks. -/
structure Batch (E : Env) {I : Type} {α : I → Type} (d : (i : I) → Station E.C (α i)) where
  seat (i) : E.Seat (d i)
  inj : Injective (fun i => (seat i).root)

theorem Batch.ext {E : Env} {I : Type} {α : I → Type} {d : (i : I) → Station E.C (α i)} {x y : Batch E d}
    (h1 : x.seat = y.seat) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Batch

variable {I : Type} {α : I → Type} {d : (i : I) → Station E.C (α i)}
  (x : E.Batch d)

def root (i : I) : E.Root := (x.seat i).root
def sym (ω : E.Ω) : ∀ i, α i := fun i => (x.seat i).sym ω

def perm (π : E.Perm) : E.Batch d where
  seat i := (x.seat i).perm π
  inj := π.root.injective.comp x.inj

@[simp] lemma root_perm (π) (i) : (x.perm π).root i = π.root (x.root i) := rfl
@[simp] lemma sym_perm (π) : (x.perm π).sym = x.sym ∘ π.act := rfl

variable [Finite I]

def roots : Finset E.Root := (Set.finite_range x.root).toFinset

@[simp] lemma coe_roots : (x.roots : Set E.Root) = Set.range x.root := by simp [roots]

lemma mem (i) : x.root i ∈ x.roots :=
  Set.Finite.mem_toFinset _ |>.mpr ⟨_,rfl⟩

lemma on_roots : On x.roots x.sym :=
  On.pi (fun i => (x.seat i).support (x.mem i))

lemma uses : Uses (Chart.roots x.roots) x.sym :=
  Uses.pi fun i => (x.seat i).uses (Chart.mem_roots.mpr (x.mem i))

lemma exists_fresh (d : (i : I) → Station E.C (α i)) (s : Finset E.Root) :
    ∃ y : E.Batch d, Disjoint s y.roots := by
  let m := s.sup Root.index
  let := Fintype.ofFinite I
  let b (i) : E.Seat (d i) := ⟨(Fintype.equivFin I i).val + (m+1)⟩
  have j : Injective fun i => (b i).root := fun i k h =>
    (Fintype.equivFin I).injective (Fin.ext (Nat.add_right_cancel
      (show _ + (m+1) = _ from congrArg Root.index h)))
  let y : E.Batch d := ⟨b,j⟩
  refine ⟨y,Finset.disjoint_left.mpr ?_⟩
  intro r hr t
  obtain ⟨i,rfl⟩ := y.coe_roots ▸ (show r ∈ (y.roots : Set _) from t)
  exact Nat.not_lt_of_le (show (y.root i).index ≤ m from Finset.le_sup hr)
    (show m < _ + (m+1) from Nat.le_add_left ..)

lemma exists_perm {s : Finset E.Root} (y : E.Batch d)
    (hx : Disjoint s x.roots) (hy : Disjoint s y.roots) :
    ∃ π : E.Perm, x.perm π = y ∧ Set.EqOn π.root id s := by
  obtain ⟨π,h,w⟩ := Perm.exists_map_avoiding s x.root y.root x.inj y.inj
    (fun i => Finset.disjoint_right.mp hx (x.mem i))
    (fun i => Finset.disjoint_right.mp hy (y.mem i)) (fun _ => rfl)
  exact ⟨π, Batch.ext (funext fun i => Seat.root_injective (h i)),w⟩

end Batch
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Fast -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Divergence filter properties, cf. DeskTheory.Clock. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace fast
open Clock
variable {n : ℕ}

lemma succ {P : Clock → Prop} :
    (∀ᶠ κ in fast (n+1), P κ) ↔ ∀ᶠ d in atTop, ∀ᶠ κ in fast n, P (cons d κ) := by
  rw [Env.fast]; rfl

lemma horizon_le (n) : horizon ≤ fast n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    intro S h
    exact horizon_cons.mpr (((succ.mp h).filter_mono slow_le).mono fun _ k => ih k)

instance (n) : (fast n).NeBot := neBot_of_le (horizon_le n)

lemma coord {i} (h : i < n) : Tendsto (fun κ => κ i) (fast n) atTop := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tendsto_atTop]
    intro b
    apply succ.mpr
    cases i with
    | zero => exact (eventually_ge_atTop b).mono fun _ l => .of_forall fun _ => l
    | succ i =>
      exact .of_forall fun _ => (ih (Nat.lt_of_succ_lt_succ h)).eventually
        (eventually_ge_atTop b)

lemma lift (n) (f : ℕ → ℝ → ℝ) (h : ∀ i, Tendsto (f i) atTop atTop) :
    Tendsto (fun κ i => f i (κ i)) (fast n) (fast n) := by
  induction n generalizing f with
  | zero => exact tendsto_top

  | succ n ih =>
    intro S hS
    change ∀ᶠ κ in fast (n+1), (fun i => f i (κ i)) ∈ S
    apply succ.mpr
    refine ((h 0).eventually (succ.mp hS)).mono fun d hd => ?_
    refine ((ih (fun i => f (i+1)) (fun _ => h _)).eventually hd).mono fun κ hk => ?_
    rw [show (fun i => f i ((cons d κ) i)) = cons (f 0 d) (fun i => f (i+1) (κ i))
      by funext i; cases i <;> rfl]
    exact hk

lemma sub (n) (y) : Tendsto (fun κ => κ - y) (fast n) (fast n) :=
  lift n (fun i x => x - y i) (fun _ => tendsto_atTop_add_const_right _ _ tendsto_id)

lemma smul (n) {r : ℝ} (h : 0 < r) : Tendsto (fun κ => r • κ) (fast n) (fast n) :=
  lift n (fun _ x => r*x) (fun _ => Tendsto.const_mul_atTop h tendsto_id)

lemma limit_succ {A : Type*} [TopologicalSpace A] {a : A} {f : Clock → A} {g : ℝ → A}
    (h : ∀ᶠ d in atTop, Tendsto (fun κ => f (cons d κ)) (fast n) (𝓝 (g d)))
    (ha : Tendsto g atTop (𝓝 a)) :
    Tendsto f (fast (n+1)) (𝓝 a) := by
  apply tendsto_nhds.mpr
  intro U openU mem
  exact succ.mpr ((h.and (ha.eventually (openU.mem_nhds mem))).mono
    fun _ k => k.1.eventually (openU.mem_nhds k.2))

end fast

namespace Trace
variable (τ : E.Trace)

instance : τ.far.NeBot := by unfold far; infer_instance

lemma far_sub (y) : Tendsto (fun κ => κ - y) τ.far τ.far := fast.sub _ _
lemma far_smul {r : ℝ} (h : 0 < r) : Tendsto (fun κ => r • κ) τ.far τ.far :=
  fast.smul _ h
lemma far_w : Tendsto τ.w τ.far atTop := fast.coord (by omega)
lemma far_z : Tendsto τ.z τ.far atTop := fast.coord (by omega)
lemma far_pos : ∀ᶠ κ in τ.far, 0 < τ.w κ ∧ -τ.w κ ≤ τ.z κ := by
  filter_upwards [τ.far_w.eventually (eventually_gt_atTop 0),
    τ.far_z.eventually (eventually_ge_atTop 0)] with κ h k
  exact ⟨h,(neg_nonpos.mpr h.le).trans k⟩

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Skim -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Lemmas for manipulating explicit tests.
Proofs by function evaluation and monotonicity. -/

section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P : Ports} {Ω A : Type} {T U : Test P Ω} {d : ℝ}

lemma on_floor (T : Test P Ω) : 0 ≤ T := nonneg

lemma both {X : Test P Ω} (l : T ≤ X) (r : U ≤ X) : T + U ≤ X :=
  (add_le.mpr ⟨l,r⟩)

lemma subleft (X : Test P Ω) (l : T ≤ U) : T ≤ U + X := l.trans fst_le
lemma subright (X : Test P Ω) (l : T ≤ U) : T ≤ X + U := l.trans snd_le

lemma subtap {f : Ω → A} {e} (r : exact e f ≤ T) (l : d ≤ e) :
    exact d f ≤ T :=
  (exact_mono l).trans r

lemma tap_add [Add A] {f g : Ω → A}
    (l : exact d f ≤ T) (r : exact d g ≤ T) :
    exact d (f + g) ≤ T :=
  exact_le.mpr fun _ _ a => congrArg₂ (· + ·) (a.eq l) (a.eq r)

lemma tap_sub [Sub A] {f g : Ω → A}
    (l : exact d f ≤ T) (r : exact d g ≤ T) :
    exact d (f - g) ≤ T :=
  exact_le.mpr fun _ _ a => congrArg₂ (· - ·) (a.eq l) (a.eq r)

section
variable [AddCommGroup A]

lemma tap_of_add (g : Ω → A) {f}
    (l : exact d (f + g) ≤ T) (r : exact d g ≤ T) : exact d f ≤ T := by
  simpa using tap_sub l r

lemma tap_of_sum (f : Ω → A) {g}
    (l : exact d (f + g) ≤ T) (r : exact d f ≤ T) : exact d g ≤ T := by
  rw [add_comm] at l
  exact tap_of_add _ l r

lemma tap_of_sub (g : Ω → A) {f}
    (l : exact d (f - g) ≤ T) (r : exact d g ≤ T) : exact d f ≤ T := by
  simpa using tap_add l r

end

lemma Stitch.retain {X : Test P Ω} {Y : DeskTheory.Exact Ω}
    (l : T ≤ X) (r : T.solid.stamp 0 ≤ Y) : Stitch X Y T :=
  (show Stitch T (T.solid.stamp 0) T by simpa using stitch_dil T 1 0).up l r

lemma Stitch.retain_plain {X Y A : DeskTheory.Exact Ω}
    (l : A ≤ X) (r : A.stamp 0 ≤ Y) : Stitch X Y A :=
  retain l (by simpa)

end OAI.NumberTheory.RankCircuits.Flow.Test
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Tap -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Abbreviations for taps and incremental price comparison. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- A tap on x at depth d. -/
abbrev tap {A : Type} (x : E.Ω → A) (d : ℝ := 0) : Exact E.Ω := Test.exact d x

/-- May append X when holding Y for this fee. -/
def Trace.May (τ : E.Trace) (X Y : Exact E.Ω) (fee : ℝ := 0) : Prop :=
  ∀ v, τ.Discount v (widen (Y + X)) (widen Y) fee

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Trampoline -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open scoped Classical

/-- Inputs for one instance of simultaneous padding. Think of the depth pair (m,b)
as the fuel depth and resulting offset. Only three forward propagations are used. -/
structure Trampoline {X Y F : Type} [AddCommGroup X] [AddCommGroup Y]
    {fuel : Station E.C F} (f : E.Seat fuel) (p : Station E.C X)
    (x : E.Ω → X) (y : E.Ω → Y) (yp : E.Seat p → E.Ω → Y)
    (m b cap loss ε : ℝ) : Prop where
  xknown (τ : E.Trace) : τ.Live (tap x + tap f.sym) y
  pknown (z : E.Seat p) (τ : E.Trace) : τ.Live (tap z.sym + tap f.sym) (yp z)
  copy (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (x + z.sym) 1) (tap (x + z.sym)) cap
  forward (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (y + yp z) (1 + b)) (tap (x + z.sym) 1 + tap f.sym m) ε
  up (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (yp z) 1) (tap z.sym 1 + tap f.sym) ε
  down (z : E.Seat p) (τ : E.Trace) :
    τ.May (tap (yp z) (-(1 + b))) (tap z.sym (-1) + tap f.sym (-m)) ε

  active (z : E.Seat p) (h : f.root ≠ z.root) :
    cap ≤ (Trace.start {f.root, z.root}).H (tap z.sym + tap f.sym) (yp z) + loss

/-- Result promised on a trampoline. -/
def Bounce {X Y F : Type} {fuel : Station E.C F} (f : E.Seat fuel)
    (x : E.Ω → X) (y : E.Ω → Y) (m b err : ℝ) : Prop :=
  ∀ (τ : E.Trace) (_ : f.root ∉ τ.roots) (A : Exact E.Ω),
    τ.Good (A + tap x) →
    τ.p (A + tap x 1) + m * E.rate fuel ≤
      (τ.enlarge {f.root}).p (A + tap x + tap f.sym m + tap y (1 + b)) + err

/- Target (proved in `Bounce`): Trampoline.bounce : Bounce f x y m b (loss + 3*ε). -/

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Rename -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Context reindexing from desk tuples. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Ctx
variable {F : Flow}

structure Rename (c d : Ctx F) where
  key : c.I ≃ d.I
  agrees (i) : c.desk i = d.desk (key i)

namespace Rename
variable {c d : Ctx F} (R : Rename c d)

def send : c.Ω ≃ d.Ω :=
  (c.symbols.trans ((Equiv.piCongrRight
      (fun i => Equiv.cast (congrArg F.Sym (R.agrees i)))).trans
      (Equiv.piCongrLeft (fun j => F.Sym (d.desk j)) R.key))).trans
    d.symbols.symm

lemma apply (i : c.I) (x : c.Ω) :
    cast (congrArg F.Sym (R.agrees i)) (c.sym i x) = d.sym (R.key i) (R.send x) := by
  rw [send, sym, sym, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.trans_apply, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]
  rfl

lemma symm_apply (i : c.I) (y : d.Ω) :
    c.sym i (R.send.symm y) =
    cast (congrArg F.Sym (R.agrees i)).symm (d.sym (R.key i) y) := by
  obtain ⟨x,rfl⟩ := R.send.surjective y
  rw [← R.apply, Equiv.symm_apply_apply, cast_cast, cast_eq]

open DeskTheory DeskTheory.Proof
variable {K : Type} [Field K] [NumberField K] {S : Scene}
  {C : Config.Costs S K} {k : Kit C}
  {c d : Ctx k.flow}

lemma reindex (R : Rename c d) (v s t) :
    c.Q v (s ∘ R.key) (t.pull R.send) = d.Q v s t :=
  Kit.reindex c d R.key R.send R.agrees R.apply ..

lemma reindex_symm (R : Rename c d) (v s t) :
    d.Q v s (t.pull R.send.symm) = c.Q v (s ∘ R.key) t := by
  rw [← R.reindex, Test.pull_pull, Equiv.symm_comp_self, Test.pull_id]

lemma iso (R : Rename c d) (s) :
    (Kit.rig c (s ∘ R.key)).Iso (Kit.rig d s) R.send
      (Kit.indexLabel c d R.key R.agrees) :=
  Kit.reindex_iso c d R.key R.send R.agrees R.apply s

end Rename
end OAI.NumberTheory.RankCircuits.Flow.Ctx
end
end
end
