import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D080
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Sings
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory DeskTheory.Proof ANG Real

namespace Scenery
variable (z : Scenery) {r : Shard}

abbrev StageDoor := Flow.Ctx z.theater.P.flow

def Timbre (c : z.StageDoor) (f : c.Ω → z.Song r) :=
  ∀ v, Hue z.chart (rigSt c) (z.aperture v) (fun a => f a v)

def Range (w : ℝ) (x : z.Song r) :=
  ∀ v i, |(z.encode (x v) i : ℝ)| ≤ exp w

variable {z} {c d : z.StageDoor} {f g : c.Ω → z.Song r} {x y : ℝ} {s t : z.Song r}

lemma Range.mono (h : z.Range x s) (le : x ≤ y) : z.Range y s :=
  fun v i => (h v i).trans (exp_le_exp.mpr le)

lemma Range.neg (h : z.Range x s) : z.Range x (-s) := by
  intro v i; simpa using h v i

lemma Range.add_same (h : z.Range x s) (k : z.Range x t) : z.Range (x+1) (s+t) := by
  intro v i
  rw [Pi.add_apply,map_add,Pi.add_apply,Int.cast_add,exp_add]
  apply (abs_add_le ..).trans
  exact (add_le_add (h v i) (k v i)).trans (by nlinarith [exp_pos x,add_one_le_exp 1])

lemma Range.add (h : z.Range x s) (k : z.Range y t) :
    z.Range (max x y + 1) (s+t) :=
  (h.mono (le_max_left ..)).add_same (k.mono (le_max_right ..))

lemma Range.zero (h : z.Range x s) (hx : x < 0) : s = 0 := by
  funext v
  apply z.encode.injective
  rw [Pi.zero_apply,map_zero]
  funext i
  have u := (h v i).trans_lt (exp_lt_one_iff.mpr hx)
  norm_cast at u
  rw [abs_lt] at u
  rw [Pi.zero_apply]; omega

lemma Timbre.add (h : z.Timbre c f) (k : z.Timbre c g) : z.Timbre c (f+g) :=
  fun v => (h v).add (k v)

lemma Timbre.neg (h : z.Timbre c f) : z.Timbre c (-f) :=
  fun v => (h v).by_eq fun _ _ => congrArg Neg.neg

lemma Timbre.left (h : z.Timbre c f) : z.Timbre (c.prod d) (f ∘ Prod.fst) :=
  fun v => (hue_prod ..).mpr ((hue_fst _ _ _ (fun a => f a v)).mpr (h v))

lemma Timbre.right (h : z.Timbre c f) : z.Timbre (d.prod c) (f ∘ Prod.snd) :=
  fun v => (hue_prod ..).mpr ((hue_snd _ _ _ (fun a => f a v)).mpr (h v))

lemma timbre_of {i} {f : z.theater.P.flow.Sym (c.desk i) → z.Song r}
    (h : ∀ v, Hue z.chart (Kit.item c i) (z.aperture v) (fun a => f a v)) :
    z.Timbre c (f ∘ c.sym i) :=
  fun v => (hue_sym _ _ _ (fun a => f a v)).mpr (h v)

variable [Laws z.theater.P]

lemma Timbre.cap (h : z.Timbre c f) (hx : 0 ≤ x) (l : ∀ a, z.Range x (f a)) :
    c.ent f / z.stage.E r ≤ (x+2) / z.n := by
  refine seating c f _ (fun v => ?_)
  rw [Kit.ent_eq,par,mul_assoc z.rods,mul_div_cancel₀ _ (show (z.n : ℝ) ≠ 0 from z.stage.n_pos.ne')]
  refine (h v).capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
  rw [← z.rows]
  apply Tin.log_card_le hx (z.encode.injective.comp Subtype.val_injective)
  rintro ⟨_,a,rfl⟩ i
  exact l a v i

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Chorus.Slots
section
noncomputable section

open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

namespace Cage
variable (c : Cage D) (f : F.Slot → Row S L)

structure Ready (t : Tape S L α) : Prop where
  rows (s) : f s ∈ rows S L
  inj : Function.Injective f
  fresh (s) : f s ∉ used t

omit [Finite α] [Nonempty α] in
lemma ready (t : Tape S L α) : ∃ g : F.Slot → Row S L, Ready g t := by
  let D := rows S L \ used t
  let : Infinite D := ((rows_infinite S L).sdiff (used_fin t)).to_subtype
  let e : F.Slot ↪ D := (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding D))
  exact ⟨_,fun s => (e s).2.1,Subtype.val_injective.comp e.injective,fun s => (e s).2.2⟩

omit [Finite α] [Nonempty α] in
lemma footprint (u : Finset F.Slot) :
    used (∑ s ∈ u, c.starter (α := α) f s) = f '' u := by
  induction u using Finset.cons_induction with
  | empty => simp [used_zero]
  | cons s _ _ ih =>
    rw [Finset.sum_cons,used_add,ih,starter,used_single]
    simp [Extra.vars,vars,image_insert_eq]

omit [Finite α] [Nonempty α] in
lemma used_ignite :
    used (c.ignite (α := α) f) = range f := by simp [ignite,footprint]

omit [Finite α] in
lemma own_spawn (s) : Own (c.ignite f) (spawn (α := α) f s) := by
  rw [Own,used_ignite]
  simp [spawn,vars,variableAt]

variable {f} {t : Tape S L α}

omit [Finite α] [Nonempty α] in
lemma Ready.physical (r : Ready f t) : Physical (c.ignite (α := α) f) := by
  rw [Physical,used_ignite]; rintro _ ⟨s,rfl⟩; exact r.rows s

lemma Ready.free (r : Ready f t) (T : Theater S v α) (e : Hydro T.E) :
    T.cost (t+c.ignite f) = T.cost t := by
  suffices ∀ u : Finset F.Slot, T.cost (t + ∑ s ∈ u, c.starter f s) = T.cost t from
    this Finset.univ
  intro u
  induction u using Finset.cons_induction with
  | empty => simp
  | cons s u hs ih =>
    rw [Finset.sum_cons,add_comm (c.starter ..),←add_assoc]
    refine (e.blank _ _ ?_ _).trans ih
    rw [used_add,footprint]
    exact not_or.mpr ⟨r.fresh s,fun ⟨_,h,d⟩ => hs (r.inj d ▸ h)⟩

variable {c} {W : World S v α}

omit [Finite α] [Nonempty α] in
lemma starter_le (s : F.Slot) : c.starter (α := α) f s ≤ c.ignite f :=
  Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ s)

lemma passes (h : c.ignite f ≤ W.tape) (s : F.Slot) (p : Line C.M)
    (m : ∀ n, p n ∈ (c.book n s).pairs) :
    W.Tap (spawn f s) (plot C p) := by
  have e : W.Exposes (f s) 0 (design C (fun n => c.cut n s)) :=
    World.exposes_mem (Multiset.mem_of_le ((starter_le s).trans h)
      (Multiset.mem_singleton_self _))
  exact (e.row_line (.of_forall fun n => ⟨_,m n,fits_refl _⟩)).neg

lemma pass (h : c.ignite f ≤ W.tape) (s : F.Slot) :
    W.Tap (spawn f s) (rod (S.core 0) 0) := by
  rw [←plot_axis C]
  exact passes h s _ (fun n => by simpa [axis,rod,center] using c.center_mem n s)

lemma keeps (h : c.ignite f ≤ W.tape) (s : F.Slot) :
    W.Keeps (spawn f s) 0 (c.gates s) :=
  fun g m => ⟨0,passes h s _ (fun n => c.wall_mem n s g m)⟩

omit [Finite α] [Nonempty α] in
lemma copy_ignite {β : Type} (g : β → α) :
    copy g (c.ignite f) = c.ignite f := by
  suffices ∀ u : Finset F.Slot, copy g (∑ s ∈ u, c.starter f s)
      = ∑ s ∈ u, c.starter f s from this Finset.univ
  intro u
  induction u using Finset.cons_induction with
  | empty => simp [copy_zero]
  | cons _ _ _ ih => rw [Finset.sum_cons,Finset.sum_cons,copy_add,ih]; simp [starter,copy_single,Extra.pull]

end Cage

namespace Theater
variable (T : Theater S v α)
variable (f : F.Slot → Row S L)

def sw (s : F.Slot) : T.Voice :=
  fun u => (T.showAt u).val 0 (Cage.spawn f s)

variable {T f}
variable {c : Cage D} {u : Log S L α}

lemma sw_high (h : c.ignite f ≤ u.1) (s) : High 0 (T.sw f s u) :=
  (Cage.pass (W := T.showAt u) h s).norm_le

lemma sw_cut (h : c.ignite f ≤ u.1) (s) :
    (T.showAt u).e 0 C (D s) (T.sw f s u) = T.sw f s u :=
  (World.e_fixed (c.path s).cell).mpr
    ((Cage.keeps (W := T.showAt u) h s).band (c.path s) (Cage.pass h s).eval)

lemma Rehearsal.play_sw {R : T.Rehearsal} (h : c.ignite f ≤ R.first.tape)
    (s) : R.Plays (T.sw f s) := by
  refine R.began.mono fun B l => ⟨Cage.spawn f s,
    (c.own_spawn f s).mono (h.trans l),⟨0,?_⟩,fun _ _ => rfl⟩
  intro t e
  have le := (copy_mono t.f (h.trans l)).trans e
  rw [Cage.copy_ignite] at le
  rw [Cage.spawn,map_neg,sig_var]
  exact Cage.pass le s

end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.RankCircuits.Aero.Batch
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}

def weight (x : Fin n → ℕ) : ℝ := ∑ i, x i

@[simp] lemma weight_zero : weight (0 : Fin n → ℕ) = 0 := by simp [weight]

lemma weight_nn (x : Fin n → ℕ) : 0 ≤ weight x := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma le_weight (x : Fin n → ℕ) (i) : (x i : ℝ) ≤ weight x :=
  Finset.single_le_sum (f:=fun j => (x j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)

abbrev Batch (n : ℕ) (m : ℝ) := {x : Fin n → ℕ // weight x ≤ max 0 m}

instance (m) : Zero (Batch n m) := ⟨0, by simp⟩

@[simp] lemma val_batch_zero (m) : (0 : Batch n m).val = 0 := rfl

lemma batch_le {m} (x : Batch n m) (hm : 0 ≤ m) : weight x.1 ≤ m :=
  x.property.trans (max_le hm le_rfl)

abbrev Segment (m : ℝ) := Fin (⌊m⌋₊+1)

lemma seg_le {m} (hm : 0 ≤ m) (i : Segment m) : (i.val : ℝ) ≤ m :=
  (Nat.le_floor_iff hm).mp (Nat.le_of_lt_succ i.isLt)

noncomputable def readBatch {m m' : ℝ} (h : max 0 m ≤ m') : Batch n m ↪ (Fin n → Segment m') where
  toFun x i := ⟨x.val i, Nat.lt_succ_iff.mpr (Nat.le_floor ((le_weight _ i).trans (x.property.trans h)))⟩
  inj' _ _ e := Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))

instance (m) : Finite (Batch n m) := Finite.of_injective _ (readBatch le_rfl).injective

instance : Unique (Batch n 0) := Unique.mk ⟨0⟩ (fun x => Subtype.ext (funext fun i => by
  simpa using (le_weight x.val i).trans (batch_le x le_rfl)))

def mass (X : Type) := Real.log (Nat.card X)

lemma mass_nn (X) : 0 ≤ mass X := Real.log_natCast_nonneg _

@[simp] lemma mass_prod [Finite α] [Finite β] [Nonempty α] [Nonempty β] :
    mass (α × β) = mass α + mass β := by simp [mass,Real.log_mul, Nat.card_pos.ne']

@[simp] lemma mass_pi {I : Type} [Fintype I] (X : I → Type) [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    mass (∀ i, X i) = ∑ i, mass (X i) := by
  simp [mass,Nat.card_pi,Real.log_prod,Nat.card_pos.ne']

lemma mass_inj [Finite α] [Finite β] [Nonempty α] (e : α ↪ β) : mass α ≤ mass β :=
  Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ e.injective)

lemma mass_segment {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) :
    mass (Segment (d*t)) ≤ Real.log t + Real.log (d+1) := by
  simp only [mass,Segment,Nat.card_fin,Nat.cast_add,Nat.cast_one]
  rw [← Real.log_mul (by positivity) (by positivity), mul_comm t,add_mul,one_mul]
  exact Real.log_le_log (by positivity) (add_le_add (Nat.floor_le (by positivity)) ht)

lemma mass_batch {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) :
    mass (Batch n (d*t)) ≤ n*(Real.log t + Real.log (d+1)) := by
  refine (mass_inj (readBatch (max_le (by positivity) le_rfl))).trans ?_
  simp only [mass_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mass_segment hd ht) (Nat.cast_nonneg _)

lemma mass_limit {a b : ℝ} {T : ℝ → Type}
    (h : ∀ t, 1 ≤ t → mass (T t) ≤ a * Real.log t + b) :
    Tendsto (fun t => mass (T t) / t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ (g := fun t => (a * Real.log t + b) / t) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using div_nonneg (mass_nn _) ht
  · filter_upwards [eventually_ge_atTop 1] with t ht using
      div_le_div_of_nonneg_right (h _ ht) (by positivity)
  · simpa [add_div,mul_div_assoc] using!
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul a).add
        ((tendsto_const_nhds (x:=b)).div_atTop tendsto_id)

lemma seg_limit {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun t : ℝ => mass (Segment (d*t)) / t) atTop (𝓝 0) :=
  mass_limit (a:=1) (b:=_) (fun _ h => by rw [one_mul]; exact mass_segment hd h)

lemma batch_limit (n) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun t : ℝ => mass (Batch n (d*t)) / t) atTop (𝓝 0) :=
  mass_limit (fun _ h => (mass_batch hd h).trans_eq (mul_add ..))
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Laws
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum

theorem exists_laws [WAPI] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {C : Config.Costs S K} (A : Arenas C) :
    ∃ P : Setup K S, Laws P := by
  obtain ⟨k, ⟨E⟩⟩ := exists_estate A
  exact ⟨k.setup, @Laws.mk _ _ _ _ _ E.probing E.grading E.angular E.sensors⟩

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Tape
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems DeskTheory DeskTheory.Proof ANG Real

namespace Scenery
variable (z : Scenery) {r : Shard}

abbrev Duo (r : Shard) := z.stage.Pair r

local instance rawAdd102 : AddCommMonoid (z.Raw r).Sig :=
  (z.Raw r).add.toAddCommMonoid
local instance rawModule102 : Module (z.stage.g r).𝕜 (z.Raw r).Sig :=
  (z.Raw r).mod
local instance stereoAdd102 : AddCommMonoid (z.Stereo r).Sig :=
  (z.Stereo r).add.toAddCommMonoid
local instance stereoModule102 : Module (z.stage.g r).𝕜 (z.Stereo r).Sig :=
  (z.Stereo r).mod
local instance duoAdd102 : AddCommMonoid (z.Duo r).Sig :=
  (z.Duo r).add.toAddCommMonoid
local instance duoModule102 : Module (z.stage.g r).𝕜 (z.Duo r).Sig :=
  (z.Duo r).mod
local instance packedAdd102 : AddCommMonoid (Shape.pi fun _ : z.Pad => z.Raw r).Sig :=
  (Shape.pi fun _ : z.Pad => z.Raw r).add.toAddCommMonoid
local instance packedModule102 : Module (z.stage.g r).𝕜 (Shape.pi fun _ : z.Pad => z.Raw r).Sig :=
  (Shape.pi fun _ : z.Pad => z.Raw r).mod

def record : z.Song r →+ (z.Raw r).Label where
  toFun f i := (z.Raw r).coord.symm (fun a => z.encode (f (i,a.1)) a.2)
  map_zero' := by funext; simp; rfl
  map_add' _ _ := by funext; simp

lemma record_coord (f : z.Song r) (v : z.Seat r) (i) :
    (z.Raw r).coord (z.record f v.1) (v.2,i) = z.encode (f v) i :=
  congrFun ((z.Raw r).coord.apply_symm_apply _) _

def replay (b : (z.Raw r).Label) : z.Song r :=
  fun v => z.decode (fun i => ((z.Raw r).coord (b v.1) (v.2,i)).valMinAbs)

lemma replay_coord (b : (z.Raw r).Label) (v) (i) :
    z.encode (z.replay b v) i = ((z.Raw r).coord (b v.1) (v.2,i)).valMinAbs :=
  congrFun (z.encode.apply_symm_apply _) _

@[simp] lemma record_replay (b : (z.Raw r).Label) :
    z.record (z.replay b) = b := by
  funext i
  apply (z.Raw r).coord.injective
  funext j
  obtain ⟨l,j⟩ := j
  rw [z.record_coord _ (i,l) j,replay_coord,ZMod.coe_valMinAbs]

@[simp] lemma replay_zero : z.replay (0 : (z.Raw r).Label) = 0 := by
  funext v; apply z.encode.injective; funext i
  rw [replay_coord, Pi.zero_apply,map_zero,Pi.zero_apply,ZMod.valMinAbs_zero,
      Pi.zero_apply,map_zero,Pi.zero_apply]

def channel : z.Path → (z.Duo r).Hom (z.Raw r)
  | .inl j => (z.pick r j).comp (LinearMap.fst ..)
  | .inr j => (z.pick r j).comp (LinearMap.snd ..)

lemma channel_ext {b c : (z.Duo r).Sig}
    (h : ∀ a, z.channel a b = z.channel a c) : b = c :=
  Prod.ext
    ((z.pack r).injective (funext fun j => h (.inl j)))
    ((z.pack r).injective (funext fun j => h (.inr j)))

abbrev album (b : (z.Duo r).Label) (a) :=
  z.replay (fun i => z.channel a (b i))

lemma album_injective : Function.Injective (@album z r) :=
  fun _ _ h => funext fun _ => z.channel_ext fun a =>
    congrFun (by simpa only [album,record_replay] using congrArg z.record (congrFun h a)) _

lemma album_eq (b : (z.Duo r).Label) (a v) :
    z.album b a v = z.unpack a (z.stage.lineLift r v.1 v.2 b) := by
  cases a <;> rfl

lemma album_coord (b : (z.Duo r).Label) (a v i) :
    z.encode (z.album b a v) i = z.stage.lineLift r v.1 v.2 b (z.walk a i) := by
  rw [album_eq]; exact congrFun (z.encode.apply_symm_apply _) _

abbrev Demo (r : Shard) := z.theater.Reg r (z.Duo r)

lemma hue_album {p : z.Demo r} (h : z.theater.Tone r _ p) (a v) :
    Hue z.chart (Kit.st p.desk.2) (z.aperture v) (fun u => z.album (p.signal u) a v) := by
  refine Hue.by_pi (fun i u => z.encode (z.album (p.signal u) a v) i)
    (fun i => ?_) (fun _ _ e => z.encode.injective (funext e))
  have eq := funext fun u => z.album_coord (p.signal u) a v i
  erw [eq]
  let s := z.stage.line r v.2 (z.walk a i)
  have e : z.aperture v = z.stage.site v.1.2 ((z.Duo r).cell s) := by cases a <;> rfl
  rw [e]
  exact Hue.by_eq (h v.1 s) fun _ _ => congrArg ZMod.valMinAbs

lemma timbre_album {p : z.Demo r} (h : z.theater.Tone r _ p) (a) :
    z.Timbre p.desk.2.ctx (fun u => z.album (p.signal u) a) :=
  timbre_of (c := p.desk.2.ctx) (i := ())
    (f := fun u => z.album (p.signal u) a) (z.hue_album h a)

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Marina.Klaxon
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory DeskTheory.Proof ANG
open OAI.NumberTheory.RankCircuits.Flow (Test)

namespace Scenery
variable (z : Scenery) {p : Nat.Primes}

abbrev Port (p : Nat.Primes) := Atlas z.toStationField p z.n z.bar

namespace LandInstances102
scoped instance {k : StationField} {q : Nat.Primes} {n : ℕ} {b : ℝ}
    {B : Atlas k q n b} {J : Type} : LE (B.Land J) :=
  inferInstanceAs (LE (∀ c : B.Chip, c.P.Rack J))
scoped instance {k : StationField} {q : Nat.Primes} {n : ℕ} {b : ℝ}
    {B : Atlas k q n b} {J : Type} : Min (B.Land J) :=
  inferInstanceAs (Min (∀ c : B.Chip, c.P.Rack J))
end LandInstances102
open scoped LandInstances102

abbrev scanTime : ℝ := 2*z.bar*z.n

abbrev Tape (I : Type) := I × Arch z.K → ℤ

variable (A : z.Port p) {I : Type}

def quay (X : A.Land I) (v : FinEmb z.K p) :
    Scanner.Panel A.g (A.P v) (I × Arch z.K) :=
  fun i => flat z.kit.b ((A.P v).trace (X ⟨v,i⟩))

def charge (X Y : A.Land I) (v : FinEmb z.K p) :=
  ∑ i, (A.g.cell i).mu * (A.P v).len (X ⟨v,i⟩) (Y ⟨v,i⟩)

abbrev horn (v) := A.scanner v (Wind.frame z.chart)

lemma quay_floor {X : A.Land I} (h : A.sea I ≤ X) (v) :
    (z.horn A v).floor (I × Arch z.K) ≤ z.quay A X v := by
  intro i
  let c : A.Chip := ⟨v,i⟩
  change c.D.floor _ ≤ _
  rw [quay, ← c.D.flat_plinth z.kit.b, flat_le, ← c.P.trace_crate]
  exact fun _ hm => h c hm

variable [Finite I] {T : Type} [Finite T] {α : Type}

def klaxon (X : A.Land I) (v : FinEmb z.K p) (d : ℝ) (x : α → T → z.Tape I) :
    Sheet z.scene p α :=
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite T
  ∑ j, (z.horn A v).scan d (fun a => x a j) (z.quay A X v)

lemma klaxon_eq [Fintype I] [Fintype T] (X : A.Land I) (v : FinEmb z.K p) (d : ℝ)
    (x : α → T → z.Tape I) :
    z.klaxon A X v d x = ∑ j, (z.horn A v).scan d (fun a => x a j) (z.quay A X v) := by
  unfold klaxon
  rw [Subsingleton.elim (Fintype.ofFinite I) ‹Fintype I›,
      Subsingleton.elim (Fintype.ofFinite T) ‹Fintype T›]

variable (X : A.Land I) (v : FinEmb z.K p) (d : ℝ) (x : α → T → z.Tape I)

lemma klaxon_pull {β} (f : β → α) :
    (z.klaxon A X v d x).pull f = z.klaxon A X v d (x ∘ f) := by
  simp only [klaxon,Test.sum_pull,Scanner.scan_pull]; rfl

lemma klaxon_shift (e) :
    (z.klaxon A X v d x).shift e = z.klaxon A X v (d+e) x := by
  simp only [klaxon,Test.sum_shift,Scanner.scan_shift]

lemma klaxon_additive [AddCommGroup α] (g : α →+ (T → z.Tape I)) :
    (z.klaxon A X v d g).Additive := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite T
  exact Test.additive_sum fun j _ =>
    (z.horn A v).scan_additive d ((Pi.evalAddMonoidHom _ j).comp g) _

lemma klaxon_bounded : (z.klaxon A X v d x).Bounded d := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite T
  exact Test.bounded_sum.mpr (fun _ _ => Scanner.scan_bounded _ _ _ _)

def alarmFee (c : z.StageDoor) (s : c.Ω → T → z.Tape I) :=
  rate c v (z.klaxon A X v z.scanTime s)

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Chorus.Flash
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

namespace Theater
variable {T : Theater S v α} {c : Cage D} {f : F.Slot → Row S L}

open World

def LitVoice (T : Theater S v α) (c : Cage D) (f : F.Slot → Row S L)
    (z : Sig S L α) (x : T.Voice) :=
  Own (c.ignite f) z ∧
  ∀ u, c.ignite f ≤ u.1 →
    (T.showAt u).Eval 0 z ∧ (T.showAt u).val 0 z = x u ∧
    (T.showAt u).Steep z 0 (west C c.r)

lemma lit_slot (s) : T.LitVoice c f (Cage.spawn f s) (T.sw f s) :=
  ⟨c.own_spawn f s,fun _ h =>
    ⟨(Cage.pass h s).eval,rfl,Cage.keeps h s _ (c.warm s)⟩⟩

lemma LitVoice.mul {z w} {x y : T.Voice}
    (a : T.LitVoice c f z x) (b : T.LitVoice c f w y) :
    T.LitVoice c f (z*w) (fun u => x u * y u) :=
  ⟨a.1.mul b.1,fun u h =>
    let ⟨e,v,k⟩ := a.2 u h
    let ⟨g,t,l⟩ := b.2 u h
    ⟨e.mul g,by rw [e.val_mul g,v,t],
      steep_mul (a := -c.r) (b := -c.r) k l (by change _ ≤ -c.r; linarith only [c.pos])⟩⟩

lemma LitVoice.sum {z : I → Sig S L α} {x : I → T.Voice} (s : Finset I)
    (g : ∀ i, T.LitVoice c f (z i) (x i)) :
    T.LitVoice c f (∑ i ∈ s, z i) (fun u => ∑ i ∈ s, x i u) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by simp [Own,vars],fun u _ =>
      ⟨eval_zero _ _,val_zero _ _,0,tap_zero _ _⟩⟩
  | cons i _ _ ih =>
    simp only [Finset.sum_cons]
    refine ⟨(g i).1.add ih.1,fun u h => ?_⟩
    obtain ⟨e,v,k⟩ := (g i).2 u h
    obtain ⟨e',v',k'⟩ := ih.2 u h
    exact ⟨e.add e',by rw [e.val_add e',v,v'],k.add k'⟩

lemma lit_quad (j : F.Entry) :
    T.LitVoice c f (F.emit (Cage.spawn f) j)
      (fun u => F.emit (fun s => T.sw f s u) j) :=
  LitVoice.sum _ (fun _ => (lit_slot _).mul (lit_slot _))

lemma LitVoice.cmd {z} {x : T.Voice} (a : T.LitVoice c f z x)
    {b} (le : c.ignite f ≤ (b : Log S L α).1) (d : ℝ) :
    T.Cmd b (fun u => High d (x u)) (rodTap z d) :=
  T.cmd_guarded b (a.1.mono le) (fun u h =>
    let ⟨e,v,k⟩ := a.2 u (le.trans h)
    ⟨e,v,(keeps_singleton.mpr k).guard,_,Finset.mem_singleton_self _,neg_neg_of_pos c.pos⟩) _

variable (T) in

def Shines (f : F.Slot → Row S L) (a : ℝ) (h : F.I → ℝ) (u : Log S L α) :=
  (∀ s, High a (T.sw f s u)) ∧
  ∀ j, High (2*a+h j.1) (F.emit (fun s => T.sw f s u) j)

lemma cmd_flash {b : Log S L α} (le : c.ignite f ≤ b.1) (a : ℝ) (h : F.I → ℝ) :
    T.Cmd b (T.Shines f a h) (Cage.flash f a h) := by
  simpa only [Finset.mem_univ,forall_const] using!
    ((Cmd.sum (fun s => (lit_slot (T := T) s).cmd le a) Finset.univ).add
      (Cmd.sum (fun j => (lit_quad j).cmd le (2*a+h j.1)) Finset.univ))

end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.RankCircuits.Aero.Case
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}

structure Mesh where
  gap : Band → ℕ → ℝ
  pos (b i) : 0 < gap b i

def Mesh.span (M : Mesh) (b : Band) (f : α → β) := M.gap b (Nat.card (Set.range f))

lemma Mesh.span_pos (M : Mesh) (b : Band) (f : α → β) : 0 < M.span b f := M.pos ..

def Mesh.step (M : Mesh) (z : Sensor K α) := M.span z.band z.read

lemma Mesh.step_pos (M : Mesh) (z : Sensor K α) : 0 < M.step z := M.pos ..

abbrev Pick (n : ℕ) := Option (Fin n × Fin n)

def cut (m : ℝ) (i : Fin n) : ℝ := m * (i.val + 1)

lemma cut_nn {m : ℝ} (h : 0 ≤ m) (i : Fin n) : 0 ≤ cut m i :=
  mul_nonneg h (by positivity)

lemma cut_le {m : ℝ} (h : 0 ≤ m) (i : Fin n) : cut m i ≤ m * n :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) h

def cutP (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.1)

def cutM (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.2)

lemma cutP_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutP m o := by
  cases o; exact le_rfl; exact cut_nn h _

lemma cutP_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutP m o ≤ m * n := by
  cases o; exact mul_nonneg h (Nat.cast_nonneg _); exact cut_le h _

lemma cutM_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutM m o := by
  cases o; exact le_rfl; exact cut_nn h _

lemma cutM_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutM m o ≤ m * n := by
  cases o; exact mul_nonneg h (Nat.cast_nonneg _); exact cut_le h _

def units (o : Pick n) : ℝ := Option.elim o 0 (fun _ => n)

def tick (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  b.a * cutP m o + b.b * cutM m o

lemma tick_nn (b) {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ tick b m o :=
  (add_nonneg) (mul_nonneg b.pos.le (cutP_nn h o)) (mul_nonneg b.pos'.le (cutM_nn h o))

def drift (t : ℝ) (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  units o * (Real.log t + Real.log (reach b)) + tick b m o / 2

def debit (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) : ℝ :=
  (z.plus-z.minus) * drift t z.band (M.step z) o

lemma debit_eq (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) :
    debit M t z o = units o * ideal t z + z.size * tick z.band (M.step z) o := by
  unfold debit drift ideal Sensor.plus Sensor.minus
  ring

abbrev pair {R X Y : Type} (p q : R) : Layout R (X × Y) :=
  (Layout.atom p X).prod (.atom q Y)

def cell {R : Type} [CommSemiring R] (x : R) (j k : ℕ) := (j.choose k : R) * x ^ (j-k)

def brick {R : Type} [CommSemiring R] (x : Fin n → R) (j k : Fin n → ℕ) :=
  ∏ i, cell (x i) (j i) (k i)

@[simp] lemma brick_zero {R : Type} [CommSemiring R] (x : Fin n → R) :
    brick x 0 0 = 1 := by simp [brick,cell]

lemma map_brick {R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T)
    (x : Fin n → R) (j k) : f (brick x j k) = brick (f ∘ x) j k := by simp [brick,cell]

def wave {R : Type} (P : Market R L) (p q : R) (r s : ℝ) (x : α → L) :
    Ledger P (Fin n → α) :=
  post P (pair p q) (fun (e : Batch n r × Batch n s) a => brick (x ∘ a) e.1 e.2)

@[simp] lemma wave_nil {R : Type} (P : Market R L) (p q : R) (x : α → L) :
    wave (n:=n) P p q 0 0 x = 0 := by
  rw [wave,← post_zero]
  let : Unique (Batch n 0 × Batch n 0) := ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  refine post_eq (Equiv.ofUnique ..) (fun _ _ _ _ => trivial) ?_
  intro e
  rw [Subsingleton.elim e (0,0)]
  ext; simp

def packet (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) (o : Pick n) : Ledger P (Fin n → α) :=
  wave P (S.core z.plus) (S.core z.minus)
    (cutP (M.step z) o * t) (cutM (M.step z) o * t) (fun a => σ (z.read a)) +
  coin (-debit M t z o)

@[simp] lemma packet_none (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) :
    packet (n:=n) P σ M t z none = 0 := by
  simp [packet,debit_eq,units,tick,cutP,cutM]

def boxes (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (n : ℕ) (t : ℝ) :
    Config S K α →+ Set (Ledger P (Fin n → α)) where
  toFun x :=
    {repeatBy (Fin n) (notes P x)} +
      (x.sensors.map fun z => Set.range (packet P σ M t z)).sum
  map_zero' := by simp; rfl
  map_add' := by
    intros; simp only [map_add, sensors_add,Multiset.map_add,Multiset.sum_add]
    rw [add_add_add_comm,Set.singleton_add_singleton]

variable {P : Market S.Site L} {σ : K →+* L} {M : Mesh} {t : ℝ}

@[simp] lemma boxes_sensor (z : Sensor K α) :
    boxes P σ M n t (sensor z) = Set.range (packet P σ M t z) := by simp [boxes]

variable [Finite α] [Nonempty α]

@[simp] lemma boxes_record {B : Type} (p : S.Site) (f : α → B) :
    boxes P σ M n t (record p f) = {repeatBy (Fin n) (stamp P p f)} := by simp [boxes]

lemma boxes_finite (x : Config S K α) :
    (boxes P σ M n t x).Finite := by
  induction x using Config.induction_on
  case add h g => rw [map_add]; exact h.add g
  case zero => rw [map_zero]; exact Set.finite_singleton _
  case mask => rw [boxes_sensor]; exact Set.finite_range _
  case record => rw [boxes_record]; exact Set.finite_singleton _

lemma base_mem_boxes (x : Config S K α) :
    repeatBy (Fin n) (notes P x) ∈ boxes P σ M n t x := by
  induction x using Config.induction_on
  case add h g =>
    rw [map_add,map_add,map_add]
    exact Set.add_mem_add h g
  case mask => rw [notes_sensor,map_zero,boxes_sensor]; exact ⟨_,packet_none ..⟩
  all_goals simp
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.RankCircuits.DeskTheory.Bloom
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {S : Scene}

theorem harvest [PrismAPI] (pnt : PNT.Basic) (P : Setup K S) [Laws P] :
    Harvest P := by
  have := wapi_of_prism
  exact {
    high := fun _ _ s _ t => Fieldwork.high pnt s t
    highSub := Fieldwork.highSub pnt
    low := fun _ _ s _ t _ h => Fieldwork.low pnt s t h
  }

theorem bloom [PrismAPI] (pnt : PNT.Basic)
    {C : Config.Costs S K} (A : Arenas C) :
    ∃ P : Setup K S, Laws P ∧ Harvest P := by
  have := wapi_of_prism
  obtain ⟨P,l⟩ := exists_laws A
  exact ⟨P,l,harvest pnt P⟩

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Timbre
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory Frost

namespace Scenery
variable (z : Scenery) {r : Shard}

abbrev Chord (r : Shard) := z.Seat r → SpectrumWire z.K z.L

def sing : z.Song r →+ z.Chord r where
  toFun x v := spray (x v)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def play (A : z.Col) : z.Chord r →+ z.Chord r where
  toFun x v := act A (x v)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem play_zero (x : z.Chord r) : z.play 0 x = 0 :=
  funext fun _ => funext fun _ => Matrix.zero_mulVec _

theorem play_one [DecidableEq z.L] (x : z.Chord r) : z.play 1 x = x :=
  funext fun _ => funext fun _ => Matrix.one_mulVec _

theorem play_add (A B : z.Col) (x : z.Chord r) :
    z.play (A+B) x = z.play A x + z.play B x :=
  funext fun _ => funext fun _ => Matrix.add_mulVec ..

theorem play_mul (A B : z.Col) (x : z.Chord r) :
    z.play (A*B) x = z.play A (z.play B x) :=
  funext fun _ => funext fun _ => (Matrix.mulVec_mulVec ..).symm

variable [PrismAPI]

private def build102 {J B : Type} [AddCommGroup B] {R : Prop}
    (m : R → Mark z.theater.P B) : Mark z.theater.P (J → B) :=
  Mark.all fun v : J => Mark.all fun k : PLift R =>
    (m k.down).pull (Pi.evalAddMonoidHom (fun _ : J => B) v)

private lemma checkBuild102 {J B α : Type} [AddCommGroup B] {R : Prop}
    (m : R → Mark z.theater.P B) (d : Desk z.theater.P α) (f : α → J → B) :
    (z.build102 m).check d f ↔ ∀ v k, (m k).check d (fun i => f i v) :=
  ⟨fun h v k => h v ⟨k⟩,fun h v k => h v k.down⟩

set_option maxRecDepth 8192 in
def shade (s : Stamp) : Mark z.theater.P (z.Chord r) :=
  z.build102 (J:=z.Seat r) (B:=SpectrumWire z.K z.L)
    (fun h : z.Rings s => crayon z.theater.P z.L z.n (z.core s h))

set_option maxRecDepth 16384 in
lemma checkSong102 {α} (s : Stamp) (d : Desk z.theater.P α) (f : α → z.Chord r) :
    (z.shade s).check d f ↔ ∀ v k,
      (crayon z.theater.P z.L z.n (z.core s k)).check d (fun i => f i v) :=
  z.checkBuild102 (J:=z.Seat r)
    (fun k : z.Rings s => crayon z.theater.P z.L z.n (z.core s k)) d f

set_option maxRecDepth 16384 in
lemma shade_mono {s t} (h : t ≤ s) :
    (z.shade (r := r) s).Stronger (z.shade t) := by
  intro α d f a
  apply (z.checkSong102 t d f).mpr
  intro v k
  exact crayon_mono z.n (z.core_mono (s:=t) (t:=s) (hs:=k) (ht:=z.rings_mono h k) h)
    ((z.checkSong102 s d f).mp a v (z.rings_mono h k))

set_option maxRecDepth 8192 in
lemma shade_play (s : Stamp) (A) :
    (z.shade (r := r) s).Stronger ((z.shade s).pull (z.play A)) :=
  fun a v k => act_crayon _ _ _ (a v k)

set_option maxRecDepth 16384 in
lemma shade_sing {α} (s : Stamp) (d : Desk z.theater.P α) (x : α → z.Song r) :
    (z.shade s).check d (fun a => z.sing (x a)) ↔
    ∀ v, z.Hears d s (fun a => x a v) :=
  (z.checkSong102 s d (fun a => z.sing (x a))).trans
    (forall_congr' fun v => forall_congr' fun k =>
      spray_iff z.n (z.core s k) d (fun a => x a v))

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory
-- OAI.NumberTheory.EllipticRank.Low.Facet
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
structure Facet (p:b.P) (a:b.W) (X:b.Q.H.Obj) where
 high:Band b.Q.H (core a)
 low:Band b.H a
 lit:(b.ruby p).Lit high low
 plate:(HX.Obj.Iso (X) (high.obj))
namespace Facet
variable {b} {p:b.P} {X Y:b.Q.H.Obj}
def space (b:Booth):= ((b.Q.H.zoneSpace.prod b.Q.H.zoneSpace).prod
 (b.H.zoneSpace.prod b.H.zoneSpace)).prod b.Q.H.zoneSpace
instance:Law (b.Facet p a X) (space b):=
 Law.pull (β:= Σ z:Band b.Q.H (core a) × Band b.H a,(HX.Obj.Iso (X) (z.1.obj)))
   (fun h=> ⟨(h.high,h.low),h.plate⟩)
instance:AllLegal (b.Facet p a X):= ⟨fun h I=>
 ⟨⟨legal_all h.high I,legal_all h.low I⟩,legal_all h.plate I⟩⟩
theorem legal_mk:Legal (@mk b):=by
 apply legal_fun; intro I₀ p hp; apply plot_fun; intro J3 ρ3 a ha; apply plot_fun; intro J5 ρ5 X hX; apply plot_fun; intro J7 ρ7 u hu; apply plot_fun; intro J9 ρ9 v hv; apply plot_fun; intro J11 ρ11 k hk; apply plot_fun; intro I ρ13 F hF; have hu:= (((hu.reindex ρ9).reindex ρ11).reindex ρ13); have hv:= ((hv.reindex ρ11).reindex ρ13)
 exact ⟨⟨hu,hv⟩,hF⟩
theorem legal_high:Legal (@high b):=by
 apply legal_fun; intro I₀ p hp; apply plot_fun; intro J3 ρ3 a ha; apply plot_fun; intro J5 ρ5 X hX; apply plot_fun; intro I ρ7 u hu; exact hu.1.1
theorem legal_low:Legal (@low b):=by
 apply legal_fun; intro I₀ p hp; apply plot_fun; intro J3 ρ3 a ha; apply plot_fun; intro J5 ρ5 X hX; apply plot_fun; intro I ρ7 u hu; exact hu.1.2
theorem legal_plate:Legal (@plate b):=by
 apply legal_fun; intro I₀ p hp; apply plot_fun; intro J3 ρ3 a ha; apply plot_fun; intro J5 ρ5 X hX; apply plot_fun; intro I ρ7 u hu; let p:= fun i=>p (ρ3 (ρ5 (ρ7 i))); let a:= fun i=>a (ρ5 (ρ7 i)); let X:= fun i=>X (ρ7 i); exact hu.2
variable (h:b.Facet p a X)
abbrev obj:= h.low.obj
theorem legal_obj:Legal (@obj b):=by
 refine legal_fun fun _ a ha=>plot_fun fun _ r p _=>plot_fun fun _ u X _=>
   plot_fun fun I v g hg=> ?_
 exact ((Band.legal_obj I).app (((ha.reindex r).reindex u).reindex v)).app hg.1.2
theorem has_gate: ∃ T,Portal.Maps T h.lit.gate h.plate.hom (Hom.id _):=
 have id:(Hom.id h.obj).Bijective:= (Iso.refl _).bijective
 Portal.exists_left h.plate.injective id.1 (by rw [h.plate.range_eq,id.2.range]; exact Portal.top _)
def gate:Portal b.tune X h.obj:= h.has_gate.choose
theorem maps_plate:h.gate.Maps h.lit.gate h.plate.hom (Hom.id _):= h.has_gate.choose_spec
theorem view (z):h.lit.gate.view (b.tune.shot h.plate.hom z)=h.gate.view z:=by
 simpa using h.maps_plate z
theorem maps_symm:h.lit.gate.Maps h.gate h.plate.symm.hom (Hom.id _):=by
 apply Portal.Maps.cancel_mono _ h.maps_plate h.plate.injective
 have:h.plate.hom.comp h.plate.symm.hom=Hom.id _:=by apply Hom.ext; intro x; rw [Hom.comp_apply,Hom.id_apply]; exact h.plate.apply_symm_apply x
 rw [this,Hom.id_comp]; exact Portal.id _
theorem test {U:X.Sub} {u:h.obj.Sub}:
   h.gate.Matches U u ↔ h.lit.gate.Matches (h.plate.image U) u:=
 have e:(Hom.id _).image u=u:= Iso.image_refl u
 ⟨fun g=>by simpa only [e] using h.maps_plate.image g,
  fun g=>by simpa only [Iso.symm_image_image,e] using h.maps_symm.image g⟩
theorem roll {U:X.Sub} {u:h.obj.Sub} (e:h.gate.Matches U u)
   {T t} (k:b.t.Fix T t):h.gate.Matches (U.roll T) (u.roll t):=by
 rw [h.test,Hom.image_roll]
 exact b.gate_roll _ (h.test.mp e) k
theorem back {U:X.Sub} {u:h.obj.Sub} (e:h.gate.Matches U u)
   {T t} (k:b.t.Fix T t):h.gate.Matches (U.back T) (u.back t):=by
 have q (W:X.Sub):h.plate.image W=h.plate.symm.preimage W:=by
   rw [Iso.preimage_eq,Iso.symm_symm]
 rw [h.test,q,Hom.preimage_back,← q]
 exact b.gate_back _ (h.test.mp e) k
theorem stable {F:(HX.Hom (X) (X))} {f:(HX.Hom (h.obj) (h.obj))} (e:h.gate.Maps h.gate F f)
   (k: ∀ U,F.image U≤ U) (w:h.obj.Sub):f.image w≤ w:=by
 have g:= h.maps_plate.comp (e.comp h.maps_symm)
 rw [Hom.id_comp,Hom.comp_id] at g
 refine b.stable _ g (fun U=> ?_) w
 rw [Hom.image_comp,Hom.image_comp,Hom.image_le,Iso.image_symm]
 exact k _
variable {R:Band b.Q.H (core a)} {r:Band b.H a}
abbrev blank (i:(b.ruby p).Lit R r):b.Facet p a R.obj:=
 ⟨_,_,i,Iso.refl _⟩
theorem legal_blank:Legal (@blank b):=by
 refine legal_fun fun _ a ha=>plot_fun fun _ t p _=>plot_fun fun _ u R hR=>
   plot_fun fun _ v r hr=>plot_fun fun I w i _=> ?_
 have X:= (hR.reindex v).reindex w
 have k:= (Cable.legal_core (r:=b.reel)).map ((((ha.reindex t).reindex u).reindex v).reindex w)
 exact ⟨⟨X,hr.reindex w⟩,Iso.legal_refl.map ((Band.legal_obj.map k).app X)⟩
theorem gate_blank (i:(b.ruby p).Lit R r):(blank i).gate=i.gate:=by
 apply Portal.viewExt739; apply AddEquiv.ext; intro z
 rw [← view]
 change i.gate.view (b.tune.shot (Hom.id _) z)=_
 rw [Tune.shot_id,Hom.id_apply]
def relabel (e:Y=X):b.Facet p a Y:= e.symm ▸ h
theorem legal_relabel:Legal (@relabel b):=by
 apply legal_fun; intro I₀ a ha; apply plot_fun; intro J3 ρ3 p hp; apply plot_fun; intro J5 ρ5 X hX; apply plot_fun; intro J7 ρ7 Y hY; apply plot_fun; intro J9 ρ9 g hg; apply plot_fun; intro I ρ11 e he; let X:= fun i=>X (ρ7 (ρ9 (ρ11 i))); let Y:= fun i=>Y (ρ9 (ρ11 i)); have hg:= (hg.reindex ρ11)
 suffices ∀ (Z:I→ b.Q.H.Obj) (k:∀ i,Z i=X i),Plot
     (fun i=>(g (ieval ρ11 i)).relabel (k i)) from this Y e
 intro Z k
 have:Z=X:= funext k
 subst Z
 exact hg
theorem relabel_obj (e:Y=X):(h.relabel e).obj=h.obj:=by cases e; rfl
end Facet
end Booth
end EllipticRank.Low
-- OAI.NumberTheory.EllipticRank.Low.Pilot
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Square
private theorem pl (z:Params):z.G.Light z.primes:= inferInstance
instance Scope.light {z:Params} (r:Scope z):r.L.Light z.primes:= pl r.drop
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
theorem den_le:z.den≤ a.top:=
 (z.den_le 0).trans (a.bounded.v_le 0)
abbrev reel:Reel:=
 ⟨z.G,r.L,r.le,z.sigX,z.C,⟨z.w,a.top,z.den,a.den_le⟩⟩
def swift (n:ℕ) {w} (U:z.C.Zone w):=
 Quick (r:= a.reel) a.compiler.cold.toCompiler (a.compiler.cold.stamp (r:= a.reel) n) U
structure Funded (n:ℕ):Prop where
 den:a.swift n z.den
 top:a.swift n a.top
 v (x):a.swift n (z.v x)
 menu (i):a.swift n (a.menu i)
 vx (x y A):a.swift n (z.vx x y A).graph.zone
 ev (s x):a.swift n (z.ev s x).graph.zone
 br (s A):a.swift n (z.br s A).graph.zone
 res (s t):a.swift n (z.res s t).graph.zone
 rad (s t):a.swift n (z.rad s t).graph.zone
 mm (s x y A):a.swift n (z.MM s x y A)
theorem cash: ∃ n,a.Funded n:=by
 suffices ∀ᶠ n in Filter.atTop,a.Funded n from this.exists
 let c:Cold a.reel.C:= a.compiler.cold
 filter_upwards [c.single z.den,c.single a.top,c.future z.v z.legal_v,
   c.future a.menu a.legal_menu,
   c.future3 (a:= Knobs.prod z.w z.w) (fun x y A=>(z.vx x y A).graph.zone) z.legal_vx,
   c.future2 (a:= Knobs.prod z.w z.w) (fun s x=>(z.ev s x).graph.zone) z.legal_ev,
   c.future2 (a:= Knobs.prod z.w z.w) (fun s A=>(z.br s A).graph.zone) z.legal_br,
   c.future2 (a:= Knobs.prod z.w z.w) (fun s t=>(z.res s t).graph.zone) z.legal_res,
   c.future2 (a:= Knobs.prod z.w z.w) (fun s t=>(z.rad s t).graph.zone) z.legal_rad,
   c.future4 z.MM z.legal_MM] with n
 exact Funded.mk
def grant:ℕ:= a.cash.choose
theorem funds:a.Funded a.grant:= a.cash.choose_spec
theorem width:r.L.Mod (a.reel.tape.dim / z.unit).val:=by
 have eq:a.reel.tape.dim / z.unit=z.G.res a.W:=by
   rw [show a.reel.tape.dim=_ from a.bounded.dimension,mul_div_cancel_left₀ _ a.pos.ne']
 rw [eq]
 exact B35.resMod r.le a.mod
theorem duration: ∃ n:(fixed Nat),0 < n∧(Much (r.L.v) (1) ((n:(fixed Real))))∧z.G.Mod n ∧
   (Grow 2 ((n:(fixed Real))) (a.compiler.cold.A)):=by
 refine ⟨hnceil (min z.G.v a.compiler.cold.A),?_⟩
 generalize hx:min z.G.v a.compiler.cold.A=x
 have x0:0 < x:= hx ▸ lt_min z.G.v_pos a.compiler.cold.pos
 have h:=Cash.NSARules.hyper_ceil x
 have b:x≤(hnceil x:Hy ℝ)∧(hnceil x:Hy ℝ)≤ x + 1:=by
   rw [Cash.NSARules.hyper_nceil,max_eq_left (x0.le.trans h.1)]
   exact ⟨h.1,h.2.le⟩
 have l:Much r.L.v 1 x:=by
   rw [← hx]
   rcases min_choice z.G.v a.compiler.cold.A with e|e
   · rw [e];exact Scale.lt_def.mp a.strict
   · rw [e];exact a.room
 have p:=x0.trans_le b.1
 refine ⟨(hnatCast_lt (α:=ℝ)).mp (by rw [hnatCast_zero];exact p),?_,?_,?_⟩
 · exact Much.trans_grow l (Grow.of_abs_le (by rw [abs_of_pos x0,abs_of_pos p];exact b.1))
 · exact B35.down ((B35.selfMod z.G).add z.G.mod_one) p.le
     (b.2.trans (add_le_add_left (hx ▸ min_le_left _ _) _))
 · apply Grow.trans _ (Grow.add (Grow.refl _) (Grow.of_abs_le (Much.abs_lt a.room).le))
   apply Grow.of_abs_le
   rw [abs_of_pos p]
   exact b.2.trans ((add_le_add_left (hx ▸ min_le_right _ _) _).trans (le_abs_self _))
abbrev shoot:Shoot (r:= a.reel) a.compiler.cold where
 low:= a.low
 thin:= a.thin
 n:= a.duration.choose
 npos:= a.duration.choose_spec.1
 long:= a.duration.choose_spec.2.1
 mod:= a.duration.choose_spec.2.2.1
 short:= a.duration.choose_spec.2.2.2
 start:= a.compiler.cold.stamp (r:= a.reel) a.grant
 nonneg:= mul_nonneg a.compiler.cold.pos.le (Nat.cast_nonneg _)
 start_ok:=by unfold Cold.stamp; rw [← std_natCast]; simpa only [mul_one] using Grow.mul (Grow.refl a.compiler.cold.A) (grow_std (a.grant:ℝ))
 num:= a.funds.top
 den:= a.funds.den
 unit:= z.unit
 pos:= a.pos
 width:= a.width
theorem fix_B:a.shoot.tune.Fix z.B r.drop.B:= a.shoot.tune.fix_res (z.on_r.2.mono (z.on_h.2.trans r.bigger).le)
include a in theorem moderate:r.L.Mod z.Q.δ.val:=by
 have h:(Much (z.h.v) (z.Q.δ.val) (1)):= a.discount
 exact (show z.h.Mod z.Q.δ.val from Much.grow h).mono r.bigger.le
abbrev b:Booth where
 G:= z.G
 L:= r.L
 le:= r.le
 K:= z.sigX
 P:= hPrimes
 labels:= z.primes
 light:= inferInstanceAs (r.drop.G.Light r.drop.primes)
 D:= 2 * z.B
 d:= 2 * r.drop.B
 approx:= a.shoot.tune.fix2.mul a.fix_B
 Q:= z.Q
 pair:= a.compiler
 tape:= a.reel.tape
 floor:= letI:= a.pages; z.ht_den
 discount:= a.moderate
 shoot:= a.shoot
theorem discount_low:(Much (z.h.v) (a.b.gauge.δ.val) (1)):=by
 have h:(Much (z.h.v) (z.Q.δ.val) (1)):= a.discount
 change (Much (z.h.v) ((max (r.L.res z.Q.δ.val) (r.L.res r.L.v)⁻¹).val) (1))
 have ext {x:Hy ℝ} (m:r.L.Mod x) (u:z.h.Tiny x):z.h.Tiny (r.L.res x).val:=by
   simpa only [sub_sub_cancel] using u.sub (Scale.Tiny.mono (Scale.res_approx m) r.bigger.le)
 have e:1≤ r.L.v:=one_le_two.trans r.L.two_le
 have l:¬r.L.Tiny r.L.v:=fun v=>v (Grow.of_abs_le (by rw [abs_one,abs_of_pos r.L.v_pos];exact e))
 rw [Scale.R.val_max,←Scale.res_inv (B35.selfMod _) l]
 exact (ext a.moderate h).max (ext (B35.unit _ (inv_pos.mpr r.L.v_pos).le
   (inv_le_one_of_one_le₀ e)) (B35.bigInv (Scale.lt_def.mp r.bigger)))
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Pas.Close.Repulse
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
open Shore
variable {z:Archive} {s:Slot} {p:HPrime} {q r:HParam}
variable {m e:(fixed Nat)} {t:(fixed Int)}
variable (F:Cab z) (hs:s.Good gS)
private def issue (F:Cab z) (hs:s.Good gS) (hq:NS q) (hr:NS r)
   {f:(z.main.X s).Aut} (hf:Neat f) (b:Billed m f (Q 10000000)):
   Ticket z s (turnRate m) where
 src:= F.ret q
 tgt:= F.ret r
 dawnSrc:= F.dawn_ret hq
 dawnTgt:= F.dawn_ret hr
 f:= f
 stable:= ((F.lamp_stable (good_pin hs) hq).move (z.main.live (Slot.later35 hs.1 (gS_u z))) (pin_d z) hf).stable
 cost:= b
variable [SQ.Passage]
variable (hn:Much 2 (s.ell) (1)) (hm:Range m)
variable {S:HFinset hPrimes}
include hs hn hm
lemma toll_paid (x:(HP z.Spect (HFin m))) (hq:NS q) (pool:Pas.Pool S):
   ∃ p ∈ S,
     Soft (F.shortToll s q x) (bite ((z.main.engrave s p (seep m p)) (F.furl s x m • (F.lamp s q))) ((z.main.engrave s p (seep m p)) (F.lamp s q))):=by
 let a:= F.issue hs hq hq (F.neat_furl s x m)
   (F.furl_bill hs hm x (turn_size hm.limit)).1
 obtain ⟨p,hp,u,hu,g⟩:= Glissando.relative z hs hn hm.priced a a pool
 refine ⟨p,hp,Soft.of_square (Flag.ntail_nonneg ..) ⟨u,hu,?_⟩⟩
 change AlmostLE 2 (u * a.cold ^ 2) (a.hot p ^ 2)
 rw [mul_add] at g
 intro v
 apply g
 refine Grow.trans v (Grow.of_abs_le ?_)
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le (by linarith only [le_max_left (u*a.cold^2+u*a.cold^2-(a.hot p^2+a.hot p^2)) 0,le_max_right (u*a.cold^2+u*a.cold^2-(a.hot p^2+a.hot p^2)) 0]) (le_max_right ..)
lemma turn_paid (x:(HP z.Spect (HFin m))) (ht:Turn t) (hq:NS q) (hr:NS r) (pool:Pas.Pool S):
   ∃ p ∈ S,
     Soft ((F.furl s x t • (F.lamp s q)).nd (F.lamp s r)) (((z.main.engrave s p (seep m p)) (F.furl s x t • (F.lamp s q))).nd ((z.main.engrave s p (seep m p)) (F.lamp s r))):=by
 have c:= F.caravan_furl hm.vol x ht
 obtain ⟨d₁,d₂⟩:= F.furl_bill hs hm x ht
 let a:= F.issue hs hq hr (c.neat s) d₁
 let b:= F.issue hs hr hq (c.inv.neat s) d₂
 obtain ⟨p,hp,u,hu,g⟩:= Glissando.relative z hs hn hm.priced a b pool
 refine ⟨p,hp,Soft.of_square (Flag.nd_nonneg ..) ⟨u,hu,?_⟩⟩
 have c₀:bite (F.lamp s r) (F.furl s x t • (F.lamp s q))=b.cold:=by
   rw [← bite_smul (F.furl s x t)⁻¹,inv_smul_smul]; rfl
 have c₁:bite ((z.main.engrave s p (seep m p)) (F.lamp s r)) ((z.main.engrave s p (seep m p)) (F.furl s x t • (F.lamp s q)))=b.hot p:=by
   change _=bite ((z.main.engrave s p (seep m p)) ((F.furl s x t)⁻¹ • (F.lamp s r))) ((z.main.engrave s p (seep m p)) (F.lamp s q))
   have h:= hold_seep z hm (pool.inPacket hp) hs
   rw [c.engrave h.landing,c.inv.engrave h.landing]
   simpa only [inv_smul_smul] using
     (bite_smul (h.deck.roll F.torch x (back z.Spect t))⁻¹ ((z.main.engrave s p (seep m p)) (F.lamp s r))
       (h.deck.roll F.torch x (back z.Spect t) • (z.main.engrave s p (seep m p)) (F.lamp s q))).symm
 rw [nd_bite,nd_bite,c₀,c₁]
 exact g
end Assembly.Cab
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Sharp.Protocols.Coarse
namespace RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Filter Analytic
structure Studio (P:Setup F S) (ι:K →+* F) (C:ℝ):Prop where
 abs:1≤ C
 gates: ∃ D:ℝ,1≤ D∧Encoder.Gates P ι C D
namespace Studio
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι:K →+* F} {C:ℝ} (s:Studio P ι C)
include s
theorem reach_coarse:
   ∃ E:ℝ, ∀ᶠ t:ℝ in atTop, ∀ k:Kite,Shape k t →
     exp (t/10)≤ k.base.L→ log k.base.L≤ t →
     LP.Reach (k.region P ι) (E*t) (exp (-10*t)):=by
 obtain ⟨D,d,g⟩:= s.gates
 obtain ⟨A,a,b,fee⟩: ∃ A:ℝ,10000*C≤ A∧100*(D+rdLog K+20)≤ A ∧
     2*Plan.premium K C D≤ A:=
   ⟨max _ (max _ _),le_max_left ..,le_max_of_le_right (le_max_left ..),
     le_max_of_le_right (le_max_right ..)⟩
 obtain ⟨E,_,c⟩:= LP.solution.coarse A (by nlinarith [s.abs,a])
 refine ⟨E,?_⟩
 filter_upwards [c] with t h k shape large small
 refine h _ large _ _ _ k.starting_nonneg
   (k.starting_bound.trans (by nlinarith [d,b,shape.large,rdLog_nonneg K]))
   (k.lag_pos d) (shape.lag_bound d b small) (k.seed g.seed d)
   (k.hard g s.abs d a _ (fun u hu=> .inr ?_))
 have v:=log_nonneg ((mL k.base).1.trans (Lm k.base))
 have z:0≤ A:=by linarith [s.abs]
 refine le_trans (mul_le_mul_of_nonneg_right (show Plan.premium K C D≤ A/2 by linarith)
   (by linarith)) ?_
 nlinarith [shape.large,mul_le_mul_of_nonneg_left small z]
theorem coarse:Coarse P ι:=by
 obtain ⟨E,r⟩:= s.reach_coarse
 refine ⟨E,?_⟩
 filter_upwards [r,eventually_ge_atTop 10,eventually_ge_atTop (log (((Module.finrank ℚ K:ℕ):ℝ)))]
   with t h ht deg m dy lo hi
 obtain ⟨k,f,eq,l⟩:= shape ht (by exact_mod_cast (exp_pos _).trans_le lo) dy
 subst m
 rw [←l] at lo hi
 have small:log k.base.L≤ t:=by
   refine (log_le_log ((exp_pos _).trans_le lo) hi).trans ?_
   rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
   linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
 have reach:= h k f ((exp_le_exp.mpr (by linarith:t/10≤0.4*t)).trans lo) small
 filter_upwards [debit K (exp_pos (-10*t))] with w big
 obtain ⟨u,hu,x,fly,c,e⟩:= Kite.sink reach big (exp_le_one_iff.mpr (by linarith))
 refine ⟨(k.wing u).high,x,(f.ends hu).1,(f.ends hu).2,fly.cube,fly.tagged,?_,?_⟩
 · have b:(k.wing u).deficit w x≤3 * exp (-10*t):=by nlinarith [e]
   apply le_trans _ ((k.wing u).recover_e b)
   rw [k.m,k.L]
   refine sub_le_sub le_rfl ?_
   have dk:0 < (finrank ℚ K:ℝ):=by exact_mod_cast Module.finrank_pos
   have km:= (exp_pos _).trans_le lo
   apply (Real.log_le_iff_le_exp (by positivity)).mp
   rw [log_mul (by positivity) (by positivity),log_mul dk.ne' km.ne',
     log_mul (by norm_num) (exp_pos _).ne',log_exp]
   linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
 · simpa only [l] using f.excess x c
theorem calibrate [NumberField.IsTotallyComplex K]:
   Calibrated P ι∧PNT.Effective:=
 Destruction.eliminate ι s.coarse
end Studio
end Sharp.Protocols
end RankCircuits
-- OAI.NumberTheory.EllipticRank.Low.Polish
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
namespace Facet
variable {b} {p:b.P} {X Y:b.Q.H.Obj}
 (h:b.Facet p a X) (k:b.Facet p c Y)
def into (U:X.Sub):h.obj.Sub:=
 h.lit.unpack (h.plate.image U) _ (b.hit_melt (h.lit.has _))
theorem match_into (U:X.Sub):h.gate.Matches U (h.into U):=
 h.test.mpr (h.lit.match_unpack _ _ (b.hit_melt (h.lit.has _)))
theorem legal_into:Legal (@into b):=by
 refine legal_fun fun _ a ha=>
   plot_fun fun _ r0 p hp=>plot_fun fun _ r1 X hX=>
   plot_fun fun _ r2 h hh=>plot_fun fun _ r3 U hU=>
   ?_
 have a₁:=(((ha.reindex r0).reindex r1).reindex r2).reindex r3
 have p₁:=((hp.reindex r1).reindex r2).reindex r3
 have X₁:=(hX.reindex r2).reindex r3
 have h₁:=hh.reindex r3
 have v:=(Band.legal_obj.map ((Cable.legal_core (r:=b.reel)).map a₁)).app h₁.1.1
 refine ((b.legal_melt.map a₁).app p₁).app ?_
 exact (((Hom.legal_image.map X₁).app v).app h₁.2).app hU
def face (F:(HX.Hom (X) (Y))):(HX.Hom (h.high.obj) (k.high.obj)):=
 k.plate.hom.comp (F.comp h.plate.symm.hom)
theorem legal_face:Legal (@face b):=by
 refine legal_fun fun _ a ha=>
   plot_fun fun _ r0 c hc=>plot_fun fun _ r1 p hp=>
   plot_fun fun _ r2 X hX=>plot_fun fun _ r3 Y hY=>
   plot_fun fun _ r4 h hh=>plot_fun fun _ r5 k hk=>
   plot_fun fun _ r6 F hF=> ?_
 have a₁:=((((((ha.reindex r0).reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6
 have c₁:=(((((hc.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6
 have p₁:=((((hp.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6
 have X₁:=(((hX.reindex r3).reindex r4).reindex r5).reindex r6
 have Y₁:=((hY.reindex r4).reindex r5).reindex r6
 have h₁:=(hh.reindex r5).reindex r6
 have k₁:=hk.reindex r6
 have g:=(Cable.legal_core (r:=b.reel))
 have u:=(Band.legal_obj.map (g.map a₁)).app h₁.1.1
 have v:=(Band.legal_obj.map (g.map c₁)).app k₁.1.1
 have l:=((Iso.legal_symm.map X₁).app u).app h₁.2
 have w:=((((Hom.legal_comp.map u).app X₁).app Y₁).app hF).app l
 exact ((((Hom.legal_comp.map u).app Y₁).app v).app k₁.2).app w
def down (F:(HX.Hom (X) (Y))):(HX.Hom (h.obj) (k.obj)):=
 h.lit.restore k.lit (h.face k F) _ (b.hit_melt ((h.lit.prod k.lit).has _))
theorem maps_down (F:(HX.Hom (X) (Y))):h.gate.Maps k.gate F (h.down k F):=by
 have g:h.lit.gate.Maps k.lit.gate (h.face k F) (h.down k F):=
   h.lit.maps_restore k.lit _ _ _
 have eq:k.plate.symm.hom.comp ((h.face k F).comp h.plate.hom)=F:=by
   apply Hom.ext; intro x; simp [face]
 have r:= k.maps_symm.comp (g.comp h.maps_plate)
 rwa [eq,Hom.id_comp,Hom.comp_id] at r
theorem legal_down:Legal (@down b):=by
 refine legal_fun fun _ a ha=>
   plot_fun fun _ r0 c hc=>plot_fun fun _ r1 p hp=>
   plot_fun fun _ r2 X hX=>plot_fun fun _ r3 Y hY=>
   plot_fun fun _ r4 h hh=>plot_fun fun _ r5 k hk=>
   plot_fun fun _ r6 F hF=> ?_
 have a₁:=((((((ha.reindex r0).reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6
 have c₁:=(((((hc.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6
 have p₁:=((((hp.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6
 have X₁:=(((hX.reindex r3).reindex r4).reindex r5).reindex r6
 have Y₁:=((hY.reindex r4).reindex r5).reindex r6
 have h₁:=(hh.reindex r5).reindex r6
 have k₁:=hk.reindex r6
 have d:=(((((((legal_face.map a₁).app c₁).app p₁).app X₁).app Y₁).app h₁).app k₁).app hF
 exact ((b.legal_melt.map ((Cable.legal_prod.map a₁).app c₁)).app p₁).app d
end Facet
end Booth
end EllipticRank.Low
-- OAI.NumberTheory.EllipticRank.Low.Stockroom
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Square
open Obj Cable
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
abbrev tinwire:a.b.W:= { tin a.reel with w:= z.w }
abbrev pairwire:a.b.W:= Knobs.prod a.tinwire a.tinwire
theorem takes {f:z.sigX.Arr z.w z.w}
   (n:a.top.image f≤ a.top) (d:z.den.image f≤ z.den):
   Takes a.tinwire a.tinwire f:=by
 intro U k
 have e:edge a.tinwire U=U:= tin_edge _
 rw [e]
 rcases k with rfl|rfl
 · exact Zone.image_le_iff.mp n
 · exact Zone.image_le_iff.mp d
abbrev engine:Motor r.drop where
 sigX:= a.b.reel.sig
 Q:= a.b.gauge
 w:= a.tinwire
 track A:= clasp _ _ (z.track A) (a.takes (a.bounded.top_track A) (a.bounded.den_track A))
 legal_track:= legal_fun fun _ _ h=>plotLink (z.legal_track.map h)
 track_one:= byUp z.track_one
 track_mul h k:= byUp (z.track_mul h k)
 track_add h k:= byUp (z.track_add h k)
 unit:= 1
abbrev chassis:Chassis:= ⟨_,a.engine⟩
abbrev motor:GridMotor a.chassis where
 strut M:= clasp _ _ (a.grid.strut M)
   (a.takes (a.bounded.top_strut M) (a.grid.den_img M))
 legal_strut:= legal_fun fun _ _ h=>plotLink (a.grid.legal_strut.map h)
 strut_one:= byUp a.grid.strut_one
 strut_add M N:= byUp (a.grid.strut_add M N)
 strut_mul M N:= byUp (a.grid.strut_mul M N)
 strut_track k:= byUp (a.grid.strut_track k)
abbrev frosty (U:z.C.Zone z.w):= a.b.Fresh (w:= a.tinwire) U
theorem n_eq:(a.b.room a.tinwire).n=a.top:= tin_edge _
theorem d_eq:(a.b.room a.tinwire).d=z.den:= tin_edge _
theorem contained {U:z.C.Zone z.w} (d:z.den≤ U) (n:U≤ a.top):
  (a.b.room a.tinwire).Has U:= ⟨by rw [d_eq]; exact d,by rw [n_eq]; exact n⟩
theorem cold_v (x):a.frosty (z.v x):=
 ⟨a.contained (z.den_le x) (a.bounded.v_le x),a.funds.v x⟩
abbrev paper:Liner true a.chassis where
 v x:= a.b.ice _ (a.cold_v x)
 legal_v:= legal_fun fun I x h=>((a.b.legal_ice.map (legal_all a.tinwire I)).app
   (z.legal_v.map h)).app (plot_proof fun i=>a.cold_v (x i))
 le _:= bot_le
abbrev sheets:Sheets true:= ⟨a.chassis,a.paper⟩
theorem hit_v (x):a.b.pale.Hit (z.v x) (a.sheets.v x):=
 a.b.hit_ice (a.cold_v x)
abbrev lineup:GridAction a.sheets where
 toGridMotor:= a.motor
 den_img M:=by simp only [show a.sheets.den= ⊥ from rfl,Zone.image_bot,le_refl]
 image_strut h k w d:= (a.hit_v _).carries _ (a.hit_v _) (a.grid.image_strut h k w d)
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Pas.Close.Bank
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Pas.Bank
variable {G:Scale} {S:NSA.Obj.{0}}
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog
def Arena (S:NSA.Obj.{0}):NSA.Obj:=
 obj (ad start S) (fun t=>Σ n:ℕ,Port t.2 (Fin n))
def count (x:Arena S):fixed ℕ:=by
 refine (im (ad (ad start S) x) _).pick ?_
 rintro ⟨⟨_,S⟩,x⟩
 exact x.1
set_option maxHeartbeats 900000 in
def shaft (x:Arena S):HP S (HFin (count x)):=by
 refine (im (ad (ad start S) x) _).pick ?_
 rintro ⟨⟨_,S⟩,x⟩
 exact x.2
set_option maxHeartbeats 900000 in
def put {m} (x:HP S (HFin m)):Arena S:=by
 refine (im (ad (ad (ad start S) m) x) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,x⟩
 exact ⟨m,x⟩
set_option maxHeartbeats 1100000 in
private lemma repack104 (x:Arena S):put (shaft x)=x:=by
 refine (ask (ad (ad start S) x) _).use ?_
 rintro ⟨⟨_,S⟩,x⟩
 exact Sigma.eta x
open Classical
private lemma trail {α:Type} (r:α→α→ Prop) (d:α→ℕ)
   (down: ∀ a b,r a b→ d b < d a)
   (uniq: ∀ a b c,r a b→ r a c→ b=c)
   (m) (a:α) (h:d a≤ m):
   ∃ f:Fin (m+1)→α,(∃ i,f i=a) ∧
     ∀ i b,r (f i) b→ ∃ j,f j=b:=by
 induction m generalizing a with
 | zero=>
   exact ⟨fun _=>a, ⟨0,rfl⟩,fun i b hb=>False.elim (by have:= down a b hb; omega)⟩
 | succ m ih=>
   by_cases k: ∃ b,r a b
   · obtain ⟨b,u⟩:= k
     obtain ⟨f,⟨i,e⟩,k⟩:= ih b (by have:= down a b u; omega)
     refine ⟨Fin.cons a f, ⟨0,rfl⟩,fun j=> ?_⟩
     refine Fin.cases (fun b' u' => ⟨i.succ,by simpa [e] using uniq a b b' u u'⟩) ?_ j
     intro j c v
     obtain ⟨l,g⟩:= k j c (by simpa using v)
     exact ⟨l.succ,by simpa⟩
   exact ⟨fun _=>a, ⟨0,rfl⟩,fun i b hb=>False.elim (k ⟨b,hb⟩)⟩
open Compression
def nextAx (x y:Arena S):Prop:=
 ∃ n > 0, ∃ z:HP S (HFin (2*n)),x=put z∧y=put (smallAxis z)
lemma unpack {m} (x:HP S (HFin m)) {c:Arena S} (h:c=put x)
   (w:(m:(fixed Nat))→ HP S (HFin m)→ G.R):
   w (count c) (shaft c)=w m x:=by
 have e:m=count c:=by
   subst c
   refine (ask (ad (ad (ad start S) m) x) _).use ?_
   rintro ⟨⟨⟨_,S⟩,m⟩,x⟩
   rfl
 subst m
 have u:shaft c=x:=by
   revert h
   refine (ask (ad (ad (ad start S) c) x) _).use ?_
   rintro ⟨⟨⟨_,S⟩,⟨n,y⟩⟩,x⟩ h
   exact eq_of_heq (Sigma.mk.inj h).2
 rw [u]
open ShelfModel
section
universe u4 v4
variable {j:Stage} {G:Type u4} {A:G→ Type v4} {I:NSA.Obj.{v4}} {e:Prog.Env G}
 {s:Sample→ G} {y:∀i,A (s i)} {x:I} {f:∀t,A t}
private abbrev p4:=@models_push j G A I e x s y
private abbrev r4 {h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
end
set_option maxHeartbeats 1500000 in
private lemma walk104 {m₀} (x₀:HP S (HFin m₀)):
 ∃ f:NSA.Arr (HFin (m₀+1)) (Arena S),(∃ i,f i=put x₀)∧
   ∀i b,nextAx (f i) b→∃ j,f j=b:=by
 obtain ⟨j,W,g⟩:=(ad (ad (ad start S) m₀) x₀).ok
 let T i:=(W i).1.1.2
 let M i:=(W i).1.2
 have L (i):∃ f:Fin (M i+1)→Σ n:ℕ,Port (T i) (Fin n),
     (∃ k,f k=⟨M i,(W i).2⟩)∧∀ k b,(∃ n>0,∃ z:Port (T i) (Fin (2*n)),
        f k=⟨_,z⟩ ∧b=⟨n,z.sub (Port.half n)⟩)→∃ l,f l=b:=by
   refine trail (fun (a b:Σ m:ℕ,Port (T i) (Fin m))=>
     ∃ n>0,∃ z:Port (T i) (Fin (2*n)),a=⟨_,z⟩∧b=⟨n,z.sub (Port.half n)⟩)
     Sigma.fst ?_ ?_ (M i) ⟨_,(W i).2⟩ le_rfl
   · rintro a b ⟨n,p,x,rfl,rfl⟩
     dsimp;omega
   · rintro a b c ⟨n,p,x,rfl,rfl⟩ ⟨m,q,y,eq,rfl⟩
     have:n=m:=by have:=congrArg Sigma.fst eq;dsimp at this;omega
     subst m
     have:x=y:=by simpa using eq
     subst y;rfl
 choose F h k using L
 choose I v using h
 have A:Rep j (Arena S) _:=rep_readType _ _ _ _ (p4 models_empty g.1.1.2)
 have B:=rep_hfin (Lift.rep_map₂ (fun a b:ℕ=>a+b) g.1.2 (rep_std j (1:ℕ)))
 obtain ⟨f,hf⟩:=(rep_arr B A).exists_represented F
 obtain ⟨i,hi⟩:=B.exists_represented I
 have hx:Rep j (put x₀) _:=r4 (p4 (p4 (p4 models_empty g.1.1.2) g.1.2) g.2)
 refine ⟨f,⟨i,((rep_ieval B A hf hi).eq_iff hx).mpr (Filter.Eventually.of_forall v)⟩,?_⟩
 rintro a _ ⟨n,p,z,e,rfl⟩
 obtain ⟨r,X,x⟩:=B.exists_rep a
 obtain ⟨t,N,u⟩:=(rep_std r.stage ℕ).exists_rep n
 have s:=(g.1.1.2.reidx r).reidx t
 have d:=Lift.rep_map₂ (fun a b:ℕ=>a*b) (rep_std _ (2:ℕ)) u
 have H:Rep _ (HP S (HFin (2*n))) _:=rep_readType _ _ _ _ (p4 (p4 models_empty s) (rep_hfin d))
 obtain ⟨q,Z,y⟩:=H.exists_rep z
 have m:=s.reidx q
 have b:=u.reidx q
 have l:=d.reidx q
 have h₀:Rep _ (put z) _:=r4 (p4 (p4 (p4 models_empty m) l) y)
 have D:=((B.reidx r).reidx t).reidx q
 have E:=((A.reidx r).reidx t).reidx q
 have J:=((hf.reidx r).reidx t).reidx q
 have ek:=((rep_ieval D E J ((x.reidx t).reidx q)).eq_iff h₀).mp e
 have pos:=(rep_truth (Lift.rep_map₂ (fun i j:ℕ=>i<j) (rep_std _ (0:ℕ)) b)).mp p
 have w:Rep _ (smallAxis z) _:=r4 (p4 (p4 (p4 (p4 (p4 models_empty m)
   (rep_hfin l)) (rep_hfin b)) y) (r4 (p4 models_empty b)))
 have V:Rep _ (put (smallAxis z)) _:=r4 (p4 (p4 (p4 models_empty m) b) w)
 refine (tr_ex _ _ (fun i=>f i=put (smallAxis z))
    (fun i j=>F (r (t (q i))) j=⟨N (q i),(Z i).sub (Port.half (N (q i)))⟩) D
    (fun i v _ i' =>(rep_ieval (D.reidx v) (E.reidx v) (J.reidx v) i').eq_iff (V.reidx v))).mpr ?_
 exact (pos.and ek).mono fun i w=>k _ (X (t (q i))) _ ⟨_,w.1,Z i,w.2,rfl⟩
set_option maxHeartbeats 1300000 in
private lemma ps104 {P:Probe} (x:P→ Arena S) (h:Plot x):Plot (fun j=>shaft (x j)):=by
 let C (i:P):=ad (ad start S) (x i)
 let A (t:Σ u:(_ : Unit) × Type,Σ n:ℕ,Port u.2 (Fin n)):=Port t.1.2 (Fin t.2.1)
 have e:Plot (fun i=>(C i).e):=plot_push _ _ (legal_auto _ P) h
 have g (i:P):Transfer.Prog.Fits _ A (fun t=>t.2.2) (C i).e (HP S (HFin (count (x i)))):=by
   obtain ⟨j,w,d⟩:=(C i).ok
   have u:Rep j (count (x i)) _:=r4 ((C i).sound d)
   exact fits _ _ _ _ _ _ ((C i).sound d) (rep_readType _ _ _ _ (p4 (p4 models_empty d.1.2) (rep_hfin u)))
 exact plot_read _ A (fun t=>t.2.2) (h:=g) e
set_option maxHeartbeats 1300000 in
lemma pick (w:(m:(fixed Nat))→ HP S (HFin m)→ G.R) (l:Legal w)
   {m₀} [Testable (HFin (m₀+1))] (x₀:HP S (HFin m₀)):
   ∃ m x,w m₀ x₀≤ w m x∧ ∀ n y,nextAx (put x) (put y)→ w n y≤ w m x:=by
 obtain ⟨f,⟨i,e⟩,k⟩:=walk104 x₀
 have:Nonempty (HFin (m₀+1)):= ⟨i⟩
 have score:Legal (fun j=>w (count (f j)) (shaft (f j))):=by
   refine legal_fun fun P v h=> ?_
   have u:= (legal_ieval_const f).map h
   have b:Plot (fun j=>count (f (v j))):=by
     apply plot_read
     apply plot_push
     · exact legal_auto _ P
     · exact u
   exact (l.map b).app (ps104 _ u)
 obtain ⟨a,h⟩:= score.exists_max
 refine ⟨_,shaft (f a),(unpack x₀ e w).ge.trans (h i),fun n y p=> ?_⟩
 rw [repack104] at p
 obtain ⟨j,g⟩:= k a _ p
 exact (unpack y g w).ge.trans (h j)
lemma capped {a b:G.R} (ha:0≤ a) (h:Soft a (3/4*b))
   (pow:b^4≤2*a^4):Much 2 (a) (1):=by
 have k:b≤5/4*a:= le_of_pow_le_pow_left₀ (by positivity) (by positivity)
   (pow.trans (by rw [mul_pow]; gcongr; norm_num))
 obtain ⟨u,x,y⟩:= h
 have d:1/32*a≤ u*a - 3/4*b:=by
   have hu: |u-1| < 1/32:=by
     by_contra! w
     apply x
     refine ⟨5,?_⟩
     norm_num [Growth.scale]
     linarith only [w]
   have lo:31/32≤ u:=by linarith only [(abs_lt.mp hu).1]
   linarith only [mul_le_mul_of_nonneg_right lo ha,k,ha]
 refine Grow.trans_much ?_ y
 refine ⟨5,?_⟩
 rw [abs_of_nonneg ha,abs_of_nonneg (le_max_right (u*a-3/4*b) 0)]
 norm_num [Growth.scale]
 linarith only [d,le_max_left (u*a-3/4*b) 0]
def viable (m:(fixed Nat)):= TwoSize m∧Range m
lemma legal_viable:Legal viable:=by
 have eq:TwoSize=fun n:fixed ℕ=>
     Truth (Lift.map (fun a:ℕ=> ∃ b:ℕ,a=2^b) n):=by
   funext n
   obtain ⟨j,s,h⟩:= exists_rep_hy n
   apply propext
   have l:Tr j (TwoSize n) (fun i=> ∃ b:ℕ,s i=2^b):=by
     refine tr_ex _ _ (fun b=>n=2^b) (fun i b=>s i=2^b) (rep_std j ℕ) ?_
     intro b r y hy
     exact (h.reidx r).eq_iff (Lift.rep_map₂ (· ^ ·) (rep_std r.stage (2:ℕ)) hy)
   exact l.trans (rep_truth (Lift.rep_map (fun a:ℕ=> ∃ b:ℕ,a=2^b) h)).symm
 unfold viable Range
 rw [eq]
 refine legal_fun fun I x hx=> ?_
 have y:= Lift.plot_map (fun n:ℕ=>(n:ℝ)) hx
 exact (legal_and.map (legal_truth.map
   (Lift.plot_map (fun a:ℕ=> ∃ b:ℕ,a=2^b) hx))).app
   ((legal_and.map (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤ b)
     (legal_auto (Q 10000000 ^ 18 * pencilWidth) I) y))).app
     (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤ b) y
       (legal_auto (volLong:fixed ℝ) I))))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 550000 in
lemma split {m} (h:viable m)
   (big:2*((Q 10000000)^(18:ℕ) * pencilWidth)≤(m:(fixed Real))):
   ∃ n,m=2*n∧viable n:=by
 have base (i:ℕ):1≤ Q i:=by
   simpa only [abs_one,abs_of_pos (Q_pos i)] using (Q_large i).2.abs_lt.le
 have lo:1≤ Q 10000000 ^ (18:ℕ) * pencilWidth:=
   one_le_mul_of_one_le_of_one_le (one_le_pow₀ (base _)) (base _)
 have k:1 < (m:fixed ℝ):=by linarith only [lo,big]
 obtain ⟨n,rfl,d⟩: ∃ n,m=2*n∧TwoSize n:=by
   obtain ⟨b,e⟩:= h.1
   subst m
   obtain ⟨j,s,hb⟩:= exists_rep_hy b
   have pow:= Lift.rep_map₂ (fun x y:ℕ=>x ^ y) (rep_std j (2:ℕ)) hb
   have pos:= (rep_truth (Lift.rep_map₂ (fun x y:ℝ=>x < y)
     (rep_std j (1:ℝ)) (Lift.rep_map (fun x:ℕ=>(x:ℝ)) pow))).mp k
   refine ⟨2^(b-1),?_,b-1,rfl⟩
   have sub:= Lift.rep_map₂ (fun x y:ℕ=>x - y) hb (rep_std j (1:ℕ))
   have n:= Lift.rep_map₂ (fun x y:ℕ=>x ^ y) (rep_std j (2:ℕ)) sub
   apply (pow.eq_iff (Lift.rep_map₂ (· * ·) (rep_std j (2:ℕ)) n)).mpr
   refine pos.mono fun i u=> ?_
   cases e:s i with
   | zero=>simp [e] at u
   | succ b=>exact pow_succ' 2 b
 have l:= h.2.limit
 rw [hnatCast_mul,hnatCast_ofNat] at big l
 have hn:0≤(n:fixed ℝ):=by
   exact Cash.NSARules.nat_nonneg n
 exact ⟨n,rfl,d,(mul_le_mul_iff_right₀ zero_lt_two).mp big,by linarith only [l,hn]⟩
variable {z:Archive}
variable (f:(m:(fixed Nat))→ HP S (HFin m)→ z.main.G.R)
private lemma quota104 {n:fixed ℕ} (h:viable n):
   0≤(n:fixed ℝ)/volLong∧(n:fixed ℝ)/volLong≤1:=by
 have p:0 < (volLong:fixed ℝ):=by
   rw [volLong_real]
   exact mul_pos (Q_pos _) (pow_pos (Q_pos _) _)
 have a:0≤(n:fixed ℝ):=by
   exact Cash.NSARules.nat_nonneg n
 exact ⟨div_nonneg a p.le,(div_le_one p).mpr h.2.limit⟩
private lemma mod104 (G:Scale) {n:fixed ℕ} (h:viable n):
   G.Mod ((n:fixed ℝ)/volLong):=by
 apply Grow.of_abs_le
 rw [abs_of_nonneg (quota104 h).1,abs_one]
 exact (quota104 h).2
private lemma price104 (G:Scale) {n:fixed ℕ} (h:viable n):
   0≤ G.res ((n:fixed ℝ)/volLong)∧G.res ((n:fixed ℝ)/volLong)≤1:=by
 constructor
 · rw [← G.res_zero]
   exact (Scale.res_le_iff G.mod_zero (mod104 G h)).mpr (AlmostLE.of_le (quota104 h).1)
 · rw [← G.res_one]
   exact (Scale.res_le_iff (mod104 G h) G.mod_one).mpr (AlmostLE.of_le (quota104 h).2)
def pot (m:(fixed Nat)) (x:HP S (HFin m)):=
 if h:viable m then
   z.main.G.res' ((m:fixed ℝ) / volLong) (mod104 _ h) * (f m x)^4
 else 0
lemma pot_eq {m} (hm:viable m) (x):
  pot f m x=(z.main.G.res (((m:(fixed Nat)):(fixed Real))/volLong)) * (f m x)^4:=by rw [pot,dite_eq_left hm]; rfl
lemma pot_step {n:(fixed Nat)} (hm:viable (2*n)) (hn:viable n)
   (x y) (ha:0≤ f (2*n) x)
   (s:Soft (f (2*n) x) (3/4 * f n y))
   (p:pot f n y≤ pot f (2*n) x):
   Much 2 (pot f (2*n) x) (1):=by
 have eq:(z.main.G.res ((((2*n):(fixed Nat)):(fixed Real))/volLong))=(z.main.G.res (((n:(fixed Nat)):(fixed Real))/volLong)) * 2:=by
   have m:z.main.G.Mod 2:= by simpa only [one_add_one_eq_two] using z.main.G.mod_one.add z.main.G.mod_one
   rw [hnatCast_mul,hnatCast_ofNat,mul_div_assoc,Scale.res_mul m (mod104 _ hn),
     Scale.res_ofNat,mul_comm]
 rw [pot_eq f hn,pot_eq f hm,eq,mul_assoc] at p
 rw [pot_eq f hm]
 rcases (price104 z.main.G hn).1.eq_or_lt with w|w
 · rw [eq,← w,zero_mul,zero_mul]
   exact fun e=>one_ne_zero e.eq_zero
 have k:= capped ha s ((mul_le_mul_iff_right₀ w).mp p)
 have c:= price104 z.main.G hm
 have g:Grow 2 (z.main.G.res ((↑(2*n:fixed ℕ):fixed ℝ)/volLong)) 1:=by
   apply Grow.of_abs_le
   rw [abs_of_nonneg c.1,abs_one]
   exact c.2
 have q:= Much.mul_bounded (Much.mul_bounded k
   (show Grow 2 (f (2*n) x ^ 3) 1 by simpa using Grow.pow (Much.grow k) 3)) g
 convert q using 1
 ring
private lemma legalPot104 (l:Legal f):Legal (pot f):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>?_
 have c:=a.reindex r
 unfold pot
 refine plot_dite (legal_viable.map c) (plot_fun fun I v h _=>?_)
   (plot_fun fun J _ _ _=>legal_auto (0:z.main.G.R) J)
 have e:=Lift.plot_map₂ (fun x y:ℝ=>x/y) (Lift.plot_map (fun n:ℕ=>(n:ℝ)) (c.reindex v))
   (legal_auto (volLong:fixed ℝ) I)
 exact (Scale.legal_mul.map ((Scale.legal_res'.map e).app
   (plot_proof fun i=>mod104 z.main.G (h i)))).app
   ((Scale.legal_pow 4).map (((l.map c).app b).reindex v))
private lemma test104 {m} (hm:viable m):Testable (HFin (m+1)):=by
 rw [testable_iff_card,hcard_hFin,hnatCast_add,hnatCast_one]
 apply Grow.add _ (Grow.refl 1)
 refine (K36.rise (trop_hnatCast _) hm.2.limit).trans ?_
 rw [volLong_real]
 have w (i):Grow horizonH (Q i) 1:=
   (K36.rise (Q_pos i).le (K36.cap (K36.same _) (Q_below i) horizon_inf.1).le).trans (K36.same _)
 simpa only [one_mul] using (w 1000000000).mul (K36.pow (w 10000000) 20)
private lemma low104 {i} (h:viable i)
    (b:¬2*(Q 10000000^18*pencilWidth)≤(i:fixed ℝ))
    {x:z.main.G.R} (k:Grow (z.main.G.res (Q 1300)) x 1):
    Much 2 (z.main.G.res ((i:fixed ℝ)/volLong)*x^4) 1:=by
 have p:=Q_pos 10000000
 have q:0<pencilWidth:=Q_pos _
 have l:0<(volLong:fixed ℝ):=by rw [volLong_real]; exact mul_pos q (pow_pos p _)
 have u:(i:fixed ℝ)/volLong≤(Q 10000000)⁻¹:=by
   rw [div_le_iff₀ l,inv_mul_eq_div,le_div_iff₀ p,volLong_real]
   have v:2≤ Q 10000000:=(K36.cap B35.twice (Q_large _).2 p).le
   refine (mul_le_mul_of_nonneg_right (not_le.mp b).le p.le).trans ?_
   calc
     _≤ Q 10000000*(Q 10000000^18*pencilWidth)*Q 10000000:=by gcongr
     _=_:=by ring
 have w:Much (Q 1300) ((i:fixed ℝ)/volLong) 1:=
   (K36.rise (quota104 h).1 u).trans_much (K36.inv (Q_gap (by decide)))
 have a:z.main.G.Mod (Q 1300):=(N36.mq (by decide:1300≤200000000)).mono N36.camp
 have c:Much (z.main.G.res (Q 1300)) (z.main.G.res ((i:fixed ℝ)/volLong)) 1:=
   ((Foam.Matches.of_res _ _ (mod104 z.main.G h)).iff_much (Foam.Matches.one _)
     (Foam.Matches.of_res _ _ a) (fun e=>e (Grow.refl 1))).mpr w
 have e:=Much.mul_bounded c (show Grow _ (x^4) 1 by simpa only [one_pow] using k.pow 4)
 exact fun r=>e (Grow.weaken r)
lemma clear (l:Legal f)
   (nn: ∀ m x,0≤ f m x)
   (bound: ∀ m x,Grow (((z.main.G)).res (Q 1300)) (f m x) (1))
   (step: ∀ n,viable (2*n)→ viable n→ ∀ x,Soft (f (2*n) x) (3/4 * f n (smallAxis x)))
   {m:(fixed Nat)} (hm:viable m) (high:Grow 2 ((volLong:(fixed Real))) (m)) (x):
   Much 2 (f m x) (1):=by
 have:=test104 hm
 obtain ⟨i,u,a,b⟩:=pick (pot f) (legalPot104 f l) x
 have w:Much 2 (pot f i u) (1):=by
   by_cases h:viable i
   · by_cases big:2*((Q 10000000)^(18:ℕ) * pencilWidth)≤(i:(fixed Real))
     · obtain ⟨n,rfl,v⟩:= split h big
       exact pot_step f h v u _ (nn ..) (step n h v u) (b n _ ⟨n,v.1.pos,u,rfl,rfl⟩)
     rw [pot_eq f h]
     exact low104 (z:=z) h big (bound i u)
   rw [pot,dite_eq_right h]
   exact fun e=>one_ne_zero e.eq_zero
 rw [pot_eq f hm] at a
 have v:0<(volLong:fixed ℝ):=by
   rw [volLong_real]
   exact mul_pos (Q_pos _) (pow_pos (Q_pos _) _)
 have r:Grow 2 1 ((m:fixed ℝ)/volLong):=by
   rw [div_eq_mul_inv]
   simpa only [mul_inv_cancel₀ v.ne'] using high.mul (Grow.refl ((volLong:fixed ℝ)⁻¹))
 have k:Grow 2 1 (z.main.G.res ((m:fixed ℝ)/volLong)):=
   ((Foam.Matches.one _).iff_grow (Foam.Matches.of_res _ _ (mod104 z.main.G hm))
     (Foam.Matches.ofNat _ 2) (fun e=>e (Grow.weaken r))).mpr r
 intro e
 apply w
 have p:=mul_nonneg (price104 z.main.G hm).1 (pow_nonneg (nn m x) 4)
 have j:=Grow.of_abs_le (g:=(2:z.main.G.R)) ((abs_of_nonneg p).le.trans (a.trans (le_abs_self _)))
 apply Grow.trans _ j
 simpa only [one_pow,one_mul] using k.mul (e.pow 4)
end Pas.Bank
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Sharp.Protocols.Cut
namespace RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Analytic Filter NumberField
def Cut (P:Setup F S) (ι:K →+* F) (D:ℝ):=
 ∀ t:Wing,t.Narrow →
   ∀ g:ℝ,1≤ g→ ∀ w:ℝ,4 * HR.rad K / exp w≤ exp (-g) →
   ∃ x:Batch P K,t.Fly ι w x ∧
     t.deficit w x≤4 * exp (-g) ∧
     t.cost x≤ t.p * (rdLog K / 2) + D * (t.p * log (3/t.p) + g^6 / t.L)
namespace Studio
variable [Spectrum.WAPI] [IsGalois ℚ K] [IsTotallyComplex K]
 [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι:K →+* F} {C:ℝ} (s:Studio P ι C)
def stretch (C:ℝ) (c:1≤ C):=
 (LP.solution.sharp (10000*C) (by nlinarith)).choose
def cutRate (C:ℝ) (c:1≤ C):= stretch C c + 11
omit [Spectrum.WAPI] in
theorem cutRate_pos (C:ℝ) (c:1≤ C):1≤ cutRate C c:=
 (LP.solution.sharp (10000*C) (by nlinarith)).choose_spec.1.trans
   (le_add_of_nonneg_right (by norm_num))
include s
private theorem sharp (k:Kite) (g:ℝ) (h:1≤ g):
   LP.Reach (k.region P ι)
     (k.starting K + stretch C s.abs * (k.base.p * log (3/k.base.p) + g^6 / k.base.L))
     (exp (-g)):=by
 have c:= s.abs
 have cal:= s.calibrate.1
 obtain ⟨D,d,q⟩:= s.gates
 exact (LP.solution.sharp (10000*C) (by nlinarith)).choose_spec.2 _ _
   ((mL k.base).1.trans (Lm k.base)) (price k.base).1 k.price _ _ _ k.starting_nonneg (k.lag_pos d)
   (k.seed q.seed d)
   (k.hard q c d le_rfl _ (fun _ _=> .inl ⟨cal,rfl⟩)) (k.soft q c d le_rfl cal) g h
theorem cut:Cut P ι (cutRate C s.abs):=by
 intro t n g h w big
 have small:=exp_le_one_iff.mpr (show -g≤0 by linarith)
 have wide:4*HR.rad K≤ exp w:=(div_le_one (exp_pos w)).mp (big.trans small)
 have wp:=one_le_exp_iff.mp (show 1≤ exp w by linarith [HR.one_le_rad K])
 have tp:=(price t).1
 have pos:0 < 8*rdLog K+16*(w+1):=by linarith [rdLog_nonneg K]
 obtain ⟨r,p,lo,err,spread⟩: ∃ r:ℝ,0 < r∧r≤ t.p/10000 ∧
     4*r≤ exp (-g)∧r * (8 * rdLog K + 16*(w+1))≤ t.p:=by
   refine ⟨min (t.p/10000) (min (exp (-g)/4) (t.p / _)), ?_,min_le_left ..,?_,
     (le_div_iff₀ pos).mp (min_le_of_right_le (min_le_right ..))⟩
   · exact lt_min (by linarith) (lt_min (by positivity) (div_pos tp pos))
   · exact (le_div_iff₀' (by norm_num:(0:ℝ)<4)).mp (min_le_of_right_le (min_le_left ..))
 let k:Kite:= ⟨t,n.left,n.short,r,p,lo⟩
 obtain ⟨u,hu,x,f,c,e⟩:= Kite.sink (s.sharp k g h) big small
 obtain ⟨narrow,xval,d⟩:= k.fold hu f wide
 refine ⟨x,narrow,d.trans ?_,xval.trans ?_⟩
 · change _ + 4*r≤_
   nlinarith [e,err]
 · apply (add_le_add c le_rfl).trans
   have bound:k.base.p≤ k.base.p * log (3/k.base.p):=by
     apply le_mul_of_one_le_right (price k.base).1.le
     apply (le_log_iff_exp_le (by exact div_pos (by norm_num) (price k.base).1)).mpr
     exact exp_one_lt_three.le.trans ((le_div_iff₀ (price k.base).1).mpr (by linarith [k.price]))
   have tail:0≤ g^6 / k.base.L:=by positivity
   unfold Kite.starting cutRate
   dsimp only [k] at bound tail ⊢
   nlinarith [spread,bound,tail,mul_nonneg p.le wp]
end Studio
end Sharp.Protocols
end RankCircuits
-- OAI.NumberTheory.EllipticRank.Low.SplitFacet
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Obj
section
variable {G:Scale} {K:Sig G} {C:HX G K} {X Y:C.Obj}
def subIso (F:(HX.Obj.Iso (X) (Y))) (U:X.Sub):(HX.Obj.Iso (U.obj) ((F.image U).obj)) where
 hom:= F.hom.subMap _ _ le_rfl
 bijective:=by
   constructor
   · intro s x y h
     apply U.inc_injective
     apply F.injective
     simpa using congrArg (fun z=>(F.image U).inc z) h
   · intro s y
     obtain ⟨x,hx,e⟩:= Hom.mem_image.mp ((F.image U).inc_mem y)
     obtain ⟨x,rfl⟩:= Sub.exists_inc hx
     exact ⟨x,(F.image U).inc_injective (by simpa)⟩
theorem legal_subIso:Legal (@subIso G K C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ u _ y=>plot_fun fun _ v _ h=>plot_fun fun _ w _ k=>?_
 have p:=((x.reindex u).reindex v).reindex w
 have q:=(y.reindex v).reindex w
 have f:=((Iso.legal_hom.map p).app q).app (h.reindex w)
 have a:=(((Hom.legal_image.map p).app q).app f).app k
 exact (((((Hom.legal_subMap.map p).app q).app f).app k).app a).app (plot_proof fun _=>le_rfl)
def quotientIso (F:(HX.Hom (X) (Y))) (k:F.Surjective):(HX.Obj.Iso (F.ker.quo) (Y)) where
 hom:= F.desc _ le_rfl
 bijective:=by
   constructor
   · intro s x y h
     obtain ⟨x,rfl⟩:= F.ker.proj_surjective x
     obtain ⟨y,rfl⟩:= F.ker.proj_surjective y
     simpa [Sub.proj_eq,sub_eq_zero]
       using h
   · intro s y
     obtain ⟨x,rfl⟩:= k y
     exact ⟨_,Hom.desc_proj ..⟩
theorem legal_quotientIso:Legal (@quotientIso G K C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ u _ y=>plot_fun fun _ v _ h=>plot_fun fun _ w _ _=>?_
 have p:=((x.reindex u).reindex v).reindex w
 have q:=(y.reindex v).reindex w
 have f:=h.reindex w
 have a:=((Hom.legal_ker.map p).app q).app f
 exact ((((Hom.legal_desc.map p).app q).app f).app a).app (plot_proof fun _=>le_rfl)
end
namespace Booth.Facet
variable {b:Booth} {p:b.P} {a:b.W} {X Y:b.Q.H.Obj}
 (h:b.Facet p a X) (U:X.Sub)
theorem lit_into:
   h.lit.gate.Matches (h.plate.image U) (h.into U):=
 h.test.mp (h.match_into U)
abbrev sub:b.Facet p a U.obj:=
 ⟨_,_,h.lit.sub (h.lit_into U),subIso h.plate U⟩
theorem legal_sub:Legal (@sub b):=by
 refine legal_fun fun _ p hp=>
   plot_fun fun _ r0 a ha=>plot_fun fun _ r1 X hX=>
   plot_fun fun _ r2 h hh=>plot_fun fun _ r3 U hU=>
   ?_
 have p₁:=(((hp.reindex r0).reindex r1).reindex r2).reindex r3
 have a₁:=((ha.reindex r1).reindex r2).reindex r3
 have X₁:=(hX.reindex r2).reindex r3
 have h₁:=hh.reindex r3
 have x:=(Band.legal_obj.map ((Cable.legal_core (r:=b.reel)).map a₁)).app h₁.1.1
 have v:=(((Hom.legal_image.map X₁).app x).app h₁.2).app hU
 have w:=((((legal_into.map a₁).app p₁).app X₁).app h₁).app hU
 exact ⟨⟨⟨v,h₁.1.1.2⟩,⟨w,h₁.1.2.2⟩⟩,(((legal_subIso.map X₁).app x).app h₁.2).app hU⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem gate_sub:(h.sub U).gate=(h.match_into U).obj:=by
 have triangle:(h.plate.image U).inc.comp (h.sub U).plate.hom=h.plate.hom.comp U.inc:=by
   apply Hom.ext; intro x
   exact (Hom.comp_apply (h.plate.image U).inc (h.sub U).plate.hom x).trans
     ((Hom.inc_subMap h.plate.hom U (h.plate.image U) le_rfl x).trans
       (Hom.comp_apply h.plate.hom U.inc x).symm)
 have inc:(h.sub U).lit.gate.Maps h.lit.gate
     (h.plate.image U).inc (h.into U).inc:=by
   change (h.lit.sub (h.lit_into U)).gate.Maps _ _ _
   rw [h.lit.gate_sub]
   exact (h.lit_into U).inc
 have m:(h.sub U).gate.Maps h.gate U.inc (h.into U).inc:=by
   apply Portal.Maps.cancel_mono _ h.maps_plate h.plate.injective
   erw [← triangle,Hom.id_comp, ← Hom.comp_id (h.into U).inc]
   exact inc.comp (h.sub U).maps_plate
 apply Portal.viewExt739; apply AddEquiv.ext; intro z
 exact (h.into U).inc_injective ((m z).symm.trans ((h.match_into U).inc z))
def via (F:(HX.Hom (X) (Y))) (k:F.Surjective):b.Facet p a Y:=
 let f:= F.comp h.plate.symm.hom
 let m:= h.lit.match_unpack f.ker _ (b.hit_melt (h.lit.has f.ker))
 ⟨_,_,h.lit.quo m,(quotientIso f (k.comp h.plate.symm.surjective)).symm⟩
theorem legal_via:Legal (@via b):=by
 refine legal_fun fun _ p hp=>
   plot_fun fun _ r0 a ha=>plot_fun fun _ r1 X hX=>
   plot_fun fun _ r2 Y hY=>plot_fun fun _ r3 h hh=>
   plot_fun fun _ r4 F hF=>plot_fun fun _ r5 k hk=>
   ?_
 have p₁:=(((((hp.reindex r0).reindex r1).reindex r2).reindex r3).reindex r4).reindex r5
 have a₁:=((((ha.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5
 have X₁:=(((hX.reindex r2).reindex r3).reindex r4).reindex r5
 have Y₁:=((hY.reindex r3).reindex r4).reindex r5
 have h₁:=(hh.reindex r4).reindex r5
 have F₁:=hF.reindex r5
 have x:=(Band.legal_obj.map ((Cable.legal_core (r:=b.reel)).map a₁)).app h₁.1.1
 have y:=((Iso.legal_symm.map X₁).app x).app h₁.2
 have f:=((((Hom.legal_comp.map x).app X₁).app Y₁).app F₁).app y
 have d:=((Hom.legal_ker.map x).app Y₁).app f
 have w:=((b.legal_melt.map a₁).app p₁).app d
 refine ⟨⟨⟨h₁.1.1.1,d⟩,⟨h₁.1.2.1,w⟩⟩,?_⟩
 refine ((Iso.legal_symm.map ((Sub.legal_quo.map x).app d)).app Y₁).app ?_
 exact (((legal_quotientIso.map x).app Y₁).app f).app
   (plot_proof fun i=>(k i).comp (h (r4 (r5 i))).plate.symm.surjective)
end Booth.Facet
end EllipticRank.Low
-- OAI.NumberTheory.EllipticRank.Low.Still
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Square
open Obj Cable
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
scoped instance:Sized a.b.cold a.b.t:= a.b.pale.size
scoped instance:a.b.s.spool.Ready a.b.t:= a.b.pale.ready
theorem hit_den:a.b.pale.Hit z.den (⊥ :a.sheets.C.Zone a.tinwire):=by
 have c:= a.contained le_rfl a.den_le
 have e:a.b.pale.echo z.den (a:= a.tinwire)= ⊥ :=
   Film.byFrame fun _=>(a.b.frame_white c _).trans a.d_eq.symm
 exact ⟨c,by rw [e]; exact Screens.bot⟩
abbrev high (x:(fixed Real)):Band a.b.pale.H (core a.tinwire):=
 ⟨z.v x,z.den,z.den_le x⟩
abbrev lowBand (x:(fixed Real)):Band a.b.pale.L a.tinwire:=
 ⟨a.sheets.v x,⊥,bot_le⟩
theorem pale (x):a.b.pale.Lit (a.high x) (a.lowBand x):=
 ⟨a.hit_v x,a.hit_den⟩
abbrev gate (x):Portal a.b.tune (z.V x) (a.sheets.V x):= (a.pale x).gate
section
variable {x y:(fixed Real)} (F:(HX.Hom (z.V x) (z.V y)))
theorem fresh_graph (k:a.swift a.grant F.graph.zone):
   a.b.Fresh (w:= a.pairwire) F.graph.zone:=
 ⟨((a.pale x).prod (a.pale y)).has F.graph,k⟩
def carry (k:a.swift a.grant F.graph.zone):(HX.Hom (a.sheets.V x) (a.sheets.V y)):=
 (a.pale x).restore (a.pale y) F _ (a.b.hit_ice (a.fresh_graph F k))
theorem maps_carry (k:a.swift a.grant F.graph.zone):
   (a.gate x).Maps (a.gate y) F (a.carry F k):=
 (a.pale x).maps_restore (a.pale y) F _ _
end
theorem legal_carry:Legal (@carry z r a):=by
 apply legal_fun; intro I₀ x hx; apply plot_fun; intro J3 ρ3 y hy; apply plot_fun; intro J5 ρ5 F hF; apply plot_fun; intro I ρ7 k hk; let F:= fun i=>F (ρ7 i)
 change Plot (fun i=>a.b.ice _ (a.fresh_graph (F i) (k i)))
 exact ((a.b.legal_ice.map (legal_all a.pairwire I)).app (hF.reindex ρ7)).app
   (plot_proof fun i=>a.fresh_graph (F i) (k i))
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Pas.Close.Sleep
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
open Shore
variable {z:Archive} {F:Cab z} {s:Slot} {p:HPrime} {q r:HParam}
variable {m e:(fixed Nat)} {t:(fixed Int)}
variable {x:HP z.Spect (HFin m)}
variable {k:(fixed Int)}
namespace Sonar
variable (h:F.Sonar s p e q)
lemma toll_bound (hm:Range m) (x:(HP z.Spect (HFin m))):
   Soft (bite ((h.ear.roll F.torch) x (back _ m) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q))) (F.shortToll s q x):=by
 have g:= h.post.soft_bite h.narrow
   (h.stable_smul (F.neat_furl s x m)) h.stable
 rw [(F.caravan_furl hm.vol x (turn_size hm.limit)).engrave h.post.landing] at g
 exact g
open Compression
variable {n:(fixed Nat)}
omit [PlaceAPI] in
private lemma faint104 (hs:s.Good gS) (v:Range m):
   Much 2 (drive*(m:fixed ℝ)) (shearBase*hsqrt s.a):=by
 have a:=Q_pos 10000000
 have b:0<pencilWidth:=Q_pos _
 have d:0<(drive:fixed ℝ):=by simpa using (hintCast_strictMono (α:=ℝ)) drive_pos
 have c:=(le_div_iff₀ (mul_pos b (pow_pos a 22))).mp drive_round.2
 have j:(drive*(m:fixed ℝ))/shearBase≤(Q 10000000)⁻¹:=by
   rw [div_le_iff₀ Pas.K.s,inv_mul_eq_div,le_div_iff₀ a,mul_assoc]
   refine le_trans (mul_le_mul_of_nonneg_left ?_ d.le) c
   apply (mul_le_mul_of_nonneg_right v.limit a.le).trans
   rw [volLong_real,mul_assoc,← pow_succ]
   exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (N36.one _) (by decide)) b.le
 intro h
 have e:=(Grow.refl shearBase⁻¹).mul h
 rw [inv_mul_cancel_left₀ Pas.K.s.ne',mul_comm shearBase⁻¹,← div_eq_mul_inv] at e
 have k:=(Grow.weaken e).mul (hs.1.1.root24.mul hs.1.2.1)
 rw [mul_one,← mul_assoc,← sq,(trop_hsqrt s.a).2,max_eq_left s.a_pos.le,mul_inv_cancel₀ s.a_pos.ne'] at k
 exact K36.inv (Q_gap (by decide:1000000<10000000)) ((k.change (QS_cmp 1000000).1).trans
   (K36.rise (div_nonneg (mul_nonneg d.le (trop_hnatCast m)) Pas.K.s.le) j))
include h
lemma toll_step (x:(HP z.Spect (HFin ((2*n)))))
   (m₀:Range (2*n)) (n₀:Range n) (thin:Pas.Thin (2*n) p e):
   Soft (bite ((z.main.engrave s p e) (F.furl s x ((2*n:(fixed Nat)):(fixed Int)) • F.lamp s q)) ((z.main.engrave s p e) (F.lamp s q)))
     (3/4 * F.shortToll s q (smallAxis x)):=by
 have pos:0<n:=(hnatCast_lt (α:=ℝ)).mp (by
   rw [hnatCast_zero];exact (mul_pos (pow_pos (Q_pos _) _) (Q_pos _)).trans_le n₀.1)
 have t:= turn_size m₀.limit
 rw [(F.caravan_furl m₀.vol x t).engrave h.post.landing]
 have b:= h.half x pos m₀.limit thin.le t.size
   (k:=0) (by rw [hintCast_zero];exact Grow.zero _) (dvd_zero _) (by
     rw [hintCast_zero,add_zero,hintCast_hnatCast]; exact faint104 h.good m₀)
 rw [show iconst z.Spect (0:(fixed Int))=0 by apply arr_ext; intro i; rw [iconst_apply,Arr.zero_apply],
   (h.ear.trio F.torch).gun_zero,one_smul] at b
 exact (Soft.direct b).trans (h.toll_bound n₀ (smallAxis x)).shrink
end Sonar
variable [SQ.Passage]
lemma asleep (F:Cab z) (hs:s.Good gS) (hn:Much 2 (s.ell) (1)) (hq:NS q)
   (hm:Bank.viable m) (high:Grow 2 ((volLong:(fixed Real))) (m)) (x:(HP z.Spect (HFin m))):
   Much 2 (F.shortToll s q x) (1):=by
 apply Bank.clear (z:=z) (fun m (x:(HP z.Spect (HFin m)))=>F.shortToll s q x)
   (legal_fun fun I _ a=>((F.legal_shortToll.map a).app (legal_auto s I)).app (legal_auto q I))
   (fun _ _=>Flag.ntail_nonneg ..) _ _ hm high
 · intro m x
   have w (j) (l:j≤200000000):z.main.G.Mod (Q j):=(N36.mq l).mono N36.camp
   have i:=(F.lamp_linen (good_pin hs) hq).box.unitPt (w 1200 (by decide))
   let L:= (F.lamp s q).unitPt
   let U:= (z.main.X s).unitView.act (F.furl s x m)
   unfold shortToll bite Flag.ntail
   rw [unit_smul]
   have d:= (U L).d_triangle 0 L
   rw [Arena.Pt.d_comm 0,Arena.Pt.d_zero,Arena.Pt.d_zero,U.norm] at d
   change Grow (((z.main.G)).res (Q 1300)) ((U L).tail L 0) (1)
   change L.box _ at i
   have p:=B35.nonneg (w 1200 (by decide)) (Q_pos _).le
   have l:=B35.res (w 1200 (by decide)) (w 1300 (by decide)) (Q_strictMono.monotone (by decide))
   have a:=i.norm_sq.trans (mul_le_of_le_one_right (sq_nonneg _) (z.main.X s).mass_unitView_le)
   have b:L.norm≤ z.main.G.res (Q 1300):=(le_of_sq_le_sq a p).trans l
   have v:=Grow.base_of_le (le_refl |z.main.G.res (Q 1300)|)
   refine Grow.trans (Grow.of_abs_le ?_) (v.add v)
   rw [abs_of_nonneg ((U L).tail_nonneg L 0)]
   exact ((U L).tail_le_d L).trans (d.trans ((add_le_add b b).trans (le_abs_self _)))
 · intro n k v x
   obtain ⟨_,pool,g⟩:= F.catches hs hn hq
   obtain ⟨p,hp,a⟩:= F.toll_paid hs hn k.2 x hq pool
   have r:= (g p hp).seeping k.2
   exact a.trans (r.toll_step x k.2 v.2 (thin_seep k.2 r.packet))
namespace Sonar
variable (h:F.Sonar s p e q)
private lemma fuel104 (hs:s.Good gS) (ht:Turn t)
   (f:Much 2 (drive*(t:fixed ℝ)+k) (shearBase*hsqrt s.a)):Grow pasFuel (k:fixed ℝ) shearBase:=by
 have u:Grow pasFuel (hsqrt s.a) 1:=(hs.1.1.root24.change (QS_cmp 1000000).1).change
   (Grow.base_of_le (by rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos 25000000)];exact Q_strictMono.monotone (by decide)))
 have v:Grow pasFuel (drive*(t:fixed ℝ)) shearBase:=Grow.change ht
   (Grow.base_of_le (by rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos 25000000)];exact Q_strictMono.monotone (by decide)))
 have r:=(Grow.refl shearBase).mul u
 rw [mul_one] at r
 have c:=((Grow.weaken f.grow).trans r).add ((Grow.of_abs_le (abs_neg _).le).trans v)
 rwa [add_comm,neg_add_cancel_left] at c
private lemma drop104 {G:Scale} {x y:G.R} (p:0≤ x) (h:AlmostLE 2 x y) (m:Much 2 y 1):Much 2 x 1:=by
 refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add h m)
 rw [abs_of_nonneg p]
 exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans (le_abs_self _)
private lemma hit_bit {n} (x:(HP z.Spect (HFin ((2*n)))))
   (len:2*n=volLong) (vn:Bank.viable n)
   (thin:Pas.Thin (2*n) p e) (ht:Turn t)
   (div:(p.nat:(fixed Int)) ∣ k) (fade:Much 2 (drive * (t:(fixed Real)) + k) ((shearBase * hsqrt s.a))):
   Much 2 (bite ((h.ear.roll F.torch) x (back _ t) • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (iconst _ k) • ((z.main.engrave s p e) (F.lamp s q)))) (1):=by
 have pos:= vn.1.pos
 have hk:=fuel104 h.good ht fade
 have c:= h.half x pos (by rw [len]) thin.le ht.size hk div fade
 have g:= h.toll_bound vn.2 (Compression.smallAxis x)
 have a:= F.asleep h.good h.narrow h.ns vn
   (by rw [← len,hnatCast_mul,hnatCast_ofNat,two_mul];exact Grow.add (Grow.refl _) (Grow.refl _)) (Compression.smallAxis x)
 unfold back at *
 have j:=drop104 (Flag.ntail_nonneg ..) (g.firm (Much.grow a) (Flag.ntail_nonneg ..)) a
 apply drop104 (Flag.ntail_nonneg ..) c
 apply Grow.trans_much _ j
 apply Grow.of_abs_le
 rw [abs_mul]
 exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
lemma hit (x:(HP z.Spect (HFin m))) (len:m=volLong) (thin:Pas.Thin m p e) (ht:Turn t)
   (div:(p.nat:(fixed Int)) ∣ k) (fade:Much 2 (drive * (t:(fixed Real)) + k) ((shearBase * hsqrt s.a))):
   Much 2 (bite ((h.ear.roll F.torch) x (back _ t) • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (iconst _ k) • ((z.main.engrave s p e) (F.lamp s q)))) (1):=by
 have vm:Bank.viable m:= len.symm ▸ ⟨twoSize_volLong,range_long⟩
 obtain ⟨n,eq,v⟩:= Bank.split vm (by
   rw [len,volLong_real,mul_comm _ pencilWidth,mul_left_comm 2 pencilWidth]
   have v:2≤ Q 10000000:=(K36.cap B35.twice (Q_large _).2 (Q_pos _)).le
   rw [mul_comm 2 (Q 10000000^18)]
   refine mul_le_mul_of_nonneg_left ?_ (Q_pos _).le
   exact (mul_le_mul_of_nonneg_left v (pow_pos (Q_pos _) _).le).trans (by
     rw [←pow_succ];exact pow_le_pow_right₀ (N36.one _) (by decide)))
 subst eq; exact h.hit_bit x len v thin ht div fade
lemma twin_hit (x:(HP z.Spect (HFin volLong))) (thin:Pas.Thin volLong p e) (ht:Turn t)
   (div:(p.nat:(fixed Int)) ∣ k) (fade:Much 2 (drive * (t:(fixed Real)) + k) ((shearBase * hsqrt s.a))):
   Mist 2 ((h.ear.roll F.torch) x (back _ t) • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (iconst _ k) • ((z.main.engrave s p e) (F.lamp s q))):=by
 have rt:= ht.ready x vol_volLong
 have rk:LoadsRaw (iconst z.Spect k):= .const (fuel104 h.good ht fade)
 have c:Commute ((h.ear.roll F.torch) x (back _ t)) ((h.ear.gun F.torch) (iconst _ k)):=
   h.skid.tuned.move_fire h.skid.tuned.self rt rk (.const _ _)
 have u:= h.skid.add rt rt.neg
 rw [add_neg_cancel,(h.ear.trio F.torch).move_zero,one_smul,mul_smul] at u
 have v:= h.blend rk rk.neg
 rw [add_neg_cancel,(h.ear.trio F.torch).gun_zero,one_smul] at v
 change Mist _ ((h.ear.roll F.torch) x (back _ t) • (h.ear.roll F.torch) x (-(back _ t)) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q)) at u
 have f:= mist_bite
   ((u.mono (w:=2) (by rw [← one_add_one_eq_two];exact (Grow.refl _).add (Grow.refl _))).smul ((h.ear.gun F.torch) (iconst _ k))) (v.smul ((h.ear.roll F.torch) x (back _ t)))
 rw [show ∀ X:(z.main.vault s p e).Flag,(h.ear.roll F.torch) x (back _ t) • (h.ear.gun F.torch) (iconst _ k) • X =
     (h.ear.gun F.torch) (iconst _ k) • (h.ear.roll F.torch) x (back _ t) • X by intro; rw [← mul_smul,c.eq,mul_smul],
   bite_smul,bite_smul] at f
 rw [show -back z.Spect t=back _ (-t) by apply arr_ext;intro i;simp only [back,Arr.neg_apply,iconst_apply],
     show -iconst z.Spect k=iconst _ (-k) by apply arr_ext;intro i;simp only [Arr.neg_apply,iconst_apply]] at f
 have g:= h.hit x rfl thin (t:=-t)
   (by unfold Pas.Turn;rw [hintCast_neg,mul_neg];exact (Grow.of_abs_le (abs_neg _).le).trans ht)
   (dvd_neg.mpr div)
   (by rw [hintCast_neg,hintCast_neg,mul_neg,← neg_add]
       exact (Grow.of_abs_le (abs_neg _).le).trans_much fade)
 have a:=h.hit x rfl thin ht div fade
 have b:=drop104 (Flag.ntail_nonneg ..) (AlmostEq.le (AlmostEq.symm f)) g
 intro e
 have d:=e.pow 2
 rw [one_pow,nd_bite] at d
 apply Much.add _ _ d
 · rw [sq];exact Much.mul_bounded a (Much.grow a)
 · rw [sq];exact Much.mul_bounded b (Much.grow b)
include h
lemma tick_match (x:(HP z.Spect (HFin volLong))) (thin:Pas.Thin volLong p e) (ht:Turn t)
   (div:(p.nat:(fixed Int)) ∣ k) (fade:Much 2 (drive * (t:(fixed Real)) + k) ((shearBase * hsqrt s.a))):
   Mist 2 ((z.main.engrave s p e) (F.furl s x t • F.lamp s q))
     ((z.main.engrave s p e) (F.torch.gun s (iconst _ k) • F.lamp s q)):=by
 have rk:LoadsRaw (iconst z.Spect k):= .const (fuel104 h.good ht fade)
 rw [(F.caravan_furl vol_volLong x ht).engrave h.post.landing,
   (Caravan.gun F.torch rk).engrave h.post.landing]
 exact h.twin_hit x thin ht div fade
end Sonar
end Assembly.Cab
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Sharp.Protocols.Load
namespace RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def load (K:Type) [Field K] [NumberField K] (D ℓ:ℝ) (m:ℕ) (w g:ℝ):=
 w + m * (discFactor m * (rdLog K / 2) + D * log (2 / ℓ)) + D * g^6 / ℓ
theorem load_slack {D C ℓ w g:ℝ} {m:ℕ} (c:D≤ C) (l:0 < ℓ) (r:ℓ≤1) (h:1≤ g):
   load K D ℓ m w g + (C-D)≤ load K C ℓ m w g:=by
 let z:= m * log (2 / ℓ) + g^6 / ℓ
 have i:1≤ z:=by
   exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg m) (log_nonneg
     ((one_le_div l).mpr (by linarith)))) ((one_le_div l).mpr (r.trans (one_le_pow₀ h)))
 have n:=mul_le_mul_of_nonneg_left i (sub_nonneg.mpr c)
 dsimp [z] at n
 unfold load
 rw [mul_div_assoc,mul_div_assoc C]
 linarith only [n]
theorem disc (m):1≤ discFactor m∧discFactor m≤4:=by
 unfold discFactor; split <;> norm_num
theorem dyad (m:ℕ) (h:0 < m):
   ∃ L:ℕ,(∃ k:ℕ,L=2^k)∧m≤ L∧L≤2*m ∧
     (L:ℝ)^2≤(m:ℝ)^2 * discFactor m:=by
 by_cases p: ∃ k:ℕ,m=2^k
 · exact ⟨m,p,le_rfl,by omega,by simp [discFactor,p]⟩
 obtain ⟨n,lo,hi⟩:= exists_nat_pow_near (show 1≤ m from h) (by decide:1 < 2)
 have l:2^(n+1)≤2*m:=by rw [pow_succ']; exact Nat.mul_le_mul_left _ lo
 refine ⟨_,⟨_,rfl⟩,hi.le,l,?_⟩
 rw [discFactor,ite_eq_right p]
 have z:(↑(2^(n+1):ℕ):ℝ)≤2*m:=by exact_mod_cast l
 nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) z 2]
def paint (D:ℝ):= 100000000 * D
namespace Wing
variable (t:Wing) (x:Batch P K)
theorem height_cost:
   x.h=t.m * t.high.mu * (t.L * t.e x + (t.L/t.q)*t.cost x):=by
 have a:=(span t).1
 have q:=(rate t).1
 have l:0 < (t.L:ℝ):=lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (mL t).1) (mL t).2.1
 rw [cost,h,show t.m * t.high.mu=t.q/t.a from (eq_div_iff a.ne').mpr ((mul_comm ..).trans t.payment)]
 field_simp
 <;> ring
theorem pricing:
   (t.L/t.q) * t.p=t.L^2 / (t.m:ℝ):=by
 have p:=(price t).1
 have m:0 < (t.m:ℝ):=lt_of_lt_of_le zero_lt_one (mL t).1
 have l:0 < (t.L:ℝ):=lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (mL t).1) (mL t).2.1
 rw [q_eq]
 field_simp
 <;> ring
set_option maxHeartbeats 1200000 in
theorem pay {D g w ℓ:ℝ} (d:1≤ D) (h:1≤ g)
   (l:0 < ℓ) (r:ℓ≤1) (b:ℓ≤16*t.high.ell)
   (dy:t.L^2≤(t.m:ℝ)^2 * discFactor t.m)
   (e:t.e x≤(w+12*g+1)/t.L)
   (c:t.cost x≤ t.p * (rdLog K/2) + D * (t.p * log (3/t.p) + (8*g)^6/t.L)):
   x.h≤ t.m * t.high.mu * load K (paint D) ℓ t.m w g:=by
 rw [high_ell] at b
 have p:=(price t).1
 have q:=(rate t).1
 have M:0 < (t.m:ℝ):=lt_of_lt_of_le zero_lt_one (mL t).1
 have L:0 < (t.L:ℝ):=lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (mL t).1) (mL t).2.1
 have ep:ℓ≤32*t.p:=by linarith [(price t).2.2.2]
 have eq:ℓ≤64*t.q:=by
   rw [q_eq]
   have z:(1:ℝ)/2≤ t.m / (t.L:ℝ):=(le_div_iff₀ L).mpr (by linarith [(mL t).2.2])
   linarith [mul_le_mul_of_nonneg_right z p.le]
 have u:2≤2/ℓ:=(le_div_iff₀ l).mpr (by linarith)
 have lp:log (3/t.p)≤10 * log (2/ℓ):=by
   rw [←show (↑(10:ℕ):ℝ)=10 by norm_num,←log_pow]
   apply log_le_log (by positivity)
   have v:3/t.p≤48*(2/ℓ):=by field_simp; linarith
   apply v.trans
   rw [pow_succ]
   exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ (by norm_num) u 9]) (by positivity)
 have val:(t.L/t.q)*t.p≤ t.m * discFactor t.m:=by
   rw [pricing,div_le_iff₀ M]
   linarith only [dy]
 rw [t.height_cost]
 apply mul_le_mul_of_nonneg_left _ (pos_of_mul_pos_right (t.payment.symm ▸ q:0<t.a*(t.m*t.high.mu)) (span t).1.le).le
 apply (add_le_add ((le_div_iff₀' L).mp e)
   (mul_le_mul_of_nonneg_left c (by positivity))).trans
 rw [load,mul_add D,mul_add (t.L/t.q),mul_add (t.L/t.q),mul_add (t.m:ℝ)]
 have rd:(t.L/t.q)*(t.p * (rdLog K/2)) ≤
     t.m * (discFactor t.m * (rdLog K/2)):=by
   rw [←mul_assoc,←mul_assoc (t.m:ℝ)]
   exact mul_le_mul_of_nonneg_right val (div_nonneg (rdLog_nonneg K) (by norm_num))
 have lg:(t.L/t.q)*(D * (t.p * log (3/t.p))) ≤
     t.m * (paint D * log (2/ℓ)):=by
   have i:=mul_le_mul_of_nonneg_left lp (show 0≤ t.L/t.q*D*t.p by positivity)
   have j:=val.trans (mul_le_mul_of_nonneg_left
     ((disc t.m).2.trans (by norm_num:(4:ℝ)≤10000000)) M.le)
   unfold paint
   linarith only [i,mul_le_mul_of_nonneg_right j
     (mul_nonneg (show 0≤ D by linarith) (log_nonneg (by linarith:1≤2/ℓ)))]
 have tail:(t.L/t.q)*(D * ((8*g)^6/t.L)) + (12*g+1)≤ paint D * g^6 / ℓ:=by
   have m:(t.L/t.q)*(D * ((8*g)^6/t.L))≤ paint D * g^6 / ℓ / 2:=by
     unfold paint
     have pd:0<D:=by linarith
     have pg:0<g:=by linarith
     field_simp
     <;> linarith
   have n:13*g≤ paint D * g^6 / ℓ / 2:=by
     unfold paint
     rw [le_div_iff₀ (by norm_num:(0:ℝ)<2),le_div_iff₀ l]
     have v:g≤ D*g^6:=le_trans (le_self_pow₀ h (by decide:6≠0))
       (le_mul_of_one_le_left (by positivity) d)
     nlinarith
   linarith
 linarith only [rd,lg,tail]
end Wing
structure Mask (ι:K →+* F) (D:ℝ) (b:Band) (ℓ:ℝ) (m:ℕ) (w g:ℝ)
   (x:Batch P K):Prop where
 sealed:Sealed ι b m (w+12*g) x
 entropy:
   ((Module.finrank ℚ K:ℕ):ℝ) * (w + 12*g - rdLog K/2 - m*exp (-g)/10) - m*b.ell≤ x.e
 height:x.h≤ m * b.mu * load K D ℓ m w g
theorem Cut.mask [Laws P] {ι:K →+* F} {D:ℝ}
   (cut:Cut P ι D) (d:1≤ D)
   (b:Band) (short:b.b≤(3/2)*b.a)
   (ℓ:ℝ) (l:0 < ℓ) (r:ℓ≤1) (be:ℓ≤16*b.ell)
   {m:ℕ} (pos:0 < m) {w g:ℝ} (wide:HR.rad K≤ exp w) (h:1≤ g):
   ∃ x:Batch P K,Mask ι (paint D) b ℓ m w g x:=by
 obtain ⟨L,dy,lo,hi,bnd⟩:= dyad m pos
 obtain ⟨t,n,rfl,rfl,rfl⟩:= Wing.make b short pos dy lo hi
 have y:4*HR.rad K≤ exp (w+4*g):=by
   rw [exp_add,mul_comm]
   exact mul_le_mul wide (by linarith [add_one_le_exp (4*g)]) (by norm_num) (exp_pos _).le
 obtain ⟨x,f,e,c⟩:= cut t n (8*g) (by linarith) (w+12*g) (by
   rw [div_le_iff₀ (exp_pos _),←exp_add]
   exact y.trans (exp_le_exp.mpr (by linarith)))
 refine ⟨x,f,?_,t.pay x d h l r be bnd (entropy_bound f
   (y.trans (exp_le_exp.mpr (by linarith)))) c⟩
 have v:80*exp (-(8*g))≤ exp (-g):=by
   rw [show -g=7*g+ -(8*g) by ring,exp_add]
   apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
   have u:2≤ exp g:=by linarith [add_one_le_exp g]
   rw [←show (↑(7:ℕ):ℝ)=7 by norm_num,exp_nat_mul]
   linarith [pow_le_pow_left₀ (by norm_num) u 7]
 have z:t.L * (4 * exp (-(8*g)))≤ t.m * exp (-g)/10:=by
   linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg t.m),
     mul_le_mul_of_nonneg_right (mL t).2.2 (exp_pos (-(8*g))).le]
 have u:=t.recover_e e
 linarith only [u,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (Module.finrank ℚ K))]
end Sharp.Protocols
end RankCircuits
-- OAI.NumberTheory.EllipticRank.Low.Jewels
namespace EllipticRank.Low
open RankCircuits NSA Growth HX
open Square
open Obj Cable
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
abbrev double (x:(fixed Real)) (p:HPrime):= a.b.bake p (a.high x)
abbrev doubleLow (x:(fixed Real)) (p:HPrime):Band a.b.H a.tinwire:=
 ⟨a.sheets.red₂ p (a.sheets.v x), ⊥,bot_le⟩
theorem ruby (x p):(a.b.ruby p).Lit (a.double x p) (a.doubleLow x p):=
 ⟨a.b.hit_red p (a.hit_v x),by
   have e:= a.b.hit_red p a.hit_den
   have k:a.b.red p (⊥ :a.b.C.Zone a.tinwire)= ⊥ := a.sheets.Q.red_bot p
   rw [k] at e
   exact e⟩
abbrev Chart (p) (X:z.H.Obj):= a.b.Facet p a.tinwire X
abbrev glaze (x:(fixed Real)) (p:HPrime):a.Chart p (z.V₂ x p):=
 Booth.Facet.blank (a.ruby x p)
abbrev gateD (x p):Portal a.b.tune (z.V₂ x p) (a.sheets.V₂ x p):=
 (a.glaze x p).gate
theorem film_lit (x p):
   (a.ruby x p).gate.Matches (z.film x p) (a.sheets.film x p):=
 a.b.gate_roll _ (Portal.top _) a.fix_B.half
theorem gateD_eq (x p):a.gateD x p=(a.ruby x p).gate:=
 Booth.Facet.gate_blank _
theorem film (x p):
   (a.gateD x p).Matches (z.film x p) (a.sheets.film x p):=by
 rw [gateD_eq]; exact a.film_lit x p
abbrev middle (x p):a.Chart p (z.Vy x p):=
 let i:= (a.ruby x p).sub (a.film_lit x p)
 Booth.Facet.blank (i.quo (a.b.gate_roll i (Portal.top _) a.fix_B))
theorem slice (x p):
   (a.film x p).obj.Maps (a.middle x p).gate (z.slice x p) (a.sheets.slice x p):=by
 have eq:(a.film x p).obj=(a.film_lit x p).obj:=by
   congr 2
   exact Booth.Facet.gate_blank _
 let i:= (a.ruby x p).sub (a.film_lit x p)
 rw [eq,← (a.ruby x p).gate_sub]
 have e:= a.b.gate_roll i (Portal.top _) a.fix_B
 change i.gate.Maps (Booth.Facet.blank (i.quo e)).gate _ _
 rw [Booth.Facet.gate_blank,i.gate_quo]
 exact e.proj
theorem legal_glaze:Legal a.glaze:=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ p=>?_
 have h:=(z.legal_V₂.map (x.reindex r)).app p
 have k:=(a.sheets.legal_V₂.map (x.reindex r)).app p
 exact ⟨⟨h.2,k.2⟩,Iso.legal_refl.map h⟩
theorem legal_middle:Legal a.middle:=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ p=>?_
 have h:=(z.legal_Vy.map (x.reindex r)).app p
 have k:=(a.sheets.legal_Vy.map (x.reindex r)).app p
 exact ⟨⟨h.2,k.2⟩,Iso.legal_refl.map h⟩
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Pas.Close.Wake
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI] [SQ.Passage]
open Shore
variable {z:Archive} {s t:Slot} {F:Cab z} {p:HPrime}
variable {q r:HParam} {a b:Param}
variable {x:(fixed Real)} {j:(fixed Int)}
section
omit [PlaceAPI] [SQ.Passage]
private lemma tick104:gS.Tiny Pas.tick:=by
 have d:=K36.floor Pas.K.p (zero_lt_one.trans_le (Pas.K.bp 22)) Pas.K.limit drive_round
 have l:Pas.tick≤ pencilWidth⁻¹:=(K36.tick Pas.K.p (Pas.K.bp 22) Pas.K.s d).2.1
 intro e
 exact K36.inv (Q_gap (by decide:1000000<1000000000))
   ((Grow.change e (QS_cmp 1000000).1).trans (K36.rise tick_pos.le l))
private lemma near104 (hs:s.Good gS) (w:gS.Tiny x):Much 2 x (hsqrt s.a):=by
 intro b
 have c:=(Grow.weaken b).mul (hs.1.1.root24.mul hs.1.2.1)
 rw [mul_one,← mul_assoc,← sq,(trop_hsqrt s.a).2,max_eq_left s.a_pos.le,mul_inv_cancel₀ s.a_pos.ne'] at c
 exact w c
private lemma mx104 {a:ℝ} (h:s.Good gS) (b:HasSt (x/hsqrt s.a) a):Grow 2 x (hsqrt s.a):=by
 have e:hsqrt s.a≠0:=(near104 h gS.tiny_zero).nonzero
 simpa only [one_mul,div_mul_cancel₀ _ e] using b.bdd.mul (Grow.refl (hsqrt s.a))
private lemma e104 (x:fixed ℝ):gS.Tiny (ticks x*Pas.tick-x):=
 Grow.trans_much (Grow.of_abs_le ((ticks_phase x).trans (le_abs_self _))) tick104
lemma compact_turn (hs:s.Good gS) (hx:Grow 2 (x) (hsqrt s.a)):Turn (-ticks x):=by
 have e:gS.Mod x:=(Grow.weaken hx).trans hs.1.1.root24
 have m:=(e104 x).mod.add e
 rw [sub_add_cancel] at m
 have n:Grow (Q 5000000) (ticks x*Pas.tick) 1:=Grow.change (Grow.change m (QS_cmp 1000000).1)
   (Grow.base_of_le (by rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos 5000000)];exact Q_strictMono.monotone (by decide)))
 unfold Pas.Turn
 rw [hintCast_neg,mul_neg]
 refine (Grow.of_abs_le (abs_neg _).le).trans ?_
 have q:=n.mul (Grow.refl shearBase)
 rw [Pas.tick,one_mul,mul_assoc,div_mul_cancel₀ _ Pas.K.s.ne',mul_comm] at q
 exact q
lemma compact_divisor (hs:s.Good gS) (hp:InPacket p)
   {y:ℝ} (hx:HasSt (x / hsqrt s.a) y):
   ∃ k:(fixed Int),(p.nat:(fixed Int)) ∣ k∧Much 2 ((k / shearBase - x)) (hsqrt s.a) ∧
     HasSt (phase s.a k) y:=by
 obtain ⟨k,d,e⟩: ∃ k:(fixed Int),(p.nat:(fixed Int)) ∣ k∧ |k - shearBase*x| ≤ p.num:=by
   generalize shearBase*x=w
   let a:=hfloor (w/p.num)
   refine ⟨(p.nat:fixed ℤ)*a,dvd_mul_right ..,?_⟩
   rw [hintCast_mul,hintCast_hnatCast]
   have i:=Cash.NSARules.hyper_floor (w/p.num)
   rw [abs_le]
   constructor
   · have l:=(div_lt_iff₀' p.num_pos).mp i.2
     rw [mul_add,mul_one] at l
     change -p.num≤ p.num*(a:fixed ℝ)-w
     unfold a
     linarith only [l]
   · exact (sub_nonpos.mpr ((le_div_iff₀' p.num_pos).mp i.1)).trans p.num_pos.le
 have r:Much 2 (k/shearBase-x) (hsqrt s.a):=by
   apply near104 hs
   rw [show (k:fixed ℝ)/shearBase-x=(k-shearBase*x)/shearBase by field_simp [Pas.K.s.ne']]
   intro g
   have b:=g.mul (Grow.refl shearBase)
   rw [one_mul,div_mul_cancel₀ _ Pas.K.s.ne'] at b
   apply (Q_expU_gap 10000003 5119).2
   have l:Grow (Q 10000003) shearBase (k-shearBase*x):=Grow.change (Grow.change b (QS_cmp 1000000).1)
     (Grow.base_of_le (by rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos 10000003)];exact Q_strictMono.monotone (by decide)))
   exact l.trans (Grow.base_of_le (e.trans (hp.1.2.trans (le_abs_self _))))
 refine ⟨k,d,r,?_⟩
 have i:phase s.a k - x/hsqrt s.a=(k/shearBase-x)/hsqrt s.a:=
   (sub_div ..).symm
 refine AlmostEq.trans ?_ hx
 change Much 2 (phase s.a k-x/hsqrt s.a) 1
 rw [i]
 intro b
 have m:=b.mul (Grow.refl (hsqrt s.a))
 rw [one_mul,div_mul_cancel₀ _ r.nonzero] at m
 exact r m
lemma compact_fade (hs:s.Good gS) (h:Much 2 (j / shearBase - x) (hsqrt s.a)):
   Much 2 (drive * ((-ticks x:(fixed Int)):(fixed Real)) + j) (shearBase * hsqrt s.a):=by
 have e:drive * ((-ticks x:(fixed Int)):(fixed Real)) + j =
     shearBase * ((j/shearBase-x) - (ticks x * Pas.tick - x)):=by
   rw [hintCast_neg]
   unfold Pas.tick
   field_simp [Pas.K.s.ne']
   ring
 rw [e,sub_eq_add_neg]
 intro i
 have t:=(Grow.refl shearBase⁻¹).mul i
 rw [inv_mul_cancel_left₀ Pas.K.s.ne',inv_mul_cancel_left₀ Pas.K.s.ne'] at t
 exact h.add (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) (near104 hs (e104 x))) t
end
omit [SQ.Passage] in
lemma glide_furl (F:Cab z) (s) (x):
   F.glide s x=F.furl s F.air.home (-ticks x):=by
 rw [glide,Torch.swing_eq,furl,
     show back z.Spect (-ticks x)=tickMany (iconst _ x) by
       apply arr_ext
       intro i
       rw [back,Arr.neg_apply,iconst_apply,neg_neg,tickMany_apply,iconst_apply]]
variable {e:(fixed Nat)}
namespace Sonar
variable (h:F.Sonar s p e q)
include h
set_option synthInstance.maxSize 2048 in
lemma glide_match (thin:Pas.Thin volLong p e) (hx:Grow 2 (x) (hsqrt s.a))
   (div:(p.nat:(fixed Int)) ∣ j) (fade:Much 2 (j / shearBase - x) (hsqrt s.a)):
   Mist 2 ((z.main.engrave s p e) (F.move s x q))
     ((z.main.engrave s p e) (F.torch.gun s (iconst _ j) • F.lamp s q)):=by
 rw [move,F.glide_furl]
 exact h.tick_match _ thin (compact_turn h.good hx) div (compact_fade h.good fade)
set_option synthInstance.maxSize 2048 in
lemma glide_echo (g:F.Sonar s p e r)
   (thin:Pas.Thin volLong p e) (hq:Near q a) (hr:Near r b)
   {y:ℝ} (hx:HasSt (x / hsqrt s.a) y):
   AlmostLE 2 (((z.main.engrave s p e) (F.move s x q)).nd ((z.main.engrave s p e) (F.lamp s r))) (
         ((z.main.G)).ofReal (echo z a b y)):=by
 obtain ⟨_,d,f,c⟩:= compact_divisor h.good h.packet hx
 exact AlmostLE.trans (AlmostEq.le ((h.glide_match thin (mx104 h.good hx) d f).nd (.refl _)))
   (h.echo_vault g hq hr d c)
end Sonar
set_option synthInstance.maxSize 2048 in
lemma choose_echo (F:Cab z) (hs:s.Good gS) (hn:Much 2 (s.ell) (1))
   (hq:Near q a) (hr:Near r b)
   {y:ℝ} (hx:HasSt (x / hsqrt s.a) y):
   AlmostLE 2 ((F.move s x q).nd (F.lamp s r)) (((z.main.G)).ofReal (echo z a b y)):=by
 obtain ⟨_,pool,c⟩:= F.catches_pair hs hn ⟨_,hq⟩ ⟨_,hr⟩
 have t:= compact_turn hs (mx104 hs hx)
 obtain ⟨p,hp,h⟩:= F.turn_paid hs hn range_long F.air.home t ⟨_,hq⟩ ⟨_,hr⟩ pool
 rw [← F.glide_furl, ← move] at h
 obtain ⟨g,k⟩:= c p hp
 exact (h.trans (Soft.direct ((g.seeping range_long).glide_echo (k.seeping range_long)
   (thin_seep range_long g.packet) hq hr hx))).firm (grow_std _) (Flag.nd_nonneg ..)
private lemma gb104 {G:Scale} {x y:G.R} (p:0≤ x) (h:AlmostLE 2 x y) (m:Grow 2 y 1):Grow 2 x 1:=by
 refine Grow.trans (Grow.of_abs_le ?_) ((Much.grow h).add m)
 rw [abs_of_nonneg p]
 exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans (le_abs_self _)
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma choose_thicker (F:Cab z) (hs:s.Good gS) (hn:Much 2 (s.ell) (1))
   (ht:t.Good gS) (band:s.I=t.I) (le:s.t≤ t.t)
   (hq:NS q) (hr:NS r) (hx:Grow 2 (x) (hsqrt s.a)):
   AlmostLE 2 ((F.move s x q).nd (F.lamp s r)) ((F.move t x q).nd (F.lamp t r)):=by
 have ht' :Much 2 (t.ell) (1):=by rwa [Slot.ell, ← band]
 have bound:= F.choose_echo ht ht' hq.choose_spec hr.choose_spec (x:=x)
   (has_sts (by
     rw [Slot.a,← band,div_eq_mul_inv]
     simpa only [mul_inv_cancel₀ (near104 hs gS.tiny_zero).nonzero] using hx.mul (Grow.refl (hsqrt s.a)⁻¹)))
 refine Soft.firm ?_ ?size104 (Flag.nd_nonneg ..)
 case size104=>exact gb104 (Flag.nd_nonneg ..) bound (grow_std _)
 rw [move,move,F.glide_furl,F.glide_furl]
 obtain ⟨_,pool,c⟩:= F.catches_pair hs hn hq hr
 obtain ⟨_,pool',c'⟩:= F.catches_pair ht ht' hq hr
 have u:= compact_turn hs hx
 obtain ⟨p,hp,h⟩:= F.turn_paid hs hn range_long F.air.home u hq hr (pool.inter pool')
 obtain ⟨j,k⟩:= c p (HFinset.mem_inter.mp hp).1
 obtain ⟨v,w⟩:= c' p (HFinset.mem_inter.mp hp).2
 have j₀:= j.seeping range_long
 have k₀:= k.seeping range_long
 have a:= F.caravan_furl vol_volLong F.air.home u
 refine h.trans ((Soft.direct (j₀.inward (j₀.stable_smul (a.neat s)) k₀.stable)).trans ?_)
 have transfer:= j.thicker k v w band le a
 refine Soft.trans ?_ ((v.hold outside).soft_nd ht'
   ((v.seeping range_long).stable_smul (a.neat t)) (w.seeping range_long).stable)
 exact Soft.direct (fun e=>transfer (Grow.weaken e))
end Assembly.Cab
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Sharp.Protocols.Dye
namespace RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def Small (w:ℝ) (B:Finset (𝓞 K)):=
 ∀ a ∈ B, ∀ σ:Arch K, ‖σ a‖ ≤ exp w
def Uses (B:Finset (𝓞 K)) (x:Batch P K):=
 ∀ a i,x.signal a i ∈ B
omit [NumberField K] in
theorem Small.cubic {w:ℝ} {B:Finset (𝓞 K)} (s:Small w B)
   {x:Batch.On P K N} (u: ∀ a i,x.signal a i ∈ B):
   Cubic (w+2) x.signal:=by
 intro a i σ
 apply (abs_har_le ..).trans
 apply (mul_le_mul_of_nonneg_left (s _ (u a i) σ) (by norm_num:(0:ℝ)≤2)).trans
 rw [le_div_iff₀ (by norm_num:(0:ℝ)<2),exp_add]
 have k:4≤ exp 2:=by
   rw [show (2:ℝ)=1+1 by norm_num,exp_add]
   nlinarith [add_one_le_exp 1]
 linarith only [mul_le_mul_of_nonneg_left k (exp_pos w).le]
namespace Mask
variable {D:ℝ} {ι:K →+* F} {b:Band} {ℓ:ℝ} {m:ℕ} {w g:ℝ}
 [Spectrum.WAPI] [IsGalois ℚ K]
theorem copy {x y:Batch P K} (s:Mask ι D b ℓ m w g x) (c:x.Copy y):
   Mask ι D b ℓ m w g y:=
 ⟨s.sealed.copy c,by rw [c.e]; exact s.entropy,c.h.trans s.height⟩
variable [Fintype N] [Nonempty N] [Laws P] {B:Finset (𝓞 K)}
set_option maxHeartbeats 800000 in
theorem dye {x v:Batch.On P K N} (s:Mask ι D b ℓ m w g x.batch)
   (pos:0 < m) (wide:HR.rad K≤ exp w) (hg:1≤ g)
   (small:Small w B) (a:Uses B v.batch):
   ∃ y:Batch.On P K N,
     Uses B y.batch∧y.batch.Tagged ι b m ∧
     v.desk.Carries v.signal y.desk y.signal ∧
     v.batch.e - m*b.ell - ((Module.finrank ℚ K:ℕ):ℝ) * m * exp (-g) / 4≤ y.batch.e ∧
     y.batch.h≤ v.batch.h + m*b.mu*load K D ℓ m w g:=by
 obtain ⟨y,tag,c,r,e,h⟩:= stain v (x:= x) s.sealed.marked
 have u:Uses B y.batch:=by
   intro z i
   obtain ⟨p,b⟩:= r z
   change y.signal z i ∈ B
   rw [b]
   exact a p i
 refine ⟨y,u,tag,c,?_,?_⟩
 · let δ:= exp (-g) / 20
   let z:= w+12*g + δ
   have cx:Cubic (w+12*g) x.signal:= s.sealed.cubic
   have k:80≤ exp (7*g):=by
     rw [←show (↑(7:ℕ):ℝ)=7 by norm_num,exp_nat_mul]
     linarith [pow_le_pow_left₀ (by norm_num) (show 2≤ exp g by linarith [add_one_le_exp g]) 7]
   have u:0<δ:=by unfold δ;positivity
   have r (a b:ℝ) (h:a+7*g≤ b-g):80*exp a≤ exp b*exp (-g):=by
     apply (mul_le_mul_of_nonneg_right k (exp_pos a).le).trans
     rw [←exp_add,←exp_add,exp_le_exp];linarith
   have fit:exp (w+12*g) + exp (w+2)≤ exp z:=by
     have i:exp (w+2)≤ exp (w+12*g) * δ:=by
       unfold δ
       linarith only [r (w+2) (w+12*g) (by linarith),exp_pos (w+2)]
     unfold z;rw [exp_add (w+12*g)]
     linarith only [i,mul_le_mul_of_nonneg_left (add_one_le_exp δ) (exp_pos (w+12*g)).le]
   have loss:4 * HR.rad K / exp z≤δ:=by
     rw [div_le_iff₀ (exp_pos _)]
     unfold δ
     linarith only [wide,r w z (by unfold z;linarith)]
   have bnd:= (cx.joined (small.cubic (x:= v) a) fit).cap (x.desk.pair v.desk)
     (by
       have d:exp (7*g)*exp w≤ exp z:=by rw [←exp_add,exp_le_exp]; unfold z;linarith
       linarith only [d,mul_le_mul_of_nonneg_right k (exp_pos w).le,wide,exp_pos w])
   have lo:x.batch.e + v.batch.e - ((Module.finrank ℚ K:ℕ):ℝ) * (z-rdLog K/2+4*HR.rad K/exp z)≤ y.batch.e:=by
     apply le_of_mul_le_mul_left _ (lane_pos N)
     rw [lanes_e,e,mul_sub,mul_add,lanes_e,lanes_e]
     exact sub_le_sub le_rfl bnd
   have j:2*δ + m*exp (-g)/10≤ m*exp (-g)/4:=by
     unfold δ
     nlinarith [show (1:ℝ)≤ m by exact_mod_cast pos,exp_pos (-g)]
   have d:0≤((Module.finrank ℚ K:ℕ):ℝ):=by positivity
   dsimp [z] at lo loss
   linarith only [s.entropy,mul_le_mul_of_nonneg_left j d,lo,mul_le_mul_of_nonneg_left loss d]
 · apply le_trans _ (add_le_add le_rfl s.height)
   apply le_of_mul_le_mul_left _ (lane_pos N)
   rwa [lanes_h,mul_add,lanes_h,lanes_h,add_comm _ x.desk.ht]
end Mask
end Sharp.Protocols
end RankCircuits
end OAI.NumberTheory
end
end
