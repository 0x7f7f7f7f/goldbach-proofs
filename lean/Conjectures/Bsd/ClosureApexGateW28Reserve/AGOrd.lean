import Conjectures.Bsd.ClosureApexGateW28Reserve.AGScaleBounds
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Lift -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Shard

structure Lift (r s : Shard) where
  fiber : Shard
  coord : s.label ≃ fiber.label × r.label

abbrev prod (r s : Shard) : Shard where
  label := r.label × s.label

namespace Lift
variable {r s t : Shard}

abbrev I (u : Lift r s) := u.fiber.label

abbrev one (r : Shard) : Lift r r where
  fiber := {label := Unit}
  coord := (Equiv.uniqueProd _ Unit).symm

abbrev repeatBy (r f : Shard) : Lift r (f.prod r) where
  fiber := f
  coord := .refl _

abbrev trans (u : Lift r s) (v : Lift s t) : Lift r t where
  fiber := v.fiber.prod u.fiber
  coord := v.coord.trans <|
    (.trans (.prodCongr (.refl _) u.coord) (Equiv.prodAssoc ..).symm)

def Same (u v : Lift r s) : Prop :=
  ∃ e : u.I ≃ v.I, ∀ a, v.coord a = (e (u.coord a).1,(u.coord a).2)

lemma common {J : Type} [Finite J] {s : J → Shard} (u : (j : J) → Lift r (s j)) :
    ∃ (t : Shard) (v : Lift r t), ∀ j, ∃ w, ((u j).trans w).Same v := by
  classical
  let := Fintype.ofFinite J
  let f : Shard := {label := (j : J) → (u j).I}
  refine ⟨_, repeatBy r f, fun j => ?_⟩
  let d : Shard := {label := (i : {i // i ≠ j}) → (u i.val).I}
  let e : f.label ≃ d.label × (u j).I := (Equiv.piSplitAt j _).trans (.prodComm ..)
  let w : Lift (s j) (f.prod r) :=
    { fiber := d
      coord := ((Equiv.prodCongr e (.refl _)).trans (.prodAssoc ..)).trans
        (.prodCongr (.refl _) (u j).coord.symm)}
  refine ⟨w,e.symm, fun a => ?_⟩
  have h : (u j).coord (w.coord a).2 = ((e a.1).2,a.2) :=
    (u j).coord.apply_symm_apply _
  change a = (e.symm ((e a.1).1,((u j).coord (w.coord a).2).1),((u j).coord (w.coord a).2).2)
  rw [h,Prod.eta,e.symm_apply_apply,Prod.eta]

end Lift

lemma common {J : Type} [Finite J] (s : J → Shard) : ∃ t, ∀ j, Nonempty (Lift (s j) t) := by
  let u (j : J) : Lift .one (s j) :=
    {fiber := s j, coord := (Equiv.prodUnique _ Unit).symm}
  obtain ⟨t,_,h⟩ := Lift.common u
  exact ⟨t, fun j => (h j).nonempty⟩

end Shard

open Gems
namespace Shard.Lift
variable {r s : Shard} {t : Stage} (u : Lift r s)

def rep (t : Stage) : t.RowLabel s ≃ u.I × t.RowLabel r :=
  (Equiv.prodCongr u.coord (.refl _)).trans (.prodAssoc ..)

abbrev glue (a : Shape (t.g r)) :
    (u.I → a.Label) ≃+ (t.adjust s a).Label where
  toFun p b := p (u.rep t b).1 (u.rep t b).2
  invFun z i b := z ((u.rep t).symm (i,b))
  left_inv p := by
    funext i b
    dsimp
    rw [(u.rep t).apply_symm_apply]
  right_inv z := by
    funext b
    simp
  map_add' _ _ := rfl

abbrev size : ℝ := Fintype.card u.I

lemma size_pos : 0 < u.size := Nat.cast_pos.mpr Fintype.card_pos

lemma E (t : Stage) : t.E s = u.size * t.E r := by
  rw [Stage.E,Stage.E,Nat.card_congr (u.rep t),Nat.card_prod,Nat.cast_mul,
    Nat.card_eq_fintype_card (α := u.I)]
  unfold size
  ring

lemma Z (t : Stage) : t.Z s = u.size * t.Z r := by
  rw [Stage.Z,Stage.Z,u.E,mul_assoc]
end Shard.Lift
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Copy -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems OAI.NumberTheory.RankCircuits Flow
open scoped Classical

abbrev along {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {I : Type} : (I → A) →+ (I → B) := Deck.rows f I

namespace Shard.Lift
variable {t : Stage} {r s : Shard} (u : Lift r s)
variable (a b : Shape (t.g r)) {F : Flow}

def copy (x : Deck F a.Label) : Deck F (t.adjust s a).Label :=
  (x.block u.I).map (u.glue a).toAddMonoidHom

abbrev scatter (i : u.I) : a.Label →+ (t.adjust s a).Label :=
  (u.glue a).toAddMonoidHom.comp (.single (fun _ => a.Label) i)

lemma scatter_at (i : u.I) (x : a.Label) (j) :
    u.scatter a i x j = if (u.rep t j).1 = i then x (u.rep t j).2 else 0 := by
  change (Pi.single i x : u.I → a.Label) (u.rep t j).1 (u.rep t j).2 = _
  rw [Pi.single_apply]
  split <;> rfl

lemma copy_sum (x : Deck F a.Label) :
    u.copy a x = ∑ i, x.map (u.scatter a i) := by
  simp only [copy, Deck.block, Deck.pi_eq, Deck.sum_map, Deck.map_map]

lemma copy_one (x : Deck F a.Label) : (one r).copy a x = x := by
  rw [copy_sum,Fintype.sum_unique]
  apply Eq.trans _ (Deck.map_id x)
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext j
  rw [scatter_at,ite_eq_left (Subsingleton.elim ..)]
  rfl

lemma copy_same (v : Lift r s) (h : u.Same v) (x : Deck F a.Label) :
    u.copy a x = v.copy a x := by
  obtain ⟨e,h⟩ := h
  rw [copy_sum,copy_sum, ← Equiv.sum_comp e (fun i => x.map (v.scatter a i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext j
  have eq : v.rep t j = (e (u.rep t j).1,(u.rep t j).2) := by simp [rep,h]
  rw [scatter_at,scatter_at,eq]
  simp

lemma copy_trans {p : Shard} (v : Lift s p) (x : Deck F a.Label) :
    v.copy (t.adjust s a) (u.copy a x) = (u.trans v).copy a x := by
  rw [copy_sum,copy_sum,copy_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Deck.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Deck.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext k
  rw [AddMonoidHom.comp_apply,scatter_at,scatter_at,scatter_at]
  change _ = (@ite _ (((v.rep t k).1,(u.rep t (v.rep t k).2).1) = (i,j)) (Classical.propDecidable _)
    (z (u.rep t (v.rep t k).2).2) 0)
  simp [ite_and]

lemma copy_along (f : a.Sig →+ b.Sig) (x : Deck F a.Label) :
    u.copy b (x.map (along f)) = (u.copy a x).map (along f) := by
  rw [copy_sum,copy_sum,Deck.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Deck.map_map,Deck.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro z
  funext j
  change u.scatter b i _ j = f (u.scatter a i z j)
  rw [scatter_at,scatter_at]
  split
  · rfl
  · rw [map_zero]

abbrev copier : Deck F a.Label →+ Deck F (t.adjust s a).Label where
  toFun := u.copy a
  map_zero' := by simp [copy_sum]
  map_add' x y := by simp [copy_sum,Finset.sum_add_distrib]

lemma copy_add (x y : Deck F a.Label) :
    u.copy a (x+y) = u.copy a x + u.copy a y :=
  map_add (u.copier a) x y

lemma copy_fsum {J : Type} (D : Finset J) (x : J → Deck F a.Label) :
    u.copy a (∑ j ∈ D, x j) = ∑ j ∈ D, u.copy a (x j) :=
  map_sum (u.copier a) x D

lemma copy_ent [Laws F] (x : Deck F a.Label) :
    (u.copy a x).ent = u.size * x.ent := by
  rw [copy,Deck.ent_map_eq _ ((u.glue a).injective),Deck.ent_block]

lemma copy_mono {x y : Deck F a.Label} (h : x ≤ y) :
    u.copy a x ≤ u.copy a y :=
  Deck.map_mono _ (Deck.block_mono _ h)
end Shard.Lift
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Family -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Flow DeskTheory DeskTheory.Proof Kit

lemma deck_family {F : Flow} {I : Type} [Fintype I]
    {A : I → Type} [∀ i, AddCommGroup (A i)] (d : I → F.Desk)
    (f : ∀ i, F.Sym (d i) → A i) :
    Deck.mk (.ofFamily d) 0 (fun w i => f i (w i)) =
      Deck.pi (fun i => Deck.mk (.single (d i)) 0 (f i)) := by
  rw [Deck.pi_mk]
  let e : I ≃ (Σ _ : I, Unit) := ⟨fun i => ⟨i,()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩
  exact Deck.reindex _ _ e (.refl _) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K} {k : Kit C}

scoped instance laws (k : Kit C) : Laws k.setup.flow := k.flow_laws

lemma joint_ht (c : Ctx k.setup.flow) :
    (jointDesk c).ht ≤ ∑ i, (c.desk i).2.ht := by
  simpa [Desk.ht] using! Kit.joint_liquid c (fun _ => 0)

lemma joint_pair {A : Type} [AddCommGroup A] (c : Ctx k.setup.flow) (f : c.Ω → A) :
    Deck.mk (jointDesk c).ctx 0 f ≤ Deck.mk c 0 f ∧
    Deck.mk c 0 f ≤ Deck.mk (jointDesk c).ctx 0 f := by
  have eq {B : Type} (d : Ctx k.setup.flow) (g : A → d.Ω → B) :
      ((jointDesk c).ctx.prod d).ent (fun x => g (f x.1) x.2) =
        (c.prod d).ent (fun x => g (f x.1) x.2) :=
    (k.desk_joint _ _ _).trans (ent_prod ..).symm
  constructor
  · apply Deck.mk_le
    refine ⟨subset_rfl, ?_⟩
    intro d B g
    exact (eq d g).le
  · apply Deck.mk_le
    refine ⟨subset_rfl, ?_⟩
    intro d B g
    exact (eq d g).ge

lemma joint_rank {A : Type} (c : Ctx k.setup.flow) (f : c.Ω → A) (q) :
    (Deck.mk (jointDesk c).ctx 0 f).rank none q = (Deck.mk c 0 f).rank none q := by
  rw [Deck.rank_mk, Deck.rank_mk]
  exact (k.desk_cold _ _).trans (Q_cold ..).symm

variable {I : Type} [Fintype I]
variable {A : I → Type} (x : ∀ i, Packet k.setup.flow (A i))

abbrev company := Ctx.ofFamily (fun i => (x i).desk)

abbrev together : Packet k.setup.flow (∀ i, A i) where
  desk := (jointDesk (company x)).bundle
  signal z i := (x i).signal (z i)
  inj _ _ e := funext fun i => (x i).inj (congrFun e i)

lemma together_ht :
    k.setup.flow.ht (together x).desk ≤ ∑ i, k.setup.flow.ht (x i).desk :=
  joint_ht (company x)

lemma together_carry (tr : k.Traffic) (i) :
    (x i).desk.2.Carries id (together x).desk.2 (fun z => z i) :=
  (tr.merge (company x)).carry i

variable [∀ i, AddCommGroup (A i)]

lemma together_family :
    Deck.mk (company x) 0 (together x).signal = Deck.pi fun i => (x i).deck :=
  deck_family _ _

lemma together_deck :
    (together x).deck ≤ Deck.pi (fun i => (x i).deck) ∧
    Deck.pi (fun i => (x i).deck) ≤ (together x).deck := by
  rw [← together_family]
  exact joint_pair (company x) _

lemma together_rank (q) :
    (together x).deck.rank none q = (Deck.pi (fun i => (x i).deck)).rank none q := by
  rw [← together_family]
  exact joint_rank (company x) _ q
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Solo -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Kit
open Flow (Packet)
open ANG Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}
variable {I : Type} [Fintype I]

lemma price_proj {Ω α : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {x : ∀ i, Reel C (Ω i) (α i)} (hx : ∀ i, (x i).Roll) (i : I)
    {T : Config S K (α i)} (hT : T.Good) :
    (Reel.pi x).price .cold (pull (proj i) T) = (x i).price .cold T := by
  classical
  let u : ∀ j, Config S K (α j) := Function.update (fun _ => 0) i T
  have at_i : u i = T := Function.update_self ..
  have off (j) (h : j ≠ i) : u j = 0 := Function.update_of_ne h ..
  have good (j) : (u j).Good := by
    obtain rfl|h := eq_or_ne j i
    · rwa [at_i]
    · rw [off j h]; exact good_zero
  have h := Reel.price_pi hx .cold good
  rw [Fintype.sum_eq_single i (by intro j t; rw [off j t,map_zero]),
      Fintype.sum_eq_single i (by intro j t; rw [off j t,(hx j).cold_zero]), at_i] at h
  exact h

lemma rig_price_proj {k : Kit C} (c : Flow.Ctx k.flow) (i : c.I)
    {T : Config S K (c.desk i).1} (hT : T.Good) :
    (rig c 0).price .cold (pull (c.sym i) T) = (item c i).reel.price .cold T := by
  have hx := fun j => (item c j).ready.roll
  rw [← price_proj hx i hT,
    ← (rig_zero_iso c).price (Reel.Roll.pi hx) _ ((good_pull _).mpr hT),
    pull_pull]
  rfl

lemma together_solo {A : I → Type} {k : Kit C} (x : ∀ i, Packet k.flow (A i))
    {ι : Type} [Fintype ι] (a : Chart S ι) (i : I)
    {B : Type} (f : (x i).desk.1 → B) (p) :
    solo (Kit.st (together x).desk.2) a (fun z => f (z i)) p =
      solo (Kit.st (x i).desk.2) a f p := by
  have h := rig_price_proj (company x) i (T := ANG.tap a f p) good_record
  rw [ANG.tap,pull_record] at h
  exact h

variable {Ω Ω' α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}

lemma left_cold (hx : x.Roll) (hy : y.Roll) {T} (hT : T.Good) :
    (x.prod y).price .cold (pull Prod.fst T) = x.price .cold T := by
  rw [hx.left_price hy _ hT,hy.cold_zero,add_zero]

lemma flight_cold (hx : x.Ready) {f : α → β} (hf : Function.Surjective f)
    {T} (hT : T.Good) {U} (hU : U.Good) :
    (x.flight f T).price .cold U ≤ x.price .cold (pull f U) := by
  have r := hx.flight hf hT
  have h := (Reel.flight_scripted x f hT).cold hx.toStock r.toStock hx.toStock
    ((good_pull Prod.fst).mpr hU)
  rw [left_cold r.roll hx.roll hU,pull_pull] at h
  rw [← left_cold hx.roll hx.roll ((good_pull f).mpr hU),pull_pull]
  exact h

lemma output_cold (hx : x.Ready) (hy : y.Ready)
    {A : Type} {f : α → A} (hf : Function.Surjective f)
    {n : ℕ} {T} (hT : T.Good) {U : Config S K A} (hU : U.Good) (i : Fin n) :
    (x.output f n y T).price .cold (pull (proj i) U) ≤ x.price .cold (pull f U) := by
  have l := left_cold (hx.copies n).roll hy.roll
    ((good_pull (proj i)).mpr ((good_pull f).mpr hU))
  have p := price_proj (fun _ : Fin n => hx.roll) i ((good_pull f).mpr hU)
  apply le_trans (flight_cold ((hx.copies n).prod hy) (hy.senders_onto hf) hT
    ((good_pull (proj i)).mpr hU))
  have eq := l.trans p
  rw [pull_pull, pull_pull] at eq
  rw [pull_pull]
  exact eq.le
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Housing.Bounds -/
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Env.Valid

variable {e : Env} (v : e.Valid)
include v

theorem small :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi⟩

theorem scales :
    1000 ≤ (e.d : ℝ) ∧ 0 < e.s ∧ (e.d : ℝ)^2 * e.s ≤ 1 ∧
    1 / e.s ^ 1000 ≤ e.zmin ∧ e.zmin ≤ e.M ∧
    0 < e.eps ∧ e.eps * e.M ^ 10 ≤ 1 :=
  ⟨v.d_lo, v.s_pos, v.s_hi, v.z_lo, v.m_lo, v.eps_pos, v.eps_hi⟩

theorem M_pos : 0 < e.M := by exact (one_div_pos.mpr (pow_pos v.s_pos _)).trans_le (v.z_lo.trans v.m_lo)

theorem z_pos : 0 < e.zmin := by exact (one_div_pos.mpr (pow_pos v.s_pos _)).trans_le v.z_lo

theorem d_pos : 0 < e.d := by exact (Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by norm_num) v.d_lo)

theorem d_real_pos : 0 < (e.d : ℝ) := by exact lt_of_lt_of_le (by norm_num) v.d_lo

theorem delta_pos : 0 < e.delta :=
  mul_pos v.eps_pos (pow_pos v.s_pos _)

theorem guard_pos : 0 < e.guard := pow_pos v.s_pos _
set_option maxRecDepth 2048 in
theorem margin_pos : 0 < e.margin := pow_pos v.s_pos 100
set_option maxRecDepth 8192 in
theorem dust_pos : 0 < e.dust := by
  rw [Env.dust]
  exact pow_pos v.s_pos 1000

theorem guard_lt : e.guard < 1 := by
  unfold Env.guard
  have a : e.s < 1 := by
    have hh := mul_le_mul_of_nonneg_right
      (show 2 ≤ (e.d:ℝ)^2 by nlinarith only [v.d_lo]) v.s_pos.le
    linarith only [hh,v.s_hi]
  exact pow_lt_one₀ v.s_pos.le a (by decide)

end Env.Valid

variable {d : ℕ}

def Rect.Solid (R : Rect d) : Prop := ∀ i, 0 < R.w i
def Cell.Solid (x : Cell d) : Prop := x.box.Solid

def Cell.core (x : Cell d) (s : ℝ) : Cell d :=
  {x with box := x.box.core s}

@[simp] theorem Rect.core_zero (R : Rect d) : R.core 0 = R := by
  apply Rect.ext <;> simp [core]

@[simp] theorem Cell.core_zero (x : Cell d) : x.core 0 = x := by simp [core]

@[simp] theorem Cell.withH_tag (x : Cell d) (h : ℝ) (i : Tag) :
    (x.withH h).tag i = if i = 0 then h else x.tag i := rfl
@[simp] theorem Cell.withH_box (x : Cell d) (h : ℝ) : (x.withH h).box = x.box := rfl
@[simp] theorem Cell.withH_z (x : Cell d) (h : ℝ) : (x.withH h).z = x.z := rfl
@[simp] theorem Cell.withH_payload (x : Cell d) (h : ℝ) : (x.withH h).payload = x.payload := rfl

variable {s : ℝ}

theorem Rect.Solid.core {R : Rect d} (h : R.Solid) (hs : s < 1) :
    (R.core s).Solid :=
  fun i => mul_pos (sub_pos.mpr hs) (h i)

theorem Cell.Solid.core {x : Cell d} (h : x.Solid) (hs : s < 1) :
    (x.core s).Solid := Rect.Solid.core h hs

theorem Rect.Solid.vol_pos {R : Rect d} (h : R.Solid) : 0 < R.vol :=
  Finset.prod_pos fun i _ => h i

theorem Rect.core_vol (R : Rect d) (s : ℝ) :
    (R.core s).vol = (1-s)^d * R.vol := by
  simp [vol, core, Finset.prod_mul_distrib]

variable {e : Env} {x : Cell e.d} {b : Brick e.d}

theorem GoodCell.z_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.z :=
  v.z_pos.trans_le hx.z_lo

theorem GoodCell.solid (hx : GoodCell e x) (v : e.Valid) : x.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hx.lo i)

theorem GoodCell.vol_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.box.vol :=
  Rect.Solid.vol_pos (hx.solid v)

theorem GoodCell.payload_pos (hx : GoodCell e x) (v : e.Valid) : 0 < x.payload :=
  div_pos (hx.vol_pos v) (pow_pos (hx.z_pos v) _)

theorem GoodBrick.solid (hb : GoodBrick e b) (v : e.Valid) : b.box.Solid :=
  fun i => (one_div_pos.mpr v.M_pos).trans_le (hb.lo i)

theorem GoodCell.withH (hx : GoodCell e x) (v : e.Valid) {h : ℝ} (hh : |h| ≤ 1) :
    GoodCell e (x.withH h) :=
  { hx with
    tag_bdd := fun i => by
      rw [Cell.withH_tag]
      split
      · exact hh.trans (le_trans (by norm_num) v.d_lo)
      · exact hx.tag_bdd i }

end OAI.NumberTheory.EllipticRank.Housing
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Bound -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Housing

namespace Dial

variable (d : Dial)

def v := d.eps ^ 2

theorem M_H : (d.I.M : ℝ)^100000 ≤ d.I.H := by
  apply pow_le_pow_right₀
  · exact d.I.M_one
  · exact (by decide : 100000 ≤ 1000000).trans (d.I.J_big.trans (Nat.le_self_pow (by decide) _))

private theorem geo_growth {x y z H u : ℝ} (hx : 1 ≤ x) (xy : x ^ 10000 ≤ y)
    (yz : y ^ 10000 ≤ z) (zH : z ≤ H) (hu : H ^ 10000 ≤ u) :
    x ^ 100000 ≤ u := by
  have hx' := one_le_pow₀ (n := 10000) hx
  have hy : 1 ≤ y := hx'.trans xy
  have hH : 1 ≤ H := (one_le_pow₀ hy).trans (yz.trans zH)
  have h : x ^ (10000 * 10 : ℕ) ≤ y ^ 10 := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hx') xy _
  exact h.trans ((pow_le_pow_right₀ hy (by decide : 10 ≤ 10000)).trans
    (yz.trans (zH.trans ((le_self_pow₀ hH (by decide : (10000 : ℕ) ≠ 0)).trans hu))))

theorem geo :
    1000000 ≤ (d.d:ℝ) ∧
    0 < d.s ∧
    (d.d:ℝ)^100000 ≤ d.s⁻¹ ∧
    d.s⁻¹ ^ 1000 ≤ d.zmin ∧
    d.zmin ≤ d.M ∧
    d.M ^ 10000 ≤ d.eps⁻¹ ∧
    0 < d.eps :=
  ⟨d.d_large,d.s_pos,geo_growth (le_trans (by norm_num) d.d_large) d.d_N d.N_n d.n_H d.H_s,
    d.s_z,d.z_M,d.M_eps',d.eps_pos⟩

theorem pay :
    1000000 ≤ d.I.L ∧
    d.I.L^32 ≤ d.I.G ∧ (d.I.G:ℝ)^64 ≤ d.I.M ∧
    (d.I.G:ℝ)^10000 ≤ d.N ∧
    (d.N:ℝ)^10000 ≤ d.n ∧
    (d.n:ℝ) ≤ d.I.H ∧
    (d.I.M:ℝ)^100000 ≤ d.I.H ∧
    d.I.H^10000 ≤ d.s⁻¹ ∧ d.s > 0 :=
  ⟨by exact d.I.L_lower,d.I.L_le,d.I.G_le,d.G_N,d.N_n,
    d.n_H,d.M_H,d.H_s,d.s_pos⟩


lemma ord_M_H : (d.I.M:ℝ) ≤ d.I.H :=
  (le_self_pow₀ d.I.M_one (by decide : (100000:ℕ) ≠ 0)).trans d.M_H

lemma ord_L_small : d.I.L ≤ (d.I.M:ℝ)/4 := by
  have h : 4 ≤ (d.I.G:ℝ) := le_trans (by norm_num) (by exact_mod_cast d.I.G_lower : (1000000:ℝ) ≤ d.I.G)
  have a := mul_le_mul d.I.L_G h (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  exact a.trans (by rw [← sq]; exact (pow_le_pow_right₀ d.I.G_one (by decide : 2 ≤ (64:ℕ))).trans d.I.G_le)

lemma ord_eps_s : d.eps ≤ d.s := d.eps_s.trans (pow_le_of_le_one d.s_pos.le
  (d.s_small.trans (by norm_num)) (by decide))

lemma ord_eps_one : d.eps ≤ 1/2 := d.ord_eps_s.trans (d.s_small.trans (by norm_num))

lemma ord_eps_N : d.eps*(d.N:ℝ) ≤ (d.N:ℝ)⁻¹/4 := by
  have hn : 0 < (d.N:ℝ) := lt_of_lt_of_le (by norm_num) d.N_large
  have h : (d.N:ℝ)^3 ≤ d.s⁻¹ :=
    (pow_le_pow_right₀ (le_trans (by norm_num) d.N_large) (by decide : 3 ≤ (10000:ℕ))).trans
      (d.N_n.trans (d.n_H.trans ((le_self_pow₀ (le_trans (by norm_num) d.H_large) (by decide)).trans d.H_s)))
  have a : 4*(d.N:ℝ)^2 ≤ d.s⁻¹ :=
    (mul_le_mul_of_nonneg_right (le_trans (by norm_num) d.N_large) (sq_nonneg _)).trans
      (by rw [← pow_succ']; exact h)
  have b := mul_le_mul_of_nonneg_right a d.s_pos.le
  rw [inv_mul_cancel₀ d.s_pos.ne'] at b
  apply (mul_le_mul_of_nonneg_right d.ord_eps_s hn.le).trans
  field_simp
  linarith only [b]

lemma ord_eps_16 : d.eps^16 ≤ (d.N:ℝ)⁻¹/4 :=
  (pow_le_of_le_one d.eps_pos.le (d.ord_eps_one.trans (by norm_num)) (by decide)).trans
    ((le_mul_of_one_le_right d.eps_pos.le (le_trans (by norm_num) d.N_large)).trans d.ord_eps_N)

lemma ord_dust : 10*(d.I.G:ℝ)^2*d.I.dust^4 ≤ d.I.dust := by
  have a := d.I.G_M.trans d.ord_M_H
  have b := mul_le_mul (le_trans (by norm_num : (10:ℝ) ≤ 1000000) d.H_large)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) a 2) (sq_nonneg _) d.I.H_pos.le
  have hp := d.I.H_pos
  unfold Inv.Scale.dust
  field_simp
  linarith only [b]

set_option maxHeartbeats 400000 in
lemma ord_fee {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a)
    (flat : a ≤ d.I.dust^4 + v / (d.I.G:ℝ)^100) :
    3*d.I.dust^5 + d.I.dust^64 + 2*d.I.L*a ≤ d.I.fee v / d.I.G := by
  have h := d.I.G_real
  have z := d.I.dust_nn
  have m := d.I.dust_le_one
  have hp := d.I.G_one
  have b : 2*(d.I.G:ℝ)^2*(v / (d.I.G:ℝ)^100) ≤ v / (d.I.G:ℝ)^64 := by
    have hz : 2*(d.I.G:ℝ)^66 ≤ (d.I.G:ℝ)^100 :=
      (mul_le_mul_of_nonneg_right d.I.G_two (by positivity)).trans (by
        rw [← pow_succ']; exact pow_le_pow_right₀ hp (by decide))
    field_simp
    exact mul_le_mul_of_nonneg_right (d.I.G_two.trans (le_self_pow₀ hp (by decide))) hv
  have da : (3*d.I.dust^5+d.I.dust^64)*(d.I.G:ℝ) ≤ 4*d.I.dust^4*(d.I.G:ℝ)^2 := by
    apply mul_le_mul _ (le_self_pow₀ hp (by decide)) (by positivity) (by positivity)
    linarith only [pow_le_pow_of_le_one z m (by decide : 4 ≤ (5:ℕ)),
      pow_le_pow_of_le_one z m (by decide : 4 ≤ (64:ℕ))]
  have u := mul_le_mul (mul_le_mul_of_nonneg_left d.I.L_G (by norm_num : (0:ℝ) ≤ 2))
    flat ha (by positivity)
  unfold Inv.Scale.fee
  rw [le_div_iff₀ h]
  linarith only [da,b,d.ord_dust,mul_le_mul_of_nonneg_right u h.le,
    mul_nonneg (sq_nonneg (d.I.G:ℝ)) (pow_nonneg z 4)]

lemma ord_depth {v : ℝ} (hv : 0 ≤ v) :
    (((d.I.J^5:ℕ):ℝ)+1)*(d.I.fee v / d.I.G) + d.I.dust^5 ≤ d.I.fee v := by
  have hj : (d.I.J:ℝ) ≤ d.I.l := by exact_mod_cast d.I.J_le
  have l : 1000000 ≤ (d.I.l:ℝ) := by exact_mod_cast d.I.l_lower
  have b : 2*((d.I.J:ℝ)^5+1) ≤ d.I.G := by
    have m : 4*(d.I.l:ℝ)^5 ≤ d.I.G :=
      (mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 1000000).trans l) (by positivity)).trans
        (by rw [← pow_succ']; exact (pow_le_pow_right₀ d.I.l_one (by decide : 6 ≤ (32:ℕ))).trans (d.I.l_le.trans d.I.L_G))
    linarith only [m,one_le_pow₀ (n := 5) d.I.l_one,pow_le_pow_left₀ (Nat.cast_nonneg _) hj 5]
  have e : d.I.dust ≤ d.I.fee v := le_add_of_nonneg_right (div_nonneg hv (by positivity))
  have k := mul_le_mul_of_nonneg_right b (div_nonneg (d.I.dust_nn.trans e) d.I.G_real.le)
  rw [mul_div_cancel₀ _ d.I.G_real.ne'] at k
  have hd : d.I.dust ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) d.H_large)
  have small := pow_le_pow_of_le_one d.I.dust_nn d.I.dust_le_one (by decide : 2 ≤ (5:ℕ))
  push_cast
  linarith only [k,e,small,mul_le_mul_of_nonneg_right hd d.I.dust_nn]

example : d.v ≤ d.s * d.half := by
  unfold v half
  rw [sq,← mul_div_assoc,le_div_iff₀ (pow_pos d.s_pos _)]
  have he : d.eps ≤ d.s := d.eps_s.trans (pow_le_of_le_one d.s_pos.le
    (d.s_small.trans (by norm_num)) (by decide))
  have ha := pow_le_one₀ d.s_pos.le (d.s_small.trans (by norm_num)) (n := 100)
  exact (mul_le_of_le_one_right (mul_nonneg d.eps_pos.le d.eps_pos.le) ha).trans
    (mul_le_mul_of_nonneg_right he d.eps_pos.le)
end Dial
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Pile -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {a : Shape (t.g r)}

open ANG Wind

structure Pile (t : Theater) (r : Shard) (a : Shape (t.g r)) where
  packet : t.Reg r a
  tone : t.Tone r a packet

namespace Pile
variable (x : Pile t r a)

abbrev pile := x.packet.deck
 
def e := t.Pe r x.packet
 
def ht := t.Ph r x.packet

lemma e_nn : 0 ≤ x.e :=
  div_nonneg (x.packet.desk.2.e_nonneg) (t.E_pos r).le

lemma ht_nn : 0 ≤ x.ht :=
  div_nonneg (x.packet.desk.2.ht_nonneg) (t.Z_pos r).le

lemma e_eq : x.e = x.pile.ent / t.E r := by rw [Flow.Packet.ent_deck]; rfl

variable (t r a)

def nil : Pile t r a where
  packet := {
    desk := (t.kit.fresh_desk (α := Unit)).choose.bundle
    signal := fun _ => 0
    inj := fun _ _ _ => rfl}
  tone := by
    intro i z p _
    rw [solo, tap, ← zero_add (Config.record ..)]
    apply (Reel.Roll.record_free (Kit.st _).ready.roll _ Config.good_zero _).trans
      (Kit.st _).ready.roll.cold_zero
    exact Filter.Eventually.of_forall fun _ => RD.holds (fun _ _ _ => rfl)

instance : Nonempty (Pile t r a) := ⟨nil ..⟩

lemma nil_pile : (nil t r a).pile = 0 :=
  Deck.mk_const ..

lemma nil_e : (nil t r a).e = 0 := by rw [e_eq,nil_pile,Deck.ent_zero,zero_div]

lemma nil_ht : (nil t r a).ht = 0 := by
  change (t.kit.fresh_desk (α := Unit)).choose.ht / _ = _
  rw [t.kit.fresh_desk.choose_spec.2,zero_div]

variable {t r a}
variable (u : Shard.Lift r s)

abbrev cluster := together (fun _ : u.I => x.packet)

abbrev copy : Pile t s (t.adjust s a) where
  packet := (x.cluster u).map (u.glue a) (u.glue a).injective
  tone := by
    intro i z p h
    let j := u.rep t.toStage i
    exact (together_solo (fun _ : u.I => x.packet) t.frame j.1
      (t.pitch r (a := a) j.2 z ∘ x.packet.signal) p).trans (x.tone _ _ _ h)

lemma copy_pile :
    (x.copy u).pile ≤ u.copy a x.pile ∧ u.copy a x.pile ≤ (x.copy u).pile := by
  have h := together_deck (fun _ : u.I => x.packet)
  rw [show (x.copy u).pile = (x.cluster u).deck.map (u.glue a).toAddMonoidHom from rfl, Shard.Lift.copy]
  exact ⟨Deck.map_mono (u.glue a).toAddMonoidHom h.1,
    Deck.map_mono (u.glue a).toAddMonoidHom h.2⟩

lemma copy_rank (q) :
    (x.copy u).pile.rank none q = (u.copy a x.pile).rank none q := by
  change (((x.cluster u).deck).map (u.glue a).toAddMonoidHom).rank _ _ = _
  rw [Deck.rank_map,Shard.Lift.copy,Deck.rank_map]
  exact together_rank (fun _ : u.I => x.packet) _

lemma copy_e : (x.copy u).e = x.e := by
  have h := x.copy_pile u
  rw [e_eq,e_eq,(Deck.ent_mono h.1).antisymm (Deck.ent_mono h.2),u.copy_ent,u.E,
    mul_div_mul_left _ _ u.size_pos.ne']

lemma copy_ht : (x.copy u).ht ≤ x.ht := by
  have h := together_ht (fun _ : u.I => x.packet)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h (t.Z_pos s).le).trans
  rw [u.Z,mul_div_mul_left _ _ u.size_pos.ne']
  exact le_rfl

end Pile

structure Theater.Rolling (t : Theater) : Prop where
  traffic : t.kit.Traffic
  cap {r : Shard} {a : Shape (t.g r)} (x : Pile t r a) : x.e ≤ a.vol
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Ramp -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {a : Shape (t.g r)}

open Flow (Test)

def Stage.rise (t : Stage) (i : t.Row) : ℝ := 5 * (2*t.N - i.val)

lemma Stage.rise_nn (t : Stage) (i : t.Row) : 0 ≤ t.rise i := by
  unfold rise
  have h : (i.val : ℝ) < 2*t.N := by exact_mod_cast i.isLt
  linarith

lemma Stage.rise_le (t : Stage) (i : t.Row) : t.rise i ≤ 10*t.N := by
  unfold rise
  linarith [(i.val.cast_nonneg (α := ℝ))]

def Stage.ramp (t : Stage) {r : Shard} (a : Shape (t.g r)) : Exact a.Label :=
  ∑ i : t.RowLabel r, Test.exact (t.rise i.2 * t.n) (fun x => x i)

lemma ramp_transfer (u : Shard.Lift r s) :
    (t.ramp (t.adjust s a)).pull (u.glue a) = Test.pi (fun _ : u.I => t.ramp a) := by
  simp only [Stage.ramp,Test.pi,Test.sum_pull,Test.exact_pull]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (u.rep t.toStage) _ _ (fun _ => rfl)

namespace Pile
variable (x : Pile t r a)

def ramp := x.pile.rank none (t.ramp a) / t.Z r

lemma ramp_nn : 0 ≤ x.ramp :=
  div_nonneg (Deck.rank_nonneg ..) (t.Z_pos r).le

lemma ramp_le : x.ramp ≤ 10*t.N * x.e := by
  rw [e_eq,ramp]
  have b : (t.ramp a).Bounded (10*t.N*t.n) :=
    Test.bounded_sum.mpr (fun i _ => Test.bounded_exact.mpr
      (mul_le_mul_of_nonneg_right (t.rise_le i.2) t.n_pos.le))
  apply (div_le_div_of_nonneg_right
    (x.packet.deck_fullAt.startsGE.rank_le none (by positivity) b)
    (t.Z_pos r).le).trans
  rw [sub_zero,Stage.Z]
  apply le_of_eq
  field_simp [t.n_pos.ne']

lemma copy_ramp (u : Shard.Lift r s) : (x.copy u).ramp = x.ramp := by
  rw [ramp,ramp,copy_rank,Shard.Lift.copy, Deck.rank_map]
  have e : (t.ramp (t.adjust s a)).pull (u.glue a).toAddMonoidHom = _ :=
    ramp_transfer (t := t) (a := a) u
  rw [e,Deck.block,Deck.rank_pi,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,u.Z,mul_div_mul_left _ _ u.size_pos.ne']
end Pile
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Receipt -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}

open scoped BigOperators

variable {R : Inv.Roll}

structure Receipt (t : Theater) (r : Shard) (R : Inv.Roll) where
  src : Shape (t.g r)
  dst : R.Ω → Shape (t.g r)
  beam (i) : src.Sig →+ (dst i).Sig
  mist (i) : Deck t.P.flow (dst i).Label

namespace Receipt
variable (q : Receipt t r R)

abbrev Entry := Pile t r q.src

abbrev rays (i) : q.src.Label →+ (q.dst i).Label := along (q.beam i)

abbrev ray (i) (x : q.Entry) := q.mist i + x.pile.map (q.rays i)

def ask (i) (x : q.Entry) := (q.ray i x).ent / t.E r

lemma ask_nn (i) (x) : 0 ≤ q.ask i x :=
  div_nonneg (Deck.ent_nonneg ..) (t.E_pos r).le

def toll (x : q.Entry) := 𝔼 i, q.ask i x

lemma toll_nn (x) : 0 ≤ q.toll x := Finset.expect_nonneg (fun i _ => q.ask_nn i x)

def score (x : q.Entry) :=
  -x.ht + t.I.L * x.e - 2*t.I.L * q.toll x

def merit (x : q.Entry) := q.score x - t.I.dust^8 * x.ramp

lemma merit_le_score (x) : q.merit x ≤ q.score x :=
  sub_le_self _ (mul_nonneg (by positivity) x.ramp_nn)

lemma score_le (C : t.Rolling) (x) : q.score x ≤ t.I.L * q.src.vol - x.ht := by
  unfold score
  have h := mul_le_mul_of_nonneg_left (C.cap x) (show 0 ≤ t.I.L by exact le_trans (by norm_num) t.I.L_lower)
  linarith only [h,mul_nonneg (show 0 ≤ 2*t.I.L by exact mul_nonneg (by norm_num) (le_trans (by norm_num) t.I.L_lower)) (q.toll_nn x)]

lemma score_merit (C : t.Rolling) (small : q.src.vol ≤ t.I.H ^ 2) (x) :
    q.score x ≤ q.merit x + t.I.dust^5 := by
  suffices h : t.I.dust^8 * x.ramp ≤ t.I.dust^5 by
    unfold merit
    linarith only [h]
  have nH : (t.N : ℝ) ≤ t.I.H :=
    (le_self_pow₀ (le_trans (by norm_num) t.N_large) (by decide : (10000:ℕ) ≠ 0)).trans (t.N_n.trans t.n_H)
  have ten : 10*(t.N:ℝ) ≤ t.I.H := by
    apply le_trans _ (t.N_n.trans t.n_H)
    apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) t.N_large) (by decide : 2 ≤ (10000:ℕ)))
    nlinarith only [t.N_large]
  have r := x.ramp_le.trans (mul_le_mul ten ((C.cap x).trans small) x.e_nn t.I.H_pos.le)
  apply (mul_le_mul_of_nonneg_left r (pow_nonneg t.I.dust_nn _)).trans_eq
  unfold Inv.Scale.dust
  have := t.I.H_pos
  field_simp

abbrev lift (u : Shard.Lift r s) : Receipt t s R where
  src := t.adjust s q.src
  dst i := t.adjust s (q.dst i)
  beam := q.beam
  mist i := u.copy (q.dst i) (q.mist i)

abbrev replace (m : ∀ i, Deck t.P.flow (q.dst i).Label) : Receipt t r R :=
  ⟨q.src,q.dst,q.beam,m⟩

lemma merit_replace {m} (h : ∀ i, m i ≤ q.mist i) (x) :
    q.merit x ≤ (q.replace m).merit x := by
  apply sub_le_sub _ le_rfl
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (by exact mul_nonneg (by norm_num) (le_trans (by norm_num) t.I.L_lower))
  refine Finset.expect_le_expect (fun i _ => ?_)
  exact div_le_div_of_nonneg_right
    (Deck.ent_mono (add_le_add_left (h i) _)) (t.E_pos r).le

lemma merit_congr {m} (h : ∀ i, m i = q.mist i) (x) :
    (q.replace m).merit x = q.merit x := by
  cases funext h
  rfl

lemma ask_lift (u : Shard.Lift r s) (i) (x : Deck t.P.flow q.src.Label)
    (y : (q.lift u).Entry) (h : y.pile ≤ u.copy q.src x) :
    (q.lift u).ask i y ≤ (q.mist i + x.map (q.rays i)).ent / t.E r := by
  have l : (q.lift u).ray i y ≤ u.copy (q.dst i) (q.mist i + x.map (q.rays i)) := by
    rw [u.copy_add,rays,u.copy_along q.src]
    exact add_le_add_right (Deck.map_mono _ h) _
  apply (div_le_div_of_nonneg_right (Deck.ent_mono l) (t.E_pos s).le).trans
  rw [u.copy_ent,u.E,mul_div_mul_left _ _ u.size_pos.ne']

lemma merit_copy (u : Shard.Lift r s) (x) :
    q.merit x ≤ (q.lift u).merit (x.copy u) := by
  rw [merit,merit,Pile.copy_ramp]
  apply sub_le_sub _ le_rfl
  rw [score,score,Pile.copy_e]
  apply sub_le_sub (add_le_add (neg_le_neg (x.copy_ht u)) le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by exact mul_nonneg (by norm_num) (le_trans (by norm_num) t.I.L_lower))
  exact Finset.expect_le_expect fun i _ =>
    q.ask_lift u i x.pile (x.copy u) (x.copy_pile u).1

lemma lift_trans {z} (u : Shard.Lift r s) (v : Shard.Lift s z) :
    (q.lift u).lift v = q.lift (u.trans v) := by
  unfold lift
  dsimp
  congr 1
  funext i
  exact u.copy_trans ..

lemma lift_one : q.lift (.one r) = q := by
  cases q
  unfold lift
  dsimp
  congr 1
  funext i
  exact Shard.Lift.copy_one ..

lemma lift_same {u v : Shard.Lift r s} (h : u.Same v) :
    q.lift u = q.lift v := by
  unfold lift
  congr 1
  funext i
  exact u.copy_same _ v h _

def scores : Set ℝ :=
  {m | ∃ (s : Shard) (u : Shard.Lift r s), m ∈ Set.range (q.lift u).merit}

lemma in_scores (x) : q.merit x ∈ q.scores :=
  ⟨_,.one r,q.lift_one.symm ▸ (Set.mem_range_self x : q.merit x ∈ Set.range q.merit)⟩

lemma nonempty_scores : q.scores.Nonempty :=
  ⟨_,q.in_scores (Pile.nil ..)⟩

def award := sSup q.scores

lemma award_bound {m : ℝ}
    (h : ∀ {s : Shard} (u : Shard.Lift r s) (x), (q.lift u).merit x ≤ m) :
    q.award ≤ m := csSup_le q.nonempty_scores (by rintro _ ⟨s,u,x,rfl⟩; exact h u x)

lemma play (δ : ℝ) (pos : 0 < δ) :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _), q.award ≤ (q.lift u).merit x + δ := by
  obtain ⟨_,⟨s,u,x,rfl⟩,h⟩ :=
    exists_lt_of_lt_csSup q.nonempty_scores (sub_lt_self q.award pos)
  exact ⟨s,u,x,sub_le_iff_le_add.mp h.le⟩

variable (C : t.Rolling)
include C

lemma merit_upper (x) : q.merit x ≤ t.I.L * q.src.vol :=
  (q.merit_le_score x).trans ((q.score_le C x).trans (sub_le_self _ x.ht_nn))

lemma award_upper : q.award ≤ t.I.L * q.src.vol :=
  q.award_bound fun u x => (q.lift u).merit_upper C x

lemma le_award {m} (h : m ∈ q.scores) : m ≤ q.award := by
  apply le_csSup _ h
  refine ⟨t.I.L * q.src.vol, ?_⟩
  rintro _ ⟨s,u,x,rfl⟩
  exact (q.lift u).merit_upper C x

lemma merit_award (x) : q.merit x ≤ q.award :=
  q.le_award C (q.in_scores x)

lemma score_award (h : q.src.vol ≤ t.I.H ^ 2) (x) :
    q.score x ≤ q.award + t.I.dust^5 :=
  (q.score_merit C h x).trans (add_le_add_left (q.merit_award C x) _)

lemma award_lift (u : Shard.Lift r s) : (q.lift u).award ≤ q.award :=
  (q.lift u).award_bound fun v x =>
    q.le_award C ⟨_,u.trans v,by rw [← lift_trans]; exact Set.mem_range_self x⟩

lemma award_replace {m} (h : ∀ i, m i ≤ q.mist i) : q.award ≤ (q.replace m).award :=
  q.award_bound fun u x =>
    le_trans (b := ((q.replace m).lift u).merit x)
      ((q.lift u).merit_replace (m := ((q.replace m).lift u).mist)
        (fun i => u.copy_mono _ (h i)) x)
      ((q.replace m).le_award C ⟨_,u,x,rfl⟩)

omit C in
 
lemma play_all {J : Type} [Finite J] (q : J → Receipt t r R)
    (δ : ℝ) (pos : 0 < δ) :
    ∃ (s : Shard) (u : Shard.Lift r s), ∀ j, ∃ x, (q j).award ≤ ((q j).lift u).merit x + δ := by
  choose s u x h using fun j => (q j).play δ pos
  obtain ⟨s',u',k⟩ := Shard.Lift.common u
  refine ⟨s',u',fun j => ?_⟩
  obtain ⟨v,w⟩ := k j
  rw [← (q j).lift_same w,← lift_trans]
  exact ⟨(x j).copy v,
    (h j).trans (add_le_add_left (((q j).lift (u j)).merit_copy v (x j)) _)⟩

def Near (x) := q.award ≤ q.merit x + t.I.dust^64

set_option maxRecDepth 2048 in
lemma champion :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _),
      (q.lift u).Near x ∧ q.award ≤ (q.lift u).merit x + t.I.dust^64 := by
  have hd : 0 < t.I.dust := by
    unfold Inv.Scale.dust
    exact inv_pos.mpr (lt_of_lt_of_le (by norm_num) t.H_large)
  obtain ⟨s,u,x,h⟩ := q.play (t.I.dust^64) (pow_pos hd 64)
  exact ⟨s,u,x,(q.award_lift C u).trans h,h⟩
end Receipt
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Grade -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Kit
open Flow (Packet Deck)
open ANG Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}
variable {k : Kit C}
variable {D A B : Type}

def Stain {D A : Type} (x : Packet k.flow D) (f : D → A)
    {D' : Type} (y : Packet k.flow D') (g : D' → A) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : Chart S ι)
    {B : Type} (h : A → B) p,
    solo (st y.desk.2) a (h ∘ g ∘ y.signal) p ≤ solo (st x.desk.2) a (h ∘ f ∘ x.signal) p

variable [AddCommGroup D] [AddCommGroup A] [AddCommGroup B]
variable (x : Packet k.flow D)

lemma retap (f : D →+ A) :
    ∃ y : Packet k.flow A, Stain x f y id ∧ y.deck ≤ x.deck.map f ∧
      y.deck.ent = (x.deck.map f).ent ∧ y.desk.2.ht ≤ x.desk.2.ht := by
  let g := f ∘ x.signal
  have s := Set.rangeFactorization_surjective (f := g)
  let d := (st x.desk.2).ready
  let y : Packet k.flow A := {
    desk := (k.desk (d.flight s good_zero)).bundle
    signal := Subtype.val
    inj := Subtype.val_injective}
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro ι _ a B h p
    have l := flight_cold d s good_zero
      (U := ANG.tap a (h ∘ Subtype.val) p) good_record
    rw [ANG.tap,pull_record] at l
    exact l
  · exact Deck.mk_le
      ((k.dom_of_extension d _ (d.flight_ext s good_zero)).comp Subtype.val) _ _
  · rw [Flow.Packet.ent_deck,Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    exact (k.desk_e _).trans <| ((d.flight_result s good_zero).2.trans (Reel.H_range g)).trans
      (Kit.H_eq _ _).symm
  · exact (k.desk_ht _).le.trans ((d.short_ht s).trans (Kit.ht_eq _).ge)

lemma residue (tr : k.Traffic) (f : D →+ A) :
    ∃ y : Packet k.flow D, Stain x id y id ∧ y.deck ≤ x.deck ∧
      y.deck.ent = x.deck.ent - (x.deck.map f).ent ∧ (y.deck.map f).ent = 0 ∧
      y.desk.2.ht + (st x.desk.2).ready.rate (f ∘ x.signal) ≤ x.desk.2.ht := by
  let d := (st x.desk.2).ready
  let g := f ∘ x.signal
  let y : Packet k.flow D := ⟨(k.desk (d.residual g)).bundle,x.signal,x.inj⟩
  let := tr.grading
  have h := tr.kernel d g
  refine ⟨y,?_,Deck.mk_le (h.dom.comp x.signal) _ _,?_,?_,h.ht'⟩
  · intro ι _ a B j p; exact d.residual_price _ _ good_record
  · rw [Flow.Packet.ent_deck,Flow.Packet.ent_deck,
      Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    exact h.e
  · rw [Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    exact h.trivial

lemma imprint (f : D →+ A) (ε : ℝ) (pos : 0 < ε) :
    ∃ (b : Shard) (y : Packet k.flow (b.label → A)),
      (∀ i, Stain x f y (fun a => a i)) ∧
      y.deck ≤ (x.deck.map f).block b.label ∧
      y.deck.ent = Fintype.card b.label * (x.deck.map f).ent ∧
      y.desk.2.ht ≤ Fintype.card b.label * ((st x.desk.2).ready.rate (f ∘ x.signal) + ε) := by
  let d := (st x.desk.2).ready
  let g := f ∘ x.signal
  have s := Set.rangeFactorization_surjective (f := g)
  obtain ⟨n,z,T,hT,hn,h⟩ := d.factory s ε pos
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r := z.st.ready
  let y : Packet k.flow (Fin n → A) := {
    desk := (k.desk (d.output_ready s r hT)).bundle
    signal := fun a i => (a i).val
    inj := fun _ _ eq => funext fun i => Subtype.ext (congrFun eq i)}
  refine ⟨{label := Fin n}, y, ?_, ?_, ?_, ?_⟩
  · intro i ι _ a B j p
    have l := output_cold d r s hT
      (U := ANG.tap a (j ∘ Subtype.val) p) good_record i
    rw [ANG.tap, pull_record,pull_record] at l
    exact l
  · have dom := (k.output_dom d s r hT).comp (fun z i => (z i).val)
    change y.deck ≤ Deck.pi (fun _ : Fin n => Deck.mk (.single x.desk) 0 g)
    rw [← deck_family]
    exact Deck.mk_le dom _ _
  · rw [Flow.Packet.ent_deck,Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    change (k.desk (d.output_ready s r hT)).e = Fintype.card (Fin n) * x.desk.2.H g
    rw [k.desk_e,d.output_e s r hT,Fintype.card_fin,Reel.H_range,Kit.H_eq]
  · change (k.desk (d.output_ready s r hT)).ht ≤ Fintype.card (Fin n) * (d.rate g + ε)
    rw [k.desk_ht,Fintype.card_fin,← d.rate_range]
    exact h

structure Cut (f : D →+ A) (g : D →+ B) (ε : ℝ) where
  b : Shard
  left : Packet k.flow (b.label → A)
  right : Packet k.flow B
  kernel : Deck k.flow D
  ker_le : kernel ≤ x.deck
  ker_null : (kernel.map f).ent = 0
  left_le : left.deck ≤ (x.deck.map f).block b.label
  right_le : right.deck ≤ kernel.map g
  rate : x.deck.ent = left.deck.ent / Fintype.card b.label + right.deck.ent
  cost : left.desk.2.ht / Fintype.card b.label + right.desk.2.ht ≤ x.desk.2.ht + ε
  left_stain (i) : Stain x f left (fun a => a i)
  right_stain : Stain x g right id

lemma cut (tr : k.Traffic) (f : D →+ A) (g : D →+ B) (inj : Function.Injective (f.prod g))
    (ε : ℝ) (pos : 0 < ε) : Nonempty (Cut x f g ε) := by
  obtain ⟨k,ks,kd,ke,kn,kh⟩ := residue x tr f
  obtain ⟨z,zs,zd,ze,zh⟩ := retap k g
  obtain ⟨b,y,ys,yd,ye,yh⟩ := imprint x f ε pos
  have card : 0 < (Fintype.card b.label : ℝ) := by positivity
  refine ⟨⟨b,y,z,k.deck,kd,kn,yd,zd,?_,?_,ys,?_⟩⟩
  · have ge : (k.deck.map g).ent = k.deck.ent := by
      refine le_antisymm (Deck.ent_map_le ..) ?_
      have h := Deck.ent_fst_snd (k.deck.map (f.prod g))
      rw [Deck.ent_map_eq _ inj, Deck.map_map,Deck.map_map] at h
      change _ ≤ (k.deck.map f).ent + (k.deck.map g).ent at h
      rwa [kn,zero_add] at h
    rw [ye,mul_div_cancel_left₀ _ card.ne',ze,ge,ke,add_sub_cancel]
  · exact (add_le_add ((div_le_iff₀' card).mpr yh) zh).trans <| by
      rw [add_comm, ← add_assoc]
      exact add_le_add_left kh ε
  · intro ι _ a B j p
    exact (zs a j p).trans (ks a (j ∘ g) p)
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Cut -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof
open Flow (Packet Deck)

variable {D A B : Type} [AddCommGroup D] [AddCommGroup A] [AddCommGroup B]

lemma deck_discard {F : Flow} [F.Laws] (x : Deck F D) (f : D →+ A) (g : D →+ B)
    (z : Deck F (A × B)) (null : (x.map g).ent = 0) :
    ((x.map f).map (.inl ..) + z).ent ≤ (x.map (f.prod g) + z).ent := by
  let w : Deck F ((A × B) × B) := x.map ((f.prod g).prod g) + z.map (.inl ..)
  have h : w.ent ≤ (x.map (f.prod g) + z).ent := by
    apply w.ent_fst_snd.trans
    simp only [w,Deck.add_map,Deck.map_map]
    change (x.map (f.prod g) + z.map (.id _)).ent + (x.map g + z.map 0).ent ≤ _
    simp [null]
  let c : (A × B) × B →+ A × B := AddMonoidHom.fst .. -
    (AddMonoidHom.inr ..).comp (.snd ..)
  apply le_trans _ h
  have l := Deck.ent_map_le w c
  rw [show w.map c = _ from Deck.add_map ..,Deck.map_map,Deck.map_map] at l
  have e : c.comp ((f.prod g).prod g) = (AddMonoidHom.inl ..).comp f := by
    ext <;> simp [c]
  have e' : c.comp (.inl ..) = .id _ := by ext <;> simp [c]
  rwa [e,e',Deck.map_id,← Deck.map_map] at l

lemma deck_divide {F : Flow} [F.Laws] (x k : Deck F D) (f : D →+ A) (g : D →+ B)
    (a : Deck F A) (b : Deck F B) (full : x.Full) (ker : k ≤ x)
    (null : (k.map g).ent = 0) :
    (a + k.map f).ent + (b + x.map g).ent ≤
      (a.prod b + x.map (f.prod g)).ent + x.defect := by
  let h := f.prod g
  let z := b.map (.inr ..) + x.map h
  have eq : z.map (.snd ..) = b + x.map g := by
    simp only [z,Deck.add_map,Deck.map_map]
    exact congrArg (· + x.map g) (Deck.map_id b)
  rw [← eq]
  apply (Deck.ent_triangular ..).trans
  rw [Deck.add_map,add_comm (a.map _),add_assoc]
  apply (deck_discard k f g _ null).trans
  apply (Deck.ent_mono (add_le_add_left (Deck.map_mono h ker) _)).trans
  apply le_trans _ (full.ent_dpi x (a.prod b) h)
  apply le_of_eq
  congr 1
  rw [Deck.prod_eq]
  unfold z
  ac_rfl

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}
variable {k : Kit C} {x : Packet k.flow D} {f : D →+ A} {g : D →+ B} {ε : ℝ}

variable {A' B' : Type} [AddCommGroup A'] [AddCommGroup B']

lemma Cut.divide (c : Cut x f g ε) (p : A →+ A') (q : B →+ B')
    (a : Deck k.flow A') (b : Deck k.flow B') :
    (a + (x.deck.map f).map p).ent + (b + c.right.deck.map q).ent ≤
      (b.prod a + x.deck.map ((q.comp g).prod (p.comp f))).ent + x.deck.defect := by
  rw [add_comm]
  have l := Deck.ent_mono (add_le_add_right (Deck.map_mono q c.right_le) b)
  apply (add_le_add_left l _).trans
  rw [Deck.map_map,Deck.map_map]
  refine deck_divide _ _ _ _ _ _ x.deck_full c.ker_le ?_
  apply le_antisymm _ (Deck.ent_nonneg _)
  rw [← Deck.map_map,← c.ker_null]
  exact Deck.ent_map_le ..
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Part -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

def Pile.Flat {a : Shape (t.g r)} (x : Pile t r a) : Prop :=
  x.pile.defect / t.E r ≤ t.I.dust^4 + a.vol / t.I.G^100

namespace Receipt
open scoped BigOperators

structure Part (q a : Receipt t r R) where
  src : q.src.Label →+ a.src.Label
  dst (i) : (q.dst i).Label →+ (a.dst i).Label
  wire (z : a.src.slot) : ∃ z', q.src.cell z' = a.src.cell z ∧
    ∀ i v, t.pitch r (a := a.src) i z (src v) = t.pitch r (a := q.src) i z' v
  square (i) : (a.rays i).comp src = (dst i).comp (q.rays i)

variable {q a b : Receipt t r R}

structure Compatible (f : Part q a) (g : Part q b) : Prop where
  inj : Function.Injective (f.src.prod g.src)
  noise (i) : (b.mist i).prod (a.mist i) =
    (q.mist i).map ((g.dst i).prod (f.dst i))

open ANG

lemma Part.tone (f : Part q a) (x : q.Entry)
    {D : Type} (y : t.Packet D) (g : D → a.src.Label)
    (st : Stain x.packet f.src y g)
    (i : t.RowLabel r) (z : a.src.slot) (φ : Wind.Face (Housing.Axis t.d))
    (h : ∀ s ∈ t.site i.2 (a.src.cell z), φ (Wind.dir s) ≤ 0) :
    solo (Kit.st y.desk.2) t.frame
      (t.pitch r (a := a.src) i z ∘ g ∘ y.signal) φ = 0 := by
  apply le_antisymm _ (solo_nonneg ..)
  apply (st t.frame (t.pitch r (a := a.src) i z) φ).trans
  obtain ⟨w,c,l⟩ := f.wire z
  rw [← c] at h
  rw [← Function.comp_assoc,
    show t.pitch r (a := a.src) i z ∘ f.src = _ from funext (l i)]
  exact (x.tone i w φ h).le

variable {x : q.Entry} {f : Part q a} {g : Part q b} {ε : ℝ}

structure Halving (x : q.Entry) (a b : Receipt t r R) (δ : ℝ) where
  s : Shard
  u : Shard.Lift r s
  y : (a.lift u).Entry
  z : b.Entry
  rate : y.e + z.e = x.e
  cost : y.ht + z.ht ≤ x.ht + δ
  ask (i) : (a.lift u).ask i y + b.ask i z ≤ q.ask i x + x.pile.defect / t.E r

namespace Construct
variable (f g)
variable (c : Cut x.packet f.src g.src ε)

abbrev u := Shard.Lift.repeatBy r c.b

abbrev y : (a.lift (u f g c)).Entry where
  packet := c.left.map ((u f g c).glue a.src) ((u f g c).glue a.src).injective
  tone := by
    intro i z φ h
    let j := (u f g c).rep t.toStage i
    exact f.tone x c.left _ (c.left_stain j.1) j.2 z φ h

abbrev z : b.Entry where
  packet := c.right
  tone := by
    intro i z φ h
    exact g.tone x _ _ c.right_stain i z φ h

lemma y_pile :
    (y f g c).pile = c.left.deck.map ((u f g c).glue a.src).toAddMonoidHom := rfl

def halve (h : Compatible f g) : Halving x a b (ε / t.Z r) where
  s := _
  u := u f g c
  y := y f g c
  z := z f g c
  rate := by
    rw [Pile.e_eq,Pile.e_eq,Pile.e_eq,y_pile,
      Deck.ent_map_eq _ (((u f g c).glue a.src).injective),
      (u f g c).E,← div_div,← add_div]
    exact congrArg (· / t.E r) c.rate.symm
  cost := by
    unfold Pile.ht Theater.Ph
    rw [(u f g c).Z,← div_div,← add_div,← add_div]
    exact div_le_div_of_nonneg_right c.cost (t.Z_pos r).le
  ask i := by
    have l := a.ask_lift (u f g c) i (x.pile.map f.src) (y f g c) (by
      rw [y_pile,Shard.Lift.copy]
      exact Deck.map_mono _ c.left_le)
    apply (add_le_add_left l _).trans
    unfold Receipt.ask
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ (t.E_pos r).le
    apply (c.divide (a.rays i) (b.rays i) (a.mist i) (b.mist i)).trans
    apply add_le_add_left
    rw [h.noise,g.square,f.square]
    have e := Deck.ent_map_le (q.ray i x) ((g.dst i).prod (f.dst i))
    unfold ray at e
    rw [Deck.add_map,Deck.map_map] at e
    exact e

end Construct

lemma Compatible.halve (h : Compatible f g) (C : t.Rolling) (δ : ℝ) (pos : 0 < δ) :
    Nonempty (Halving x a b δ) := by
  obtain ⟨c⟩ := cut x.packet C.traffic _ _ h.inj (δ * t.Z r) (mul_pos pos (t.Z_pos r))
  have k := Construct.halve f g c h
  rw [mul_div_cancel_right₀ δ (t.Z_pos r).ne'] at k
  exact ⟨k⟩

lemma Halving.tolls {δ} (k : Halving x a b δ) :
    (a.lift k.u).toll k.y + b.toll k.z ≤ q.toll x + x.pile.defect / t.E r := by
  have h := Finset.expect_le_expect (s := Finset.univ) fun i _ => k.ask i
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib] at h
  simpa [toll] using h

lemma Halving.score {δ} (k : Halving x a b δ) :
    q.score x ≤ (a.lift k.u).score k.y + b.score k.z +
      (δ + 2*t.I.L * (x.pile.defect / t.E r)) := by
  unfold Receipt.score
  rw [← k.rate]
  linarith only [mul_le_mul_of_nonneg_left k.tolls (show 0 ≤ 2*t.I.L by exact mul_nonneg (by norm_num) (le_trans (by norm_num) t.I.L_lower)), k.cost]

lemma Compatible.split (h : Compatible f g) (C : t.Rolling) (flat : x.Flat)
    (ha : a.src.vol ≤ t.I.H^2) (hb : b.src.vol ≤ t.I.H^2) :
    q.score x + t.I.dust^64 ≤ a.award + b.award + t.I.fee q.src.vol / t.I.G := by
  obtain ⟨k⟩ := h.halve (x := x) C (t.I.dust^5) (by exact pow_pos (show 0 < t.I.dust from inv_pos.mpr t.I.H_pos) _)
  calc
    _ ≤ (a.award + t.I.dust^5) + (b.award + t.I.dust^5) +
        (t.I.dust^5 + 2*t.I.L * (x.pile.defect / t.E r)) + t.I.dust^64 := add_le_add (k.score.trans <| add_le_add
        (add_le_add
          (((a.lift k.u).score_award C ha k.y).trans
            (add_le_add (a.award_lift C _) le_rfl)) (b.score_award C hb k.z)) le_rfl) le_rfl
    _ = a.award + b.award +
        (3*t.I.dust^5 + t.I.dust^64 + 2*t.I.L * (x.pile.defect / t.E r)) := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      have dv := div_nonneg x.pile.defect_nonneg (t.E_pos r).le
      exact t.toDial.ord_fee q.src.vol_nonneg dv flat

namespace Part
variable (f)

abbrev one (inj : Function.Injective f.src) (x : q.Entry) : a.Entry where
  packet := x.packet.map f.src inj
  tone := by
    intro i z φ h
    refine f.tone x _ id ?_ i z φ h
    intro ι _ a B j p
    exact le_rfl

lemma ask_one (inj : Function.Injective f.src) (x : q.Entry) (i) (noise : a.mist i = (q.mist i).map (f.dst i)) :
    a.ask i (f.one inj x) ≤ q.ask i x := by
  apply div_le_div_of_nonneg_right _ (t.E_pos r).le
  unfold ray
  rw [noise, show (f.one inj x).pile = x.pile.map f.src from rfl,
    Deck.map_map, f.square, ← Deck.map_map, ← Deck.add_map]
  exact Deck.ent_map_le ..

lemma leaf (x : q.Entry) (C : t.Rolling) (ha : a.src.vol ≤ t.I.H^2)
    (noise : ∀ i, a.mist i = (q.mist i).map (f.dst i))
    (inj : Function.Injective f.src) :
    q.score x + t.I.dust^64 ≤ a.award + t.I.fee q.src.vol / t.I.G := by
  have l : q.score x ≤ a.score (f.one inj x) := by
    apply sub_le_sub le_rfl
    apply mul_le_mul_of_nonneg_left _ (by exact mul_nonneg (by norm_num) (le_trans (by norm_num) t.I.L_lower))
    exact Finset.expect_le_expect (fun i _ => f.ask_one inj x i (noise i))
  apply (add_le_add (l.trans (a.score_award C ha _)) le_rfl).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  have h := t.toDial.ord_fee q.src.vol_nonneg (a := 0) le_rfl (by
    exact add_nonneg (pow_nonneg t.I.dust_nn _) (div_nonneg q.src.vol_nonneg (by positivity)))
  linarith only [h,pow_nonneg t.I.dust_nn 5]
end Part
end Receipt
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Pi -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

namespace Receipt
open scoped BigOperators

open scoped Classical

variable {J : Type} [Fintype J]

section
variable {g : Grid}

abbrev plant (a : J → Shape g) (j : J) :
    (a j).Label →+ (Shape.pi a).Label :=
  along (AddMonoidHom.single (fun j => (a j).Sig) j)

lemma plant_same (a : J → Shape g) (j : J) (x) (r) :
    plant a j x r j = x r := by
  change (Pi.single j (x r) : ∀ k, (a k).Sig) j = _
  rw [Pi.single_eq_same]

lemma plant_off (a : J → Shape g) (j : J) (x) (r) {k} (h : k ≠ j) :
    plant a j x r k = 0 := Pi.single_eq_of_ne h _

abbrev pick (a : J → Shape g) (j : J) :
    (Shape.pi a).Label →+ (a j).Label :=
  along (Pi.evalAddMonoidHom _ j)

end

abbrev pi (q : J → Receipt t r R) : Receipt t r R where
  src := Shape.pi fun j => (q j).src
  dst i := Shape.pi fun j => (q j).dst i
  beam i := {
    toFun x j := (q j).beam i (x j)
    map_zero' := funext (fun j => map_zero ((q j).beam i))
    map_add' x y := funext (fun j => map_add ((q j).beam i) (x j) (y j)) }
  mist i := ∑ j, ((q j).mist i).map (plant (fun k => (q k).dst i) j)

variable (q : J → Receipt t r R)

lemma pi_vol : (pi q).src.vol = ∑ j, (q j).src.vol := by
  rw [← finsum_eq_sum_of_fintype]
  exact Shape.vol_pi _

lemma pi_mist (i) :
    (pi q).mist i = ∑ j, ((q j).mist i).map (plant (fun k => (q k).dst i) j) := rfl

lemma pi_lift (u : Shard.Lift r s) :
    (pi q).lift u = pi (fun j => (q j).lift u) := by
  unfold pi lift
  dsimp
  congr 1
  funext i
  rw [u.copy_fsum]
  exact Finset.sum_congr rfl (fun j _ => u.copy_along ((q j).dst i) _ _ _)

abbrev spot (j : J) : Part (pi q) (q j) where
  src := pick _ j
  dst _ := pick _ j
  wire z := ⟨⟨j,z⟩,rfl,fun _ _ => rfl⟩
  square _ := rfl

lemma spot_noise (j : J) (i) :
    (q j).mist i = ((pi q).mist i).map ((spot q j).dst i) := by
  let a k := (q k).dst i
  symm
  rw [pi_mist,Deck.sum_map,Fintype.sum_eq_single j]
  · rw [Deck.map_map]
    have e : (pick a j).comp (plant a j) = .id _ :=
      AddMonoidHom.ext fun x => funext fun r => plant_same a j x r
    rw [e,Deck.map_id]
  · intro k h
    rw [Deck.map_map]
    have e : (pick a j).comp (plant a k) = 0 :=
      AddMonoidHom.ext fun x => funext fun r => plant_off a k x r h.symm
    rw [e,Deck.map_bot]

lemma spot_inj [Subsingleton J] (j : J) : Function.Injective (spot q j).src := by
  intro x y h
  funext r k
  obtain rfl : j = k := Subsingleton.elim ..
  exact congrFun h r

section
variable {g : Grid}
variable (a : J → Shape g) (p : J → Prop)

abbrev select : (Shape.pi a).Label →+ (Shape.pi (fun j : Subtype p => a j.val)).Label where
  toFun x i j := x i j.val
  map_zero' := rfl
  map_add' _ _ := rfl

lemma select_on (j : Subtype p) :
    (select a p).comp (plant a j.val) = plant (fun j : Subtype p => a j.val) j := by
  apply AddMonoidHom.ext
  intro x
  funext r k
  change plant a j.val x r k.val = _
  obtain rfl|h := eq_or_ne k j
  · rw [plant_same,plant_same]
  · rw [plant_off _ _ _ _ (Subtype.val_injective.ne h), plant_off _ _ _ _ h]

lemma select_off {j} (h : ¬p j) : (select a p).comp (plant a j) = 0 := by
  apply AddMonoidHom.ext
  intro x
  funext r k
  exact plant_off a j x r (k := k.val) (by rintro rfl; exact h k.property)

end

variable (p : J → Prop)
variable [DecidablePred p]

abbrev subpart : Part (pi q) (pi fun j : Subtype p => q j.val) where
  src := select _ p
  dst _ := select _ p
  wire
   | ⟨j,z⟩ => ⟨⟨j.val,z⟩, rfl, fun _ _ => rfl⟩
  square _ := rfl

theorem compatible : Compatible (subpart q p) (subpart q (fun j => ¬p j)) where
  inj x y h := by
    funext r j
    by_cases hj : p j
    · exact congrFun (congrFun (congrArg Prod.fst h) r) ⟨j,hj⟩
    · exact congrFun (congrFun (congrArg Prod.snd h) r) ⟨j,hj⟩
  noise i := by
    rw [Deck.prod_eq,pi_mist,pi_mist,pi_mist,Deck.sum_map,Deck.sum_map,Deck.sum_map, add_comm,← Fintype.sum_subtype_add_sum_subtype p]
    let a j := (q j).dst i
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Deck.map_map,Deck.map_map]
      congr 1
      apply AddMonoidHom.ext
      intro x
      exact Prod.ext
        (DFunLike.congr_fun (select_off a (fun j => ¬p j) (not_not.mpr j.property)) x).symm
        (DFunLike.congr_fun (select_on a p j) x).symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Deck.map_map,Deck.map_map]
      congr 1
      apply AddMonoidHom.ext
      intro x
      exact Prod.ext
        (DFunLike.congr_fun (select_on a (fun j => ¬p j) j) x).symm
        (DFunLike.congr_fun (select_off a p j.property) x).symm
end Receipt
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Tensor -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

namespace Receipt
open scoped BigOperators

variable {J : Type} [Fintype J]

structure Series (P : Receipt t r R → Prop) : Prop where
  basic (a) : P a → a.src.vol ≤ t.I.H
  flat {J : Type} [Fintype J] (q : J → Receipt t r R)
    (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    {s : Shard} (u : Shard.Lift r s) :
    ∀ x, (pi fun j => (q j).lift u).Near x → x.Flat

variable {P : Receipt t r R → Prop} (h : Series P) (C : t.Rolling)
variable (q : J → Receipt t r R)

include h in
lemma Series.small_lot (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j)) :
    (pi q).src.vol ≤ t.I.H ^ 2 := by
  rw [pi_vol]
  apply (Finset.sum_le_sum (fun j _ => h.basic (q j) (good j))).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right len (by exact t.I.H_pos.le)

include C in
lemma champion_pi :
    ∃ (s : Shard) (u : Shard.Lift r s) (x : _),
      (pi fun j => (q j).lift u).Near x ∧
      (pi q).award ≤ (pi fun j => (q j).lift u).merit x + t.I.dust^64 := by
  obtain ⟨s,u,e⟩ := (pi q).champion C
  rw [pi_lift] at e
  exact ⟨s,u,e⟩

lemma len_sub (len : Fintype.card J ≤ t.I.H) (p : J → Prop) [DecidablePred p] :
    Fintype.card (Subtype p) ≤ t.I.H :=
  (Nat.cast_le.mpr (Fintype.card_subtype_le p)).trans len

include h C in

lemma Series.binary (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    (p : J → Prop) [DecidablePred p] :
    (pi q).award ≤ (pi fun j : Subtype p => q j.val).award +
      (pi fun j : {j // ¬p j} => q j.val).award + t.I.fee (pi q).src.vol / t.I.G := by
  obtain ⟨s,u,x,n,a⟩ := champion_pi C q
  let m j := (q j).lift u
  have small (w : J → Prop) [DecidablePred w] :
      (pi fun j : Subtype w => m j.val).src.vol ≤ t.I.H^2 :=
    h.small_lot (fun j => q j.val) (len_sub len w) (fun j => good j.val)
  have le (w : J → Prop) [DecidablePred w] :
      (pi fun j : Subtype w => m j.val).award ≤ (pi fun j : Subtype w => q j.val).award := by
    rw [← pi_lift (fun j : Subtype w => q j.val)]
    exact award_lift _ C _
  exact a.trans ((add_le_add_left ((pi m).merit_le_score x) _).trans
    (((compatible m p).split C (h.flat q len good u x n) (small _) (small _)).trans
      (add_le_add_left (add_le_add (le _) (le _)) _)))

include h C in
lemma Series.single [Subsingleton J] (good : ∀ j, P (q j)) (j : J) :
    (pi q).award ≤ (q j).award + t.I.fee (pi q).src.vol / t.I.G := by
  obtain ⟨s,u,x,_,a⟩ := champion_pi C q
  let m i := (q i).lift u
  have small : (m j).src.vol ≤ t.I.H^2 := (h.basic _ (good j)).trans (by exact le_self_pow₀ (le_trans (by norm_num) t.H_large) (by decide))
  exact a.trans ((add_le_add_left ((pi m).merit_le_score x) _).trans
    (((spot m j).leaf x C small (spot_noise m j) (spot_inj m j)).trans
      (add_le_add_left ((q j).award_lift C u) _)))

lemma lot_fee [Nonempty J] :
    t.I.fee (pi q).src.vol / t.I.G ≤ ∑ j, t.I.fee (q j).src.vol / t.I.G := by
  rw [pi_vol,← Finset.sum_div]
  unfold Inv.Scale.fee
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (le_mul_of_one_le_left t.I.dust_nn
    (by exact_mod_cast Fintype.card_pos (α := J))) le_rfl

include C in
lemma void [IsEmpty J] (m : ℝ) :
    (pi q).award ≤ ∑ j, ((q j).award + m * (t.I.fee (q j).src.vol / t.I.G)) := by
  apply (award_upper _ C).trans
  rw [pi_vol]
  simp

include C h in
 
lemma Series.depth (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j))
    (d : ℕ) (wide : Fintype.card J ≤ 2^d) :
    (pi q).award ≤ ∑ j, ((q j).award + ((d:ℝ)+1) * (t.I.fee (q j).src.vol / t.I.G)) := by
  classical
  induction d generalizing J with
  | zero =>
    rcases isEmpty_or_nonempty J with e|j
    · exact void C q _
    rw [pow_zero,Fintype.card_le_one_iff_subsingleton] at wide
    have : Unique J := ⟨⟨j.some⟩,fun _ => Subsingleton.elim ..⟩
    have h := h.single C q good default
    rw [pi_vol] at h
    simpa only [Fintype.sum_unique,Nat.cast_zero,zero_add,one_mul] using h
  | succ d ih =>
    rcases isEmpty_or_nonempty J with e|e
    · exact void C q _
    obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (show
      min (2^d) (Fintype.card J) ≤ Finset.univ.card (α := J) by simp)
    obtain ⟨p,np⟩ : ∃ p : J → Prop, Nat.card (Subtype p) = min (2^d) (Fintype.card J) :=
      ⟨(· ∈ s), (Nat.card_eq_fintype_card (α := ↥s)).trans ((Fintype.card_coe s).trans hs)⟩
    have n := (Nat.card_eq_fintype_card (α := Subtype p)).symm.trans np
    have l : Fintype.card (Subtype p) ≤ 2^d := n.trans_le (min_le_left ..)
    have r' : Fintype.card {j // ¬p j} ≤ 2^d := by
      rw [Fintype.card_subtype_compl,n]
      rw [pow_succ] at wide
      omega
    apply (h.binary C q len good p).trans
    apply (add_le_add (add_le_add
      (ih _ (len_sub len p) (fun j => good j.val) l)
      (ih _ (len_sub len (fun j => ¬p j)) (fun j => good j.val) r'))
      (lot_fee q)).trans
    let f (j : J) := (q j).award + ((d:ℝ)+1) * (t.I.fee (q j).src.vol / t.I.G)
    rw [Fintype.sum_subtype_add_sum_subtype p f,← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl (fun j _ => by dsimp [f]; push_cast; ring))

lemma len_depth (len : Fintype.card J ≤ t.I.H) :
    Fintype.card J ≤ 2^(t.I.J^5) := by
  have h : Fintype.card J ≤ t.I.M ^ (t.I.J^4) := by
    unfold Inv.Scale.H at len
    exact_mod_cast len
  apply (h.trans (Nat.pow_le_pow_left t.I.M_le _)).trans
  rw [← pow_mul,pow_succ' t.I.J 4]

include C h in
 
theorem Series.tensor (len : Fintype.card J ≤ t.I.H) (good : ∀ j, P (q j)) (x) :
    (pi q).score x ≤ ∑ j, ((q j).award + t.I.fee (q j).src.vol) := by
  rcases isEmpty_or_nonempty J with e|e
  · apply ((pi q).score_le C x).trans
    rw [pi_vol]
    simpa using x.ht_nn
  have dust : t.I.dust^5 ≤ ∑ _ : J, t.I.dust^5 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact le_mul_of_one_le_left (pow_nonneg t.I.dust_nn _)
      (by exact_mod_cast Fintype.card_pos (α := J))
  apply ((pi q).score_award C (h.small_lot q len good) x).trans
  apply (add_le_add (h.depth C q len good _ (len_depth len)) dust).trans
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  exact t.toDial.ord_depth (q j).src.vol_nonneg
end Receipt
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Bill -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

open scoped BigOperators

structure Bill (t : Theater) (r : Shard) (R : Inv.Roll) where
  src : Shape (t.g r)
  I : Type
  [fintype : Fintype I]
  fog : I → Shape (t.g r)
  pile (j) : Pile t r (fog j)
  dst : R.Ω → Shape (t.g r)
  test (i) : (src.prod (Shape.pi fog)).Hom (dst i)

instance (b : Bill t r R) : Fintype b.I := b.fintype

namespace Bill
variable (b : Bill t r R)

abbrev fogs := Shape.pi b.fog

abbrev leftPort {g : Grid} (a x : Shape g) : a.Hom (a.prod x) := LinearMap.inl ..
abbrev rightPort {g : Grid} (a x : Shape g) : x.Hom (a.prod x) := LinearMap.inr ..

abbrev beam (i) : b.src.Hom (b.dst i) :=
  (b.test i).comp (leftPort _ _)

abbrev fan (i) : b.fogs.Hom (b.dst i) :=
  (b.test i).comp (rightPort _ _)

abbrev spray (i) : b.fogs.Label →+ (b.dst i).Label :=
  along (b.fan i).toAddMonoidHom

abbrev transpose : ((j : b.I) → (b.fog j).Label) ≃+ b.fogs.Label where
  toFun x k j := x j k
  invFun x j k := x k j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

abbrev haze : Deck t.P.flow b.fogs.Label :=
  (Deck.pi fun j => (b.pile j).pile).map b.transpose.toAddMonoidHom

abbrev receipt : Receipt t r R where
  src := b.src
  dst := b.dst
  beam i := (b.beam i).toAddMonoidHom
  mist i := b.haze.map (b.spray i)

lemma test_add (i) (x : b.src.Sig) (y : b.fogs.Sig) :
    b.test i (x,y) = b.beam i x + b.fan i y := by
  change _ = b.test i (x,0) + b.test i (0,y)
  rw [← map_add]
  simp

abbrev eat (i) : b.src.Label × b.fogs.Label →+ (b.dst i).Label where
  toFun z r := b.test i (z.1 r,z.2 r)
  map_zero' := funext (fun _ => map_zero (b.test i))
  map_add' x y := funext fun r => map_add (b.test i) (x.1 r,x.2 r) (y.1 r,y.2 r)

lemma eat_deck (i) (x : b.receipt.Entry) :
    (x.pile.prod b.haze).map (b.eat i) = b.receipt.ray i x := by
  rw [Deck.prod_eq,Deck.add_map,Deck.map_map,Deck.map_map,add_comm]
  rfl

lemma haze_sum :
    b.haze = ∑ j, (b.pile j).pile.map (Receipt.plant b.fog j) := by
  classical
  rw [haze,Deck.pi_eq,Deck.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Deck.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro x
  funext i k
  change (Pi.single j x : (k : b.I) → (b.fog k).Label) k i = _
  obtain rfl|h := eq_or_ne k j
  · rw [Pi.single_eq_same,Receipt.plant_same]
  · rw [Pi.single_eq_of_ne h,Receipt.plant_off _ _ _ _ h]; rfl

lemma mist_sum (i) :
    b.receipt.mist i = ∑ j, (b.pile j).pile.map ((b.spray i).comp (Receipt.plant b.fog j)) := by
  change b.haze.map _ = _
  rw [haze_sum,Deck.sum_map]
  exact Finset.sum_congr rfl fun _ _ => Deck.map_map ..

abbrev stack := company fun j => (b.pile j).packet

abbrev sign (x : b.stack.Ω) : b.fogs.Label :=
  b.transpose (fun j => (b.pile j).packet.signal (x j))

lemma haze_stack :
    b.haze = Deck.mk b.stack 0 b.sign := by
  have h := together_family (fun j => (b.pile j).packet)
  exact congrArg (fun d => d.map b.transpose.toAddMonoidHom) h.symm

lemma haze_entropy :
    b.haze.ent / t.E r = ∑ j, (b.pile j).e := by
  simp only [Pile.e_eq]
  rw [haze,Deck.ent_map_eq _ b.transpose.injective,Deck.ent_pi,Finset.sum_div]

variable (u : Shard.Lift r s)

abbrev lift : Bill t s R where
  src := t.adjust s b.src
  I := b.I
  fog j := t.adjust s (b.fog j)
  pile j := (b.pile j).copy u
  dst i := t.adjust s (b.dst i)
  test := b.test

lemma haze_lift :
    (b.lift u).haze ≤ u.copy b.fogs b.haze ∧ u.copy b.fogs b.haze ≤ (b.lift u).haze := by
  rw [haze_sum,haze_sum,u.copy_fsum]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    unfold Receipt.plant
    rw [u.copy_along (b.fog j)]
    exact Deck.map_mono _ ((b.pile j).copy_pile u).1
  · refine Finset.sum_le_sum fun j _ => ?_
    unfold Receipt.plant
    rw [u.copy_along (b.fog j)]
    exact Deck.map_mono _ ((b.pile j).copy_pile u).2

lemma mist_lift (i) :
    (b.lift u).receipt.mist i ≤ (b.receipt.lift u).mist i ∧
    (b.receipt.lift u).mist i ≤ (b.lift u).receipt.mist i := by
  have e : (b.receipt.lift u).mist i = (u.copy b.fogs b.haze).map ((b.lift u).spray i) :=
    u.copy_along b.fogs (b.dst i) (b.fan i).toAddMonoidHom _
  rw [e]
  exact ⟨Deck.map_mono ((b.lift u).spray i) (b.haze_lift u).1,
    Deck.map_mono ((b.lift u).spray i) (b.haze_lift u).2⟩

lemma award_lift (C : t.Rolling) :
    (b.lift u).receipt.award ≤ (b.receipt.lift u).award :=
  (b.lift u).receipt.award_replace C (fun i => (b.mist_lift u i).2)

lemma near_lift (C : t.Rolling) (x) (h : (b.receipt.lift u).Near x) :
    (b.lift u).receipt.Near x :=
  (b.award_lift u C).trans (h.trans (add_le_add_left
    ((b.receipt.lift u).merit_replace (fun i => (b.mist_lift u i).1) x) _))
end Bill
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Invoice -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

open scoped BigOperators

open OAI.NumberTheory.EllipticRank.Inv

variable {C : Catalog.{0,0} (t.g r)}

abbrev Supplier (t : Theater) (r : Shard) (C : Catalog.{0,0} (t.g r)) :=
  ∀ k, Pile t r (C.shape k)

namespace Supplier
variable (m : Supplier t r C) (d : Coupon C R)

abbrev adapt {g : Grid} (a : Shape g) {x y : Shape g} (e : x.Iso y) :
    (a.prod y).Hom (a.prod x) :=
  ((LinearEquiv.refl _ a.Sig).prodCongr e.symm).toLinearMap

abbrev bill : Bill t r R where
  src := d.src
  I := d.noise.l.I
  fog j := C.shape (d.noise.l.slot j)
  pile j := m (d.noise.l.slot j)
  dst := d.dst
  test i := (d.test i).comp (adapt d.src d.noise.coords)

abbrev invoice := (m.bill d).receipt

abbrev msg (x : (m.bill d).stack.Ω) : d.noise.ctx.Ω :=
  d.noise.ctx.symbols.symm (fun j => (m (d.noise.l.slot j)).packet.signal (x j))

lemma bill_eat (i) (x : d.src.Label) (z : (m.bill d).stack.Ω) :
    (m.bill d).eat i (x, (m.bill d).sign z) =
      fun r => d.test i (x r,m.msg d z r) := rfl

variable {J : Type} [Fintype J]

variable (d : J → Coupon C R)

lemma spray_pi (i) (x : (m.bill (Coupon.pi d)).fogs.Label) (r) (j) :
    ((m.bill (Coupon.pi d)).spray i x r) j =
      (m.bill (d j)).spray i (fun r k => x r ⟨j,k⟩) r := rfl

open Receipt

lemma plant_pi (i) (j) (k : (d j).noise.l.I) :
    ((m.bill (Coupon.pi d)).spray i).comp
      (plant (J := Σ j, (d j).noise.l.I) (m.bill (Coupon.pi d)).fog ⟨j,k⟩) =
    (plant (fun j => (d j).dst i) j).comp
      (((m.bill (d j)).spray i).comp (plant (m.bill (d j)).fog k)) := by
  apply AddMonoidHom.ext
  intro x
  funext r l
  rw [AddMonoidHom.comp_apply,spray_pi,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  obtain rfl|h := eq_or_ne l j
  · rw [plant_same]
    apply congrArg (fun y => (m.bill (d l)).spray i y r)
    funext s u
    obtain rfl|ne := eq_or_ne u k
    · rw [plant_same,plant_same]
    · rw [plant_off,plant_off _ _ _ _ ne]
      intro e; cases e; exact ne rfl
  · rw [plant_off _ _ _ _ h]
    have z : (fun s u => plant (J := Σ j, (d j).noise.l.I) (m.bill (Coupon.pi d)).fog ⟨j,k⟩ x s ⟨l,u⟩) = 0 :=
      funext fun s => funext fun u => plant_off _ _ _ _ (fun e => h (congrArg Sigma.fst e))
    rw [z,map_zero]
    rfl

lemma mist_pi (i) :
    (m.invoice (Coupon.pi d)).mist i = (pi (fun j => m.invoice (d j))).mist i := by
  rw [pi_mist]
  unfold invoice
  rw [Bill.mist_sum]
  let p := m.bill (Coupon.pi d)
  let a (j : Σ j, (d j).noise.l.I) :=
    (p.pile j).pile.map ((p.spray i).comp (plant (J := Σ j, (d j).noise.l.I) p.fog j))
  change ∑ j, a j = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Bill.mist_sum,Deck.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [a,p]
  rw [plant_pi,Deck.map_map]

lemma invoice_pi :
    m.invoice (Coupon.pi d) = pi (fun j => m.invoice (d j)) := by
  have h := funext (m.mist_pi d)
  unfold invoice pi Bill.receipt
  congr 1
end Supplier
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Pad -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}

open scoped BigOperators

open OAI.NumberTheory.EllipticRank.Inv

namespace Supplier
variable {C : Catalog.{0,0} (t.g r)}
variable (m : Supplier t r C) (R : Roll)
variable (a : Shape (t.g r))

abbrev padded := m.invoice (Coupon.pad _ R a)

lemma pad_beam (i) :
    (m.padded R a).beam i =
      if R.bit i then AddMonoidHom.id _ else 0 := by
  apply AddMonoidHom.ext
  intro x
  change (Coupon.pad _ R a).test i (x,_) = _
  simp only [Coupon.pad]
  split <;> rfl

lemma pad_mist (i) : (m.padded R a).mist i = 0 := by
  unfold padded invoice
  rw [Bill.mist_sum]
  exact Fintype.sum_empty (ι := Empty) _

lemma pad_toll (u : Shard.Lift r s) (x) :
    2 * ((m.padded R a).lift u).toll x = x.e := by
  let q := (m.padded R a).lift u
  let f (b : Bool) := if b then x.e else 0
  have h (i) : q.ask i x = f (R.bit i) := by
    have e : q.mist i = 0 := by
      change u.copy _ ((m.padded R a).mist i) = 0
      rw [pad_mist]
      exact map_zero (u.copier _)
    unfold Receipt.ask Receipt.ray Receipt.rays
    rw [e,zero_add]
    change (x.pile.map (along ((m.padded R a).beam i))).ent / _ = _
    rw [pad_beam]
    unfold f
    split
    · change (x.pile.map (.id _)).ent / _ = _
      rw [Deck.map_id,Pile.e_eq]
    · change (x.pile.map 0).ent / _ = _
      rw [Deck.map_bot,Deck.ent_zero,zero_div]
  change 2 * (𝔼 i, q.ask i x) = _
  rw [Finset.expect_congr rfl (fun i _ => h i),R.fair]
  simp [f]

lemma pad_award : (m.padded R a).award ≤ 0 := by
  apply Receipt.award_bound
  intro s u x
  apply (Receipt.merit_le_score ..).trans
  rw [Receipt.score,← pad_toll]
  linarith only [x.ht_nn]
end Supplier
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Ord.Pool -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Stage
variable (t : Stage) (r : Shard)

lemma vol_s : (t.S r).vol ≤ (t.I.G : ℝ)^2 := by
  rw [vol]
  rw [sq]
  exact mul_le_mul t.ratio_le t.width_le (zero_le_one.trans t.width_ge) (by positivity)

lemma vol_pair_eq : (t.Pair r).vol = 2*(t.S r).vol := by
  rw [two_mul]
  exact Gems.Shape.vol_prod ..

lemma vol_pair : (t.Pair r).vol ≤ (t.I.G : ℝ)^3 := by
  rw [vol_pair_eq]
  rw [pow_succ]
  exact (mul_le_mul t.I.G_two (t.vol_s r) (t.S r).vol_nonneg (by positivity)).trans_eq (mul_comm ..)
end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Start -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {a : Shape (t.g r)}

namespace Theater.Item
variable (A : t.Item)

structure Starts (x : Pile t r (t.Pair r)) : Prop where
  cost : x.ht ≤ A.h + (t.N : ℝ)⁻¹ / 4
  rate : A.e ≤ x.e + (t.N : ℝ)⁻¹ / 4
  tag (i l) : Costume t.frame (t.site i.2 (t.stock.color l)) A.sku
     ((t.N : ℝ)^10 / 4) (t.s^5 / 4) x.packet.desk.2
    (t.lineLift r i l ∘ x.packet.signal)

def Initial : Prop := ∃ (r : Shard) (x : Pile t r (t.Pair r)), A.Starts x
end Theater.Item
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Room -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open ANG Real

namespace Stage
variable (t : Stage)

def room (b : ℝ) (i : t.Row) := (t.N : ℝ)^10/4 + i.val*(t.N:ℝ)^8 + b

def tagTrim (i : t.Row) := t.s^5/4 + i.val*t.s^6

lemma room_start (i) : (t.N : ℝ)^10/4 ≤ t.room 0 i := by
  simp [room]; positivity

lemma room_end {b} (h : b ≤ 1) (i) : t.room b i ≤ (t.N : ℝ)^10 := by
  have h1 : (1:ℝ) ≤ (t.N:ℝ)^10/4 := by (exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr ((le_trans (by norm_num) t.N_large).trans
      (le_self_pow₀ (le_trans (by norm_num) t.N_large) (by decide))))
  have h2 : (i.val:ℝ)*(t.N:ℝ)^8 ≤ (t.N:ℝ)^10/4 := by
    have hi : (i.val:ℝ) ≤ 2*(t.N:ℝ) := by exact_mod_cast i.isLt.le
    have hN := t.N_large
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (t.N:ℝ)^8),
      mul_le_mul_of_nonneg_right (show 8 ≤ (t.N:ℝ) by linarith only [hN])
        (by positivity : 0 ≤ (t.N:ℝ)^9)]
  unfold room
  linarith only [h,h1,h2]

lemma tagTrim_start (i) : t.s^5/4 ≤ t.tagTrim i := by
  simp [tagTrim]; positivity

lemma tagTrim_end (i) : t.tagTrim i ≤ t.s^5 := by
  unfold tagTrim
  have hi : (i.val:ℝ) ≤ 2*(t.N:ℝ) := by exact_mod_cast i.isLt.le
  have hs := t.s_pos
  have hx : 4*(t.N:ℝ)*t.s ≤ 1 := (le_div_iff₀ hs).mp (by
    rw [one_div]
    apply le_trans _ t.H_s
    apply le_trans _ (le_self_pow₀ (le_trans (by norm_num) t.H_large) (by decide))
    apply le_trans _ (t.N_n.trans t.n_H)
    apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) t.N_large) (by decide : 2 ≤ (10000:ℕ)))
    nlinarith only [t.N_large])
  linarith only [mul_le_mul_of_nonneg_right hi (pow_pos hs 6).le,
    mul_le_mul_of_nonneg_right hx (pow_pos hs 5).le,pow_pos hs 5]

lemma tagTrim_skip {i j : t.Row} (h : i.val < j.val) : t.tagTrim i + t.s^6 ≤ t.tagTrim j := by
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  unfold tagTrim
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ t.s^6 by positivity)]

lemma room_step (b) (i) : t.room (b+t.eps^16) i = t.room b i + t.eps^16 := by
  unfold room; ring

lemma room_skip (b z) {i j : t.Row} (h : i.val < j.val) :
    exp (z + t.room b j) + exp (z + t.room b i + (t.N:ℝ)^6) ≤
      exp (z + t.room (b+t.eps^16) j) := by
  rw [room_step,← add_assoc, Real.exp_add (y := t.eps^16)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  rw [add_comm (t.eps^16),mul_add,mul_one]
  apply add_le_add le_rfl
  rw [← Real.exp_log (pow_pos t.eps_pos 16),← exp_add, exp_le_exp]
  have l : log (t.eps^16)⁻¹ ≤ (t.N:ℝ)^8 - (t.N:ℝ)^6 := by
    have h1 : (t.N:ℝ)^6 ≤ (t.N:ℝ)^8/2 := by
      linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ (t.N:ℝ)^2 by nlinarith only [t.N_large]) (by positivity : 0 ≤ (t.N:ℝ)^6)]
    have h2 : log (t.eps^16)⁻¹ ≤ (t.N:ℝ)^8/2 := by
      rw [← inv_pow, log_pow]
      have a : log t.eps⁻¹ ≤ t.N := by
        rcases le_total (log t.eps⁻¹) 1 with h|h
        · exact h.trans (le_trans (by norm_num) t.N_large)
        · exact (le_self_pow₀ h (by decide : (10000:ℕ) ≠ 0)).trans t.eps_N
      rw [Real.log_inv] at a
      norm_num
      linarith only [a, mul_le_mul_of_nonneg_right (show 32 ≤ (t.N:ℝ)^7 from
        (le_trans (by norm_num) t.N_large).trans (le_self_pow₀
          (le_trans (by norm_num) t.N_large) (by decide))) (Nat.cast_nonneg (α := ℝ) t.N)]
    linarith only [h1,h2]
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  rw [Real.log_inv] at l
  unfold room
  linarith only [l,mul_le_mul_of_nonneg_right h (show 0 ≤ (t.N:ℝ)^8 by positivity)]

end Stage

namespace Theater.Item
variable {t : Theater} (A : t.Item)

set_option maxRecDepth 8192 in
lemma unpack {z : ℤ} (a) (h : |(z : ℝ)| ≤ exp (A.sku.width a + (t.N:ℝ)^10)) :
    (z : t.R).valMinAbs = z := by
  have l : Real.log 2 + (t.N:ℝ)^10 < (t.n:ℝ)*(t.N:ℝ)⁻¹^100 := by
    have h1 : log 2 ≤ (t.N:ℝ)^10 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num; exact one_le_pow₀ (le_trans (by norm_num) t.N_large))
    have h2 : 2*(t.N:ℝ)^10 < (t.n:ℝ)*(t.N:ℝ)⁻¹^100 := by
      have pn := zero_lt_one.trans_le (le_trans (by norm_num) t.N_large)
      rw [inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos pn _)]
      rw [mul_assoc,← pow_add]
      have hN := t.N_large
      have a : (1:ℝ) ≤ t.N := le_trans (by norm_num) hN
      have b : (2:ℝ) < t.N := lt_of_lt_of_le (by norm_num) hN
      have c := mul_lt_mul_of_pos_right b (pow_pos pn (10+100))
      rw [← pow_succ'] at c
      have d := pow_le_pow_right₀ a (by decide : (10+100)+1 ≤ (10000:ℕ))
      exact c.trans_le (d.trans t.N_n)
    rw [two_mul] at h2
    exact lt_of_le_of_lt (add_le_add_left h1 _) h2
  have w : A.sku.width a + (t.N:ℝ)^10 + Real.log 2 < t.k * Real.log 2 := by
    have e := A.width a
    rw [mul_sub,Dial.width,mul_div_cancel₀ _ t.n_pos.ne'] at e
    rw [add_assoc,add_comm ((t.N:ℝ)^10)]
    exact lt_of_lt_of_le (add_lt_add_right l _) (le_sub_iff_add_le.mp e)
  have e := exp_lt_exp.mpr w
  rw [exp_nat_mul,exp_add (y := Real.log 2), Real.exp_log (by norm_num)] at e
  have v := (mul_le_mul_of_nonneg_right h (by norm_num)).trans_lt e
  have v' : |z| * 2 < ((2^t.k:ℕ):ℤ) := by exact_mod_cast v
  rw [← abs_of_pos (show (0:ℤ) < 2 by decide)] at v'
  rw [← abs_mul] at v'
  exact (ZMod.valMinAbs_spec ..).mpr ⟨rfl,(abs_lt.mp v').1,(abs_lt.mp v').2.le⟩
end Theater.Item
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Competition -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems

namespace Theater.Item
variable {t : Theater} (A : t.Item) (r : Shard)

structure Entry where
  x : Pile t r (t.Pair r)
  b : ℝ
  nn : 0 ≤ b
  le : b ≤ 1
  tag (i l) : Costume t.frame (t.site i.2 (t.stock.color l)) A.sku
     (t.room b i.2) (t.tagTrim i.2) x.packet.desk.2
    (t.lineLift r i l ∘ x.packet.signal)

namespace Entry
variable {A r} (p : A.Entry r)

lemma tuned : t.Tuned r A p.x.packet :=
  ⟨p.x.tone, fun i l => ((p.tag i l).mono (t.room_end p.le _) (t.tagTrim_end _)).fit⟩

abbrev launch {x} (h : A.Starts (r := r) x) : A.Entry r where
  x := x
  b := 0
  nn := le_rfl
  le := zero_le_one
  tag i l := (h.tag i l).mono (t.room_start _) (t.tagTrim_start _)

abbrev copy [WAPI] {s} (C : t.Rolling) (u : Shard.Lift r s) : A.Entry s where
  x := p.x.copy u
  b := p.b
  nn := p.nn
  le := p.le
  tag i l := by
    let j := u.rep t.toStage i
    have c := together_carry (fun _ : u.I => p.x.packet) C.traffic j.1
    exact (p.tag j.2 l).carry _ c

def loss :=
  max 0 (p.x.ht - A.h) + max 0 (A.e - p.x.e) + p.b + t.eps*max 0 (t.N - p.x.e)

lemma pays :
    0 ≤ p.loss ∧ p.b ≤ p.loss ∧ p.x.ht - A.h ≤ p.loss ∧ A.e - p.x.e ≤ p.loss := by
  have h := mul_nonneg t.eps_pos.le (le_max_left 0 (t.N - p.x.e))
  have h' := p.nn
  unfold loss
  have a := le_max_left 0 (p.x.ht - A.h)
  have b := le_max_left 0 (A.e - p.x.e)
  have c := le_max_right 0 (p.x.ht - A.h)
  have d := le_max_right 0 (A.e - p.x.e)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def Top : Prop := ∀ {s} (q : A.Entry s), p.loss ≤ q.loss + t.eps^16

lemma copy_top [WAPI] (h : p.Top) (C : t.Rolling) {s} (u : Shard.Lift r s) :
    (p.copy C u).Top := by
  intro _ q
  apply le_trans _ (h q)
  unfold loss copy
  dsimp
  rw [p.x.copy_e]
  gcongr
  exact p.x.copy_ht u

lemma bound (h : p.Top) (_C : t.Rolling) (hA : A.Initial) :
    p.loss ≤ (t.N : ℝ)⁻¹ := by
  obtain ⟨s,x,m⟩ := hA
  apply (h (launch m)).trans
  have z : (0:ℝ) ≤ (t.N : ℝ)⁻¹ / 4 := by positivity
  have l := max_le z (sub_le_iff_le_add'.mpr m.cost)
  have k := max_le z (sub_le_iff_le_add'.mpr m.rate)
  have a : t.eps*max 0 (t.N - x.e) ≤ (t.N : ℝ)⁻¹ / 4 := by
    have h : max 0 (t.N - x.e) ≤ (t.N:ℝ) := max_le (by positivity) (sub_le_self _ x.e_nn)
    exact (mul_le_mul_of_nonneg_left h t.eps_pos.le).trans t.ord_eps_N
  have b : t.eps^16 ≤ (t.N : ℝ)⁻¹ / 4 := by exact t.ord_eps_16
  unfold loss launch
  dsimp
  linarith only [l,k,a,b]

lemma step (h : p.Top) (C : t.Rolling) (hA : A.Initial) : p.b + t.eps^16 ≤ 1 := by
  apply (add_le_add_left (p.pays.2.1.trans (p.bound h C hA)) _).trans
  have hn := inv_anti₀ (show (0:ℝ)<1000000 by norm_num) t.N_large
  linarith only [t.ord_eps_16,hn]

end Entry

lemma winner (hA : A.Initial) : ∃ (r : Shard) (p : A.Entry r), p.Top := by
  let S := {z : ℝ | ∃ (r : Shard) (p : A.Entry r), p.loss = z}
  have l : BddBelow S := by
    exact ⟨0, by rintro _ ⟨_,p,rfl⟩; exact p.pays.1⟩
  obtain ⟨r,x,m⟩ := hA
  have e : S.Nonempty := ⟨_,r,Entry.launch m,rfl⟩
  obtain ⟨_,⟨s,p,rfl⟩,h⟩ :=
    exists_lt_of_csInf_lt e (lt_add_of_pos_right (sInf S) (pow_pos t.eps_pos 16))
  exact ⟨s,p,fun q => h.le.trans (add_le_add_left (csInf_le l ⟨_,q,rfl⟩) _)⟩

lemma Entry.protect {A : t.Item} {r s} (p : A.Entry r)
    (h : p.Top) (C : t.Rolling)
    (q : A.Entry s) (cheaper : q.x.ht ≤ p.x.ht)
    (step : q.b ≤ p.b + t.eps^16) :
    q.x.e ≤ p.x.e + t.eps^8 := by
  by_contra! n
  have v : p.x.e ≤ q.x.e := (le_add_of_nonneg_right (by positivity)).trans n.le
  have cap : q.x.e ≤ t.N := (C.cap q.x).trans ((t.vol_pair s).trans (by exact (pow_le_pow_right₀ t.I.G_one (by decide : 3 ≤ (10000:ℕ))).trans t.G_N))
  have i := h q
  unfold Entry.loss at i
  rw [max_eq_right (sub_nonneg.mpr (v.trans cap)),max_eq_right (sub_nonneg.mpr cap)] at i
  have a := max_le_max (le_refl (0:ℝ)) (sub_le_sub cheaper (le_refl A.h))
  have b := max_le_max (le_refl (0:ℝ)) (sub_le_sub (le_refl A.e) v)
  have c : 2*t.eps^16 ≤ t.eps*t.eps^8 := by
    have he := t.ord_eps_one
    have hs := t.eps_pos
    have h := pow_le_of_le_one hs.le (he.trans (by norm_num)) (by decide : (7:ℕ) ≠ 0)
    linarith only [mul_le_mul_of_nonneg_right (h.trans (show t.eps ≤ 1/2 from he)) (pow_pos hs 9).le]
  linarith only [mul_lt_mul_of_pos_left n t.eps_pos,i,a,b,c,step]
end Theater.Item
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Batch -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

open scoped BigOperators

open OAI.NumberTheory.EllipticRank.Inv Spectrum

namespace Pile

inductive Origin {t : Theater} {r : Shard} :
    {a : Shape (t.g r)} → Pile t r a → Prop
  | full {a} (x : Pile t r a) (h : x.e = a.vol) : Origin x
  | tag {A : t.Item} (p : A.Entry r) (hA : A.Initial) (h : p.Top) : Origin p.x

lemma Origin.copy [WAPI] {a : Shape (t.g r)} {x : Pile t r a}
    (h : x.Origin) (C : t.Rolling) (u : Shard.Lift r s) : (x.copy u).Origin := by
  cases h with
  | full x h => exact .full _ ((x.copy_e u).trans h)
  | tag p hA h => exact .tag (p.copy C u) hA (p.copy_top h C u)

end Pile

structure Bill.Scope (b : Bill t r R) (size : ℝ) : Prop where
  src : b.src.vol ≤ size
  len : Fintype.card b.I ≤ size
  dst (i) : (b.dst i).vol ≤ size
  fog (j) : (b.fog j).vol ≤ t.I.M
  origin (j) : (b.pile j).Origin

lemma Bill.Scope.lift [WAPI] {b : Bill t r R} {size} (h : b.Scope size)
    (C : t.Rolling) (u : Shard.Lift r s) : (b.lift u).Scope size :=
  ⟨h.src,h.len,h.dst,h.fog,fun j => (h.origin j).copy C u⟩

lemma Bill.Scope.mono {b : Bill t r R} {x y} (h : b.Scope x) (e : x ≤ y) :
    b.Scope y :=
  ⟨h.src.trans e,h.len.trans e,fun i => (h.dst i).trans e,h.fog,h.origin⟩

def Theater.Social (t : Theater) : Prop :=
  ∀ {r : Shard} {R : Roll} (b : Bill t r R), b.Scope (t.I.H^2) →
    ∀ x, b.receipt.Near x → x.Flat

namespace Supplier

variable {D : Catalog.{0,0} (t.g r)} (m : Supplier t r D)

lemma scope_many {J : Type} [Fintype J] (d : J → Coupon D R)
    (len : Fintype.card J ≤ t.I.H)
    (h : ∀ j, (m.bill (d j)).Scope t.I.M) :
    (m.bill (Coupon.pi d)).Scope (t.I.H^2) := by
  have M : Fintype.card J * (t.I.M:ℝ) ≤ t.I.H^2 := by (rw [sq]; exact mul_le_mul len t.ord_M_H (Nat.cast_nonneg _) t.I.H_pos.le)
  have sum (f : J → ℝ) (hf : ∀ j, f j ≤ t.I.M) : ∑ j, f j ≤ t.I.H^2 := by
    apply (Finset.sum_le_sum (fun j _ => hf j)).trans
    simpa using M
  refine ⟨?_, ?_, fun i => ?_, fun j => (h j.1).fog j.2, fun j => (h j.1).origin j.2⟩
  · change (Shape.pi (fun j => (m.bill (d j)).src)).vol ≤ _
    rw [Shape.vol_pi,finsum_eq_sum_of_fintype]
    exact sum _ (fun j => (h j).src)
  · change (Fintype.card (Σ j, (m.bill (d j)).I) : ℝ) ≤ _
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact sum _ (fun j => (h j).len)
  · change (Shape.pi (fun j => (m.bill (d j)).dst i)).vol ≤ _
    rw [Shape.vol_pi,finsum_eq_sum_of_fintype]
    exact sum _ (fun j => (h j).dst i)

def serves (q : Receipt t r R) : Prop :=
  ∃ d, (m.bill d).Scope t.I.M ∧ q = m.invoice d

variable [WAPI] (C : t.Rolling) (h : t.Social)
include C h

def Secure (q : Receipt t r R) : Prop := ∀ x, q.Near x → x.Flat

lemma secure (b : Bill t r R) (w : b.Scope (t.I.H^2)) (u : Shard.Lift r s) :
    Secure (b.receipt.lift u) := by
  intro x n
  have e := b.near_lift u C x n
  exact h _ (w.lift C u) _ e

omit C h [WAPI] in
private lemma sizeH (t : Theater) : (t.I.M : ℝ) ≤ t.I.H := by exact t.ord_M_H

lemma series : Receipt.Series (m.serves (R := R)) where
  basic _ := by
    rintro ⟨d,v,rfl⟩
    exact v.src.trans (sizeH t)
  flat q len good _ u := by
    choose d v e using good
    change Secure (Receipt.pi (fun j => (q j).lift u))
    have l : Receipt.pi q = (m.bill (Coupon.pi d)).receipt :=
      (congrArg Receipt.pi (funext e)).trans (m.invoice_pi d).symm
    rewrite [← Receipt.pi_lift q u, l]
    exact secure C h _ (m.scope_many d len v) u

def honors (d : Coupon D R) : Prop :=
  (m.bill d).Scope t.I.M ∧ (m.invoice d).award ≤ d.S

lemma ledger {J : Type} [Fintype J] (d : J → Coupon D R)
    (len : Fintype.card J ≤ t.I.H) (good : ∀ j, m.honors (d j)) :
    ∀ x, (m.invoice (Coupon.pi d)).score x ≤
      (Coupon.pi d).S + ∑ j, t.I.fee (d j).src.vol := by
  rw [invoice_pi]
  intro x
  apply ((m.series C h).tensor C _ len (fun j => ⟨d j,(good j).1,rfl⟩) x).trans
  rw [Finset.sum_add_distrib]
  exact add_le_add_left (Finset.sum_le_sum (fun j _ => (good j).2)) _

end Supplier

namespace Bill.Scope
variable {b : Bill t r R} (H : b.Scope t.I.M) (C : t.Rolling)
include H C

private lemma nil_toll : b.receipt.toll (Pile.nil ..) ≤ (t.I.M:ℝ)^2 := by
  unfold Receipt.toll
  have h : b.haze.ent / t.E r ≤ (t.I.M:ℝ)^2 := by
    rw [haze_entropy]
    apply (Finset.sum_le_sum (fun j _ => (C.cap _).trans (H.fog j))).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right H.len (by positivity)
  calc
    _ ≤ 𝔼 _ : R.Ω, b.haze.ent / t.E r := by
      refine Finset.expect_le_expect fun i _ => ?_
      rw [Receipt.ask,Receipt.ray,Pile.nil_pile,Deck.zero_map,add_zero]
      exact div_le_div_of_nonneg_right (Deck.ent_map_le b.haze (b.spray i)) (t.E_pos r).le
    _ ≤ _ := by simpa using h

lemma price_bound : |b.receipt.award| ≤ (t.I.M:ℝ)^3 := by
  have lo := b.receipt.score_award C (H.src.trans (by exact t.ord_M_H.trans (le_self_pow₀ (le_trans (by norm_num) t.H_large) (by decide)))) (Pile.nil ..)
  rw [Receipt.score,Pile.nil_ht,Pile.nil_e] at lo
  apply abs_le.mpr
  constructor
  · have w : 2*t.I.L * b.receipt.toll (Pile.nil ..) + t.I.dust^5 ≤ (t.I.M:ℝ)^3 := by
      have ht := mul_le_mul t.ord_L_small (H.nil_toll C)
        (b.receipt.toll_nn (Pile.nil ..)) (by positivity : (0:ℝ) ≤ (t.I.M:ℝ)/4)
      have hd := pow_le_one₀ t.I.dust_nn t.I.dust_le_one (n := 5)
      linarith only [ht,hd,t.I.M_pow_one 2,t.I.mul_small_pow (by decide : 2 < 3) (by norm_num : (3:ℝ) ≤ 1000000)]
    linarith only [w,lo]
  · apply (b.receipt.award_upper C).trans
    change t.I.L * b.src.vol ≤ _
    apply (mul_le_mul t.I.L_M H.src b.src.vol_nonneg t.I.M_real.le).trans
    rw [← sq]
    exact t.I.small_pow (by decide)

lemma winner_cost (x) (h : b.receipt.Near x) : x.ht ≤ (t.I.M:ℝ)^4 := by
  have l := h.trans (add_le_add_left ((b.receipt.merit_le_score x).trans
    (b.receipt.score_le C x)) _)
  have z : t.I.L * b.receipt.src.vol + t.I.dust^64 + (t.I.M:ℝ)^3 ≤ (t.I.M:ℝ)^4 := by
    change t.I.L * b.src.vol + _ + _ ≤ _
    have hv := mul_le_mul t.I.L_M H.src b.src.vol_nonneg t.I.M_real.le
    have hd := pow_le_one₀ t.I.dust_nn t.I.dust_le_one (n := 64)
    linarith only [hv,hd,t.I.M_pow_one 3,t.I.small_pow (by decide : 2 ≤ 3),
      t.I.mul_small_pow (by decide : 3 < 4) (by norm_num : (3:ℝ) ≤ 1000000)]
  linarith only [l,z,(abs_le.mp (H.price_bound C)).1]
end Bill.Scope
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Play -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems OAI.NumberTheory.EllipticRank.Inv

namespace Script
variable {t : Script} {r s : Shard}

structure Mist (t : Script) (r : Shard) where
  all : Pile t.toTheater r (t.Pair r)
  rate : all.e = (t.Pair r).vol
  cost : all.ht = 0
  set (u) : (t.item u).Entry r
  home (u) : (t.item u).Initial
  best (u) : (set u).Top

namespace Mist
variable (m : Mist t r)

abbrev supply : Option t.U → Pile t.toTheater r (t.Pair r)
  | none => m.all
  | some u => (m.set u).x

lemma origin (u) : (m.supply u).Origin := by
  cases u with
  | none => exact .full _ m.rate
  | some u => exact .tag (m.set u) (m.home u) (m.best u)

abbrev bill (j : t.J) : Bill t.toTheater r t.roll where
  src := t.source r j
  dst i := t.adjust r ((t.demand j).dst i)
  I := (t.demand j).noise.I
  fog _ := t.Pair r
  pile i := m.supply ((t.demand j).noise.slot i)
  test := (t.request r j 0).test

lemma scope (j) : (m.bill j).Scope t.I.M where
  src := (t.demand j).src_le
  dst := (t.demand j).dst_le
  len := Nat.cast_le.mpr (t.demand j).noise_le
  fog _ := (t.vol_pair r).trans (by exact (pow_le_pow_right₀ t.I.G_one (by decide : 3 ≤ (64:ℕ))).trans t.I.G_le)
  origin _ := m.origin _

variable [WAPI]

abbrev copy (C : t.Rolling) (v : Shard.Lift r s) : Mist t s where
  all := m.all.copy v
  rate := (Pile.copy_e ..).trans m.rate
  cost := le_antisymm ((Pile.copy_ht ..).trans m.cost.le) (Pile.ht_nn _)
  set u := (m.set u).copy C v
  home := m.home
  best u := (m.set u).copy_top (m.best u) C v

lemma copy_supply (C : t.Rolling) (v : Shard.Lift r s) (u) :
    (m.copy C v).supply u = (m.supply u).copy v := by cases u <;> rfl

lemma copy_bill (C : t.Rolling) (v : Shard.Lift r s) (j) :
    (m.copy C v).bill j = (m.bill j).lift v := by
  unfold bill Bill.lift
  dsimp
  congr 1
  exact funext fun i => m.copy_supply C v _

lemma fill (C : t.Rolling) (init : ∀ u, (t.item u).Initial)
    (all : ∀ r, ∃ x : Pile t.toTheater r (t.Pair r), x.e = (t.Pair r).vol ∧ x.ht = 0) :
    ∃ r, Nonempty (Mist t r) := by
  choose r p h using fun u => (t.item u).winner (init u)
  obtain ⟨s,v⟩ := Shard.common r
  obtain ⟨x,e,z⟩ := all s
  exact ⟨s,⟨x,e,z,
    fun u => (p u).copy C (v u).some,
    init, fun u => (p u).copy_top (h u) C (v u).some⟩⟩

end Mist

structure Play (t : Script) (r : Shard) where
  m : Mist t r
  win (j) : (m.bill j).receipt.Entry
  near (j) : (m.bill j).receipt.Near (win j)

set_option maxRecDepth 4096 in
lemma Mist.play [WAPI] (m : Mist t r) (C : t.Rolling) :
    ∃ s, Nonempty (Play t s) := by
  obtain ⟨s,v,h⟩ := Receipt.play_all (fun j => (m.bill j).receipt) (t.I.dust^64) (by exact pow_pos (show 0 < t.I.dust from inv_pos.mpr t.I.H_pos) _)
  have k (j) : ∃ x, ((m.copy C v).bill j).receipt.Near x := by
    rw [m.copy_bill]
    obtain ⟨x,n⟩ := h j
    exact ⟨x,(m.bill j).near_lift v C x
      (((m.bill j).receipt.award_lift C v).trans n)⟩
  choose x n using k
  exact ⟨s,⟨m.copy C v,x,n⟩⟩
end Script
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.FSum -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace FSum

variable {I J M : Type*} [Finite I] [Finite J]

lemma le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : ∑ᶠ i, f i ≤ ∑ᶠ i, g i := by
  cases nonempty_fintype I
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => h i

lemma const (c : ℝ) : ∑ᶠ _ : I, c = Nat.card I * c := by
  cases nonempty_fintype I
  simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]

omit [Finite I] in
lemma div (f : I → ℝ) (c : ℝ) : ∑ᶠ i, f i / c = (∑ᶠ i, f i)/c := by
  simp only [div_eq_mul_inv, finsum_mul]

lemma upper {f : I → ℝ} (c) (h : ∀ i, f i ≤ c) : ∑ᶠ i, f i ≤ Nat.card I * c := by
  rw [← const]
  exact le h

lemma lower {f : I → ℝ} (c) (h : ∀ i, c ≤ f i) : Nat.card I * c ≤ ∑ᶠ i, f i := by
  rw [← const]
  exact le h

variable [AddCommMonoid M]

lemma equiv (e : I ≃ J) {f : I → M} {g : J → M} (h : ∀ i, f i = g (e i)) :
    ∑ᶠ i, f i = ∑ᶠ j, g j := by
  cases nonempty_fintype I; cases nonempty_fintype J
  simp only [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e f g h

lemma prod (f : I × J → M) :
    ∑ᶠ p, f p = ∑ᶠ i, ∑ᶠ j, f (i,j) := by
  cases nonempty_fintype I; cases nonempty_fintype J
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]

lemma comm (f : I → J → M) :
    ∑ᶠ i, ∑ᶠ j, f i j = ∑ᶠ j, ∑ᶠ i, f i j := by
  cases nonempty_fintype I; cases nonempty_fintype J
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
end FSum
end OAI.NumberTheory.EllipticRank.Gate
end
end
