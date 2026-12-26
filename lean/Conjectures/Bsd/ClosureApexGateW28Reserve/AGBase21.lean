import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase19
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase20
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase14
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase13
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_DeskTheory_Grading -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)


namespace Kit

variable {k : Kit C} (c d : Ctx k.flow)


variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

section Bridge
variable (k : Kit C)

lemma desk_ht (hx : x.Ready) :
    (k.desk hx).ht = hx.ht :=
  ht_eq _

lemma desk_liquid (hx : x.Ready) (t : Ticket K α) :
    (k.desk hx).liquid t = hx.liquid (fun w => manifest S K (t w)) := rfl

lemma desk_H (hx : x.Ready) (f : α → β) :
    (k.desk hx).H f = x.H f :=
  H_eq _ _

lemma desk_e (hx : x.Ready) :
    (k.desk hx).e = x.e :=
  k.desk_H hx id

lemma desk_cold (hx : x.Ready) (t : Exact α) :
    (k.desk hx).ctx.Q none 0 t = x.price .cold (manifest S K t) :=
  Q_single_cold (k.desk hx) t

lemma desk_joint (hx : x.Ready) (z : Ctx k.flow) (f : α × z.Ω → β) :
    ((k.desk hx).ctx.prod z).ent f = (x.prod (rig z 0)).H f := by
  rw [ent_prod]
  exact ((single_iso (k.desk hx)).prod (.refl _)).H (hx.roll.prod (rig_ready z).roll) f

lemma desk_rebate (hx : x.Ready) (f : α → β) (a : Request k.flow) :
    a.rebate (k.desk hx).ctx f =
      ∑ v ∈ a.places, wt K *
        (a.depth v * x.H f - x.up (.fin v) (send (a.depth v) f)) := by
  unfold Request.rebate
  have e : (k.desk hx).ctx.ent f = x.H f := k.desk_H hx f
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [e,Q_single_exact (k.desk hx) _ _ f]

lemma dom_of_extension [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β}
    (hx : x.Ready) (hy : y.Ready) {f : α → β} (e : x.Extension y f) :
    (k.desk hy).Dom id (k.desk hx) f := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact e.onto a
  · intro z A g
    rw [desk_joint, desk_joint]
    exact e.dom (rig_ready z) (fun a => g a.1 a.2)

lemma fresh_desk [Finite α] [Nonempty α] :
    ∃ d : Desk k.setup α, d.e = Real.log (Nat.card α) ∧ d.ht = 0 :=
  ⟨k.desk Reel.fresh_ready,
    (k.desk_e _).trans Reel.fresh_e, (k.desk_ht _).trans Reel.fresh_ht⟩

end Bridge

lemma ticket_mono (d : Desk k.setup α) {t u : Ticket K α}
    (h : ∀ w, t w ≤ u w + Test.exact 0 id) : d.liquid t ≤ d.liquid u := by
  rw [liquid_eq,liquid_eq]
  apply Reel.Ready.liquid_mono
  intro w
  have r := (st d).ready.run
  have g := (simpleLab C (.arch w)).pay_mono r (h w)
  rw [Lab.pay_plain _ r (plain_tape _), Lab.pay_plain _ r (plain_tape _),
    Reel.up, Reel.up, map_add,manifest_exact,add_comm _ (send 0 id),
    (st d).ready.send_zero _ (good_manifest _ _ _)] at g
  exact (sub_le_sub_iff_right _).mp g

lemma rig_all (r : ℝ) : (rig c 0).placeAt r = rig c (fun _ => r) := by
  apply Reel.ext
  · funext t
    simp only [Reel.placeAt_shot, rig_shot, Pi.zero_apply, Shot.shift_zero,
      map_sum, Shot.pull_shift]
  · funext a
    apply c.symbols.injective
    rw [Reel.placeAt_port, rig_port, rig_port]

/-- Desk formed by merge. -/
abbrev jointDesk := k.desk (rig_ready c)

lemma joint_Q (v) (r : ℝ) (s : d.I → ℝ) (t) :
    ((jointDesk c).ctx.prod d).Q v (Sum.elim (fun _ => r) s) t =
      (c.prod d).Q v (Sum.elim (fun _ => r) s) t := by
  have i := single_iso_start (jointDesk c) (fun _ => r)
  have eq : (st (jointDesk c)).reel = rig c 0 := rfl
  rw [eq,rig_all] at i
  rw [Q_prod,Q_prod]
  exact Lab.pay_iso_same _ (i.prod (.refl _)) ((rig_run c _).prod (rig_run d _)) t

lemma joint_liquid (t : ∀ i, Ticket K (c.desk i).1) :
    (jointDesk c).liquid (fun w => ∑ i, (t i w).pull (c.sym i)) ≤
      ∑ i, (c.desk i).2.liquid (t i) := by
  rw [jointDesk,desk_liquid]
  have h := Reel.Ready.liquid_pi (fun i => (item c i).ready)
    (fun i w => good_manifest S K (t i w))
  have g := (rig_ready c).liquid_iso
    (Reel.Ready.pi (fun i => (item c i).ready)) (rig_zero_iso c)
    (t := fun w => ∑ i, pull (proj i) (manifest S K (t i w)))
    (by simp [good_manifest])
  simp only [map_sum,pull_pull] at g
  simp only [map_sum,manifest_pull]
  exact g.le.trans h

lemma Traffic.merge (tr : k.Traffic) : Merge c (jointDesk c) where
  carry i := tr.inlet (item c i).ready (rig_ready c) (rig_zero_inlet c i)
  H f := (k.desk_H _ f).trans (ent_eq c f).symm
  joint z := joint_Q c z
  liquid := joint_liquid c

lemma Traffic.image (tr : k.Traffic) (hx : x.Ready) (f : α → β) :
    ∃ y, Image (k.desk hx) f y := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  let r := hx.flight s good_zero
  refine ⟨k.desk r,
    (tr.flight hx s good_zero).comp Subtype.val,
    (k.dom_of_extension hx r (hx.flight_ext s good_zero)).comp Subtype.val,
    ?_,?_⟩
  · rw [desk_e,desk_H]
    exact (hx.flight_result s good_zero).2.trans (Reel.H_range f)
  · rw [desk_ht,desk_ht]; exact hx.short_ht s

lemma Traffic.kernel (tr : k.Traffic) (hx : x.Ready) (f : α → β) :
    Kernel (k.desk hx) f (k.desk (hx.residual f)) (hx.rate f) where
  dom := k.dom_of_extension _ _ (hx.residual_ext f)
  carry := (tr.residual hx f).1
  e := by rw [desk_e, desk_e, desk_H]; exact (hx.residual_result f).2
  trivial := by rw [desk_H]; exact hx.residual_trivial f
  vanish := (tr.residual hx f).2
  nonneg := hx.rate_nonneg f
  subgradient d hd t := by
    rw [desk_H, desk_cold, desk_cold,map_add,manifest_exact,add_comm _ (send d f)]
    exact le_sub_iff_add_le'.mp (hx.residual_bound _ f (good_manifest _ _ _) hd)
  budget t d hd a := by
    rw [desk_liquid, desk_liquid, desk_rebate,desk_H]
    simp only [map_add,manifest_exact]
    exact hx.kernel_rebate f (fun _ => good_manifest _ _ _) d hd _ _ a.ok

section Copies
variable (k : Kit C)
variable {n : ℕ}

abbrev replicas (hx : x.Ready) (n : ℕ) : Ctx k.flow :=
  .ofFamily (fun _ : Fin n => (k.desk hx).bundle)

lemma copies_iso (hx : x.Ready) (n : ℕ) :
    (rig (k.replicas hx n) 0).Iso (x.copies n) (.refl _) (.refl _) :=
  rig_zero_iso _

lemma copies_joint (hx : x.Ready) (z : Ctx k.flow) (g : (Fin n → α) × z.Ω → β) :
    ((k.replicas hx n).prod z).ent g = ((x.copies n).prod (rig z 0)).H g := by
  rw [ent_prod]
  exact ((k.copies_iso hx n).prod (.refl _)).H ((hx.copies n).roll.prod (rig_ready z).roll) g

variable {A : Type} [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β}
variable (hx : x.Ready) {f : α → A} (hf : Function.Surjective f)
  (hy : y.Ready)
  {T : Config S K ((Fin n → α) × β)} (hT : T.Good)

lemma output_dom :
    (k.desk (hx.output_ready hf hy hT)).ctx.Dom id (k.replicas hx n)
      (Reel.batch n f) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a,rfl⟩; exact Reel.batch_onto hf a
  · intro z B g
    rw [desk_joint,copies_joint]
    exact hx.output_dom hf hy hT (rig_ready z) (fun p => g p.1 p.2)

lemma output_carry (tr : k.Traffic) (i : Fin n) :
    (k.desk hx).Carries f (k.desk (hx.output_ready hf hy hT)) (proj i) := by
  have p : x.Inlet ((x.copies n).prod y) (proj i ∘ Prod.fst) :=
    (Reel.inlet_pi i).trans Reel.inlet_left
  have s := (hx.copies n).prod hy
  exact ((tr.inlet hx s p).comp f).trans
    ((tr.flight s (hy.senders_onto hf) hT).comp (proj i))

end Copies

lemma Traffic.block (tr : k.Traffic) (hx : x.Ready) (f : α → β) (ε : ℝ) (hε : 0 < ε) :
    Nonempty (Block (k.desk hx) f (hx.rate f) ε) := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  obtain ⟨n,z,T,hT,hn,h⟩ := hx.factory s ε hε
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨{
    I := Fin n
    y := k.desk (hx.output_ready s z.st.ready hT)
    carry := fun i => (k.output_carry hx s z.st.ready hT tr i).comp Subtype.val
    dom := k.output_dom hx s z.st.ready hT
    e := ?_
    ht := ?_ }⟩
  · rw [desk_e,desk_H,Fintype.card_fin,hx.output_e s z.st.ready hT,Reel.H_range]
  · rw [desk_ht,Fintype.card_fin,← hx.rate_range]
    exact h

theorem Traffic.grading (tr : k.Traffic) : Grading k.setup where
  laws := k.flow_laws
  fresh _ _ _ := k.fresh_desk
  liquid a := ticket_mono a
  merge c := ⟨jointDesk c, tr.merge c⟩
  image d f := tr.image (st d).ready f
  reveal d f := ⟨_,_,tr.kernel (st d).ready f,tr.block (st d).ready f⟩

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Watch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}


lemma Clock.eventually_now (t : ℝ) : ∀ᶠ s in horizon, t ≤ s.now :=
  (eventually_ge (cons t 0)).mono fun _ h => h 0

namespace Reel

def bare (x : Reel C Ω α) (s : Clock) : Session S v Ω := ⟨(x.shot s).cfg,0⟩

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {R : Arena C v.2}
variable {x : Reel C Ω α} {y : Reel C Ω' β}

abbrev Watches (x : Reel C Ω α) (R : Arena C v.2) (w : World S v.1 α) :=
  Sees R x.bare 0 x.port w

lemma Pulse.bare_light (hx : x.Pulse) : Light (x.bare (v := v)) :=
  hx.light.map (fun r => (⟨r.cfg,0⟩ : Session S v Ω))

lemma Stock.finite (hx : x.Stock) : Finite α := Finite.of_surjective _ hx.onto

lemma Stock.exists_watch (hx : x.Stock) (R : Arena C v.2) :
    ∃ w : World S v.1 α, x.Watches R w := by
  have := hx.finite
  refine Sees.exists_world R hx.bare_light ?_
  filter_upwards [eventually_ge 0] with s hs
  exact ⟨⟨hx.valid hs, by simp [bare]⟩,hx.ported hs⟩

def Stock.world (hx : x.Stock) (R : Arena C v.2) : World S v.1 α :=
  (hx.exists_watch R).choose

lemma Stock.watches (hx : x.Stock) (R : Arena C v.2) :
    x.Watches R (hx.world R) :=
  (hx.exists_watch R).choose_spec

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma bare_grows {g : Ω' → Ω} {m : ℝ} {s} {z : Session S v Ω'}
    (hg : Function.Surjective g)
    (e : ∃ d, z.c = Config.pull g (Config.shift m (x.shot s).cfg) + d) :
    (x.bare s).Grows g m z :=
  ⟨hg,e,z.ts,by simp [bare]⟩

lemma Watches.vanish_residual {f : α → β} {w} (wx : (x.residual f).Watches R w) :
    w.Vanish f := by
  apply wx.vanish
  intro t
  filter_upwards [Clock.eventually_now t,Clock.eventually_now 0] with s ht hs
  refine ⟨s.now,ht,?_⟩
  simp only [bare, residual_port,residual_cfg _ hs]
  exact holds_record.add_left

variable [World.Rules S v.1]

lemma Watches.inlet {w u} (wx : x.Watches R w) (wy : y.Watches R u)
    {f} (h : x.Inlet y f) :
    w.Carries id u f := by
  obtain ⟨g,hg,e,grow⟩ := h
  refine wx.carries wy (m := 0) ?_ e
  exact Eventually.of_forall fun s => bare_grows hg (by rw [shift_zero]; exact grow s)

lemma Watches.sees {w} (wx : x.Watches R w)
    {z : Clock → Session S v Ω'} {k u} (wy : Sees R z k y.port u)
    (add : ∀ᶠ s in horizon, ∃ d, (z s).c = (y.shot s).cfg + d)
    {m f} (h : (x.placeAt m).Inlet y f) :
    w.Carries id u f := by
  obtain ⟨g,hg,e,grow⟩ := h
  refine wx.carries wy (m := m) ?_ e
  filter_upwards [add] with s ⟨d,hd⟩
  obtain ⟨b,r⟩ := grow s
  exact bare_grows hg ⟨b+d, by rw [hd,r,add_assoc]; rfl⟩

lemma Watches.attach {w} (wx : x.Watches R w) {T u}
    (wy : (x.attach T).Watches R u) :
    w.Carries id u id := by
  refine wx.rest.carries wy (g := id) (m := 0) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id,shift_zero]
  exact ⟨_,attach_cfg⟩

lemma Watches.flight {w} (wx : x.Watches R w) {f : α → β} {T}
    (hy : (x.flight f T).Stock) {u} (wy : (x.flight f T).Watches R u) :
    w.Carries f u id := by
  have := hy.finite
  apply wy.carries_cons hy.bare_light
  intro t _ wy
  apply wy.carries_cons (hy.bare_light.partial_left t)
  intro q _ wy
  refine wx.carries wy (g := id) (m := -q) ?_ rfl
  apply Eventually.of_forall
  intro s
  refine bare_grows Function.surjective_id ?_
  rw [pull_id]
  simp only [bare, flight_shot]
  change ∃ d, shift (-q) (((x.residual f).attach T).shot _).cfg = _ + d
  rw [attach_cfg,residual,attach_cfg,map_add,map_add,add_assoc]
  exact ⟨_,rfl⟩

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Estate -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

/-- Worlds for a Kit from the sessions pricing its lab. -/
structure Estate (k : Kit C) where
  arena (v : FinPlace K) : Arena C v.2
  lab (v : FinPlace K) : k.lab (some v) = hotLab (arena v)
  see {α : Type} (d : Desk k.setup α) (v : FinPlace K) :
    (st d).reel.Watches (arena v) (d.world v)

theorem exists_estate (A : Arenas C) : ∃ k : Kit C, Nonempty (Estate k) := by
  let arena (v : FinPlace K) : Arena C v.2 := A v.1 v.2
  let k : Kit C :=
    { lab := fun
        | none => simpleLab C .cold
        | some v => hotLab (arena v)
      world := fun d v => d.ready.world (arena v) }
  exact ⟨k, ⟨⟨arena, fun _ => rfl, fun d v => (st d).ready.watches (arena v)⟩⟩⟩

namespace Estate

variable (E : Estate k)
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

lemma watch (hx : x.Ready) (v : FinPlace K) :
    x.Watches (E.arena v) ((k.desk hx).world v) :=
  E.see (k.desk hx) v

include E

lemma traffic : k.Traffic where
  inlet hx hy _ h v := (E.watch hx v).inlet (E.watch hy v) h
  residual hx f :=
    ⟨fun v => (E.watch hx v).attach (E.watch (hx.residual f) v),
      fun v => (E.watch (hx.residual f) v).vanish_residual⟩
  flight hx _ hf _ hT v :=
    (E.watch hx v).flight (hx.flight hf hT).toStock (E.watch _ v)

theorem grading : Grading k.setup := E.traffic.grading

lemma forward (d : Desk k.setup α) (v : FinPlace K) : (d.world v).Forward :=
  have := (st d).ready.toStock.finite
  (E.see d v).forward (st d).ready.behind (Eventually.of_forall fun _ =>
    ⟨0,(add_zero _).symm⟩)

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Lift -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

namespace Estate

variable (E : Estate k) [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T : Config S K α}

lemma promote (hx : x.Stock) (v : FinPlace K) :
    (hx.world (E.arena v)).Carries id ((k.desk hx.promote).world v) id :=
  (hx.watches _).flight hx.promote.toStock (E.watch hx.promote v)

lemma intermediate (hx : x.Stock) (hT : T.Good) (v : FinPlace K) :
    ((hx.attach hT).world (E.arena v)).Carries id ((k.desk (hx.upgrade hT)).world v) id :=
  E.promote (hx.attach hT) v

include E

lemma upgrade (hx : x.Ready) (hT : T.Good) :
    (k.desk hx).Carries id (k.desk (hx.upgrade hT)) id := fun v =>
  ((E.watch hx v).attach ((hx.attach hT).watches _)).trans (E.intermediate hx.toStock hT v)

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Flank -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k : Kit C}

open scoped RealInnerProductSpace Classical

omit [WAPI] in
lemma flank_width (F : Frame S) (n : F.M) (hn : n ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    gwidth {n+t • F.H,0,n} - gwidth {0,n} ≤ t * (flankFee F n + t / (4*‖n‖)) := by
  have unit : ‖F.H‖ = 1 := by
    have sq : ‖F.H‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans (F.inner_H _)
    nlinarith only [sq,norm_nonneg F.H]
  have step : ‖t • F.H‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg ht,unit,mul_one]
  rw [Gaussian.width_triangle, Gaussian.perim3, Gaussian.width_pair, dist_zero_right,
    dist_zero_left, dist_comm n, dist_eq_norm, add_sub_cancel_left, step, flankFee]
  have e := norm_add_sq_real n (t • F.H)
  rw [step,real_inner_smul_right,real_inner_comm,F.inner_H] at e
  have p : 0 < ‖n‖ := norm_pos_iff.mpr hn
  field_simp
  nlinarith only [e,sq_nonneg (‖n+t • F.H‖-‖n‖)]

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

namespace Reel

omit [WAPI] in
lemma Ready.flank (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    x.loss (record (F.site n) f) ≤ flankFee F n * rangeLog f := by
  let T : Config S K α := record (F.site n) f
  let fee (t : ℝ) := (flankFee F n + t / (4*‖n‖)) * rangeLog f
  have cont : Continuous fee := by unfold fee; fun_prop
  rw [show flankFee F n * rangeLog f = fee 0 by simp [fee]]
  apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have held : ∀ᶠ s in horizon, ∀ q ∈ ({0,n} : Finset _),
      (x.trial T s).cfg.Holds (F.site q) (f ∘ x.port) := by
    filter_upwards [eventually_ge 0] with s hs
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    rw [show F.site 0 = 0 by exact F.apt.site_zero]
    exact ⟨((hx.ported hs).comp f).add,(holds_record.pull x.port).add_left⟩
  have l := hx.copy_bound (T := T) good_record F f _ (Finset.insert_nonempty ..)
    held (n+t • F.H)
  have lower := hx.slope (T := record (F.site n) f) good_record t
  rw [shift_record] at lower
  rw [show F.site (n+t • F.H) = Scene.shift t (F.site n) by exact F.apt.site_shift ..] at l
  apply (mul_le_mul_iff_right₀ ht).mp
  unfold fee
  rw [← mul_assoc t _ (rangeLog f)]
  apply (add_le_add_iff_left (x.price .cold T)).mp
  have := hx.finite
  have : Nonempty α := Nonempty.map x.port inferInstance
  have nn : 0 ≤ rangeLog f :=
    Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := Set.range f)))
  exact lower.trans (l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (flank_width F n hn ht.le) nn)))

end Reel

namespace Estate

variable (E : Estate k)
include E

lemma flank_reel (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    ∃ y, Flank (k.desk hx) F n f y := by
  have hT : (record (K := K) (F.site n) f).Good := good_record
  refine ⟨k.desk (hx.upgrade hT), ?_⟩
  constructor
  · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · intro t
    exact hx.flank_liquid (F.site n) f (fun w => good_manifest S K (t w))
  · intro v U i bd e g
    apply (E.intermediate hx.toStock hT v).zero F U i bd (g ∘ f)
    refine Sees.proj_zero ((hx.attach hT).watches (E.arena v)) i (far_ray n e ?_) g
    intro t _
    filter_upwards [Clock.eventually_now t] with s hs
    refine ⟨s.now,hs,?_⟩
    rw [Scene.shift_zero]
    simp only [Reel.bare,Reel.attach_cfg,scale_record,pull_record]
    exact holds_record.add_left
  · rw [desk_e,desk_e]
    exact hx.flank F n hn f

lemma flank (d : Desk k.setup α) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    ∃ y, Flank d F n f y :=
  E.flank_reel (st d).ready F n hn f

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Crown -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum
open scoped RealInnerProductSpace Classical

namespace Aperture

variable (K α) (F : Frame S)

def row (q : F.M) : Config S K α := record (F.site q) id

def cloud (B : Finset F.M) : Config S K α := ∑ q ∈ B, row K α F q

def crown (N : Finset F.M) (t u : ℝ) : Config S K α :=
  row K α F 0 + ∑ n ∈ N, (row K α F (t • n) + row K α F (t • n + u • F.H))

section
omit [NumberField K]

lemma cloud_held (B : Finset F.M) {q} (hq : q ∈ B) :
    (cloud K α F B).Holds (F.site q) id :=
  holds_sum hq holds_record

lemma cloud_valid {B : Finset F.M} (ne : B.Nonempty) :
    (cloud K α F B).Valid := by
  obtain ⟨q,hq⟩ := ne
  rw [cloud, ← Finset.add_sum_erase _ _ hq]
  exact valid_id.add ((good_sum ..).mpr fun _ _ => good_record)

lemma cloud_insert (B : Finset F.M) (q : F.M) :
    Match (cloud K α F B + row K α F q) (cloud K α F (insert q B)) := by
  by_cases e : q ∈ B
  · rw [Finset.insert_eq_of_mem e]
    exact (RD.holds (cloud_held K α F B e)).cert.symm
  · unfold cloud
    rw [Finset.sum_insert e,add_comm]
    exact .refl _

lemma overlap (N : Finset F.M) (t u b : ℝ) :
    Match (crown K α F N t u + row K α F (b • F.H)) (cloud K α F (tips F N t u b)) := by
  induction N using Finset.induction_on with
  | empty =>
    simpa [cloud,crown,tips] using cloud_insert K α F {0} (b • F.H)
  | @insert n N hn ih =>
    have e : tips F (insert n N) t u b =
        insert (t • n+u • F.H) (insert (t • n) (tips F N t u b)) := by
      simp only [tips, Finset.image_insert]
      ext
      simp only [Finset.mem_insert, Finset.mem_union]
      tauto
    have g : crown K α F (insert n N) t u + row K α F (b • F.H) =
        crown K α F N t u + row K α F (b • F.H) + row K α F (t • n) +
          row K α F (t • n + u • F.H) := by
      rw [crown,crown,Finset.sum_insert hn]
      abel
    rw [g,e]
    exact (((ih.add_right _).trans (cloud_insert ..)).add_right _).trans (cloud_insert ..)

lemma crown_valid (N : Finset F.M) (t u) : (crown K α F N t u).Valid :=
  valid_id.add ((good_sum ..).mpr fun _ _ => good_record.add good_record)

lemma crown_root (N : Finset F.M) (t u) : (crown K α F N t u).Holds (F.site 0) id :=
  holds_record.add

lemma crown_low (N : Finset F.M) (t u) {n} (hn : n ∈ N) :
    (crown K α F N t u).Holds (F.site (t • n)) id :=
  Holds.add_left (holds_sum hn holds_record.add)

lemma crown_high (N : Finset F.M) (t u) {n} (hn : n ∈ N) :
    (crown K α F N t u).Holds (F.site (t • n+u • F.H)) id :=
  Holds.add_left (holds_sum hn holds_record.add_left)

lemma row_scale {r : ℝ} (hr : 0 ≤ r) (q : F.M) :
    scale r (row K α F q) = row K α F (r • q) := by
  simp only [row, scale_record, Frame.site, F.apt.site_smul hr]

lemma crown_scale (N : Finset F.M) (t u) {r : ℝ} (hr : 0 ≤ r) :
    scale r (crown K α F N t u) = crown K α F N (r*t) (r*u) := by
  simp only [crown,map_add,map_sum,row_scale K α F hr,smul_zero,smul_add,smul_smul]

lemma row_push {a b c : F.M} (e : a+b=c) :
    Push (row K α F a) (row K α F b) (row K α F c) := by
  intro t ht
  have p := sub_pos.mpr ht.2
  rw [row_scale _ _ _ (inv_nonneg.mpr p.le), row_scale _ _ _ (inv_nonneg.mpr ht.1.le)]
  have eq : (1-t) • (1-t)⁻¹ • a + t • t⁻¹ • b = c := by
    rw [smul_inv_smul₀ p.ne', smul_inv_smul₀ ht.1.ne', e]
  rw [← eq]
  exact Mix.record id (.apt F.apt _ _)

lemma crown_push (N : Finset F.M) (t u t' u') :
    Push (crown K α F N t u) (crown K α F N t' u') (crown K α F N (t+t') (u+u')) := by
  refine Push.add (row_push K α F (add_zero _)) ?_
  induction N using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Push.zero
  | @insert n N hn ih =>
    simp only [Finset.sum_insert hn]
    refine Push.add (Push.add (row_push _ _ _ ?_) (row_push _ _ _ ?_)) ih
    · rw [add_smul]
    · rw [add_smul, add_smul]; abel

end

variable {K} (C : Costs S K)
variable (N : Finset F.M)

/-- Crown reel. The large fee has a part linear in the fast scale
(distance to the walls), and one in the slower scale (fee of the
second row). -/
def reel : Reel C α α where
  shot s :=
    let u := s.now
    let t := s.rest.now
    ⟨crown K α F N t u,
      (t * gwidth (insert 0 N) + u * litWeight F N) * Real.log (Nat.card α)⟩
  port := id

variable [Finite α] [Nonempty α] (v : Flavor K)

lemma cost (t u b) :
    C.cost v (crown K α F N t u + row K α F (b • F.H)) =
      gwidth (tips F N t u b) * Real.log (Nat.card α) :=
  ((overlap K α F N t u b).cost C v
    ((crown_valid ..).add good_record)
    (cloud_valid _ _ _ (nonempty ..))).trans (C.diag v α F.apt (nonempty ..))


lemma trial_bill (s : Clock) (b : ℝ) :
    (((reel α F C N)).trial (row K α F (b • F.H)) s).bill v =
      (gwidth (tips F N s.rest.now s.now b) - s.rest.now*gwidth (insert 0 N) -
        s.now*litWeight F N) * Real.log (Nat.card α) := by
  simp only [Shot.bill, Reel.trial_cfg, Reel.trial_q, reel, Config.pull_id, cost]
  ring

lemma tendsto_trial (n0 : 0 ∉ N) {b : ℝ} (hb : 0 ≤ b) (a : Clock) :
    Tendsto (fun s => (((reel α F C N)).trial (row K α F (b • F.H)) (s-a)).bill v)
      horizon (𝓝 (b * chamberWeight F N * Real.log (Nat.card α))) := by
  refine Clock.tendsto_cons ?_ tendsto_const_nhds
  filter_upwards [slow_le (eventually_ge_atTop a.now)] with u hu
  have lim := (tips_limit F N n0 (sub_nonneg.mpr hu) hb).sub_const ((u-a.now) * litWeight F N)
  rw [add_sub_cancel_left] at lim
  have g : Tendsto (fun s : Clock => s.now-a.rest.now) horizon atTop := by
    refine tendsto_atTop.2 fun z => ?_
    exact (Clock.eventually_now (z+a.rest.now)).mono fun _ h => le_sub_iff_add_le.mpr h
  simp only [trial_bill,Clock.now_sub,Clock.rest_sub,now_cons,rest_cons]
  exact (lim.comp g).mul_const _

lemma tendsto_bill (n0 : 0 ∉ N) (a : Clock) :
    Tendsto (fun s => (((reel α F C N)).shot (s-a)).bill v) horizon (𝓝 0) := by
  have h := tendsto_trial α F C N v n0 le_rfl a
  rw [zero_mul,zero_mul,zero_smul] at h
  refine h.congr (fun s => ?_)
  simp only [Shot.bill, Reel.trial_cfg, Reel.trial_q, reel, Config.pull_id]
  exact congrArg (· - _) (C.free v (crown_valid ..) (crown_root ..))

lemma stock (n0 : 0 ∉ N) : ((reel α F C N)).Stock where
  light := by
    apply Light.step
    intro u
    apply Light.step
    intro t
    exact Light.const (((reel α F C N)).shot (Clock.cons u (Clock.cons t 0)))
  valid _ := crown_valid ..
  capture := tendsto_bill α F C N .cold n0
  onto := Function.surjective_id
  ported := by
    intro s _
    rw [show (0 : S.Site) = F.site 0 by exact F.apt.site_zero.symm]
    exact crown_root ..
  joined :=
    { left := rfl
      right := rfl
      adv := by
        intro s t _ _
        exact ⟨crown_push K α F N _ _ _ _, by simp only [reel,rest_add,now_add]; ring⟩ }
  hom := by
    intro r hr s _
    apply Shot.ext
    · exact (crown_scale _ _ _ _ _ _ hr).symm
    · simp only [Shot.q_scale,reel,rest_smul,now_smul]
      ring

lemma base (n0 : 0 ∉ N) : ((reel α F C N)).price v 0 = 0 :=
  tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto_base v)
    (by simpa using tendsto_bill α F C N v n0 0)

lemma entropy (n0 : 0 ∉ N) :
    ((reel α F C N)).e = chamberWeight F N * Real.log (Nat.card α) := by
  have g := tendsto_trial α F C N .cold n0 zero_le_one 0
  simp only [sub_zero,one_mul,one_smul,row, Frame.site_H] at g
  exact tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto .cold good_record) g

lemma free (n0 : 0 ∉ N) {n} (hn : n ∈ N) : ((reel α F C N)).ray (F.site n) := by
  rw [Reel.ray, ← zero_add (record _ _)]
  refine ((stock _ _ _ _ n0).roll.record_free .cold good_zero ?_).trans
    (base α F C N _ n0)
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 1)] with s st
  rw [Reel.trial_zero]
  let t := s.rest.now
  have p : 0 < t := one_pos.trans_le st
  have m := Scene.Mix.apt (t := t⁻¹) F.apt 0 (t • n)
  rw [smul_zero, inv_smul_smul₀ p.ne', zero_add] at m
  exact RD.chord ⟨(inv_pos.mpr p).le, inv_le_one_of_one_le₀ st⟩ m
    (RD.holds (crown_root ..)) (RD.holds (crown_low _ _ _ _ _ _ hn))

omit [Finite α] [Nonempty α] in
lemma wall (v : FinPlace K) {n} (hn : n ∈ N) {U}
    (pos : PosBand U) (clip : ∀ q ∈ U, 0 ≤ ⟪n,q⟫) :
    Far (((reel α F C N)).bare (v := v)) 0 id F U := by
  obtain ⟨a,_,ha,q⟩ := pos
  intro B
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 0),
    Clock.eventually_now (B/a),Clock.eventually_now 0] with s st sb sz
  refine ⟨s.rest.now • n + s.now • F.H,?_,?_⟩
  · rw [Scene.shift_zero]
    exact crown_high _ _ _ _ _ _ hn
  · intro r hr
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left, F.inner_H]
    exact ((div_le_iff₀ ha).mp sb).trans
      ((mul_le_mul_of_nonneg_left (q hr).1.le sz).trans
        (le_add_of_nonneg_left (mul_nonneg st (clip r hr))))

open Reel

lemma height (n0 : 0 ∉ N) :
    (stock α F C N n0).promote.ht = 0 := by
  have hx := stock α F C N n0
  refine le_antisymm (sub_nonpos.mpr ?_) hx.promote.ht_nonneg
  apply hx.promote_pot.trans
  apply le_trans _ hx.promote.cap_nonneg
  simp [pot,flux,profile,fun v => base α F C N v n0]

end Aperture

open Aperture

lemma Estate.chamber [WAPI] {k : Kit C} (E : Estate k)
    (α : Type) [Nonempty α] [Finite α] (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N) :
    ∃ d : Desk k.setup α, Chamber d F N := by
  have hx := stock α F C N n0
  refine ⟨k.desk hx.promote, ?_⟩
  constructor
  · rw [k.desk_ht,height α F C N n0]
  · rw [k.desk_e,hx.promote_e]
    exact entropy α F C N n0
  · exact fun _ hn => hx.promote_ray (free α F C N n0 hn)
  · intro n hn v U i pos clip g
    apply (E.promote hx v).zero F U i pos.hBd g
    exact (hx.watches _).proj_zero (f := id) i (wall α F C N v hn pos clip) g

theorem Estate.angular [WAPI] {k : Kit C} (E : Estate k) : Angular k.setup where
  flank := E.flank
  scale_ray := Kit.scale_ray
  chamber := E.chamber
  common c F N n0 h _ f := Kit.common c F N n0 h f

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Fresh -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.DeskTheory OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Spectrum Aperture Filter MeasureTheory
open scoped RealInnerProductSpace NumberField

variable {S : Scene} {ι : Type} [Fintype ι]
  {F : Type} [Field F] [NumberField F]

section Width
theorem weight_eq_mass (a : Chart S ι) (K : Sector ι) :
    chamberWeight (frame a) K.normals = K.mass := by
  have m := margin (frame a) K.normals K.zero_notMem_normals
  have hU := Finset.singleton_nonempty (0 : Face ι)
  have w := width_limit K hU (Finset.subset_insert (coord none) _)
  simp only [camp, Finset.image_insert, Finset.image_singleton, dual_void, map_zero,
    Finset.union_insert, Finset.union_singleton,
    faceTop_sup hU, faceTop_sup (Finset.insert_nonempty _ _),
    Finset.sup'_insert hU, Finset.sup'_singleton, zero_apply,
    coord_apply, dir_none, sup_of_le_left zero_le_one, sub_zero, setIntegral_const, smul_eq_mul,
    mul_one] at w
  refine tendsto_nhds_unique m (w.congr fun t => ?_)
  unfold rays
  rw [show (fun x y : (frame a).E => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (EuclideanSpace ℝ ι)) from Subsingleton.elim ..]
  rfl
end Width

section Fresh
variable (C : Costs S F) (a : Chart S ι) (K : Sector ι)
  (α : Type) [Finite α] [Nonempty α]

def sectorReel : Reel C α α :=
  (reel α (frame a) C K.normals).promote

lemma sectorReady : (sectorReel C a K α).Ready :=
  (stock α (frame a) C _ K.zero_notMem_normals).promote

/-- Fresh sector station, alphabet `α`. -/
abbrev sectorStation : Station C α := (sectorReady C a K α).box

variable {C} [WAPI] {k : Kit C}

lemma sectorChamber (E : Estate k) :
    Chamber (k.desk (sectorReady C a K α)) (frame a) K.normals := by
  let N : Finset (frame a).M := K.normals
  have n0 : 0 ∉ N := K.zero_notMem_normals
  have hx := stock α _ C N n0
  change Chamber (k.desk hx.promote) (frame a) N
  constructor
  · rw [k.desk_ht,height _ _ _ _ n0]
  · rw [k.desk_e,hx.promote_e]
    exact Aperture.entropy _ _ _ _ n0
  · exact fun _ hn => hx.promote_ray (Aperture.free _ _ _ _ n0 hn)
  · intro n hn v U i pos clip g
    apply (E.promote hx v).zero _ U i pos.hBd g
    exact (hx.watches _).proj_zero (f := id) i (Aperture.wall _ _ _ _ v hn pos clip) g

open Clock in
lemma sectorWall (E : Estate k) (n : (frame a).M) (hn : n ∈ K.normals) :
    (k.desk (sectorReady C a K α)).Wall (frame a) n id := by
  let N : Finset (frame a).M := K.normals
  have n0 : 0 ∉ N := K.zero_notMem_normals
  have hx := stock α _ C N n0
  change (k.desk hx.promote).Wall (frame a) n id
  rintro v U i bd ⟨b,hb,e⟩ g
  apply (E.promote hx v).zero _ U i bd g
  refine (hx.watches _).proj_zero (f := id) i ?_ g
  intro B
  filter_upwards [rest_tendsto.eventually (Clock.eventually_now 0),
    rest_tendsto.eventually (Clock.eventually_now (B/b))] with s s0 sb
  refine ⟨s.rest.now • n, ?_, ?_⟩
  · rw [Scene.shift_zero]
    exact crown_low _ _ _ _ _ _ hn
  · intro q hq
    rw [real_inner_smul_left]
    exact ((div_le_iff₀ hb).mp sb).trans (mul_le_mul_of_nonneg_left (e _ hq) s0)
end Fresh
end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Furnace -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas

open Aero

variable {P : Price W v} {A : Type} [CommRing A] [Algebra K A]
variable {stock : Asset (sectorMarket P) A}

lemma port_one (s : S) : port P ⟨s,0⟩ (1 : A) ≤ 0 := by
  refine via (here_le (here_tap ..) (here_pure s _) (fun _ => ()) ?_ ?_)
  · simp
  · simp

lemma port_zero (s : S) (c : ℝ) : port P ⟨s,c⟩ (0 : A) ≤ 0 := by
  refine via (here_le_mul (here_tap ..) (here_pure s _) (fun _ => ())
    (fun n => (0 : K) ^ n) ?_ ?_)
  · rintro (_|n) <;> simp
  · rintro (_|n) <;> simp

/-- A port supplied by stock counts as a fueled element; sum at common
score, product adds scores. -/
def furnace (site : S) (h : Aero.Stock stock) : Fuel A where
  ok c x := port P ⟨site,c⟩ x ≤ stock
  zero c := (port_zero (P := P) (A := A) site c).trans h.pos
  one := (port_one (P := P) (A := A) site).trans h.pos
  neg hx := by rwa [port_neg]
  add hx hy := by
    refine le_trans ?_ (h.combine hx hy)
    unfold port; rw [←mint_prod]
    exact via (tap_add ..)
  mul hx hy := by
    refine le_trans ?_ (h.combine hx hy)
    unfold port; rw [←mint_prod]
    exact via (tap_mul ..)

lemma fire_fin [Fintype I] {site : S} (h : Aero.Stock stock)
    (b : I → ℝ) (p : I → A)
    (fuel : ∀ i, port P ⟨site,b i⟩ (p i) ≤ stock) :
    mint (sectorMarket P) (atom site b p) ≤ stock := by
  refine le_trans ?_ (h.gather (s := Finset.univ) (fun i _ => fuel i))
  unfold port; rw [←mint_pi]
  refine via (here_le (here_atom ..) (here_pi fun _ => here_tap ..)
    (fun i j => if j = i then 1 else 0) ?_ ?_)
  · intro i
    simp
  · simp

/-- Thus stock supplies even an infinite list of columns.
Reduce to finite list by cofinality; select single factors in product
of taps. -/
lemma fire {site : S} (h : Aero.Stock stock)
    (b : I → ℝ) (p : I → A)
    (fuel : ∀ i, port P ⟨site,b i⟩ (p i) ≤ stock) :
    mint (sectorMarket P) (atom site b p) ≤ stock := by
  refine asset_le fun R => ?_
  rw [run_mint]
  refine P.sector_le_of_cofinal fun s hs _ => ?_
  let u : Set I := Prod.snd '' s
  let := (hs.image Prod.snd).fintype
  refine ⟨R.X × u, R.loc.prod (Layout.atom site _),
    fun z => (z.1,z.2.val),
    fun _ _ _ e => ⟨e.1,fun he => congrArg Subtype.val (e.2 he)⟩,
    fun _ hx => ⟨(_,⟨_,⟨_,hx,rfl⟩⟩),rfl⟩, ?_⟩
  have test := run_le_run R (fire_fin h (fun i : u => b i) (fun i => p i) (fun i => fuel i))
  rw [run_mint] at test
  exact test

variable (g : Gas S σ) (P)

/-- Facet asset. -/
def walls : Asset (sectorMarket P) (MvPolynomial σ K) :=
  ∑ i, bank P (g.facets i) (X i)

lemma walls_eq : g.walls P = mint (sectorMarket P) (g.facet K) := (mint_pi ..).symm

lemma walls_stock : Aero.Stock (g.walls P) := stock_sum fun _ _ => stock_bank ..

/-- Supplies each facet tap. -/
lemma wall (i : σ) (u : Pair S) (mem : u ∈ g.facets i) :
    port P u (X i) ≤ g.walls P :=
  (port_le_bank mem).trans
    (Finset.single_le_sum (fun _ _ => (stock_bank ..).pos) (Finset.mem_univ i))

/-- Gas price: add devices as assets, then read coefficients. -/
lemma scene_price (p : I → MvPolynomial σ K) (b : I → ℝ) :
    (g.scene p b).price P = run (g.out K) (g.walls P + mint _ (atom g.core b p)) := by
  rw [g.walls_eq,←mint_prod,run_mint]; rfl

lemma bill_flip (D : Device S A) (R : Reader S K A) :
    bill P R D = bill P (D.map fun a => LinearMap.flip (LinearMap.id) a) R := by
  unfold bill
  exact price_eq P (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => rfl) (fun _ => add_comm ..)

/-- Reader monotonicity. -/
lemma run_reader {R Q : Reader S K A} (le : Device.Le P R Q)
    (x : Asset (sectorMarket P) A) : run R x ≤ run Q x := by
  obtain ⟨D,rfl⟩ := mint_surj _ x
  rw [run_mint,run_mint]
  change bill P R D ≤ bill P Q D
  rw [bill_flip P D R,bill_flip P D Q]
  exact le.test _

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Batch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
open Aero Reg

variable (g : Gas S σ) (P : Price W v)

/-- Column combinations with coefficient bounds don't increase price. -/
lemma combine [Fintype I] (p : I → MvPolynomial σ K) (b q : I → ℝ)
    (x : I → I → K) (bound : ∀ i j, v (x i j) ≤ Real.exp (b j - q i)) :
    (g.scene (fun i => ∑ j, x i j • p j) q).price P ≤
      (g.scene p b).price P := by
  rw [scene_price,scene_price]
  refine run_le_run _ (add_le_add le_rfl (via
    (here_le_sum (here_atom ..) (here_atom ..) (fun _ j => j) x
      (fun _ => Finset.univ) (fun _ => rfl) ?_)))
  intro i j _ nz
  rw [add_comm, ←le_sub_iff_add_le]
  exact (Real.log_le_iff_le_exp (v.pos nz)).mpr (bound i j)

/-- Replicate variables and their facets for copies I. -/
def batch (I : Type) : Gas S (I × σ) := ⟨g.row, fun i => g.facets i.2, g.core⟩

variable [Fintype I]

/-- Tilted facet supplies give original facet supplies, since
we can tilt variables at any of their facets, and tilting twice
gives the original. -/
lemma walls_batch (t : Tilt I) :
    (g.batch I).walls P ≤ issue t.act ((g.batch I).walls P) := by
  refine (((g.batch I).walls_stock P).issue t.act).gather (fun ⟨i,s⟩ _ => ?_)
  apply (((g.batch I).walls_stock P).issue t.act).bank_le
  intro u hu
  rw [←t.act_act (X (i,s) : MvPolynomial (I × σ) K),←issue_port]
  apply OrderHomClass.monotone
  let f := furnace u.site ((g.batch I).walls_stock P)
  exact t.closed (f.ok u.score) (fun _ _ => f.add) (fun _ => f.neg) i s
    (fun j => (g.batch I).wall P (j,s) u hu)

lemma linear_grade (c : σ → ℝ) (a : I × σ →₀ ℕ) :
    linear (fun j => c j.2) a = ∑ s, c s * grade a s := by
  simp [linear,grade,Fintype.sum_prod_type_right,Finset.mul_sum]

omit [Fintype I] [Fintype σ] in
private lemma lin_ext {l m : MvPolynomial (I × σ) K →ₗ[K] K}
    (h : ∀ a, l (monomial a 1) = m (monomial a 1)) : l = m := by
  refine LinearMap.ext fun p => ?_
  rw [as_sum p, map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (p.coeff a) = (p.coeff a) • monomial a 1 from by rw [←map_smul,smul_eq_mul,mul_one],
    map_smul,map_smul,h]

/-- Reader composed with tilt is obtained by integral
combinations within degrees. -/
lemma out_batch (t : Tilt I) :
    Device.Le P
      (((g.batch I).out K).map (fun l => l.comp t.act.toLinearMap))
      ((g.batch I).out K) := by
  let block (b : I × σ →₀ ℕ) :=
    Finset.univ.image (expo : Reg I (grade b) → _)
  have mem b a : a ∈ block b ↔ grade a = grade b := by
    constructor
    · intro h
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp h
      exact grade_expo m
    · intro h
      obtain ⟨m,rfl⟩ := range_expo h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  refine here_le_sum ((here_atom ..).map _) (here_atom ..) (fun _ a => a)
    (fun b a => (t.act (monomial a 1)).coeff b) block ?_ ?_
  · intro b
    refine lin_ext fun a => ?_
    change (t.act (monomial a 1)).coeff b = _
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, out,
      lcoeff_apply, coeff_monomial, smul_eq_mul, mul_ite, mul_one,mul_zero,
      Finset.sum_ite_eq, mem]
    split
    · rfl
    · exact (t.coeff_guard a b).1 ‹_›
  · intro b a h _
    change linear (fun _ => -g.row.score) b + _ ≤
      linear (fun _ => -g.row.score) a
    rw [linear_grade (fun _ => -g.row.score) a,
      linear_grade (fun _ => -g.row.score) b, (mem b a).mp h]
    exact add_le_of_nonpos_right
      (Real.log_nonpos (v.nonneg _) ((t.coeff_guard a b).2 v P.ultra))

/-- Thus tilting columns can't increase price: if tilt walls
at the same time, equivalent to composing reader with tilt;
and tilted walls cover original walls. -/
lemma batch_turn (t : Tilt I) {J : Type}
    (p : J → MvPolynomial (I × σ) K) (b : J → ℝ) :
    ((g.batch I).scene (fun j => t.act (p j)) b).price P ≤
      ((g.batch I).scene p b).price P := by
  rw [scene_price,scene_price]
  refine le_trans ?_ (run_reader P (g.out_batch P t) _)
  have run_eq (x : Asset (sectorMarket P) (MvPolynomial (I × σ) K)) :
      run (((g.batch I).out K).map fun l => l.comp t.act.toLinearMap) x =
        run ((g.batch I).out K) (issue t.act x) := by
    obtain ⟨D,rfl⟩ := mint_surj _ x
    rw [run_mint,issue_mint,run_mint]; rfl
  rw [run_eq,map_add,issue_mint]
  exact run_le_run _ (add_le_add (g.walls_batch P t) le_rfl)

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Flash -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas

variable (g : Gas S σ) (P : Price W v) (a : I → σ →₀ ℕ)

lemma steam_mono {b q : I → ℝ} (le : b ≤ q) :
    (g.steam K a b).price P ≤ (g.steam K a q).price P :=
  P.sector_score_mono (g.steam K a q).isScore
    (fun _ _ => add_le_add le_rfl (add_le_add le_rfl (le _)))

lemma steam_closed (x : ℝ) :
    IsClosed {b | (g.steam K a b).price P ≤ x} := by
  refine isClosed_iff_frequently.mpr fun q h => ?_
  refine P.sector_le_of_hist fun t ht i hi => ?_
  have paid (b) (h : (g.steam K a b).price P ≤ x) :
      t.payoff P (g.steam K a b).w (g.steam K a q).val i ≤ x :=
    EReal.coe_le_coe_iff.mp ((P.payoff_le_sector (ht.flat (g.steam K a b).isScore) hi).trans h)
  have cont : Continuous (fun b =>
      t.payoff P (g.steam K a b).w (g.steam K a q).val i) := by
    unfold Trial.payoff Trial.score
    refine (continuous_const.add (continuous_finsetSum _ fun _ _ =>
      ?_)).div_const _
    rename_i j _
    let z := t.word i j
    exact (continuous_const (y := (g.out K).w z.1)).add
      ((continuous_const (y := (g.facet K).w z.2.1)).add (continuous_apply z.2.2))
  exact EReal.coe_le_coe (le_of_tendsto_of_tendsto_of_frequently
    (cont.tendsto q) tendsto_const_nhds (h.mono paid))

lemma steam_mid (x : ℝ) (p q : I → ℝ)
    (hp : (g.steam K a p).price P ≤ x)
    (hq : (g.steam K a q).price P ≤ x) :
    (g.steam K a (fun i => (p i + q i)/2)).price P ≤ x := by
  let m i := (p i + q i)/2
  refine P.sector_le_of_hist fun t ht i hi => EReal.coe_le_coe ?_
  have paid (b) (h : (g.steam K a b).price P ≤ x) :
      t.payoff P (g.steam K a b).w (g.steam K a m).val i ≤ x :=
    EReal.coe_le_coe_iff.mp ((P.payoff_le_sector (ht.flat (g.steam K a b).isScore) hi).trans h)
  have mid : t.score (g.steam K a m).w i =
      (t.score (g.steam K a p).w i + t.score (g.steam K a q).w i)/2 := by
    unfold Trial.score
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp [steam,scene,m]; ring
  have h1 := paid p hp
  have h2 := paid q hq
  unfold Trial.payoff at *
  rw [mid]
  rw [div_le_iff₀ t.cast_len_pos] at h1 h2 ⊢
  linarith only [h1,h2]

variable [Fintype I] {D : σ → ℕ}

/-- Register gas device: batch of copies, one column per monomial
with given totals (`Reg`). -/
abbrev reg (K : Type) [Field K] (p : Reg I D → ℝ) :=
  (g.batch I).steam K Reg.expo p

/-- Paying for register gas covers paying with constant score
(average less loss from multinomial valuations). Use `Reg.rotate`:
tilting, combination and lead terms don't increase price. -/
theorem flash [Nonempty I] (p : Reg I D → ℝ) (x : ℝ)
    (paid : (g.reg K p).price P ≤ x)
    {e b : ℝ} (loss : ∀ m : Reg I D, Real.exp (-e) ≤ v (m.mult : K))
    (avg : b+e ≤ (∑ m, p m) / Fintype.card (Reg I D)) :
    (g.reg K (fun _ : Reg I D => b)).price P ≤ x := by
  let u := {p : Reg I D → ℝ | (g.reg K p).price P ≤ x}
  obtain ⟨q,hq,high⟩ := Reg.rotate v P.ultra u
    ((g.batch I).steam_closed P _ x)
    (fun p hp q hq => (g.batch I).steam_mid P _ x p q hp hq)
    (fun p hp q t _ _ bound h =>
      le_trans ((g.batch I).lead P _ _ _ _ h)
        (le_trans ((g.batch I).combine P _ _ _ _ bound)
          (le_trans (g.batch_turn P t Reg.mon p) hp))) paid loss
  exact le_trans ((g.batch I).steam_mono P _ fun i =>
    (le_sub_iff_add_le.mpr avg).trans (high i)) hq

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Cylinder -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
variable (g : Gas S σ) (P : Price W v)
variable [Fintype I] {D : σ → ℕ}

abbrev Letter := g.Index (σ →₀ ℕ)
abbrev Page (I : Type) [Fintype I] (D : σ → ℕ) := (g.batch I).Index (Reg I D)

/-- Exponents for one copy. -/
def piece (m : Reg I D) (i : I) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (m.copy i)

/-- Page (register-gas index) as word of single-copy indices. -/
def word (x : g.Page I D) (i : I) : g.Letter :=
  (Finsupp.equivFunOnFinite.symm (fun s => x.1 (i,s)),fun s => x.2.1 (i,s),
    piece x.2.2 i)

lemma page (y : I → g.Letter) (h : ∀ s, (∑ i, (y i).2.2 s) = D s) :
    ∃ x : g.Page I D, g.word x = y :=
  ⟨(Finsupp.equivFunOnFinite.symm (fun j => (y j.1).1 j.2),
    fun j => (y j.1).2.1 j.2,
    fun s => ⟨fun i => (y i).2.2 s,h s⟩), by ext <;> rfl⟩

variable (K) (p : Reg I D → ℝ) (b : (σ →₀ ℕ) → ℝ)

lemma word_rel (s : S) (x y : g.Page I D) :
    (g.reg K p).loc.rel s x y ↔
      ∀ i, (g.steam K id b).loc.rel s (g.word x i) (g.word y i) := by
  constructor
  · intro h i
    exact ⟨fun e => Finsupp.ext (fun t => DFunLike.congr_fun (h.1 e) (i,t)),
      fun t => h.2.1 (i,t),fun e => congrArg (fun m => piece m i) (h.2.2 e)⟩
  · intro h
    refine ⟨fun e => Finsupp.ext (fun ⟨i,t⟩ => DFunLike.congr_fun ((h i).1 e) t),
      fun ⟨i,t⟩ => (h i).2.1 t,fun e => ?_⟩
    funext t
    apply Parts.ext
    funext i
    exact DFunLike.congr_fun ((h i).2.2 e) t

lemma word_val (x : g.Page I D) :
    (g.reg K p).val x = ∏ i, (g.steam K id b).val (g.word x i) := by
  unfold reg
  rw [steam_val]
  conv => rhs; arg 2; ext; rw [steam_val,id_eq]
  split
  · rename_i h
    exact (Finset.prod_eq_one fun i _ => ite_eq_left
      (Finsupp.ext fun s => DFunLike.congr_fun h (i,s))).symm
  · rename_i h
    obtain ⟨i,ne⟩ : ∃ i, g.flow (g.word x i).2.1 + (g.word x i).2.2 ≠ (g.word x i).1 := by
      by_contra! e
      exact h (Finsupp.ext fun ⟨i,s⟩ => DFunLike.congr_fun (e i) s)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ne)).symm

/-- Register score from single-copy scores. -/
def total (m : Reg I D) := ∑ i, b (piece m i)

lemma word_score (x : g.Page I D) (c : ℝ) (h : p x.2.2 = total b x.2.2 + c) :
    (g.reg K p).w x = (∑ i, (g.steam K id b).w (g.word x i)) + c := by
  simp [out,facet,batch,linear,h,total,word,
    Finset.sum_add_distrib,Fintype.sum_prod_type,add_assoc]
  rfl

variable {K}

/-- Register gas price bounded by length times single-copy
price bound: local pullback. -/
lemma reg_upper {x : ℝ} (paid : (g.steam K id b).price P ≤ x) :
    (g.reg K (total (I := I) (D := D) b)).price P ≤ (Fintype.card I * x : ℝ) := by
  have power := P.sector_tpi (fun _ : I => (g.steam K id b).isScore)
    (fun _ => (g.steam K id b).val)
  unfold Device.price
  refine le_trans (le_trans ?_ power.le) ?_
  · refine P.sector_le_of_pull (f := g.word)
      (fun _ _ _ h => (g.word_rel K _ b _ _ _).mp h)
      (fun y => g.word_val K _ b y) ?_
    intro y
    exact (g.word_score K _ b y 0 (by simp)).trans (add_zero _)
  · simp only [Finset.sum_const,Finset.card_univ]
    rw [←nsmul_eq_mul,EReal.coe_nsmul]
    exact nsmul_le_nsmul_right paid _

lemma total_linear (c : σ → ℝ) (m : Reg I D) :
    total (linear c) m = ∑ s, c s * D s := by
  simp only [total,linear, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [←Finset.mul_sum,←Nat.cast_sum]
  exact congrArg (fun n : ℕ => c s * n) (m s).total

/-- Histogram trial maps into register gas since center totals
constant. Thus register gas price bounded below by trial payoff
times length. Also account for uniform score shift. -/
lemma reg_lower (t : Trial (g.steam K id b).loc) (ht : t.Hist)
    (j : t.A) (nz : t.read (g.steam K id b).val j ≠ 0)
    (vec : σ → ℕ) (hv : ∀ s, ∑ i, (t.word j i).2.2 s = vec s)
    (c : ℝ) (p : Reg t.I vec → ℝ) (h : ∀ m, p m = total b m + c) :
    (t.payoff P (g.steam K id b).w (g.steam K id b).val j * t.len + c : ℝ)
      ≤ (g.reg K p).price P := by
  have sheets (a : t.A) : ∃ x : g.Page t.I vec, g.word x = t.word a := by
    apply g.page
    obtain ⟨e,he⟩ := ht a j g.core
    intro s
    rw [←hv s,←Equiv.sum_comp e (fun i => (t.word j i).2.2 s)]
    exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun ((he i).2.2 rfl) s
  choose f hf using sheets
  rw [Trial.payoff,div_mul_cancel₀ _ t.cast_len_pos.ne',add_assoc,
    ←P.sector_const_score t.M _ (fun e => nz (congrFun e j))]
  refine P.sector_le_of_pull (f := f) ?_ ?_ ?_
  · intro s a a' e
    apply (g.word_rel K p b _ _ _).mpr
    rw [hf,hf]
    exact fun i => t.loc i s e
  · intro a
    rw [g.word_val K p b,hf]; rfl
  · intro a
    rw [g.word_score K p b _ c (h _),hf,
      ht.flat (g.steam K id b).isScore j a]
    rfl

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Winder -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
open Aero Spool

variable {R α : Type}
variable (f : σ → R)

/-- Substitute row letters for gas variables. -/
def insertVars : MvPolynomial σ K →ₐ[K] Wires R K α :=
  aeval (fun i => y (f i))

variable [Finite α] (inj : Function.Injective f)
variable {Z : Set R} {x : Wires R K α}

include inj

private lemma echo_mono (d e : σ → ℕ) (u : Finset σ)
    (fresh : ∀ i ∈ u, f i ∉ Z) (hx : Uses Z x) :
    echo (x * ∏ i ∈ u, (y (f i)^d i * inv (f i)^e i)) =
      if (∀ i ∈ u, d i = e i) then echo x else 0 := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons i u hi ih =>
    have uses : Uses (Z ∪ f '' (u : Set σ))
        (x * ∏ j ∈ u, (y (f j)^d j * inv (f j)^e j)) := by
      refine Uses.mul (fun r h => hx r (fun e => h (.inl e))) ?_
      refine Finset.prod_induction _ _ (fun _ _ => Uses.mul) (uses_one _) (fun j hj => ?_)
      have mem : f j ∈ Z ∪ f '' (u : Set σ) := .inr ⟨j,hj,rfl⟩
      exact ((uses_y mem).pow _).mul ((uses_inv mem).pow _)
    have skip : f i ∉ Z ∪ f '' (u : Set σ) := by
      rintro (hit|⟨j,hj,eq⟩)
      · exact fresh i (by simp) hit
      · obtain rfl := inj eq; exact hi hj
    rw [Finset.prod_cons,mul_comm (_ * inv (f i)^_),←mul_assoc,
      echo_letter uses skip,Polynomial.coeff_X_pow]
    by_cases h : d i = e i
    · simpa [h] using ih (fun j hj => fresh j (by simp [hj]))
    · simp [h,Ne.symm h]

/-- Read coefficient by inverse powers with echo (total constant term). -/
lemma echo_mix (fresh : ∀ i, f i ∉ Z) (hx : Uses Z x)
    (e : σ →₀ ℕ) (p : MvPolynomial σ K) :
    echo (x * ((∏ i, inv (f i)^e i) * insertVars f p)) =
      echo x * p.coeff e := by
  have mon (d : σ →₀ ℕ) :
      echo (x * ((∏ i, inv (f i)^e i) * insertVars f (monomial d 1))) =
        echo x * (monomial d (1 : K)).coeff e := by
    rw [coeff_monomial,monomial_eq,map_one,one_mul,
      Finsupp.prod_fintype _ _ (by simp),map_prod]
    simp_rw [map_pow,insertVars,aeval_X]
    rw [mul_comm (∏ i, _),←Finset.prod_mul_distrib,
      echo_mono f inj _ _ _ (fun i _ => fresh i) hx]
    simp [Finsupp.ext_iff]
  rw [as_sum p,map_sum,coeff_sum,Finset.mul_sum,Finset.mul_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show monomial d (p.coeff d) = (p.coeff d) • monomial d 1 by
    rw [←map_smul,smul_eq_mul,mul_one],map_smul,
    mul_smul_comm,mul_smul_comm,map_smul,mon,coeff_smul,mul_smul_comm]

variable (g : Gas S σ) (P : Price W v)

/-- Taps on inverses, supplying reader. -/
def readerPorts : Rack (sectorMarket P) R α :=
  ∑ i, port P ⟨g.row.site,-g.row.score⟩ (inv (f i))

/-- On fresh variables, rack price adds gas price. By sector product
rule since echo on product factors into echo on old times reading new
(`echo_mix`). -/
theorem splice (fresh : ∀ i, f i ∉ Z)
    {a : Rack (sectorMarket P) R α} (ha : Wound Z a)
    (z : Asset (sectorMarket P) (MvPolynomial σ K)) :
    play (a + (g.readerPorts f P + issue (insertVars f) z)) =
      play a + run (g.out K) z := by
  obtain ⟨A,rfl,hA⟩ := ha
  obtain ⟨D,rfl⟩ := mint_surj _ z
  unfold readerPorts port
  rw [issue_mint,←mint_pi,←mint_prod,←mint_prod,play_mint,play_mint,
    run_mint,←(sectorMarket P).prod]
  exact (sectorMarket P).iso
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr
      Finsupp.equivFunOnFinite.symm (.refl _)))
    (fun _ _ _ h => ⟨h.1,fun e => Finsupp.ext (fun i => h.2.1 i e), h.2.2⟩)
    (fun u => echo_mix f inj fresh (hA u.1)
      (Finsupp.equivFunOnFinite.symm u.2.1) (D.val u.2.2))
    (fun _ => rfl)

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Long -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector Trial

variable {S X K : Type} [Field K] {L : Layout S X}
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

/-- As in `Trial.comp`, here without finiteness of the intermediate alphabet. -/
private def unfoldTrial {n : ℕ} [NeZero n] (t : Trial (L.pow n)) : Trial L where
  I := t.I × Fin n
  A := t.A
  M := t.M
  word a i := t.word a i.1 i.2
  loc i s _ _ h := t.loc i.1 s h i.2

/-- Long histogram trial beating any strict lower bound on sector
price. Test on a high power then unfold. -/
lemma long (P : Price W v) {T : X → K} {w : X → ℝ} (score : L.IsScore w)
    {x : ℝ} (hx : (x : EReal) < P.sector L w T) (N : ℕ) :
    ∃ (t : Trial L), N ≤ t.len ∧ t.Hist ∧
      ∃ a, t.read T a ≠ 0 ∧ x < t.payoff P w T a := by
  obtain ⟨y,lo,hi⟩ := EReal.exists_between_coe_real hx
  by_contra! short
  let n := N+1
  have gap : ((x*n : ℝ) : EReal) < n • P.sector L w T :=
    lt_of_lt_of_le (by
      rw [← EReal.coe_nsmul,nsmul_eq_mul,mul_comm (n:ℝ),EReal.coe_lt_coe_iff]
      exact mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.mp lo) (by unfold n; positivity))
      (nsmul_le_nsmul_right hi.le n)
  rw [← P.sector_tpow score] at gap
  refine gap.not_ge (P.sector_le_of_hist fun t hist a nz => EReal.coe_le_coe ?_)
  have read_eq : (unfoldTrial t).read T = t.read (tpow T n) :=
    funext fun _ => Fintype.prod_prod_type _
  have score_eq : (unfoldTrial t).score w a = t.score (fun z => ∑ i, w (z i)) a :=
    Fintype.sum_prod_type _
  have len_eq : (unfoldTrial t).len = t.len * n :=
    (Fintype.card_prod _ _).trans (congrArg (t.len * ·) (Fintype.card_fin n))
  have bound := short (unfoldTrial t)
    (by rw [len_eq]
        exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_left n t.len_pos))
    (fun i j s => by
      obtain ⟨e,he⟩ := hist i j s
      exact ⟨e.prodCongr (.refl _), fun k => he k.1 k.2⟩)
    a (by rwa [read_eq])
  unfold payoff at bound
  erw [read_eq,score_eq,div_le_iff₀ (unfoldTrial t).cast_len_pos,
    len_eq, Nat.cast_mul, mul_comm (t.len : ℝ), ← mul_assoc] at bound
  exact (div_le_iff₀ t.cast_len_pos).mpr bound

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Gas_Yield -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
variable (g : Gas S σ) (P : Price W v)

def shift (base : ℝ) (s : σ) (d : ℝ) (s' : σ) :=
  base + if s = s' then d else 0

/-- Monomial gas price, center list all monomials with linear scores. -/
def baseline (c : σ → ℝ) := (g.steam K id (linear c)).price P

lemma shift_total (base : ℝ) (s : σ) (d : ℝ) [Fintype I] {D : σ → ℕ}
    (m : Reg I D) :
    total (linear (shift base s d)) m =
      total (linear (fun _ => base)) m + d * D s := by
  simp [total_linear,shift,add_mul,Finset.sum_add_distrib]

/-- Many-copy trial data: register totals in center leg and price lower
bound valid even with uniform score addition r on register. -/
structure Round (base x : ℝ) where
  I : Type
  [fin : Fintype I]
  [nz : Nonempty I]
  D : σ → ℕ
  high (r : ℝ) (p : Reg I D → ℝ) :
    (∀ m, p m = total (linear (fun _ => base)) m + r) →
    (Fintype.card I * x + r : ℝ) < (g.reg K p).price P

instance {g : Gas S σ} {P : Price W v} {a b : ℝ} (x : g.Round P a b) : Fintype x.I := x.fin
instance {g : Gas S σ} {P : Price W v} {a b : ℝ} (x : g.Round P a b) : Nonempty x.I := x.nz

/-- From long histogram trial, which lives on one register. -/
lemma round {base x : ℝ} (hx : (x : EReal) < g.baseline P (fun _ => base)) (N : ℕ) :
    ∃ r : g.Round P base x, N ≤ Fintype.card r.I := by
  obtain ⟨t,len,ht,a,nz,gap⟩ := long P
    (g.steam K id (linear (fun _ => base))).isScore hx N
  refine ⟨{ I := t.I
            D s := ∑ i, (t.word a i).2.2 s
            high := ?_ }, len⟩
  intro c p h
  refine lt_of_lt_of_le ?_ (g.reg_lower P _ t ht a nz _ (fun _ => rfl) c p h)
  rw [EReal.coe_lt_coe_iff,add_lt_add_iff_right,mul_comm _ x]
  exact mul_lt_mul_of_pos_right gap t.cast_len_pos

variable {g P}
variable {base x : ℝ}

/-- Perturbing slot score bounds register total (d positive: upper
bound; d negative: lower bound). -/
lemma Round.slope (r : g.Round P base x) (s : σ) (d z : ℝ)
    (h : g.baseline P (shift base s d) ≤ (x + d*z : ℝ)) :
    d * r.D s < d * (Fintype.card r.I * z) := by
  have gap := (r.high _ _ (shift_total base s d)).trans_le (g.reg_upper P _ h)
  rwa [EReal.coe_lt_coe_iff, mul_add, add_lt_add_iff_left,mul_left_comm] at gap

/-- Linear scores plus monomial bonuses. -/
def boosted (base : ℝ) (bonus : (σ →₀ ℕ) → ℝ) (a : σ →₀ ℕ) :=
  linear (fun _ => base) a + bonus a

/-- Improved price bound with bonuses: get a register-average
bonus (less loss). Key: `flash` to uniformize register scores,
then `r.high` with that uniform score. -/
lemma Round.boost (r : g.Round P base x)
    (bonus : (σ →₀ ℕ) → ℝ) (b e : ℝ)
    (loss : ∀ m : Reg r.I r.D, Real.exp (-(e*Fintype.card r.I)) ≤ v (m.mult : K))
    (avg : ∀ i, b ≤ (∑ m : Reg r.I r.D, bonus (piece m i)) /
      Fintype.card (Reg r.I r.D)) :
    (x + (b-e) : ℝ) < (g.steam K id (boosted base bonus)).price P := by
  let gain := Fintype.card r.I * (b-e)
  let linearPart := ∑ s, base * r.D s
  by_contra! le
  refine (r.high gain (fun _ => linearPart + gain) (fun m => by rw [total_linear])).not_ge ?_
  rw [show Fintype.card r.I*x + gain = Fintype.card r.I*(x+(b-e)) from (mul_add ..).symm]
  refine g.flash P _ _ (g.reg_upper P _ le) loss ?_
  have split (m : Reg r.I r.D) : total (boosted base bonus) m =
      linearPart + ∑ i, bonus (piece m i) := by
    rw [←show total (linear (fun _ => base)) m = linearPart from total_linear _ _]
    simp [total,boosted,Finset.sum_add_distrib]
  have count : (Fintype.card (Reg r.I r.D) : ℝ) ≠ 0 := by positivity
  simp_rw [split]
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ, add_div,nsmul_eq_mul,mul_div_cancel_left₀ _ count,add_assoc,add_le_add_iff_left,
    Finset.sum_comm, Finset.sum_div]
  exact le_trans (show _ ≤ ∑ _ : r.I, b by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold gain
    exact le_of_eq (by ring)) (Finset.sum_le_sum fun i _ => avg i)

variable {F : Fleet}
variable (G : Gas S F.Slot) (P)
open Aero

/-- Center taps on variables and matrix-product outputs. -/
def pot (base : ℝ) (h : F.I → ℝ) :
    Asset (sectorMarket P) (MvPolynomial F.Slot K) :=
  (∑ s, port P ⟨G.core,base⟩ (X s)) +
    ∑ j, port P ⟨G.core,2*base+h j.1⟩ (F.quad K j)

/-- Price with walls, variables and quadratics tapped. -/
def gross (base : ℝ) (h : F.I → ℝ) :=
  run (G.out K) (G.walls P + G.pot P base h)

/-- Gross gas supplies polynomial witnesses with boosted scores;
degenerate to monomial gas at these scores by `lead`. -/
lemma gross_lower (base : ℝ) (h : F.I → ℝ) :
    (G.steam K id (boosted base (fun a => F.income h a))).price P ≤ G.gross P base h := by
  have sx := stock_sum (s := Finset.univ)
    (fun s : F.Slot => fun _ => stock_port P ⟨G.core,base⟩ (X s : MvPolynomial F.Slot K))
  have sz := stock_sum (s := Finset.univ)
    (fun j : F.Entry => fun _ => stock_port P ⟨G.core,2*base+h j.1⟩ (F.quad K j))
  let fuel := furnace G.core (sx.add sz)
  have var s : fuel.ok base (X s) := by
    refine le_trans ?_ (le_add_of_nonneg_right sz.pos)
    exact Finset.single_le_sum (fun s _ =>
      (stock_port P ⟨G.core,base⟩ (X s : MvPolynomial F.Slot K)).pos) (Finset.mem_univ s)
  have out j : fuel.ok (2*base+h j.1) (F.quad K j) := by
    refine le_trans ?_ (le_add_of_nonneg_left sx.pos)
    exact Finset.single_le_sum (fun j _ =>
      (stock_port P ⟨G.core,2*base+h j.1⟩ (F.quad K j)).pos) (Finset.mem_univ j)
  choose p lead fireable using F.witness fuel base h var out
  refine le_trans (G.lead P id p _ F.weight lead) ?_
  rw [scene_price]
  exact run_le_run _ (add_le_add le_rfl (fire (sx.add sz) _ _ fireable))

local instance (priority := high) (a b : F.Slot) : Decidable (a=b) := Classical.propDecidable _

/-- Gross price lower bound including bonus. Baseline estimate (`x`)
yields long round; shifted estimates (`upper`, `lower`) control
totals via `slope`. Thus `loss` applies to the register, and
`survey` puts register-average bonuses above any target strictly
below `T * payoff` (pick length depending on target).
Finish by `boost` and `gross_lower`. -/
theorem yield_est (R : F.Slot → ℝ) (q : ℝ) (wet : F.Wet R q)
    (T : ℝ) (pos : 0 < T) (high : ∀ s, 1/q ≤ T * R s)
    (h : F.I → ℝ) (hn : ∀ i, 0 ≤ h i)
    (base x : ℝ)
    (hx : (x : EReal) < G.baseline P (fun _ => base))
    (M : F.Slot → ℝ) (d : ℝ) (dp : 0 < d)
    (upper : ∀ s, G.baseline P (shift base s d) ≤ (x + d * M s : ℝ))
    (lower : ∀ s, G.baseline P (shift base s (-d)) ≤
      (x + (-d) * (T * R s + 1) : ℝ))
    (e : ℝ)
    (loss : ∀ (J : Type) [Fintype J] (D : F.Slot → ℕ),
      (∀ s, (D s : ℝ) ≤ M s * Fintype.card J) →
      ∀ m : Reg J D, Real.exp (-(e * Fintype.card J)) ≤ v (m.mult : K)) :
    (x + (T * F.payoff R q h - e) : ℝ) ≤ G.gross P base h := by
  by_contra! short
  obtain ⟨z,lo,hi⟩ := EReal.exists_between_coe_real short
  rw [EReal.coe_lt_coe_iff] at hi
  let b := z - x + e
  obtain ⟨N,survey⟩ := wet.survey pos high hn (show b < _ by unfold b; linarith)
  obtain ⟨r,len⟩ := G.round P hx N
  have small s : (r.D s : ℝ) ≤ M s * Fintype.card r.I := by
    rw [mul_comm]
    exact ((mul_lt_mul_iff_right₀ dp).mp (r.slope _ _ _ (upper s))).le
  have big s : Fintype.card r.I * (T * R s) + N ≤ (r.D s : ℝ) := by
    have gt := r.slope _ _ _ (lower s)
    rw [neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ dp,mul_add,mul_one] at gt
    exact le_trans (add_le_add le_rfl (Nat.cast_le.mpr len)) gt.le
  have earn := (r.boost (fun a => F.income h a) b e (loss r.I r.D small)
    (fun i => survey r.I i r.D big)).trans_le (G.gross_lower P base h)
  rw [show x + (b-e) = z by unfold b; ring] at earn
  exact lo.not_ge earn.le

end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Hoist_Forward -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set Filter Topology

variable {S : Scene} {p : Nat.Primes} {α : Type}

namespace Hoist

/-- Long uniform walls. -/
def Long (N : Word S (Cp p) α → ℝ) (t : ℝ) :=
  ∀ (F : Frame S) (U) (u : IsCell U), ∀ a : ℝ, a < 0 → (∀ q ∈ U, q.fst ≤ a) →
  ∀ f, (∀ i, ‖f i‖ ≤ 1) →
    N ((Word.leaf f).cut F U u) ≤ Real.exp (t*a)

/-- Limiting forwardness: ghost evaluation has to vanish after
projection strictly negative. -/
lemma easy {ι : Type} {l : Filter ι} [l.NeBot] {t : ι → ℝ}
    {N : ι → Word S (Cp p) α → ℝ} {w : World S p α}
    (up : Tendsto t l atTop)
    (lim : Tendsto N l (𝓝 w.N))
    (long : ∀ᶠ i in l, Long (N i) (t i)) :
    w.Forward := by
  rintro F U u ⟨a,ha,low⟩ f
  refine (w.proj_eq_zero_iff F u f).mpr (fun j => ?_)
  have pos := Model.scale_pos p j
  have neg := mul_neg_of_pos_of_neg pos ha
  refine le_antisymm (le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp lim _)
    (Real.tendsto_exp_atBot.comp (up.atTop_mul_const_of_neg neg)) ?_) (norm_nonneg _)
  refine long.mono (fun i h => h F _ _ _ neg ?_ _ (fun _ => W.norm_ghost_le ..))
  rintro _ ⟨q,hq,rfl⟩
  exact mul_le_mul_of_nonneg_left (low q hq).le pos.le

variable {K β : Type} [Field K] [NumberField K] [Finite β] [Nonempty β]
variable {H : Config.Costs S K} {v : FinEmb K p}

lemma long_wall (R : Arena H v)
    {c : Config S K β} {ts} (ok : Valid c ts)
    {z : β → α} (held : c.Holds (S.core 0) z)
    {t} (pos : 0 ≤ t) (wall : c.Holds (S.core (-t)) z) :
    Long (R.N c ts 0 ∘ Word.map z) t := by
  intro F U u a _ low f unit
  rw [← neg_neg (t*a)]
  refine R.wall ok 0 F (-t • F.H) _ (held.comp f) ?_ (fun _ => unit _) u _ ?_
  · simp [Frame.site,Frame.H,-neg_smul]
    exact wall.comp f
  · intro q hq
    rw [real_inner_smul_left,F.inner_H,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (low q hq) pos

end Hoist
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Hoist_Bool -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set Filter Topology

variable {S : Scene} {p : Nat.Primes} {α : Type}

namespace Hoist

variable (F : Frame S) (b : Band) {d ε : ℝ}
variable (ratio : b.b = p.val * b.a) (pos : 0 < d) (room : d*b.b ≤ Real.log p.val)

def lit (p : Nat.Primes) : Word S (Cp p) Bool := .leaf (fun z => if z then 1 else 0)

/-- Valuation target with slope `d` on one band. -/
def Lit (d : ℝ) (N : Word S (Cp p) Bool → ℝ) :=
  Meets N (lit p) F (F.slab b) (d * ·)

def Beam (N : Word S (Cp p) Bool → ℝ) (d ε : ℝ) (j : Band) :=
  N ((lit p).cut F (F.slab j) (F.slab_cell j)) ≤ Real.exp (ε - d*j.a)

def cast (z : Bool) : ℤ := if z then 1 else 0

open scoped Pointwise
include ratio pos room

/-- Propagation to any positive band by RC digit rule. -/
lemma beam [WAPI] (w : World S p Bool) (fw : w.Forward)
    (h : Lit F b d w.N) (j : Band) : Beam F w.N d 0 j := by
  rw [Beam,zero_sub]
  refine World.Rules.digit fw cast b.pos 1 F pos.le ?_ id ?_ j
  · change w.M.Clears F (strip b.a (p.val * b.a)) 1 0 d _
    rw [← ratio]
    intro U u sub a low
    rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
    · rw [w.M.wact.empty]
      exact W.deep_zero
    have lo (x) (hx : x ∈ U) : a ≤ d*x.fst := by simpa [mul_comm] using low x hx
    have le := (lo q hq).trans ((mul_le_mul_of_nonneg_left (sub hq).2.le pos.le).trans room)
    refine (W.deep_ghost (j := 0) (by simpa)).mpr (fun i hi => ?_)
    obtain rfl : i = 0 := by omega
    rw [Function.iterate_zero_apply, w.M.ghost_e F u,zpow_zero,one_mul,one_smul ℝ U,w.x.ghost_wval]
    simpa [cast,apply_ite,World.N,Model.Symbol.eval,lit] using h U sub u a lo
  · intro x y he
    have pos' : (1:ℤ) < p.val := by exact_mod_cast p.prop.one_lt
    have small (x) : 0 ≤ cast x ∧ cast x < p.val := by cases x <;> unfold cast <;> simp <;> omega
    rw [pow_one,Int.ModEq,Int.emod_eq_of_lt (small x).1 (small x).2,
      Int.emod_eq_of_lt (small y).1 (small y).2] at he
    cases x <;> cases y <;> first | rfl | simp [cast] at he

/-- Approximation for finite band list given long-wall hypotheses:
argue by contradiction and pass to limit world. -/
lemma lamp [WAPI] (model : ModelCompact S (Cp p))
    (bs : Finset Band) (he : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ N, Realizable.{1} N → Long N t → Lit (p := p) F b d N →
      ∀ j ∈ bs, Beam F N d ε j := by
  by_contra! bad
  choose N real long hit j mem miss using fun n : ℕ => bad n (by positivity)
  let l := Ultrafilter.of (atTop (α := ℕ))
  obtain ⟨Q,⟨M,x,e⟩,lim⟩ := (model Bool).ultrafilter_le_nhds (l.map N)
    (le_principal_iff.mpr (show ∀ᶠ n in (l : Filter ℕ), Realizable.{1} (N n) from
      Eventually.of_forall real))
  let w : World S p Bool := ⟨M,x⟩
  obtain rfl : w.N = Q := funext e
  change Tendsto N l (𝓝 w.N) at lim
  have fw : w.Forward := easy (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _))
    lim (Eventually.of_forall long)
  have h : Lit F b d w.N := fun U sub u a low =>
    le_of_tendsto' (tendsto_pi_nhds.mp lim _) (fun n => hit n U sub u a low)

  have ev : ∀ᶠ n in (l : Filter ℕ), ∀ i ∈ bs, Beam F (N n) d ε i := by
    refine (eventually_all_finset _).mpr fun i _ =>
      (tendsto_pi_nhds.mp lim _).eventually (ge_mem_nhds ?_)
    exact lt_of_le_of_lt (beam F b ratio pos room w fw h i)
      (Real.exp_lt_exp.mpr (by linarith))
  obtain ⟨n,hn⟩ := ev.exists
  exact miss n (hn _ (mem n))

variable {K : Type} [Field K] [NumberField K] {H : Config.Costs S K} {v : FinEmb K p}

/-- Read literal bit after meeting single-band valuation target,
given suitable wall behind. Crucially a finite wall suffices at any positive error. -/
lemma copy [WAPI] (R : Arena H v) (he : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ {α : Type} [Finite α] [Nonempty α] {c : Config S K α} {ts}, Valid c ts →
      ∀ {z : α → Bool}, c.Holds (S.core 0) z → c.Holds (S.core (-t)) z →
      Meets (R.N c ts 0) (.leaf (fun i => if z i then 1 else 0)) F (F.slab b) (d * ·) →
      R.cost (c + Config.record (S.core d) z) ts ≤ R.cost c ts + ε := by
  obtain ⟨bs,q⟩ := R.copy_bit F d ε pos he
  obtain ⟨t,ht,h⟩ := lamp F b ratio pos room R.compact bs he
  refine ⟨t,ht,fun ok _ held wall meet => ?_⟩
  have s := h _ (R.model ok held) (long_wall R ok held ht wall)
    (fun _ sub u _ low => meet _ sub u _ low)
  simpa only [zero_add] using q ok held s

end Hoist
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Price -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

/-- Aligned station, ambient mode and fixed vertical reads. The ordinary
deliberation takes place here; auxiliary taps are Configs. -/
structure Booth (C : Costs S K) (α : Type) where
  x : Station C α
  v : Option (FinPlace K)
  lab : Lab C (flavor v) (ports S v)
  t : Test (ports S v) α

namespace Booth

variable (b : Booth C α)

abbrev R := b.x.reel
abbrev L := b.lab

def raw (a : Config S K α) (s : Clock) :=
  b.L.meter 0 (b.R.trial a s).cfg b.R.port b.t - (b.R.shot s).q

/-- Not subtracting station baseline (at zero `t` agrees with reel price on good configs). -/
def q (a : Config S K α) := limUnder Clock.horizon (b.raw a)

variable {a u : Config S K α}

lemma plug (h : a.Good) {s : Clock} (hs : 0 ≤ s) :
    Plug 0 (b.R.trial a s).cfg b.R.port :=
  ⟨b.x.ready.roll.trial_valid h hs, (b.x.ready.ported hs).add⟩

lemma raw_plain (h : a.Good) (ht : tape b.t = 0) :
    Tendsto (b.raw a) Clock.horizon
      (𝓝 (b.R.price (flavor b.v) (a + manifest S K b.t))) := by
  refine (b.x.ready.roll.tendsto _ (h.add (good_manifest _ _ _))).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [raw, Lab.meter_plain _ (b.plug h hs) ht, stage, Shot.bill,
    Reel.trial_cfg, Reel.trial_cfg, Reel.trial_q, map_add, add_assoc]

lemma plain (h : a.Good) (ht : tape b.t = 0) :
    b.q a = b.R.price (flavor b.v) (a + manifest S K b.t) :=
  (b.raw_plain h ht).limUnder_eq

lemma bounds : ∃ t, tape t = 0 ∧ ∀ {a : Config S K α}, a.Good →
    ({b with t := 0}).raw a ≤ᶠ[Clock.horizon] b.raw a ∧
    b.raw a ≤ᶠ[Clock.horizon] ({b with t}).raw a := by
  obtain ⟨t,ht,g⟩ := b.L.meter_majorant (Ω := b.x.Ω) b.t
  refine ⟨t,ht,fun h => ⟨?_,?_⟩⟩
  · filter_upwards [Clock.eventually_ge 0] with s hs
    exact sub_le_sub (by simpa using b.L.meter_add (b.plug h hs) 0 b.t) le_rfl
  · filter_upwards [Clock.eventually_ge 0] with s hs
    exact sub_le_sub (by simpa using g (b.plug h hs) 0) le_rfl

lemma tendsto (h : a.Good) : Tendsto (b.raw a) Clock.horizon (𝓝 (b.q a)) := by
  obtain ⟨t,ht,g⟩ := b.bounds
  have lo := ({b with t := 0}).raw_plain h (map_zero _)
  have hi := ({b with t}).raw_plain h ht
  have ev := ((g h).1.and (g h).2).and
    ((lo.eventually (le_mem_nhds (sub_lt_self _ one_pos))).and
      (hi.eventually (ge_mem_nhds (lt_add_of_pos_right _ one_pos))))
  have light : Clock.Light (b.raw a) :=
    b.x.ready.roll.light.map fun shot =>
      b.L.meter 0 (shot.cfg + pull b.R.port a) b.R.port b.t - shot.q
  obtain ⟨_,_,k⟩ := light.compact isCompact_Icc (ev.mono (fun _ h => ⟨le_trans h.2.1 h.1.1,
    le_trans h.1.2 h.2.2⟩))
  rwa [q,k.limUnder_eq]

lemma cold_bound :
    ∃ u : Config S K α, u.Good ∧ ∀ {a}, a.Good →
      b.q a ≤ b.R.price .cold (a + u) := by
  obtain ⟨t,ht,g⟩ := b.bounds
  refine ⟨manifest S K t,good_manifest _ _ _,fun {a} h => ?_⟩
  apply (le_of_tendsto_of_tendsto (b.tendsto h) (({b with t}).raw_plain h ht) (g h).2).trans
  suffices ∀ v, b.R.price (flavor v) (a + manifest S K t) ≤ b.R.price .cold (a + manifest S K t)
    from this _
  rintro (_ | v)
  · exact le_rfl
  · exact b.x.ready.roll.fin_le _ (h.add (good_manifest _ _ _))

lemma mono (h : a.Good) (g : u.Good) : b.q a ≤ b.q (a + u) := by
  refine le_of_tendsto_of_tendsto (b.tendsto h) (b.tendsto (h.add g)) ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  refine sub_le_sub ?_ le_rfl
  rw [Lab.meter,Lab.meter]
  rw [show stage _ b.R.port b.t =
      stage (b.R.trial a s).cfg b.R.port b.t + pull b.R.port u from
      show stage (b.R.trial (a+u) s).cfg .. = _ by
      simp only [stage,Reel.trial_cfg,map_add]; abel]
  exact b.L.mono_cfg (((b.plug h hs).stage _).legit _) ((good_pull _).mpr g)

lemma free (h : a.Good) {p : S.Site} {f : α → A}
    (g : a.Holds p f ∨ p = 0) : b.q (a + record p f) = b.q a := by
  refine tendsto_nhds_unique (b.tendsto (h.add good_record)) ((b.tendsto h).congr' ?_)
  filter_upwards [Clock.eventually_ge 0] with s hs
  have gp : (b.R.trial a s).cfg.Holds p (f ∘ b.R.port) := by
    rcases g with g|rfl
    · exact (g.pull _).add_left
    · exact (b.x.ready.ported hs).add.comp f
  rw [raw,raw,Lab.meter,Lab.meter,
    show stage (b.R.trial (a+record p f) s).cfg b.R.port b.t =
      stage (b.R.trial a s).cfg b.R.port b.t + record p (f ∘ b.R.port) by
      rw [stage,stage,Reel.trial_cfg,Reel.trial_cfg,map_add,pull_record]
      abel,
    b.L.free (((b.plug h hs).stage _).legit _) gp.add]

lemma convex {z : Config S K α} (h : a.Good) (g : u.Good)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (m : Mix t a u z) :
    b.q z ≤ (1-t) * b.q a + t * b.q u := by
  have r := m.good ht h g
  refine le_of_tendsto_of_tendsto (b.tendsto r)
    (((b.tendsto h).const_mul _).add ((b.tendsto g).const_mul _)) ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  have he := b.L.convex (((b.plug h hs).stage b.t).legit (tape b.t))
    (((b.plug g hs).stage b.t).legit (tape b.t)) (((b.plug r hs).stage b.t).legit (tape b.t)) ht
    (.add (.add (.refl _) (m.pull _)) (.refl _)) (.refl _)
  unfold raw Lab.meter
  linarith only [he]

lemma pay_vertical (y : Exact α) :
    b.L.pay b.R (widen y + b.t) =
    b.q (manifest S K y) - b.R.price (flavor b.v) 0 := by
  have h : b.q (manifest S K y + send 0 id) = b.q (manifest S K y) :=
    b.free (good_manifest _ _ _) (.inr (by simp))
  rw [Lab.pay_eq _ b.x.ready.run (b.x.ready.anchor le_rfl), ← h, add_comm _ (send ..)]
  congr 1
  unfold Lab.mount q
  congr 1
  funext s
  rw [Lab.raw,raw,Lab.meter_add_plain _ (widen_tape ..),stage,widen_manifest,Reel.trial_cfg,
    map_add,pull_send,Function.id_comp,add_assoc]

end Booth
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Solo -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

open Wind
variable {ι : Type} [Fintype ι]

variable (a : Chart S ι) (f : α → A)

abbrev tap (a : Chart S ι) (f : α → A) (p : Face ι) : Config S K α :=
  record (here a p) f

section
omit [NumberField K]

lemma scale_tap {s : ℝ} (hs : 0 ≤ s) (p) :
    scale s (tap (K := K) a f p) = tap a f (s • p) := by
  rw [tap,tap,scale_record,here,here,map_smul,a.site_smul hs]

lemma mix_tap {s : ℝ} (p q : Face ι) :
    Mix s (tap (K := K) a f p) (tap a f q) (tap a f ((1-s) • p + s • q)) := by
  simp only [tap,here,map_add,map_smul]
  exact .record _ (.apt ..)

lemma push_tap (p q : Face ι) :
    Push (tap (K := K) a f p) (tap a f q) (tap a f (p+q)) := by
  intro s hs
  have hp := sub_pos.mpr hs.2
  rw [scale_tap _ _ (inv_pos.mpr hp).le, scale_tap _ _ (inv_pos.mpr hs.1).le,
    show p+q = (1-s) • ((1-s)⁻¹ • p) + s • (s⁻¹ • q) by
      rw [smul_inv_smul₀ hp.ne',smul_inv_smul₀ hs.1.ne']]
  exact mix_tap ..

end

def solo (x : Station C α) (a : Chart S ι) (f : α → A) (p : Face ι) :=
  x.reel.price .cold (tap a f p)

variable (x : Station C α)

lemma solo_nonneg (p) : 0 ≤ solo x a f p := x.ready.roll.nonneg good_record

lemma solo_smul {s : ℝ} (hs : 0 ≤ s) (p) :
    solo x a f (s • p) = s * solo x a f p := by
  rw [solo, ← scale_tap _ _ hs,x.ready.scale good_record hs,solo]

lemma solo_zero : solo x a f 0 = 0 := by simpa using solo_smul a f x le_rfl 0

lemma solo_recede {u : Config S K α} (hu : u.Good) (p r : Face ι) :
    x.reel.price .cold (tap a f (p+r) + u) ≤
      x.reel.price .cold (tap a f p + u) + solo x a f r := by
  have h := x.ready.price_push .cold (good_record.add hu)
    (good_record.add (good_collapse u)) ((push_tap a f p r).add (.stationary u))
  rw [x.ready.roll.collapse x.ready.ported good_record] at h
  exact h

lemma Booth.recede (b : Booth C α) {u : Config S K α} (hu : u.Good) (p r : Face ι) :
    b.q (u + tap a f (p+r)) ≤ b.q (u + tap a f p) + solo b.x a f r := by
  obtain ⟨v,hv,h⟩ := b.cold_bound
  let c := b.R.price .cold (tap a f p + (u+v))
  let q := b.q (u + tap a f p)
  have t : Tendsto (fun s : ℝ => (1-s)*q + (s*c + solo b.x a f r)) (𝓝[>] 0)
      (𝓝 (q + solo b.x a f r)) := by
    have j : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((j.const_sub 1).mul_const q).add ((j.mul_const c).add_const (solo b.x a f r))
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have m := mix_tap (K := K) (s := s) a f p (p + s⁻¹ • r)
  rw [smul_add,smul_inv_smul₀ hs.1.ne', ← add_assoc, ← add_smul,sub_add_cancel,one_smul] at m
  apply (b.convex (hu.add good_record) (hu.add good_record)
    ⟨hs.1.le,hs.2.le⟩ (.add (.refl _) m)).trans
  refine add_le_add le_rfl ?_
  rw [show s*c + solo b.x a f r = s*(c + s⁻¹ * solo b.x a f r) by
    rw [mul_add, mul_inv_cancel_left₀ hs.1.ne']]
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  apply (h (hu.add good_record)).trans
  rw [add_comm u, add_assoc, ← solo_smul _ _ _ (inv_pos.mpr hs.1).le]
  exact solo_recede _ _ _ (hu.add hv) _ _

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Offer -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

open Wind
variable {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {b : Booth C α} {u v w : Config S K α} {c d : ℝ}

/-- Recovering an auxiliary test from the background. If charging c,
may use the entire test arbitrarily often in subsequent steps. -/
structure Offer (b : Booth C α) (u v : Config S K α) (c : ℝ) : Prop where
  good : v.Good
  le {z} : (u + z).Good → b.q (u + z + v) ≤ b.q (u + z) + c

namespace Offer

lemma weaken (h : Offer b u v c) (le : c ≤ d) : Offer b u v d :=
  ⟨h.good, fun {_} hz => (h.le hz).trans (by gcongr)⟩

lemma zero : Offer b u 0 0 := ⟨good_zero, by simp⟩

lemma shift (h : Offer b u v c) : Offer b (u+w) v c :=
  ⟨h.good, fun {_} hz => by rw [add_assoc u w] at hz ⊢; exact h.le hz⟩

lemma step (h : Offer b u v c) (g : Offer b (u+v) w d) : Offer b u (v+w) (c+d) := by
  refine ⟨h.good.add g.good, fun {_} hz => ?_⟩
  have hzv := hz.add h.good
  rw [add_right_comm] at hzv
  have t := g.le hzv
  rw [add_right_comm u v] at t
  rw [← add_assoc, ← add_assoc]
  exact t.trans (by gcongr; exact h.le hz)

lemma add (h : Offer b u v c) (g : Offer b u w d) : Offer b u (v+w) (c+d) :=
  h.step g.shift

lemma then_offer (h : Offer b u v c) (g : Offer b (u+v) w d) : Offer b u w (c+d) := by
  refine ⟨g.good, fun {_} hz => le_trans ?_ ((h.step g).le hz)⟩
  rw [add_comm v w, ← add_assoc]
  exact b.mono (hz.add g.good) h.good

lemma sum {i : Type*} (s : Finset i) (v : i → Config S K α) (c : i → ℝ)
    (h : ∀ j ∈ s, Offer b u (v j) (c j)) : Offer b u (∑ j ∈ s, v j) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | insert j s js ih =>
    rw [Finset.sum_insert js,Finset.sum_insert js]
    exact (h j (Finset.mem_insert_self ..)).add (ih (fun _ m => h _ (Finset.mem_insert_of_mem m)))

lemma cost (h : Offer b u v c) (hu : u.Good) : b.q (u+v) ≤ b.q u + c := by
  simpa using h.le (z := 0) (by simpa)

lemma of_le_all (h : ∀ d > c, Offer b u v d) : Offer b u v c := by
  refine ⟨(h _ (lt_add_of_pos_right _ one_pos)).good, fun {_} hz =>
    sub_le_iff_le_add'.mp (le_of_forall_gt_imp_ge_of_dense (fun d hd =>
      sub_le_iff_le_add'.mpr ((h d hd).le hz)))⟩

lemma read {p : S.Site} (h : u.Holds p f) : Offer b u (record p f) 0 :=
  ⟨good_record, fun {_} hz => by rw [b.free hz (.inl h.add),add_zero]⟩

lemma base : Offer b u (tap a f 0) 0 :=
  ⟨good_record, fun {_} hz => by
    rw [tap, b.free hz (.inr (by simp [here])),add_zero]⟩

lemma fetch {p : S.Site} (h : Offer b u v c) (j : v.Holds p f) :
    Offer b u (record p f) c :=
  (h.then_offer (read j.add_left)).weaken (by simp)

lemma by_eq {p : S.Site} (h : Offer b u (record p f) c)
    (j : ∀ x y, f x = f y → g x = g y) : Offer b u (record p g) c :=
  h.fetch fun x y k => j x y (holds_record k)

lemma fetch₂ {p : S.Site} (h : Offer b u (record p f) c)
    (j : Offer b u (record p g) d) {k : α → D}
    (r : ∀ x y, f x = f y → g x = g y → k x = k y) :
    Offer b u (record p k) (c+d) :=
  (h.add j).fetch fun x y s => r x y (holds_record.add s) (holds_record.add_left s)

lemma copy (h : Offer b u (tap a f p) c) (q) :
    Offer b u (tap a f q) (c + solo b.x a f (q-p)) := by
  refine ⟨good_record, fun {_} hz => ?_⟩
  have k := b.recede a f hz p (q-p)
  rw [add_sub_cancel] at k
  rw [← add_assoc]
  exact k.trans (by gcongr; exact h.le hz)

end Offer

abbrev Knows (b : Booth C α) (u : Config S K α) (a : Chart S ι) (f : α → A) (p : Face ι) :=
  Offer b u (tap a f p) 0

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Type -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

open Wind
variable {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {x : Station C α} {b : Booth C α} {u : Config S K α}
variable {k l : Sector ι}

/-- Ordinary station typing. -/
def Hue (a : Chart S ι) (x : Station C α) (k : Sector ι) (f : α → A) : Prop :=
  ∀ p : Face ι, (∀ s ∈ k, p (dir s) ≤ 0) → solo x a f p = 0

def cold (x : Station C α) : Booth C α :=
  ⟨x,none,simpleLab C _,0⟩

lemma cold_q (x : Station C α) (h : u.Good) :
    (cold x).q u = x.reel.price .cold u := by
  have e := (cold x).plain h (map_zero _)
  rw [show (cold x).t = 0 from rfl, map_zero, add_zero] at e
  exact e

lemma Offer.cold {c : ℝ} (h : Offer (cold x) 0 u c) :
    x.reel.price .cold u ≤ c := by
  have t := h.cost good_zero
  rwa [zero_add,cold_q _ h.good,cold_q _ good_zero,x.ready.roll.cold_zero,zero_add] at t

lemma Offer.move {c : ℝ} (h : Offer b u (tap a f p) c) (hf : Hue a b.x k f)
    (hle : ∀ s ∈ k, q (dir s) ≤ p (dir s)) : Offer b u (tap a f q) c := by
  have z := hf (q-p) (fun s m => sub_nonpos.mpr (hle s m))
  simpa [z] using h.copy q

namespace Hue

lemma mono (h : Hue a x k f) (hle : k ≤ l) : Hue a x l f :=
  fun p hp => h p fun s m => hp s (hle m)

lemma knows (h : Hue a b.x k f) (hle : ∀ s ∈ k, p (dir s) ≤ 0) : Knows b u a f p :=
  Offer.base.move h hle

lemma knowsCold (h : Hue a x k f) (hle : ∀ s ∈ k, p (dir s) ≤ 0) :
    Knows (cold x) u a f p :=
  h.knows hle

lemma make (h : ∀ p : Face ι, (∀ s ∈ k, p (dir s) ≤ 0) → Knows (cold x) 0 a f p) :
    Hue a x k f := fun p hp => le_antisymm (h p hp).cold (solo_nonneg ..)

lemma const (h : ∀ y z, f y = f z) : Hue a x k f :=
  make fun _ _ => Offer.read fun y z _ => h y z

lemma by_eq (h : Hue a x k f) (e : ∀ y z, f y = f z → g y = g z) :
    Hue a x k g :=
  make fun _ r => (h.knowsCold r).by_eq e

lemma by_pair {d : α → D} (h : Hue a x k f) (j : Hue a x k g)
    (e : ∀ y z, f y = f z → g y = g z → d y = d z) : Hue a x k d :=
  make fun _ r => ((h.knowsCold r).fetch₂ (j.knowsCold r) e).weaken (by simp)

lemma add [Add A] {g : α → A} (h : Hue a x k f) (j : Hue a x k g) :
    Hue a x k (f + g) :=
  h.by_pair j (fun _ _ => congrArg₂ (·+·))

lemma sub [Sub A] {g : α → A} (h : Hue a x k f) (j : Hue a x k g) :
    Hue a x k (f - g) :=
  h.by_pair j (fun _ _ => congrArg₂ (·-·))

lemma by_pi {I : Type} [Finite I] {V : I → Type} (z : ∀ i, α → V i)
    (h : ∀ i, Hue a x k (z i)) (e : ∀ y y', (∀ i, z i y = z i y') → f y = f y') :
    Hue a x k f := by
  refine make fun p hp => ?_
  let := Fintype.ofFinite I
  have t := Offer.sum Finset.univ (fun i => tap a (z i) p) (fun _ => 0)
    (fun i _ => (h i).knowsCold (u := 0) hp)
  simp only [Finset.sum_const_zero] at t
  exact t.fetch fun y y' hloc => e y y' fun i =>
    holds_sum (Finset.mem_univ i) holds_record hloc

lemma pi {I : Type} [Finite I] {V : I → Type} {z : α → ∀ i, V i}
    (h : ∀ i, Hue a x k (fun y => z y i)) : Hue a x k z :=
  by_pi _ h fun _ _ => funext

end Hue
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Copy -/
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

private lemma offer_copy (x : Station C α) {P Q : Finset (Space ι)}
    (ne : P.Nonempty) (sub : P ⊆ Q)
    (h : ∀ y ∈ P, u.Holds (a.site y) f) :
    Offer (cold x) u (∑ y ∈ Q, record (a.site y) f)
      ((gwidth Q - gwidth P) * rangeLog f) := by
  have G : (∑ y ∈ Q, record (K := K) (a.site y) f).Good :=
    (good_sum ..).mpr fun _ _ => good_record
  refine ⟨G, fun {z} gz => ?_⟩
  rw [cold_q _ (gz.add G),cold_q _ gz]
  apply le_of_tendsto_of_tendsto (x.ready.roll.tendsto _ (gz.add G))
    ((x.ready.roll.tendsto _ gz).add_const _)
  filter_upwards [Clock.eventually_ge 0] with t ht
  have cp := C.copy .cold (x.ready.trial_valid gz ht) a ne sub
    (f := f ∘ x.reel.port) (fun y m => by
      rw [Reel.trial_cfg]
      exact ((h y m).add.pull _).add_left)
  rw [rangeLog_comp _ x.ready.onto] at cp
  simp only [Shot.bill, Reel.trial_q, sub_add_eq_add_sub]
  apply sub_le_sub_right
  simpa only [Reel.trial_cfg, map_add, map_sum, pull_record, add_assoc] using cp

lemma Offer.close {v : Config S K α} {c : ℝ} {I : Type*} {L : Filter I} [L.NeBot]
    {g : I → ℝ} (t : Tendsto g L (𝓝 c)) (h : ∀ᶠ i in L, Offer b u v (g i)) :
    Offer b u v c := by
  refine .of_le_all fun d hd => ?_
  obtain ⟨_,o,e⟩ := (h.and (t.eventually (gt_mem_nhds hd))).exists
  exact o.weaken e.le

/-- Cold-copying increment given other free taps. Assumes only zero solo
on faces. -/
lemma offer_sharp {U V : Finset (Face ι)}
    (h : ∀ r ∈ k.faces, solo x a f r = 0)
    (ne : U.Nonempty) (sub : U ⊆ V) (mem : p ∈ V)
    (paid : ∀ q ∈ U, Knows (cold x) u a f q) :
    Offer (cold x) u (tap a f p)
      ((∫ s in k.carrier, faceTop V (dir s) - faceTop U (dir s) ∂angular ι) *
        rangeLog f) := by
  apply Offer.close ((width_limit k ne sub).mul_const _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e : Offer (cold x) u (∑ y ∈ camp k t U, record (a.site y) f) 0 := by
    refine (Offer.sum _ _ (fun _ => 0) ?_).weaken (by simp)
    intro y m
    simp only [camp, Sector.normals, Finset.mem_union, Finset.mem_image] at m
    rcases m with ⟨_, ⟨q,m,rfl⟩, rfl⟩ | ⟨q,m,rfl⟩
    · rw [← map_smul]
      refine (Offer.base.copy (a := a) (t • q)).weaken ?_
      change 0 + solo x _ _ _ ≤ _
      rw [zero_add,sub_zero,solo_smul _ _ _ ht,h _ m,mul_zero]
    · exact paid _ m
  have m : dual ι p ∈ camp k t V :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)
  have j := e.then_offer (offer_copy x (a := a) (f := f) (camp_nonempty ..)
    (show camp k t U ⊆ camp k t V by unfold camp; gcongr)
    (fun _ m => (holds_sum m holds_record).add_left))
  exact (j.fetch (holds_sum m holds_record)).weaken (by simp)

/-- Positive-part angular integral. -/
def rise (k : Sector ι) (p : Face ι) :=
  ∫ s in k.carrier, max (p (dir s)) 0 ∂angular ι

lemma solo_le_rise (h : ∀ r ∈ k.faces, solo x a f r = 0) (p) :
    solo x a f p ≤ rise k p * rangeLog f := by
  have e := (offer_sharp h (Finset.singleton_nonempty 0)
    (Finset.subset_insert p _) (Finset.mem_insert_self ..)
    (u := 0) (by simpa using Offer.base)).cold
  simp only [faceTop_sup (Finset.singleton_nonempty _),
    faceTop_sup (Finset.insert_nonempty ..),
    Finset.sup'_insert (Finset.singleton_nonempty _),
    Finset.sup'_singleton, zero_apply, sub_zero] at e
  exact e

lemma Hue.faces (h : Hue a x k f) : ∀ r ∈ k.faces, solo x a f r = 0 :=
  fun r m => h _ (fun _ s => Sector.mem_iff_faces.mp s r m)

lemma Hue.solo_le_rise (h : Hue a x k f) (p) :
    solo x a f p ≤ rise k p * rangeLog f :=
  ANG.solo_le_rise h.faces p

lemma Hue.of_faces (h : ∀ r ∈ k.faces, solo x a f r = 0) : Hue a x k f := by
  intro p hp
  have e : rise k p = 0 := by
    rw [rise,setIntegral_congr_fun k.compact.measurableSet
      (g := fun _ => 0) (fun s m => max_eq_right (hp s m)),integral_zero]
  exact le_antisymm ((ANG.solo_le_rise h p).trans (by rw [e,zero_mul])) (solo_nonneg ..)

lemma rise_vert (k : Sector ι) : rise k (coord none) = k.mass := by
  simp [rise, Sector.mass]
  rfl

lemma vert_solo (a : Chart S ι) (x : Station C α) (f : α → A) :
    solo x a f (coord none) = x.reel.H f := by
  rw [solo,tap,← one_smul ℝ (coord none),here_vertical]
  rfl

lemma Hue.capacity (h : Hue a x k f) :
    x.reel.H f ≤ k.mass * rangeLog f := by
  simpa [vert_solo,rise_vert] using h.solo_le_rise (coord none)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Rise -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory.Proof Wind
open ProbabilityTheory MeasureTheory

variable {ι : Type} [Fintype ι] {k : Sector ι} {f : Face ι}

private lemma int (f : Face ι) : Integrable (fun p => |f (mom ι p)|) (stdGaussian (Space ι)) := by
  simpa only [dual_inner] using (Gaussian.integ (dual ι f)).abs

private lemma fee (f : Face ι) :
    rootTau * (∫ p, |f (mom ι p)| ∂(stdGaussian (Space ι))) = 2 * ‖dual ι f‖ := by
  simpa only [dual_inner,rootTau] using Gaussian.abs_projection (dual ι f)

private lemma compare (h : Space ι → ℝ) (hi : Integrable h (stdGaussian (Space ι))) (h0 : ∀ p, 0 ≤ h p)
    (hf : ∀ p, mom ι p ∈ k.cone → f (mom ι p) ≤ h p) :
    rise k f ≤ rootTau * (∫ p, h p ∂(stdGaussian (Space ι))) := by
  apply le_trans (tilt_homogeneous k (fun p => max (f p) 0) (by fun_prop)
    (fun _ => le_max_right ..)
    (fun p r hr => by simp [mul_max_of_nonneg _ _ hr])).le
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ hi ?_) rootTau_pos.le
  · exact .of_forall fun p => Set.indicator_nonneg (fun _ _ => le_max_right ..) _
  · filter_upwards with p
    have nn := h0 p
    by_cases m : mom ι p ∈ k.cone
    · simpa [m] using max_le (hf p m) nn
    · simpa [m]

lemma rise_nonneg (k : Sector ι) (f : Face ι) : 0 ≤ rise k f :=
  integral_nonneg fun _ => le_max_right ..

lemma rise_le (k : Sector ι) (f : Face ι) : rise k f ≤ 2 * ‖dual ι f‖ :=
  (compare _ (int f) (fun _ => abs_nonneg _) (fun _ _ => le_abs_self _)).trans (fee f).le

lemma rise_quadratic (m : k.carrier ⊆ side f) (g : Face ι) :
    ‖dual ι f‖ * rise k (f+g) ≤ 2 * ‖dual ι g‖^2 := by
  let h (p : Space ι) :=
    |(f+g) (mom ι p)| + |(f-g) (mom ι p)| - (|f (mom ι p)| + |f (mom ι p)|)
  have r : rise k (f+g) ≤ rootTau * ∫ p, h p ∂(stdGaussian (Space ι)) := by
    apply compare
    · exact ((int _).add (int _)).sub ((int _).add (int _))
    · intro p
      simp only [h, add_apply, sub_apply]
      generalize f (mom ι p) = a
      generalize g (mom ι p) = b
      grind
    · intro p mp
      have e : f (mom ι p) ≤ 0 := by
        obtain ⟨t,t0,x,mx,w⟩ := mp
        rw [w,map_smul]
        exact mul_nonpos_of_nonneg_of_nonpos t0 (m mx)
      simp only [h, add_apply, sub_apply, abs_of_nonpos e]
      generalize f (mom ι p) = a
      generalize g (mom ι p) = b
      grind
  apply (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans
  unfold h
  rw [integral_sub,integral_add (int _) (int _),integral_add (int _) (int _),
    mul_sub rootTau,mul_add rootTau,mul_add rootTau, fee,fee,fee,map_add,map_sub]
  · generalize dual ι f = a
    generalize dual ι g = b
    nlinarith only [sq_nonneg (‖a+b‖ - ‖a‖), sq_nonneg (‖a-b‖ - ‖a‖),
      parallelogram_law_with_norm ℝ a b]
  · exact (int _).add (int _)
  · exact (int _).add (int _)
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Cells -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

variable {U V : Set (Space ι)}

/-- Finite-cut slab selection. -/
lemma or_inside (c : IsCell U) (F : Finset (Face ι)) (b : ℝ)
    (ne : 0 ∉ F) (ok : 0 ∈ U → b ≠ 0)
    (P : Set (Space ι) → Prop)
    (split : ∀ ⦃V x r⦄, V ⊆ U → IsCut V x r →
      P (V ∩ half x r) → P (V ∩ half (-x) (-r)) → P V)
    (outer : ∀ V, V ⊆ U → IsCell V →
      ∀ f ∈ F, (∀ q ∈ V, b < f (mom ι q)) → P V)
    (inner : ∀ V, V ⊆ U → IsCell V →
      (∀ q ∈ V, ∀ f ∈ F, f (mom ι q) < b) → P V) :
    P U := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty => exact inner U le_rfl c (by simp)
  | @insert f F n ih =>
    simp only [Finset.mem_insert,not_or] at ne
    have m : IsCut U (dual ι f) b := ⟨c,by simpa using (Ne.symm ne.1),ok⟩
    refine split le_rfl m ?_ ?_
    · refine ih m.left ne.2 (fun x => ok x.1)
        (fun _ _ _ s => split (s.trans Set.inter_subset_left))
        (fun _ s cv _ g => outer _ (s.trans Set.inter_subset_left) cv _ (Finset.mem_insert_of_mem g))
        (fun _ s cv h => inner _ (s.trans Set.inter_subset_left) cv (fun q mq g mg => ?_))
      rcases Finset.mem_insert.mp mg with e|mg
      · rw [e, ← dual_inner]; exact (s mq).2
      exact h _ mq _ mg
    · exact outer _ Set.inter_subset_left m.flip.left f (by simp) fun q h => by
        rw [← dual_inner]
        simpa only [mem_half,inner_neg_left,neg_lt_neg_iff] using h.2

lemma or_cone (c : IsCell U) (k : Sector ι) (away : 0 ∉ U)
    (P : Set (Space ι) → Prop)
    (split : ∀ ⦃V x r⦄, V ⊆ U → IsCut V x r →
      P (V ∩ half x r) → P (V ∩ half (-x) (-r)) → P V)
    (outer : ∀ V, V ⊆ U → IsCell V →
      ∀ f ∈ k.faces, (∀ q ∈ V, 0 < f (mom ι q)) → P V)
    (inner : ∀ V, V ⊆ U → IsCell V →
      (∀ q ∈ V, mom ι q ∈ interior k.cone) → P V) : P U :=
  or_inside c k.faces 0 k.zero_notMem_faces (fun h => False.elim (away h)) P split outer
    (fun V s c h => inner V s c fun q m => Sector.interior_cone_faces.mpr (h q m))
variable (w : World S p α) (F : Frame S) {U : Set F.M} {x : F.M} {r : ℝ}

lemma proj_cut (h : IsCut U x r) (f : α → Ainf p) :
    w.proj F (U ∩ half x r) f + w.proj F (U ∩ half (-x) (-r)) f = w.proj F U f :=
  w.M.wact.cut F h _

lemma oe_cut (h : IsCut U x r) (f : α → 𝓞 K) :
    w.M.oe F U (w.signal f) = w.M.oe F (U ∩ half x r) (w.signal f) +
      w.M.oe F (U ∩ half (-x) (-r)) (w.signal f) := by
  apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
  intro i
  rw [map_add,w.M.coord_oe,w.M.coord_oe,w.M.coord_oe,w.M.wact.cut F h]

lemma tag_cut (h : IsCut U x r) {f : α → 𝓞 K} {v : FinEmb K p} {n}
    (l : w.Tag F (U ∩ half x r) v n f)
    (e : w.Tag F (U ∩ half (-x) (-r)) v n f) :
    w.Tag F U v n f := by
  rw [World.Tag, oe_cut w F h]
  exact Ideal.add_mem _ l e

lemma tag_slab (G : Frame S) {f : α → 𝓞 K} {v : FinEmb K p} {n} {b : Band}
    (h : w.Tag F (F.slab b) v n f) :
    w.Tag G (G.slab b) v n f := by
  have e : w.M.oe G (G.slab b) (w.signal f) = w.M.oe F (F.slab b) (w.signal f) := by
    apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
    intro i
    rw [w.M.coord_oe,w.M.coord_oe,w.M.wact.cross_eq (G.slab_tandem F b)]
  rw [World.Tag,e]
  exact h

lemma slab_positive {b : Band} (s : U ⊆ F.slab b) : PosBand U :=
  ⟨b.a,b.b,b.pos,s⟩
lemma slab_away (b : Band) : 0 ∉ F.slab b := fun h =>
  (not_lt_of_ge b.pos.le) (by simpa using h.1)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end
