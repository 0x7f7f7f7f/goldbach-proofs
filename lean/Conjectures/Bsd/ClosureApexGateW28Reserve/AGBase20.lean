import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase19
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_DeskTheory_Meter -/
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

open Flow (Ports Test Read)
variable {P : Flow.Ports} {v : Flavor K}

section

variable {x y : Config S K Ω} {h : ℝ} {p : Ω → α}

/-- The port signal is available. -/
structure Plug (h : ℝ) (x : Config S K Ω) (p : Ω → α) : Prop where
  valid : x.Valid
  port : x.Holds (S.core h) p

/-- Installing the exact part. -/
def stage (x : Config S K Ω) (p : Ω → α) (t : Test P α) :=
  x + pull p (manifest S K t)

omit [NumberField K]

lemma Plug.add (hx : Plug h x p) (hy : y.Good) : Plug h (x+y) p :=
  ⟨hx.valid.add hy, hx.port.add⟩

lemma Plug.stage (hx : Plug h x p) (t : Test P α) : Plug h (stage x p t) p :=
  hx.add ((good_pull _).mpr (good_manifest _ _ _))

lemma Plug.legit (hx : Plug h x p) (w : Tape P α) : Legit h x (Tape.pull p w) := by
  refine ⟨hx.valid, ?_⟩
  intro q hq
  obtain ⟨r,_,rfl⟩ := (Tape.pull_mem ..).mp hq
  exact hx.port.comp r.f

@[simp] lemma stage_zero : stage x p (0 : Test P α) = x := by simp [stage]

lemma stage_add (t u : Test P α) : stage x p (t+u) = stage (stage x p t) p u := by
  simp [stage,add_assoc]

lemma stage_exact (d) (f : α → β) :
    stage x p (Test.exact d f : Test P α) = x + send d (f ∘ p) := by
  rw [stage, manifest_exact, pull_send]

lemma stage_probe (d) (l : P.Label) (f : α → P.Val l) :
    stage x p (.probe d l f) = x := by simp [stage]

lemma stage_holds {t : Test P α} {d} {f : α → β} (g : Read.exact d f ∈ t) :
    (stage x p t).Holds (S.core d) (f ∘ p) :=
  ((manifest_holds S K g).pull p).add_left

lemma Plug.recover [Finite Ω] (hx : Plug h x p) {t : Test P α}
    {d} {f : α → β} (hd : h ≤ d) (g : t.Determines d f) :
    RD (Proof.stage x p t) (S.core d) (f ∘ p) := by
  apply RD.separated
  intro i j ne
  have : ¬ t.Agree d (p i) (p j) := fun a => ne (g a)
  unfold Test.Agree at this
  push Not at this
  obtain ⟨e,he,A,u,m,n⟩ := this
  exact ⟨A,u ∘ p, RD.between (RD.holds ((hx.stage t).port.comp u))
    (RD.holds (stage_holds m)) hd he,n⟩

end

namespace Lab

variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

/-- Price of tests installed with a plug. -/
def meter (h : ℝ) (x : Config S K Ω) (p : Ω → α) (t : Test P α) :=
  L.cost h (stage x p t) (Tape.pull p (tape t))

variable {x y : Config S K Ω} {h : ℝ} {p : Ω → α} {t u : Test P α}

lemma meter_plain (hx : Plug h x p) (ht : tape t = 0) :
    L.meter h x p t = C.cost v (stage x p t) := by
  rw [meter, ht, map_zero, L.base h (hx.stage t).valid]

lemma meter_add (hx : Plug h x p) (t u : Test P α) :
    L.meter h x p t ≤ L.meter h x p (t+u) := by
  have g := (hx.stage (t+u)).legit (tape (t+u))
  unfold meter
  rw [stage_add,map_add,map_add] at g ⊢
  exact L.mono ((hx.stage t).legit _) g

lemma meter_add_plain (ht : tape t = 0) (u : Test P α) :
    L.meter h x p (t+u) = L.meter h (stage x p t) p u := by
  simp [meter,stage_add,ht]

lemma meter_same (hx : Plug h x p) (hy : Plug h y p) (m : Match x y) (t : Test P α) :
    L.meter h x p t = L.meter h y p t :=
  L.same ((hx.stage t).legit _) ((hy.stage t).legit _) (m.add_right _)

lemma meter_anchor {k : ℝ} (hx : Plug h x p) (hy : Plug k x p) (t : Test P α) :
    L.meter h x p t = L.meter k x p t :=
  L.anchor ((hx.stage t).legit _) ((hy.stage t).legit _)

lemma meter_recover (hx : Plug h x p) {d} {f : α → β}
    (hr : RD (stage x p t) (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.exact d f) = L.meter h x p t := by
  unfold meter
  rw [map_add, tape_exact, add_zero]
  apply L.same ((hx.stage _).legit _) ((hx.stage _).legit _)
  rw [stage_add,stage_exact]
  exact hr.cert.symm

lemma meter_query (d l f) :
    L.meter h x p (t + Test.probe d l f) =
      L.cost h (stage x p t) (Tape.pull p (tape t) + Tape.read d l (f ∘ p)) := by
  rw [meter,stage_add,stage_probe,map_add,tape_probe,map_add,Tape.pull_read]

lemma meter_probe_free (hx : Plug h x p) {d l} {f : α → P.Val l}
    (hp : (stage x p t).Holds (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p t := by
  rw [meter_query]
  exact L.exact ((hx.stage t).legit _) ((hx.stage t).port.comp f) hp

lemma meter_probe_exact (hx : Plug h x p) (t : Test P α) (d l f) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p (t + Test.exact d f) := by
  apply (L.meter_add hx _ (Test.exact d f)).trans
  rw [add_right_comm]
  exact L.meter_probe_free hx (stage_holds (by simp))

lemma meter_majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧
      ∀ {h} {x : Config S K Ω} {p}, Plug h x p → ∀ a,
        L.meter h x p (a+t) ≤ L.meter h x p (a+u) := by
  induction t using test_cases with
  | zero => exact ⟨_,map_zero _,fun _ _ => le_rfl⟩
  | add t t' ih ik =>
    obtain ⟨u,hu,g⟩ := ih
    obtain ⟨u',hu',g'⟩ := ik
    refine ⟨u+u', by simp [hu,hu'], fun hx a => ?_⟩
    rw [← add_assoc]
    apply (g' hx _).trans
    rw [add_right_comm, add_comm u u', ← add_assoc]
    exact g hx _
  | exact => exact ⟨_,tape_exact _ _,fun _ _ => le_rfl⟩
  | probe d l f => exact ⟨_,tape_exact _ _, fun hx a => L.meter_probe_exact hx a d l f⟩

omit [Finite Ω] [Nonempty Ω] in
lemma tape_has (p : Ω → α) {d l f} (hf : Read.probe d l f ∈ t) :
    (⟨d,l,f ∘ p⟩ : Query P Ω) ∈ Tape.pull p (tape t) :=
  (Tape.pull_mem ..).mpr ⟨_,tape_contains hf,rfl⟩

lemma meter_can (hx : Plug h x p) {r} (g : t.Can r) (hd : h ≤ r.depth) (a : Test P α) :
    L.meter h x p (t+a+{r}) ≤ L.meter h x p (t+a) := by
  induction g generalizing a with
  | @determined r hg =>
    have rd : RD (stage x p (t+a)) (S.core r.depth) (r.fn ∘ p) := by
      rw [stage_add]; exact (hx.recover hd hg).add
    rcases r with ⟨d,_|l,f⟩
    · exact (L.meter_recover hx rd).le
    · exact (L.meter_probe_exact hx _ d l f).trans (L.meter_recover hx rd).le
  | @givenProbe d e l f hde hg =>
    change L.meter _ _ _ (_ + Test.probe d l f) ≤ _
    rw [meter_query]
    exact L.shallow ((hx.stage _).legit _) (tape_has _ (Test.mem_add.mpr (.inl hg))) hde
  | @subProbe d l f g _ _ i j =>
    change L.meter _ _ _ (_ + Test.probe d l (f-g)) ≤ _
    apply (L.meter_add hx _ (Test.probe d l f + Test.probe d l g)).trans
    rw [add_right_comm, meter_query]
    have r : (f-g) ∘ p = f ∘ p - g ∘ p := rfl
    rw [r]
    apply (L.diff ((hx.stage _).legit _) (tape_has _ (by simp)) (tape_has _ (by simp))).trans
    apply le_trans _ (i hd a)
    simpa [meter, Test.probe, add_assoc] using j hd (a + Test.probe d l f)

lemma meter_mono (hx : Plug h x p) (g : u ≤ t) (hd : ∀ r ∈ u, h ≤ r.depth) :
    L.meter h x p u ≤ L.meter h x p t := by
  apply (L.meter_add hx _ t).trans
  rw [add_comm]
  induction u using Test.induction with
  | zero => simp
  | step r u ih =>
    have m : r ∈ ({r} + u) := by simp
    rw [add_comm _ u, ← add_assoc]
    exact (L.meter_can hx (g m) (hd r m) u).trans
      (ih (Test.add_le.mp g).2 (fun _ k => hd _ (by simp [k])))

variable [Finite Ω'] [Nonempty Ω']

lemma meter_iso (hx : Plug h x p) (E : Ω' ≃ Ω)
    (e : β → α) {p' : Ω' → β} (hp : e ∘ p' = p ∘ E) (t : Test P α) :
    L.meter h (Config.pull E x) p' (t.pull e) = L.meter h x p t := by
  unfold meter
  rw [← L.pull ((hx.stage t).legit _) E]
  rw [stage, stage, manifest_pull, map_add, Config.pull_pull, Config.pull_pull,
    tape_pull, Tape.pull_pull, Tape.pull_pull, hp]

lemma meter_prod (hx : Plug h x p) {y : Config S K Ω'} {q : Ω' → β} (hy : Plug h y q)
    (t : Test P α) (u : Test P β) :
    L.meter h (x.prod y) (Prod.map p q) (t.pull Prod.fst + u.pull Prod.snd) =
      L.meter h x p t + L.meter h y q u := by
  unfold meter
  rw [← L.prod ((hx.stage t).legit _) ((hy.stage u).legit _)]
  simp only [stage, Config.prod, Tape.prod, map_add, manifest_pull, tape_pull,
    Config.pull_pull, Tape.pull_pull]
  rw [add_add_add_comm]
  rfl

lemma meter_convex {z : Config S K Ω}
    (hx : Plug h x p) (hy : Plug h y p) (hz : Plug h z p)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : Mix s x y z)
    (t u : Test P α) (a b : ℝ) :
    L.meter h z p (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.meter h x p (t + u.shift a) + s*L.meter h y p (t + u.shift b) := by
  apply L.convex ((hx.stage _).legit _) ((hy.stage _).legit _) ((hz.stage _).legit _) hs
  · apply m.add
    apply Mix.pull
    simp only [map_add, manifest_shift]
    exact Mix.add (.refl _) (mix_shift_same ..)
  · apply Tape.Mix.pull
    simp only [map_add]
    exact Tape.Mix.add (.refl _) (tape_mix ..)

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Mount -/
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

open Flow (Ports Test Read)
variable {P : Flow.Ports} {v : Flavor K}

namespace Reel

/-- We can establish an anchor at h redundantly. -/
def Anchor (x : Reel C Ω α) (h : ℝ) : Prop :=
  ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core h) x.port

end Reel

namespace Lab

variable [Finite Ω] [Nonempty Ω]
variable (L : Lab C v P)

/-- Meter the reel using a particular anchor. May include additional
cost for establishing the anchor if it's not already recoverable. -/
def raw (x : Reel C Ω α) (h : ℝ) (t : Test P α) (s : Clock) :=
  L.meter h ((x.shot s).cfg + send h x.port) x.port t - (x.shot s).q

def mount (x : Reel C Ω α) (h : ℝ) (t : Test P α) := limUnder horizon (L.raw x h t)

variable {x : Reel C Ω α} {h : ℝ} {t : Test P α}

omit [NumberField K] [Finite Ω] [Nonempty Ω] in
lemma mount_plug {X : Config S K Ω} (hx : X.Valid) (h : ℝ) (p : Ω → α) :
    Plug h (X + send h p) p :=
  ⟨hx.add good_send, holds_record.add_left⟩

lemma raw_add (hx : x.Pulse) (h : ℝ) (t u : Test P α) :
    L.raw x h t ≤ᶠ[horizon] L.raw x h (t+u) := by
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_add (mount_plug (hx.valid hs) h x.port) t u) le_rfl

lemma raw_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    Tendsto (L.raw x h t) horizon (𝓝 (x.price v (send h id + manifest S K t))) := by
  apply (hx.tendsto v (good_send.add (good_manifest _ _ _))).congr'
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [raw, L.meter_plain (mount_plug (hx.valid hs) _ _) ht, stage,
    Shot.bill, Reel.trial_cfg, Reel.trial_q, map_add, pull_full, add_assoc]

lemma majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧ ∀ x : Reel C Ω α, x.Roll → ∀ h,
      L.raw x h t ≤ᶠ[horizon] L.raw x h u := by
  obtain ⟨u,hu,g⟩ := L.meter_majorant (Ω := Ω) t
  refine ⟨u,hu,fun x hx h => ?_⟩
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (by simpa using g (mount_plug (hx.valid hs) h x.port) 0) le_rfl

private lemma lim_between {f g k : Clock → ℝ} (hl : Light f) {a b : ℝ}
    (ha : Tendsto g horizon (𝓝 a)) (hb : Tendsto k horizon (𝓝 b))
    (lo : g ≤ᶠ[horizon] f) (hi : f ≤ᶠ[horizon] k) :
    Tendsto f horizon (𝓝 (limUnder horizon f)) := by
  have h : ∀ᶠ s in horizon, f s ∈ Set.Icc (a-1) (b+1) := by
    filter_upwards [lo, hi, ha.eventually (le_mem_nhds (sub_lt_self a zero_lt_one)),
      hb.eventually (ge_mem_nhds (lt_add_of_pos_right b zero_lt_one))]
      with _ l r u v
    exact ⟨le_trans u l,le_trans r v⟩
  obtain ⟨_,_,t⟩ := hl.compact isCompact_Icc h
  rwa [t.limUnder_eq]

lemma tendsto_mount (hx : x.Roll) (h : ℝ) (t : Test P α) :
    Tendsto (L.raw x h t) horizon (𝓝 (L.mount x h t)) := by
  obtain ⟨u,g,k⟩ := L.majorant (Ω := Ω) t
  exact lim_between (hx.light.map (fun s =>
    L.meter h (s.cfg + send h x.port) x.port t - s.q))
    (L.raw_plain hx h (map_zero _)) (L.raw_plain hx h g)
    (by simpa using L.raw_add hx.toPulse h 0 t) (k x hx h)

lemma mount_plain (hx : x.Roll) (h : ℝ) (ht : tape t = 0) :
    L.mount x h t = x.price v (send h id + manifest S K t) :=
  tendsto_nhds_unique (L.tendsto_mount hx h t) (L.raw_plain hx h ht)

lemma mount_anchor (hx : x.Roll) (ha : x.Anchor h) {k} (hb : x.Anchor k) (t : Test P α) :
    L.mount x h t = L.mount x k t := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h t)
  refine (L.tendsto_mount hx k t).congr' ?_
  filter_upwards [Clock.eventually_ge 0, ha, hb] with s hs a b
  have u := mount_plug (hx.valid hs) h x.port
  have r := mount_plug (hx.valid hs) k x.port
  let g := @good_send S K _ Ω α h x.port
  let j := @good_send S K _ Ω α k x.port
  have z := r.add g
  rw [add_right_comm] at z
  unfold raw
  rw [L.meter_same u (u.add j) b.add.cert,
    L.meter_anchor (u.add j) z, L.meter_same r (r.add g) a.add.cert, add_right_comm]

lemma mount_mono (hx : x.Roll) {u : Test P α}
    (g : t ≤ u) (d : ∀ r ∈ t, h ≤ r.depth) :
    L.mount x h t ≤ L.mount x h u := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hx h t) (L.tendsto_mount hx h u)
  filter_upwards [Clock.eventually_ge 0] with s hs
  exact sub_le_sub (L.meter_mono (mount_plug (hx.valid hs) _ _) g d) le_rfl

lemma mount_chase (hx : x.Roll) {y : Reel C Ω α} (hy : y.Roll)
    {d : ℝ} (c : Reel.Chase x y (manifest S K t) d) (ht : tape t = 0)
    (h : ℝ) (u : Test P α) :
    L.mount x h (t+u) = L.mount y h u + d := by
  apply tendsto_nhds_unique (L.tendsto_mount hx h (t+u))
  refine ((L.tendsto_mount hy h u).add_const d).congr' ?_
  filter_upwards [Clock.eventually_ge 0, c.recover,c.fee] with s hs m q
  have g := (mount_plug (hx.valid hs) h x.port).stage t
  unfold raw
  rw [q,c.port,L.meter_add_plain ht u (x := (x.shot s).cfg + send h x.port)]
  rw [L.meter_same (mount_plug (hy.valid hs) h x.port) g]
  · ring
  · rw [stage,add_right_comm (x.shot s).cfg]
    exact m.add_right _

lemma raw_eq_meter {s : Clock} {X : Config S K Ω} (g : Plug h X x.port)
    (m : Match X ((x.shot s).cfg + send h x.port)) (hs : (x.shot s).cfg.Valid)
    (t : Test P α) :
    L.raw x h t s = L.meter h X x.port t - (x.shot s).q := by
  rw [L.meter_same g (mount_plug hs _ _) m]; rfl

variable [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β}

lemma mount_prod (hx : x.Roll) (hy : y.Roll) (h : ℝ) (t : Test P α) (u : Test P β) :
    L.mount (x.prod y) h (t.pull Prod.fst + u.pull Prod.snd) =
      L.mount x h t + L.mount y h u := by
  apply tendsto_nhds_unique (L.tendsto_mount (hx.prod hy) h _)
  refine ((L.tendsto_mount hx h t).add (L.tendsto_mount hy h u)).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  have g := mount_plug (hx.valid hs) h x.port
  have j := mount_plug (hy.valid hs) h y.port
  rw [L.raw_eq_meter ⟨g.valid.prod j.valid,Reel.prod_holds g.port j.port⟩ _
    ((hx.prod hy).valid hs)]
  · rw [Reel.prod_port, Reel.prod_shot, Shot.q_prod, L.meter_prod g j, add_sub_add_comm]
    rfl
  · rw [Reel.prod_port, Reel.prod_shot, Shot.cfg_prod, Config.prod, map_add, map_add, add_add_add_comm]
    exact (match_prod h x.port y.port).add_left _

lemma mount_iso {e E} (i : x.Iso y e E) (hy : y.Roll) (h : ℝ) (t : Test P β) :
    L.mount x h (t.pull e) = L.mount y h t := by
  apply tendsto_nhds_unique (L.tendsto_mount (i.roll hy) h _)
  refine (L.tendsto_mount hy h t).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  unfold raw
  rw [← L.meter_iso (mount_plug (hy.valid hs) h y.port) E _ i.port t,
    map_add, pull_send, ← i.port, i.shot, Shot.cfg_pull, Shot.q_pull]
  have eq : send h (e ∘ x.port) = (send h x.port : Config S K Ω) :=
    record_congr _ (fun a b => e.injective.eq_iff)
  rw [eq]

lemma mount_bound (x : Reel C Ω α) (hx : x.Roll) (h : ℝ) (t : Test P α) :
    ∃ b, ∀ y : Reel C Ω α, y.Roll → x.Reaches y → L.mount y h t ≤ b := by
  obtain ⟨u,p,q⟩ := L.majorant (Ω := Ω) t
  refine ⟨L.mount x h u, fun y hy r => ?_⟩
  apply (le_of_tendsto_of_tendsto (L.tendsto_mount hy h t) (L.tendsto_mount hy h u)
    (q y hy h)).trans
  rw [L.mount_plain hx h p, L.mount_plain hy h p]
  exact hx.reaches_le hy r v (good_send.add (good_manifest _ _ _))

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Translator -/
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

abbrev Hot (S : Scene) (v : FinPlace K) := ports S (some v)

structure Translator (S : Scene) (v : FinPlace K) where
  c : ℝ
  dial : WLabel S → ℝ → ℤ

namespace Translator

variable (T U : Translator S v)

def wick (c : ℝ) : Translator S v where
  c := c
  dial l d := (l.eventually_ready v.1 0 (d-c)).exists.choose

def fixed (c : ℝ) (j : ℤ) : Translator S v := ⟨c, fun _ _ => j⟩

def scan (q : Query (Hot S v) Ω) : Exams S v Ω :=
  WLabel.compile q.l q.f (T.dial q.l q.d) T.c 0 (q.d-T.c)

def translate : Tape (Hot S v) Ω →+ Exams S v Ω where
  toFun w := w.bind T.scan
  map_zero' := by simp
  map_add' _ _ := by simp

def run (d : Config S K Ω) (w : Tape (Hot S v) Ω) : Session S v Ω :=
  ⟨d,T.translate w⟩

def Ready (w : Tape (Hot S v) Ω) :=
  ∀ q ∈ w, WLabel.Ready v.1 q.l (T.dial q.l q.d) 0 (q.d-T.c)

variable {w u : Tape (Hot S v) Ω} {x : Config S K Ω}

section
omit [NumberField K]

lemma wick_ready (c) (w : Tape (Hot S v) Ω) : (wick c).Ready w := by
  intro q _
  exact (WLabel.eventually_ready v.1 q.l 0 (q.d-c)).exists.choose_spec

lemma fixed_ready (c) (w : Tape (Hot S v) Ω) : ∀ᶠ j in atBot, (fixed c j).Ready w := by
  classical
  have e : ∀ᶠ j in atBot, ∀ q ∈ (↑w.toFinset : Set (Query (Hot S v) Ω)), WLabel.Ready v.1 q.l j 0 (q.d-c) :=
    (eventually_all_finite w.toFinset.finite_toSet).mpr
      (fun _ _ => WLabel.eventually_ready ..)
  exact e.mono fun _ t q h => t q (by simpa)

lemma single (q : Query (Hot S v) Ω) : T.translate {q} = T.scan q :=
  Multiset.singleton_bind ..

lemma read (d) (l : WLabel S) (f : Ω → Ainf v.1) :
    T.translate (Tape.read d l f) = l.compile f (T.dial l d) T.c 0 (d-T.c) :=
  T.single ⟨d,l,f⟩

lemma pull (a : Ω' → Ω) (w : Tape (Hot S v) Ω) :
    T.translate (Tape.pull a w) = (T.translate w).map (ATest.pull a) := by
  change (Multiset.map _ _).bind _ = ((Multiset.bind ..).map _)
  rw [Multiset.bind_map,Multiset.map_bind]
  simp only [scan,WLabel.compile_pull]

lemma mem (t) : t ∈ T.translate w ↔ ∃ q ∈ w, t ∈ T.scan q := Multiset.mem_bind

lemma valid (h : Legit T.c x w) : (T.run x w).valid := by
  refine ⟨h.valid,?_⟩
  intro t ht
  obtain ⟨q,hq,i⟩ := (T.mem _).mp ht
  exact WLabel.compile_held _ _ _ _ _ _ _ (h.held q hq) t i

lemma exposed (h : Legit T.c x w) {q} (hq : q ∈ w) : (T.run x w).Open T.c q.f :=
  ⟨T.valid h,h.held q hq⟩

lemma fixed_mix (c : ℝ) (j : ℤ) {t : ℝ} {r : Tape (Hot S v) Ω}
    (m : Tape.Mix t w u r) :
    ATest.Mix t ((fixed c j).translate w) ((fixed c j).translate u)
      ((fixed c j).translate r) := by
  induction m with
  | refl => exact .refl _
  | add _ _ i k =>
    rw [map_add,map_add,map_add]
    exact .add i k
  | read d e l f =>
    rw [read,read,read]
    have g := WLabel.compile_mix l f j c t 0 0 (d-c) (e-c)
    rw [show (1-t)*0+t*0 = 0 by ring,
      show (1-t)*(d-c)+t*(e-c) = ((1-t)*d+t*e)-c by ring] at g
    exact g

end

variable [Finite Ω] [Nonempty Ω] {R : Arena C v.2}

lemma free_tape {y : Session S v Ω} (r : T.Ready w)
    (h : ∀ q ∈ w, y.Open T.c q.f ∧ y.Has R T.c q.l 0 (q.d-T.c) q.f) :
    (y.ask (T.translate w)).cost R ≤ y.cost R := by
  induction w using Multiset.induction_on generalizing y with
  | empty => simp
  | @cons q w ih =>
    rw [← Multiset.singleton_add, map_add, single, Session.ask_add]
    have hq : q ∈ q ::ₘ w := by simp
    have sub : w ⊆ q ::ₘ w := fun _ i => Multiset.mem_cons.mpr (Or.inr i)
    obtain ⟨o,p⟩ := h q hq
    have vy := Session.valid_ask (us := T.scan q) o.valid
      (WLabel.compile_held _ _ _ _ _ _ _ o.held)
    refine (ih (fun a i => r a (sub i)) ?_).trans (o.scan_free (r q hq) p)
    intro a i
    obtain ⟨s,u⟩ := h a (sub i)
    exact ⟨s.sub (y.ask_sub _) vy,u.subsession s (y.ask_sub _) vy⟩

variable (R) [World.Rules S v.1]

lemma installed (r : T.Ready w) (h : Legit T.c x w) {q} (hq : q ∈ w) :
    (T.run x w).Has R T.c q.l 0 (q.d-T.c) q.f :=
  (T.exposed h hq).installed (r q hq) (fun _ i => (T.mem _).mpr ⟨q,hq,i⟩)

lemma cost_le (r : T.Ready w) (s : U.Ready w) (h : Legit T.c x w)
    (k : Legit U.c x w) :
    (T.run x w).cost R ≤ (U.run x w).cost R := by
  have sub : (T.run x w).Sub ((U.run x w).ask (T.translate w)) :=
    ⟨⟨0,(add_zero x).symm⟩,U.translate w,add_comm ..⟩
  have vy := Session.valid_ask (us := T.translate w) (U.valid k) (T.valid h).held
  refine (sub.cost R (T.valid h) vy).trans (T.free_tape r ?_)
  intro q i
  have o : (U.run x w).Open T.c q.f := ⟨U.valid k,h.held q i⟩
  exact ⟨o,(U.installed R s k i).recenter (U.exposed k i) o⟩

lemma cost_eq (r : T.Ready w) (s : U.Ready w) (h : Legit T.c x w)
    (k : Legit U.c x w) :
    R.cost x (T.translate w) = R.cost x (U.translate w) :=
  le_antisymm (T.cost_le U R r s h k) (U.cost_le T R s r k h)

omit [World.Rules S v.1] in
lemma wick_add (c : ℝ) (x : Config S K Ω) (w : Tape (Hot S v) Ω) {d l f}
    (o : ((wick c).run x w).Open c f)
    (p : ((wick c).run x w).Has R c l 0 (d-c) f) :
    R.cost x ((wick c).translate (w + Tape.read d l f)) ≤
    R.cost x ((wick c).translate w) := by
  rw [map_add,read]
  exact o.scan_free ((l.eventually_ready v.1 0 (d-c)).exists.choose_spec) p

end Translator

open Translator

variable [World.Rules S v.1]

def hotLab (R : Arena C v.2) : Lab C (.fin v) (Hot S v) where
  cost h x w := R.cost x ((wick h).translate w)
  base _ _ hx := by rw [map_zero]; exact R.base hx
  prod {α β} _ _ _ _ {h} _ _ hx _ _ hy := by
    rw [Tape.prod, map_add, Translator.pull, Translator.pull]
    exact R.prod ((wick h).valid hx) ((wick h).valid hy)
  pull {α β} _ _ _ _ {h} _ _ hx e := by
    rw [Translator.pull]
    exact R.pull ((wick h).valid hx) e
  mono {α} _ _ {h} _ _ _ _ hx hy := by
    have g : Spectrum.Valid _ ((wick h).translate _) := (wick h).valid hy
    rw [map_add] at g ⊢
    exact R.mono ((wick h).valid hx) g
  free {α} _ _ {h} _ _ hx _ _ _ hp := R.free ((wick h).valid hx) hp
  anchor hx hy := cost_eq _ _ R (wick_ready _ _) (wick_ready _ _) hx hy
  convex {α} _ _ {h} _ _ _ {w u r} hx hy hz _ hs mix tm := by
    obtain ⟨j,rx,ry,rz⟩ := ((fixed_ready h w).and ((fixed_ready h u).and (fixed_ready h r))).exists
    rw [cost_eq _ _ R (wick_ready h w) rx hx hx,
      cost_eq _ _ R (wick_ready h u) ry hy hy, cost_eq _ _ R (wick_ready h r) rz hz hz]
    exact R.convex ((fixed h j).valid hx) ((fixed h j).valid hy) ((fixed h j).valid hz)
      hs mix (fixed_mix h j tm)
  exact {α} _ _ {h x w} hx {d l f} ha hd := by
    have o : ((wick h).run x w).Open h f := ⟨(wick h).valid hx,ha⟩
    exact wick_add R h x w o (o.has_exact ⟨o.valid,hd⟩)
  shallow {α} _ _ {h x w} hx {d e l f} hf le := by
    have o : ((wick h).run x w).Open h f := (wick h).exposed hx hf
    exact wick_add R h x w o
      (((wick h).installed R (wick_ready h w) hx hf).shallow o (sub_le_sub_right le h))
  diff {α} _ _ {h x w} hx {d l f g} hf hg := by
    have o : ((wick h).run x w).Open h f := (wick h).exposed hx hf
    have u : ((wick h).run x w).Open h g := (wick h).exposed hx hg
    exact wick_add R h x w ⟨o.valid, fun _ _ e => congrArg₂ (·-·) (o.held e) (u.held e)⟩
      (((wick h).installed R (wick_ready h w) hx hf).diff
        ((wick h).installed R (wick_ready h w) hx hg) o u)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Sees -/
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

/-- World seen at an anchor by the run of sessions. -/
structure Sees [Finite Ω] [Nonempty Ω] (R : Arena C v.2)
    (x : Clock → Session S v Ω) (h : ℝ) (a : Ω → α) (w : World S v.1 α) : Prop where
  exposed : ∀ᶠ s in horizon, (x s).Open h a
  lim : Tendsto (fun s => (x s).signal R h a) horizon (𝓝 w.N)

namespace Sees

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Clock → Session S v Ω} {y : Clock → Session S v Ω'}
variable {R : Arena C v.2} {h k : ℝ} {a : Ω → α} {b : Ω' → β}
variable {w : World S v.1 α} {u : World S v.1 β}

lemma atWord (hx : Sees R x h a w) (z) :
    Tendsto (fun s => (x s).signal R h a z) horizon (𝓝 (w.N z)) :=
  tendsto_pi_nhds.mp hx.lim z

lemma exists_world [Finite α] (R : Arena C v.2) (light : Light x)
    (exp : ∀ᶠ s in horizon, (x s).Open h a) :
    ∃ w : World S v.1 α, Sees R x h a w := by
  obtain ⟨N,r,g⟩ := (light.map (fun z => z.signal R h a)).compact (R.compact α)
    (exp.mono fun _ t => t.realizable R)
  obtain ⟨M,z,e⟩ := r
  let w : World S v.1 α := ⟨M,z⟩
  exact ⟨w,exp,(show w.N = N from funext e).symm ▸ g⟩

lemma comp (hx : Sees R x h a w) (f : α → β) :
    Sees R x h (f ∘ a) (w.map f) where
  exposed := hx.exposed.mono fun _ t => t.comp f
  lim := by
    rw [tendsto_pi_nhds]
    intro z
    rw [World.N_map]
    simp only [← Session.signal_comp]
    exact hx.atWord _

lemma rest (hx : Sees R x h a w) :
    Sees R (fun s => x s.rest) h a w :=
  ⟨rest_tendsto.eventually hx.exposed,hx.lim.comp rest_tendsto⟩

lemma shift (hx : Sees R x h a w) {b : Ω' → α} {u}
    (hy : Sees R y k b u)
    {g : Ω' → Ω} {m : ℝ} (e : b = a ∘ g)
    (grow : ∀ᶠ s in horizon, (x s).Grows g m (y s)) :
    w.Shift u (k-(h+m)) := by
  subst b
  intro F U i _ d hd z
  apply le_of_tendsto_of_tendsto (hy.atWord _) ((hx.atWord _).const_mul _)
  filter_upwards [hx.exposed, hy.exposed, grow] with s ox oy q
  exact ((ox.grows q oy.valid).transport R oy F U i d hd z).trans
    (mul_le_mul_of_nonneg_left (ox.grows_signal R q oy.valid _) (Real.exp_pos _).le)

private lemma toMap {p : Nat.Primes} (w : World S p α) (f : α → β) :
    w.Carries f (w.map f) id where
  zero F U _ _ z := by rw [World.proj_map]; exact id
  xi n F U _ _ z := by unfold World.Xi; rw [World.proj_map]; exact id

private lemma ofMap {p : Nat.Primes} (w : World S p α) (f : α → β) :
    (w.map f).Carries id w f where
  zero F U _ _ z := by rw [World.proj_map]; exact id
  xi n F U _ _ z := by unfold World.Xi; rw [World.proj_map]; exact id

variable [World.Rules S v.1]

lemma carries (hx : Sees R x h a w) (hy : Sees R y k b u)
    {g : Ω' → Ω} {m : ℝ}
    (grow : ∀ᶠ s in horizon, (x s).Grows g m (y s))
    {X : Type} {f : α → X} {f' : β → X}
    (e : f' ∘ b = (f ∘ a) ∘ g) :
    w.Carries f u f' :=
  (toMap _ _).trans ((World.Rules.shift_carries
    ((hx.comp f).shift (hy.comp f') e grow)).trans (ofMap _ _))

/-- Expose a slower scale, so it can be fixed e.g. in a frame shift. -/
lemma carries_cons [Finite β] (hy : Sees R y k b u) (light : Light y)
    {X : Type} {f : α → X} {g : β → X}
    (step : ∀ t, ∀ u' : World S v.1 β, Sees R (fun s => y (Clock.cons t s)) k b u' →
      w.Carries f u' g) :
    w.Carries f u g := by
  apply World.Rules.carries_closed
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V,hV,cV,sub⟩ := exists_mem_nhds_isClosed_subset hU
  have ev : ∀ᶠ s in horizon, (y s).signal R k b ∈ V := hy.lim hV
  obtain ⟨t,j⟩ := (horizon_cons.mp (hy.exposed.and ev)).exists
  obtain ⟨u',hu'⟩ := exists_world R (light.partial_left t) (j.mono fun _ p => p.1)
  exact ⟨u'.N,sub (cV.mem_of_tendsto hu'.lim (j.mono fun _ p => p.2)), u',step t u' hu',rfl⟩

end Sees

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Far -/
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

open scoped RealInnerProductSpace Pointwise

/-- A wall held at arbitrarily far depth (uniform in a cell). -/
def Far (x : Clock → Session S v Ω) (h : ℝ) (f : Ω → α) (F : Frame S) (U : Set F.M) :=
  ∀ B : ℝ, ∀ᶠ s in horizon, ∃ z : F.M,
    (x s).c.Holds (Scene.shift h (F.site z)) f ∧ ∀ q ∈ U, B ≤ ⟪z,q⟫

variable [Finite Ω] [Nonempty Ω]
variable {x : Clock → Session S v Ω} {R : Arena C v.2}
variable {h : ℝ} {a : Ω → α} {w : World S v.1 α}

variable {f : α → β} {F : Frame S} {U : Set F.M}

lemma Sees.wall (hx : Sees R x h a w) (i : IsCell U) (d : Far x h (f ∘ a) F U)
    (g : β → Cp v.1) (hg : ∀ b, ‖g b‖ ≤ 1) :
    w.N ((Word.leaf (g ∘ f)).cut F U i) = 0 := by
  refine le_antisymm ?_ (norm_nonneg _)
  apply ge_of_tendsto' Real.tendsto_exp_neg_atTop_nhds_zero
  intro B
  apply le_of_tendsto (hx.atWord _)
  filter_upwards [hx.exposed,d B] with s o t
  obtain ⟨z,hz,e⟩ := t
  exact R.wall o.valid h F z _ (o.held.comp (g ∘ f)) (hz.comp g) (fun _ => hg _) i B e

lemma Sees.proj_zero (hx : Sees R x h a w) (i : IsCell U) (d : Far x h (f ∘ a) F U)
    (g : β → Ainf v.1) :
    w.proj F U (g ∘ f) = 0 := by
  rw [World.proj_eq_zero_iff _ F i]
  intro j
  let t := (v.1.val : ℝ)^j
  have ht : 0 < t := Model.scale_pos _ _
  have dz : Far x h (f ∘ a) F (t • U) := by
    intro B
    filter_upwards [d (B/t)] with _ k
    obtain ⟨z,m,e⟩ := k
    refine ⟨z,m,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [real_inner_smul_right]
    exact (div_le_iff₀' ht).mp (e q hq)
  exact hx.wall (i.smul ht) dz (fun b => W.ghost j (g b)) (fun _ => W.norm_ghost_le ..)

omit [Finite Ω] [Nonempty Ω] [NumberField K] in
lemma far_ray {g : Ω → α} (n : F.M)
    (hn : ∃ b > 0, ∀ q ∈ U, b ≤ ⟪n,q⟫)
    (ray : ∀ e : ℝ, 0 ≤ e → ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (Scene.shift h (t • F.site n)) g) :
    Far x h g F U := by
  intro B
  obtain ⟨b,bp,bq⟩ := hn
  filter_upwards [ray (max 0 (B/b)) (le_max_left ..)] with s r
  obtain ⟨t,ht,m⟩ := r
  obtain ⟨tp,tq⟩ := max_le_iff.mp ht
  refine ⟨t • n,?_,?_⟩
  · rw [Frame.site, Scene.Apt.site_smul _ tp]
    exact m
  · intro q hq
    rw [real_inner_smul_left]
    exact ((div_le_iff₀ bp).mp tq).trans (mul_le_mul_of_nonneg_left (bq q hq) tp)

lemma Sees.vanish (hx : Sees R x h a w)
    (d : ∀ e : ℝ, ∀ᶠ s in horizon, ∃ t : ℝ, e ≤ t ∧
      (x s).c.Holds (S.core t) (f ∘ a)) :
    w.Vanish f := by
  rintro F U i ⟨u,_,up,uq⟩
  apply hx.proj_zero i
  apply far_ray F.H ⟨u,up,fun q hq => by rw [F.inner_H]; exact (uq hq).1.le⟩
  intro e ep
  filter_upwards [d (e+h)] with _ r
  obtain ⟨t,ht,m⟩ := r
  have le := le_sub_iff_add_le.mpr ht
  refine ⟨t-h,le,?_⟩
  rw [Frame.site_H, Scene.smul_core (ep.trans le), Scene.shift_core, mul_one,
    sub_add_cancel]
  exact m

lemma Sees.forward [Finite α] {z : Reel C Ω α}
    (hx : Sees R x h z.port w) (hz : z.Behind)
    (add : ∀ᶠ s in horizon, ∃ d, (x s).c = (z.shot s).cfg + d) :
    w.Forward := by
  apply w.forward_of_sep
  intro F i j ne
  obtain ⟨f,t,n⟩ := hz ne
  let g : Bool → Cp v.1 := fun b => if b then 1 else 0
  refine ⟨g ∘ f, ?_, ?_⟩
  · rintro U c ⟨u,un,uq⟩
    have dz : Far x h (f ∘ z.port) F U := by
      apply far_ray (-F.H) ⟨-u, neg_pos.mpr un,fun q hq => by
        rw [inner_neg_left,F.inner_H]; exact neg_le_neg (uq q hq).le⟩
      intro e ep
      filter_upwards [add, t (h-e)] with s p t
      obtain ⟨d,r⟩ := p
      obtain ⟨b,le,m⟩ := t
      have l : e ≤ h-b := by linarith
      refine ⟨h-b,l,?_⟩
      rw [Frame.site_neg_H, Scene.smul_core (ep.trans l), Scene.shift_core,
        show (h-b)*-1+h = b by ring, r]
      exact m.add
    exact norm_eq_zero.mp (hx.wall c dz g (by rintro (_|_) <;> simp [g]))
  · simp only [Function.comp_apply]
    revert n
    cases f i <;> cases f j <;> simp [g]

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Family -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}


namespace Reel

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, Reel C (Ω i) (α i)}

lemma placeAt_pi (d : ℝ) : (pi x).placeAt d = pi (fun i => (x i).placeAt d) := by
  apply Reel.ext
  · funext s; simp only [placeAt_shot, pi_shot, map_sum, Shot.pull_shift]
  · rfl

lemma Chase.pi {T : ∀ i, Config S K (α i)} {d : I → ℝ}
    (h : ∀ i, Chase (x i) (y i) (T i) (d i)) :
    Chase (pi x) (pi y) (∑ i, pull (proj i) (T i)) (∑ i, d i) where
  port := pi_port_congr (fun i => (h i).port)
  recover := by
    filter_upwards [eventually_all.mpr (fun i => (h i).recover)] with s hs
    rw [pi_cfg, pi_trial, Shot.cfg_sum]
    exact Match.sum (fun i _ => (hs i).pull _)
  fee := by
    filter_upwards [eventually_all.mpr (fun i => (h i).fee)] with s hs
    simp only [pi_q, hs, Finset.sum_add_distrib]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma Behind.pi (h : ∀ i, (x i).Behind) : (pi x).Behind :=
  pi_of (fun x => x.Behind) behind_unit (fun h k => h.prod k)
    (fun i h => i.behind h) h

lemma Ready.pi (h : ∀ i, (x i).Ready) : (pi x).Ready :=
  pi_of Ready ready_unit Ready.prod Iso.ready h

lemma price_tuple (h : ∀ i, (x i).Roll) (v : Flavor K) {B : I → Type}
    (f : ∀ i, α i → B i) (p : S.Site) :
    (pi x).price v (record p (fun a i => f i (a i))) =
      ∑ i, (x i).price v (record p (f i)) := by
  rw [← price_pi h v (fun _ => good_record)]
  simp only [pull_record]
  exact (Roll.pi h).price_match v good_record (by simp) (Match.tuple p _).symm

lemma H_tuple (h : ∀ i, (x i).Roll) {B : I → Type} (f : ∀ i, α i → B i) :
    (pi x).H (fun a i => f i (a i)) = ∑ i, (x i).H (f i) :=
  price_tuple h .cold f _

lemma cls_pi (h : ∀ i, (x i).Ready) :
    (Ready.pi h).cls = ∑ i, (h i).cls := by
  obtain ⟨_,q⟩ := pi_fold (fun x a => ∃ hx : x.Ready, hx.cls = a)
    ⟨ready_unit, Ready.unit_cls⟩
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨_,u.prod_cls v⟩)
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,rfl⟩
      exact ⟨i.ready u, Ready.iso_cls _ _ i⟩)
    (fun i => (h i).cls) (fun i => ⟨h i,rfl⟩)
  exact q

lemma pot_unit : (unit C).pot 0 = 0 := by
  unfold pot
  simp [flux, profile, unit_price]

lemma ht_unit : (ready_unit (C := C)).ht = 0 := by
  refine le_antisymm ?_ ready_unit.ht_nonneg
  unfold Ready.ht; rw [pot_unit]
  exact sub_nonpos.mpr ready_unit.cap_nonneg

lemma ht_pi (h : ∀ i, (x i).Ready) :
    (Ready.pi h).ht ≤ ∑ i, (h i).ht := by
  obtain ⟨_,q⟩ := pi_fold (fun x a => ∃ hx : x.Ready, hx.ht ≤ a)
    ⟨ready_unit, ht_unit.le⟩
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,a⟩ ⟨v,b⟩
      exact ⟨_,(u.ht_prod v).trans (add_le_add a b)⟩)
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,a⟩
      exact ⟨i.ready u,(Ready.ht_iso _ _ i).le.trans a⟩)
    (fun i => (h i).ht) (fun i => ⟨h i,le_rfl⟩)
  exact q

lemma residual_q {X A B : Type} [Finite X] [Nonempty X]
    (x : Reel C X A) (f : A → B) (s : Clock) :
    ((x.residual f).shot s).q = (x.shot s.rest).q + s.now * x.H f := rfl

lemma chase_residual_pi (h : ∀ i, (x i).Roll) {B : I → Type} (f : ∀ i, α i → B i) :
    Chase (pi (fun i => (x i).residual (f i)))
      ((pi x).residual (fun a i => f i (a i))) 0 0 where
  port := rfl
  recover := by
    filter_upwards [Clock.eventually_ge 0] with s hs
    have ht := ((parts_nonneg _).mp hs).1
    simp only [trial_zero, residual_cfg _ ht, pi_cfg, map_add, Finset.sum_add_distrib, pull_send]
    exact ((Match.tuple _ _).add_left _).symm
  fee := by
    filter_upwards with s
    simp only [residual_q, H_tuple h f, pi_q, add_zero, Finset.mul_sum, Finset.sum_add_distrib]

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Blend -/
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

open Flow (Ports Test Read)
variable {P : Flow.Ports} {v : Flavor K}

namespace Reel

structure Blend (s : ℝ) (x y z : Reel C Ω α) : Prop where
  left : x.port = z.port
  right : y.port = z.port
  mix {t : Clock} (ht : 0 ≤ t) :
    Mix s (x.shot t).cfg (y.shot t).cfg (z.shot t).cfg
  q {t : Clock} (ht : 0 ≤ t) :
    (z.shot t).q = (1-s)*(x.shot t).q + s*(y.shot t).q

variable {s : ℝ}

lemma Blend.refl (x : Reel C Ω α) (s : ℝ) : Blend s x x x :=
  ⟨rfl, rfl, fun _ => .refl _, fun _ => by ring⟩

lemma Blend.placeAt {x y z : Reel C Ω α} (h : Blend s x y z) (a b : ℝ) :
    Blend s (x.placeAt a) (y.placeAt b) (z.placeAt ((1-s)*a+s*b)) :=
  ⟨h.left,h.right,fun ht => mix_shift (h.mix ht) a b, fun ht => h.q ht⟩

lemma Blend.place {x y z : Reel C Ω α} (h : Blend s x y z) (a : ℝ) :
    Blend s (x.placeAt a) (y.placeAt a) (z.placeAt a) := by
  simpa only [show (1-s)*a+s*a = a by ring] using h.placeAt a a

lemma Blend.rename {x y z : Reel C Ω α} (h : Blend s x y z)
    (e : β ≃ α) (E : Ω' ≃ Ω) :
    Blend s (x.rename e E) (y.rename e E) (z.rename e E) :=
  ⟨by simp [Reel.rename,h.left], by simp [Reel.rename,h.right],
    fun t => (h.mix t).pull E, fun t => h.q t⟩

lemma Blend.pi {I : Type} [Fintype I] {Ω α : I → Type}
    {x y z : ∀ i, Reel C (Ω i) (α i)} (h : ∀ i, Blend s (x i) (y i) (z i)) :
    Blend s (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  mix ht := by
    simp only [pi_cfg]
    exact Mix.sum (fun i _ => ((h i).mix ht).pull _)
  q ht := by
    simp only [pi_q, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).q ht)

lemma Rail.blend [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r}
    (h : Rail x M r) (hs : s ∈ Set.Ioo 0 1) (a b : ℝ) :
    Blend s (M a) (M b) (M ((1-s)*a+s*b)) := by
  have p := hs.1.le
  have q := sub_nonneg.mpr hs.2.le
  refine ⟨by rw [h.port,h.port], by rw [h.port,h.port], ?_, fun ht => ?_⟩
  · intro t ht
    have u := (h.joined ((1-s)*a) (s*b)).adv (smul_nonneg q ht) (smul_nonneg p ht)
    rw [(h.scaled q a).eq ht, (h.scaled p b).eq ht, ← add_smul, sub_add_cancel, one_smul] at u
    exact Push.mix hs u.push
  · rw [h.q,h.q,h.q]
    ring

end Reel

namespace Lab
variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

lemma mount_convex {x y z : Reel C Ω α} (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (h : ℝ) (t u : Test P α) (a b : ℝ) :
    L.mount z h (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.mount x h (t + u.shift a) + s*L.mount y h (t + u.shift b) := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
    (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
  filter_upwards [Clock.eventually_ge 0] with d hd
  unfold raw
  rw [w.left,w.right,w.q hd, mul_sub, mul_sub, ← add_sub_add_comm]
  exact sub_le_sub (L.meter_convex
    (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
    hs ((w.mix hd).add (.refl _)) t u a b) le_rfl

private lemma bounded_flat (f : ℝ → ℝ) (B : ℝ) (bd : ∀ b, f b ≤ B)
    (cv : ∀ (a b s : ℝ), s ∈ Set.Ioo 0 1 → f ((1-s)*a+s*b) ≤ (1-s)*f a+s*f b)
    (x y : ℝ) : f x = f y := by
  suffices w : ∀ x y, f x ≤ f y from le_antisymm (w _ _) (w _ _)
  intro x y
  have t : Tendsto (fun s => (1-s)*f y + s*B) (𝓝[>] 0) (𝓝 (f y)) := by
    have h : Continuous (fun s => (1-s)*f y+s*B) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with s hs
  have h := cv y ((x-(1-s)*y)/s) s hs
  rw [mul_div_cancel₀ _ hs.1.ne', add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bd _) hs.1.le))

lemma mount_flat (M : ℝ → Reel C Ω α) (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    (h : ℝ) (t : Test P α) (a : ℝ) :
    L.mount (M a) h t = L.mount (M 0) h t := by
  obtain ⟨B,u⟩ := L.mount_bound (M 0) (hr 0) h t
  refine bounded_flat (fun r => L.mount (M r) h t) B
    (fun r => u _ (hr r) (reach r)) ?_ a 0
  intro x y s hs
  simpa only [Test.zero_shift, add_zero] using L.mount_convex (hr x) (hr y) (hr _)
    ⟨hs.1.le,hs.2.le⟩ (step x y s hs) h t 0 0 0

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Factory -/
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

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

lemma Roll.left_price (hx : x.Roll) (hy : y.Roll) (v : Flavor K) (hT : T.Good) :
    (x.prod y).price v (pull Prod.fst T) = x.price v T + y.price v 0 := by
  simpa [Config.prod] using hx.price_prod hy v hT good_zero

lemma Roll.H_left (hx : x.Roll) (hy : y.Roll) {A : Type} (f : α → A) :
    (x.prod y).H (f ∘ Prod.fst) = x.H f := by
  unfold H
  rw [← pull_send, hx.left_price hy _ good_send, hy.cold_zero, add_zero]

lemma Roll.residual_left (hx : x.Roll) (hy : y.Roll) {A : Type} (f : α → A) :
    (x.prod y).residual (f ∘ Prod.fst) = (x.residual f).prod (y.attach 0) := by
  apply Reel.ext
  · funext s; apply Shot.ext
    · simp only [residual, attach_cfg, prod_shot, Shot.cfg_prod, prod_port, Config.prod,
        map_zero, add_zero, map_add]
      rw [← pull_send, ← pull_scale, pull_pull, pull_pull, add_right_comm]
      rfl
    · rw [residual_q, prod_shot, Shot.q_prod, hx.H_left hy, prod_shot, Shot.q_prod,
        residual_q, attach_q, hy.cold_zero, mul_zero, add_zero, add_right_comm]
  · rfl

lemma Roll.attaching_zero (hx : x.Roll) (s) : ((x.attach 0).shot s) = x.shot s.rest := by
  apply Shot.ext <;> simp [hx.cold_zero]

lemma price_lag (hx : x.Roll) (hy : y.Stock)
    (v : Flavor K) {T : Config S K (α × β)} (hT : T.Good) :
    (x.prod (y.attach 0)).price v T = (x.prod y).price v T := by
  have hz := (hy.attach good_zero).roll
  have d (s t) : x.duet (y.attach 0) T s t = x.duet y T s t.rest := by
    unfold duet
    rw [hy.roll.attaching_zero]
    rfl
  apply le_antisymm
  · apply ge_of_tendsto ((hx.prod hy.roll).tendsto v hT)
    filter_upwards [Clock.eventually_ge 0] with s hs
    have h := hx.price_duet hz v hT hs (cons_nonneg le_rfl hs)
    rw [d] at h
    exact h
  · apply ge_of_tendsto ((hx.prod hz).tendsto v hT)
    filter_upwards [Clock.eventually_ge 0] with s hs
    rw [← duet_diag, d]
    exact hx.price_duet hy.roll v hT hs ((parts_nonneg _).mp hs).2

lemma Stock.price_residual_left (hx : x.Stock) (hy : y.Stock) {A : Type} (f : α → A)
    (v : Flavor K) {T : Config S K (α × β)} (hT : T.Good) :
    ((x.prod y).residual (f ∘ Prod.fst)).price v T =
      ((x.residual f).prod y).price v T := by
  rw [hx.roll.residual_left hy.roll, price_lag (hx.residual f).roll hy v hT]

lemma Roll.H_ignore (hx : x.Roll) (hy : y.Roll)
    {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ} (hz : z.Roll)
    {A : Type} (f : α × γ → A) :
    ((x.prod y).prod z).H (fun a => f (a.1.1,a.2)) = (x.prod z).H f := by
  have i := ((prod_assoc_iso x y z).trans
    ((Iso.refl x).prod (prod_comm_iso y z))).trans (prod_assoc_iso x z y).symm
  exact (i.H ((hx.prod hz).prod hy) (f ∘ Prod.fst)).trans ((hx.prod hz).H_left hy f)

variable {A : Type} {n : ℕ}

abbrev copies (x : Reel C Ω α) (n : ℕ) := pi (fun _ : Fin n => x)
abbrev batch (n : ℕ) (f : α → A) (a : Fin n → α) (i : Fin n) := f (a i)
abbrev senders (n : ℕ) (f : α → A) : (Fin n → α) × β → Fin n → A :=
  batch n f ∘ Prod.fst

lemma Ready.copies (hx : x.Ready) (n : ℕ) : (x.copies n).Ready := Ready.pi (fun _ => hx)

lemma Ready.cls_copies (hx : x.Ready) (n : ℕ) : (hx.copies n).cls = n • hx.cls := by
  simpa using cls_pi (fun _ : Fin n => hx)

lemma Ready.cap_copies (hx : x.Ready) (n : ℕ) : n * hx.cap ≤ (hx.copies n).cap := by
  unfold Ready.cap
  rw [hx.cls_copies]
  exact Classes.credit.nsmul _ _

variable {f : α → A}

lemma batch_onto (hf : Function.Surjective f) : Function.Surjective (batch n f) := by
  intro a
  choose u hu using fun i => hf (a i)
  exact ⟨u,funext hu⟩

lemma Ready.senders_onto (_hy : y.Ready) (hf : Function.Surjective f) :
    Function.Surjective (senders (β := β) n f) := by
  intro a
  obtain ⟨w,h⟩ := batch_onto hf a
  obtain ⟨i⟩ := (inferInstance : Nonempty Ω')
  exact ⟨(w,y.port i),h⟩

lemma price_machine (hx : x.Ready) (hy : y.Ready) (v : Flavor K)
    {T : Config S K ((Fin n → α) × β)} (hT : T.Good) :
    (((x.copies n).prod y).residual (senders n f)).price v T =
      (((x.residual f).copies n).prod y).price v T := by
  rw [senders, (hx.copies n).price_residual_left hy.toStock _ v hT]
  have p : Chase (((x.residual f).copies n).prod y)
      (((x.copies n).residual (batch n f)).prod y) 0 0 := by
    simpa [Config.prod] using
      (chase_residual_pi (fun _ : Fin n => hx.roll) (fun _ => f)).prod (Chase.refl y)
  have q := p.price (((hx.residual f).copies n).roll.prod hy.roll)
    (((hx.copies n).residual _).roll.prod hy.roll) v good_zero hT
  rw [zero_add,add_zero] at q
  exact q.symm

def output (x : Reel C Ω α) (f : α → A) (n : ℕ) (y : Reel C Ω' β)
    (T : Config S K ((Fin n → α) × β)) :=
  ((x.copies n).prod y).flight (senders n f) T

namespace Ready

/-- The packet rate. -/
def rate (hx : x.Ready) (f : α → A) := (hx.residual f).cap - hx.cap

lemma rate_nonneg (hx : x.Ready) (f : α → A) : 0 ≤ hx.rate f :=
  sub_nonneg.mpr ((hx.residual_ext f).cap hx _)

section
variable (hx : x.Ready) (hf : Function.Surjective f) (hy : y.Ready)
variable {T : Config S K ((Fin n → α) × β)} (hT : T.Good)
include hx hf hy hT

lemma output_ext :
    Extension ((x.copies n).prod y) (x.output f n y T) (senders n f) :=
  ((hx.copies n).prod hy).flight_ext (hy.senders_onto hf) hT

lemma output_ready : (x.output f n y T).Ready :=
  ((hx.copies n).prod hy).flight (hy.senders_onto hf) hT

lemma output_e : (x.output f n y T).e = n * x.H f := by
  rw [output, (((hx.copies n).prod hy).flight_result (hy.senders_onto hf) hT).2,
    senders, (hx.copies n).roll.H_left hy.roll]
  simpa using H_tuple (fun _ : Fin n => hx.roll) (fun _ => f)

lemma output_dom {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ}
    (hz : z.Ready) {B : Type} (g : (Fin n → A) × γ → B) :
    ((x.output f n y T).prod z).H g ≤
      ((x.copies n).prod z).H (g ∘ Prod.map (batch n f) id) :=
  ((hx.output_ext hf hy hT).dom hz g).trans
    ((hx.copies n).roll.H_ignore hy.roll hz.roll (g ∘ Prod.map (batch n f) id)).le

lemma output_cap :
    n * hx.cap + hy.cap ≤ (hx.output_ready hf hy hT).cap :=
  (add_le_add (hx.cap_copies n) le_rfl).trans
    (((hx.copies n).cap_prod hy).trans ((hx.output_ext hf hy hT).cap _ _))

lemma output_pot :
    (x.output f n y T).pot 0 ≤ (((x.residual f).copies n).prod y).pot T :=
  (((hx.copies n).prod hy).flight_pot (hy.senders_onto hf) hT).trans
    (pot_congr (fun v => price_machine hx hy v hT)).le

lemma output_ht (ε : ℝ)
    (h : (((x.residual f).copies n).prod y).pot T ≤
      n * ((hx.residual f).cap + ε) + hy.cap) :
    (hx.output_ready hf hy hT).ht ≤ n * (hx.rate f + ε) := by
  unfold ht
  apply (sub_le_sub ((hx.output_pot hf hy hT).trans h) (hx.output_cap hf hy hT)).trans
  unfold rate
  exact le_of_eq (by ring)

end

lemma factory (hx : x.Ready) (hf : Function.Surjective f) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (y : Bundle C) (T : Config S K ((Fin n → α) × y.α)) (hT : T.Good),
      0 < n ∧ (hx.output_ready hf y.st.ready hT).ht ≤ n * (hx.rate f + ε) := by
  obtain ⟨n,y,hn,h⟩ := (hx.residual f).tight ε hε
  rw [← cls_copies, ← prod_cls, cls_budget] at h
  obtain ⟨T,hT,h'⟩ : ∃ T : Config S K ((Fin n → α) × y.α), T.Good ∧
      (((x.residual f).copies n).prod y.st.reel).pot T <
        n * ((hx.residual f).cap + ε) + y.st.ready.cap := by
    by_contra! h'
    exact h.not_ge (le_budget h')
  exact ⟨n,y,T,hT,hn,hx.output_ht hf _ hT ε h'.le⟩

end Ready

omit [NumberField K] in
lemma send_range (f : α → A) (d : ℝ) :
    send d (Set.rangeFactorization f) = (send d f : Config S K α) := by
  exact record_congr _ (fun _ _ => Subtype.ext_iff)

lemma H_range (f : α → A) : x.H (Set.rangeFactorization f) = x.H f := by
  unfold H
  rw [send_range]

lemma residual_range (f : α → A) :
    x.residual (Set.rangeFactorization f) = x.residual f := by
  unfold residual
  rw [send_range]

lemma Ready.cap_congr {y : Reel C Ω α} (h : x = y) (hx : x.Ready) (hy : y.Ready) :
    hx.cap = hy.cap := by cases h; rfl

lemma Ready.rate_range (hx : x.Ready) (f : α → A) :
    hx.rate (Set.rangeFactorization f) = hx.rate f :=
  congrArg (· - hx.cap) (cap_congr (residual_range f) _ _)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Liquidity -/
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

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}


def up (x : Reel C Ω α) (v : Flavor K) (T : Config S K α) :=
  x.price v T - x.price v 0

@[simp] lemma up_zero (v : Flavor K) : x.up v 0 = 0 := sub_self _

lemma Roll.up_cold (hx : x.Roll) (T : Config S K α) : x.up .cold T = x.price .cold T := by
  rw [up,hx.cold_zero,sub_zero]

lemma Iso.up {e E} (i : x.Iso y e E) (hy : y.Roll) (v : Flavor K)
    {T : Config S K β} (hT : T.Good) : x.up v (pull e T) = y.up v T := by
  have h := i.price hy v good_zero
  rw [map_zero] at h
  unfold Reel.up; rw [h,i.price hy v hT]

/-- Negative offset from finite places. -/
def localSum (x : Reel C Ω α) :=
  x.pot 0 - wt K * (∑ w, x.price (.arch w) 0)

lemma Roll.local_tendsto (hx : x.Roll) :
    Tendsto (fun s => wt K * ∑ v ∈ s, x.price (.fin v) 0) atTop (𝓝 x.localSum) := by
  refine ((hx.tendsto_pot good_zero).sub_const _).congr ?_
  intro s
  simp [flux, profile, hx.cold_zero, mul_add]

lemma Roll.local_nonpos (hx : x.Roll) : x.localSum ≤ 0 := by
  refine le_of_tendsto hx.local_tendsto (Eventually.of_forall fun _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos weight_nonneg (Finset.sum_nonpos
    (fun v _ => (hx.fin_le v good_zero).trans hx.cold_zero.le))

lemma Roll.local_rebate (hx : x.Roll) (hy : y.Roll)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ)
    (hr : ∀ v ∈ s, y.price (.fin v) 0 + r v ≤ x.price (.fin v) 0) :
    y.localSum + wt K * (∑ v ∈ s, r v) ≤ x.localSum := by
  rw [add_comm, ← le_sub_iff_add_le]
  apply ge_of_tendsto (hx.local_tendsto.sub hy.local_tendsto)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  exact (Finset.sum_le_sum (fun v hv => le_sub_iff_add_le'.mpr (hr v hv))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun v _ _ => sub_nonneg.mpr (h v)))

lemma Roll.local_mono (hx : x.Roll) (hy : y.Roll)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0) : y.localSum ≤ x.localSum := by
  simpa using hx.local_rebate hy h ∅ 0 (by simp)

namespace Ready

variable {t u : Arch K → Config S K α}

def liquid (hx : x.Ready) (t : Arch K → Config S K α) :=
  hx.ht + wt K * ∑ w, x.up (.arch w) (t w)

lemma liquid_eq (hx : x.Ready) (t : Arch K → Config S K α) :
    hx.liquid t = x.localSum - hx.cap + wt K * ∑ w, x.price (.arch w) (t w) := by
  unfold liquid ht localSum up
  rw [Finset.sum_sub_distrib]; ring

lemma liquid_zero (hx : x.Ready) : hx.liquid 0 = hx.ht := by simp [liquid]

lemma liquid_bound (hx : x.Ready) (b : Arch K → ℝ)
    (h : ∀ w, x.price (.arch w) (t w) ≤ b w) :
    hx.liquid t ≤ wt K * ∑ w, b w := by
  rw [liquid_eq]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr (hx.roll.local_nonpos.trans hx.cap_nonneg))).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => h w)) weight_nonneg)

lemma liquid_compare (hx : x.Ready) (hy : y.Ready)
    {u : Arch K → Config S K β}
    (hc : hx.cap ≤ hy.cap)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (a : ∀ w, y.price (.arch w) (u w) ≤ x.price (.arch w) (t w)) :
    hy.liquid u ≤ hx.liquid t := by
  rw [liquid_eq, liquid_eq]
  exact add_le_add (sub_le_sub (hx.roll.local_mono hy.roll h) hc)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => a w)) weight_nonneg)

lemma liquid_mono (hx : x.Ready)
    (h : ∀ w, x.price (.arch w) (t w) ≤ x.price (.arch w) (u w)) :
    hx.liquid t ≤ hx.liquid u :=
  hx.liquid_compare hx le_rfl (fun _ => le_rfl) h

lemma liquid_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E)
    {t : Arch K → Config S K β} (ht : ∀ w, (t w).Good) :
    hx.liquid (fun w => pull e (t w)) = hy.liquid t := by
  unfold liquid
  simp only [hx.ht_iso hy i, i.up hy.roll _ (ht _)]

lemma liquid_pi {I : Type} [Fintype I] {Ω α : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {x : ∀ i, Reel C (Ω i) (α i)} (hx : ∀ i, (x i).Ready)
    {t : ∀ i, Arch K → Config S K (α i)} (ht : ∀ i w, (t i w).Good) :
    (Ready.pi hx).liquid (fun w => ∑ i, pull (proj i) (t i w)) ≤
      ∑ i, (hx i).liquid (t i) := by
  unfold liquid
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine add_le_add (ht_pi hx) ?_
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  unfold up
  rw [price_pi (fun i => (hx i).roll) _ (fun i => ht i w),
      base_pi (fun i => (hx i).roll), Finset.sum_sub_distrib]

lemma liquid_rebate (hx : x.Ready) (hy : y.Ready) {u : Arch K → Config S K β}
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ) (d : Arch K → ℝ)
    (hr : ∀ v ∈ s, y.price (.fin v) 0 + r v ≤ x.price (.fin v) 0)
    (hd : ∀ w, y.price (.arch w) (u w) + d w ≤ x.price (.arch w) (t w)) :
    hy.liquid u + (hy.cap - hx.cap) +
      wt K * (∑ v ∈ s, r v) + wt K * ∑ w, d w ≤ hx.liquid t := by
  rw [liquid_eq, liquid_eq]
  calc
    _ = (y.localSum + wt K * ∑ v ∈ s, r v) - hx.cap +
        wt K * ∑ w, (y.price (.arch w) (u w) + d w) := by
      rw [Finset.sum_add_distrib]; ring
    _ ≤ _ := add_le_add (sub_le_sub (hx.roll.local_rebate hy.roll h s r hr) le_rfl)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hd w)) weight_nonneg)

lemma kernel_rebate (hx : x.Ready) (f : α → β) (ht : ∀ w, (t w).Good)
    (d : Arch K → ℝ) (hd : ∀ w, 0 ≤ d w)
    (s : Finset (FinPlace K)) (a : FinPlace K → ℝ) (ha : ∀ v ∈ s, 0 ≤ a v) :
    (hx.residual f).liquid t + hx.rate f +
      (∑ v ∈ s, wt K * (a v * x.H f - x.up (.fin v) (send (a v) f))) +
      wt K * (∑ w, d w * x.H f) ≤ hx.liquid (fun w => t w + send (d w) f) := by
  rw [← Finset.mul_sum]
  apply hx.liquid_rebate (hx.residual f)
    (fun v => hx.residual_price (.fin v) f good_zero)
  · intro v hv
    have h := hx.residual_bound (.fin v) f good_zero (ha v hv)
    rw [add_zero] at h
    unfold up
    linarith only [h]
  · intro w
    rw [add_comm (t w)]
    exact le_sub_iff_add_le.mp (hx.residual_bound _ f (ht w) (hd w))

end Ready
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Run -/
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

open Flow (Ports Test Read)
variable {P : Flow.Ports} {v : Flavor K}

namespace Reel

variable {x : Reel C Ω α} {y : Reel C Ω' β} {h : ℝ}

lemma Anchor.prod (hx : x.Anchor h) (hy : y.Anchor h) : (x.prod y).Anchor h := by
  filter_upwards [hx,hy] with s a b
  exact (a.pull Prod.fst).add.pair (b.pull Prod.snd).add_left

lemma Iso.anchor {e E} (i : x.Iso y e E) (hy : y.Anchor h) : x.Anchor h := by
  filter_upwards [hy] with s b
  rw [i.shot]
  apply (b.pull E).mono
  rw [← i.port]
  exact fun _ _ a => e.injective a

lemma Anchor.pi {I : Type} [Fintype I] {Ω α : I → Type} {x : ∀ i, Reel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Anchor h) : (pi x).Anchor h := by
  filter_upwards [eventually_all.mpr hx] with s a
  rw [pi_cfg]
  exact RD.tuple (fun i => RD.of_sum (Finset.mem_univ i) ((a i).pull (proj i)))

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Ready.anchor (hx : x.Ready) (a : h ≤ 0) : x.Anchor h :=
  hx.behind.recover hx.ported a

lemma Ready.anchor_start (hx : x.Ready) {s : ℝ} (a : h ≤ s) :
    (x.placeAt s).Anchor h := by
  filter_upwards [hx.anchor (sub_nonpos.mpr a)] with d b
  have g := b.shift s
  rw [Scene.shift_core,sub_add_cancel] at g
  exact g

lemma Anchor.free (a : x.Anchor h) (hx : x.Roll)
    (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    x.price v (send h id + T) = x.price v T := by
  rw [add_comm]
  exact hx.record_free v hT (a.mono fun _ g => g.add)

/-- Mounted at any sufficiently low anchor. -/
structure Run (x : Reel C Ω α) : Prop extends Roll x where
  anchors : ∀ᶠ h in atBot, x.Anchor h

lemma Ready.run (hx : x.Ready) : x.Run :=
  ⟨hx.roll,(eventually_le_atBot 0).mono fun _ => hx.anchor⟩

lemma Ready.run_start (hx : x.Ready) (s : ℝ) : (x.placeAt s).Run :=
  ⟨hx.roll.placeAt s,(eventually_le_atBot s).mono fun _ => hx.anchor_start⟩

lemma Iso.run {e E} (i : x.Iso y e E) (hy : y.Run) : x.Run :=
  ⟨i.roll hy.toRoll, hy.anchors.mono fun _ => i.anchor⟩

lemma Run.prod (hx : x.Run) (hy : y.Run) : (x.prod y).Run :=
  ⟨hx.toRoll.prod hy.toRoll,(hx.anchors.and hy.anchors).mono fun _ g => g.1.prod g.2⟩

lemma Run.pi {I : Type} [Fintype I] {Ω α : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {x : ∀ i, Reel C (Ω i) (α i)}
    (hx : ∀ i, (x i).Run) : (pi x).Run :=
  ⟨Roll.pi (fun i => (hx i).toRoll),
    (eventually_all.mpr (fun i => (hx i).anchors)).mono fun _ => Anchor.pi⟩

end Reel

namespace Lab

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (L : Lab C v P) {x : Reel C Ω α} {y : Reel C Ω' β}

def pay (x : Reel C Ω α) (t : Test P α) :=
  limUnder atBot (fun h => L.mount x h t) - x.price v 0

lemma pay_eq (hx : x.Run) {h} (a : x.Anchor h) (t : Test P α) :
    L.pay x t = L.mount x h t - x.price v 0 := by
  have k : Tendsto (fun d => L.mount x d t) atBot (𝓝 (L.mount x h t)) :=
    tendsto_const_nhds.congr'
      (hx.anchors.mono fun _ b => L.mount_anchor hx.toRoll a b t)
  rw [pay,k.limUnder_eq]

lemma pay_plain (hx : x.Run) {t : Test P α} (ht : tape t = 0) :
    L.pay x t = x.up v (manifest S K t) := by
  obtain ⟨h,a⟩ := hx.anchors.exists
  rw [L.pay_eq hx a,L.mount_plain hx.toRoll h ht,a.free hx.toRoll v (good_manifest _ _ _)]
  rfl

lemma pay_exact (hx : x.Run) (d : ℝ) (f : α → β) :
    L.pay x (.exact d f) = x.up v (send d f) := by
  rw [L.pay_plain hx (tape_exact ..),manifest_exact]

lemma pay_zero (hx : x.Run) : L.pay x 0 = 0 := by
  rw [L.pay_plain hx (map_zero _),map_zero,Reel.up_zero]

private lemma low (t : Test P α) :
    ∀ᶠ h : ℝ in atBot, ∀ r ∈ t, h ≤ r.depth := by
  induction t using Test.induction with
  | zero => simp
  | step r t ih =>
    filter_upwards [eventually_le_atBot r.depth,ih] with h a b
    intro z hz
    rcases Test.mem_add.mp hz with g|g
    · rwa [Test.mem_singleton.mp g]
    · exact b z g

lemma pay_mono (hx : x.Run) {t u : Test P α} (g : t ≤ u) :
    L.pay x t ≤ L.pay x u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and (low t)).exists
  rw [L.pay_eq hx a,L.pay_eq hx a]
  exact sub_le_sub (L.mount_mono hx.toRoll g b) le_rfl

lemma pay_iso {e E} (i : x.Iso y e E) (hy : y.Run) (t : Test P β) :
    L.pay x (t.pull e) = L.pay y t := by
  obtain ⟨h,b⟩ := hy.anchors.exists
  rw [L.pay_eq (i.run hy) (i.anchor b),L.pay_eq hy b,L.mount_iso i hy.toRoll]
  have h := i.price hy.toRoll v good_zero
  rw [map_zero] at h
  rw [h]

lemma pay_iso_same {y : Reel C Ω' α} {E} (i : x.Iso y (.refl _) E)
    (hy : y.Run) (t : Test P α) : L.pay x t = L.pay y t := by
  simpa using L.pay_iso i hy t

lemma pay_prod (hx : x.Run) (hy : y.Run) (t : Test P α) (u : Test P β) :
    L.pay (x.prod y) (t.pull Prod.fst + u.pull Prod.snd) = L.pay x t + L.pay y u := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq (hx.prod hy) (a.prod b), L.pay_eq hx a, L.pay_eq hy b,
    L.mount_prod hx.toRoll hy.toRoll, hx.toRoll.base_prod hy.toRoll, add_sub_add_comm]

lemma pay_convex {y z : Reel C Ω α} (hx : x.Run) (hy : y.Run) (hz : z.Run)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (p : x.price v 0 = z.price v 0) (q : y.price v 0 = z.price v 0)
    (t u : Test P α) (a b : ℝ) :
    L.pay z (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.pay x (t + u.shift a) + s*L.pay y (t + u.shift b) := by
  obtain ⟨h,i,j,k⟩ := (hx.anchors.and (hy.anchors.and hz.anchors)).exists
  rw [L.pay_eq hx i, L.pay_eq hy j, L.pay_eq hz k,p,q,mul_sub,mul_sub,
    ← add_sub_add_comm, ← add_mul, sub_add_cancel, one_mul]
  exact sub_le_sub (L.mount_convex hx.toRoll hy.toRoll hz.toRoll hs w h t u a b) le_rfl

lemma pay_move {y : Reel C Ω α} (hx : x.Run) (hy : y.Run)
    (p : x.price v 0 = y.price v 0)
    {t : Test P α} (ht : tape t = 0)
    (M : ℝ → Reel C Ω α)
    (zero : M 0 = y)
    (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    {d : ℝ} (c : Reel.Chase x (M 1) (manifest S K t) d)
    (u : Test P α) :
    L.pay x (u+t) = L.pay y u + d := by
  obtain ⟨h,a,b⟩ := (hx.anchors.and hy.anchors).exists
  rw [L.pay_eq hx a, L.pay_eq hy b, p, add_comm u,
    L.mount_chase hx.toRoll (hr 1) c ht, L.mount_flat M hr reach step, zero, add_sub_right_comm]

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Support -/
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

/-- Collapsed test is free at non-archimedean and cold prices. -/
lemma cost_collapse_na (C : Costs S K) [Finite α] [Nonempty α]
    {x : Config S K α} {v : Flavor K} (hv : v.NA)
    (hx : x.Valid) {f : α → β} (hh : x.Holds 0 f)
    (T : Config S K β) :
    C.cost v (x + pull f (scale 0 T)) = C.cost v x := by
  induction T using Config.induction_on generalizing x with
  | zero => simp
  | add u g ih ik =>
    rw [map_add, map_add, ← add_assoc]
    exact (ik (hx.add ((good_pull _).mpr (good_collapse u))) hh.add).trans (ih hx hh)
  | record p g =>
    rw [scale_record, Scene.zero_smul_site, pull_record]
    exact C.free _ hx (hh.comp g)
  | mask b g =>
    rw [scale_mask, zero_mul, zero_mul, pull_mask, C.mask_zero hv hx]
    exact C.free _ hx (hh.comp g)

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T U : Config S K α}

lemma Stock.collapse_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (T : Config S K α) (hU : U.Good) :
    x.price v (Config.scale 0 T + U) = x.price v U := by
  apply hx.roll.eq_raw v ((good_collapse T).add hU) hU
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [trial_cfg, map_add, add_comm (pull _ (Config.scale 0 T)), ← add_assoc]
  exact cost_collapse_na C hv (hx.trial_valid hU hs) (hx.ported hs).add T

lemma Stock.inc_push (hx : x.Stock) (v : Flavor K)
    {V W : Config S K α} (p : Push T V W) (hT : T.Good) (hV : V.Good) (hU : U.Good) :
    x.price v (W + U) ≤ x.price v (T + U) + x.price .cold V := by
  have h := hx.price_push v (hT.add hU) (hV.add (good_collapse U))
    (p.add (Push.stationary U))
  rwa [hx.roll.collapse hx.ported hV] at h

lemma Stock.inc_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (hT : T.Good) (hU : U.Good) :
    x.price v (T + U) ≤ x.price v U + x.price .cold T := by
  have p := Push.along T le_rfl zero_le_one
  rw [zero_add,scale_one] at p
  have h := hx.inc_push v p (good_collapse T) hT hU
  rwa [hx.collapse_na hv T hU] at h

lemma Stock.up_na (hx : x.Stock) {v : Flavor K} (hv : v.NA) (hT : T.Good) :
    x.up v T ≤ x.price .cold T :=
  sub_le_iff_le_add'.mpr (by simpa using hx.inc_na hv hT good_zero)

/-- Upgrade by the test T, promoting after installation. -/
def upgrade (x : Reel C Ω α) (T : Config S K α) := (x.attach T).promote

def loss (x : Reel C Ω α) (T : Config S K α) := x.e - (x.upgrade T).e

@[simp] lemma upgrade_port : (x.upgrade T).port = x.port := rfl

lemma Stock.upgrade (hx : x.Stock) (hT : T.Good) : (x.upgrade T).Ready :=
  (hx.attach hT).promote

lemma Stock.upgrade_ext (hx : x.Stock) (hT : T.Good) : Extension x (x.upgrade T) id :=
  (hx.attach_ext hT).trans (hx.attach hT).promote_ext

lemma Stock.loss_nonneg (hx : x.Stock) (hT : T.Good) : 0 ≤ x.loss T :=
  sub_nonneg.mpr ((hx.upgrade_ext hT).H hx.roll (hx.upgrade hT).roll id)

lemma Stock.upgrade_e (hx : x.Stock) (hT : T.Good) :
    (x.upgrade T).e = (x.attach T).e :=
  (hx.attach hT).promote_e

lemma Stock.upgrade_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (x.upgrade T).price v U ≤ x.price v (Config.scale s T + U) - s * x.price .cold T :=
  ((hx.attach hT).promote_price v hU).trans (hx.attach_upper v hT hU hs)

lemma Stock.upgrade_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (hT : T.Good) (hU : U.Good) : (x.upgrade T).price v U ≤ x.price v U := by
  apply (hx.upgrade_base v hT hU le_rfl).trans
  rw [hx.collapse_na hv T hU, zero_mul, sub_zero]

namespace Ready

variable (hx : x.Ready)
include hx

lemma upgrade_cap (hT : T.Good) : hx.cap ≤ (hx.upgrade hT).cap :=
  (hx.upgrade_ext hT).cap _ _

lemma moved (v : Flavor K) (hT : T.Good) {d : ℝ} (hd : 0 ≤ d) :
    x.price v (T + send d id) = x.price v (shift (-d) T) + d * x.e := by
  rw [add_comm, ← hx.move hd v ((good_shift (-d)).mpr hT), shift_shift,
    neg_add_cancel, shift_zero]

private lemma neg_limit (hT : T.Good) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun t => x.price .cold (shift (-u) (scale t T)) - t * x.price .cold T)
      atTop (𝓝 (-(u * x.loss T))) := by
  have h := (hx.attach_tendsto .cold hT (good_send (f := id) (d := u))).sub_const (u*x.e)
  rw [(hx.attach hT).send_price id hu] at h
  rw [loss,hx.upgrade_e hT,mul_sub,neg_sub]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hx.moved .cold (hT.scale ht) hu]
  ring

/-- Support price inequality. The upgrade loss behaves like a subgradient
for the shift cost of T. -/
lemma support (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    (x.upgrade T).price v U ≤
      x.price v (shift u (scale s T) + U) - s * x.price .cold T - u * x.loss T := by
  rcases le_total 0 u with hu | hu
  · rw [sub_eq_add_neg _ (u*_)]
    apply ge_of_tendsto ((hx.neg_limit hT hu).const_add _)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have p := (Push.along T hs ht).shift u (-u)
    rw [add_neg_cancel, shift_zero] at p
    have q := hx.inc_push v p ((good_shift _).mpr (hT.scale hs))
      ((good_shift _).mpr (hT.scale ht)) hU
    exact (hx.upgrade_base v hT hU (add_nonneg hs ht)).trans
      ((sub_le_sub q le_rfl).trans (by apply le_of_eq; ring))
  · have hd := neg_nonneg.mpr hu
    apply ((hx.attach hT).promote_bound v hU hd).trans
    apply (sub_le_sub (hx.attach_upper v hT
      (good_send.add ((good_shift _).mpr hU)) hs) le_rfl).trans
    apply le_of_eq
    rw [add_comm (send (-u) id), ← add_assoc, hx.moved v
      ((hT.scale hs).add ((good_shift _).mpr hU)) hd, neg_neg, map_add,
      shift_shift, neg_add_cancel, shift_zero, loss, hx.upgrade_e hT]
    ring

lemma slope (hT : T.Good) (u : ℝ) :
    x.price .cold T + u * x.loss T ≤ x.price .cold (shift u T) := by
  have h := hx.support .cold hT good_zero zero_le_one u
  rw [(hx.upgrade hT).roll.cold_zero, add_zero, scale_one, one_mul] at h
  linarith only [h]

lemma upgrade_record (v : Flavor K) (p : S.Site) (f : α → β) (hU : U.Good) :
    (x.upgrade (record p f)).price v U ≤ x.price v U := by
  apply (hx.upgrade_base v good_record hU le_rfl).trans
  rw [scale_record, Scene.zero_smul_site, ← Scene.core_zero, hx.send_zero v hU,
    zero_mul, sub_zero]

lemma flank_liquid (p : S.Site) (f : α → β) {t : Arch K → Config S K α}
    (ht : ∀ w, (t w).Good) :
    (hx.upgrade (good_record (p := p) (f := f))).liquid t ≤ hx.liquid t :=
  hx.liquid_compare _ (hx.upgrade_cap good_record)
    (fun _ => hx.upgrade_record _ _ _ good_zero)
    (fun w => hx.upgrade_record _ _ _ (ht w))

end Ready
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Fresh -/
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

namespace Reel

/-- Fresh raw stock. -/
def germ (C : Costs S K) (α : Type) : Reel C α α :=
  ⟨fun _ => ⟨send 0 id, 0⟩, id⟩

@[simp] lemma germ_cfg (s) : ((germ C α).shot s).cfg = send 0 id := rfl
@[simp] lemma germ_q (s) : ((germ C α).shot s).q = 0 := rfl
@[simp] lemma germ_port : (germ C α).port = id := rfl

variable [Finite α] [Nonempty α]

lemma cost_full (C : Costs S K) (v : Flavor K) (p : S.Site) :
    C.cost v (record p (@id α)) = 0 := by
  have h := C.pair v α (Scene.Step.refl p)
  rwa [C.free v valid_id holds_record, zero_mul] at h

lemma germ_bill (s) (v : Flavor K) : ((germ C α).shot s).bill v = 0 := by
  rw [Shot.bill, germ_cfg, germ_q, sub_zero]
  exact cost_full ..

lemma germ_stock : (germ C α).Stock where
  light := Light.const _
  valid _ := valid_id
  capture _ := by simp [germ_bill]
  onto := Function.surjective_id
  ported := fun _ _ => holds_record
  joined := ⟨rfl,rfl,fun _ _ => ⟨by
    simp only [germ_cfg]
    simpa only [add_zero] using Push.core (S := S) (K := K) (@id α) 0 0, by simp⟩⟩
  hom := by
    intro r hr s hs
    apply Shot.ext
    · rw [germ_cfg, Shot.cfg_scale, germ_cfg, scale_send hr, mul_zero]
    · simp

lemma germ_price (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    (germ C α).price v T = C.cost v (send 0 id + T) := by
  refine tendsto_nhds_unique (germ_stock.roll.tendsto v hT) ?_
  simp [Shot.bill]

lemma germ_base (v : Flavor K) : (germ C α).price v 0 = 0 := by
  rw [germ_price v good_zero,add_zero]
  exact cost_full ..

lemma germ_e : (germ C α).e = Real.log (Nat.card α) := by
  have step : Scene.Step (S.core 0) (S.core 1) 1 := by
    simpa using Scene.Step.core (S := S) 0 1
  rw [e,H,germ_price _ good_send,C.pair _ α step,one_mul]

def fresh (C : Costs S K) (α : Type) [Finite α] [Nonempty α] := (germ C α).promote

lemma fresh_ready : (fresh C α).Ready := germ_stock.promote

lemma fresh_e : (fresh C α).e = Real.log (Nat.card α) :=
  germ_stock.promote_e.trans germ_e

lemma fresh_ht : (fresh_ready (C := C) (α := α)).ht = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) fresh_ready.ht_nonneg
  apply germ_stock.promote_pot.trans
  apply le_trans _ fresh_ready.cap_nonneg
  simp [pot,flux,profile,germ_base]

lemma fresh_bound (v : Flavor K) {T : Config S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (fresh C α).price v T ≤ C.cost v (send 0 id + send (-s) id + T)
      - s * Real.log (Nat.card α) := by
  apply (germ_stock.promote_bound v hT hs).trans
  rw [germ_price v (good_send.add ((good_shift s).mpr hT)), germ_e]
  have g : (send 0 id + send (-s) id + T).Valid :=
    (valid_id.add good_send).add hT
  rw [← C.shift v g s, map_add, map_add, shift_send, shift_send, neg_add_cancel,
    zero_add, add_comm (send s id) (send 0 id), add_assoc]

variable {I : Type} [Fintype I]

def array (S : Scene) (b : I → Band) (f : I → α → 𝓞 K) : Config S K α :=
  ∑ i, mask (b i) (f i) 0 1

variable {b : I → Band} {f : I → α → 𝓞 K}

omit [NumberField K] [Finite α] [Nonempty α] in
lemma good_array : (array S b f).Good := by simp [array]

def mark (C : Costs S K) (b : I → Band) (f : I → α → 𝓞 K) :=
  (fresh C α).upgrade (array S b f)

lemma mark_ready : (mark C b f).Ready := fresh_ready.upgrade good_array

lemma mark_bound (v : Flavor K) {T : Config S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (mark C b f).price v T ≤ C.cost v (cluster S b f s + T)
      - s * (Real.log (Nat.card α) + (fresh C α).price .cold (array S b f)) := by
  apply (fresh_ready.upgrade_base v good_array hT hs).trans
  rw [mul_add, sub_add_eq_sub_sub]
  apply sub_le_sub _ le_rfl
  apply (fresh_bound v ((good_array.scale hs).add hT) hs).trans
  simp [array, cluster, send, add_assoc]

lemma mark_cert
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {w : Arch K} {d : ℝ} (hd : 0 < d) {g : α → β} (c : Cert b f g w d) :
    (mark C b f).price (.arch w) (send d g) ≤ d * rangeLog g + c.bound := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s,h,hs⟩ := ((C.cert hd c hε).and (eventually_ge_atTop 0)).exists
  apply (mark_bound _ good_send hs).trans
  rw [sub_le_iff_le_add, add_comm _ (s*_)]
  apply h.trans
  rw [add_assoc, add_assoc, add_assoc (d*_)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl rate) hs) le_rfl

lemma mark_ticket
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {U : Arch K → Type} (r : ∀ w, α → U w) (d : Arch K → ℝ) (hd : ∀ w, 0 < d w)
    (c : ∀ w, Cert b f (r w) w (d w)) :
    (mark_ready (C := C) (b := b) (f := f)).liquid (fun w => send (d w) (r w)) ≤
      wt K * ∑ w, (d w * rangeLog (r w) + (c w).bound) :=
  mark_ready.liquid_bound _ (fun w => mark_cert rate (hd w) (c w))

end Reel

lemma rangeLog_comp (f : α → β) {g : Ω → α} (hg : Function.Surjective g) :
    rangeLog (f ∘ g) = rangeLog f := by
  unfold rangeLog
  rw [Set.range_comp,hg.range_eq,Set.image_univ]

lemma Reel.Stock.size [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} (hx : x.Stock) (f : α → β) :
    x.H f ≤ rangeLog f := by
  rw [H, ← zero_add (rangeLog f), ← hx.roll.cold_zero]
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_send)
    ((hx.roll.tendsto_base _).add_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  have p := C.move .cold (Scene.Step.core 0 1)
    ((hx.valid hs).record (f := f ∘ x.port))
  rw [rangeLog_comp f hx.onto, Scene.core_zero, C.free _ (hx.valid hs) ((hx.ported hs).comp f)] at p
  rw [Shot.bill, trial_cfg, pull_send, trial_q, Shot.bill, sub_add_eq_add_sub]
  exact sub_le_sub (by simpa using p) le_rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Kit -/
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

/-- Free copies at cold. -/
def Reel.ray [Finite Ω] [Nonempty Ω] (x : Reel C Ω α) (p : S.Site) : Prop :=
  x.price .cold (record p id) = 0

abbrev flavor : Option (FinPlace K) → Flavor K
  | none => .cold
  | some v => .fin v

omit [NumberField K] in
lemma flavor_na (v : Option (FinPlace K)) : (flavor v).NA := by cases v <;> constructor

/-- Data we will need to choose for probes. -/
structure Kit (C : Costs S K) where
  lab (v : Option (FinPlace K)) : Lab C (flavor v) (ports S v)
  world {α : Type} (x : Station C α) (v : FinPlace K) : Spectrum.World S v.1 α

namespace Kit

def setup (k : Kit C) : Setup K S where
  carrier := Station C
  finite := Station.finite
  nonempty := Station.nonempty
  liquid x t := x.ready.liquid (fun w => manifest S K (t w))
  cost v _ _ _ x _ e s t := (k.lab v).pay
    ((Reel.pi fun i => (x i).reel.placeAt (s i)).rename e (.refl _)) t
  ray x := x.reel.ray
  world := k.world

abbrev flow (k : Kit C) := k.setup.flow

variable {k : Kit C}

abbrev st (x : Desk k.setup α) : Station C α := x
abbrev box (k : Kit C) (x : Station C α) : Desk k.setup α := x

lemma liquid_eq (x : Desk k.setup α) (t : Ticket K α) :
    x.liquid t = (st x).ready.liquid (fun w => manifest S K (t w)) := rfl

lemma ht_eq (x : Desk k.setup α) : x.ht = (st x).ready.ht := by
  rw [Desk.ht,liquid_eq]
  simp only [Pi.zero_apply, map_zero]
  exact (st x).ready.liquid_zero

variable (c : Ctx k.flow)

abbrev item (i : c.I) := st (c.desk i).2
abbrev labels := ∀ i, (item c i).Ω

def part (s : c.I → ℝ) (i : c.I) := (item c i).reel.placeAt (s i)

/-- Rigging a context. -/
def rig (s : c.I → ℝ) : Reel C (labels c) c.Ω :=
  (Reel.pi (part c s)).rename c.symbols (.refl _)

lemma Q_eq (v) (s) (t) : c.Q v s t = (k.lab v).pay (rig c s) t := rfl

lemma parts_run (s) (i) : (part c s i).Run :=
  (item c i).ready.run_start (s i)

lemma rig_iso (s) : (rig c s).Iso (Reel.pi (part c s)) c.symbols (.refl _) :=
  Reel.rename_iso ..

lemma rig_run (s) : (rig c s).Run :=
  (rig_iso c s).run (Reel.Run.pi (parts_run c s))

lemma rig_anchor {s} {h} (hh : ∀ i, h ≤ s i) : (rig c s).Anchor h :=
  (rig_iso c s).anchor (Reel.Anchor.pi (fun i => (item c i).ready.anchor_start (hh i)))

lemma rig_behind (s) : (rig c s).Behind :=
  (rig_iso c s).behind (Reel.Behind.pi (fun i => (item c i).ready.behind.placeAt _))

lemma rig_zero_iso :
    (rig c 0).Iso (Reel.pi (fun i => (item c i).reel)) c.symbols (.refl _) := by
  have eq : part c 0 = fun i => (item c i).reel := by funext i; simp [part]
  rw [← eq]
  exact rig_iso c _

lemma rig_ready : (rig c 0).Ready :=
  (rig_zero_iso c).ready (Reel.Ready.pi (fun i => (item c i).ready))

lemma rig_sym (s) (a) (i) :
    c.sym i ((rig c s).port a) = (item c i).reel.port (a i) :=
  congrFun ((rig_iso c s).comm a) i

lemma rig_port (s) (a) :
    c.symbols ((rig c s).port a) = fun i => (item c i).reel.port (a i) :=
  (rig_iso c s).comm a

lemma rig_shot (s) (t) :
    (rig c s).shot t =
      ∑ i, Shot.pull (proj i) (Shot.shift (s i) ((item c i).reel.shot t)) := by
  rw [(rig_iso c s).shot]
  change Shot.pull id _ = _
  rw [Shot.pull_id]
  rfl

lemma rig_cfg (s) (t) :
    ((rig c s).shot t).cfg = ∑ i,
      pull (proj i) (shift (s i) ((item c i).reel.shot t).cfg) := by
  simp [rig_shot, Shot.cfg_sum]

lemma rig_start (s) (i) {t : Clock} (ht : 0 ≤ t) :
    ((rig c s).shot t).cfg.Holds (S.core (s i)) (c.sym i ∘ (rig c s).port) := by
  rw [rig_cfg]
  apply holds_sum (Finset.mem_univ i)
  have eq : c.sym i ∘ (rig c s).port = (item c i).reel.port ∘ proj i :=
    funext (fun a => rig_sym c s a i)
  rw [eq]
  apply Holds.pull
  rw [← zero_add (s i), ← Scene.shift_core]
  simpa using ((item c i).ready.ported ht).shift (s i)

lemma rig_base (s) (v : Flavor K) :
    (rig c s).price v 0 = ∑ i, (item c i).reel.price v 0 := by
  have r := fun i => (parts_run c s i).toRoll
  have h := (rig_iso c s).price (Reel.Roll.pi r) v good_zero
  rw [map_zero] at h
  rw [h,Reel.base_pi r]
  exact Finset.sum_congr rfl (fun i _ => (item c i).ready.roll.placeAt_base _ v)

lemma Q_exact (v) (s) (d : ℝ) (f : c.Ω → α) :
    c.Q v s (.exact d f) = (rig c s).up (flavor v) (send d f) := by
  rw [Q_eq,Lab.pay_exact _ (rig_run c s)]

lemma Q_cold (s) (t : Exact c.Ω) :
    c.Q none s t = (rig c s).price .cold (manifest S K t) := by
  rw [Q_eq, (k.lab none).pay_plain (rig_run c s) (plain_tape t)]
  exact (rig_run c s).toRoll.up_cold _

lemma Q_widen (v) (s) (t : Exact c.Ω) :
    c.Q v s (widen t) = (rig c s).up (flavor v) (manifest S K t) := by
  rw [Q_eq, (k.lab v).pay_plain (rig_run c s) (widen_tape t),widen_manifest]

lemma ent_eq (f : c.Ω → α) : c.ent f = (rig c 0).H f := by
  rw [Flow.Ctx.ent,Q_exact]
  exact (rig_run c 0).toRoll.up_cold _

variable (x : Desk k.setup α)

def oneLabel : labels x.ctx ≃ (st x).Ω where
  toFun a := a ()
  invFun b _ := b
  left_inv _ := rfl
  right_inv _ := rfl

lemma single_iso_start (s) :
    (rig x.ctx s).Iso ((st x).reel.placeAt (s ())) (.refl _) (oneLabel x) where
  shot t := by
    rw [rig_shot]
    change ∑ i : Unit, _ = _
    rw [Fintype.sum_unique]
    rfl
  port := funext (fun a => rig_sym x.ctx s a ())

lemma single_iso :
    (rig x.ctx 0).Iso (st x).reel (.refl _) (oneLabel x) := by
  simpa using single_iso_start x 0

lemma Q_single (v) (t) :
    x.ctx.Q v 0 t = (k.lab v).pay (st x).reel t := by
  rw [Q_eq]
  exact Lab.pay_iso_same _ (single_iso x) (st x).ready.run _

lemma Q_single_exact (v) (d : ℝ) (f : α → β) :
    x.ctx.Q v 0 (.exact d f) = (st x).reel.up (flavor v) (send d f) := by
  rw [Q_single]
  exact Lab.pay_exact _ (st x).ready.run _ _

lemma Q_single_cold (t : Exact α) :
    x.ctx.Q none 0 t = (st x).reel.price .cold (manifest S K t) := by
  rw [Q_single, (k.lab none).pay_plain (st x).ready.run (plain_tape t)]
  exact (st x).ready.roll.up_cold _

lemma H_eq (f : α → β) : x.H f = (st x).reel.H f := by
  rw [Desk.H,Flow.Ctx.ent,Q_single_exact]
  exact (st x).ready.roll.up_cold _

lemma e_eq : x.e = (st x).reel.e := H_eq x id

lemma flow_e (i : c.I) :
    k.flow.e (c.desk i) = (item c i).reel.e :=
  e_eq (c.desk i).2

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Ray -/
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

namespace Reel
open scoped Classical
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T : Config S K α}

lemma Stock.copy_bound (hx : x.Stock) (hT : T.Good)
    (F : Frame S) (f : α → β) (B : Finset F.M) (ne : B.Nonempty)
    (held : ∀ᶠ s in horizon, ∀ q ∈ B, (x.trial T s).cfg.Holds (F.site q) (f ∘ x.port))
    (z : F.M) :
    x.price .cold (record (F.site z) f) ≤
      x.price .cold T + (gwidth (insert z B) - gwidth B) * rangeLog f := by
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_record)
    ((hx.roll.tendsto _ hT).add_const _)
  filter_upwards [held,eventually_ge 0] with s hh hs
  have cp := C.copy (v := .cold) .cold (hx.trial_valid hT hs)
    F.apt ne (Finset.subset_insert z B) hh
  rw [rangeLog_comp _ hx.onto,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self z B)] at cp
  let A := ∑ q ∈ (insert z B).erase z, (record (F.site q) (f ∘ x.port) : Config S K Ω)
  have ag : A.Good := (good_sum ..).mpr fun _ _ => good_record
  have mo := C.mono (.cold) (hx.trial_valid
    (good_record (p := F.site z) (f := f)) hs) (((good_pull x.port).mpr hT).add ag)
  have eq : (x.trial (record (F.site z) f) s).cfg + (pull x.port T + A) =
      (x.trial T s).cfg + (record (F.site z) (f ∘ x.port) + A) := by
    simp only [trial_cfg,pull_record]; abel
  rw [eq] at mo
  unfold Shot.bill
  rw [trial_q,trial_q, sub_add_eq_add_sub]
  exact sub_le_sub_right (mo.trans cp) _

lemma Iso.ray [Finite Ω'] [Nonempty Ω'] {y : Reel C Ω' β} {e E}
    (i : x.Iso y e E) (hy : y.Roll) {p} (r : y.ray p) : x.ray p := by
  have hp : record (K := K) p (@id α) = pull e (record p id) := by
    rw [pull_record]
    exact record_congr _ (fun _ _ => e.injective.eq_iff.symm)
  rw [Reel.ray,hp,i.price hy _ good_record]
  exact r

lemma Stock.scale_ray (hx : x.Stock) {p} (r : x.ray p) {t : ℝ} (ht : 0 ≤ t) :
    x.ray (t • p) := by
  rw [ray, ← scale_record, hx.scale good_record ht]
  rw [ray] at r
  rw [r,mul_zero]

lemma Stock.ray_zero (hx : x.Stock) : x.ray 0 := by
  have eq := hx.send_zero .cold good_zero id
  rw [add_zero,hx.roll.cold_zero] at eq
  exact eq

lemma Stock.price_free_sum (hx : x.Stock) {ι : Type} (I : Finset ι)
    (T : ι → Config S K α)
    (g : ∀ i ∈ I, (T i).Good) (e : ∀ i ∈ I, x.price .cold (T i) = 0) :
    x.price .cold (∑ i ∈ I, T i) = 0 := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,hx.roll.cold_zero]
  | @insert a I ha ih =>
    simp only [Finset.forall_mem_insert] at g e
    have gs := (good_sum ..).mpr g.2
    have u := hx.inc_na .cold g.1 gs
    rw [ih g.2 e.2, e.1, zero_add] at u
    rw [Finset.sum_insert ha]
    exact le_antisymm u (hx.roll.nonneg (g.1.add gs))

lemma Stock.ray_bound (hx : x.Stock) (F : Frame S) (B : Finset F.M) (ne : B.Nonempty)
    (free : ∀ q ∈ B, x.ray (F.site q)) (f : α → β) :
    x.H f ≤ (gwidth (insert F.H B) - gwidth B) * rangeLog f := by
  let T : Config S K α := ∑ q ∈ B, record (F.site q) id
  have fee : x.price .cold T = 0 := hx.price_free_sum B _ (fun _ _ => good_record) free
  have gt : T.Good := (good_sum ..).mpr (fun _ _ => good_record)
  rw [← zero_add ((gwidth _ - _) * _), ← fee]
  unfold Reel.H send
  rw [← F.site_H]
  apply hx.copy_bound gt F f B ne _ F.H
  exact Eventually.of_forall fun _ _ r => Holds.add_left
    (((holds_sum (w := fun q => record (K := K) (F.site q) (@id α)) r holds_record).comp f).pull _)

lemma Stock.aperture (hx : x.Stock) (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N)
    (free : ∀ n ∈ N, x.ray (F.site n)) (f : α → β) :
    x.H f ≤ chamberWeight F N * rangeLog f := by
  apply ge_of_tendsto ((Aperture.margin F N n0).mul_const _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine hx.ray_bound F (Aperture.rays F N t) (Finset.insert_nonempty ..) ?_ f
  rw [Aperture.rays,Finset.forall_mem_insert, Finset.forall_mem_image]
  constructor
  · rw [Frame.site, Scene.Apt.site_zero]
    exact hx.ray_zero
  · intro n r
    rw [Frame.site, Scene.Apt.site_smul _ ht]
    exact hx.scale_ray (free n r) ht

lemma Stock.promote_ray (hx : x.Stock) {p} (r : x.ray p) : x.promote.ray p :=
  le_antisymm ((hx.promote_price .cold good_record).trans (le_of_eq r))
    (hx.promote.roll.nonneg good_record)

end Reel

namespace Kit

variable {k : Kit C}

lemma scale_ray (d : Desk k.setup α) {p} {t : ℝ} (ht : 0 < t) (r : d.Ray p) :
    d.Ray (t • p) :=
  (st d).ready.scale_ray r ht.le

lemma common (c : Flow.Ctx k.setup.flow) (F : Frame S) (N : Finset F.M) (n0 : 0 ∉ N)
    (h : ∀ i, ∀ n ∈ N, (c.desk i).2.Ray (F.site n)) (f : c.Ω → β) :
    c.ent f ≤ chamberWeight F N * rangeLog f := by
  rw [ent_eq c f]
  apply (rig_ready c).aperture F N n0
  intro n r
  have rolls := fun i => (item c i).ready.roll
  apply (rig_zero_iso c).ray (Reel.Roll.pi rolls)
  exact (Reel.price_tuple rolls .cold (fun _ => id) (F.site n)).trans
    (Finset.sum_eq_zero (fun i _ => h i n r))

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Symmetry -/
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

/-- Labels split over the two components. -/
def prodLabel : labels (c.prod d) ≃ labels c × labels d :=
  Equiv.sumPiEquivProdPi (fun i => (item (c.prod d) i).Ω)

lemma rig_prod_port (s t) (a : labels (c.prod d)) :
    (rig (c.prod d) (Sum.elim s t)).port a =
      ((rig c s).port ((prodLabel c d) a).1, (rig d t).port ((prodLabel c d) a).2) := by
  apply (c.prod d).symbols.injective
  rw [rig_port]
  funext i
  rcases i with i | i
  · exact (rig_sym c s ((prodLabel c d) a).1 i).symm
  · exact (rig_sym d t ((prodLabel c d) a).2 i).symm

lemma prod_iso (s t) :
    (rig (c.prod d) (Sum.elim s t)).Iso ((rig c s).prod (rig d t)) (.refl _)
      (prodLabel c d) where
  shot a := by
    rw [rig_shot, Reel.prod_shot, rig_shot, rig_shot]
    rw [Fintype.sum_sum_type]
    simp only [Shot.prod, map_add, map_sum, Shot.pull_pull]
    rfl
  port := funext (rig_prod_port c d s t)

lemma prod_zero_iso :
    (rig (c.prod d) 0).Iso ((rig c 0).prod (rig d 0)) (.refl _) (prodLabel c d) := by
  have eq : (0 : (c.prod d).I → ℝ) = Sum.elim (0 : c.I → ℝ) (0 : d.I → ℝ) := by
    funext i; cases i <;> rfl
  rw [eq]
  exact prod_iso c d 0 0

lemma ent_prod (f : c.Ω × d.Ω → α) :
    (c.prod d).ent f = ((rig c 0).prod (rig d 0)).H f := by
  rw [ent_eq]
  exact (prod_zero_iso c d).H ((rig_ready c).roll.prod (rig_ready d).roll) f

lemma Q_prod (v) (s) (t) (u) :
    (c.prod d).Q v (Sum.elim s t) u =
      (k.lab v).pay ((rig c s).prod (rig d t)) u := by
  rw [Q_eq]
  exact (k.lab v).pay_iso_same (prod_iso c d s t)
    ((rig_run c s).prod (rig_run d t)) u

lemma prod_add (v) (s) (t)
    (u : Test (ports S v) c.Ω) (w : Test (ports S v) d.Ω) :
    (c.prod d).Q v (Sum.elim s t) (u.pull Prod.fst + w.pull Prod.snd) =
      c.Q v s u + d.Q v t w := by
  rw [Q_prod,Q_eq,Q_eq]
  exact Lab.pay_prod _ (rig_run c s) (rig_run d t) u w

abbrev fiber (x : k.flow.Desk) := (st x.2).Ω

lemma item_iso {x y : k.flow.Desk} (h : x = y) :
    (st x.2).reel.Iso (st y.2).reel
      (.cast (congrArg k.flow.Sym h)) (.cast (congrArg fiber h)) := by
  cases h; exact Reel.Iso.refl _

section Reindex
variable (a : c.I ≃ d.I) (b : c.Ω ≃ d.Ω)
  (ha : ∀ i, c.desk i = d.desk (a i))
  (hb : ∀ i x, cast (congrArg k.flow.Sym (ha i)) (c.sym i x) = d.sym (a i) (b x))

def indexLabel (ha : ∀ i, c.desk i = d.desk (a i)) : labels c ≃ labels d :=
  (Equiv.piCongrRight (fun i => Equiv.cast (congrArg fiber (ha i)))).trans
    (Equiv.piCongrLeft (fun j => (item d j).Ω) a)

lemma indexLabel_apply (r : labels c) (i : c.I) :
    indexLabel c d a ha r (a i) =
      Equiv.cast (congrArg fiber (ha i)) (r i) := by
  rw [indexLabel, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]; rfl

include hb

lemma reindex_iso (s : d.I → ℝ) :
    (rig c (s ∘ a)).Iso (rig d s) b (indexLabel c d a ha) where
  shot t := by
    rw [rig_shot,rig_shot,map_sum]
    apply Fintype.sum_equiv a
    intro i
    have q : (item c i).reel.Iso (item d (a i)).reel _ _ := item_iso (ha i)
    have e : proj (a i) ∘ indexLabel c d a ha =
        Equiv.cast (congrArg fiber (ha i)) ∘ proj i :=
      funext (fun r => indexLabel_apply c d a ha r i)
    rw [q.shot, ← Shot.pull_shift, Shot.pull_pull, Shot.pull_pull, e]
    rfl
  port := by
    funext r
    apply d.symbols.injective
    funext j
    obtain ⟨i,rfl⟩ := a.surjective j
    change d.sym (a i) (b ((rig c (s ∘ a)).port r)) =
      d.sym (a i) ((rig d s).port (indexLabel c d a ha r))
    rw [← hb i, rig_sym, rig_sym,indexLabel_apply]
    exact (item_iso (ha i)).comm _

lemma reindex (v) (s : d.I → ℝ) (t : Test (ports S v) d.Ω) :
    c.Q v (s ∘ a) (t.pull b) = d.Q v s t := by
  rw [Q_eq,Q_eq]
  exact Lab.pay_iso _ (reindex_iso c d a b ha hb s) (rig_run d s) _

end Reindex
end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Current -/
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

open Flow (Ports)

lemma reveals_tape (s) (P : Flow.Ports) : tape (P := P) (c.reveals s) = 0 := by
  simp [Flow.Ctx.reveals]

lemma reveals_manifest (s) (P : Flow.Ports) :
    manifest S K (P := P) (c.reveals s) =
      pull c.symbols (∑ i, pull (proj i) (send (s i) id)) := by
  simp only [Flow.Ctx.reveals, map_sum, manifest_exact, pull_full]
  rfl

private lemma step_chase (s t : ℝ) (h : s ≤ t)
    [Finite Ω] [Nonempty Ω]
    {x : Reel C Ω α} {M r} (m : Reel.Mobile x M r) :
    Reel.Chase (x.placeAt s) ((M (1*(t-s))).placeAt t) (send t id) ((t-s)*r) := by
  have g := (m.chase_right (sub_nonneg.mpr h)).placeAt s
  rw [Reel.placeAt_placeAt,shift_send,sub_add_cancel] at g
  rwa [one_mul]

lemma ready (v) {s s' : c.I → ℝ} (h : s ≤ s') (t) :
    c.Q v s (t + c.reveals s') =
      c.Q v s' t + ∑ i, (s' i - s i) * k.flow.e (c.desk i) := by
  simp only [Q_eq,flow_e]
  choose M m using fun i => (item c i).ready.mobile
  let D (r : ℝ) (i) := (M i (r*(s' i - s i))).placeAt (s' i)
  let line (r : ℝ) := (Reel.pi (D r)).rename c.symbols (.refl _)
  have iso (r) : (line r).Iso (Reel.pi (D r)) c.symbols (.refl _) := Reel.rename_iso ..
  have eq : D 0 = part c s' := by
    funext i
    unfold D part
    rw [zero_mul, (m i).zero]
  refine (k.lab v).pay_move (rig_run c s) (rig_run c s')
    (by rw [rig_base,rig_base]) (reveals_tape c _ _) line ?_ ?_ ?_ ?_ ?_ t
  · unfold line; rw [eq]; rfl
  · exact fun r => (iso r).roll (Reel.Roll.pi (fun i => ((m i).roll _).placeAt _))
  · exact fun r => (iso 0).reaches (iso r)
      (Reel.Reaches.pi (fun i => ((m i).reaches _ _).placeAt _))
  · intro a b r hr
    apply Reel.Blend.rename
    apply Reel.Blend.pi
    intro i
    apply Reel.Blend.place
    rw [add_mul,mul_assoc,mul_assoc r]
    exact (m i).blend hr _ _
  · rw [reveals_manifest]
    exact (rig_iso c s).chase (iso 1)
      (Reel.Chase.pi (fun i => step_chase _ _ (h i) (m i)))

lemma mono (v s) {t u : Test (ports S v) c.Ω} (g : t ≤ u + c.reveals s) :
    c.Q v s t ≤ c.Q v s u := by
  have eq : c.Q v s (u + c.reveals s) = c.Q v s u := by
    simpa using ready c v (s := s) le_rfl u
  rw [← eq,Q_eq,Q_eq]
  exact (k.lab v).pay_mono (rig_run c s) g

lemma rig_blend {s : ℝ → c.I → ℝ}
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (a b r : ℝ) :
    Reel.Blend r (rig c (s a)) (rig c (s b)) (rig c (s ((1-r)*a+r*b))) := by
  refine Reel.Blend.rename (Reel.Blend.pi (fun i => ?_)) _ _
  have eq : s ((1-r)*a+r*b) i = (1-r)*s a i + r*s b i := by
    rcases hs i with h|h <;> rw [h,h a,h b] <;> ring
  unfold part
  rw [eq]
  exact (Reel.Blend.refl _ r).placeAt _ _

lemma convex (v) (s : ℝ → c.I → ℝ)
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (t u : Test (ports S v) c.Ω) :
    ConvexOn ℝ Set.univ (fun x => c.Q v (s x) (t + u.shift x)) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ p q hp hq e
  simp only [Q_eq, smul_eq_mul]
  rw [eq_sub_of_add_eq e]
  exact (k.lab v).pay_convex (rig_run c _) (rig_run c _) (rig_run c _)
    ⟨hq, by linarith only [e,hp]⟩ (rig_blend c hs a b q)
    (by rw [rig_base,rig_base]) (by rw [rig_base,rig_base]) t u a b

lemma aligned (v) (d : ℝ) (hd : 0 ≤ d) (f : c.Ω → α) :
    c.Q v 0 (.exact d f) ≤ d * c.ent f := by
  rw [Q_exact, ent_eq, ← (rig_ready c).send_price _ hd]
  exact (rig_ready c).up_na (flavor_na v) good_send

lemma flow_laws (k : Kit C) : Flow.Laws k.flow where
  weight_nonneg _ := weight_nonneg
  ht_nonneg d := le_trans (st d.2).ready.ht_nonneg (ht_eq d.2).ge
  empty c v s := by rw [Q_eq, Lab.pay_zero _ (rig_run c s)]
  mono c v s := mono c v s
  prod := prod_add
  reindex := reindex
  ready := ready
  convex := convex
  aligned c v d hd _ f := aligned c v d hd f
  size c _ f := le_trans (ent_eq c f).le ((rig_ready c).size f)

end Kit

namespace Reel
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {y : ℝ → Reel C Ω α} {T : Config S K α}

lemma Roll.cold_limit (hx : x.Roll) (hy : ∀ r, (y r).Roll)
    (e : ∀ r, 0 ≤ r → Scaled x (y r) r) (v : Flavor K) (hT : T.Good) :
    Tendsto (fun r => (y r).price v (scale r T) / r) atTop (𝓝 (x.price .cold T)) := by
  have lim (b : ℝ) : Tendsto (fun r => (r * x.price .cold T + b)/r)
      atTop (𝓝 (x.price .cold T)) := by
    have t := (tendsto_const_nhds (x := x.price .cold T)).add (tendsto_const_nhds.div_atTop
      (a := b) (tendsto_id (α := ℝ) (x := atTop)))
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [add_div, mul_div_cancel_left₀ _ hr.ne']; rfl
  let b := C.fees.total (x.trial T 0).cfg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lim (-(Fintype.card (Arch K) * b))) (lim b)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := (hy r).lower v (hT.scale hr.le)
    rw [(e r hr.le).fees, (e r hr.le).cold hr.le hx (hy r) hT] at h
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h) hr.le
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := (hy r).upper v (hT.scale hr.le)
    rw [(e r hr.le).fees, (e r hr.le).cold hr.le hx (hy r) hT] at h
    exact div_le_div_of_nonneg_right h hr.le

lemma Stock.cold_limit (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    Tendsto (fun r => x.price v (Config.scale r T) / r) atTop (𝓝 (x.price .cold T)) :=
  hx.roll.cold_limit (y := fun _ => x) (fun _ => hx.roll) (fun _ => hx.hom.scaled) v hT

end Reel

namespace Kit
variable {k : Kit C} (c : Ctx k.flow)

lemma rig_scaled (s) {r : ℝ} (hr : 0 ≤ r) : Reel.Scaled (rig c s) (rig c (r • s)) r :=
  (rig_iso c s).scaled (rig_iso c _)
    (Reel.Scaled.pi (fun i => ((item c i).ready.hom.scaled hr).placeAt _))

lemma cold_scale (s) (t : Exact c.Ω) {r : ℝ} (hr : 0 ≤ r) :
    c.Q none (r • s) (t.retime (r * ·)) = r * c.Q none s t := by
  rw [Q_cold,Q_cold, manifest_scale _ _ _ hr]
  exact (rig_scaled c s hr).cold hr (rig_run c s).toRoll (rig_run c _).toRoll
    (good_manifest _ _ _)

lemma cold_limit (v : FinPlace K) (s) (t : Exact c.Ω) :
    Tendsto (fun r : ℝ =>
      c.Q (some v) (r • s) (widen (t.retime (r * ·))) / r)
      atTop (𝓝 (c.Q none s t)) := by
  rw [Q_cold]
  have a := (rig_run c s).toRoll
  have b {T} := a.cold_limit (T := T) (fun r => (rig_run c (r • s)).toRoll)
    (fun _ => rig_scaled c s) (flavor (some v))
  have l := (b (good_manifest S K t)).sub (b good_zero)
  rw [a.cold_zero, sub_zero] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [map_zero, ← sub_div,Q_widen, manifest_scale _ _ _ hr, Reel.up]

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Traffic -/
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

namespace Reel

/-- Port occurrence in another reel: on the same clock, configuration
extended along a label surjection. -/
def Inlet (x : Reel C Ω α) (y : Reel C Ω' β) (f : β → α) : Prop :=
  ∃ g : Ω' → Ω, Function.Surjective g ∧ f ∘ y.port = x.port ∘ g ∧
    ∀ s, ∃ T, (y.shot s).cfg = pull g (x.shot s).cfg + T

variable {x : Reel C Ω α} {y : Reel C Ω' β} {f : β → α}

lemma Inlet.trans {Ω'' γ : Type} {z : Reel C Ω'' γ} {g : γ → β}
    (h : Inlet x y f) (k : Inlet y z g) : Inlet x z (f ∘ g) := by
  obtain ⟨e,s,p,q⟩ := h
  obtain ⟨e',s',p',q'⟩ := k
  refine ⟨e ∘ e',s.comp s',by rw [Function.comp_assoc,p',← Function.comp_assoc,p]; rfl,
    fun t => ?_⟩
  obtain ⟨T,a⟩ := q t
  obtain ⟨U,b⟩ := q' t
  exact ⟨pull e' T + U,by rw [b,a,map_add,pull_pull,add_assoc]⟩

lemma Iso.inlet {e E} (i : x.Iso y e E) : Inlet y x e :=
  ⟨E,E.surjective,i.port, fun s => ⟨0,by rw [add_zero,i.shot]; rfl⟩⟩

lemma inlet_left [Nonempty Ω'] : Inlet x (x.prod y) Prod.fst :=
  ⟨Prod.fst, Prod.fst_surjective, rfl, fun _ => ⟨_,rfl⟩⟩

lemma inlet_pi {I : Type} [Fintype I] {Ω α : I → Type} [∀ i, Nonempty (Ω i)]
    {x : ∀ i, Reel C (Ω i) (α i)} (i : I) :
    Inlet (x i) (pi x) (proj i) := by
  classical
  refine ⟨proj i, ?_, rfl, fun s => ?_⟩
  · intro a
    obtain ⟨r⟩ := (inferInstance : Nonempty (∀ i, Ω i))
    exact ⟨Function.update r i a,Function.update_self ..⟩
  · rw [pi_cfg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact ⟨_,rfl⟩

end Reel

namespace Kit

variable {k : Kit C}

/-- A rig component appears at its start. -/
lemma rig_inlet (c : Ctx k.flow) (s) (i) :
    Reel.Inlet ((item c i).reel.placeAt (s i)) (rig c s) (c.sym i) :=
  (Reel.inlet_pi i).trans (rig_iso c s).inlet

lemma rig_zero_inlet (c : Ctx k.flow) (i) :
    Reel.Inlet (item c i).reel (rig c 0) (c.sym i) := by
  simpa using rig_inlet c 0 i

variable [Finite Ω] [Nonempty Ω]
variable {x : Reel C Ω α}

/-- Promote a ready reel to a desk. -/
abbrev desk (k : Kit C) (hx : x.Ready) : Desk k.setup α :=
  k.box hx.box

/-- Carry and wall conditions used in grading. -/
structure Traffic (k : Kit C) : Prop where
  inlet {Ω Ω' α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {x : Reel C Ω α} {y : Reel C Ω' β}
    (hx : x.Ready) (hy : y.Ready) {f : β → α} (h : x.Inlet y f) :
    (k.desk hx).Carries id (k.desk hy) f
  residual {Ω α β : Type} [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
    (hx : x.Ready) (f : α → β) :
    (k.desk hx).Carries id (k.desk (hx.residual f)) id ∧
      (k.desk (hx.residual f)).Vanish f
  flight {Ω α β : Type} [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
    (hx : x.Ready) {f : α → β} (hf : Function.Surjective f)
    {T : Config S K α} (hT : T.Good) :
    (k.desk hx).Carries f (k.desk (hx.flight hf hT)) id

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
