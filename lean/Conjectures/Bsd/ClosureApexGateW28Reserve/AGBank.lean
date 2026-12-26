import Conjectures.Bsd.ClosureApexGateW28Reserve.AGVirtual
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGProbe
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase17
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase14
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase25
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Apex.Chorus.Base -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

structure Theater (S : Scene) (v : K →+* L) (α : Type) where
  c : Config S K α
  good : c.Good
  E : Eng S v

abbrev Log (S : Scene) (L α : Type) [NormedField L] :=
  {t : Tape S L α // Physical t}

namespace Theater
variable (T : Theater S v α)

def showAt (t : Log S L α) : World S v α :=
  ⟨⟨T.c,T.good,t.1,t.2⟩,T.E⟩

def cost (u : Tape S L α) := T.E.cost T.c u

def Keeps (base t : Log S L α) :=
  ∀ q : Tape S L α, Physical q →
    Disjoint (used t.1 \ used base.1) (used q) →
    T.cost (base.1 + q) ≤ T.cost (t.1 + q)

def Reach (base : Log S L α) (b : ℝ) (P : Log S L α → Prop) : Prop :=
  ∃ t : Log S L α, base ≤ t ∧ T.Keeps base t ∧ T.cost t.1 ≤ b ∧ ∀ u, t ≤ u → P u

variable {T}
variable {base : Log S L α} {b b' : ℝ} {P Q : Log S L α → Prop}

lemma Reach.map (h : T.Reach base b P) (g : ∀ u, base ≤ u → P u → Q u)
    (le : b ≤ b') : T.Reach base b' Q :=
  let ⟨t,hb,k,hc,i⟩ := h
  ⟨t,hb,k,hc.trans (EReal.coe_le_coe le),fun u l => g u (hb.trans l) (i u l)⟩

omit [Finite α] [Nonempty α] in
lemma used_mono {t u : Tape S L α} (h : t ≤ u) : used t ⊆ used u := by
  obtain ⟨s,rfl⟩ := exists_add_of_le h
  rw [used_add]; exact subset_union_left

variable {t : Log S L α}

lemma Keeps.plus (h : T.Keeps base t)
    {q : Tape S L α} (p : Physical q) (mono : ∀ u, T.cost u ≤ T.cost (u+q)) :
    T.Keeps base ⟨_,t.2.add p⟩ := by
  intro u pu d
  rw [add_right_comm _ q]
  exact (h u pu (d.mono_left (sdiff_subset_sdiff_left (used_mono le_self_add)))).trans
    (mono _)

variable (T base)

structure Cmd (P : Log S L α → Prop) (q : Tape S L α) : Prop where
  footprint : used q ⊆ used base.1
  mono (u) : T.cost u ≤ T.cost (u+q)
  achieve (u : Log S L α) : base ≤ u → q ≤ u.1 → P u
  install (t : Log S L α) : base ≤ t → (∀ u, t ≤ u → P u) →
    T.cost (t.1 + q) ≤ T.cost t.1

variable {T base} {q r : Tape S L α}

lemma Cmd.physical (h : T.Cmd base P q) : Physical q :=
  h.footprint.trans base.2

lemma Cmd.zero : T.Cmd base (fun _ => True) 0 :=
  ⟨by simp [used_zero],by simp,by simp,by simp⟩

lemma Cmd.add (h : T.Cmd base P q) (g : T.Cmd base Q r) :
    T.Cmd base (fun u => P u ∧ Q u) (q+r) where
  footprint := by rw [used_add]; exact union_subset h.footprint g.footprint
  mono u := by rw [←add_assoc]; exact (h.mono _).trans (g.mono _)
  achieve u hu hqr :=
    ⟨h.achieve u hu (le_self_add.trans hqr),g.achieve u hu (le_add_self.trans hqr)⟩
  install t ht a := by
    let l : Log S L α := ⟨_,t.2.add h.physical⟩
    have e : t ≤ l := (le_self_add : t.1 ≤ l.1)
    rw [←add_assoc]
    exact (g.install l (ht.trans e) (fun u hu => (a u (e.trans hu)).2)).trans
      (h.install t ht (fun u hu => (a u hu).1))

lemma Cmd.sum {P : I → Log S L α → Prop} {q : I → Tape S L α}
    (h : ∀ i, T.Cmd base (P i) (q i)) (s : Finset I) :
    T.Cmd base (fun u => ∀ i ∈ s, P i u) (∑ i ∈ s, q i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (zero (T := T) (base := base))
  | cons i _ _ ih => rw [Finset.sum_cons]; simpa using (h i).add ih

lemma Cmd.iff (h : T.Cmd base P q) :
    T.Reach base b P ↔ T.cost (base.1 + q) ≤ b := by
  constructor
  · rintro ⟨t,l,k,paid,done⟩
    exact (k q h.physical (disjoint_left.mpr fun _ hx hy => hx.2 (h.footprint hy))).trans
      ((h.install t l done).trans paid)
  · intro paid
    let t : Log S L α := ⟨_,base.2.add h.physical⟩
    have l : base ≤ t := (le_self_add : base.1 ≤ t.1)
    have k : T.Keeps base base := fun _ _ _ => le_rfl
    exact ⟨t,l,k.plus h.physical h.mono,paid,fun u hu =>
      h.achieve u (l.trans hu) (le_add_self.trans hu)⟩

variable (T base) in
 
def Trio (P Q R : Log S L α → Prop) :=
  ∃ p q r, T.Cmd base P p ∧ T.Cmd base Q q ∧ T.Cmd base R r ∧ Mix (1/2) p q r

variable {R : Log S L α → Prop}

lemma Trio.and (h : T.Trio base P Q R)
    {P' Q' R' : Log S L α → Prop}
    (g : T.Trio base P' Q' R') :
    T.Trio base (fun u => P u ∧ P' u) (fun u => Q u ∧ Q' u) (fun u => R u ∧ R' u) :=
  let ⟨_,_,_,p,q,r,m⟩ := h
  let ⟨_,_,_,p',q',r',m'⟩ := g
  ⟨_,_,_,p.add p',q.add q',r.add r',m.add m'⟩

lemma Trio.all [Finite I] {P Q R : I → Log S L α → Prop}
    (h : ∀ i, T.Trio base (P i) (Q i) (R i)) :
    T.Trio base (fun u => ∀ i, P i u) (fun u => ∀ i, Q i u) (fun u => ∀ i, R i u) := by
  cases nonempty_fintype I
  suffices ∀ s : Finset I,
      T.Trio base (fun u => ∀ i ∈ s, P i u) (fun u => ∀ i ∈ s, Q i u)
        (fun u => ∀ i ∈ s, R i u) by simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    simp
    exact ⟨_,_,_,.zero,.zero,.zero,.refl _⟩
  | cons i _ _ ih => simpa using (h i).and ih

lemma Reach.mid (ha : T.Reach base b P) (hb : T.Reach base b' Q)
    (h : T.Trio base P Q R) (finite : ⊥ < T.cost base.1) :
    T.Reach base ((b+b')/2) R := by
  obtain ⟨p,q,r,cp,cq,cr,m⟩ := h
  have est (f : ℝ) (u) (P) (h : T.Reach base f P) (cu : T.Cmd base P u) :
      ∃ x : ℝ, T.cost (base.1+u) = x ∧ x ≤ f := by
    have le := cu.iff.mp h
    have eq := (EReal.coe_toReal (le.trans_lt (EReal.coe_lt_top _)).ne
      (finite.trans_le (cu.mono _)).ne').symm
    exact ⟨_,eq,EReal.coe_le_coe_iff.mp (eq ▸ le)⟩
  obtain ⟨x,e,l⟩ := est _ _ _ ha cp
  obtain ⟨y,f,k⟩ := est _ _ _ hb cq
  apply cr.iff.mpr
  exact (T.E.convex T.good T.good T.good (by constructor <;> norm_num)
    (.refl _) (.add (.refl _) m) _ _ e f).trans (EReal.coe_le_coe (by linarith only [l,k]))

end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Chorus.Dial -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

structure Guarded (W : World S v α) (z : Sig S L α) (x : W.A 0)
    (s : Gates C) : Prop where
  eval : W.Eval 0 z
  val : W.val 0 z = x
  guard : W.Guard z s
  away : Away s

namespace Guarded
variable {W : World S v α} {z : Sig S L α} {x : W.A 0} {s : Gates C}

lemma free (h : Guarded W z x s) {a : ℝ} (ha : High a x) :
    W.Tap z (rod (S.core 0) a) := by
  have tap := h.eval.weak (h.val ▸ ha)
  rw [←site_core C] at tap
  simpa only [World.Tap,MeasureTheory.integral_zero] using h.guard.improve h.eval tap tap a
    (.inl h.away) (fun _ => 0) (MeasureTheory.integrable_zero ..)
    (fun _ => le_rfl) (by simp)

lemma buy (h : Guarded W z x s) {a : ℝ} (an : 0 ≤ a) (hi : High 0 x)
    {U} (w : C.Window U) (sub : region s ⊆ U) :
    W.Can (a*C.mass U) (Lit z (rod (S.core 0) a)) := by
  have tap := h.eval.weak (h.val ▸ hi)
  rw [←site_core C] at tap
  obtain ⟨i,e⟩ := charge_info w a 0
  simp only [fee,mul_zero,add_zero] at e
  rw [mul_comm,←e]
  exact h.guard.improve h.eval tap tap a (.inl h.away) _ i (charge_nn (by simp [an]))
    (fun k hk => by simp [charge,indicator_of_mem (sub hk)])

end Guarded

namespace Theater

variable (T : Theater S v α)

abbrev Voice := (u : Log S L α) → (T.showAt u).A 0

variable (base : Log S L α)

lemma cmd_guarded {z : Sig S L α} {x : T.Voice} (o : Own base.1 z)
    {s : Gates C} (g : ∀ u, base ≤ u → Guarded (T.showAt u) z (x u) s) (a : ℝ) :
    T.Cmd base (fun u => High a (x u)) (rodTap z a) where
  footprint := by rwa [rodTap,used_single,Extra.vars]
  mono _ := T.E.mono_tap T.good _ _
  achieve u hu h := by
    have tap := World.tap_mem (W := T.showAt u)
      (Multiset.mem_of_le h (Multiset.mem_singleton_self _))
    rw [←(g u hu).val]
    exact tap.norm_le
  install t ht high := by
    simpa [cost,showAt,rodTap] using ((g t ht).free (high t le_rfl)).can.install_tap
      (Subset.trans o base.2)

def Dial (U : Set C.M) (x : T.Voice) :=
  ∃ (z : Sig S L α) (s : Gates C), Own base.1 z ∧ region s ⊆ U ∧
    ∀ u, base ≤ u → Guarded (T.showAt u) z (x u) s

variable {T base} {x : T.Voice} {U : Set C.M}

lemma Dial.trio (d : T.Dial base U x) (a b c : ℝ) (eq : c = (a+b)/2) :
    T.Trio base (fun u => High a (x u)) (fun u => High b (x u)) (fun u => High c (x u)) := by
  obtain ⟨z,s,o,-,g⟩ := d
  refine ⟨_,_,_,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,?_⟩
  have e : c = (1-1/2)*a+1/2*b := by linarith only [eq]
  rw [e]
  simpa only [mul_zero,add_zero] using!
    (Mix.tap (z := z) (x := 0) (y := 0) (u := 1/2) (a := a) (b := b))

lemma Reach.buy {b} {P} (h : T.Reach base b P) (d : T.Dial base U x)
    (w : C.Window U) (unit : ∀ u, base ≤ u → High 0 (x u)) {a : ℝ} (an : 0 ≤ a) :
    T.Reach base (b + a*C.mass U) (fun u => P u ∧ High a (x u)) := by
  obtain ⟨z,s,o,sub,g⟩ := d
  have cmd := T.cmd_guarded _ o g a
  obtain ⟨t,l,k,paid,done⟩ := h
  refine ⟨_,?_,k.plus cmd.physical cmd.mono,?_,?_⟩
  · exact l.trans (le_self_add : t.1 ≤ _)

  · rw [EReal.coe_add]
    exact (((g t l).buy an (unit t l) w sub).install_tap (Subset.trans o base.2)).trans
      (add_le_add paid le_rfl)
  · intro u le
    have lu : t ≤ u := (le_self_add : t.1 ≤ t.1 + rodTap z a).trans le
    exact ⟨done _ lu,cmd.achieve u (l.trans lu) (le_add_self.trans le)⟩

lemma Reach.drive [Fintype I] {b} {P} (h : T.Reach base b P)
    {U : I → Set C.M} {x : I → T.Voice} {a : I → ℝ}
    (d : ∀ i, T.Dial base (U i) (x i))
    (w : ∀ i, C.Window (U i)) (unit : ∀ i u, base ≤ u → High 0 (x i u))
    (an : ∀ i, 0 ≤ a i) :
    T.Reach base (b + ∑ i, a i*C.mass (U i)) (fun u => P u ∧ ∀ i, High (a i) (x i u)) := by
  suffices ∀ s : Finset I, T.Reach base (b + ∑ i ∈ s, a i*C.mass (U i))
      (fun u => P u ∧ ∀ i ∈ s, High (a i) (x i u)) by simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i _ _ ih =>
    rw [Finset.sum_cons,add_comm (_ * _),←add_assoc]
    refine (ih.buy (d i) (w i) (unit i) (an i)).map ?_ le_rfl
    exact fun _ _ e => ⟨e.1.1,by simp [e.2]; exact e.1.2⟩

end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Chorus.Build -/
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
variable (T : Theater S v α)

structure Rehearsal where
  J : Job S v α
  held : J.word.All (T.c.Holds (S.core J.center))
  first : Block J

namespace Rehearsal
variable {T} (R : T.Rehearsal)

def atLog (u : Log S L α) : Trial R.J :=
  ⟨α,id,Function.surjective_id,T.showAt u,by rw [Word.map_id]; exact R.held⟩

lemma installed {u : Log S L α} {B : Block R.J} (l : B.tape ≤ u.1) :
    (R.atLog u).Has B := by
  change copy id B.tape ≤ u.1
  rwa [copy_id]

structure Cue (B : Block R.J) (x : T.Voice) (z : Sig S L α) : Prop where
  own : B.Owns z
  tap : ∃ a : ℝ, ∀ t : Trial R.J, t.Has B →
    t.W.Tap (signalPull t.f z) (rod (S.core 0) a)
  voicing (u : Log S L α) : B.tape ≤ u.1 → (T.showAt u).val 0 z = x u

lemma Cue.eval {B : Block R.J} {x : T.Voice} {z} (h : R.Cue B x z)
    {u : Log S L α} (l : B.tape ≤ u.1) : (T.showAt u).Eval 0 z := by
  obtain ⟨a,tap⟩ := h.tap
  have t : (T.showAt u).Eval 0 (signalPull id z) :=
    (tap (R.atLog u) (R.installed l)).eval
  rwa [sig_id] at t

def stage : Filter (Block R.J) where
  sets := {s | ∀ B, R.first ≤ B → ∃ A, B ≤ A ∧ ∀ G, A ≤ G → G ∈ s}
  univ_sets B _ := ⟨B,le_rfl,by simp⟩
  sets_of_superset h f _ l :=
    let ⟨_,e,g⟩ := h _ l
    ⟨_,e,fun _ le => f (g _ le)⟩
  inter_sets h k B l :=
    let ⟨A,a,u⟩ := h B l
    let ⟨_,g,w⟩ := k A (l.trans a)
    ⟨_,a.trans g,fun _ le => ⟨u _ (g.trans le),w _ le⟩⟩

omit [Finite α] [Nonempty α] in
instance : R.stage.NeBot := Filter.neBot_iff.mpr (by
  intro eq
  have h : ∀ᶠ _ in R.stage, False := by simp [eq]
  obtain ⟨_,_,k⟩ := h _ le_rfl
  exact k _ le_rfl)

omit [Finite α] [Nonempty α] in
lemma began : ∀ᶠ B in R.stage, R.first ≤ B :=
  fun B l => ⟨B,le_rfl,fun _ le => l.trans le⟩

def Plays (x : T.Voice) := ∀ᶠ B in R.stage, ∃ z, R.Cue B x z

lemma silence : R.Plays 0 :=
  .of_forall fun _ => ⟨0,by simp [Block.Owns,Own,vars],
    ⟨0,fun t _ => by rw [map_zero]; exact t.W.tap_zero _⟩,fun u _ => (T.showAt u).val_zero _⟩

variable {R} {x y : T.Voice}

lemma Plays.sub (h : R.Plays x) (g : R.Plays y) : R.Plays (x - y) := by
  unfold Plays at *
  filter_upwards [h,g] with B f k
  obtain ⟨z,hz⟩ := f
  obtain ⟨w,hw⟩ := k
  obtain ⟨a,ta⟩ := hz.tap
  obtain ⟨b,tb⟩ := hw.tap
  refine ⟨z - w,hz.own.sub hw.own,⟨min a b,fun t e => ?_⟩,fun u l => ?_⟩
  · rw [map_sub]
    exact ((ta t e).lower (min_le_left ..)).sub ((tb t e).lower (min_le_right ..))
  · rw [(hz.eval _ l).val_sub (hw.eval _ l), hz.voicing _ l, hw.voicing _ l]
    rfl

lemma Plays.add (h : R.Plays x) (g : R.Plays y) : R.Plays (x + y) := by
  simpa using h.sub (R.silence.sub g)

lemma Plays.mul (h : R.Plays x) (g : R.Plays y) : R.Plays (x * y) := by
  unfold Plays at *
  filter_upwards [h,g] with B f k
  obtain ⟨z,hz⟩ := f
  obtain ⟨w,hw⟩ := k
  obtain ⟨a,ta⟩ := hz.tap
  obtain ⟨b,tb⟩ := hw.tap
  refine ⟨z * w,hz.own.mul hw.own,⟨a+b,fun t e => ?_⟩,fun u l => ?_⟩
  · rw [map_mul]
    exact (ta t e).mul_rod (tb t e)
  · rw [(hz.eval _ l).val_mul (hw.eval _ l), hz.voicing _ l, hw.voicing _ l]
    rfl

lemma Plays.sum {f : I → T.Voice} (h : ∀ i, R.Plays (f i)) (s : Finset I) :
    R.Plays (fun u => ∑ i ∈ s, f i u) := by
  induction s using Finset.cons_induction with
  | empty => simp; exact R.silence
  | cons i _ _ ih =>
    simp only [Finset.sum_cons]
    exact (h i).add ih

lemma play_word (w : Word S L α) (held : ∀ t : Trial R.J,
    (w.map t.f).All (t.W.c.Holds (S.core 0))) :
    R.Plays (fun u => (T.showAt u).value 0 w) := by
  intro B _
  obtain ⟨A,d,z,o,a,k⟩ := B.compile w held
  refine ⟨A,d,fun G g => ⟨z,o.up g,
    ⟨a,fun t e => (k t (e.down g)).1⟩,fun u l => ?_⟩⟩
  rw [←sig_id z]
  simpa only [atLog,Word.map_id] using!
    (k (R.atLog u) ((R.installed l).down g)).2

variable {U : Set C.M} {s : Gates C}

lemma Plays.project (h : R.Plays x) (p : Virtual.Path U s) :
    ∀ᶠ B in R.stage, ∃ z, R.Cue B (fun u => (T.showAt u).e 0 C U (x u)) z ∧
      ∀ u : Log S L α, B.tape ≤ u.1 → (T.showAt u).Keeps z 0 s := by
  intro B l
  obtain ⟨A,d,e⟩ := h B l
  obtain ⟨z,hz⟩ := e A le_rfl
  obtain ⟨a,ta⟩ := hz.tap
  have ax := Finset.mem_singleton_self (axis C 0 a)
  obtain ⟨G,g,y,o,k⟩ := Block.project hz.own (fun t e =>
    World.tapped_singleton.mpr (by rw [plot_axis]; exact ta t e)) ax p
  refine ⟨G,d.trans g,fun _ j => ⟨y,⟨o.up j,⟨a,fun t e =>
    (k t (e.down j)).tapped.on_axis ax⟩,fun u l => ?_⟩,fun u l => ?_⟩⟩
  · rw [←hz.voicing u (show A.tape ≤ u.1 from le_trans (g.trans j) l)]
    rw [←sig_id y,←sig_id z]
    exact (k _ ((R.installed l).down j)).val ax
  · rw [←sig_id y]
    exact (k _ ((R.installed l).down j)).keeps

lemma Plays.cut (h : R.Plays x) (w : IsCell U) :
    R.Plays (fun u => (T.showAt u).e 0 C U (x u)) :=
  (h.project (path w).choose_spec).mono fun _ ⟨_,c,_⟩ => ⟨_,c⟩

lemma Plays.dial (h : R.Plays x) (w : C.Window U) :
    ∀ᶠ B in R.stage, ∀ b : Log S L α, B.tape ≤ b.1 →
      T.Dial b U (fun u => (T.showAt u).e 0 C U (x u)) := by
  obtain ⟨s,p⟩ := path w.cell
  have away := p.dichotomy.resolve_left (by
    obtain ⟨i,l⟩ := w.bounded
    exact fun a => (l a).1.not_ge i.pos.le)
  refine (h.project p).mono ?_
  rintro B ⟨z,c,k⟩ b l
  exact ⟨z,s,c.own.mono l,p.eq.subset,fun u le =>
    ⟨c.eval _ (l.trans le),c.voicing _ (l.trans le),(k u (l.trans le)).guard,away⟩⟩

end Rehearsal
end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Chorus.Tests -/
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

variable (T : Theater S v α) (base : Log S L α)
variable {ts : Multiset (Test S L α)} {p : Tape S L α}

def Passes (ts : Multiset (Test S L α)) (u : Log S L α) :=
  ∀ t ∈ ts, Pass (T.showAt u).profile t

lemma enter (held : ∀ t ∈ ts, (t : Test S L α).Held T.c)
    (i : Impl v ts p) (d : Apart base.1 p)
    (b : ℝ) (paid : T.cost (base.1+p) ≤ b) :
    T.Reach base b (T.Passes ts) := by
  let w : Log S L α := ⟨_,base.2.add i.physical⟩
  refine ⟨w,(le_self_add : base.1 ≤ w.1),?_,paid,fun u le _ m =>
    i.pass m (le_add_self.trans le) (held _ m)⟩
  intro q phys hq
  change _ ≤ T.cost (base.1+p+q)
  rw [add_right_comm base.1 p]
  refine i.mono (W := T.showAt ⟨_,base.2.add phys⟩) ?_ held
  change Apart (base.1+q) p
  refine (apart_add.mpr ⟨d.symm,hq.mono_left ?_⟩).symm
  exact fun _ h => ⟨used_mono le_add_self h,disjoint_right.mp d h⟩

variable {base}

lemma pay_pass (held : ∀ t ∈ ts, (t : Test S L α).Held T.c)
    (i : Impl v ts p) (d : Apart base.1 p)
    (pass : ∀ u, base ≤ u → T.Passes ts u) :
    T.cost (base.1 + p) ≤ T.cost base.1 := by
  induction i generalizing base with
  | zero => simp
  | @single t p z P =>
    have h := pass ⟨_,base.2.add P.physical⟩ (le_self_add : base.1 ≤ base.1 + p) t (by simp)
    unfold cost
    simpa only [fee,mul_zero,add_zero,EReal.coe_zero] using!
      P.buy (W := T.showAt base) (apart_add.mp d).1 (held t (by simp))
        (show Accept t 0 0 by simp [Accept])
        (by unfold Near depth; simpa [Pass] using! h)
  | @add _ a _ _ i _ g l r =>
    obtain ⟨d₁,d₂⟩ := apart_add.mp d
    rw [←add_assoc]
    simp only [Multiset.mem_add,or_imp,forall_and] at held
    refine le_trans (r (base := ⟨_,base.2.add i.physical⟩) held.2
      (apart_add.mpr ⟨d₂.symm,g.symm⟩).symm ?_) (l held.1 d₁ ?_)
    · exact fun u lu _ m => pass u
        ((le_self_add : base.1 ≤ base.1+a).trans lu) _ (Multiset.mem_add.mpr (.inr m))
    · exact fun u lu _ m => pass u lu _ (Multiset.mem_add.mpr (.inl m))

lemma exit (held : ∀ t ∈ ts, (t : Test S L α).Held T.c)
    {b P q} (h : T.Reach base b (fun u => T.Passes ts u ∧ P u))
    (cmd : T.Cmd base P q) :
    ∃ p, Impl v ts p ∧ Apart base.1 p ∧ T.cost (base.1 + (p+q)) ≤ b := by
  obtain ⟨t,l,k,paid,out⟩ := h
  obtain ⟨p,i,d⟩ := implement_fresh v ts (used_fin t.1)
  refine ⟨p,i,d.mono_left (used_mono l),
    (k _ (i.physical.add cmd.physical) ?_).trans ?_⟩
  · rw [used_add,disjoint_union_right]
    exact ⟨d.mono_left sdiff_subset,
      disjoint_left.mpr fun _ hx hy => hx.2 (cmd.footprint hy)⟩
  · rw [←add_assoc]
    let u : Log S L α := ⟨_,t.2.add i.physical⟩
    have lu : t ≤ u := (le_self_add : t.1 ≤ u.1)
    exact (cmd.install u (l.trans lu) (fun _ le => (out _ (lu.trans le)).2)).trans
      ((T.pay_pass (base := t) held i d (fun _ le => (out _ le).1)).trans paid)

lemma Rehearsal.free {T : Theater S v α} (R : T.Rehearsal) (B : Block R.J)
    (phys : Physical p) (d : Disjoint (used p \ used R.J.seed) (used B.tape)) :
    T.cost (B.tape+p) = T.cost (R.J.seed+p) := by
  rw [add_comm _ p,add_comm _ p]
  simpa only [atLog,copy_id] using! B.free (R.atLog ⟨_,phys⟩) d

end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Chorus.Slots -/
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

/- OAI.NumberTheory.EllipticRank.Apex.Chorus.Flash -/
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

/- OAI.NumberTheory.RankCircuits.Virtual.Quote -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : Config S K α}

variable [Finite α] [Nonempty α]

omit [Nonempty α] in
lemma can_pay (v : K →+* L) (c : Config S K α) (ts) (t : Test S L α) :
    ∃ a, Accept t a t.d ∧ Near (worst v c ts) t a t.d := by
  obtain ⟨i,h⟩ := t.window.bounded
  obtain ⟨M,x,n⟩ := (worst_theory v c ts).model t.center
  obtain ⟨u,bound⟩ := exp_bound ‖x.eval t.word‖
  refine ⟨max (t.h-u) (|t.d| *i.b), ?_, ?_⟩
  · intro k g
    have kp := i.pos.trans (h g).1
    have upper := mul_le_mul (neg_le_abs t.d) (h g).2.le kp.le (abs_nonneg _)
    linarith only [upper, le_max_right (t.h-u) (|t.d| *i.b)]
  intro V _ v r hr
  rw [← n, Model.Symbol.eval]
  rcases V.eq_empty_or_nonempty with rfl|⟨k,hk⟩
  · rw [M.act.empty,norm_zero]; exact Real.exp_nonneg _
  · exact (M.contraction _ v _).trans
      (bound.trans (Real.exp_le_exp.mpr (by have hh := hr k hk; unfold depth at hh; linarith only [hh, le_max_left (t.h-u) (|t.d| *i.b)])))

variable (E : Eng S v)

def quote (c : Config S K α) (ts : Multiset (Test S L α)) : EReal :=
  E.cost c (implement v ts).choose

lemma Impl.quote (i : Impl v ts p) (hc : Valid c ts) :
    quote E c ts = E.cost c p := (implement v ts).choose_spec.uniq E i hc

omit [Finite α] [Nonempty α] [NormedField L] in
lemma valid_test (hc : Valid c ts) (ht : t.Held c) : Valid c (ts + {t}) :=
  ⟨hc.config,by simpa [or_imp,forall_and] using And.intro (fun t => hc.held t) ht⟩

lemma quote_test (I : Integral v) (hc : Valid c ts) (ht : t.Held c)
    {a b} (ok : Accept t a b) (near : Near (worst v c ts) t a b) :
    quote E c (ts + {t}) ≤ quote E c ts + ↑(fee t.F t.U a b) := by
  obtain ⟨p,i⟩ := implement v ts
  obtain ⟨q,z,P,d⟩ := prepare v t (used_fin p)
  have apart : Apart p (q + finalTape t z) := by rwa [Apart,P.footprint]
  rw [(i.add (.single P) apart).quote E (valid_test hc ht),i.quote E hc]
  apply P.buy (W:=i.site E hc) d ht ok
  have model := i.theory (W:=(i.site E hc).after P.physical) I le_self_add hc
  exact fun V sub u b h => (model.le _ _).trans (near V sub u b h)

lemma quote_lower (hc : Valid c ts) : E.cost c 0 ≤ quote E c ts := by
  obtain ⟨p,i⟩ := implement v ts
  rw [i.quote E hc]
  let W : World S v α := ⟨⟨c,hc.config.good,0,physical_zero⟩,E⟩
  have : E.cost c 0 ≤ E.cost c (0+p) := i.mono (W:=W) (apart_zero _).symm hc.held
  simpa using this

lemma quote_upper (I : Integral v) (hc : Valid c ts) :
    ∃ b : ℝ, ∀ E : Eng S v, quote E c ts ≤ E.cost c 0 + b := by
  induction ts using Multiset.induction_on with
  | empty =>
    refine ⟨0,fun E => ?_⟩
    rw [Impl.zero.quote E hc,EReal.coe_zero,add_zero]
  | cons t ts ih =>
    have ht := hc.held t (by simp)
    have g : Valid c ts := ⟨hc.config,fun r m => hc.held r (Multiset.mem_cons_of_mem m)⟩
    obtain ⟨a,ok,near⟩ := can_pay v c ts t
    obtain ⟨b,u⟩ := ih g
    refine ⟨b + fee t.F t.U a t.d, fun E => ?_⟩
    rw [← Multiset.singleton_add,add_comm _ ts,EReal.coe_add,← add_assoc]
    exact (quote_test E I g ht ok near).trans (add_le_add (u E) le_rfl)

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Chorus.Lift -/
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
variable (T : Theater S v α)
variable (ts : Multiset (Test S L α))

def endpoint (qs) := Virtual.quote T.E T.c (ts + qs)

structure Amplifies (D : F.Slot → Set C.M) (f : F.Slot → Row S L)
    (b : Log S L α) : Prop where
  finite : ⊥ < T.cost b.1
  start {qs} (g : Valid T.c (ts + qs)) (x : ℝ) (paid : T.endpoint ts qs ≤ x) :
    T.Reach b x (T.Passes qs)
  finish {qs} (g : Valid T.c (ts + qs)) (x : ℝ)
    {R q} (wet : F.Wet R q) (rate : ∀ s, R s < C.mass (D s))
    {a : ℝ} (ha : 1 ≤ a) {h : F.I → ℝ} (hn : ∀ i, 0 ≤ h i)
    (win : T.Reach b x (fun u => T.Passes qs u ∧ T.Shines f a h u)) :
    T.endpoint ts qs + ↑((∑ s, a*C.mass (D s)) + F.payoff R q h) ≤ x

variable {T ts} {c : Cage D} {f : F.Slot → Row S L}

theorem amplify (e : Hydro T.E)
    {t} (impl : Impl v ts t)
    (finite : ⊥ < T.cost t)
    (r : Cage.Ready f t)
    (R : T.Rehearsal) (B : Block R.J) (l : R.J.seed ≤ B.tape)
    (eq : R.J.seed = t + c.ignite f) :
    T.Amplifies ts D f ⟨_, B.physical⟩ := by
  let b : Log S L α := ⟨_, B.physical⟩
  have seed : Physical R.J.seed := eq ▸ impl.physical.add (r.physical c)
  have ign : c.ignite f ≤ R.J.seed := eq ▸ le_add_self
  have old : t ≤ B.tape := (show t ≤ R.J.seed by rw [eq]; exact le_self_add).trans l
  have ready {p} (d : Apart B.tape p) : Cage.Ready f (t+p) := by
    refine ⟨r.rows,r.inj,fun s => ?_⟩
    rw [used_add]
    refine not_or.mpr ⟨r.fresh s,disjoint_left.mp d
      (used_mono (ign.trans l) ?_)⟩
    rw [Cage.used_ignite]
    exact mem_range_self _
  constructor
  · have a := R.free B physical_zero (by simp [used_zero])
    rw [add_zero,add_zero,eq,r.free c T e] at a
    exact finite.trans_eq a.symm
  · intro qs g x paid
    obtain ⟨p,i,d⟩ := implement_fresh v qs (used_fin B.tape)
    refine T.enter b (fun _ m => g.held _ (Multiset.mem_add.mpr (.inr m))) i d x ?_
    change T.cost (B.tape+p) ≤ _
    rw [R.free B i.physical (d.symm.mono_left sdiff_subset),eq, add_right_comm,(ready d).free c T e,cost,
      ←(impl.add i (d.mono_left (used_mono old))).quote T.E g]
    exact paid
  · intro qs g x A q wet rate a ha h hn win
    have cmd := cmd_flash (T := T) (b := ⟨_,seed⟩) ign a h
    obtain ⟨p,i,d,paid⟩ := T.exit
      (fun _ m => g.held _ (Multiset.mem_add.mpr (.inr m))) win
      (cmd_flash (b := b) (ign.trans l) a h)
    change T.cost (B.tape + _) ≤ _ at paid
    rw [R.free B (i.physical.add cmd.physical) (by
      rw [used_add]
      refine disjoint_left.mpr fun _ hx => disjoint_right.mp d ?_
      exact Or.resolve_right hx.1 (fun m => hx.2 (cmd.footprint m))),
      eq,←add_assoc,add_right_comm t] at paid
    rw [endpoint,(impl.add i (d.mono_left (used_mono old))).quote T.E g]
    exact (e.earn wet rate ha hn _ _ c f r.inj (ready d).fresh).trans paid

theorem lift (e : Hydro T.E) (g : Valid T.c ts)
    (finite : ⊥ < T.cost 0)
    (c : Cage D)
    (w : Word S L α) (held : w.All (T.c.Holds (S.core 0))) :
    ∃ (R : T.Rehearsal) (f : F.Slot → Row S L),
      R.J.word = w ∧ R.J.center = 0 ∧ c.ignite f ≤ R.first.tape ∧
      ∀ᶠ B in R.stage, c.ignite f ≤ B.tape ∧
        T.Amplifies ts D f ⟨_,B.physical⟩ := by
  obtain ⟨t,i⟩ := implement v ts
  have m : ⊥ < T.cost t := by
    rw [cost,←i.quote T.E g]
    exact finite.trans_le (quote_lower _ g)
  obtain ⟨f,r⟩ := Cage.ready (F := F) t
  let J : Job S v α := ⟨w,0,∅,finite_empty,t+c.ignite f⟩
  let R : T.Rehearsal :=
    ⟨J,held,.first J (i.physical.add (r.physical c)) (disjoint_empty _).symm⟩
  have base : c.ignite f ≤ R.first.tape := le_add_self
  exact ⟨R,f,rfl,rfl,base,R.began.mono fun B l =>
    ⟨base.trans l,amplify e i m r R B l (c := c) rfl⟩⟩

end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Bank.Loud -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

lemma chord_kept {A : Type*} [CommRing A] (j : F.Entry) (x : F.Slot → A) :
    chord (Fleet.kept j) x = F.emit x j := by
  symm
  unfold Fleet.emit chord
  refine Finset.sum_bij (fun i _ => (F.x j.1 i j.2.2,F.y j.1 j.2.1 i))
    (fun i _ => mem_pairs.mpr ⟨i,rfl,rfl⟩) ?_ ?_ (fun _ _ => rfl)
  · simp [Fleet.x,Chunk.x]
  · rintro ⟨s,t⟩ h
    obtain ⟨i,rfl,rfl⟩ := mem_pairs.mp h
    exact ⟨i,Finset.mem_univ _,rfl⟩

abbrev helm (W : World S v α) (U : Set C.M) := (W.action 0).e C U

lemma High.cut {x : W.A 0} {a} (h : High a x) (c : IsCell U) :
    High a (helm W U x) :=
  (W.contraction 0 C c x).trans h

lemma High.inside {x : W.A 0} {a} (h : High a (helm W U x)) (c : IsCell U)
    (d : IsCell V) (l : V ⊆ U) : High a (helm W V x) := by
  have k := h.cut d
  rwa [helm,helm,(W.action 0).inter C d c, inter_eq_left.mpr l] at k

lemma body_iff (W : World S v α) (c : C.Window U) (w : Word S P α) (a : ℝ) :
    Pass W.profile ⟨C,U,c,0,w,a,0⟩ ↔ High a (helm W U (W.value 0 w)) := by
  change Meets (W.profile 0) w C U (fun r => a+0*r) ↔ _
  simp only [zero_mul,add_zero,Meets,World.profile,W.value_cut]
  refine ⟨fun h => h U Subset.rfl c.cell a (by simp),fun k V l d b hb => ?_⟩
  rcases V.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · change High b (helm W (∅ : Set C.M) (W.value 0 w))
    rw [helm,(W.action 0).empty]
    exact .zero
  exact (k.inside c.cell d l).weaken (hb x m)

end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Bank.Reel -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

structure Reel (T : Theater S v α) (N : Lens J) (L : Desk C I G) where
  r : N.Route L
  f : I → α → P
  w : F.Slot → Row S P

abbrev Lens.win (N : Lens J) (s : N.Fine) : C.Window (N.span s) := (N.x s.1).win _
abbrev Lens.screen (N : Lens J) (z : N.Zoom) : C.Window (N.pan z) := (N.z z.1).win _

abbrev Edges (F : Fleet) := F.Entry → F.Slot → F.Slot → Prop

namespace Reel
variable (D : Reel T N L)
variable (u : Log S P α)

def old (i : I) : T.Voice := fun u => (T.showAt u).value 0 (Sheet.old L D.f i)

def tone (s : N.Fine) : T.Voice :=
  fun u => helm (T.showAt u) (N.span s) (T.sw D.w s.1 u)

def share (i : I) : T.Voice :=
  fun u => ∑ s ∈ Apex.over D.r.index i, D.tone s u

def diff (i : I) : T.Voice :=
  fun u => helm (T.showAt u) (L.U i) (D.old i u - D.share i u)

def trem (e : Edges F) (j : F.Entry) : T.Voice :=
  fun u => chord (fun s t : N.Fine => e j s.1 t.1) (fun s => D.tone s u)

def note (e : Edges F) (z : N.Zoom) : T.Voice :=
  fun u => helm (T.showAt u) (N.pan z) (D.trem e z.1 u)

section
omit [Fintype I]

lemma tone_fixed (s : N.Fine) :
    helm (T.showAt u) (N.span s) (D.tone s u) = D.tone s u :=
  ((T.showAt u).action 0).idempotent C (N.win s).cell _

lemma old_shape (i) : D.old i u =
    helm (T.showAt u) (L.U i) ((T.showAt u).value 0 (.leaf (D.f i))) :=
  World.value_cut _ _ _ _

lemma diff_shape (i) : D.diff i u = D.old i u - D.share i u := by
  unfold diff share
  rw [old_shape,map_sub,map_sum,helm,Action.idempotent _ _ (L.win i).cell]
  congr 1
  refine Finset.sum_congr rfl (fun s h => ?_)
  obtain rfl := mem_over.mp h
  rw [tone,helm,Action.inter _ _ (L.win _).cell (N.win s).cell,
    inter_eq_right.mpr (D.r.room s)]

end

lemma pass_full : T.Passes (Full L D.f) u ↔ ∀ i, High L.d (D.old i u) := by
  simp [Passes,Full,full,body_iff,old_shape]

lemma old_chord (j) :
    (T.showAt u).value 0 (song J L D.f j) =
      chord (edges J L j) (fun i => D.old i u) := by
  have z : (T.showAt u).value 0 (.leaf 0) = 0 := by simp [World.value,Room.eval]
  rw [song,read_total _ _ z (World.value_add _ _)]
  exact Finset.sum_congr rfl (fun _ _ => World.value_mul _ _ _ _)

lemma pass_ask : T.Passes (Ask J L D.f) u ↔
    ∀ j, High (J.h j.1) (helm (T.showAt u) (J.Z j)
      (chord (edges J L j) (fun i => D.old i u))) := by
  simp [Passes,-Sigma.exists,Ask,ask,body_iff,old_chord]

lemma trem_has (j) :
    D.trem J.has j u = chord (edges J L j) (fun i => D.share i u) :=
  (chord_pull D.r.index (fun i k => by dsimp [Stencil.has,edges]; rw [D.r.tag i,D.r.tag k])
    (fun _ => rfl)).symm

omit [Fintype I]

lemma note_part (g : J.Good) (z : N.Zoom) :
    D.note Fleet.kept z u = D.note J.has z u -
      D.note (fun j s t => J.has j s t ∧ ¬Fleet.kept j s t) z u := by
  rw [eq_sub_iff_add_eq]
  unfold note trem
  rw [←map_add]
  exact congrArg _ (chord_part (fun _ _ => g.kept_has _ _ _) _)

lemma high_note (e : Edges F) (z : N.Zoom) {a : N.Fine → ℝ} {b : ℝ}
    (x : ∀ s, High (a s) (D.tone s u))
    (g : ∀ s t, N.Hits z s t → e z.1 s.1 t.1 → b ≤ a s + a t) :
    High b (D.note e z u) := by
  rw [note,trem,chord,map_sum]
  refine .sum (fun ⟨s,t⟩ m => ?_)

  by_cases d : Disjoint (N.span s + N.span t) (N.pan z)
  · rw [helm,mul_miss_window _ (N.win s) (N.win t) (N.screen z).cell d
      (D.tone_fixed _ s) (D.tone_fixed _ t)]
    exact .zero
  · exact (((x s).mul (x t)).weaken (g s t d (mem_pairs.mp m))).cut (N.screen z).cell

structure Sound : Prop where
  old (i) : High 0 (D.old i u)
  tone (s) : High 0 (D.tone s u)
  weave (s) : T.sw D.w s u = ∑ t, D.tone ⟨s,t⟩ u

lemma sound {c : Cage J.D} (le : c.ignite D.w ≤ u.1) (unit : ∀ i k, ‖D.f i k‖ ≤ 1) :
    D.Sound u where
  old i := by
    rw [old_shape]
    apply High.cut _ (L.win i).cell
    rw [High,neg_zero,Real.exp_zero,World.value,Room.eval]
    exact World.norm_leaf _ _ _ 1 zero_le_one (unit i)
  tone s := (sw_high le _).cut (N.win s).cell
  weave s := (sw_cut le s).symm.trans ((N.x s).view ((T.showAt u).action 0) (T.sw D.w s u))

end Reel
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Bank.Tune -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

namespace Reel
variable (D : Reel T N L)
variable {u : Log S P α}

abbrev Pitch (N : Lens J) := N.Fine → ℝ
abbrev Bass (N : Lens J) := N.Zoom → ℝ

def Tune (e : Edges F) (a : Pitch N) (b : Bass N) (u : Log S P α) :=
  (∀ i, High L.d (D.diff i u)) ∧
  (∀ s, High (a s) (D.tone s u)) ∧
  ∀ z, High (b z) (D.note e z u)

variable {D}

omit [Fintype I] in
lemma high_share {d} (x : ∀ s, High d (D.tone s u)) (i) : High d (D.share i u) :=
  .sum (fun s _ => x s)

omit [Fintype I] in
lemma Sound.diff (h : D.Sound u) (i) : High 0 (D.diff i u) := by
  rw [diff_shape]
  exact (h.old i).sub (high_share h.tone i)

lemma Sound.asked (h : D.Sound u)
    (fit : J.Fits L) (ask : T.Passes (Ask J L D.f) u)
    (dif : ∀ i, High L.d (D.diff i u)) :
    D.Tune J.has (fun _ => 0) (fun z => J.h z.1.1) u := by
  refine ⟨dif,h.tone,fun z => ?_⟩
  rw [pass_ask] at ask
  simp_rw [diff_shape] at dif
  rw [note,trem_has]
  have k := ((High.relative h.old (high_share h.tone) dif (edges J L z.1)).cut
    (N.screen z).cell).weaken (fit.low z.1.1)
  rw [map_sub] at k
  exact k.undo ((ask z.1).inside (J.out _).cell (N.screen z).cell ((N.z z.1).sub z.2))

variable {a : Pitch N} {b : Bass N}

lemma response (full : T.Passes (Full L D.f) u)
    (x : ∀ s, High (a s) (D.tone s u))
    {e : Edges F}
    (hi : ∀ s, L.d ≤ a s)
    (sum : ∀ z s t, N.Hits z s t → e z.1 s.1 t.1 → b z ≤ a s + a t) :
    D.Tune e a b u := by
  rw [pass_full] at full
  refine ⟨fun i => ?_,x,fun z => D.high_note u e z x (sum z)⟩
  rw [diff_shape]
  exact (full i).sub (high_share (fun s => (x s).weaken (hi s)) i)

omit [Fintype I] in
 
lemma Tune.swap (t : D.Tune J.has a b u) (g : J.Good)
    (high : ∀ z s t, N.Hits z s t → J.has z.1 s.1 t.1 →
      ¬Fleet.kept z.1 s.1 t.1 → b z ≤ a s + a t) :
    D.Tune Fleet.kept a b u := by
  refine ⟨t.1,t.2.1,fun z => ?_⟩
  rw [note_part D u g z]
  exact (t.2.2 z).sub (D.high_note u _ z t.2.1 (fun _ _ m k => high _ _ _ m k.1 k.2))

omit [Fintype I] in
 
lemma trem_body (g : J.Good) (j : F.Entry) :
    helm (T.showAt u) (J.Z j) (D.trem Fleet.kept j u) = D.trem Fleet.kept j u := by
  unfold trem chord
  rw [map_sum]
  refine Finset.sum_congr rfl (fun ⟨s,t⟩ m => ?_)
  exact ((T.showAt u).action 0).mul C (N.win s).cell (N.win t).cell (J.out j).cell
    ((add_subset_add ((N.x s.1).sub s.2) ((N.x t.1).sub t.2)).trans
      (g.kept_sum _ _ _ (mem_pairs.mp m)))
    (D.tone_fixed u s) (D.tone_fixed u t)

omit [Fintype I] in
lemma Sound.trem_flash (h : D.Sound u) (j : F.Entry) :
    F.emit (fun s => T.sw D.w s u) j = D.trem Fleet.kept j u := by
  rw [←chord_kept]
  unfold trem
  exact chord_pull Sigma.fst (fun _ _ => Iff.rfl)
    (fun s => by rw [over_sigma]; exact h.weave s)

lemma Tune.flash {d : ℝ} {k : F.I → ℝ}
    (t : D.Tune Fleet.kept (fun _ => d) (fun z => 2*d+k z.1.1) u)
    (g : J.Good) (h : D.Sound u) (le : L.d ≤ d) :
    T.Passes (Full L D.f) u ∧ T.Shines D.w d k u := by
  rw [pass_full]
  refine ⟨fun i => ?_,fun s => ?_,fun j => ?_⟩
  · exact (D.diff_shape u i ▸ t.1 i : High _ (_ - _)).redo ((high_share t.2.1 i).weaken le)
  · rw [h.weave]
    exact .sum (fun _ _ => t.2.1 _)
  · rw [h.trem_flash,←trem_body g,helm,(N.z j).view]
    exact .sum (fun i _ => t.2.2 ⟨j,i⟩)

end Reel
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Bank.Rig -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

namespace Reel
variable (D : Reel T N L)

structure Rig (b : Log S P α) (q p : ℝ) : Prop where
  finite : ⊥ < T.cost b.1
  sound (u) : b ≤ u → D.Sound u
  diff (i) : T.Dial b (L.U i) (D.diff i)
  tone (s) : T.Dial b (N.span s) (D.tone s)
  note (e z) : T.Dial b (N.pan z) (D.note e z)
  ask : T.Reach b q (T.Passes (Ask J L D.f))
  full : T.Reach b p (T.Passes (Full L D.f))
  finish (g : J.Good) {d : ℝ} (hd : 1 ≤ d) {k : F.I → ℝ} (hn : ∀ i, 0 ≤ k i)
    {x} (win : T.Reach b x
      (fun u => T.Passes (Full L D.f) u ∧ T.Shines D.w d k u)) :
    p + ((∑ s, d*C.mass (J.D s)) + F.payoff J.R J.q k) ≤ x

variable {R : T.Rehearsal}

lemma play_old
    (word : R.J.word = readout D.f) (center : R.J.center = 0)
    (i) : R.Plays (D.old i) := by
  refine Rehearsal.play_word _ (fun t => ?_)
  have h := t.held
  rw [word,Word.all_map,center,readout_all _ _ (by intro _ _ _; rfl)] at h
  exact h i

abbrev base (R : T.Rehearsal) (B : Block R.J) : Log S P α := ⟨_,B.physical⟩

lemma exist_rig (e : Hydro T.E)
    {ts} (g : Valid T.c ts) (finite : ⊥ < T.cost 0)
    {f : I → α → P} (held : ∀ i, T.c.Holds (S.core 0) (f i))
    (unit : ∀ i k, ‖f i k‖ ≤ 1)
    (q p : ℝ) (eq : T.endpoint ts (Ask J L f) = q) (ep : T.endpoint ts (Full L f) = p)
    (r : N.Route L) :
    ∃ (D : Reel T N L), ∃ b, D.Rig b q p := by
  obtain ⟨c⟩ := Cage.nonempty J.slot
  obtain ⟨R,w,word,center,le,amp⟩ := lift e g finite c (readout f)
    ((readout_all _ _ (by intro _ _ _; rfl)).mpr held)
  let D : Reel T N L := ⟨r,f,w⟩
  have sw (s) : R.Plays (T.sw D.w s) := Rehearsal.play_sw le s
  have tone (s) : R.Plays (D.tone s) := (sw _).cut (N.win s).cell
  have share (i) : R.Plays (D.share i) := .sum tone _
  have trem (e j) : R.Plays (D.trem e j) :=
    Rehearsal.Plays.sum (f := fun t : N.Fine × N.Fine => D.tone t.1 * D.tone t.2)
      (fun _ => (tone _).mul (tone _)) _
  have a : ∀ᶠ B in R.stage, ∀ i, T.Dial (base R B) (L.U i) (D.diff i) :=
    eventually_all.mpr fun i =>
      (((D.play_old word center i).sub (share i)).dial (L.win i)).mono
        fun _ h => h _ le_rfl
  have s : ∀ᶠ B in R.stage, ∀ i, T.Dial (base R B) (N.span i) (D.tone i) :=
    eventually_all.mpr fun i =>
      ((sw i.1).dial (N.win i)).mono fun _ h => h _ le_rfl
  have n : ∀ᶠ B in R.stage, ∀ e z, T.Dial (base R B) (N.pan z) (D.note e z) :=
    eventually_all.mpr fun e => eventually_all.mpr fun z =>
      ((trem e z.1).dial (N.screen z)).mono fun _ h => h _ le_rfl
  obtain ⟨B,⟨l,h⟩,d,t,v⟩ := (amp.and (a.and (s.and n))).exists
  have valid := full_valid L held g
  refine ⟨D,base R B,h.finite,fun u m => D.sound u (l.trans m) unit,d,t,v,
    h.start (ask_valid J L held g) q eq.le,
    h.start valid p ep.le, ?_⟩
  intro good d hd k hn x win
  have price := h.finish valid _ good.wet good.rate hd hn win
  rw [ep,←EReal.coe_add] at price
  exact EReal.coe_le_coe_iff.mp price

end Reel
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Bank.Ticket -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

namespace Reel

def coverFee (a : Pitch N) := ∑ s, a s * C.mass (N.span s)

lemma coverFee_flat {d : ℝ} (dn : 0 ≤ d) (N : Lens J) :
    coverFee (N := N) (fun _ => d) ≤ ∑ s, d*C.mass (J.D s) := by
  rw [coverFee,Fintype.sum_sigma]
  refine Finset.sum_le_sum (fun s _ => ?_)
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (N.x s).mass dn

variable {D : Reel T N L} {b : Log S P α} {q p : ℝ}

namespace Rig
variable (r : D.Rig b q p)

def Ticket (_ : D.Rig b q p) (e : Edges F) (x : ℝ) (a : Pitch N) (n : Bass N) :=
  T.Reach b (x + coverFee a) (D.Tune e a n)

lemma call (fit : J.Fits L) : r.Ticket J.has (q + L.cap)
    (fun _ => 0) (fun z => J.h z.1.1) :=
  (r.ask.drive r.diff L.win (fun i u h => (r.sound u h).diff i)
    (fun _ => fit.pos.le)).map
      (fun u h g => (r.sound u h).asked fit g.1 g.2)
      (by simp [coverFee,Desk.cap])

lemma bid (fit : J.Fits L) {e : Edges F} {a : Pitch N} {n : Bass N}
    (lo : ∀ s, L.d ≤ a s)
    (sum : ∀ z s t, N.Hits z s t → e z.1 s.1 t.1 → n z ≤ a s + a t) :
    r.Ticket e p a n :=
  (r.full.drive r.tone N.win (fun s u h => (r.sound u h).tone s)
    (fun s => fit.pos.le.trans (lo s))).map
      (fun _ _ g => response g.1 g.2 lo sum) le_rfl

variable {r} {x y : ℝ} {a a' a'' : Pitch N} {n n' n'' : Bass N}

lemma Ticket.mid {e : Edges F}
    (h : r.Ticket e x a n) (h' : r.Ticket e y a' n')
    (ma : ∀ s, a'' s = (a s + a' s)/2)
    (mn : ∀ z, n'' z = (n z + n' z)/2) :
    r.Ticket e ((x+y)/2) a'' n'' := by
  have eq : coverFee a'' = (coverFee a + coverFee a')/2 := by
    unfold coverFee
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by rw [ma]; ring)
  rw [Ticket,eq,←add_div,add_add_add_comm]
  refine Reach.mid h h' ?_ r.finite
  refine .and (.all (fun i => (r.diff i).trio _ _ _ (by ring)))
    (.and (.all (fun s => (r.tone s).trio _ _ _ (ma s)))
          (.all (fun z => (r.note e z).trio _ _ _ (mn z))))

lemma Ticket.swap (t : r.Ticket J.has x a n) (g : J.Good)
    (hi : ∀ z s t, N.Hits z s t → J.has z.1 s.1 t.1 →
      ¬Fleet.kept z.1 s.1 t.1 → n z ≤ a s + a t) :
    r.Ticket Fleet.kept x a n :=
  Reach.map t (fun _ _ h => h.swap g hi) le_rfl

lemma Ticket.redeem {d : ℝ} {k : F.I → ℝ}
    (t : r.Ticket Fleet.kept x (fun _ => d) (fun z => 2*d+k z.1.1))
    (g : J.Good) (one : 1 ≤ d) (le : L.d ≤ d) (ok : ∀ i, 0 ≤ k i) :
    p + F.payoff J.R J.q k ≤ x := by
  have earn := r.finish g one ok (Reach.map t
    (fun u h win => win.flash g (r.sound u h) le) le_rfl)
  linarith only [earn,coverFee_flat (zero_le_one.trans one) N]

variable (r) {δ : ℝ}

lemma opening (A : N.Focus L.d δ) (g : J.Good) (fit : J.Fits L) :
    r.Ticket Fleet.kept ((q+L.cap+p)/2) A.a (fun z => A.b z + J.h z.1.1/2 - δ) := by
  have b : r.Ticket J.has p (fun s => 2*A.a s) (fun z => 2*A.b z-2*δ) := by
    refine r.bid fit (fun s => by linarith only [A.lo s,fit.pos]) (fun z s t hit has => ?_)
    by_cases h : Fleet.kept z.1 s.1 t.1
    · linarith only [(abs_le.mp (A.equal _ _ _ hit h)).1]
    linarith only [A.high _ _ _ hit has h,fit.pos]
  refine Ticket.swap ((r.call fit).mid b (fun _ => by ring) (fun _ => by ring))
    g (fun z s t hit has off => ?_)
  linarith only [A.high _ _ _ hit has off,fit.pos,fit.low z.1.1]

include r in

lemma settle (A : N.Focus L.d δ) (g : J.Good) (fit : J.Fits L)
    (ok : ∀ i, 0 ≤ J.h i / 4 - δ) :
    p + 4 * F.payoff J.R J.q (fun i => J.h i / 4 - δ) ≤ q + L.cap := by
  obtain ⟨m,h⟩ := (finite_range A.a).bddAbove
  let d := max m (max L.d 1)
  have big : m ≤ d := le_max_left ..
  have one : 1 ≤ d := le_max_of_le_right (le_max_right ..)
  have le : L.d ≤ d := le_max_of_le_right (le_max_left ..)
  have b : r.Ticket Fleet.kept p (fun s => 2*d-A.a s) (fun z => 4*d-A.b z-δ) := by
    refine r.bid fit (fun s => ?_) (fun z s t hit kept => ?_)
    · linarith only [show A.a s ≤ m from h ⟨s,rfl⟩,big,le]
    linarith only [(abs_le.mp (A.equal _ _ _ hit kept)).2]
  have earned := Ticket.redeem ((r.opening A g fit).mid b
    (fun _ => by ring) (fun _ => by ring)) g one le ok
  linarith only [earned]

end Rig
end Reel
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Pool -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : Config.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : Config S K α} {d : Config S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

structure Pool (C : Config.Costs S K) (v : FinEmb K p) where
  I : Type 1
  eng : I → Eng S v
  E : Mean I
  agree {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (h : c.Valid) :
    ∃ f : I → ℝ, (∀ i, (eng i).cost c 0 = f i) ∧
      Mean.Bounded f ∧ C.cost (.fin ⟨p,v⟩) c = E.avg f

lemma pool (a : Agree C v) : Nonempty (Pool C v) := by
  let : Infinite (Row S (Cp p)) := ⟨fun _ => rows_infinite S (Cp p) (toFinite _)⟩
  obtain ⟨I,eng,E,h⟩ := a (Row S (Cp p))
  exact ⟨⟨I,eng,E,h⟩⟩

omit [NumberField K] in
lemma intV (v : FinEmb K p) : Integral v := finEmb_norm_le_one v

namespace Pool
variable (P : Pool C v) [Finite α] [Nonempty α]

def bill (c : Config S K α) (ts) (i) := (quote (P.eng i) c ts).toReal

def price (c : Config S K α) (ts) := P.E.avg (P.bill c ts)

lemma info (hc : Valid c ts) :
    Mean.Bounded (P.bill c ts) ∧ ∀ i, quote (P.eng i) c ts = P.bill c ts i := by
  obtain ⟨f,zero,b,-⟩ := P.agree c hc.config
  obtain ⟨r,h⟩ := quote_upper (intV v) hc
  have lo (i) : f i ≤ quote (P.eng i) c ts := by rw [← zero]; exact quote_lower _ hc
  have hi (i) : quote (P.eng i) c ts ≤ ↑(f i + r) := by rw [EReal.coe_add, ← zero]; exact h _
  have eq (i) : quote (P.eng i) c ts = P.bill c ts i :=
    (EReal.coe_toReal ((hi i).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (lo i)).ne').symm
  refine ⟨b.sandwich (b.add (.const r)) ?_ ?_,eq⟩
  · intro i; rw [← EReal.coe_le_coe_iff, ← eq]; exact lo i
  · intro i; rw [← EReal.coe_le_coe_iff, ← eq]; exact hi i

lemma cost (j : Impl v ts t) (hc : Valid c ts) (i) :
    (P.eng i).cost c t = P.bill c ts i :=
  (j.quote _ hc).symm.trans ((P.info hc).2 i)

lemma base (hc : c.Valid) : P.price c 0 = C.cost (.fin ⟨p,v⟩) c := by
  obtain ⟨f,h,-,a⟩ := P.agree c hc
  have e : P.bill c 0 = f := funext fun i =>
    EReal.coe_injective ((P.cost .zero ⟨hc,by simp⟩ i).symm.trans (h i))
  rw [price,e,a]

variable [Finite β] [Nonempty β]

lemma le_fee (hc : Valid c ts) (hd : Valid d us) {b : ℝ}
    (h : ∀ E : Eng S v, quote E c ts ≤ quote E d us + b) :
    P.price c ts ≤ P.price d us + b := by
  rw [price,price, ← P.E.const b, ← P.E.add]
  refine P.E.mono (P.info hc).1 ((P.info hd).1.add (.const b)) (fun i => ?_)
  rw [← EReal.coe_le_coe_iff,EReal.coe_add, ← (P.info hc).2, ← (P.info hd).2]
  exact h _

lemma le_tape (hc : Valid c ts) (hd : Valid d us) (j : Impl v ts t) (k : Impl v us u) {b : ℝ}
    (h : ∀ E : Eng S v, E.cost c t ≤ E.cost d u + b) :
    P.price c ts ≤ P.price d us + b :=
  P.le_fee hc hd fun E => by rw [j.quote E hc,k.quote E hd]; exact h E

lemma eq_tape (hc : Valid c ts) (hd : Valid d us) (j : Impl v ts t) (k : Impl v us u)
    (h : ∀ E : Eng S v, E.cost c t = E.cost d u) : P.price c ts = P.price d us := by
  unfold price
  apply congrArg _
  funext i
  apply EReal.coe_injective
  rw [← P.cost j hc, ← P.cost k hd]
  exact h _

end Pool
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Mix -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : Config S K α}

abbrev blend (x a b : ℝ) := (1-x)*a + x*b

lemma mix_final {x a b c d : ℝ} :
    Mix x (finalTape (retarget t a b) z) (finalTape (retarget t c d) z)
      (finalTape (retarget t (blend x a c) (blend x b d)) z) := by
  unfold finalTape target
  simp only
  rw [show t.center + blend x b d = (1-x)*(t.center+b) + x*(t.center+d) by unfold blend; ring]
  exact .tap

variable [Finite α] [Nonempty α] {x : ℝ} {ws : Multiset (Test S L α)}

lemma mix_impl (v : K →+* L) (h : ATest.Mix x ts us ws) {D} (d : Set.Finite D) :
    ∃ p q r, Impl v ts p ∧ Impl v us q ∧ Impl v ws r ∧ Mix x p q r ∧
      Disjoint D (used p) ∧ used p = used q ∧ used p = used r := by
  induction h generalizing D with
  | refl ts =>
    obtain ⟨p,i,g⟩ := implement_fresh v ts d
    exact ⟨p,p,p,i,i,i,.refl _,g,rfl,rfl⟩
  | add _ _ l r =>
    obtain ⟨p,q,s,i,j,k,m,g,a,b⟩ := l d
    obtain ⟨p',q',s',i',j',k',m',g',a',b'⟩ := r (d.union (used_fin p))
    obtain ⟨g',dd⟩ := disjoint_union_left.mp g'
    exact ⟨_,_,_,i.add i' dd,j.add j' (by rwa [Apart,← a,← a']),k.add k' (by rwa [Apart,← b,← b']),
      m.add m',by rw [used_add, disjoint_union_right]; exact ⟨g,g'⟩,
      by rw [used_add,used_add,a,a'],by rw [used_add,used_add,b,b']⟩
  | @test F U u c w h h' e e' =>
    let t : Test S L α := ⟨F,U,u,c,w,h,e⟩
    obtain ⟨p,z,P,g⟩ := prepare v t d
    have Q := P.retarget h' e'
    have R := P.retarget (blend x h h') (blend x e e')
    exact ⟨_,_,_,.single P,.single Q,.single R,
      .add (.refl _) (mix_final (t:=t) (a:=h) (b:=e)),by rwa [P.footprint],
      P.footprint.trans Q.footprint.symm,P.footprint.trans R.footprint.symm⟩

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Prices -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : Config.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : Config S K α} {d : Config S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

section
omit [NumberField K]

lemma valid_add (hc : Valid c ts) {a : Config S K α} (ha : a.Good) : Valid (c+a) ts :=
  ⟨hc.config.add ha,fun b m => all_imp (hc.held b m) (fun _ h => h.add)⟩

lemma pull_member (hc : Valid c ts) (f : β → α) {b} (hb : b ∈ ts.map (ATest.pull f)) :
    b.Held (Config.pull f c) := by
  obtain ⟨b,m,rfl⟩ := Multiset.mem_map.mp hb
  change (b.word.map f).All _
  rw [Word.all_map]
  exact all_imp (hc.held b m) fun _ h => h.pull f

lemma valid_prod (hc : Valid c ts) (hd : Valid d us) :
    Valid (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) := by
  refine ⟨hc.config.prod hd.config,fun _ m => ?_⟩
  rcases Multiset.mem_add.mp m with h | h
  · exact all_imp (pull_member hc _ h) (fun _ g => g.add)
  · exact all_imp (pull_member hd _ h) (fun _ g => g.add_left)
end

namespace Pool
variable (P : Pool C v) [Finite α] [Nonempty α] [Finite β] [Nonempty β]

lemma pull (hc : Valid c ts) (e : β ≃ α) :
    P.price (Config.pull e c) (ts.map (ATest.pull e)) = P.price c ts := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.eq_tape ⟨hc.config.pull e.injective,fun _ => pull_member hc e⟩ hc
    (j.copy e.surjective) j (fun E => E.pull hc.config.good e)

lemma prod (hc : Valid c ts) (hd : Valid d us) :
    P.price (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      P.price c ts + P.price d us := by
  obtain ⟨t,j⟩ := implement v ts
  obtain ⟨u,k,g⟩ := implement_fresh v us (used_fin t)
  have f : Function.Surjective (@Prod.fst α β) := fun a => ⟨(a,Classical.ofNonempty),rfl⟩
  have s : Function.Surjective (@Prod.snd α β) := fun b => ⟨(Classical.ofNonempty,b),rfl⟩
  have m := (j.copy f).add (k.copy s) (by rwa [Apart,used_copy f,used_copy s])
  rw [price,price,price, ← P.E.add]
  apply congrArg _
  funext i
  apply EReal.coe_injective
  rw [← P.cost m (valid_prod hc hd)]
  exact (P.eng i).prod hc.config.good hd.config.good g _ _ (P.cost j hc i) (P.cost k hd i)

lemma mono (hc : Valid c ts) {d : Config S K α} {us} (hd : Valid (c+d) (ts+us)) :
    P.price c ts ≤ P.price (c+d) (ts+us) := by
  obtain ⟨t,j⟩ := implement v ts
  obtain ⟨u,k,g⟩ := implement_fresh v us (used_fin t)
  rw [← add_zero (P.price _ (ts+us))]
  apply P.le_tape hc hd j (j.add k g)
  intro E
  rw [EReal.coe_zero,add_zero]
  have gd := (Config.good_add.mp hd.config.good).2
  exact (E.mono hc.config.good gd).trans (k.mono (W:=j.site E (valid_add hc gd)) g
    (fun _ m => hd.held _ (Multiset.mem_add.mpr (.inr m))))

lemma convex (hc : Valid c ts)
    {d e : Config S K α} {us ws} (hd : Valid d us) (he : Valid e ws)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hm : Config.Mix x c d e) (hw : ATest.Mix x ts us ws) :
    P.price e ws ≤ (1-x)*P.price c ts + x*P.price d us := by
  obtain ⟨t,u,w,j,k,l,g,-⟩ := mix_impl v hw finite_empty
  rw [price,price,price,← P.E.const_mul,← P.E.const_mul,← P.E.add]
  refine P.E.mono (P.info he).1
    (((P.info hc).1.const_mul _).add ((P.info hd).1.const_mul _)) fun i => ?_
  rw [← EReal.coe_le_coe_iff,← P.cost l he]
  exact (P.eng i).convex hc.config.good hd.config.good he.config.good hx hm g _ _
    (P.cost j hc i) (P.cost k hd i)

lemma free (hc : Valid c ts) {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    P.price (c + Config.record x f) ts = P.price c ts := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.eq_tape (valid_add hc Config.good_record) hc j j
    (fun E => E.free hc.config.good h)

lemma move {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
    (hx : Valid (c + Config.record x f) ts) (hy : Valid (c + Config.record y f) ts) :
    P.price (c + Config.record y f) ts ≤ P.price (c + Config.record x f) ts + d * Config.rangeLog f := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.le_tape hy hx j j (fun E => E.move (Config.good_add.mp hx.config.good).1 h f)

lemma copy (hc : Valid c ts) (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    P.price (c + ∑ x ∈ r, Config.record (F.site x) f) ts ≤
      P.price c ts + (gwidth r - gwidth s) * Config.rangeLog f := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.le_tape (valid_add hc (by simp)) hc j j
    (fun E => E.copy hc.config.good F hs hr h)

lemma mask_zero (hc : Valid c ts) (b f x) :
    P.price (c + Config.mask b f x 0) ts = P.price (c + Config.record (S.core x) f) ts := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.eq_tape (valid_add hc (by simp)) (valid_add hc Config.good_record) j j
    (fun E => E.mask_zero hc.config.good b f x)

end Pool
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Bit -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

variable {K : Type} [Field K] {v : K →+* L}

lemma bit_band {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ i : Band, 2*ε ≤ i.a*d ∧ 2*d * Real.log ((2*i.a+i.b)/(i.a+i.b)) ≤ ε := by
  let a := 2*ε/d
  let b := a+2*d*a/ε
  have pa : 0 < a := by unfold a; positivity
  have ab : a < b := by exact lt_add_of_pos_right _ (by positivity)
  refine ⟨⟨a,b,pa,ab⟩,show 2*ε ≤ a*d by unfold a; rw [div_mul_cancel₀ _ hd.ne'], ?_⟩
  change 2*d * Real.log ((2*a+b)/(a+b)) ≤ ε
  have u := Real.log_le_sub_one_of_pos (show 0 < (2*a+b)/(a+b) by positivity)
  have h : (b-a)*ε = 2*d*a := by dsimp only [b]; rw [add_sub_cancel_left,div_mul_cancel₀ _ he.ne']
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*d)).trans
  have hb := pa.trans ab
  field_simp
  linarith only [h, mul_pos pa he]

abbrev bitWord (S : Scene) (L : Type) [NormedField L] {α : Type} (z : α → Bool) : Word S L α :=
  .leaf (fun j => if z j then 1 else 0)

def Quiet (F : Frame S) (d ε : ℝ) (T : Finset Band) {α : Type}
    (N : Word S L α → ℝ) (z : α → Bool) :=
  ∀ j ∈ T, N ((bitWord S L z).cut F (F.slab j) (F.slab_cell j)) ≤ exp (ε-d*j.a)

lemma copy_bit (I : Integral v) (F : Frame S) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ T, ∀ {α : Type} [Finite α] [Nonempty α] (W : World S v α)
      {x : ℝ} {z : α → Bool}, W.c.Holds (S.core x) z →
      Quiet F d ε T (W.profile x) z →
      W.eng.cost (W.c + Config.record (S.core (x+d)) z) W.tape ≤ W.eng.cost W.c W.tape + ε := by
  obtain ⟨i,ia,fee⟩ := bit_band hd he
  obtain ⟨T,m⟩ := mesh F i (div_pos he hd)
  refine ⟨T, ?_⟩
  intro α _ _ W x z hz q
  let b : Sensor K α := ⟨i,fun j => if z j then 1 else 0,x,d⟩
  have hx : Interior b x := by simp [Interior,Sensor.plus,Sensor.minus,b,hd]
  have hr : W.c.Holds (S.core x) b.read := hz.comp (fun o => if o then 1 else 0)
  suffices known : W.Known b x F by
    apply (W.eng.bit W.good z i x d hd).trans
    exact add_le_add (World.install_sensor I hx hr known).le (EReal.coe_le_coe fee)
  have bit : readWord S v b = bitWord S L z := by
    apply congrArg Word.leaf; funext j; cases e : z j <;> simp [readVal,b,e]
  unfold World.Known
  rw [show b.lo x = i.a by simp [Sensor.lo,b,Sensor.plus,hd.ne'],
      show b.hi x = i.b by simp [Sensor.hi,b,Sensor.minus,hd.ne'],bit]
  apply to_slabs
  apply via_mesh_slab (W.realistic x) m
  intro j hj
  refine ⟨d*j.a-ε,fun r hr => ?_,by simpa using q j hj⟩
  apply (min_le_left ..).trans
  simp only [Sensor.plus,b]
  have u := (lt_div_iff₀ hd).mp (m.tiny j hj).2.2
  linarith only [u,ia,mul_le_mul_of_nonneg_left hr.2.le hd.le]

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Arena -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : Config.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : Config S K α} {d : Config S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

namespace Pool
variable (P : Pool C v) [Finite α] [Nonempty α]

lemma add_test (hc : Valid c ts)
    {t : Test S (Cp p) α} (ht : t.Held c)
    (a b : ℝ) (ok : Accept t a b) (near : Near (worst v c ts) t a b) :
    P.price c (ts + {t}) ≤ P.price c ts + fee t.F t.U a b :=
  P.le_fee (valid_test hc ht) hc (fun E => quote_test E (intV v) hc ht ok near)

lemma add_sensor (hc : Valid c ts)
    (z : Sensor K α) {x} (hx : Interior z x) (hr : c.Holds (S.core x) z.read)
    (F : Frame S)
    (hm : Slabs (worst v c ts x) (readWord S v z) F (z.lo x) (z.hi x) (z.tent x)) :
    P.price (c + Config.sensor z) ts = P.price c ts := by
  obtain ⟨t,j⟩ := implement v ts
  apply P.eq_tape (valid_add hc (Config.good_sensor.mpr hx.size.le)) hc j j
  intro E
  have model := j.theory (W:=j.site E hc) (intV v) le_rfl hc
  apply World.install_sensor (W:=j.site E hc) (F:=F) (intV v) hx hr
  exact fun i l r a h => (model.le x _).trans (hm i l r a h)

lemma add_shift (hc : Valid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : Interior z x) (hr : c.Holds (S.core x) z.read)
    {d : ℝ} (hd : 0 ≤ d) (hy : Interior (slide z d) x) :
    P.price (c + Config.sensor (slide z d)) ts ≤
      P.price c ts + d * max 0 (Real.log ((slide z d).hi x / (slide z d).lo x)) := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.le_tape (valid_add hc (Config.good_sensor.mpr hy.size.le)) hc j j
    (fun E => World.shift_sensor (W:=j.site E hc) (intV v) hz hx hr hd hy)

lemma bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ T, ∀ {α : Type} [Finite α] [Nonempty α]
      {c : Config S K α} {ts}, Valid c ts →
      ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
      Quiet F d ε T (worst v c ts x) z →
      P.price (c + Config.record (S.core (x+d)) z) ts ≤ P.price c ts + ε := by
  obtain ⟨T,h⟩ := copy_bit (intV v) F d ε hd he
  refine ⟨T, ?_⟩
  intro α _ _ c ts hc x z hz q
  obtain ⟨t,j⟩ := implement v ts
  apply P.le_tape (valid_add hc Config.good_record) hc j j
  intro E
  have model := j.theory (W:=j.site E hc) (intV v) le_rfl hc
  exact h (j.site E hc) hz (fun i m => (model.le x _).trans (q i m))

def arena : Arena C v :=
  { cost := P.price
    N c ts := worst v c ts
    compact := compact _ _
    stable := stable _ _
    base := P.base
    prod hc _ _ := P.prod hc
    pull := P.pull
    mono := P.mono
    free := P.free
    convex := P.convex
    move := P.move
    copy := P.copy
    mask_zero := P.mask_zero
    model _ _ _ _ _ := ((worst_theory v _ _).model _).map _
    extend := by
      intro α β _ _ _ _ c ts _ m f _ x w _ d us _
      exact ((worst_theory v _ _).restrict (d:=d) (us:=us) m f).le x w
    transport _ := (worst_theory v _ _).transport
    wall _ := (worst_theory v _ _).wall
    test _ := (worst_theory v _ _).test, add_test := P.add_test
    sensor _ := (worst_theory v _ _).sensor, add_sensor := P.add_sensor, add_shift_sensor := P.add_shift
    copy_bit := P.bit }

end Pool

theorem arena (a : Agree C v) : Nonempty (Arena C v) :=
  (pool a).map Pool.arena

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Bank.Earn -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

open Virtual Chip Filter Theater Sheet

variable {K P α : Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v : K →+* P}
variable {W : World S v α} {T : Theater S v α}

variable {N : Lens J}

open Topology

lemma earn_literal (good : J.Good) (fit : J.Fits L) (e : Hydro T.E)
    {ts} (g : Valid T.c ts) (finite : ⊥ < T.cost 0)
    {f : I → α → P} (held : ∀ i, T.c.Holds (S.core 0) (f i))
    (unit : ∀ i k, ‖f i k‖ ≤ 1)
    (q p : ℝ) (eq : T.endpoint ts (Ask J L f) = q) (ep : T.endpoint ts (Full L f) = p) :
    p + J.credit ≤ q + L.cap := by
  let pay δ := p + 4 * F.payoff J.R J.q (fun i => J.h i / 4 - δ)
  have cont : Continuous pay := by unfold pay Fleet.payoff; fun_prop
  have atZero : pay 0 = p + J.credit := by
    unfold pay Stencil.credit Fleet.payoff
    rw [Finset.mul_sum]
    exact congrArg (p+·) (Finset.sum_congr rfl (fun _ _ => by ring))
  rw [←atZero]
  refine le_of_tendsto ((cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.mpr (fun i => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < J.h i / 4 by linarith only [good.high i])))] with δ dp gt
  obtain ⟨N,⟨r⟩,⟨a⟩⟩ := Lens.refine_score good fit dp
  obtain ⟨_,_,rig⟩ := Reel.exist_rig e g finite held unit q p eq ep r
  exact rig.settle a good fit (fun i => sub_nonneg.mpr (gt i).le)

theorem pool_bank [NumberField K] {B : Config.Costs S K}
    {p : Nat.Primes} {w : FinEmb K p} (O : Pool B w)
    (h : ∀ i, Hydro (O.eng i)) : Bank O.arena := by
  refine ⟨?_⟩
  intro C F I G _ J L good fit α _ _ c ts g f held unit
  change O.price c _ + _ ≤ O.price c _ + _
  unfold Pool.price
  rw [←O.E.const J.credit,←O.E.const L.cap,←O.E.add,←O.E.add]
  have a := O.info (ask_valid J L held g)
  have b := O.info (full_valid L held g)
  refine O.E.mono (b.1.add (.const _)) (a.1.add (.const _)) (fun i => ?_)
  let T : Theater S w α := ⟨c,g.config.good,O.eng i⟩
  obtain ⟨_,eq,_⟩ := O.agree c g.config
  exact earn_literal (T := T) good fit (h i) g
    ((EReal.bot_lt_coe _).trans_eq (eq i).symm) held unit _ _ (a.2 i) (b.2 i)

end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Burn.Board -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

open Aero Bose Device Spool
namespace Cage
variable (c : Cage D)
variable (d : Aero.Inner K L) (r : d.Rep S) (n : ℕ) (i : d.State S)

open MvPolynomial

def logbook (s : F.Slot) := (c.book n s).map C.site

def fee := ∑ s, d.rent i (c.logbook n s)

def gas : Gas S.Site F.Slot where
  core := S.core 0
  row := d.heat i ((c.row n).map C.site)
  facets s := d.web i (c.logbook n s)

variable (f : F.Slot → Row S L)

lemma fork_lower (s : F.Slot) :
    port (d.price i) ⟨(c.gas d n i).row.site,-(c.gas d n i).row.score⟩ (inv (f s)) +
      bank (d.price i) ((c.gas d n i).facets s) (y (f s)) +
      coin (-d.rent i (c.logbook n s)) ≤ d.solders i n (c.starter (α := α) f s) := by
  let b := (c.cut n s).map C.site
  have incl : b.lo ∈ b.B.pairs := by
    change _ ∈ (c.logbook n s).pairs
    rw [logbook,Inner.pairs_map]
    exact Finset.mem_image_of_mem _ (c.center_mem n s)
  have dummy : d.rentUp i b.B b.lo = d.rent i b.B := by
    rw [Inner.rentUp,Inner.rent,Finset.union_singleton,Finset.insert_eq_of_mem incl]
  rw [add_comm (port ..),starter,d.solders_one]
  change _ ≤ d.fork i _ b _
  rw [Inner.fork,Spool.packet,dummy]
  exact add_le_add (add_le_add (le_add_of_nonneg_right (stock_bank ..).pos) le_rfl) le_rfl

lemma ignition :
    (c.gas d n i).readerPorts f (d.price i) +
      issue (Gas.insertVars f) ((c.gas d n i).walls (d.price i)) +
      coin (-c.fee d n i) ≤ d.solders i n (c.ignite (α := α) f) := by
  rw [Gas.readerPorts,Gas.walls,map_sum,fee,←Finset.sum_neg_distrib,map_sum,ignite,map_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  simpa [bank_sum,issue_port,Gas.insertVars] using c.fork_lower d n i (α := α) f s

variable (a : ℝ) (h : F.I → ℝ)

lemma pot_eq :
    issue (Gas.insertVars f)
        ((c.gas d n i).pot (d.price i) (a/i.t) (fun j => h j/i.t)) =
      d.solders i n (flash (α := α) f a h) := by
  simp only [Gas.pot,map_add,map_sum,flash,rodTap,d.solders_one,Inner.solder,issue_port,
    Inner.prong]
  simp only [spawn,Fleet.emit,Fleet.quad,map_sum,map_mul,map_neg,route_variableAt,neg_neg,
    Gas.insertVars,aeval_X,Inner.heat,billPair,rod,add_div,mul_div_assoc]
  rfl

def gross := (c.gas d n i).gross (d.price i) (a/i.t) (fun j => h j/i.t)

variable [Finite α]

lemma board_est (x : Config S K α) (t : Tape S L α)
    (inj : Function.Injective f) (fresh : ∀ s, f s ∉ used t)
    {e : ℝ} (le : ↑(c.fee d n i - e) ≤ c.gross d n i a h) :
    play (d.board i n x t) ≤
      play (d.board i n x (t+c.ignite f+flash f a h)) + e := by
  have est : play (d.board i n x t) + c.gross d n i a h + ↑(-c.fee d n i) ≤
      play (d.board i n x (t+c.ignite f+flash f a h)) := by
    rw [gross,Gas.gross,←Gas.splice f inj _ _ fresh (d.board_wound _ _ _ Subset.rfl),
      ←play_coin]
    apply play_mono
    rw [map_add,pot_eq,←add_assoc ((c.gas d n i).readerPorts (α := α) f (d.price i)), add_assoc, add_right_comm _ (d.solders i n (flash f a h)) (coin _),Inner.board,Inner.board,map_add,map_add, add_assoc (d.solders i n t),←add_assoc _ (d.solders i n t)]
    exact add_le_add le_rfl (add_le_add (c.ignition d n i f) le_rfl)
  simpa only [add_assoc,←EReal.coe_add,
    show c.fee d n i-e+(-c.fee d n i+e)=0 by ring,EReal.coe_zero,add_zero] using add_le_add_left ((add_le_add (add_le_add le_rfl le) le_rfl).trans est) (e:EReal)

end Cage
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Burn.Vent -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

open Aero Bose Device Spool
namespace Cage
variable (c : Cage D)
variable (d : Aero.Inner K L) (r : d.Rep S) (n : ℕ) (i : d.State S)

def vent (b : F.Slot → ℝ) :=
  ∑ s, d.rise i (c.logbook n s) ((center C (b s)).map C.site)

def target (D : F.Slot → Set C.M) (b : F.Slot → ℝ) :=
  ∑ s, b s * C.mass (D s)

def base (b : F.Slot → ℝ) := (c.gas d n i).baseline (d.price i) (fun s => b s / i.t)

lemma base_eq (b : F.Slot → ℝ) (le : ∀ s, b s ≤ n) :
    c.base d n i b = ↑(c.fee d n i + c.vent d n i b) := by
  have cast (u : F.Slot → ℝ) : (↑(∑ s, u s) : EReal) = ∑ s, (u s : EReal) :=
    map_sum (⟨⟨_,EReal.coe_zero⟩,EReal.coe_add⟩ : ℝ →+ EReal) _ _
  rw [base,Gas.baseline,Gas.clean,fee,vent,←Finset.sum_add_distrib,cast]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Inner.rise,add_sub_cancel,←d.rentUp_eq i ((le s).trans_lt (c.high n)),
    Finset.union_singleton]
  have zero : C.site 0 = S.core 0 := by simp
  simp only [Inner.heat,billPair,center,Pair.map,id_eq,zero]
  rfl

abbrev turn := (atTop : Filter ℕ).curry r.f

lemma heat : Tendsto (fun x => (x.2.t : ℝ)) (turn d r) atTop :=
  Tendsto.curry (.of_forall fun _ => Aero.high r)

lemma limit (b : F.Slot → ℝ) (nn : ∀ s, 0 ≤ b s) :
    Tendsto (fun x => c.vent d x.1 x.2 b) (turn d r) (𝓝 (target D b)) := by
  unfold vent target
  refine tendsto_finsetSum _ (fun s _ => ?_)
  intro A hA
  refine eventually_curry_iff.mpr ?_
  filter_upwards [(c.bill s _ (nn s)).eventually (eventually_eventually_nhds.mpr hA),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b s))]
    with m hm le
  exact (d.rise_limit r C (c.good m s _ le)).eventually hm

lemma bounds (b : F.Slot → ℝ) (nn : ∀ s, 0 ≤ b s) {e : ℝ} (ep : 0 < e) :
    ∀ᶠ x in turn d r,
      c.base d x.1 x.2 b ∈ Ioo (↑(c.fee d x.1 x.2 + (target D b-e))) (↑(c.fee d x.1 x.2 + (target D b+e))) := by
  have high : ∀ᶠ x in turn d r, ∀ s, b s ≤ x.1 :=
    eventually_all.mpr fun s => eventually_curry_iff.mpr
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b s))).mono
        fun _ h => .of_forall fun _ => h)
  filter_upwards [high,(c.limit d r _ nn).eventually
    (Ioo_mem_nhds (sub_lt_self _ ep) (lt_add_of_pos_right _ ep))] with x hi est
  rw [base_eq _ _ _ _ _ hi,mem_Ioo,EReal.coe_lt_coe_iff,EReal.coe_lt_coe_iff, add_lt_add_iff_left,add_lt_add_iff_left]
  exact est

lemma upper_shift (a : ℝ) (s : F.Slot) (b : ℝ) (hn : 0 ≤ a) (hb : 0 ≤ a+b)
    {e : ℝ} (ep : 0 < e) :
    ∀ᶠ x in turn d r, (c.gas d x.1 x.2).baseline (d.price x.2)
      (Gas.shift (a/x.2.t) s (b/x.2.t)) ≤
      ↑(c.fee d x.1 x.2 + ((target D (fun _ => a) + b*C.mass (D s))+e)) := by
  filter_upwards [c.bounds d r (Gas.shift a s b) (fun j => by
    unfold Gas.shift; split <;> simp [*]) ep] with x hx
  rw [show Gas.shift (a/x.2.t) s (b/x.2.t) =
      fun j => Gas.shift a s b j / x.2.t from funext fun _ => by
        unfold Gas.shift; split <;> simp [add_div]]
  refine hx.2.le.trans (EReal.coe_le_coe ?_)
  simp [target,Gas.shift,add_mul,Finset.sum_add_distrib]

end Cage
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Burn.Hot -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

open Aero Bose Device Spool
namespace Cage
variable (c : Cage D)
variable (d : Aero.Inner K L) (r : d.Rep S) (n : ℕ) (i : d.State S)

lemma gross_lower [CharZero L] {R : F.Slot → ℝ} {q : ℝ}
    (wet : F.Wet R q) (rate : ∀ s, R s < C.mass (D s))
    {a : ℝ} (ha : 1 ≤ a) {h : F.I → ℝ} (hn : ∀ j, 0 ≤ h j)
    (e : ℝ) (he : -(target D (fun _ => a) + F.payoff R q h) < e) :
    ∀ᶠ x in turn d r, ↑(c.fee d x.1 x.2 - e) ≤ c.gross d x.1 x.2 a h := by
  let b := target D (fun _ => a)
  obtain ⟨δ,pos,slack,gap⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ < (e + b + F.payoff R q h)/2 ∧
      ∀ s, δ < (C.mass (D s)-R s)/3 := by
    refine Eventually.exists (f := 𝓝[>] (0:ℝ))
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        ((gt_mem_nhds (by unfold b; linarith only [he])).and
          (eventually_all.mpr fun s => gt_mem_nhds (by linarith only [rate s])))))
  let M s := C.mass (D s) + 2*δ
  have lo : ∀ᶠ x in turn d r, ∀ s, 1/q ≤ x.2.t*R s :=
    eventually_all.mpr fun s =>
      ((heat d r).atTop_mul_const (show 0 < R s from (wet s.1).rate s.2)).eventually
        (eventually_ge_atTop _)
  have an : 0 ≤ a := zero_le_one.trans ha
  filter_upwards [lo,c.bounds d r (fun _ => a) (fun _ => an) pos,
    eventually_all.mpr (fun s => c.upper_shift d r a s 1 an (by positivity) pos),
    eventually_all.mpr (fun s => c.upper_shift d r a s (-1) an (by linarith only [ha]) pos),
    (heat d r).eventually (eventually_ge_atTop (1/δ)),
    (heat d r).eventually (Reg.eventually_loss d.v d.ultra d.k d.k_nn M pos)]
      with x high bnd plus minus huge loss
  have tp := d.tpos x.2
  refine le_trans (EReal.coe_le_coe ?_) ((c.gas d x.1 x.2).yield_est
    (d.price x.2) R q wet _ tp high _ (fun j => div_nonneg (hn j) tp.le) _ _
    bnd.1 (fun s => M s * x.2.t) (1/x.2.t) (by positivity) ?_ ?_ δ
    (fun _ _ _ => loss _ (d.log_w x.2)))
  · rw [show (x.2.t : ℝ) * F.payoff R q (fun j => h j / x.2.t) =
        F.payoff R q h by
      simp [Fleet.payoff,Finset.mul_sum,←mul_assoc,mul_div_cancel₀ _ tp.ne']]
    unfold b at slack
    linarith only [slack]
  · intro s
    refine (plus s).trans (EReal.coe_le_coe ?_)
    rw [mul_comm (M s), ←mul_assoc,div_mul_cancel₀ _ tp.ne']
    unfold M; linarith only
  · intro s
    rw [←neg_div]
    refine (minus s).trans (EReal.coe_le_coe ?_)
    rw [mul_add,←mul_assoc (_ / _),div_mul_cancel₀ _ tp.ne']
    rw [neg_div]
    have bound : 1/(x.2.t:ℝ) ≤ δ := by rw [div_le_iff₀ tp,mul_comm]; exact (div_le_iff₀ pos).mp huge
    linarith only [gap s,bound]

end Cage

theorem hydro [CharZero L] (d : Aero.Inner K L) (r : d.Rep S) (hd : d.Nominal) :
    Hydro (d.engine r hd (Row S L)) := by
  constructor
  · intro α _ _ x t _ fresh s
    refine d.fare_eq r (.of_forall fun n i => ?_)
    rw [d.board_fresh i n x fresh (by simp [vars]),map_zero,Inner.fold,
      same (mask_zero ..),model_coin _ _ (d.rentUp_eq i (s n).strict),
      ←map_add,add_neg_cancel,map_zero,add_zero]
  · intro F C D R q wet rate a ha h hn α _ _ x t c f inj fresh
    let p := Cage.target D (fun _ => a) + F.payoff R q h
    suffices d.fare r x t ≤ d.fare r x (t + c.ignite f + Cage.flash f a h) + ↑(-p) by
      exact (add_le_add_left this (p:EReal)).trans_eq (by
        rw [add_assoc,←EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero]
        rfl)
    refine d.fare_charge r fun e he => ?_
    filter_upwards [eventually_curry_iff.mp (c.gross_lower d r wet rate ha hn e he)]
      with n hn'
    filter_upwards [hn'] with i hi
    exact c.board_est d n i f _ _ x t inj fresh hi

end OAI.NumberTheory.EllipticRank.Apex
end
end
