import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase30
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase22

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_IPC_Play -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

section
variable {W : Type*} {α : W → Type} {Q : Flow.Ports}

lemma scene_prod (A B : Block α Q) :
    (A.prod B).c.reveals (A.prod B).s + (A.prod B).t =
      (A.c.reveals A.s + A.t).pull Prod.fst + (B.c.reveals B.s + B.t).pull Prod.snd := by
  simp only [Block.prod,Ctx.reveals_prod,Test.add_pull]; abel

lemma scene_pi {I : Type} [Fintype I] (A : I → Block α Q) :
    (Block.pi A).c.reveals (Block.pi A).s + (Block.pi A).t =
      ∑ i, ((A i).c.reveals (A i).s + (A i).t).pull (· i) := by
  simp only [Test.add_pull,Finset.sum_add_distrib]
  refine congrArg (· + (Block.pi A).t) ?_
  simp only [Ctx.reveals, Test.sum_pull]
  exact Fintype.sum_sigma _

end

namespace Draw

variable {Q : Flow.Ports}

lemma read_pair (c d : Ctx P.W.Sym) (x : D.Draw c.toSlotList)
    (y : D.Draw d.toSlotList) (h) :
    read (c.prod d) (x.pair y h) = fun w => (x.read c w, y.read d w) := by
  apply read_eq
  rintro (i|i)
  · exact x.sym_read c i
  · exact y.sym_read d i

lemma film_pair (A B : Block P.W.Sym Q) (x : D.Draw A.slots)
    (y : D.Draw B.slots) (h) :
    film (A.prod B) (x.pair y h) = x.film A + y.film B := by
  unfold film
  rw [scene_prod,Test.add_pull,Test.pull_pull,Test.pull_pull]

  erw [read_pair A.c B.c]
  rfl

lemma show_pair (v) (A B : Block P.W.Sym (P.K.ports v)) (x : D.Draw A.slots)
    (y : D.Draw B.slots) (h) :
    showAt v (A.prod B) (x.pair y h) = x.showAt v A + y.showAt v B := by
  rw [showAt, film_pair, test_add]; rfl

lemma show_noop (v) (c : Ctx P.W.Sym) (x : D.Draw c.toSlotList) :
    x.showAt v (.noop c) = widen (tray x.box) := by
  rw [show_starts]; simp [Block.noop]

variable {I : Type} [Fintype I]

lemma read_nth (c : I → Ctx P.W.Sym)
    (x : D.Draw (.pi (fun i => (c i).toSlotList))) (i) :
    (fun w => read (.pi c) x w i) = (x.nth i).read (c i) :=
  ((x.nth i).read_eq (c i) (fun w => read (.pi c) x w i) (fun j => sym_read (.pi c) x ⟨i,j⟩)).symm

lemma film_pi (A : I → Block P.W.Sym Q)
    (x : D.Draw (.pi (fun i => (A i).slots))) :
    film (Block.pi A) x = ∑ i, (x.nth i).film (A i) := by
  rw [film,scene_pi,Test.sum_pull]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Test.pull_pull]
  exact congrArg _ (read_nth (fun i => (A i).c) x i)

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Core -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {c d : Ctx P.W.Sym}

lemma Model.query (g : S.Model T) (x : D.Draw c.toSlotList) (a : x.box ⊆ T.box) (v s t) :
    S.wallet.q ⟨c,v,s,t⟩ = T.τ.q (D.mode v)
      (widen (T.base x.box) + D.test v ((c.reveals s + t).pull (x.read c))) :=
  g.cost v ⟨c,s,t⟩ x a

lemma noquery (h : ¬ S.wallet.Has c.toSlotList) (v s t) : S.wallet.q ⟨c,v,s,t⟩ = 0 :=
  value_empty _ h

private lemma reroute (r : Ctx.Reindex c d) (y : D.Draw d.toSlotList) :
    ∃ x : D.Draw c.toSlotList, x.box = y.box ∧ r.b ∘ x.read c = y.read d ∧
      ∀ s, x.starts (s ∘ r.a) = y.starts s := by
  let x : D.Draw c.toSlotList := y.pick _ r.a.injective (fun i => (r.ha i).symm)
  have eq (i) : x.atTicket i = y.atTicket (r.a i) := Draw.pick_at ..
  refine ⟨x,y.pick_box _ r.a.surjective ..,?_,?_⟩
  · refine (y.read_eq d _ ?_).symm
    intro j
    obtain ⟨i,rfl⟩ := r.a.surjective j
    funext w
    apply sigma_mk_injective (β := P.W.Sym)
    rw [Function.comp_apply, Function.comp_apply]
    calc
      _ = _ := (r.cell_eq i _).symm

      _ = ⟨_,x.sig i w⟩ := congrArg (Sigma.mk _) (congrFun (x.sym_read c i) w)
      _ = _ := congrArg (fun p : D.Ticket => (⟨p.slot,p.sig w⟩ : Sigma P.W.Sym)) (eq i)
  · intro s
    exact Fintype.sum_equiv r.a _ _ (fun i =>
      congrArg (fun p : D.Ticket => tap p.sig (s (r.a i))) (eq i))

lemma State.invariant (R : D.Ready) (g : S.State) : S.wallet.q.Invariant where
  mono c v s s' t t' h := by
    by_cases m : S.wallet.Has c.toSlotList
    · obtain ⟨T,x,b,a⟩ := g.draw R m
      rw [b.query x a,b.query x a]
      exact (b.sound.toSafe.watch_valid v ⟨c,s,t⟩ (x := x) a).mono
        (b.sound.toSafe.watch_valid v ⟨c,s',t'⟩ (x := x) a)
        (add_le_add le_rfl (D.test_mono v (Test.pull_mono h _)))
    · rw [noquery m,noquery m]
  reindex {c d} r v s t := by
    by_cases m : S.wallet.Has d.toSlotList
    · obtain ⟨T,y,b,a⟩ := g.draw R m
      obtain ⟨x,e,eq,starts⟩ := reroute r y
      change S.wallet.q.cost v ⟨c,s ∘ r.a,t.pull r.b⟩ = S.wallet.q.cost v ⟨d,s,t⟩
      rw [b.cost v ⟨c, s ∘ r.a, t.pull r.b⟩ x (e ▸ a), b.cost v ⟨d, s, t⟩ y a, watch, watch,e,
        Draw.show_starts,Draw.show_starts]
      simp only [starts,test_pull,Test.pull_pull,eq]
    · rw [noquery, noquery m]
      exact fun i => m (i.of_bag r.bag.symm)

lemma Model.cold_q (g : S.Model T) (x : D.Draw c.toSlotList) (a : x.box ⊆ T.box) (s t) :
    S.wallet.q ⟨c,none,s,t⟩ = T.τ.p (T.block ⟨c,s,t⟩ x) :=
  g.cold ⟨c,s,t⟩ x a

lemma State.core (R : D.Ready) (g : S.State) (c : Ctx P.W.Sym)
    (h : S.wallet.Has c.toSlotList) : S.wallet.q.LocalCore c := by
  obtain ⟨T,x,m,a⟩ := g.draw R h
  have safe := m.sound.toSafe
  constructor
  · intro v
    change S.wallet.q.cost v (.noop c) = 0
    rw [m.cost v (.noop c) x a,watch, Draw.show_noop, ← map_add,T.restore a]
    simpa using safe.good.at_zero (D.mode v)
  · intro v s u r t b d i
    rw [m.cold_q x a r d,m.query x a,m.query x a]
    apply (safe.watch_valid v ⟨c,s,t⟩ (x := x) a).stitch
      (safe.watch_valid v ⟨c,u,b⟩ (x := x) a)
      (safe.block_good ⟨c,r,d⟩ (x := x) a).cold
    exact Test.Stitch.pair
      (by simpa using Test.stitch_widen_dil (P := E.port (D.mode v)) 1 1 (T.base x.box))
      (D.test_stitch v (i.pull (x.read c)))

  · intro k hk s t
    change S.wallet.q ⟨c,none,k • s,t.dil k⟩ = _
    rw [m.cold_q x a, m.cold_q x a, ← (safe.block_good ⟨c,s,t⟩ (x := x) a).scale hk]
    have e : c.reveals (P := Gems.Clock.dry) (k • s) = (c.reveals s).dil k := by simp [Ctx.reveals]
    simp [block, Draw.film, e]

lemma State.noop (R : D.Ready) (g : S.State)
    (v) (A : Block P.W.Sym (P.K.ports v)) (c : Ctx P.W.Sym)
    (h : S.wallet.Has (A.prod (.noop c)).slots) :
    S.wallet.q.cost v (A.prod (.noop c)) = S.wallet.q.cost v A := by
  obtain ⟨T,p,m,a⟩ := g.draw R h
  obtain ⟨x,y,d,rfl⟩ := Draw.unpair (l := A.slots) (m := c.toSlotList) p
  rw [Draw.pair_box, Finset.union_subset_iff] at a
  rw [m.cost v (A.prod (.noop c)) (x.pair y d) (by rw [Draw.pair_box]; exact Finset.union_subset a.1 a.2),
    m.cost v A x a.1,watch,watch,Draw.pair_box,Draw.show_pair,Draw.show_noop,add_comm (x.showAt v A),
    ← add_assoc, ← map_add,T.base_union a.2 d]

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Entropy -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section


namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {α β : Shape P.g}

lemma Model.ent (g : S.Model T) (c : Ctx P.W.Sym) {F : Type} (f : c.Ω → F)
    (x : D.Draw c.toSlotList) (m : x.box ⊆ T.box) :
    S.wallet.q.ent c f = T.τ.H T.foot (f ∘ x.read c) := by
  rw [Db.ent, g.cold_q x m, block, Draw.film_cold, Trace.H, foot_stamp]
  change T.τ.p (T.base x.box + (x.starts 0 + (Test.exact 1 f).pull (x.read c))) = _
  rw [Test.exact_pull,Draw.starts_zero, ← add_assoc,T.restore m]

lemma Model.full (g : S.Model T) (a : Bundle P.W α) (x : D.Draw a.slots)
    (m : x.box ⊆ T.box) :
    S.wallet.q.full a = T.τ.H T.foot (x.beam a) := g.ent a.ctx id x m

lemma Model.proj (g : S.Model T) (a : Bundle P.W (α.prod β)) (x : D.Draw a.slots)
    (m : x.box ⊆ T.box) :
    S.wallet.q.proj a = T.τ.H T.foot (right (x.beam a)) :=
  g.ent a.ctx (fun z r => (z r).2) x m

lemma Model.two (g : S.Model T) (a : Bundle P.W α) (b : Bundle P.W β) {F : Type}
    (f : (α.prod β).Label → F) (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.ent (a.prod b).ctx f =
      T.τ.H T.foot (f ∘ zip (x.beam a) (y.beam b)) := by
  rw [g.ent (a.prod b).ctx f (Draw.duo a b x y d) (by rw [Draw.duo_box]; exact Finset.union_subset mx my)]
  exact congrArg (fun z => T.τ.H T.foot (f ∘ z)) (Draw.duo_beam ..)

lemma Model.diff (g : S.Model T) (a : Bundle P.W α) (b : Bundle P.W α)
    (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.diff a b = T.τ.H T.foot (x.beam a - y.beam b) :=
  g.two a b (fun z r => (z r).1 - (z r).2) x y mx my d

lemma Model.minusK (g : S.Model T) (a : Bundle P.W (α.prod β)) (b : Bundle P.W α)
    (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.minusK a b = T.τ.H T.foot (x.beam a - zip (y.beam b) 0) := by
  rw [Db.minusK,g.two a b _ x y mx my d]
  generalize x.beam a = u, y.beam b = v
  rfl

lemma Model.minusI (g : S.Model T) (a : Bundle P.W β) (b : Bundle P.W (α.prod β))
    (x : D.Draw a.slots) (y : D.Draw b.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box) :
    S.wallet.q.minusI a b = T.τ.H T.foot (x.beam a - right (y.beam b)) :=
  g.two a b (fun z r => (z r).1 - (z r).2.2) x y mx my d

lemma Model.rate (g : S.Model T) (s : P.W.Slot) (x : D.Tag s) (m : x.ticket ∈ T.box) :
    S.wallet.q.rate s = T.τ.H T.foot x.sig :=
  g.ent (.single P.W.Sym s) id (.single x) (by simpa using m)

lemma State.cap (R : D.Ready) (g : S.State) (t : P.Port)
    (h : S.wallet.Has (.single (.key t))) :
    S.wallet.q.rkey t ≤ t.shape.vol := by
  obtain ⟨T,x,i,a⟩ := g.draw R h
  let y : D.Tag (.key t) := x.atSlot ()
  have m : y.ticket ∈ T.box := a (x.mem ())
  rw [Db.rkey,i.rate _ y m]
  apply i.sound.good.H_cap (.le (T.in_foot m))
  simpa [Ticket.sig,Tag.ticket] using! (R.works.capacity _ _ (i.sound.toSafe.type m) 0 1 zero_le_one T.τ).up
    (T.in_foot m)

lemma State.rate (R : D.Ready) (g : S.State) (s : P.W.Slot)
    (h : S.wallet.Has (.single s)) (t : ℝ) (ht : |t| ≤ 1) :
    S.wallet.cold ⟨.single P.W.Sym s, fun _ => t, 0⟩ ≤ t * wrate s + werr s := by
  obtain ⟨T,x,i,a⟩ := g.draw R h
  let y := x.atSlot ()
  have m : y.ticket ∈ T.box := a (x.mem ())
  rw [i.cold ⟨.single P.W.Sym s, fun _ => t, 0⟩ (.single y) (by simpa using m), block, Draw.film_cold, Draw.single_box]
  erw [Draw.starts_const,Draw.single_box,tray_singleton,Test.zero_pull,add_zero]
  exact i.sound.linear _ m t ht

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Diagonal -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma Ready.triangle (R : D.Ready) {α : Shape P.g} (n : α.vol ≤ P.s.H)
    {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed α y)
    {τ : E.Trace} {A G : Exact E.Ω} {z : E.Ω → α.Label} (g : τ.Good G)
    (s : A.stamp 0 = A) (e : G = A + tap z)
    (lx : τ.Live A x) (ly : τ.Live A y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G (x-y) ≤
      (τ.enlarge {f.root}).H (G + tap f.sym) (z - D.machine.T f _ x) +
      (τ.enlarge {f.root}).H (G + tap f.sym) (z - D.machine.T f _ y) +
      τ.p (A + tap z (-1)) + 7 * P.s.fee α.vol := by
  subst G
  refine (R.reverse_diff n hx hy g (lx.up Test.fst_le) (ly.up Test.fst_le) m).trans
    (add_le_add ?_ le_rfl)
  have k {x} (h : D.machine.Typed α x) (l : τ.Live A x) :
      (τ.enlarge {f.root}).Live (A + tap f.sym) (D.machine.T f _ x) :=
    (R.works.known _ _ _ h _).trans (.add (Live.enlarge_left l _ _) (.le Test.snd_le))
  refine (Expedition.triangle (by simp [s]) (add_right_comm ..) (f.add_good g m _)
    (k hx lx) (k hy ly)).trans (add_le_add le_rfl ?_)
  rw [add_right_comm, f.add_p (stamp_good g (by simp)) m, zero_mul, add_zero]

namespace Stage

variable {S : D.Stage}

lemma Sound.diagonal (R : D.Ready) (g : S.Sound)
    (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
    (x y z : D.Tag (.key t)) (mx : x.ticket ∈ S.box)
    (my : y.ticket ∈ S.box) (mz : z.ticket ∈ S.box)
    (nx : x.ticket ≠ z.ticket) (ny : y.ticket ≠ z.ticket) :
    S.τ.H S.foot (@Sub.sub (E.Ω → t.shape.Label) _ x.sig y.sig) ≤
    t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol) := by
  refine (R.triangle (α := t.shape) (v.trans (le_self_pow₀ (Nat.one_le_cast.mpr P.s.M_pos)
      (pow_ne_zero 4 (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 10^6) P.s.large))))) (g.toSafe.type mx) (g.toSafe.type my)
    (z := z.sig) g.good (S.base_stamp _) (S.restore_one mz).symm
    (.le (S.in_base mx (by simpa using nx))) (.le (S.in_base my (by simpa using ny)))
    S.fuel_fresh).trans ?_
  have l : S.τ.p (S.base {z.ticket} + tap z.sig (-1)) ≤ -1 * t.stamp.rate + t.stamp.err :=
    g.linear _ mz _ (by norm_num)
  refine (add_le_add (add_le_add (add_le_add
    (g.absorb h mz mx nx.symm _ S.fuel_fresh)
    (g.absorb h mz my ny.symm _ S.fuel_fresh)) l) le_rfl).trans ?_
  have a : (7 : ℝ) ≤ P.s.l := by
    exact_mod_cast (show 7 ≤ P.s.l from (by decide : 7 ≤ 10^6).trans (P.s.large.trans P.s.J_le))
  have b : 1 ≤ (P.s.l : ℝ) := (by norm_num : (1 : ℝ) ≤ 7).trans a
  have c : (P.s.l : ℝ) ≤ P.s.L := (le_self_pow₀ b (by decide : (32 : ℕ) ≠ 0)).trans P.s.l_le
  have d : P.s.L ≤ P.s.G := (le_self_pow₀ (b.trans c) (by decide : (32 : ℕ) ≠ 0)).trans P.s.L_le
  have fe : 0 ≤ P.s.fee t.shape.vol :=
    (add_nonneg (inv_nonneg.mpr P.s.H_pos.le) (div_nonneg t.shape.vol_nonneg (pow_nonneg (Nat.cast_nonneg _) _)))
  have bound := mul_le_mul_of_nonneg_right (a.trans (c.trans d)) (add_nonneg t.stamp.nn fe)
  linarith only [bound,t.stamp.nn]

lemma State.diag (R : D.Ready) (g : S.State)
    (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
    (has : S.wallet.Has (.ofFamily fun _ : Fin 3 => .key t)) :
    S.wallet.q.diff (.single P.W t) (.single P.W t) ≤
      t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol) := by
  obtain ⟨T,p,i,a⟩ := g.draw R has
  let x (j : Fin 3) : D.Tag (.key t) := p.atSlot j
  have m (j) : (x j).ticket ∈ T.box := a (p.mem j)
  have n (j k) (d : j ≠ k) : (x j).ticket ≠ (x k).ticket :=
    fun e => d (p.inj e)
  have s (j) : (Draw.single (x j)).box ⊆ T.box := by simp [m]
  rw [i.diff (.single P.W t) (.single P.W t) (.single (x 0)) (.single (x 1)) (s 0) (s 1)
    (by simpa using n 0 1 (by decide)), Draw.solo_beam, Draw.solo_beam]
  exact i.sound.diagonal R t h v _ _ _ (m _) (m _) (m 2)
    (n _ _ (by decide)) (n _ _ (by decide))

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Plank -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {T : D.Stage} {α β : Shape P.g} {f : E.Seat D.machine.fuel}

lemma Safe.wire_equiv (R : D.Ready) (g : T.Safe) (m : f.root ∉ T.τ.roots)
    {x y : E.Ω → α.Label} (ty : D.machine.Typed _ x)
    (lx : T.τ.Live T.foot x) (ly : T.τ.Live T.foot y)
    (u : α.Hom β) (ι : Function.Injective u) :
    T.wireAt f x y ≤ T.wireAt f (I := β)
      (fun w r => u (x w r)) (fun w r => u (y w r)) := by
  let U (z : α.Label) : β.Label := fun r => u (z r)
  let Z := y - D.machine.T f α x
  have z : Mist (U ∘ Z) (U ∘ y - D.machine.T f β (U ∘ x)) := by
    have e : U ∘ Z = U ∘ y - U ∘ D.machine.T f α x :=
      funext fun _ => funext fun _ => map_sub u _ _
    rw [e]; exact (Mist.refl _).sub (R.T_map f ty u).symm
  have L := Live.map (burn_live R (f := f) ty ly lx) U
  refine le_trans ?_ (z.H (g.burn m) L
    (burn_live R (R.works.typed_map ty u) (Live.map ly U) (Live.map lx U))).le
  exact (g.burn m).H_mono L (fun _ _ e => funext fun r => ι (congrFun e r))

variable (a : Bundle P.W α) (nh : a.l.All fun t => t.stamp.hero = false)
include nh

lemma Sound.bundle (R : D.Ready) (g : T.Sound) (x y : D.Draw a.slots)
    (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (d : Disjoint x.box y.box)
    (m : f.root ∉ T.τ.roots) :
    T.wireAt f (y.beam a) (x.beam a) ≤ wr a + we a := by
  have ty := y.typed_beam a R g.toSafe my
  have lx := x.live_beam a mx
  have ly := y.live_beam a my
  let U (z : α.Label) : (a.l.bundle P.W).Label := fun r => a.coords (z r)
  refine (g.toSafe.wire_equiv R m ty ly lx a.coords.toLinearMap a.coords.injective).trans
    ((g.toSafe.wire_pi R m (R.works.typed_map ty a.coords.toLinearMap)
      (Live.map ly U) (Live.map lx U)).trans ?_)
  rw [wr,we,SlotList.total,SlotList.total,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e (z : D.Draw a.slots) :
      cell (fun w r => a.coords.toLinearMap (z.beam a w r)) i = z.sig i :=
    funext fun w => funext fun r => z.beam_coord a i w r
  rw [e,show cell (U ∘ x.beam a) i = _ from e x]
  exact g.absorb (nh i) (mx (x.mem i)) (my (y.mem i))
    (fun h => Finset.disjoint_left.mp d (x.mem i) ((show y.atTicket i = x.atTicket i from h.symm) ▸ y.mem i)) f m

lemma Sound.bundle_diag (R : D.Ready) (g : T.Sound) (v : α.vol ≤ P.s.M)
    (x y z : D.Draw a.slots) (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (mz : z.box ⊆ T.box)
    (dx : Disjoint x.box z.box) (dy : Disjoint y.box z.box) :
    T.τ.H T.foot (x.beam a - y.beam a) ≤ wr a + 3 * we a + 7 * P.s.fee α.vol := by
  have j := z.slide_good a g.toSafe mz 0
  refine (j.H_frame g.good
    (Live.map₂ (x.live_beam a mx) (y.live_beam a my) (· - ·))
    (.le (z.reset a mz))).trans ?_
  refine (R.triangle (v.trans (le_self_pow₀ (Nat.one_le_cast.mpr P.s.M_pos)
      (pow_ne_zero 4 (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 10^6) P.s.large)))))
    (x.typed_beam a R g.toSafe mx) (y.typed_beam a R g.toSafe my) j
    (T.base_stamp _) rfl (.le (x.at_side a mx dx)) (.le (y.at_side a my dy)) T.fuel_fresh).trans ?_
  have B (u : D.Draw a.slots) (mu : u.box ⊆ T.box) (d : Disjoint u.box z.box) :
      (T.Fueled T.fuel).H (T.base z.box + tap (z.beam a) + tap T.fuel.sym)
        (z.beam a - D.machine.T T.fuel _ (u.beam a)) ≤ wr a + we a := by
    refine le_trans ?_ (g.bundle a nh R z u mz mu d.symm T.fuel_fresh)
    apply (g.toSafe.burn T.fuel_fresh).H_frame (T.fuel.add_good j T.fuel_fresh _)
    · exact (burn_live R (u.typed_beam a R g.toSafe mu)

        (z.live_beam a mz) (u.live_beam a mu)).up (add_le_add (z.reset a mz) le_rfl)
    · exact .le (add_le_add (Test.both (T.base_le _) (z.at_zero a mz)) le_rfl)
  refine (add_le_add (add_le_add (add_le_add (B _ mx dx) (B _ my dy))
    (z.slide_price a g mz (by norm_num))) le_rfl).trans ?_
  exact le_of_eq (by ring)

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Shadow -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {T : D.Stage} {K I : Shape P.g} (a : Bundle P.W (K.prod I))
  (nh : a.l.All fun t => t.stamp.hero = false)
include nh

lemma Sound.shadow (R : D.Ready) (g : T.Sound) (v : (K.prod I).vol ≤ P.s.M)
    (x y z : D.Draw a.slots) (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box) (mz : z.box ⊆ T.box)
    (dx : Disjoint x.box z.box) (dy : Disjoint y.box z.box)
    (d : Disjoint x.box y.box) :
    T.τ.H T.foot (right (x.beam a) - right (y.beam a)) ≤
      T.τ.H T.foot (right (x.beam a)) + 4 * we a + 7 * P.s.fee (K.prod I).vol := by
  refine (dpi (T.base_stamp _) g.good
    (by rw [foot_stamp]; exact Test.both (T.base_le _) (x.at_zero a mx))
    (by rw [foot_stamp]; exact x.reset a mx)
    (x.light_good a g.toSafe mx _ _).bid (.le (y.at_side a my d.symm))).trans ?_
  refine (add_le_add (g.bundle_diag a nh R v x y z mx my mz dx dy) (x.light_price a g mx)).trans ?_
  exact le_of_eq (by ring)

lemma Sound.image (R : D.Ready) (g : T.Sound)
    (x y : D.Draw a.slots) (mx : x.box ⊆ T.box) (my : y.box ⊆ T.box)
    (d : Disjoint x.box y.box)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ T.τ.roots) :
    T.wireAt f (right (y.beam a)) (right (x.beam a)) ≤
      T.τ.H T.foot (right (x.beam a)) + 2 * we a := by
  have j := g.toSafe.burn m
  have lx := x.live_beam a mx
  have ly := y.live_beam a my
  have ty := y.typed_beam a R g.toSafe my
  refine le_trans ((Mist.sub (Mist.refl _) (R.T_right f ty)).H j
    (burn_live R (typed_right R ty) (live_right lx) (live_right ly))
    (live_right (burn_live R ty lx ly))).le ?_
  have k := x.light_good a g.toSafe mx (-1) 0
  have b := (f.add_good k m 0).bid
  rw [f.add_p k m,zero_mul,add_zero] at b
  rw [add_right_comm _ (tap (right _)) (tap f.sym), add_right_comm _ (tap _ (-1)) (tap f.sym)] at b
  refine (dpi (by simp) j (by
    rw [burner_stamp,add_right_comm]
    exact add_le_add (Test.both (T.base_le _) (x.at_zero a mx)) le_rfl) (by
    rw [burner_stamp,add_right_comm]
    exact add_le_add (x.reset a mx) le_rfl) b
    ((R.works.known _ _ _ ty _).up (add_le_add (y.at_side a my d.symm) le_rfl))).trans ?_

  refine (add_le_add (g.bundle a nh R x y mx my d m) (x.light_price a g mx)).trans ?_
  exact le_of_eq (by ring)

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Slice -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Draw

variable {I J : Type} [Fintype I] [Fintype J] {l : P.Lot} (x : D.Draw (.pi fun _ : I => l))

def boxes (s : Finset I) : D.Box := s.biUnion fun i => (x.nth i).box

lemma all_boxes : x.boxes Finset.univ = x.box := by
  ext
  simp only [boxes, Finset.mem_biUnion, mem_iff, Finset.mem_univ, true_and]
  symm; exact Sigma.exists

lemma tray_boxes (s : Finset I) :
    tray (x.boxes s) = ∑ i ∈ s, tray (x.nth i).box :=
  Finset.sum_biUnion (fun _ _ _ _ n => x.nth_dis n)

lemma boxes_sub (s : Finset I) : x.boxes s ⊆ x.box :=
  Finset.biUnion_subset.mpr fun _ _ => x.nth_sub _

lemma boxes_dis {s : Finset I} {i} (n : i ∉ s) : Disjoint (x.boxes s) (x.nth i).box :=
  Finset.disjoint_left.mpr fun _ m => by
    obtain ⟨j,h,k⟩ := Finset.mem_biUnion.mp m
    exact Finset.disjoint_left.mp (x.nth_dis (by rintro rfl; contradiction)) k

lemma boxes_insert [DecidableEq I] (s : Finset I) (i) :
    x.boxes (insert i s) = (x.nth i).box ∪ x.boxes s := by simp [boxes]

def slice (f : J ↪ I) : D.Draw (.pi fun _ : J => l) :=
  x.pick (fun p => ⟨f p.1,p.2⟩)
    (by
      rintro ⟨i,a⟩ ⟨j,b⟩ h
      obtain ⟨u,v⟩ := Sigma.mk.inj h
      cases f.injective u; cases eq_of_heq v; rfl)
    (fun _ => rfl)

lemma slice_nth (f : J ↪ I) (j) : (x.slice f).nth j = x.nth (f j) := rfl

lemma slice_box (f : J ↪ I) :
    (x.slice f).box = x.boxes (Finset.univ.map f) := by
  rw [← all_boxes]
  ext; simp [boxes,slice_nth]

lemma perm_box (f : Equiv.Perm I) :
    (x.slice f.toEmbedding).box = x.box := by
  simp [slice_box,all_boxes]

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Patch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma retain_right {X Y A : Exact E.Ω}
    (l : A.stamp 0 ≤ X) (r : A ≤ Y) : X.Stitch Y A :=
  (show (A.stamp 0).Stitch A A by simpa using Test.stitch_dil A 0 1).up l r

lemma Stage.pair_patch {T : D.Stage} {a b : D.Box} (ma : a ⊆ T.box) (mb : b ⊆ T.box)
    (d : Disjoint a b) {X Y : Exact E.Ω} {x y : ℝ}
    (l : T.τ.Bid none (T.base a + X) x) (r : T.τ.Bid none (T.base b + Y) y)
    (h : X.stamp 0 ≤ tray a) (j : Y.stamp 0 ≤ tray b) :
    T.τ.Bid none (T.base (a ∪ b) + (X + Y)) (x+y) := by
  rw [← T.base_union mb d] at l
  rw [← T.base_union ma d.symm, Finset.union_comm] at r
  exact l.stitch r (.add (.retain_plain (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (by rw [T.base_stamp]; solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]))
    (.add (.retain_plain (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]) (h.trans (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]))) (retain_right (j.trans (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft])) (by solve_by_elim (maxDepth := 10) only [le_refl, Test.subright, Test.subleft]))))

namespace Draw

lemma pull_stamp {F : Type} (X : Exact F) (f : E.Ω → F) :
    (X.pull f).stamp 0 ≤ tap f := by
  induction X using Test.plain_induction with
  | zero => exact Test.nonneg
  | exact =>
    rw [Test.exact_pull, Test.exact_stamp]
    exact Test.exact_le.mpr fun _ _ a => (by simp only [Function.comp_apply]; exact congrArg _ (a.eq le_rfl))
  | add _ _ i j => rw [Test.add_pull,Test.add_stamp]; exact Test.both i j

lemma film_stamp_le (A : Cold P) (x : D.Draw A.slots) : (x.film A).stamp 0 ≤ tray x.box := by
  refine (pull_stamp _ _).trans (Test.exact_le.mpr fun _ _ a => ?_)
  unfold read
  exact congrArg A.c.symbols.symm (funext fun i => a.eq (in_tray (x.mem i) _))

variable {S T : D.Stage} {I : Type} [Fintype I] (A : Cold P)
    (x : D.Draw (.pi fun _ : I => A.slots))

def batch (s : Finset I) := ∑ i ∈ s, (x.nth i).film A
def panel (T : D.Stage) (s : Finset I) := T.base (x.boxes s) + x.batch A s

lemma in_batch {s : Finset I} {i} (m : i ∈ s) :
    (x.nth i).film A ≤ x.batch A s := by unfold batch; apply Test.le_sum m

lemma batch_stamp (s : Finset I) : (x.batch A s).stamp 0 ≤ tray (x.boxes s) := by
  rw [batch,Test.sum_stamp,tray_boxes]
  exact Finset.sum_le_sum fun _ _ => film_stamp_le ..

lemma panel_stamp (mx : x.box ⊆ T.box) (s : Finset I) :
    (x.panel A T s).stamp 0 ≤ T.foot := by
  rw [panel,Test.add_stamp,T.base_stamp,← T.restore ((x.boxes_sub s).trans mx)]
  exact add_le_add le_rfl (x.batch_stamp A s)

lemma panel_model (g : S.Model T) (mx : x.box ⊆ T.box)
    (s : Finset I) (m : ℕ) (n : s.card = m) :
    T.τ.Good (x.panel A T s) ∧ T.τ.p (x.panel A T s) = S.wallet.cold (A.copies m) := by
  let u : Fin m ≃ s := (Fintype.equivFinOfCardEq (by simpa using n)).symm
  let f : Fin m ↪ I := u.toEmbedding.trans (Function.Embedding.subtype _)
  have e : s = Finset.univ.map f := by
    ext i
    rw [Finset.mem_map]
    refine ⟨fun h => ⟨u.symm ⟨i,h⟩,Finset.mem_univ _,?_⟩,?_⟩
    · exact congrArg Subtype.val (u.apply_symm_apply _)
    · rintro ⟨j,_,rfl⟩; exact (u j).property
  have eq : x.panel A T s = T.block (A.copies m) (x.slice f) := by
    rw [panel,batch,e,Finset.sum_map,← slice_box, Stage.block]
    exact congrArg (_ + ·) (film_pi (fun _ => A) (x.slice f)).symm
  have sub : (x.slice f).box ⊆ T.box := by rw [slice_box]; exact (x.boxes_sub _).trans mx
  rw [eq]
  exact ⟨g.sound.toSafe.block_good _ sub,(g.cold _ _ sub).symm⟩

lemma panel_insert [DecidableEq I] (g : S.Model T) (mx : x.box ⊆ T.box)
    {s : Finset I} {i} (n : i ∉ s) :
    T.τ.p (x.panel A T (insert i s)) ≤ S.wallet.cold A + T.τ.p (x.panel A T s) := by
  have u := (x.nth_sub i).trans mx
  have b := (g.sound.toSafe.block_good A u).bid
  rw [← g.cold _ _ u] at b
  refine Bid.cold ?_ (x.panel_model A g mx _ _ rfl).1
  rw [panel,batch,Finset.sum_insert n,boxes_insert]
  exact Stage.pair_patch u ((x.boxes_sub s).trans mx) (x.boxes_dis n).symm b
    (x.panel_model A g mx s _ rfl).1.bid (film_stamp_le ..) (x.batch_stamp A s)

/-- Cost to retain all but one panel slot. -/
lemma panel_erase [DecidableEq I] (g : S.Model T) (mx : x.box ⊆ T.box)
    {n : ℕ} (hn : 2 ≤ n) (card : Fintype.card I = n) (i : I) :
    T.τ.p (x.panel A T (Finset.univ.erase i)) ≤
      S.wallet.cold (A.copies n) - S.wallet.cold A + S.wallet.loss A n := by
  let s := Finset.univ.erase i
  have k : s.card = n - 1 := by simp [s,card]
  obtain ⟨j,m⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have p : (s.erase j).card = n - 2 := by simp [m,k]; omega

  have h := x.panel_insert A g mx (Finset.notMem_erase j s)
  rw [Finset.insert_erase m,(x.panel_model A g mx _ _ p).2] at h
  refine h.trans ?_
  rw [loss]
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  exact le_of_eq (by ring)

lemma bid_erase [DecidableEq I] (g : S.Model T) (mx : x.box ⊆ T.box)
    (i : I) {X : Exact E.Ω} {q : ℝ} (b : T.τ.Bid none (T.base (x.nth i).box + X) q)
    (j : X.stamp 0 ≤ tray (x.nth i).box) :
    T.τ.Bid none (T.base x.box + (x.batch A (Finset.univ.erase i) + X))
      (T.τ.p (x.panel A T (Finset.univ.erase i)) + q) := by
  have h := Stage.pair_patch ((x.boxes_sub _).trans mx) ((x.nth_sub i).trans mx)
    (x.boxes_dis (Finset.notMem_erase i Finset.univ))
    (x.panel_model A g mx _ _ rfl).1.bid b (x.batch_stamp A _) j
  rwa [Finset.union_comm,← boxes_insert,Finset.insert_erase (Finset.mem_univ i),all_boxes] at h

end Draw
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Fresh -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {l : SlotList P.C.Slot}

def importTag (z : D.Fresh l) : D.Draw (l.map P.supply.slot) where
  atSlot i := D.buy (l.slot i) (z.seat i)
  inj := fun _ _ e => z.inj (congrArg Ticket.loc e)

lemma import_sites (z : D.Fresh l) : sites (importTag z).box = z.roots := by
  ext r
  rw [sites,Draw.box,Finset.image_image,z.mem_iff,Finset.mem_image]
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,Finset.mem_univ _,e⟩⟩

lemma import_supply (z : D.Fresh l) {r} (d : Disjoint r z.roots) :
    Supply r (importTag z).box where
  dis := by rwa [import_sites]
  fresh _ m := by obtain ⟨_,rfl⟩ := (importTag z).mem_iff.mp m; exact ⟨_,_,rfl⟩
  inj := by
    intro p mp q mq e
    obtain ⟨i,rfl⟩ := (importTag z).mem_iff.mp mp
    obtain ⟨j,rfl⟩ := (importTag z).mem_iff.mp mq
    exact congrArg _ (z.inj (show z.root i = z.root j from e))

lemma import_label (c : Ctx P.C.Sym) (z : D.Fresh c.toSlotList) :
    (importTag z).read (P.supply.ctx c) = D.label c z := by
  apply Draw.read_eq
  intro i
  funext w
  have e : c.sym i (D.label c z w) = D.issue _ (z.seat i) w := by simp [label,Ctx.sym]
  exact congrArg (P.supply.alphabet (c.slot i)) e

namespace Stage

lemma Safe.import_H (R : D.Ready) {S : D.Stage} (g : S.Safe) (z : D.Fresh l)
    (d : Disjoint S.τ.roots z.roots) {F : Type} {f : E.Ω → F}
    (live : (S.plus (importTag z).box).τ.Live (S.plus (importTag z).box).foot f) :
    (S.plus (importTag z).box).τ.H (S.plus (importTag z).box).foot f =
      (S.τ.enlarge z.roots).H (S.foot + tap z.sym) f := by
  have h := import_supply z d
  have G := (g.plus R h).good
  rw [τ_plus, import_sites, foot_shift _ (g.dis h)] at live G ⊢
  have U := g.good.enlarge (z.good 0) d
  have j : tap z.sym ≤ tray (importTag z).box :=
    (z.from_roots 0).trans (by simpa only [import_sites] using h.raw R 0)
  have k : (S.τ.enlarge z.roots).Knows (S.foot + tray (importTag z).box) (S.foot + tap z.sym) :=
    .add (.le Test.fst_le)
      ((h.knows R _).up (add_le_add S.y_foot (by rw [import_sites]; exact z.to_roots 0)))

  exact (U.H_frame G live k).antisymm (G.H_frame U (live.trans k) (.le (add_le_add le_rfl j)))

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Redeem -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S : D.Stage}

lemma draw_owned {l : P.Lot} (h : Enough S.box l) (k : l.All owned) :
    ∃ x : D.Draw l, x.box ⊆ S.box := by
  apply inject_draw
  intro s
  by_cases o : owned s
  · exact enough_iff.mp h s o
  · rw [wanted_zero (l := l) (s := s) (fun i e => o (e ▸ k i))]
    exact Nat.zero_le _

lemma State.with_noise (R : D.Ready) (g : S.State)
    (c : Ctx P.W.Sym) (x : D.Draw c.toSlotList) (m : x.box ⊆ S.box)
    (b : Ctx P.C.Sym) (z : D.Fresh b.toSlotList) (d : Disjoint S.τ.roots z.roots)
    {F : Type} (f : c.Ω × b.Ω → F) :
    S.wallet.q.ent (c.prod (P.supply.ctx b)) f =
      (S.τ.enlarge z.roots).H (S.foot + tap z.sym) (fun w => f (x.read c w, D.label b z w)) := by
  have h := import_supply z d
  have G := (g.model R).more (S.opens h)
  let sep := (g.toSafe.dis h).mono_left m
  let y : D.Draw (c.prod (P.supply.ctx b)).toSlotList := x.pair (importTag z) sep
  have a : y.box ⊆ (S.plus (importTag z).box).box :=
    (x.pair_box _ sep).le.trans (Finset.union_subset_union m le_rfl)
  rw [G.ent _ f y a, g.toSafe.import_H R z d (Live.map (y.live (c.prod (P.supply.ctx b)) a) f)]
  unfold y
  rw [Draw.read_pair, import_label]
  rfl

open scoped BigOperators

lemma State.cash (R : D.Ready) (g : S.State)
    (b : P.Bill) (length : (b.coupons.size : ℝ) ≤ P.s.H)
    (held : b.target.l.All fun k => ¬ k.Native) (has : S.wallet.Has b.target.slots) :
    P.s.L * S.wallet.q.full b.target -
    2 * P.s.L * b.ticket.ask P.supply S.wallet.q b.target - b.ticket.S - b.fee ≤
      S.wallet.spent := by
  obtain ⟨x,m⟩ := draw_owned (S := S) ((S.wallet_has _).mp has) (fun i => held i)
  obtain ⟨z,d⟩ := Batch.exists_fresh (fun i => D.raw (b.ticket.noise.slots.slot i)) S.τ.roots
  have q := R.cash _ b.accept length S.τ g.earned g.y _ g.good _
    (x.typed_beam b.target R g.toSafe m) (x.live_beam b.target m) z d
  have e : b.ticket.ask P.supply S.wallet.q b.target =
      𝔼 t, (S.τ.enlarge z.roots).H (S.foot + tap z.sym)
        (fun w r => b.ticket.test t (x.beam b.target w r, D.label b.ticket.noise.ctx z w r)) :=
    Finset.expect_congr rfl fun t _ =>
      g.with_noise R b.target.ctx x m b.ticket.noise.ctx z d
        (fun u r => b.ticket.test t (u.1 r,u.2 r))
  rw [e, (g.model R).full b.target x m]
  exact q

lemma State.spent (R : D.Ready) (g : S.State) : 0 ≤ S.wallet.spent := by
  let l := SlotList.nil (Coupon P.C P.roll)
  let c := Coupon.pi l.slot
  have len : (l.size : ℝ) ≤ P.s.H := by simpa [l,SlotList.size_nil] using P.s.H_pos.le
  let X (i : l.I) : E.Ω → (l.slot i).src.Label := 0
  let x : E.Ω → c.src.Label := fun w r i => X i w r
  have const (w v) : x w = x v := rfl
  have live : S.τ.Live S.foot x := .le (Test.exact_le.mpr (fun w v _ => const w v))
  obtain ⟨z,d⟩ := Batch.exists_fresh (fun i => D.raw (c.noise.slots.slot i)) S.τ.roots
  have q := R.cash l SlotList.all_nil len S.τ g.earned g.y _ g.good x
    (R.works.typed_pi (x := X) (fun i => Empty.elim i)) live z d
  have zero (t) :
      (S.τ.enlarge z.roots).H (S.foot + tap z.sym)
        (fun w r => c.test t (x w r,D.label c.noise.ctx z w r)) = 0 :=
    (g.good.enlarge (z.good 0) d).H_zero (fun _ _ => funext fun _ => funext fun i => Empty.elim i)
  have score : c.S = 0 := by
    change ∑ i, (l.slot i).S = 0
    exact Finset.sum_eq_zero (fun i => Empty.elim i)

  change P.s.L * S.τ.H S.foot x -
      2 * P.s.L * (𝔼 t, (S.τ.enlarge z.roots).H (S.foot + tap z.sym)
        (fun w r => c.test t (x w r,D.label c.noise.ctx z w r))) -
      c.S - (SlotList.nil _).total _ ≤ S.wallet.spent at q
  simpa only [zero,g.good.H_zero const,score,SlotList.total_nil,Finset.expect_const_zero,
    mul_zero,sub_zero] using q

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Mask -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section


namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable (u : P.Mask) (c : Ctx P.C.tokens.Sym)

abbrev Play (D : Expedition E P) (u : P.Mask) (c : Ctx P.C.tokens.Sym) :=
  D.Draw (u.play.ctx c).toSlotList

def Acts (x : D.Play u c) (f : E.Ω → c.Ω) :=
  x.read (u.play.ctx c) = f

variable {u c}

lemma acts_iff (x : D.Play u c) (f : E.Ω → c.Ω) :
    Acts u c x f ↔ ∀ i, u.play.alphabet (c.slot i) ∘ (c.sym i ∘ f) = x.sig i :=
  ⟨fun h i => h ▸ x.sym_read (u.play.ctx c) i,x.read_eq (u.play.ctx c) f⟩

private lemma mask_typed (s : P.C.tokens.Slot) (f : E.Ω → P.C.tokens.Sym s)
    (x : D.Tag (u.play.slot s)) (h : typed x) (e : u.play.alphabet s ∘ f = x.sig) :
    D.type s f := by
  cases s with
  | aux _ => trivial
  | key t => change f = x.sig at e; rw [e]; exact h

lemma Acts.typed {x : D.Play u c} {f} (h : Acts u c x f) {S : D.Stage}
    (g : S.Safe) (a : x.box ⊆ S.box) (i) :
    D.type _ (c.sym i ∘ f) :=
  mask_typed _ _ (x.atSlot i) (g.typed _ (a (x.mem i))) ((acts_iff _ _).mp h i)

lemma mask_same (u : P.Mask) {Q : Flow.Ports} {Ω : Type} (s : P.C.tokens.Slot)
    (f : Ω → P.C.tokens.Sym s) (d : ℝ) :
    Test.exact (P := Q) d (u.play.alphabet s ∘ f) = Test.exact d f := by
  cases s <;> rfl

lemma Acts.film {x : D.Play u c} {f} (h : Acts u c x f)
    {Q : Flow.Ports} (s) (t : Test Q c.Ω) :
    x.film ⟨u.play.ctx c,s,t⟩ = (c.reveals s + t).pull f := by
  have e : (u.play.ctx c).reveals (P := Q) s = c.reveals s :=
    Finset.sum_congr rfl (fun i _ => mask_same u _ (c.sym i) _)
  unfold Acts at h
  change ((u.play.ctx c).reveals s + t).pull (x.read (u.play.ctx c)) = _
  rw [h,e]

lemma Acts.prod {d : Ctx P.C.tokens.Sym} {x : D.Play u c} {y : D.Play u d} {f j}
    (h : Acts u c x f) (k : Acts u d y j) (dc : Disjoint x.box y.box) :
    ∃ z : D.Play u (c.prod d), z.box = x.box ∪ y.box ∧
      Acts u (c.prod d) z (fun w => (f w,j w)) := by
  let z : D.Play u (c.prod d) :=
    ⟨Sum.rec x.atSlot y.atSlot, by
      intro i j h
      rcases i with i | i <;> rcases j with j | j
      · exact congrArg Sum.inl (x.inj h)
      · exact (((Draw.dis_iff x y).mp dc) i j h).elim
      · exact (((Draw.dis_iff x y).mp dc) j i h.symm).elim
      · exact congrArg Sum.inr (y.inj h)⟩
  refine ⟨z,?_,(acts_iff _ _).mpr ?_⟩
  · ext; rw [Draw.mem_iff,Finset.mem_union,Draw.mem_iff,Draw.mem_iff]; exact Sum.exists

  · rintro (i|i)
    · exact (acts_iff _ _).mp h i
    · exact (acts_iff _ _).mp k i

private lemma mask_import (u : P.Mask) (s : P.C.Slot) (z : E.Seat (D.raw s)) :
    (⟨u.play.alphabet (P.C.offer.slot s) ∘ (P.C.offer.alphabet s ∘ D.issue s z),z.root,0⟩ :
      D.Tag (u.play.slot (P.C.offer.slot s))).ticket =
      (D.buy s z).ticket := by
  cases s with
  | aux _ => rfl
  | key k =>
    change Ticket.mk (.key ⟨P.C.shape k,u.tag (.seed k)⟩)
      ⟨D.issue _ z,z.root,0⟩ = _
    rw [u.seed]; rfl

lemma acts_import (u : P.Mask) (b : Ctx P.C.Sym) (z : D.Fresh b.toSlotList) :
    ∃ x : D.Play u (P.C.offer.ctx b), x.box = (importTag z).box ∧
      Acts u (P.C.offer.ctx b) x (D.label b z) := by
  let q := P.C.offer.ctx b
  let f := D.label b z
  let ts (i) : D.Tag (u.play.slot (q.slot i)) :=
    ⟨u.play.alphabet (q.slot i) ∘ (q.sym i ∘ f), z.root i, 0⟩
  have e (i) : (ts i).ticket = (importTag z).atTicket i := by
    have h : q.sym i ∘ f = P.C.offer.alphabet (b.slot i) ∘ D.issue _ (z.seat i) := by
      funext w
      have r : b.sym i (f w) = D.issue _ (z.seat i) w := by simp [f,label,Ctx.sym]
      exact congrArg (P.C.offer.alphabet (b.slot i)) r

    unfold ts
    rw [h]
    exact mask_import u _ _
  let x : D.Play u q := ⟨ts, fun _ _ h => z.inj (congrArg Ticket.loc h)⟩
  exact ⟨x,Finset.image_congr (fun i _ => e i), (acts_iff _ _).mpr (fun _ => rfl)⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Honor -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {m : P.Menu} {u : P.Mask} {ws : Warm P} {p : P.Table}

structure AGREEMENT (S : D.Stage) (m : P.Menu) (u : P.Mask) (ws : Warm P) (p : P.Table)
    : Prop extends S.Model S where
  ink : S.ink ≤ P.s.H
  has : ∀ v l, m.fits l → S.wallet.Has ((back ws v).slots.prod (l.map u.play.slot))
  agrees : ∀ v (A : Block _ _), m.fits A.slots → p.cost v A = S.wallet.quotes ws u v A

lemma AGREEMENT.reads (h : AGREEMENT S m u ws p)
    (g : S.Model T) (v) (a : D.Draw (back ws v).slots) (ma : a.box ⊆ T.box)
    (c : Ctx P.C.tokens.Sym) (fits : m.fits c.toSlotList)
    (x : D.Play u c) (mx : x.box ⊆ T.box)
    (d : Disjoint a.box x.box)
    (r : D.Box) (er : T.box \ (a.box ∪ x.box) = r)
    (f) (act : Acts u c x f) :
    D.Reads T.τ p v
      (widen (tray r) + a.showAt v (back ws v))
      (S.wallet.q.cost v (back ws v)) c f := by
  intro s t
  let A : Block _ (P.K.ports v) := ⟨c,s,t⟩
  let B := (back ws v).prod (A.map u.play)
  have sub : (a.pair x d).box ⊆ T.box := by rw [Draw.pair_box]; exact Finset.union_subset ma mx

  have one : x.showAt v (A.map u.play) = (D.test v (c.reveals s + t)).pull f := by
    rw [← test_pull]
    exact congrArg _ (act.film s t)
  have eq : T.watch v B (a.pair x d) =
      widen (tap D.y.sym) + (widen (tray r) + a.showAt v (back ws v)) +
      (D.test v (c.reveals s + t)).pull f := by
    unfold B
    rw [watch,base,Draw.pair_box,er,map_add, Draw.show_pair, one]
    abel
  dsimp only
  rw [← eq]
  exact ⟨g.sound.toSafe.watch_valid v B sub,
    (h.agrees v A fits).trans
      (congrArg (· - S.wallet.q.cost v _) (g.cost v B (a.pair x d) sub))⟩

lemma AGREEMENT.start (h : AGREEMENT S m u ws p) (v) :
    ∃ (T : D.Stage) (a : D.Draw (back ws v).slots),
      S.Model T ∧ a.box ⊆ T.box ∧ (v = none → T = S) := by
  cases v with
  | none => exact ⟨S,Draw.nil _,h.toModel,by
      rw [Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))]; exact Finset.empty_subset _,fun _ => rfl⟩
  | some v =>
    have fits : m.fits (.nil _) :=
      ⟨by rw [SlotList.size_nil]; exact Nat.zero_le _,SlotList.all_nil⟩
    obtain ⟨T,a,g,ma⟩ := h.state.draw h.ready (h.has (some v) _ fits).left
    exact ⟨T,a,g,ma,nofun⟩

private lemma rest_put {a b c : D.Box} (d : Disjoint c b) :
    (c ∪ b) \ (a ∪ b) = c \ a := by
  ext; simp; grind [Finset.disjoint_left.mp d]

lemma AGREEMENT.quote (h : AGREEMENT S m u ws p) : D.Quote m p where
  fresh v := by
    obtain ⟨T,a,g,ma,e⟩ := h.start v
    let side := widen (tray (T.box \ a.box)) + a.showAt v (back ws v)
    have watch : T.watch v (back ws v) a = widen (tap D.y.sym) + side := by
      rw [Stage.watch,base,map_add,add_assoc]
    refine ⟨T.τ,side,g.sound.y,watch ▸ g.sound.toSafe.watch_valid v _ ma,?_,?_⟩
    · rintro rfl
      have empty : a.box = ∅ := Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))
      refine ⟨tray T.box,?_,tray_stamp ..,g.sound.good,g.sound.leak.trans ?_⟩
      · have showZero : a.showAt none (back ws none) = 0 := by
          erw [Draw.show_noop]
          simp [empty]
        simp [side, empty, showZero]
      · apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right (e rfl ▸ h.ink) h.ready.leak_nn
    · intro c fits z d
      obtain ⟨x,boxEq,act⟩ := acts_import u c z
      have s : Supply T.τ.roots x.box := boxEq ▸ import_supply z d
      have Dsj := g.sound.toSafe.dis s

      have o := T.opens s
      have tr : (T.plus x.box).τ = T.τ.enlarge z.roots := by rw [τ_plus,boxEq,import_sites]
      rw [← watch, ← g.cost _ _ _ ma, ← tr]
      exact h.reads (g.more o) v a (ma.trans o.sub) _ fits x Finset.subset_union_right
        (Dsj.mono_left ma) _ (rest_put Dsj) _ act
  realization v c fits := by
    let A := back ws v
    obtain ⟨T,draw,g,m⟩ := h.state.draw h.ready (h.has v _ fits)
    obtain ⟨a,x,d,rfl⟩ := Draw.unpair (l := A.slots) (m := (u.play.ctx c).toSlotList) draw
    rw [Draw.pair_box, Finset.union_subset_iff] at m
    let f := x.read (u.play.ctx c)
    have act : Acts u c x f := rfl
    let r := T.box \ (a.box ∪ x.box)
    refine ⟨T.τ, widen (tray r) + a.showAt v A, _, f,
      g.sound.y, act.typed g.sound.toSafe m.2, h.reads g v a m.1 _ fits x m.2 d r rfl f act, ?_⟩
    intro b fits z mz
    obtain ⟨y,boxEq,j⟩ := acts_import u b z
    have s : Supply T.τ.roots y.box := boxEq ▸ import_supply z mz
    have Dsj := g.sound.toSafe.dis s
    obtain ⟨w,wb,wa⟩ := j.prod act (Dsj.symm.mono_right m.2)

    have o := T.opens s
    have tr : (T.plus y.box).τ = T.τ.enlarge z.roots := by rw [τ_plus,boxEq,import_sites]
    rw [← tr]
    refine h.reads (g.more o) v a (m.1.trans o.sub) _ fits w ?_ ?_ r ?_ _ wa
    · rw [wb]
      exact Finset.union_subset Finset.subset_union_right (m.2.trans o.sub)
    · rw [wb]
      exact Finset.disjoint_union_right.mpr ⟨Dsj.mono_left m.1,d⟩
    · rw [wb, Finset.union_comm y.box, ← Finset.union_assoc]
      exact rest_put Dsj

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Stationary -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

theorem Stage.State.sound {S : D.Stage} (R : D.Ready) (g : S.State) :
    S.wallet.Sound D.extra where
  spent := g.spent R
  ink := g.ink
  invariant := g.invariant R
  core := g.core R
  noop := g.noop R
  rate := g.rate R
  cap := g.cap R
  diag := g.diag R
  wire_nil := g.wire_nil R
  wire_pi := g.wire_pi R
  cash b len _ := g.cash R b len
  honors _ _ _ _ ink _ has agrees :=
    Stage.AGREEMENT.quote ⟨g.model R,ink,has,agrees⟩

def empty (D : Expedition E P) : D.Stage :=
  ⟨start {D.y}, ∅, 0⟩

theorem empty_state : (empty D).State where
  y := by simp [empty]
  good := by simpa [Stage.foot, empty] using good_single D.y 0
  typed := by simp [empty]
  sites := by simp [empty]
  symm := by simp [Stage.Symmetric, empty]
  linear := by simp [empty]
  absorb := by simp [empty]
  ink := le_refl 0
  earned := by simp [empty]
  leak := by simpa [empty] using (price_single D.y (-1) none).le
  stored := by simp [Stage.Stored,empty]

/-- Wallet bank state predicate. -/
def GoodWallet (D : Expedition E P) (w : P.Wallet) : Prop :=
  ∃ S : D.Stage, S.State ∧ w = S.wallet

lemma Stage.State.wallet_good {S : D.Stage} (g : S.State) :
    D.GoodWallet S.wallet := ⟨S,g,rfl⟩

lemma Ready.start (R : D.Ready) :
    ∃ w, D.GoodWallet w ∧ w.ink = 0 ∧ w.spent = 0 := by
  refine ⟨D.empty.wallet, empty_state.wallet_good, rfl, ?_⟩
  change D.spent (Trace.start {D.y}) = 0
  simp [spent, R.y_ht]

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end
