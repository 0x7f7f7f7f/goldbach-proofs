import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase23
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase22
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase19
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase20
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_LEX_Relabel -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Equivariance of prices and transactions. -/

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

namespace Perm
variable (π ρ : E.Perm)

/-- Send a root set forward. -/
def push (s : Finset E.Root) : Finset E.Root := s.map π.root.toEmbedding

@[simp] lemma coe_push (s) : (π.push s : Set E.Root) = π.root '' s :=
  Finset.coe_map ..

@[simp] lemma mem_push {s r} : π.root r ∈ π.push s ↔ r ∈ s :=
  Finset.mem_map' π.root.toEmbedding

@[simp] lemma push_one (s) : (1 : E.Perm).push s = s := by
  ext r; simpa using (1 : E.Perm).mem_push (s := s) (r := r)

lemma push_mul (s) : (π * ρ).push s = π.push (ρ.push s) := by
  ext r; obtain ⟨r,rfl⟩ := (π * ρ).root.surjective r
  rw [mem_push,root_mul,mem_push,mem_push]

@[simp] lemma inv_push (s) : π⁻¹.push (π.push s) = s := by rw [← push_mul]; simp
@[simp] lemma push_inv (s) : π.push (π⁻¹.push s) = s := by rw [← push_mul]; simp

lemma push_congr {s : Finset E.Root} (h : Set.EqOn π.root ρ.root s) :
    π.push s = ρ.push s := by
  rw [← Finset.coe_inj, coe_push, coe_push, Set.EqOn.image_eq h]

lemma push_fixed {s : Finset E.Root} (h : Set.EqOn π.root id s) : π.push s = s :=
  (π.push_congr 1 h).trans (push_one _)

@[simp] lemma push_empty : π.push ∅ = ∅ := by simp [push]
@[simp] lemma push_singleton (r) : π.push {r} = {π.root r} := by simp [push]
@[simp] lemma push_union [DecidableEq E.Root] (s t) :
    π.push (s ∪ t) = π.push s ∪ π.push t := Finset.map_union ..

lemma rootsTest_pull (s : Finset E.Root) (d) :
    (rootsTest s d).pull π.act = rootsTest (π.push s) d := by
  simp [rootsTest,push]

lemma chart_q (c : E.Chart) (v u) (T : Test (E.port v) E.Ω) :
    (π.chart c).q v u (T.pull π.act) = c.q v u T := by
  rw [Chart.q,Test.pull_dil,Q_chart]; rfl

lemma chart_lead (c : E.Chart) (w z) :
    (c.lead w z).pull π.act = (π.chart c).lead w z := by
  rw [Chart.lead,Test.sum_pull,Chart.lead,chart,Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  rintro (r|a) -
  · rfl
  · rw [Spot.lead,Test.exact_pull,res]; rfl

lemma chart_tax (c : E.Chart) (w z) : (π.chart c).tax w z = c.tax w z := by
  rw [Chart.tax,chart,Finset.sum_map]
  exact Finset.sum_congr rfl (by rintro (r|a) - <;> rfl)

lemma chart_inc (c : E.Chart) (v w z) (T : Test (E.port v) E.Ω) :
    (π.chart c).inc v w z (T.pull π.act) = c.inc v w z T := by
  rw [Chart.inc,← chart_lead,← Test.widen_pull,← Test.add_pull,chart_q,chart_tax]; rfl

def row (r : E.Row) : E.Row := ⟨r.taps.pull π.act,r.fee⟩

lemma tapsAt_pull (l : List E.Row) (κ) :
    (tapsAt l κ).pull π.act = tapsAt (l.map π.row) κ := by
  induction l generalizing κ with
  | nil => rfl
  | cons r l ih =>
    rw [tapsAt,Test.add_pull,ih,← Test.pull_dil]; rfl

lemma fees_map (l : List E.Row) (κ) : feesAt (l.map π.row) κ = feesAt l κ := by
  induction l generalizing κ with
  | nil => rfl
  | cons r l ih => rw [List.map_cons,feesAt,ih]; rfl

lemma pull_surj {P} : Function.Surjective (fun X : Test P E.Ω => X.pull π.act) :=
  fun X => ⟨X.pull π⁻¹.act, by simp⟩

end Perm

namespace Trace
variable (τ : E.Trace) (π ρ : E.Perm)

def perm : E.Trace := ⟨π.push τ.roots,τ.rows.map π.row,τ.earned⟩

@[simp] lemma roots_perm : (τ.perm π).roots = π.push τ.roots := rfl

@[simp] lemma perm_one : τ.perm 1 = τ := by
  unfold perm
  rw [show (1 : E.Perm).row = id by funext; simp [Perm.row]]
  simp

lemma perm_mul : τ.perm (π * ρ) = (τ.perm ρ).perm π := by
  refine ext (π.push_mul ..) ?_ rfl
  simp only [perm,List.map_map]
  congr 1
  funext r
  simp [Perm.row,Perm.act_mul]

@[simp] lemma inv_perm : (τ.perm π).perm π⁻¹ = τ := by rw [← perm_mul]; simp
@[simp] lemma perm_inv : (τ.perm π⁻¹).perm π = τ := by rw [← perm_mul]; simp

@[simp] lemma w_perm : (τ.perm π).w = τ.w := by funext; simp [perm, w]
@[simp] lemma z_perm : (τ.perm π).z = τ.z := by funext; simp [perm, z]
@[simp] lemma far_perm : (τ.perm π).far = τ.far := by simp [perm, far]

lemma fee_perm (κ) : (τ.perm π).fee κ = τ.fee κ := by
  simp only [fee,w,List.length_map,perm,Perm.push,Finset.sum_map,π.fees_map]
  rfl

lemma frozen_perm (κ) : (τ.perm π).frozen κ = (τ.frozen κ).pull π.act :=
  (π.tapsAt_pull _ _).symm

lemma bill_perm (c : E.Chart) (v) (T : Test (E.port v) E.Ω) :
    (τ.perm π).bill (π.chart c) v (T.pull π.act) = τ.bill c v T := by
  funext κ
  rw [bill,w_perm,z_perm,frozen_perm,fee_perm,← Test.widen_pull,
    ← Test.add_pull,Perm.chart_inc,bill]
  cases v <;> rfl

variable {v : E.Mode}

lemma limit_perm (T : Test (E.port v) E.Ω) :
    (τ.perm π).Limit v (T.pull π.act) = τ.Limit v T := by
  ext x
  rw [Limit,far_perm,← π.eventually_chart]
  simp only [bill_perm,Limit]

lemma q_perm (T : Test (E.port v) E.Ω) :
    (τ.perm π).q v (T.pull π.act) = τ.q v T := by rw [q, limit_perm]; rfl

lemma p_perm (A : Exact E.Ω) :
    (τ.perm π).p (A.pull π.act) = τ.p A := q_perm _ _ _

lemma H_perm (A : Exact E.Ω) {F : Type} (f : E.Ω → F) :
    (τ.perm π).H (A.pull π.act) (f ∘ π.act) = τ.H A f := by
  unfold H
  rw [← τ.p_perm π,Test.add_pull,Test.exact_pull,Test.pull_stamp]

lemma gain_perm (A : Exact E.Ω) :
    (τ.perm π).gain (A.pull π.act) = τ.gain A := by
  funext v
  simp only [gain,gap,Test.pull_dil,← Test.widen_pull,q_perm]

lemma perm_step (A B) :
    (τ.step A B).perm π = (τ.perm π).step (A.pull π.act) (B.pull π.act) := by
  rw [step,step]
  simp only [Test.pull_stamp,← Test.add_pull,gain_perm,p_perm]
  rfl

lemma perm_start (π : E.Perm) (s) :
    (start s).perm π = start (π.push s) := rfl

lemma perm_enlarge (s) :
    (τ.enlarge s).perm π = (τ.perm π).enlarge (π.push s) := by
  classical
  refine ext ?_ rfl rfl
  simp [roots_enlarge]

variable {τ} {X Y : Test (E.port v) E.Ω} {A B : Exact E.Ω}

lemma Supported.perm (h : τ.Supported) : (τ.perm π).Supported := by
  intro _ m
  obtain ⟨_,n,rfl⟩ := List.mem_map.mp m
  rw [roots_perm,Perm.coe_push]
  exact (h _ n).perm π

lemma Supported.congr (h : τ.Supported) (eq : Set.EqOn π.root ρ.root τ.roots) :
    τ.perm π = τ.perm ρ := by
  refine ext (π.push_congr ρ eq) (List.map_congr_left ?_) rfl
  intro r m
  unfold Perm.row
  rw [(h _ m).congr eq]

lemma Supported.fixed (h : τ.Supported) (eq : Set.EqOn π.root id τ.roots) :
    τ.perm π = τ :=
  (h.congr π 1 eq).trans (perm_one τ)

lemma Valid.perm (h : τ.Valid v X) : (τ.perm π).Valid v (X.pull π.act) where
  supported := h.supported.perm _
  based := by rw [roots_perm,Perm.coe_push]; exact h.based.perm _
  base := by rw [Test.pull_stamp,limit_perm]; exact h.base
  solid := by rw [Test.pull_solid,Test.pull_stamp,limit_perm]; exact h.solid

lemma Good.perm (h : τ.Good A) : (τ.perm π).Good (A.pull π.act) :=
  good_iff.mpr fun v => by rw [← Test.widen_pull]; exact (h.valid v).perm _

lemma Discount.perm {x} (h : τ.Discount v X Y x) :
    (τ.perm π).Discount v (X.pull π.act) (Y.pull π.act) x := by
  intro d l
  rw [far_perm, ← π.eventually_chart]
  filter_upwards [h d l] with c g
  filter_upwards [g] with κ k
  intro T
  obtain ⟨T,rfl⟩ := π.pull_surj T
  rw [← Test.add_pull, ← Test.add_pull, bill_perm,bill_perm]
  exact k T

lemma May.perm {x} (h : τ.May A B x) :
    (τ.perm π).May (A.pull π.act) (B.pull π.act) x :=
  of_discount fun _ => by
    rw [← Test.widen_pull, ← Test.widen_pull]
    exact (h.discount _).perm _

lemma Knows.perm (h : τ.Knows A B) :
    (τ.perm π).Knows (A.pull π.act) (B.pull π.act) := by
  refine mk' ?_ (fun d => by rw [Test.pull_stamp,Test.pull_stamp]; exact (h.may d).perm _)
  rw [roots_perm,Perm.coe_push]
  intro s l b
  have b' := b.perm π⁻¹
  rw [Test.pull_pull,Perm.act_inv_act,Test.pull_id] at b'
  have l' : (τ.roots : Set _) ⊆ π⁻¹.root '' s :=
    fun r m => ⟨_,l (Set.mem_image_of_mem _ m),π.root.symm_apply_apply r⟩
  have t := (h.based l' b').perm π
  rwa [Perm.root_inv, Equiv.image_symm_eq_preimage, Set.image_preimage_eq _ π.root.surjective] at t

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Deploy -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Seat and batch prices. -/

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

abbrev bundle (E : Env) {A : Type} (d : Station E.C A) : E.flow.Desk :=
  ⟨_, E.kit.box d⟩

abbrev family (E : Env) {I : Type} [Fintype I] {A : I → Type}
    (d : (i : I) → Station E.C (A i)) : Ctx E.flow :=
  Ctx.ofFamily fun i => E.bundle (d i)

abbrev single (E : Env) {A : Type} (d : Station E.C A) : Ctx E.flow :=
  Ctx.single (E.bundle d)

open Trace

namespace Seat

variable {A : Type} {d : Station E.C A} (x : E.Seat d) {P : Flow.Ports}

def roster : E.Roster (E.single d) :=
  ⟨fun _ => x,fun _ _ _ => Subsingleton.elim (α := Unit) ..⟩

@[simp] lemma roots_roster : x.roster.roots = {x.root} := by
  rw [← Finset.coe_inj,Batch.coe_roots,Finset.coe_singleton]
  change Set.range (fun _ : Unit => x.root) = _
  simp

lemma vec_roster : x.roster.vec = x.sym := rfl

lemma exists_fresh (d : Station E.C A) (s : Finset E.Root) :
    ∃ x : E.Seat d, x.root ∉ s :=
  ⟨⟨s.sup Root.index + 1⟩, fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := Root.index) h)⟩

lemma to_root (t : ℝ) : Test.exact t x.root.sym ≤ Test.exact (P := P) t x.sym :=
  Test.exact_le.mpr fun _ _ a => x.read.injective (a.eq le_rfl)

lemma from_root (t : ℝ) : Test.exact t x.sym ≤ Test.exact (P := P) t x.root.sym :=
  Test.exact_le.mpr fun _ _ a => congrArg x.read (a.eq le_rfl)

lemma good (t : ℝ) : (start {x.root}).Good (tap x.sym t) := by
  rw [← x.roots_roster]
  exact x.roster.good_vec t

lemma q_start (v : E.Mode) (t) :
    (start {x.root}).q v (Test.exact t x.sym) = t * E.rate d :=
  ((x.good t).valid v).q_congr (x.from_root t) (x.to_root t) |>.trans (by
    simpa [tap] using price_single x.root t v)

lemma p_start (t) : (start {x.root}).p (tap x.sym t) = t * E.rate d :=
  q_start x none t

lemma reads (v : E.Mode) (T : Test (E.port v) A) :
    (start {x.root}).q v (Test.exact 0 x.sym + T.pull x.sym) =
      (E.single d).Q v 0 (T.dil E.D) / E.Z := by
  rw [← x.roots_roster]
  exact x.roster.starts_zero v T

lemma entropy {F : Type} (f : A → F) :
    (start {x.root}).H (tap x.sym) (f ∘ x.sym) =
      (E.single d).ent f * (E.D / E.Z) := by
  rw [← x.roots_roster]
  exact x.roster.H_start f

variable {τ : E.Trace} {C : Exact E.Ω}

lemma add_good (g : τ.Good C) (m : x.root ∉ τ.roots) (t) :
    (τ.enlarge {x.root}).Good (C + tap x.sym t) :=
  g.enlarge (x.good t) (by simpa)

lemma add_p (g : τ.Good C) (m : x.root ∉ τ.roots) (t) :
    (τ.enlarge {x.root}).p (C + tap x.sym t) = τ.p C + t * E.rate d := by
  rw [g.enlarge_p (x.good t) (by simpa), x.p_start]

lemma add_q {v} {T} (g : τ.Valid v T) (m : x.root ∉ τ.roots) (t) :
    (τ.enlarge {x.root}).q v (T + Test.exact t x.sym) = τ.q v T + t * E.rate d :=
  (g.enlarge_q ((x.good t).valid v) (by simpa)).trans
    (congrArg (_ + ·) (x.q_start v t))

end Seat

namespace Batch

variable {I : Type} {α : I → Type} {d : ∀ i, Station E.C (α i)}
  (x : E.Batch d)

section Finite
variable [Finite I]

lemma mem_iff {r} : r ∈ x.roots ↔ ∃ i, x.root i = r := by
  rw [← Finset.mem_coe,coe_roots]; rfl

lemma from_roots (t) : tap x.sym t ≤ rootsTest x.roots t :=
  Test.exact_le.mpr fun _ _ a => funext fun i => a.eq
    (((x.seat i).from_root t).trans (Test.le_sum
      (T := fun r : E.Root => tap r.sym t) (x.mem i)))

lemma to_roots (t) : rootsTest x.roots t ≤ tap x.sym t := by
  refine Test.sum_le.mpr fun r m => ?_
  obtain ⟨i,rfl⟩ := x.mem_iff.mp m
  exact ((x.seat i).to_root t).trans
    (Test.exact_le.mpr fun _ _ a => congrFun (a.eq le_rfl) i)

lemma good (t) : (start x.roots).Good (tap x.sym t) :=
  good_start (Based.exact_iff.mpr x.on_roots) (x.to_roots _)

end Finite

section
variable [Fintype I]

abbrev roster : E.Roster (E.family d) := x

lemma reads (v) (T : Test (E.port v) (∀ i, α i)) :
    (start x.roots).q v (Test.exact 0 x.sym + T.pull x.sym) =
      (E.family d).Q v 0 (T.dil E.D) / E.Z :=
  x.roster.starts_zero v T

lemma entropy {F : Type} (f : (∀ i, α i) → F) :
    (start x.roots).H (tap x.sym) (f ∘ x.sym) =
      (E.family d).ent f * (E.D / E.Z) :=
  x.roster.H_start f

lemma sum_roots {G : Type*} [AddCommMonoid G] (f : E.Root → G) :
    ∑ r ∈ x.roots, f r = ∑ i, f (x.root i) := by
  have u : x.roots = Finset.univ.map ⟨x.root,x.inj⟩ := by
    ext a
    simp only [x.mem_iff, Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  rw [u,Finset.sum_map]; rfl

lemma sum_rate : ∑ r ∈ x.roots, r.e = ∑ i, E.rate (d i) := by simp [x.sum_roots,root]

lemma sum_ht : ∑ r ∈ x.roots, r.ht = ∑ i, E.ht (d i) := by simp [x.sum_roots,root]

/-- Separate reads. -/
def taps (s : I → ℝ) := ∑ i, tap (x.seat i).sym (s i)

lemma taps_good (s) : (start x.roots).Good (x.taps s) := by
  refine good_start (Based.sum_iff.mpr fun i _ => Based.exact_iff.mpr
    ((x.seat i).support (x.mem i))) ?_
  rw [rootsTest,x.sum_roots,taps,Test.sum_stamp]
  exact Test.sum_le.mpr fun i m =>
    ((x.seat i).to_root _).trans (Test.le_sum
      (T := fun i => (tap (x.seat i).sym (s i)).stamp 0) m)

lemma price_taps (s) (v) :
    (start x.roots).q v (widen (x.taps s)) = ∑ i, s i * E.rate (d i) := by
  have h := x.roster.start_price v s 0
  rw [add_zero,Test.zero_dil,E.kit.flow_laws.empty,zero_div,zero_add,
    Flow.Ctx.reveals,Test.sum_pull] at h
  rw [taps,map_sum]
  exact h

end
end Batch
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_API -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
end

/- OAI_NumberTheory_EllipticRank_LEX_Bounce -/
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

namespace Trampoline
open Trace
variable {X Y F : Type} [AddCommGroup X] [AddCommGroup Y]
  {fuel : Station E.C F} {f : E.Seat fuel} {p : Station E.C X}
  {x : E.Ω → X} {y : E.Ω → Y} {yp : E.Seat p → E.Ω → Y}
  {m b cap loss ε : ℝ} {A : Exact E.Ω}

set_option maxHeartbeats 400000 in
/-- Simultaneous pad move: upgrade x, and simultaneously upgrade the spectator
z and its translate. The second bid is an appropriate unit advance of z. -/
lemma joint (h : Trampoline f p x y yp m b cap loss ε) (z : E.Seat p)
    {τ : E.Trace} {u v}
    (l : τ.Bid none (A + tap x + tap f.sym m + tap y (1+b) + tap z.sym) u)
    (r : τ.Bid none (A.stamp 0 + tap x + tap f.sym + tap z.sym 1) v) :
    τ.Bid none
      (A + tap x 1 + tap f.sym m + tap z.sym 1 + tap (yp z) (2+b))
      (u + cap + ε + (v + ε)) := by
  have i := l.use (h.copy z _) (Test.tap_add (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) Test.snd_le)
  have j := i.use (h.forward z _) (Test.both Test.snd_le (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))
  have left : τ.Bid none
      (A + tap (x + z.sym) 1 + tap f.sym m + tap z.sym + tap (yp z) (1+b))
      (u + cap + ε) :=
    j.down (Test.both
      (Test.both (Test.both (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))))) (Test.subleft _ Test.snd_le)) (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))))) (Test.subleft _ (Test.subleft _ Test.snd_le)))
      (Test.tap_of_sum y Test.snd_le (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))))

  have right := r.use (h.up z _) (Test.both Test.snd_le (Test.subleft _ Test.snd_le))
  let B := A.stamp 0 + tap x + tap f.sym + tap z.sym 1 +
    tap (yp z) 1 + tap (x + z.sym)
  have right' : τ.Bid none B (v + ε) :=
    right.down (Test.both le_rfl (Test.tap_add (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))
      (Test.subtap (e := 1) (Test.subleft _ Test.snd_le) (by norm_num))))
  apply left.stitch right'
  refine Test.Stitch.down
    (T := A + tap f.sym m + tap z.sym 1 + tap (x + z.sym) 1 + tap (yp z) (2+b))
    ?_ ?_
  · refine Test.Stitch.add (.add (.add (.add ?_ ?_) ?_) ?_) ?_
    · exact Test.Stitch.retain_plain (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))) (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))))
    · exact Test.Stitch.tap m 0 (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) (by linarith only)
    · exact Test.Stitch.tap 0 1 (Test.subleft _ Test.snd_le) (Test.subleft _ (Test.subleft _ Test.snd_le)) (by norm_num)
    · exact Test.Stitch.tap 1 0 (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) Test.snd_le (by norm_num)
    · exact Test.Stitch.tap (1+b) 1 Test.snd_le (Test.subleft _ Test.snd_le) (by linarith only)
  exact Test.both (Test.both (Test.both (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le)))
    (Test.tap_of_add z.sym (Test.subleft _ Test.snd_le) (Test.subleft _ (Test.subleft _ Test.snd_le)))) (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le)))) (Test.subleft _ (Test.subleft _ Test.snd_le))) Test.snd_le

set_option maxHeartbeats 400000 in
lemma bounce (h : Trampoline f p x y yp m b cap loss ε) :
    Bounce f x y m b (loss + 3*ε) := by
  classical
  intro τ fresh A g
  let ρ := τ.enlarge {f.root}
  let M := A + tap x + tap f.sym m + tap y (1+b)
  have base : ρ.Good M := by
    refine (f.add_good g fresh m).tap ((h.xknown _).trans ?_) _
    exact .blind (by simp only [tap,Test.add_stamp,Test.exact_stamp]; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
  obtain ⟨z,out⟩ := Seat.exists_fresh p ρ.roots
  let σ := ρ.enlarge {z.root}
  let c := E.rate p
  let e := E.rate fuel

  -- Starting bid with free spectator.
  have startBid : σ.Bid none (M + tap z.sym) (ρ.p M) := by
    simpa [z.add_p base out] using (z.add_good base out 0).bid

  -- Bids used for advancing and retracting.
  have shift (d s) : σ.Bid none
      (A.stamp 0 + tap x + tap f.sym d + tap z.sym s)
      (d*e + s*c) := by
    have r := (z.add_good (f.add_good (g.stamp 0) fresh d) out s).bid
    rw [z.add_p _ out, f.add_p _ fresh,g.zero,zero_add] at r
    simpa [tap,e,c] using r
    · exact g.stamp 0
    · exact f.add_good (g.stamp 0) fresh d

  -- Joint move then retract.
  let T := tap z.sym + tap f.sym + tap (yp z) 1
  have finalBid : σ.Bid none ((A + tap x 1) + T)
      (ρ.p M + cap + 3*ε - m*e) := by
    have l := h.joint z startBid (shift 0 1)
    have r := (shift (-m) (-1)).use (h.down z _) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
    refine (l.stitch r ?_).mono (by linarith only)
    (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> linarith only

  -- The spectator and fuel together recover the extra charge by activation.
  have zv : z.root ∉ τ.roots ∧ f.root ≠ z.root := by
    simp [ρ] at out
    exact ⟨out.1,Ne.symm out.2⟩
  let s : Finset E.Root := {f.root,z.root}
  have d : Disjoint τ.roots s := by simp [s,fresh,zv.1]
  have σ_eq : σ = τ.enlarge s := by simp [σ,ρ,s, ← enlarge_union]
  have feet : (start s).Good (tap z.sym + tap f.sym) := by
    have a := f.add_good (z.good 0) (by simp [zv.2]) 0
    rw [start_enlarge, Finset.union_comm, Finset.singleton_union] at a
    exact a
  have r : (start s).Good T := feet.tap (h.pknown z _) _
  have act : cap ≤ (start s).p T + loss := by
    simpa [H,tap] using h.active z zv.2

  have l : τ.Good (A + tap x 1) :=
    g.transfer (.blind (by simp [tap])) (.blind (by simp [tap]))
  rw [σ_eq] at finalBid
  have price := finalBid.cold (l.enlarge r d)
  rw [l.enlarge_p r d] at price
  change _ + m*e ≤ ρ.p M + _
  linarith only [price,act]

end Trampoline
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Thaw -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Thawing to root prices: cold entropy dominated by canonical starting entropy. -/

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

namespace Trace

def pre : ℕ → Clock → Clock
  | 0, κ => κ
  | n+1, κ => Clock.cons 0 (pre n κ)

private lemma pre_now (n κ) : pre n κ n = κ 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma pre_z (n κ) : pre n κ (n+1) = κ 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma pre_fee (l : List E.Row) (κ) :
    feesAt l (pre l.length κ) = 0 := by
  induction l <;> simp_all [feesAt, pre]

def screen (l : List E.Row) := (l.map Row.taps).sum

private lemma screen_based (s : Set E.Root) (l : List E.Row) (h : ∀ r ∈ l, Based s r.taps) :
    Based s (screen l) := by
  induction l with
  | nil => simp [screen]
  | cons _ _ ih =>
    exact (h _ (List.mem_cons_self ..)).add (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

private lemma pre_taps (l : List E.Row) (κ) :
    tapsAt l (pre l.length κ) = (screen l).stamp 0 := by
  induction l with
  | nil => simp [tapsAt, screen]
  | cons _ _ ih =>
    simp [pre, tapsAt, ih]
    simp [screen, add_comm]

lemma bill_pre (τ : E.Trace) (c κ) (T : Exact E.Ω) :
    τ.bill c none T (pre τ.rows.length κ) =
      (start τ.roots).bill c none ((screen τ.rows).stamp 0 + T) κ := by
  rw [bill_start]
  simp [bill, w, z, fee, frozen, pre_taps, pre_fee, pre_now, pre_z, start, credit]

variable {τ : E.Trace} {A : Exact E.Ω} {F : Type} {f : E.Ω → F}

lemma Good.thaw (g : τ.Good A) (x)
    (h : (start τ.roots).Bid none (rootsTest τ.roots 0 + A) x) :
    τ.p A ≤ x := by
  have b := h.furnish (A := rootsTest τ.roots 0) (by rw [rootsTest_stamp]; exact Test.fst_le)
    (knows_based _ (screen_based _ _ g.supported) 0)
  replace b := b.down (E := E) (v := none) (U := (screen τ.rows).stamp 0 + A)
    (Test.add_le.mpr ⟨Test.snd_le,Test.snd_le.trans Test.fst_le⟩)
  refine le_of_forall_gt_imp_ge_of_dense fun y xy => ?_
  obtain ⟨c,⟨gc,t⟩,j⟩ := ((g.supported.charts.and g.based.charts).and (b y xy)).exists
  obtain ⟨κ,p⟩ := j.exists
  rw [← bill_pre] at p
  exact (g.cold.le_bill gc t _).trans p

lemma Good.H_start (g : τ.Good A) (l : τ.Live A f) :
    τ.H A f ≤ (start τ.roots).H (rootsTest τ.roots 0) f := by
  have b := (good_roots τ.roots 0).H_bid (knows_based _ (l.based le_rfl g.based) 0)
  have b := b.furnish Test.fst_le (knows_based _ g.based 0)
  apply (g.read l 1).thaw
  simpa [add_assoc, add_comm, add_left_comm] using b

lemma Good.H_origin (g : τ.Good A) (l : τ.Live A f) {s : Finset E.Root}
    (sub : s ⊆ τ.roots) (m : (start s).Live (rootsTest s 0) f) :
    τ.H A f ≤ (start s).H (rootsTest s 0) f := by
  classical
  let t := τ.roots \ s
  have eq : τ.roots = s ∪ t := (Finset.union_sdiff_of_subset sub).symm
  have d : Disjoint s t := Finset.disjoint_sdiff
  calc
    _ ≤ _ := g.H_start l
    _ = _ := by rw [eq, rootsTest_union d, ← start_enlarge]; exact (good_roots ..).H_left (good_roots ..) d m

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Mirror -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Echoes of larger charts. -/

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

namespace Chart

variable {c d : E.Chart}

section
variable [DecidableEq E.Spot] (g : Disjoint c d)

lemma join_iso :
    ∃ L, (c.reel.prod d.reel).Iso (reel (c ∪ d)) (join g).send L :=
  ⟨_, (Kit.prod_zero_iso c.ctx d.ctx).symm.trans ((join g).iso 0)⟩
end

/-- Keeping the c-port on d. Useful when wanting total height
to count only c. -/
def mirror (c d : E.Chart) := d.reel.screen (c.read ∘ d.emb)

lemma echo (l : c ⊆ d) : (mirror c d).Echo c.reel := by
  classical
  rw [← Finset.sdiff_union_of_subset l]
  generalize hg : d \ c = k
  have g : Disjoint k c := hg ▸ Finset.sdiff_disjoint
  obtain ⟨_,i⟩ := join_iso g
  have e : c.read ∘ emb (k ∪ c) = Prod.snd ∘ (join g).send.symm := by
    funext a
    obtain ⟨b,rfl⟩ := (join g).send.surjective a
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrFun (join_snd g) b
  rw [mirror,e]
  exact i.symm.echo k.reel_ready.toStock c.reel_ready

lemma ht {s : Finset E.Root} (w : c.Within s) (g : c.Sound) :
    c.reel_ready.ht / E.Z ≤ ∑ r ∈ s, r.ht := by
  classical
  let f (p : E.Spot) := p.st.ready.ht
  have zero {p} (m : p ∈ c) (n : p ∉ roots s) : f p = 0 := by
    cases p with
    | root r => exact (n (mem_roots.mpr (w _ m))).elim
    | key a => exact (g _ m).1.height
  have le : ∑ p ∈ c, f p ≤ ∑ p ∈ roots s, f p := calc
    _ = ∑ p ∈ c ∩ roots s, f p :=
      (Finset.sum_subset Finset.inter_subset_left (fun _ m n =>
        zero m (fun l => n (Finset.mem_inter.mpr ⟨m,l⟩)))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p _ _ => p.st.ready.ht_nonneg)
  have claim : c.reel_ready.ht ≤ ∑ p ∈ c, f p := by
    let h (i) := (Kit.item c.ctx i).ready
    rw [c.reel_ready.ht_iso (Reel.Ready.pi h) (Kit.rig_zero_iso _), ← Finset.sum_attach]
    exact Reel.ht_pi h
  refine (div_le_div_of_nonneg_right (claim.trans le) E.Z_pos.le).trans_eq ?_
  rw [roots,Finset.sum_map,Finset.sum_div]
  rfl

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k

lemma rate_eq (c : E.Chart) : c.reel.e * (E.D / E.Z) = ∑ p ∈ c, p.e := by
  rw [Reel.e, reel, ← Kit.ent_eq, c.ctx.ent_id, Finset.sum_mul, ← Finset.sum_attach c]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Kit.flow_e]
  rfl

lemma roots_rate (s : Finset E.Root) :
    (roots s).reel.e * (E.D / E.Z) = ∑ r ∈ s, r.e := by
  rw [rate_eq,roots,Finset.sum_map]
  rfl

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Print -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! The explicit script. -/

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

open Config

namespace Chart
variable (c : E.Chart)

lemma manifest_add (u) (X Y) :
    c.manifestAt u (X+Y) = c.manifestAt u X + c.manifestAt u Y := by simp [manifestAt]

lemma manifest_tap {A : Type} (u) (f : E.Ω → A) (a) :
    c.manifestAt u (tap f a) =
      send (E.D * a + -(E.D * u)) (f ∘ c.emb) := by simp [manifestAt,tap]

lemma manifest_from {A : Type} (u) (f : E.Ω → A) (X : Exact A) :
    c.manifestAt u (X.pull f) =
      pull (f ∘ c.emb) (shift (-(E.D * u)) (manifest E.S E.K (X.dil E.D))) := by
  rw [manifestAt,Test.pull_dil,Test.pull_pull,Test.pull_shift,manifest_pull,manifest_shift]

variable {n : ℕ} {u : Clock → ℝ} {X : Clock → Exact E.Ω}

lemma push (a : Linear n u) (h : Script n X) (s t) :
    Push (c.manifestAt (u s) (X s)) (c.manifestAt (u t) (X t))
      (c.manifestAt (u (s+t)) (X (s+t))) := by
  induction h with
  | zero => simpa [manifestAt] using (@Push.zero E.S E.K c.ctx.Ω inferInstance)
  | add _ _ l r =>
    simpa only [manifest_add] using l.add r
  | tap f d =>
    dsimp
    rw [manifest_tap,manifest_tap,manifest_tap,d.add_eq,a.add_eq,mul_add,mul_add,
      neg_add, add_add_add_comm]
    apply Push.core

lemma scaled (a : Linear n u) (h : Script n X) {r : ℝ} (hr : 0 ≤ r) (s) :
    c.manifestAt (u (r • s)) (X (r • s)) =
      scale r (c.manifestAt (u s) (X s)) := by
  induction h with
  | zero => simp [manifestAt]
  | add _ _ l d => simp only [manifest_add,l,d,map_add]
  | tap f d =>
    dsimp
    rw [manifest_tap,manifest_tap,d.smul_eq,a.smul_eq,scale_send hr]
    ring_nf

end Chart

namespace Trace
variable {α : Type}

def back (τ : E.Trace) (s) := -(E.D * τ.origin s)
lemma back_lin (τ : E.Trace) : Linear τ.n τ.back :=
  (τ.origin_lin.mul_left E.D).neg

/-- Script of a final cashout. The cue is in physical coordinates,
already aligned to the raw chart centered at zero. -/
def block (τ : E.Trace) (c : E.Chart) (X : Exact E.Ω) (f : E.Ω → α) :
    Reel.Multi E.C c.ctx.Ω α where
  n := τ.n
  cue s := ⟨c.manifestAt (τ.origin s) (τ.prolog c s + ((X + tap f).stamp 0)),
    τ.offset c s * E.Z⟩
  depth := τ.back
  out := f ∘ c.emb

/-- A mounting of this script, using input reel mirror c d. -/
structure Mount (τ : E.Trace) (c d : E.Chart) (X : Exact E.Ω) (f : E.Ω → α) : Prop where
  frame : τ.Good X
  live : τ.Live X f
  onto : Function.Surjective f
  holds : τ.Holds c
  within : c.Within τ.roots
  scoped_ : Scoped c X
  uses : Uses c f
  sub : c ⊆ d

variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {f : E.Ω → α}

lemma Good.mount (g : τ.Good X) (l : τ.Live X f) (o : Function.Surjective f) :
    ∀ᶠ d in E.charts, ∃ c, τ.Mount c d X f := by
  obtain ⟨c,h,⟨_,w⟩,p,u⟩ :=
    ((g.supported.canvas (Set.Subset.refl _)).and
      (eventually_canvas.and (g.based.canvas.and (l.on g.based).canvas))).exists
  exact h.sound.charts.mono fun _ sub => ⟨c,g,l,o,h,w,p,u,sub⟩

lemma cue_script (τ : E.Trace) (c : E.Chart) (X : Exact E.Ω) :
    Script τ.n (fun s => τ.prolog c s + X.stamp 0) := by
  simpa using (τ.prolog_lin c).add (Script.fixed X Linear.zero)

namespace Mount
variable (h : τ.Mount c d X f)
include h

lemma echo : (c.mirror d).Echo c.reel := Chart.echo h.sub

lemma good : τ.Good (X + tap f) := h.frame.add h.live
lemma small : Scoped c ((X + tap f).stamp 0) :=
  Scoped.stamp_iff.mpr (h.scoped_.add (Scoped.exact_iff.mpr h.uses))

lemma price_limit (v : E.Mode) (Y : Exact E.Ω) {r} (t : Scoped c Y)
    (l : τ.Limit v (widen Y) r) :
    Tendsto (fun s =>
      (c.mirror d).price (flavor v)
        (c.manifestAt (τ.origin s) (τ.prolog c s + Y)) - τ.offset c s * E.Z)
      τ.far (𝓝 ((r - τ.credit v) * E.Z + (c.mirror d).price (flavor v) 0)) := by
  have a := (h.holds.limit_iff (Scoped.widen_iff.mpr t)).mp l
  refine (((a.sub_const _).mul_const _).add_const _).congr fun s => ?_
  rw [bill_eq, ← map_add,c.up,
      ← h.echo.up _ (show (c.manifestAt _ _).Good from good_manifest _ _ _),Reel.up,add_sub_cancel_right,
      sub_mul,div_mul_cancel₀ _ E.Z_pos.ne']
  ring

lemma baseline (v : E.Mode) :
    Tendsto (fun s => (c.mirror d).price (flavor v) ((τ.block c X f).cue s).cfg -
        ((τ.block c X f).cue s).q) τ.far
      (𝓝 ((c.mirror d).price (flavor v) 0 - τ.credit v * E.Z)) := by
  have j := h.price_limit _ _ h.small (h.good.base v)
  rw [zero_sub,neg_mul,add_comm (-_), ← sub_eq_add_neg] at j
  exact j

lemma book : (τ.block c X f).Booked (c.mirror d) where
  stock := h.echo.left.toStock
  cue := by
    intro s t e
    apply Shot.ext
    · dsimp [block]
      rw [τ.origin_lin.cyl e,(τ.prolog_lin c).cyl e]
    · dsimp [block]; rw [(τ.offset_lin c).cyl e]
  depth := τ.back_lin.cyl
  good _ := good_manifest _ _ _
  depth_pos {s} hs := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos E.D_pos.le
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (hs _))))
  depth_add := τ.back_lin.add_eq
  depth_smul := τ.back_lin.smul_eq
  adv s t := ⟨c.push τ.origin_lin (cue_script τ c (X + tap f)) _ _,
    ((τ.offset_lin c).mul E.Z).add_eq ..⟩
  hom hr s := Shot.ext (c.scaled τ.origin_lin (cue_script τ c (X + tap f)) hr s)
    (((τ.offset_lin c).mul E.Z).smul_eq ..)
  onto := by
    intro x
    obtain ⟨y,rfl⟩ := h.onto x
    exact ⟨_,h.uses.emb y⟩
  held s := by
    dsimp [block]
    rw [c.manifest_add,Test.add_stamp,c.manifest_add]
    apply Holds.add_left
    apply Holds.add_left
    change (c.manifestAt _ (tap f)).Holds _ _
    rw [c.manifest_tap,mul_zero,zero_add]
    exact holds_record
  capture a := by
    have b := h.baseline none
    simp only [flavor,h.echo.left.roll.cold_zero,credit_none,zero_mul,sub_self] at b
    exact (b.comp (τ.far_sub a)).mono_left (fast.horizon_le _)

end Mount
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Coin -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Specifications of cash outputs. -/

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

/-- Read-only price of cold taps on a reel, in arena units. -/
def tariff (E : Env) {Ω α} [Finite Ω] [Nonempty Ω] (x : Reel E.C Ω α)
    (T : Exact α) : ℝ :=
  x.price .cold (manifest _ _ (T.dil E.D)) / E.Z

namespace Trace

variable {α : Type}

/-- A port onto an ordinary station, priced out of the arena.
Rate fully preserved and no cold tariff increases, including with spectators.
Spent height includes earnings at any selected places. -/
structure Coin (τ : E.Trace) (X : Exact E.Ω)
    (f : E.Ω → α) (d : Station E.C α) : Prop where
  frame : τ.Good X
  live : τ.Live X f
  rate : E.rate d = τ.H X f
  bound (T : Exact α) :
    E.tariff d.reel T ≤ τ.p (X.stamp 0 + T.pull f)
  joint (z : Ctx E.flow) (r : E.Roster z) (dis : Disjoint τ.roots r.roots)
      (T : Exact (α × z.Ω)) :
    E.tariff (d.reel.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).p (X.stamp 0 + tap r.vec + T.pull (fun u => (f u, r.vec u)))
  height (s : Finset E.Place) :
    E.ht d + wt E.K * (∑ v ∈ s, τ.earned v) ≤ ∑ r ∈ τ.roots, r.ht

end Trace

/-- Cold-price descent from a specified raw product
(as a result, carries sector types). -/
structure Chart.Colors (c : E.Chart) {α : Type} (f : E.Ω → α) (d : Station E.C α) : Prop where
  uses : Uses c f
  cold {T : Config E.S E.K α} (g : T.Good) :
    d.reel.price .cold T ≤
      (Kit.rig c.ctx 0).price .cold (Config.pull (f ∘ c.emb) T)

/-- Restrict signal to its range. -/
abbrev wrap {α : Type} (f : E.Ω → α) (ω : E.Ω) : Set.range f :=
  ⟨f ω, ω, rfl⟩

lemma wrap_onto {α : Type} (f : E.Ω → α) : Function.Surjective (wrap f) :=
  by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Issue -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Cashout at a mounting. -/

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

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

lemma aug_p (g : τ.Good X) (l : τ.Live X f)
    {Y} (y : τ.Knows Y X) :
    τ.Good ((X + tap f).stamp 0 + Y) ∧
      τ.p ((X + tap f).stamp 0 + Y) = τ.p (X.stamp 0 + Y) := by
  rw [Test.add_stamp, add_right_comm]
  have a := (g.stamp 0).add (Knows.stamp_r.mpr y)
  have b := a.add ((Knows.stamp_l (d := 0)).mpr ((Knows.stamp_r.mpr l).trans (.le Test.fst_le)))
  exact ⟨b, le_antisymm ((a.cold.bid.free (l.may 0) Test.fst_le).bound b.cold)
    (a.cold.mono b.cold Test.fst_le)⟩

lemma tariff_tap {Ω β : Type} [Finite Ω] [Nonempty Ω] {x : Reel E.C Ω α} (hx : x.Stock)
    (g : α → β) :
    E.tariff x (.exact 1 g) = x.H g * (E.D / E.Z) := by
  rw [tariff,Test.exact_dil,mul_one,manifest_exact,hx.send_price _ E.D_pos.le]
  ring

lemma zero_lin {n} {u} (a : Linear n u) : u 0 = 0 := by simpa using a.smul_eq 0 0

lemma price_zero_script {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Reel E.C Ω c.ctx.Ω}
    (hx : x.Stock) (v : Flavor E.K) {T : Config E.S E.K c.ctx.Ω} (g : T.Good)
    {n : ℕ} {Y : Clock → Exact E.Ω} (k : Script n Y) :
    x.price v (c.manifestAt 0 (Y 0) + T) = x.price v T := by
  induction k generalizing T with
  | zero => simp [Chart.manifestAt]
  | add _ _ a b =>
    dsimp
    rw [c.manifest_add,add_assoc,a ((show (c.manifestAt _ _).Good from
      good_manifest _ _ _).add g),b g]
  | tap f u =>
    dsimp
    rw [c.manifest_tap,zero_lin u,mul_zero,neg_zero,zero_add]
    exact hx.send_zero v g _

namespace Mount
variable (h : τ.Mount c d X f)
include h

abbrev basis (_h : τ.Mount c d X f) := (τ.block c X f).emit (c.mirror d)
lemma stock : h.basis.Stock := h.book.emit

def medal : Station E.C α := h.stock.promote.box

lemma basis_base (v : E.Mode) :
    h.basis.price (flavor v) 0 =
      (c.mirror d).price (flavor v) 0 - τ.credit v * E.Z := by
  refine h.book.price _ good_zero ?_
  simpa using (h.baseline v).mono_left (fast.horizon_le _)

lemma basis_cold (T : Exact α) :
    E.tariff h.basis T = τ.p (X.stamp 0 + T.pull f) := by
  obtain ⟨g,e⟩ := aug_p h.frame h.live (h.live.pull T)
  have l := h.price_limit none _ (r := τ.p _) (h.small.add (Scoped.pull h.uses T)) (by simpa only [Test.widen_plain] using g.cold.limit)
  rw [e] at l
  simp only [credit_none,sub_zero,flavor,h.echo.left.roll.cold_zero,add_zero] at l
  refine (div_eq_iff E.Z_pos.ne').mpr (h.book.price _ (good_manifest _ _ _) ?_)
  refine (l.mono_left (fast.horizon_le _)).congr fun s => ?_
  rw [← add_assoc,c.manifest_add,c.manifest_from]
  rfl

lemma price (v : Flavor E.K) {T : Config E.S E.K α} (g : T.Good) :
    h.medal.reel.price v T ≤
      (c.mirror d).price v (pull (f ∘ c.emb) T) := by
  apply (h.stock.promote_price v g).trans
  apply ((h.book.playable le_rfl).price (f := f ∘ c.emb) rfl h.echo.left.roll h.stock.roll v g).trans
  simp only [Reel.Multi.script, block,zero_lin τ.back_lin,zero_lin τ.origin_lin,
    zero_lin (τ.offset_lin c),shift_zero,zero_mul,sub_zero]
  exact (price_zero_script h.echo.left.toStock v ((good_pull _).mpr g) (cue_script τ c _)).le

lemma colors : d.Colors f h.medal where
  uses := h.uses.mono h.sub
  cold g := by
    apply (h.price .cold g).trans
    rw [Chart.mirror,Reel.price_screen d.reel_ready.roll h.echo.left.roll _
      ((good_pull _).mpr g),pull_pull]
    have e : (f ∘ c.emb) ∘ (c.read ∘ d.emb) = f ∘ d.emb :=
      funext fun _ => h.uses.emb _
    rw [e]

lemma bound (T) : E.tariff h.medal.reel T ≤ τ.p (X.stamp 0 + T.pull f) := by
  rw [← h.basis_cold]
  exact div_le_div_of_nonneg_right (h.stock.promote_price .cold (good_manifest _ _ _)) E.Z_pos.le

lemma rate : E.rate h.medal = τ.H X f := by
  change h.basis.promote.e * _ = _
  rw [h.stock.promote_e,Reel.e,← tariff_tap h.stock,h.basis_cold,Test.exact_pull]
  rfl

lemma base_le (v : Flavor E.K) :
    h.medal.reel.price v 0 ≤ (c.mirror d).price v 0 := by simpa using h.price v good_zero

lemma height (s : Finset E.Place) :
    E.ht h.medal + wt E.K * (∑ v ∈ s, τ.earned v) ≤ ∑ r ∈ τ.roots, r.ht := by
  have ext := (h.book.scripted.extension h.echo.left.toStock h.stock).trans h.stock.promote_ext
  have cap := ext.cap h.echo.left h.medal.ready
  have strict : ∀ v : E.Place, v ∈ s →
      h.medal.reel.price (.fin v) 0 + τ.earned v * E.Z ≤ (c.mirror d).price (.fin v) 0 := by
    intro v _
    rw [← le_sub_iff_add_le]
    exact (h.stock.promote_price _ good_zero).trans_eq (h.basis_base (some v))
  have t := h.echo.left.liquid_rebate (t := 0) h.medal.ready (u := 0) (fun _ => h.base_le _) s
    _ (fun _ => 0) strict (fun w => by simpa using h.base_le (.arch w))
  simp only [Reel.Ready.liquid_zero,← Finset.sum_mul,← mul_assoc,Finset.sum_const_zero,
    mul_zero,add_zero] at t
  have j : h.medal.ready.ht + wt E.K * (∑ v ∈ s, τ.earned v) * E.Z ≤ c.reel_ready.ht :=
    le_trans (add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr cap)) le_rfl)
      (t.trans h.echo.height)
  refine le_trans ?_ (c.ht h.within h.holds.sound)
  simpa only [add_div,mul_div_cancel_right₀ _ E.Z_pos.ne'] using!
    div_le_div_of_nonneg_right j E.Z_pos.le

end Mount
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Parquet -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Reading right-hand passengers. -/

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

open Config
variable {α : Type}

namespace Roster
variable {z : Ctx E.flow} (r : E.Roster z)

lemma iso0 : r.chart.reel.Iso (Kit.rig z 0) r.symEq r.labEq := r.iso 0

lemma inv_vec : r.vec ∘ r.chart.emb ∘ ⇑r.symEq.symm = id := by
  rw [← Function.comp_assoc,r.vec_emb,Equiv.self_comp_symm]

lemma fare : (Kit.rig z 0).e * (E.D / E.Z) = ∑ i ∈ r.roots, i.e := by
  rw [← (Chart.roots_rate _), ← r.iso0.e (Kit.rig_ready z).roll]
end Roster

namespace Chart

lemma manifest_eq (c : E.Chart) (u X) :
    c.manifestAt u X =
      pull c.emb (shift (-(E.D*u)) (manifest E.S E.K (X.dil E.D))) := by
  rw [manifestAt,Test.pull_shift,manifest_pull,manifest_shift]

variable [DecidableEq E.Spot] {c : E.Chart} {z : Ctx E.flow}
variable (r : E.Roster z) (g : Disjoint c r.chart)
include g

lemma right_iso :
    ∃ e L, (c.reel.prod (Kit.rig z 0)).Iso (reel (c ∪ r.chart)) e L ∧
      c.read ∘ emb (c ∪ r.chart) ∘ ⇑e = Prod.fst ∧
      r.vec ∘ emb (c ∪ r.chart) ∘ ⇑e = Prod.snd := by
  obtain ⟨_,i⟩ := Chart.join_iso g
  refine ⟨_,_, ((Reel.Iso.refl _).prod r.iso0.symm).trans i, ?_, ?_⟩

  · exact funext fun x => congrFun (join_fst g) _
  · funext x
    let y := (x.1, r.symEq.symm x.2)
    let ω := emb (c ∪ r.chart) ((join g).send y)
    have k : r.chart.read ω = r.symEq.symm x.2 := congrFun (join_snd g) y
    change r.vec ω = _
    rw [← r.uses_vec.emb ω,k]
    exact congrFun r.inv_vec x.2

lemma right_price {X} (u) (h : Scoped c X) {f : E.Ω → α} (a : Uses c f)
    (T : Exact (α × z.Ω)) :
    q (c ∪ r.chart) none u
      (tap r.vec + (X + T.pull (fun ω => (f ω,r.vec ω)))) =
    (c.reel.prod (Kit.rig z 0)).price .cold
      (send (-(E.D*u)) Prod.snd +
       (pull Prod.fst (c.manifestAt u X) +
       pull (Prod.map (f ∘ c.emb) id)
        (shift (-(E.D*u)) (manifest _ _ (T.dil E.D))))) / E.Z := by
  obtain ⟨e,_,i,l,k⟩ := right_iso r g
  let ω := emb (c ∪ r.chart) ∘ ⇑e
  have pair :
      ((fun ω => (f ω,r.vec ω)) ∘ emb (c ∪ r.chart)) ∘ ⇑e = Prod.map (f ∘ c.emb) id := by
    funext x
    have ll : c.read (ω x) = x.1 := congrFun l x
    exact Prod.ext ((a.emb (ω x)).symm.trans (congrArg (f ∘ c.emb) ll)) (congrFun k x)

  have left : pull e (manifestAt (c ∪ r.chart) u X) = pull Prod.fst (c.manifestAt u X) := by
    conv_lhs => rw [← h.emb,manifest_from,pull_pull,Function.comp_assoc,l,
      Test.pull_dil,manifest_pull,← pull_shift]
    rw [manifest_eq]
  rw [cold,← i.price (reel_ready _).roll _ (show (manifestAt _ _ _).Good from
      good_manifest _ _ _),
    manifest_add,manifest_add,map_add,map_add,left,manifest_tap,pull_send,
    Function.comp_assoc,k,mul_zero,zero_add,manifest_from,pull_pull,pair]

end Chart

namespace Trace
variable {τ : E.Trace} {c : E.Chart} {z : Ctx E.flow}
variable [DecidableEq E.Spot]

lemma fare_offset (r : E.Roster z) (l : Disjoint τ.roots r.roots) (g : Disjoint c r.chart)
    (s : Clock) :
    (τ.enlarge r.roots).offset (c ∪ r.chart) s * E.Z =
      τ.back s * (Kit.rig z 0).e + τ.offset c s * E.Z := by
  classical
  have rt (w v) : r.chart.tax w v = w * ∑ i ∈ r.roots, i.e := by
    rw [Chart.tax,Roster.chart,Chart.roots,Finset.sum_map,Finset.mul_sum]
    rfl
  have ut (w v) : Chart.tax (c ∪ r.chart) w v = c.tax w v + w * ∑ i ∈ r.roots, i.e := by
    rw [← rt w v]
    exact Finset.sum_union g
  rw [offset,offset,fee,fee,ut,roots_enlarge,rows_enlarge,Finset.sum_union l,← r.fare,
    back,origin]
  show ((c.tax (τ.w s) (τ.z s) + τ.w s * _) + (τ.w s * _ + _)) * _ = _
  have := E.Z_pos.ne'
  field_simp
  ring

lemma prolog_union (r : E.Roster z) (g : Disjoint c r.chart) (s : Clock) :
    τ.prolog c s ≤ (τ.enlarge r.roots).prolog (c ∪ r.chart) s := by
  apply Test.add_le.mpr
  constructor
  · refine le_trans ?_ Test.fst_le
    rw [Chart.lead,Chart.lead, Finset.sum_union g]
    exact Test.fst_le
  · exact Test.snd_le

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Pairing -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Dual price bound with spectator. -/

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

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

namespace Mount
variable (h : τ.Mount c d X f)
variable {z : Ctx E.flow} (r : E.Roster z) (l : Disjoint τ.roots r.roots)
include h l

lemma dis : Disjoint c r.chart :=
  h.holds.sound.disjoint (Chart.sound_roots _) h.within (Chart.within_roots _)
    (Finset.disjoint_coe.mpr l)

lemma joint_le [DecidableEq E.Spot]
    (T : Exact (α × z.Ω)) {s} (hs : 0 ≤ s) :
    E.tariff (h.basis.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).bill (c ∪ r.chart) none
        ((X + tap f).stamp 0 + tap r.vec + T.pull (fun ω => (f ω, r.vec ω))) s := by
  let Y := τ.prolog c s + (X + tap f).stamp 0
  have b : Scoped c Y :=
    ((h.holds.sound.lead _ _).add (h.holds.frozen _)).add h.small
  rw [bill_cold]
  let T' := T.pull (fun ω => (f ω, r.vec ω))
  have ineq : tap r.vec + (Y + T') ≤ (τ.enlarge r.roots).prolog (c ∪ r.chart) s +
      ((X + tap f).stamp 0 + tap r.vec + T') := by
    unfold Y
    rw [add_assoc, add_left_comm, ← add_assoc (tap r.vec),add_comm (tap r.vec)]
    exact Test.add_le.mpr ⟨(prolog_union r (h.dis r l) _).trans Test.fst_le, Test.snd_le⟩

  refine le_trans ?_ (sub_le_sub (Chart.mono _ _ _ ineq) le_rfl)
  rw [Chart.right_price r (h.dis r l) _ b h.uses T, tariff,div_le_iff₀ E.Z_pos,sub_mul,
    div_mul_cancel₀ _ E.Z_pos.ne',fare_offset r l (h.dis r l)]
  have g : (manifest E.S E.K (T.dil E.D)).Good := good_manifest _ _ _
  have u := h.book.duet (Kit.rig_ready z) hs .cold g
  rw [h.echo.joint (Kit.rig_ready z).roll (good_send.add ((h.book.playable hs).good_aug _ g))] at u
  exact u

lemma basis_joint (T : Exact (α × z.Ω)) :
    E.tariff (h.basis.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).p (X.stamp 0 + tap r.vec + T.pull (fun ω => (f ω, r.vec ω))) := by
  classical
  let Y := T.pull (fun ω => (f ω, r.vec ω))
  have lf : (τ.enlarge r.roots).Live (X + tap r.vec) f :=
    (h.live.persist (τ.extends_left _)).trans (.le Test.fst_le)
  have j := aug_p (h.frame.enlarge (r.good_vec _) l) lf
    ((lf.pair (.le Test.snd_le)).pull T)
  rw [add_right_comm X,Test.add_stamp,Test.add_stamp (T := X) (U := tap r.vec)] at j
  obtain ⟨a,e⟩ := j
  have rt : Scoped (c ∪ r.chart : E.Chart) (tap r.vec) :=
    Scoped.exact_iff.mpr (r.uses_vec.mono Finset.subset_union_right)
  have yy : Scoped (c ∪ r.chart : E.Chart) Y :=
    Scoped.pull ((h.uses.mono Finset.subset_union_left).map₂
      (r.uses_vec.mono Finset.subset_union_right) Prod.mk) _
  have holds : (τ.enlarge r.roots).Holds (c ∪ r.chart) :=
    ⟨h.holds.sound.union (Chart.sound_roots _),
      fun _ m => (h.holds.rows _ m).mono Finset.subset_union_left⟩
  refine le_trans ?_ e.le
  refine ge_of_tendsto ((a.cold.tendsto holds
    (((h.small.mono Finset.subset_union_left).add rt).add yy)).mono_left (fast.horizon_le _)) ?_
  exact (Clock.eventually_ge 0).mono (fun _ hs => h.joint_le r l T hs)

lemma joint (T : Exact (α × z.Ω)) :
    E.tariff (h.medal.reel.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).p (X.stamp 0 + tap r.vec + T.pull (fun ω => (f ω, r.vec ω))) := by
  refine le_trans (div_le_div_of_nonneg_right ?_ E.Z_pos.le) (h.basis_joint r l T)
  have b := (Reel.flight_scripted h.basis id good_zero).cold h.stock
    h.stock.promote.toStock (Kit.rig_ready z).toStock (good_manifest _ _ (T.dil E.D))
  rw [show Prod.map id id = @id (α × z.Ω) from rfl,pull_id] at b
  exact b

omit l

lemma coin : τ.Coin X f h.medal where
  frame := h.frame
  live := h.live
  bound := h.bound
  rate := h.rate
  height := h.height
  joint _ := h.joint

end Mount

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Cash -/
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

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

/-- Final cashout. -/
theorem Good.mint (g : τ.Good X) (l : τ.Live X f) (o : Function.Surjective f) :
    ∀ᶠ d in E.charts, ∃ y, τ.Coin X f y ∧ d.Colors f y :=
  (g.mount l o).mono fun _ ⟨_,h⟩ => ⟨_,h.coin,h.colors⟩

lemma Live.wrap (l : τ.Live X f) : τ.Live X (Env.wrap f) :=
  l.of fun _ _ h => Subtype.ext h

lemma Good.mint_range (g : τ.Good X) (l : τ.Live X f) :
    ∀ᶠ d in E.charts, ∃ y, τ.Coin X (wrap f) y ∧ d.Colors (wrap f) y :=
  g.mint l.wrap (wrap_onto _)

lemma Good.H_wrap (g : τ.Good X) (l : τ.Live X f) :
    τ.H X (wrap f) = τ.H X f :=
  le_antisymm (g.H_mono l (fun _ _ e => Subtype.ext e))
    (g.H_mono l.wrap (fun _ _ e => congrArg Subtype.val e))

namespace Coin

variable {x : Station E.C α} (h : τ.Coin X f x)
include h

lemma H_le {F : Type} (k : α → F) :
    x.reel.H k * (E.D / E.Z) ≤ τ.H X (k ∘ f) := by
  rw [← tariff_tap x.ready.toStock]
  exact h.bound (.exact 1 k)

lemma Q_le (T : Exact α) :
    (E.single x).Q none 0 (T.dil E.D) / E.Z ≤ τ.p (X.stamp 0 + T.pull f) :=
  (div_le_div_of_nonneg_right (Kit.Q_single_cold _ _).le E.Z_pos.le).trans (h.bound _)

lemma H_roster {z : Ctx E.flow} (r : E.Roster z) (l : Disjoint τ.roots r.roots)
    {F : Type} (k : α × z.Ω → F) :
    (x.reel.prod (Kit.rig z 0)).H k * (E.D / E.Z) ≤
      (τ.enlarge r.roots).H (X + tap r.vec) (fun w => k (f w, r.vec w)) := by
  rw [← tariff_tap (x.ready.prod (Kit.rig_ready z)).toStock]
  rw [H,Test.add_stamp]
  exact h.joint z r l (.exact 1 k)

lemma H_ctx {z : Ctx E.flow} (r : E.Roster z) (l : Disjoint τ.roots r.roots)
    {F : Type} (k : α × z.Ω → F) :
    ((E.single x).prod z).ent k * (E.D / E.Z) ≤
      (τ.enlarge r.roots).H (X + tap r.vec) (fun w => k (f w, r.vec w)) := by
  have i := (Kit.prod_zero_iso (E.single x) z).trans
    ((Kit.single_iso (E.kit.box x)).prod (.refl _))
  have t := i.H (x.ready.prod (Kit.rig_ready z)).roll k
  rw [Kit.ent_eq]
  exact le_trans (mul_eq_mul_right_iff.mpr (.inl t)).le (h.H_roster r l k)

lemma H_seat {β : Type} {y : Station E.C β} (s : E.Seat y)
    (m : s.root ∉ τ.roots) {F : Type} (k : α × β → F) :
    (x.reel.prod y.reel).H k * (E.D / E.Z) ≤
      (τ.enlarge {s.root}).H (X + tap s.sym) (fun w => k (f w, s.sym w)) := by
  have i := (Reel.Iso.refl x.reel).prod (Kit.single_iso (E.kit.box y))
  rw [← i.H (x.ready.prod y.ready).roll k,← s.roots_roster]
  exact h.H_roster s.roster (by simpa [s.roots_roster]) k

end Coin
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Tint -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Spectrum-carrying option on cash outputs. -/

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

/-- Raw spectral source. -/
abbrev Chart.gallery (c : E.Chart) : Desk E.P c.ctx.Ω :=
  E.kit.box (Kit.rig_ready c.ctx).box

/-- Datum visible in the raw spectral source is carried to this station. -/
def Chart.Casts (c : E.Chart) {α : Type} (f : E.Ω → α) (d : Station E.C α) : Prop :=
  c.gallery.Carries (f ∘ c.emb) (E.kit.box d) id

namespace Chart
variable {α β : Type}

/-- Optional: also carry a second datum to an intermediate station,
where it vanishes spectrally. -/
def Tints (c : E.Chart) (f : E.Ω → α) (ghost : E.Ω → β)
    (d : Station E.C α) : Prop :=
  let pair := fun x => (f x, ghost x)
  ∃ j : Station E.C (Set.range pair), c.Casts (wrap pair) j ∧
    (E.kit.box j).Vanish (fun b => b.val.2) ∧
    (E.kit.box j).Carries (fun b => b.val.1) (E.kit.box d) id

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Cast -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Cash spectral descent. -/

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

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

open Spectrum

variable [WAPI]

lemma Mount.casts (h : τ.Mount c d X f) (e : Estate E.kit) : d.Casts f h.medal := by
  intro v
  have wx := e.watch h.echo.left v
  have wy := h.stock.watches (e.arena v)
  have wz := e.watch h.stock.promote v
  refine World.Carries.trans ?_
    ((h.book.carries wx wy).trans (wy.flight h.stock.promote.toStock wz))
  refine Sees.carries (e.watch d.reel_ready v) wx (g := id) (m := 0) ?_ ?_
  · refine .of_forall fun s => Reel.bare_grows Function.surjective_id ?_
    rw [pull_id,shift_zero]
    exact ⟨0,(add_zero _).symm⟩
  · exact funext fun z => h.uses.emb (d.emb (d.reel.port z))

theorem Good.mint_cast (g : τ.Good X) (e : Estate E.kit)
    (l : τ.Live X f) (o : Function.Surjective f) :
    ∀ᶠ d in E.charts, ∃ y, τ.Coin X f y ∧ d.Colors f y ∧ d.Casts f y :=
  (g.mount l o).mono fun _ ⟨_,h⟩ => ⟨_,h.coin,h.colors,h.casts e⟩

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Refine -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Passing a coin through an extension. -/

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

open Config
variable {α β : Type}

/-- Signal rate inside a station. -/
def value (E : Env) (x : Station E.C α) (g : α → β) :=
  x.reel.H g * (E.D / E.Z)

lemma value_nn (E : Env) (x : Station E.C α) (g : α → β) : 0 ≤ E.value x g :=
  mul_nonneg (x.ready.roll.H_nonneg _) (div_nonneg E.D_pos.le E.Z_pos.le)

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k

lemma value_pair (E : Env) (x : Station E.C α) {γ : Type} (g : α → β) (k : α → γ)
    (j : Function.Injective (fun a => (g a,k a))) :
    E.rate x ≤ E.value x g + E.value x k := by
  rw [rate,value,value,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg E.D_pos.le E.Z_pos.le)
  let b := E.kit.box x
  have t : b.H (fun a => (g a,k a)) ≤ b.H g + b.H k := b.ctx.ent_pair_le ..
  rw [b.H_inj j,Kit.e_eq,Kit.H_eq,Kit.H_eq] at t
  exact t

variable {c : E.Chart} {x : Station E.C α} {f : E.Ω → α} {g : α → β}
variable {y : Reel E.C x.Ω β}

lemma scripted_price (ry : y.Ready) (s : x.reel.Scripted y g)
    {T : Config E.S E.K β} (t : T.Good) :
    y.price .cold T ≤ x.reel.price .cold (pull g T) := by
  obtain ⟨a,h⟩ := s.zero
  have p := h.price s.port x.ready.roll ry.roll .cold t
  simp only [shift_zero,sub_zero] at p
  rwa [add_comm,x.ready.roll.collapse x.ready.ported ((good_pull _).mpr t)] at p

lemma Chart.Colors.post (h : c.Colors f x) (ry : y.Ready) (s : x.reel.Scripted y g) :
    c.Colors (g ∘ f) ry.box where
  uses := h.uses.map _
  cold t := by
    have p := (scripted_price ry s t).trans (h.cold ((good_pull _).mpr t))
    rw [pull_pull] at p
    exact p

namespace Trace
variable {τ : E.Trace} {X : Exact E.Ω}

lemma Coin.value_le (h : τ.Coin X f x) (g : α → β) :
    E.value x g ≤ τ.H X (g ∘ f) := h.H_le g

lemma Coin.post (h : τ.Coin X f x) (ry : y.Ready) (s : x.reel.Scripted y g)
    (ht : ry.ht ≤ x.ready.ht)
    (low : τ.H X (g ∘ f) ≤ E.rate ry.box) :
    τ.Coin X (g ∘ f) ry.box := by
  have b (T : Exact β) : E.tariff y T ≤ τ.p (X.stamp 0 + T.pull (g ∘ f)) := by
    rw [← Test.pull_pull]
    apply le_trans _ (h.bound (T.pull g))

    rw [tariff,tariff,Test.pull_dil,manifest_pull]
    exact div_le_div_of_nonneg_right (scripted_price ry s (good_manifest _ _ _)) E.Z_pos.le
  refine ⟨h.frame,h.live.map _,le_antisymm ?_ low,b,?_,?_⟩
  · change y.H id * _ ≤ _
    rw [← tariff_tap ry.toStock]
    exact b (.exact 1 id)
  · intro z r l T
    have p := h.joint z r l (T.pull (Prod.map g id))
    rw [Test.pull_pull] at p
    refine le_trans ?_ p
    rw [tariff,tariff,Test.pull_dil,manifest_pull]
    exact div_le_div_of_nonneg_right
      (s.cold x.ready.toStock ry.toStock (Kit.rig_ready z).toStock
        (good_manifest _ _ _)) E.Z_pos.le
  · exact fun S => le_trans (add_le_add
      (div_le_div_of_nonneg_right ht E.Z_pos.le) le_rfl) (h.height S)

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Coin -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Config Spectrum LEX LEX.Env Filter

lemma pay_tint [WAPI] {E : Env} {τ : E.Trace} {X : Exact E.Ω} {A B : Type}
    (est : Estate E.kit)
    (g : τ.Good X) {f : E.Ω → A} {v : E.Ω → B}
    (l : τ.Live X f) (t : τ.Live X v)
    (o : Function.Surjective f) :
    ∀ᶠ c in E.charts, ∃ y : Station E.C A,
      E.ht y ≤ (∑ r ∈ τ.roots, r.ht) ∧
      τ.H X (fun u => (f u,v u)) - τ.H X v ≤ E.rate y ∧
      c.Colors f y ∧ c.Tints f v y := by
  let pair := fun u => (f u,v u)
  let h := fun b : Set.range pair => b.val.1
  let k := fun b : Set.range pair => b.val.2
  have oh : Function.Surjective h := .of_comp (show Function.Surjective (h ∘ wrap pair) from o)
  filter_upwards [g.mint_cast est (l.pair t).wrap (wrap_onto pair)] with c
    ⟨x,p,co,ca⟩
  let j := x.ready.residual k
  have sj : x.reel.Scripted (x.reel.residual k) id :=
    Reel.attach_scripted _ good_send
  let r := j.flight oh good_zero
  refine ⟨r.box,?_,?_,(co.post j sj).post r (Reel.flight_scripted _ _ good_zero),?_⟩
  · have b : j.ht ≤ x.ready.ht :=
      sub_le_sub (x.ready.residual_pot k) ((x.ready.residual_ext k).cap x.ready j)
    have e : E.ht x ≤ ∑ r ∈ τ.roots, r.ht := by simpa using p.height ∅
    exact le_trans (div_le_div_of_nonneg_right ((j.short_ht oh).trans b) E.Z_pos.le) e
  · calc
      _ ≤ τ.H X (wrap pair) - E.value x k :=
        sub_le_sub (g.H_mono (l.pair t).wrap (fun _ _ => congrArg Subtype.val)) (p.value_le k)
      _ = E.rate j.box := by
        rw [← p.rate]
        change _ = (x.reel.residual k).e * _
        rw [(x.ready.residual_result k).2,sub_mul]
        rfl
      _ ≤ E.value j.box h + E.value j.box k := E.value_pair j.box h k Subtype.val_injective
      _ = _ := by
        change (x.reel.residual k).H h * _ + (x.reel.residual k).H k * _ =
          ((x.reel.residual k).flight h 0).e * _
        rw [x.ready.residual_trivial,zero_mul,add_zero,(j.flight_result oh good_zero).2]
  · obtain ⟨carry,v⟩ := est.traffic.residual x.ready k
    exact ⟨j.box,(show Desk.Carries .. from ca).trans carry,v,est.traffic.flight j oh good_zero⟩

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Spill_Recede -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow LEX LEX.Env Filter
variable {E : LEX.Env}

private lemma rows (s : List E.Row) (κ : Clock) (h : ∀ i < s.length, κ i = 0) :
    (tapsAt s κ).stamp 0 = tapsAt s κ ∧ feesAt s κ = 0 := by
  induction s generalizing κ with
  | nil => exact ⟨rfl,rfl⟩
  | cons r s ih =>
    specialize ih κ.rest fun i l => h (i+1) (by simpa using l)
    rw [tapsAt,feesAt,show κ.now = 0 from h 0 (by simp), Test.add_stamp,ih.1,ih.2]
    simp

private lemma stamp (c : E.Chart) (A T : Exact E.Ω) :
    c.q none 0 (T + A.stamp 0) ≤ c.q none 0 T := by
  induction A using Test.induction with
  | zero => simp
  | step r S ih =>
    rw [add_comm _ S,Test.add_stamp,← add_assoc]
    apply le_trans _ ih
    rcases r with ⟨d,(_|⟨⟨⟩⟩),f⟩
    simpa using! c.cap none 0 f (T + S.stamp 0) le_rfl

lemma recede {α : Type} {f : E.Ω → α} {b : ℝ}
    (q : ∀ᶠ c in E.charts, ∃ z : ℝ, c.inc none 0 z (LEX.Env.tap f 1) ≤ b)
    {τ : E.Trace} {X : Exact E.Ω}
    (g : τ.Good X) (h : τ.Live X f) :
    τ.H X f ≤ b := by
  let T := X.stamp 0 + LEX.Env.tap f 1
  have m : τ.Good T := g.read h 1
  obtain ⟨c,⟨z,u⟩,lim,base⟩ := (q.and (m.cold.limit.and m.cold.base)).exists
  let κ : Clock := fun i => if i = τ.rows.length + 1 then z else 0
  have step : τ.bill c none T κ ≤ b := by
    obtain ⟨a,d⟩ := rows τ.rows κ (fun _ l => ite_eq_right (by omega))
    rw [Trace.bill,Trace.fee,Trace.credit,show τ.w κ = 0 from ite_eq_right (by omega),
      show τ.z κ = z from ite_eq_left rfl, d, zero_mul, zero_add, sub_zero, add_zero]
    apply le_trans _ u
    simp only [Chart.inc,T,mul_zero,neg_zero,Trace.frozen]
    have v := stamp c (tapsAt τ.rows κ + X) (c.lead 0 z + LEX.Env.tap f 1)
    rw [Test.add_stamp,a] at v
    simpa [add_assoc,add_comm,add_left_comm] using v

  suffices τ.q none T ≤ 0 + b by simpa using! this
  apply le_of_tendsto_of_tendsto lim ((base.comp (τ.far_sub κ)).add_const b)
  refine .of_forall fun y => ?_
  have k : (T.stamp 0).Stitch T T := by simpa using T.stitch_dil 0 1
  exact (sub_add_cancel y κ ▸ τ.bill_stitch c none k (y-κ) κ).trans (add_le_add le_rfl step)

variable {c : E.Chart} {z : ℝ}

private lemma recede_spot (g : c.Sound) (hz : 0 ≤ z)
    (T : Exact E.Ω) (s : Finset E.Spot) (m : s ⊆ c) :
    c.q none 0 (T + ∑ p ∈ s, p.lead 0 z) ≤ c.q none 0 T + ∑ p ∈ s, p.tax 0 z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s n ih =>
    have hp : p ∈ c := m (by simp)
    let X := T + ∑ a ∈ s, a.lead 0 z
    rw [Finset.sum_insert n,Finset.sum_insert n, add_comm (p.lead ..),add_comm (p.tax ..),← add_assoc,← add_assoc]
    refine le_trans ?_ (add_le_add (ih ((Finset.subset_insert ..).trans m)) le_rfl)
    change c.q none 0 (X + p.lead 0 z) ≤ c.q none 0 X + p.tax 0 z
    cases p with
    | root r => simpa [Spot.lead,Spot.tax] using c.cap none 0 r.sym X le_rfl
    | key a =>
      obtain ⟨l,u⟩ := g a hp
      have cap : c.e a.res ≤ a.e :=
        mul_le_mul_of_nonneg_right (l.capacity c u hp) (div_pos E.D_pos E.Z_pos).le
      apply (c.cap none 0 a.res X hz).trans
      simpa [Spot.tax] using mul_le_mul_of_nonneg_left cap hz

lemma recede_key {α : Type} {f : E.Ω → α} {b : ℝ}
    (q : ∀ᶠ c in E.charts, ∃ a : E.Key, Spot.key a ∈ c ∧ ∃ z : ℝ, 0 ≤ z ∧
      c.ctx.Q none 0 (Test.exact 1 (f ∘ c.emb) + Test.exact z (a.res ∘ c.emb)) ≤
        b + z * (E.pad a.kind).reel.e)
    {τ : E.Trace} {X : Exact E.Ω}
    (g : τ.Good X) (h : τ.Live X f) :
    τ.H X f ≤ b * (E.D / E.Z) := by
  classical
  refine recede ?_ g h
  filter_upwards [q, eventually_sound] with c hc m
  obtain ⟨a,n,z,hz,j⟩ := hc
  have cost : c.q none 0 (LEX.Env.tap f 1 + LEX.Env.tap a.res z) ≤
      b * (E.D / E.Z) + (Spot.key a).tax 0 z := by
    rw [Chart.q, mul_zero, ← Test.pull_dil]
    have e := Kit.cold_scale c.ctx 0 ((LEX.Env.tap f 1 + LEX.Env.tap a.res z).pull c.emb) E.D_pos.le
    rw [smul_zero] at e
    rw [← Test.dil] at e
    change c.ctx.Q none 0 _ / _ ≤ _
    rw [e,Test.add_pull,Test.exact_pull,Test.exact_pull]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j E.D_pos.le) E.Z_pos.le).trans ?_
    change _ ≤ _ + (z + 2 * 0) * ((E.pad a.kind).reel.e * (E.D/E.Z))
    exact le_of_eq (by ring)
  refine ⟨z,?_⟩
  have k := (recede_spot m hz (LEX.Env.tap f 1 + (Spot.key a).lead 0 z)
    _ (Finset.erase_subset (Spot.key a) c)).trans (add_le_add cost le_rfl)
  rw [add_assoc, Finset.add_sum_erase _ _ n, add_assoc, Finset.add_sum_erase _ _ n, add_comm (LEX.Env.tap f 1)] at k
  simpa [Chart.inc, Chart.lead, Chart.tax, sub_le_iff_le_add] using k

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Raw_Product -/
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

variable {β : Type}

abbrev prodSt (x : Station C α) (y : Station C β) : Station C (α × β) :=
  (x.ready.prod y.ready).box

abbrev rigSt {K : Type} [Field K] [NumberField K] {S : Scene} {C : Costs S K}
    {k : Kit C} (c : Flow.Ctx k.flow) : Station C c.Ω :=
  (Kit.rig_ready c).box

variable (a) (x : Station C α) (y : Station C β)

lemma solo_iso {e E} (i : x.reel.Iso y.reel e E) (f : β → A) (p) :
    solo x a (f ∘ e) p = solo y a f p := by
  unfold solo tap
  rw [← pull_record]
  exact i.price y.ready.roll _ good_record

lemma hue_iso {e E} (i : x.reel.Iso y.reel e E) (f : β → A) :
    Hue a x k (f ∘ e) ↔ Hue a y k f := by
  unfold Hue
  simp_rw [solo_iso a x y i]

lemma solo_fst (f : α → A) (p) :
    solo (prodSt x y) a (f ∘ Prod.fst) p = solo x a f p := by
  have h := x.ready.roll.price_prod y.ready.roll .cold
    (good_record (p := here a p) (f := f)) good_zero
  rwa [Config.prod,map_zero,pull_record,add_zero,y.ready.roll.cold_zero,add_zero] at h

lemma solo_snd (f : β → A) (p) :
    solo (prodSt x y) a (f ∘ Prod.snd) p = solo y a f p := by
  have h := x.ready.roll.price_prod y.ready.roll .cold good_zero
    (good_record (p := here a p) (f := f))
  rwa [Config.prod,map_zero,pull_record,zero_add,x.ready.roll.cold_zero,zero_add] at h

lemma hue_fst (f : α → A) :
    Hue a (prodSt x y) k (f ∘ Prod.fst) ↔ Hue a x k f := by
  simp_rw [Hue,solo_fst]

lemma hue_snd (f : β → A) :
    Hue a (prodSt x y) k (f ∘ Prod.snd) ↔ Hue a y k f := by
  simp_rw [Hue,solo_snd]

variable {I : Type} [Fintype I] {T : I → Type}

abbrev piSt (x : ∀ i, Station C (T i)) : Station C (∀ i, T i) :=
  (Reel.Ready.pi fun i => (x i).ready).box

lemma solo_pi (x : ∀ i, Station C (T i)) (i : I) (f : T i → A) (p) :
    solo (piSt x) a (fun y => f (y i)) p = solo (x i) a f p := by
  let u : ∀ j, Config S K (T j) := Pi.single i (tap a f p)
  have h := Reel.price_pi (fun i => (x i).ready.roll) .cold (T := u) (fun j => by
    by_cases h : j = i
    · subst j
      simp [u,tap]
    · simp [u,h])
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i,
    show u i = record (here a p) f from Pi.single_eq_same ..,pull_record] at h
  · exact h
  · intro j _ hj
    simpa [u,hj] using (x j).ready.roll.cold_zero
  · simp
  · intro j _ hj
    simp [u,hj]
  · simp

lemma hue_pi (x : ∀ i, Station C (T i)) (i : I) (f : T i → A) :
    Hue a (piSt x) k (fun y => f (y i)) ↔ Hue a (x i) k f := by
  simp_rw [Hue,solo_pi]

variable {kit : Kit C} (c d : Flow.Ctx kit.flow)

lemma hue_rename (r : c.Rename d) (f : d.Ω → A) :
    Hue a (rigSt c) k (f ∘ r.send) ↔ Hue a (rigSt d) k f :=
  hue_iso a (rigSt c) (rigSt d) (r.iso 0) f

lemma hue_prod (f : c.Ω × d.Ω → A) :
    Hue a (rigSt (c.prod d)) k f ↔ Hue a (prodSt (rigSt c) (rigSt d)) k f :=
  hue_iso a (rigSt (c.prod d)) (prodSt (rigSt c) (rigSt d)) (Kit.prod_zero_iso c d) f

lemma hue_sym (i) (f : kit.flow.Sym (c.desk i) → A) :
    Hue a (rigSt c) k (f ∘ c.sym i) ↔ Hue a (Kit.item c i) k f :=
  (hue_iso a (rigSt c) (piSt (Kit.item c)) (Kit.rig_zero_iso c)
    (fun z => f (z i))).trans (hue_pi ..)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Vertical -/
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

omit [NumberField K] in
lemma tap_vert (a : Chart S ι) (f : α → A) (d : ℝ) :
    tap (K := K) a f (d • coord none) = send d f := by
  rw [tap,here_vertical]

lemma solo_down (a : Chart S ι) (x : Station C α) (f : α → A)
    {d : ℝ} (hd : d ≤ 0) : solo x a f (d • coord none) = 0 := by
  rw [solo,tap_vert, ← x.ready.roll.cold_zero,
    ← zero_add (send ..)]
  exact x.ready.roll.record_free _ good_zero
    ((x.ready.anchor hd).mono fun _ h => (h.mono (fun _ _ => congrArg f)).add)

lemma Offer.down {e d : ℝ} (h : Knows b u a f (e • coord none)) (le : d ≤ e) :
    Knows b u a f (d • coord none) :=
  (h.copy _).weaken (by
    rw [← sub_smul d e (coord (ι := ι) none), solo_down _ _ _ (sub_nonpos.mpr le), add_zero])

open Flow (Test Read Ctx)
open scoped NumberField

/-- Passage from the raw angular calculus to pressure test prices. -/
lemma vertical {k : Kit C} (c : Ctx k.flow) (a : Chart S ι) (s : ℝ)
    (v : Option (FinPlace K)) (X Y : Exact c.Ω)
    (h : ∀ (b : Booth C c.Ω) (_ : b.x = (Kit.rig_ready c).box) (u : Config S K c.Ω),
      (∀ r ∈ Y, Knows b u a r.fn ((r.depth - s) • coord none)) →
      ∀ r ∈ X, Knows b u a r.fn ((r.depth - s) • coord none))
    (T : Test (ports S v) c.Ω) :
    c.Q v (fun _ => s) (widen (Y + X) + T) ≤ c.Q v (fun _ => s) (widen Y + T) := by
  let b : Booth C c.Ω := ⟨(Kit.rig_ready c).box,v,k.lab v,T.shift (-s)⟩
  let u := manifest S K (Y.shift (-s))
  have hk := h b rfl u (by
    rintro ⟨d,_|l,f⟩ m
    · unfold Knows
      rw [tap_vert]
      apply Offer.read
      apply manifest_holds
      unfold Test.shift
      rw [Test.mem_retime]
      exact ⟨.exact d f,m,rfl⟩
    · exact l.elim)
  have o : Offer b u (manifest S K (X.shift (-s))) 0 := by
    clear h
    induction X using test_cases with
    | zero => simpa using (@Offer.zero _ _ _ _ _ _ b u)
    | add X X' i j =>
      simp only [Test.add_shift,map_add]
      simp [or_imp, forall_and] at hk
      simpa using (i hk.1).add (j hk.2)
    | exact d f =>
      rw [Test.exact_shift,manifest_exact, ← tap_vert a]
      exact hk (.exact d f) (by simp)
    | probe _ l => exact l.elim
  have law := k.flow_laws
  have e (Z : Exact c.Ω) :
      c.Q v (fun _ => s) (widen Z + T) =
        b.q (manifest S K (Z.shift (-s))) - b.R.price (flavor v) 0 := by
    rw [← c.Q_shift _ _ _ (-s),Test.add_shift,Test.widen_shift,
      show (fun _ : c.I => s + -s) = (0 : c.I → ℝ) by ext; simp]
    exact b.pay_vertical (Z.shift (-s))
  rw [e,e,Test.add_shift,map_add]
  exact sub_le_sub_right (by simpa using o.cost (good_manifest _ _ _)) _

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Studio -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Wind
open Filter

/-- Pressure Kit with an angular chart and normalization units. -/
structure Studio (ι : Type) [Fintype ι] where
  K : Type
  [field : Field K]
  [num : NumberField K]
  S : Scene
  C : Config.Costs S K
  kit : Kit C
  a : Chart S ι
  D : ℝ
  D_pos : 0 < D
  Z : ℝ
  Z_pos : 0 < Z

instance {ι : Type} [Fintype ι] (x : Studio ι) : Field x.K := x.field
instance {ι : Type} [Fintype ι] (x : Studio ι) : NumberField x.K := x.num

variable {ι : Type} [Fintype ι]

namespace Studio

structure Kind (ι : Type) [Fintype ι] where
  m : ℕ
  [ne : NeZero m]
  l : Sector ι
  r : Sector ι

instance {ι : Type} [Fintype ι] (x : Kind ι) : NeZero x.m := x.ne

variable (E : Studio ι)

/-- LEX environment for angular calculus. Menu of split declarations
by sum in a cyclic group; fresh pads on a pair of sectors.
The Key.Legal price-test will certify these for arguments typed
on a sector segmented into the pair. -/
abbrev lex : LEX.Env where
  K := E.K
  S := E.S
  C := E.C
  kit := E.kit
  D := E.D
  D_pos := E.D_pos
  Z := E.Z
  Z_pos := E.Z_pos
  Kind := Kind ι
  Arg k := ZMod k.m
  Pad k := ZMod k.m × ZMod k.m
  pad k := ((sectorReady E.C E.a k.l (ZMod k.m)).prod (sectorReady E.C E.a k.r (ZMod k.m))).box
  Out k := ZMod k.m
  residual _ x p := x - p.1 - p.2

abbrev Ω := E.lex.Ω

end Studio

abbrev gallery {E : LEX.Env} (c : E.Chart) : Station E.C c.ctx.Ω :=
  (Kit.rig_ready c.ctx).box

/-- Sector type in the universal product. -/
structure Typed {E : Studio ι} {A : Type} (K : Sector ι) (f : E.Ω → A) : Prop where
  on_ : LEX.Env.On Set.univ f
  hue : ∀ᶠ c in E.lex.charts, Hue E.a (gallery c) K (f ∘ c.emb)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Typed -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env Filter
variable {x : E.Ω → A} {y : E.Ω → B} {k l : Sector ι}

namespace Typed

lemma mono (h : Typed k x) (le : k ≤ l) : Typed l x :=
  ⟨h.on_, h.hue.mono fun _ m => m.mono le⟩

lemma by_eq (h : Typed k x) (e : ∀ u v, x u = x v → y u = y v) : Typed k y :=
  ⟨h.on_.of e, h.hue.mono fun _ m => m.by_eq (fun _ _ => e _ _)⟩

lemma map (h : Typed k x) (f : A → B) : Typed k (fun u => f (x u)) :=
  h.by_eq fun _ _ => congrArg f

lemma constant (a : A) : Typed k (fun _ : E.Ω => a) :=
  ⟨.const _, .of_forall fun _ => .const fun _ _ => rfl⟩

lemma const (e : ∀ u v, x u = x v) : Typed k x :=
  (constant ()).by_eq fun u v _ => e u v

lemma pair (h : Typed k x) (j : Typed k y) : Typed k (fun u => (x u,y u)) := by
  refine ⟨h.on_.map₂ j.on_ Prod.mk,?_⟩
  filter_upwards [h.hue,j.hue] with c h j
  exact h.by_pair j fun _ _ => congrArg₂ Prod.mk

lemma by_pair {z : E.Ω → D} (h : Typed k x) (j : Typed k y)
    (e : ∀ u v, x u = x v → y u = y v → z u = z v) : Typed k z :=
  (h.pair j).by_eq fun _ _ g => e _ _ (congrArg Prod.fst g) (congrArg Prod.snd g)

lemma zero [Zero A] : Typed k (0 : E.Ω → A) := constant 0

lemma neg [Neg A] (h : Typed k x) : Typed k (-x) := h.map _

lemma add [Add A] {y : E.Ω → A} (h : Typed k x) (j : Typed k y) : Typed k (x + y) :=
  h.by_pair j fun _ _ => congrArg₂ (·+·)

lemma sub [Sub A] {y : E.Ω → A} (h : Typed k x) (j : Typed k y) : Typed k (x - y) :=
  h.by_pair j fun _ _ => congrArg₂ (·-·)

lemma mul [Mul A] {y : E.Ω → A} (h : Typed k x) (j : Typed k y) : Typed k (x * y) :=
  h.by_pair j fun _ _ => congrArg₂ (·*·)

lemma sum {I : Type} [AddCommMonoid A] {s : Finset I} {x : I → E.Ω → A}
    (h : ∀ i ∈ s, Typed k (x i)) : Typed k (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma tuple {I : Type} [Finite I] {V : I → Type} (x : ∀ i, E.Ω → V i)
    (h : ∀ i, Typed k (x i)) : Typed k (fun u i => x i u) := by
  refine ⟨On.pi (fun i => (h i).on_), ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (h i).hue)] with c g
  exact Hue.pi g

lemma pi {I : Type} [Finite I] {V : I → Type} {x : E.Ω → ∀ i, V i}
    (h : ∀ i, Typed k (fun u => x u i)) : Typed k x :=
  tuple (fun i u => x u i) h

end Typed

section Transfer
variable {F : LEX.Env} {c d : F.Chart}

private lemma hue_union [DecidableEq F.Spot] (a : Wind.Chart F.S ι)
    {x : F.Ω → A} (g : Disjoint c d) (m : Uses c x) :
    Hue a (gallery (c ∪ d)) k (x ∘ LEX.Env.Chart.emb (c ∪ d)) ↔
    Hue a (gallery c) k (x ∘ c.emb) := by
  have e : (x ∘ LEX.Env.Chart.emb (c ∪ d)) ∘ (LEX.Env.Chart.join g).send =
      (x ∘ c.emb) ∘ Prod.fst := by
    rw [← LEX.Env.Chart.join_fst g]
    exact funext fun z => (m.emb _).symm
  apply ((hue_rename a (c.ctx.prod d.ctx) (LEX.Env.Chart.ctx (c ∪ d))
    (LEX.Env.Chart.join g) (x ∘ LEX.Env.Chart.emb (c ∪ d))).symm).trans
  rw [e]
  exact (hue_prod a c.ctx d.ctx ((x ∘ c.emb) ∘ Prod.fst)).trans
    (hue_fst a (gallery c) (gallery d) (x ∘ c.emb))

lemma hue_superset (a : Wind.Chart F.S ι)
    {x : F.Ω → A} (m : Uses c x) (s : c ⊆ d) :
    Hue a (gallery d) k (x ∘ d.emb) ↔ Hue a (gallery c) k (x ∘ c.emb) := by
  classical
  rw [← Finset.union_sdiff_of_subset s]
  exact hue_union a Finset.disjoint_sdiff m

end Transfer

lemma Typed.every {c : E.lex.Chart} (h : Typed k x) (m : Uses c x) :
    Hue E.a (gallery c) k (x ∘ c.emb) := by
  classical
  obtain ⟨d,m',j⟩ := (h.on_.charts.and h.hue).exists
  exact (hue_superset _ m (Finset.subset_union_left (s₂ := d))).mp
    ((hue_superset _ m' Finset.subset_union_right).mpr j)

lemma hue_spot {F : LEX.Env} {c : F.Chart} {p : F.Spot}
    (a : Wind.Chart F.S ι) (m : p ∈ c) (f : p.Sym → A) :
    Hue a (gallery c) k ((f ∘ p.sym) ∘ c.emb) ↔ Hue a p.st k f := by
  rw [show (f ∘ p.sym) ∘ c.emb = f ∘ c.ctx.sym ⟨p,m⟩ from
    funext fun z => congrArg f (LEX.Env.Chart.emb_at m z)]
  exact hue_sym a c.ctx ⟨p,m⟩ f

lemma Typed.spot {p : E.lex.Spot} (g : ∀ᶠ c in E.lex.charts, p ∈ c)
    {f : p.Sym → A} (h : Hue E.a p.st k f) :
    Typed k (f ∘ p.sym) := by
  refine ⟨On.iff_canvas.mpr ?_, g.mono (fun _ m => (hue_spot _ m f).mpr h)⟩
  rw [canvas_univ]
  exact g.mono fun _ m => (Uses.spot m).map f

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Inherit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α β A B : Type} {ι : Type} [Fintype ι]
variable {a : Chart S ι} {k : Sector ι} {x : Station C α} {y : Station C β}

lemma Hue.lower (f : α → β) {g : β → A} (h : Hue a x k (g ∘ f))
    (j : ∀ T : Config S K β, T.Good →
      y.reel.price .cold T ≤ x.reel.price .cold (pull f T)) :
    Hue a y k g := by
  intro p hp
  apply le_antisymm _ (solo_nonneg ..)
  refine (j _ good_record).trans ?_
  rw [pull_record]
  exact (h p hp).le

lemma Typed.tint {E : Studio ι} {f : E.Ω → α} {g : α → A}
    {c : E.lex.Chart} {d : Station E.C α}
    (h : Typed k (g ∘ f)) (j : c.Colors f d) :
    Hue E.a d k g :=
  Hue.lower (f ∘ c.emb) (h.every (j.uses.map g)) fun _ => j.cold

open Reel

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {u : Reel C Ω α} {v : Reel C Ω β} {f : α → β}

def Colder (u : Reel C Ω α) (v : Reel C Ω β) (f : α → β) : Prop :=
  ∀ T : Config S K β, T.Good → v.price .cold T ≤ u.price .cold (pull f T)

lemma colder_script (hu : u.Stock) (hv : v.Stock) (b : Scripted u v f) : Colder u v f := by
  obtain ⟨T,m⟩ := b.zero
  intro U g
  refine (m.price b.port hu.roll hv.roll .cold g).trans ?_
  simp only [shift_zero, sub_zero]
  rw [add_comm, hu.roll.collapse hu.ported ((good_pull _).mpr g)]

lemma colder_attach (hu : u.Stock) {T : Config S K α} (g : T.Good) :
    Colder u (u.attach T) id :=
  colder_script hu (hu.attach g) (attach_scripted _ g)

lemma colder_flight (hu : u.Stock) (hf : Function.Surjective f)
    {T : Config S K α} (g : T.Good) :
    Colder u (u.flight f T) f :=
  colder_script hu (hu.flight hf g).toStock (flight_scripted _ f g)

lemma Hue.flight {g : β → A} (h : Hue a x k (g ∘ f)) (hf : Function.Surjective f)
    {T : Config S K α} (j : T.Good) :
    Hue a (x.ready.flight hf j).box k g :=
  h.lower f (colder_flight x.ready.toStock hf j)

lemma Hue.residual (f : α → β) {g : α → A} (h : Hue a x k g) :
    Hue a (x.ready.residual f).box k g :=
  Hue.lower id h (colder_attach x.ready.toStock good_send)

/-- Explicit station image. -/
abbrev imageSt (x : Station C α) (f : α → β) : Station C (Set.range f) :=
  (x.ready.flight (Set.rangeFactorization_surjective (f := f)) good_zero).box

lemma Hue.image (f : α → β) {g : Set.range f → A} (h : Hue a x k (g ∘ Set.rangeFactorization f)) :
    Hue a (imageSt x f) k g :=
  h.flight Set.rangeFactorization_surjective good_zero

lemma imageSt_spec {kit : Kit C} (tr : kit.Traffic) (x : Station C α) (f : α → β) :
    Image (kit.box x) f (kit.box (imageSt x f)) := by
  -- construction from RC Grading
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  let r := x.ready.flight s good_zero
  refine ⟨(tr.flight x.ready s good_zero).comp Subtype.val,
    (kit.dom_of_extension x.ready r (x.ready.flight_ext s good_zero)).comp Subtype.val,
    ?_,?_⟩
  · exact (kit.desk_e r).trans (((x.ready.flight_result s good_zero).2.trans
      (Reel.H_range f)).trans (kit.desk_H x.ready f).symm)
  · exact (kit.desk_ht r).le.trans ((x.ready.short_ht s).trans (kit.desk_ht x.ready).ge)

lemma Hue.output {A B} {n : ℕ} {f : α → A} (y : Station C β)
    (hf : Function.Surjective f)
    {T : Config S K ((Fin n → α) × β)} (hT : T.Good)
    {g : A → B} (q : Hue a x k (g ∘ f)) (i : Fin n) :
    Hue a (x.ready.output_ready hf y.ready hT).box k (fun z => g (z i)) :=
  let copies := piSt (fun _ : Fin n => x)
  Hue.flight (x := prodSt copies y) (f := senders n f) (g := fun z => g (z i))
    ((hue_fst a copies y (fun z => (g ∘ f) (z i))).mpr ((hue_pi a _ i _).mpr q))
    (y.ready.senders_onto hf) hT

open Kit

-- Refines Traffic.block in OAI.NumberTheory.RankCircuits.DeskTheory.Grading.
lemma colored_block (a : Chart S ι) {kit : Kit C} (tr : kit.Traffic)
    {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
    (hx : x.Ready) (f : α → β) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : Block (kit.desk hx) f (hx.rate f) ε,
      ∀ (i : b.I) {A : Type} {k} (g : Set.range f → A),
      Hue a hx.box k (g ∘ Set.rangeFactorization f) →
      Hue a (st b.y) k (fun z => g (z i)) := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  obtain ⟨n,z,T,hT,hn,h⟩ := hx.factory s ε hε
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨{
    I := Fin n
    y := kit.desk (hx.output_ready s z.st.ready hT)
    carry := fun i => (kit.output_carry hx s z.st.ready hT tr i).comp Subtype.val
    dom := kit.output_dom hx s z.st.ready hT
    e := ?_
    ht := ?_ }, (fun i _ _ _ q => q.output z.st s hT i)⟩
  · rw [desk_e,desk_H,Fintype.card_fin,hx.output_e s z.st.ready hT,Reel.H_range]
  · rw [desk_ht,Fintype.card_fin,← hx.rate_range]
    exact h

lemma Hue.upgrade {T : Config S K α} {g : α → A}
    (h : Hue a x k g) (j : T.Good) :
    Hue a (x.ready.upgrade j).box k g := by
  refine Hue.lower id h fun U m => ?_
  rw [Config.pull_id]
  exact x.ready.upgrade_na (by constructor) j m

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Realm -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory Wind
open Filter

/-- Temperature profile. The argument is a variable depth of a common floor. -/
abbrev Temp (ι : Type) [Fintype ι] := ℝ → Face ι

variable {ι : Type} [Fintype ι]

def vert (d : ℝ) : Temp ι := fun _ => d • coord none

@[simp] lemma vert_dir (d r : ℝ) (s : Slope ι) :
    vert d r (dir s) = d := by simp [vert]

/-- Angular deduction rules. Sound for deriving free price discounts.
All signals available at a common (variable-depth) floor.
Use `R.Held x d` for vertical taps, `R.Has X` for tests, `R.Holds x p` in general. -/
structure Realm (E : Studio ι) where
  Holds {A : Type} : (E.Ω → A) → Temp ι → Prop
  ground {A : Type} (x : E.Ω → A) : Holds x (fun d => vert d d)
  move {A : Type} {x : E.Ω → A} {p q : Temp ι} {k : Sector ι} :
    Holds x p → Typed k x → (∀ d s, s ∈ k → q d (dir s) ≤ p d (dir s)) → Holds x q
  down {A : Type} {x : E.Ω → A} {a b : ℝ} :
    Holds x (vert a) → b ≤ a → Holds x (vert b)
  read {A : Type} {x : E.Ω → A} {p : Temp ι}
      {I : Type} [Finite I] {B : I → Type} (y : ∀ i, E.Ω → B i) :
    (∀ i, Holds (y i) p) →
    (∀ u v, (∀ i, y i u = y i v) → x u = x v) → Holds x p
  pivot {A : Type} [AddCommGroup A] {x y : E.Ω → A} {p : Temp ι} {k l : Sector ι}
      (f : Face ι) (ne : f ≠ 0) :
    Typed k x → Typed l y →
    (∀ s ∈ k, f (dir s) ≤ 0) → (∀ s ∈ l, 0 ≤ f (dir s)) →
    Holds (x + y) p → Holds x p
  key (a : E.lex.Key) (mem : ∀ᶠ c in E.lex.charts, LEX.Env.Spot.key a ∈ c) (d : ℝ → ℝ) :
    Holds a.res (fun s => vert (d s) s)

variable {E : Studio ι} {R : Realm E} {A B D : Type} {x : E.Ω → A} {p q : Temp ι}

/-- Transparent signal (free at arbitrary angular sites). -/
def Black (x : E.Ω → A) : Prop :=
  ∀ (R : Realm E) (p : Temp ι), R.Holds x p

/-- Agreement in transparent algebra. -/
def Agree [Sub A] (x y : E.Ω → A) : Prop :=
  Black (x - y)

namespace Realm

abbrev Held (R : Realm E) (x : E.Ω → A) (d : ℝ) := R.Holds x (vert d)

def Has (R : Realm E) (X : Exact E.Ω) : Prop :=
  ∀ r ∈ X, R.Held r.fn r.depth

namespace Holds

lemma move {k : Sector ι} (h : R.Holds x p) (t : Typed k x)
    (le : ∀ d s, s ∈ k → q d (dir s) ≤ p d (dir s)) : R.Holds x q :=
  R.move h t le

lemma down {a b : ℝ} (h : R.Held x a) (le : b ≤ a) : R.Held x b := R.down h le

lemma const (e : ∀ u v, x u = x v) : R.Holds x p :=
  R.read (B := fun _ : Empty => Unit) (fun _ _ => ()) (fun i => i.elim)
    fun u v _ => e u v

lemma constant (a : A) : R.Holds (fun _ => a) p := const fun _ _ => rfl

lemma zero [Zero A] : R.Holds (0 : E.Ω → A) p := constant 0

variable {y : E.Ω → B}

lemma by_eq (h : R.Holds x p) (e : ∀ u v, x u = x v → y u = y v) : R.Holds y p :=
  R.read (B := fun _ : Unit => A) (fun _ => x) (fun _ => h) fun u v t => e u v (t ())

lemma map (h : R.Holds x p) (f : A → B) : R.Holds (fun u => f (x u)) p :=
  h.by_eq fun _ _ => congrArg f

lemma by_pair {z : E.Ω → D} (h : R.Holds x p) (j : R.Holds y p)
    (e : ∀ u v, x u = x v → y u = y v → z u = z v) : R.Holds z p :=
  R.read (B := fun | false => A | true => B)
    (fun | false => x | true => y)
    (fun | false => h | true => j)
    fun u v t => e u v (t false) (t true)

lemma pair (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (fun u => (x u, y u)) p :=
  h.by_pair j fun _ _ => congrArg₂ Prod.mk

lemma neg [Neg A] (h : R.Holds x p) : R.Holds (-x) p := h.map _

lemma add [Add A] {y : E.Ω → A} (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (x + y) p :=
  h.by_pair j fun _ _ => congrArg₂ (·+·)

lemma sub [Sub A] {y : E.Ω → A} (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (x - y) p :=
  h.by_pair j fun _ _ => congrArg₂ (·-·)

lemma mul [Mul A] {y : E.Ω → A} (h : R.Holds x p) (j : R.Holds y p) :
    R.Holds (x * y) p :=
  h.by_pair j fun _ _ => congrArg₂ (·*·)

lemma pi {I : Type} [Finite I] {V : I → Type} {z : E.Ω → ∀ i, V i}
    (h : ∀ i, R.Holds (fun u => z u i) p) : R.Holds z p :=
  R.read _ h fun _ _ => funext

lemma sum {I : Type} [AddCommMonoid A] {s : Finset I} {z : I → E.Ω → A}
    (h : ∀ i ∈ s, R.Holds (z i) p) : R.Holds (∑ i ∈ s, z i) p :=
  Finset.sum_induction z (R.Holds · p) (fun _ _ => add) zero h

end Holds

variable {X Y : Exact E.Ω}

@[simp] lemma has_tap (d) : R.Has (.exact d x) ↔ R.Held x d := by simp [Has, Flow.Read.exact]
@[simp] lemma has_add : R.Has (X + Y) ↔ R.Has X ∧ R.Has Y := by simp [Has, or_imp, forall_and]
@[simp] lemma has_zero : R.Has 0 := by simp [Has]
@[simp] lemma has_sum {I : Type} {s : Finset I} {z : I → Exact E.Ω} :
    R.Has (∑ i ∈ s, z i) ↔ ∀ i ∈ s, R.Has (z i) := by
  classical induction s using Finset.induction_on <;> simp [*]

end Realm

namespace Black
lemma const (e : ∀ u v, x u = x v) : Black x := fun _ _ => .const e

lemma zero [Zero A] : Black (0 : E.Ω → A) := const fun _ _ => rfl

lemma map (h : Black x) (f : A → B) : Black (fun u => f (x u)) :=
  fun _ _ => (h ..).map _

lemma add [Add A] {y : E.Ω → A} (h : Black x) (j : Black y) : Black (x+y) :=
  fun _ _ => (h ..).add (j ..)

lemma sub [Sub A] {y : E.Ω → A} (h : Black x) (j : Black y) : Black (x-y) :=
  fun _ _ => (h ..).sub (j ..)
end Black

namespace Agree
variable [AddCommGroup A] {y z : E.Ω → A}

@[simp] lemma refl (x : E.Ω → A) : Agree x x := by simp [Agree, Black.zero]

lemma of_eq (h : x = y) : Agree x y := by rw [h]; exact Agree.refl y

lemma symm (h : Agree x y) : Agree y x := fun _ _ => by
  simpa using (h ..).neg

lemma trans (h : Agree x y) (j : Agree y z) : Agree x z := fun _ _ => by
  simpa using (h ..).add (j ..)

instance : Trans Agree Agree (Agree (E := E) (A := A)) := ⟨trans⟩

lemma holds (h : Agree x y) (j : R.Holds x p) : R.Holds y p := by
  simpa using j.sub (h R p)

lemma black (h : Agree x y) (j : Black x) : Black y := fun _ _ => h.holds (j ..)

lemma neg (h : Agree x y) : Agree (-x) (-y) := fun _ _ => by
  simpa [sub_eq_add_neg, add_comm] using h.symm ..

lemma add {w : E.Ω → A} (h : Agree x y) (j : Agree z w) :
    Agree (x+z) (y+w) := fun _ _ => by
  rw [add_sub_add_comm]
  exact (h ..).add (j ..)

lemma sub {w : E.Ω → A} (h : Agree x y) (j : Agree z w) :
    Agree (x-z) (y-w) := by simpa [sub_eq_add_neg] using h.add j.neg

lemma map [AddCommGroup B] {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (h : Agree x y) (f : F) :
    Agree (fun u => f (x u)) (fun u => f (y u)) := fun _ _ =>
  (h ..).by_eq fun u v e => by simpa using congrArg f e

lemma sum {I : Type} {s : Finset I} {x y : I → E.Ω → A}
    (h : ∀ i ∈ s, Agree (x i) (y i)) :
    Agree (∑ i ∈ s, x i) (∑ i ∈ s, y i) := fun _ _ => by
  rw [← Finset.sum_sub_distrib]
  exact .sum fun i hi => h i hi _ _

end Agree

@[simp] lemma agree_zero [AddCommGroup A] : Agree x 0 ↔ Black x := by simp [Agree]

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_May -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open LEX.Env Filter

namespace Sound

def LocalHas {c : E.lex.Chart} (b : Booth E.C c.ctx.Ω) (u : Config E.S E.K c.ctx.Ω)
    (s : ℝ) (X : Exact E.Ω) : Prop :=
  ∀ r ∈ X, ANG.Knows b u E.a (r.fn ∘ c.emb) ((E.D * (r.depth - s)) • coord none)

variable {Y : Exact E.Ω}

def shift (E : Studio ι) (s : ℝ) (p : Temp ι) : Face ι :=
  E.D • (p s - vert s s)

lemma shift_vert (s d) : shift E s (vert d) = (E.D * (d-s)) • coord none := by
  rw [shift,vert,vert,mul_smul,sub_smul d s (coord (ι := ι) none)]

def Holds (Y : Exact E.Ω) (x : E.Ω → A) (p : Temp ι) : Prop :=
  ∀ᶠ c in E.lex.charts, ∀ w : ℝ, ∀ᶠ z : ℝ in atTop,
    ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
      LocalHas b u (-(2*w)) (c.lead w z + Y) →
        ANG.Knows b u E.a (x ∘ c.emb) (shift E (-(2*w)) p)

lemma move {x : E.Ω → A} {p q : Temp ι} {k : Sector ι}
    (h : Holds Y x p) (t : Typed k x) (le : ∀ d s, s ∈ k → q d (dir s) ≤ p d (dir s)) :
    Holds Y x q := by
  filter_upwards [h,t.hue] with c h e w
  filter_upwards [h w] with z h b he u g
  rw [← he] at e
  apply (h b he u g).move e
  intro s m
  simp only [shift, smul_apply, sub_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le _ s m) _) E.D_pos.le

lemma read {x : E.Ω → A} {p : Temp ι}
    {I : Type} [Finite I] {B : I → Type} (y : ∀ i, E.Ω → B i)
    (h : ∀ i, Holds Y (y i) p)
    (r : ∀ u v, (∀ i, y i u = y i v) → x u = x v) :
    Holds Y x p := by
  filter_upwards [eventually_all.mpr h] with c h w
  filter_upwards [eventually_all.mpr (fun i => h i w)] with z h b he u g
  let := Fintype.ofFinite I
  have f := Offer.sum Finset.univ
    (fun i => ANG.tap E.a (y i ∘ c.emb) (shift E (-(2*w)) p)) (fun _ => 0)
    (fun i _ => h i b he u g)
  rw [Finset.sum_const_zero] at f
  exact f.fetch fun p q j => r _ _ fun i =>
    show (y i ∘ c.emb) p = (y i ∘ c.emb) q from
    Config.holds_sum (Finset.mem_univ i) Config.holds_record j

lemma key (a : E.lex.Key)
    (mem : ∀ᶠ c in E.lex.charts, Spot.key a ∈ c) (d : ℝ → ℝ) :
    Holds Y a.res (fun s => vert (d s) s) := by
  filter_upwards [mem] with c mem w
  filter_upwards [eventually_ge_atTop (d (-(2*w)))] with z le b he u g
  change ANG.Knows _ _ _ _ (shift E (-(2*w)) (vert (d (-(2*w)))))
  rw [shift_vert]
  exact (g (.exact z a.res) (by
    simp only [Test.mem_add, LEX.Env.Chart.lead, Test.mem_sum]
    exact .inl ⟨_,mem,by simp [Spot.lead]⟩)).down
      (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) E.D_pos.le)

def realm (Y : Exact E.Ω) : Realm E where
  Holds := Holds Y
  move := move
  read := read
  key := key
  ground _ := by
    refine .of_forall fun c w => .of_forall fun z b _ u _ => ?_
    rw [shift,sub_self,smul_zero]
    exact Offer.base
  down h le := by
    filter_upwards [h] with c h w
    filter_upwards [h w] with z h b he u g
    have j := h b he u g
    rw [shift_vert] at j ⊢
    exact j.down (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) E.D_pos.le)
  pivot f ne tx ty low high h := by
    filter_upwards [h,tx.hue,ty.hue] with c h m n w
    filter_upwards [h w] with z h b he u g
    rw [← he] at m n
    exact Offer.pivot m n f ne low high (h b he u g)

lemma has (Y : Exact E.Ω) : (realm Y).Has Y := by
  intro r m
  change Holds ..
  refine .of_forall fun c w => .of_forall fun z b _ u g => ?_
  rw [shift_vert]
  exact g r (Test.mem_add.mpr (.inr m))

lemma valid {X : Exact E.Ω} (h : (realm Y).Has X) :
    ∀ᶠ c in E.lex.charts, ∀ w : ℝ, ∀ᶠ z : ℝ in atTop,
      ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
        LocalHas b u (-(2*w)) (c.lead w z + Y) → LocalHas b u (-(2*w)) X := by
  classical
  have : Finite {r // r ∈ X} := by
    change Finite {r // r ∈ X.reads}
    simpa using (inferInstance : Finite {r // r ∈ X.reads.toFinset})
  have h' : ∀ r : {r // r ∈ X}, Holds Y r.val.fn (vert r.val.depth) :=
    fun r => h r.val r.property
  filter_upwards [eventually_all.mpr h'] with c h' w
  filter_upwards [eventually_all.mpr (fun i => h' i w)] with z j b he u g r m
  simpa only [shift_vert] using j ⟨r,m⟩ b he u g

lemma localHas_raw {c : E.lex.Chart} (b : Booth E.C c.ctx.Ω)
    (u : Config E.S E.K c.ctx.Ω) (s : ℝ) (X : Exact E.Ω) :
    LocalHas b u s X ↔ ∀ r ∈ (X.dil E.D).pull c.emb,
      ANG.Knows b u E.a r.fn ((r.depth - E.D * s) • coord none) := by
  simp [LocalHas, Test.dil, Read.pull, Read.retime, mul_sub]

lemma compare {c : E.lex.Chart} (s : ℝ) (v : E.lex.Mode) (X Y : Exact E.Ω)
    (h : ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
      LocalHas b u s Y → LocalHas b u s X) (T : Test (E.lex.port v) E.Ω) :
    c.q v s (widen (Y+X) + T) ≤ c.q v s (widen Y + T) := by
  apply div_le_div_of_nonneg_right _ E.Z_pos.le
  rw [Test.add_dil,Test.widen_dil,Test.add_dil Y,Test.add_pull,
    Test.widen_pull,Test.add_pull,
    Test.add_dil,Test.widen_dil,Test.add_pull,Test.widen_pull]
  exact vertical c.ctx E.a (E.D * s) v _ _ (fun b he u =>
    (localHas_raw b u s X).mp ∘ h b he u ∘ (localHas_raw b u s Y).mpr) _

private lemma fast_pair {P : ℝ → ℝ → Prop} (h : ∀ w, ∀ᶠ z in atTop, P w z) (n : ℕ) :
    ∀ᶠ κ in fast (n+2), P (κ n) (κ (n+1)) := by
  induction n with
  | zero =>
    rw [fast,eventually_bind]
    refine .of_forall fun w => ?_
    rw [eventually_map,fast,eventually_bind]
    filter_upwards [h w] with z hz
    rw [eventually_map]
    exact .of_forall fun _ => hz
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by rfl, fast,eventually_bind]
    exact .of_forall fun _ => eventually_map.mpr ih

private lemma reorder {F : LEX.Env} {τ : F.Trace} {X Y : Exact F.Ω}
    (c : F.Chart) (κ : Clock) (v : F.Mode)
    (h : ∀ T, c.q v (-(2*τ.w κ))
      (widen (c.lead (τ.w κ) (τ.z κ) + Y + X) + T) ≤
      c.q v (-(2*τ.w κ)) (widen (c.lead (τ.w κ) (τ.z κ) + Y) + T)) (T) :
    τ.bill c v (widen (Y + X) + T) κ ≤ τ.bill c v (widen Y + T) κ := by
  unfold Trace.bill LEX.Env.Chart.inc
  apply add_le_add_left
  apply sub_le_sub_right
  apply sub_le_sub_right
  have swap (z : Test (F.port v) F.Ω) :
      widen (τ.frozen κ) + (z + T) = z + (widen (τ.frozen κ) + T) := add_left_comm ..
  rw [swap (widen (Y+X)),swap (widen Y),
    ← add_assoc _ (widen (Y+X)), ← add_assoc _ (widen Y),
    ← map_add, ← map_add, ← add_assoc _ Y X]
  exact h _

end Sound
open Sound

/-- Soundness. Any angular deduction licenses appending the inferred
vertical taps amidst ordinary reads in LEX. No support preconditions. -/
theorem may {τ : E.lex.Trace} {X Y : Exact E.Ω}
    (h : ∀ R : Realm E, R.Has Y → R.Has X) :
    τ.May X Y := by
  intro v δ d
  filter_upwards [valid (Y := Y) (X := X) (h _ (Sound.has Y))] with c j
  have k : ∀ᶠ κ in τ.far, ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
        LocalHas b u (-(2*τ.w κ)) (c.lead (τ.w κ) (τ.z κ) + Y) →
          LocalHas b u (-(2*τ.w κ)) X := fast_pair (P := fun w z =>
            ∀ b : Booth E.C c.ctx.Ω, b.x = gallery c → ∀ u,
              LocalHas b u (-(2*w)) (c.lead w z + Y) → LocalHas b u (-(2*w)) X) j τ.rows.length
  filter_upwards [k] with κ hk T
  apply le_trans _ (le_add_of_nonneg_right d.le)
  exact reorder c κ v (Sound.compare (c := c) (-(2*τ.w κ)) v X (c.lead (τ.w κ) (τ.z κ) + Y) hk) T

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Projection -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind

variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {m : ℕ} [NeZero m]

def Colorful {A : Type} (x : E.Ω → A) : Prop :=
  ∃ k, Typed k x

namespace Split

variable {k : Sector ι} {f : Face ι} (s : Split k f)

abbrev kind (m : ℕ) [NeZero m] : Studio.Kind ι :=
  { m := m, l := s.l, r := s.r }

def pad (x : E.Ω → ZMod m) : E.Ω → ZMod m × ZMod m :=
  E.lex.split (s.kind m) x

def L (x : E.Ω → ZMod m) : E.Ω → ZMod m := Prod.fst ∘ s.pad x

def R (x : E.Ω → ZMod m) : E.Ω → ZMod m := Prod.snd ∘ s.pad x

end Split

def trim : List (Face ι) → Sector ι → (E.Ω → ZMod m) → (E.Ω → ZMod m)
  | [], _, x => x
  | f :: t, k, x =>
    match slice k f with
    | .all .. => trim t k x
    | .none .. => 0
    | .split s => trim t s.l (s.L x)

def origin {A : Type} (x : E.Ω → A) : Sector ι := Classical.epsilon (Typed · x)

/-- Projection to a sector. Use on colorful signals.
Compatible with renaming; additive modulo transparency. -/
def proj (k : Sector ι) (x : E.Ω → ZMod m) : E.Ω → ZMod m :=
  trim k.faces.toList (origin x) x

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Perm -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env Filter
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof

variable {k : Sector ι} {x : E.Ω → A}

lemma Typed.root {r : E.lex.Root} {g : r.Sym → A} (h : Hue E.a r.st k g) :
    Typed k (g ∘ r.sym) := by
  apply Typed.spot (E := E) (p := .root r) (f := g) _ h
  filter_upwards [(LEX.Env.Chart.sound_roots {r}).charts] with c m
  exact m (by simp)

lemma Hue.seat {d : Station E.C A} (s : E.lex.Seat d) {x : A → B}
    (h : Hue E.a d k x) : Typed k (x ∘ s.sym) :=
  Typed.root (E := E) (r := s.root) (g := x ∘ s.read)
    ((hue_iso E.a s.root.st d s.iso x).mpr h)

lemma Typed.perm (h : Typed k x) (π : E.lex.Perm) : Typed k (x ∘ π.act) := by
  refine ⟨(h.on_.perm π).mono (Set.subset_univ _), π.eventually_chart.mp ?_⟩
  filter_upwards [h.hue] with c h
  apply (hue_rename E.a c.ctx (π.chart c).ctx (π.rename c) _).mp
  have e : (((x ∘ π.act) ∘ (π.chart c).emb) ∘ (π.rename c).send) = x ∘ c.emb := by
    rw [Function.comp_assoc x, π.act_emb]
    simp [Function.comp_assoc]
  rwa [e]

lemma typed_perm (π : E.lex.Perm) : Typed k (x ∘ π.act) ↔ Typed k x :=
  ⟨fun h => by simpa [Function.comp_assoc] using h.perm π⁻¹, fun h => h.perm _⟩

lemma origin_perm (π : E.lex.Perm) (x : E.Ω → A) :
    origin (x ∘ π.act) = origin x := by
  simp [origin,typed_perm]

variable {m : ℕ} [NeZero m]

lemma Split.L_perm {f : Face ι} (s : Split k f) (x : E.Ω → ZMod m) (π : E.lex.Perm) :
    s.L x ∘ π.act = s.L (x ∘ π.act) := by
  unfold L pad
  rw [Function.comp_assoc, π.split]

lemma trim_perm (π : E.lex.Perm) (t : List (Face ι)) (k : Sector ι) (x : E.Ω → ZMod m) :
    trim t k x ∘ π.act = trim t k (x ∘ π.act) := by
  induction t generalizing k x with
  | nil => rw [trim,trim]
  | cons f t ih =>
    rw [trim,trim]
    cases slice k f with
    | all => exact ih ..
    | none => rfl
    | split s =>
      exact (ih ..).trans (congrArg (trim t s.l) (s.L_perm x π))

lemma proj_perm (k : Sector ι) (x : E.Ω → ZMod m) (π : E.lex.Perm) :
    proj k x ∘ π.act = proj k (x ∘ π.act) := by
  rw [proj,trim_perm,proj,origin_perm]

end OAI.NumberTheory.EllipticRank.ANG
end
end
end
