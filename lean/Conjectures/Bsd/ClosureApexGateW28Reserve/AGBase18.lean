import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase17
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Flow_TestLemmas -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! API for flow test form and recoverability (see `Flow.Test`). -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {P : Ports} {Ω X Y Z A : Type} {ι : Type*} {d e : ℝ}

namespace Test

variable {r : Read P Ω} {S T U : Test P Ω} {a b : Ω}


@[simp] theorem notMem_zero : r ∉ (0 : Test P Ω) := Multiset.notMem_zero _
@[simp] theorem mem_singleton {s} : r ∈ ({s} : Test P Ω) ↔ r = s := Multiset.mem_singleton

@[simp] theorem mem_exact {f : Ω → A} : r ∈ (exact d f : Test P Ω) ↔ r = .exact d f :=
  mem_singleton
@[simp] theorem mem_probe {p f} : r ∈ probe d p f ↔ r = .probe d p f := mem_singleton

@[simp] theorem mem_add : r ∈ S + T ↔ r ∈ S ∨ r ∈ T := Multiset.mem_add

@[simp] theorem mem_sum {s : Finset ι} {T : ι → Test P Ω} :
    r ∈ (∑ i ∈ s, T i) ↔ ∃ i ∈ s, r ∈ T i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

@[simp] theorem mem_pull {f : Ω → X} {T : Test P X} :
    r ∈ T.pull f ↔ ∃ s ∈ T, s.pull f = r := Multiset.mem_map

@[simp] theorem mem_retime {h} : r ∈ T.retime h ↔ ∃ s ∈ T, s.retime h = r := Multiset.mem_map

section
variable (r S T d e)


section
variable (g : X → Ω)

@[simp] theorem zero_pull : (0 : Test P Ω).pull g = 0 := rfl
@[simp] theorem singleton_pull :
    ({r} : Test P Ω).pull g = {r.pull g} := rfl

@[simp] theorem exact_pull (f : Ω → A) :
    (exact d f : Test P Ω).pull g = exact d (f ∘ g) := rfl

@[simp] theorem probe_pull (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).pull g = probe d p (f ∘ g) := rfl

@[simp] theorem add_pull :
    (S + T).pull g = S.pull g + T.pull g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_pull (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).pull g = ∑ i ∈ s, (T i).pull g := by
  let l : Test P Ω →+ Test P X := ⟨⟨(·.pull g), rfl⟩, fun _ _ ↦ add_pull ..⟩
  exact map_sum l T s

end

section
variable (g : ℝ → ℝ)

@[simp] theorem zero_retime : (0 : Test P Ω).retime g = 0 := rfl
@[simp] theorem singleton_retime :
    ({r} : Test P Ω).retime g = {r.retime g} := rfl

@[simp] theorem exact_retime (f : Ω → A) :
    (exact d f : Test P Ω).retime g = exact (g d) f := rfl

@[simp] theorem probe_retime (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).retime g = probe (g d) p f := rfl

@[simp] theorem add_retime :
    (S + T).retime g = S.retime g + T.retime g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_retime (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).retime g = ∑ i ∈ s, (T i).retime g := by
  let l : Test P Ω →+ Test P Ω := ⟨⟨(·.retime g), rfl⟩, fun _ _ ↦ add_retime ..⟩
  exact map_sum l T s

end

section
variable (g : ℝ)

@[simp] theorem zero_shift : (0 : Test P Ω).shift g = 0 := rfl
@[simp] theorem singleton_shift :
    ({r} : Test P Ω).shift g = {r.retime (· + g)} := rfl

@[simp] theorem exact_shift (f : Ω → A) :
    (exact d f : Test P Ω).shift g = exact (d + g) f := rfl

@[simp] theorem probe_shift (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).shift g = probe (d + g) p f := rfl

@[simp] theorem add_shift :
    (S + T).shift g = S.shift g + T.shift g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_shift (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).shift g = ∑ i ∈ s, (T i).shift g := by
  let l : Test P Ω →+ Test P Ω := ⟨⟨(·.shift g), rfl⟩, fun _ _ ↦ add_shift ..⟩
  exact map_sum l T s

end

@[simp] theorem pull_id : T.pull id = T := Multiset.map_id _
@[simp] theorem retime_id : T.retime id = T := Multiset.map_id _

@[simp] theorem pull_pull (f : X → Ω) (g : Y → X) :
    (T.pull f).pull g = T.pull (f ∘ g) :=
  Multiset.map_map _ _ _

@[simp] theorem retime_retime (f g) :
    (T.retime f).retime g = T.retime (g ∘ f) :=
  Multiset.map_map _ _ _

@[simp] theorem pull_retime (f : X → Ω) (g) :
    (T.pull f).retime g = (T.retime g).pull f :=
  (Multiset.map_map _ _ _).trans (Multiset.map_map (·.pull f) (·.retime g) T.reads).symm

@[simp] theorem pull_shift (f : X → Ω) :
    (T.pull f).shift d = (T.shift d).pull f :=
  pull_retime ..

@[simp] theorem shift_zero : T.shift 0 = T := by
  simp only [shift, add_zero]; exact T.retime_id

@[simp] theorem shift_shift :
    (T.shift d).shift e = T.shift (d + e) := by
  simp [shift, Function.comp_def, add_assoc]

end

/-! Boundedness -/

@[simp] theorem bounded_zero : (0 : Test P Ω).Bounded d := by simp [Bounded]

@[simp] theorem bounded_singleton :
    ({r} : Test P Ω).Bounded d ↔ r.depth ≤ d := by simp [Bounded]

@[simp] theorem bounded_exact {f : Ω → A} :
    (exact e f : Test P Ω).Bounded d ↔ e ≤ d := bounded_singleton

@[simp] theorem bounded_probe {p : P.Label} {f : Ω → P.Val p} :
    (probe e p f).Bounded d ↔ e ≤ d := bounded_singleton

theorem Bounded.mono (h : T.Bounded d) (l : d ≤ e) : T.Bounded e :=
  fun r m ↦ (h r m).trans l

@[simp] theorem bounded_add :
    (S + T).Bounded d ↔ S.Bounded d ∧ T.Bounded d := by
  simp [Bounded, or_imp, forall_and]

@[simp] theorem bounded_sum {s : Finset ι} {T : ι → Test P Ω} :
    (∑ i ∈ s, T i).Bounded d ↔ ∀ i ∈ s, (T i).Bounded d := by
  constructor
  · exact fun h i m r n ↦ h r (mem_sum.mpr ⟨i, m, n⟩)
  · intro h r n
    obtain ⟨i, m, n⟩ := mem_sum.mp n
    exact h i m r n

@[simp] theorem bounded_pull {f : X → Ω} :
    (T.pull f).Bounded d ↔ T.Bounded d := by
  constructor
  · exact fun h r m ↦ h (r.pull f) (mem_pull.mpr ⟨r, m, rfl⟩)
  · intro h r m
    obtain ⟨s, ms, rfl⟩ := mem_pull.mp m
    exact h s ms

theorem Bounded.retime (h : T.Bounded d) {g} (hg : Monotone g) :
    (T.retime g).Bounded (g d) := by
  intro r m
  obtain ⟨s, ms, rfl⟩ := mem_retime.mp m
  exact hg (h s ms)

theorem Bounded.shift (h : T.Bounded d) (e) :
    (T.shift e).Bounded (d + e) :=
  h.retime (fun _ _ l ↦ add_le_add_left l _)


theorem induction {motive : Test P Ω → Prop} (T : Test P Ω)
    (zero : motive 0) (step : ∀ r T, motive T → motive ({r} + T)) : motive T := by
  change Multiset (Read P Ω) at T
  induction T using Multiset.induction_on with
  | empty => exact zero
  | @cons r t ih =>
    have e : r ::ₘ t = {r} + t := by simp
    rw [e]
    exact step r t ih

theorem exists_bounded (T : Test P Ω) : ∃ d, T.Bounded d := by
  induction T using induction with
  | zero => exact ⟨0, bounded_zero⟩
  | step r T ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨max r.depth d, bounded_add.mpr
      ⟨bounded_singleton.mpr (le_max_left ..), h.mono (le_max_right ..)⟩⟩

/-! Recoverability -/

theorem can_exact {f : Ω → A} :
    T.Can (.exact d f) ↔ T.Determines d f := by
  constructor
  · intro h
    cases h with
    | determined h => exact h
  · exact fun h ↦ .determined h

theorem Agree.mono (l : d ≤ e) (h : T.Agree d a b) : T.Agree e a b :=
  fun _ k _ _ m ↦ h (l.trans k) m

theorem Determines.mono {f : Ω → A} (l : d ≤ e) (h : T.Determines e f) :
    T.Determines d f :=
  fun _ _ m ↦ h (m.mono l)

theorem Can.lower (l : d ≤ r.depth) (h : T.Can r) :
    T.Can ⟨d, r.band, r.fn⟩ := by
  induction h with
  | determined h => exact .determined (h.mono l)
  | givenProbe k m => exact .givenProbe (l.trans k) m
  | subProbe _ _ i j => exact .subProbe (i l) (j l)

theorem can_of_mem (m : r ∈ T) : T.Can r := by
  obtain ⟨d, B, f⟩ := r
  cases B with
  | exact A => exact .determined (fun _ _ a ↦ a le_rfl m)
  | probe p => exact .givenProbe le_rfl m

theorem Agree.of_le (l : S ≤ T) (h : T.Agree d a b) : S.Agree d a b :=
  fun _ k _ _ m ↦ (can_exact.mp (l m)) (h.mono k)

theorem Can.of_le (l : S ≤ T) (h : S.Can r) : T.Can r := by
  induction h with
  | determined h => exact .determined fun _ _ a ↦ h (a.of_le l)
  | givenProbe k m => exact (l m).lower k
  | subProbe _ _ i j => exact .subProbe i j

instance : Preorder (Test P Ω) where
  le_refl _ := fun _ ↦ can_of_mem
  le_trans _ _ _ h k := fun _ m ↦ (h m).of_le k

@[simp] theorem singleton_le : ({r} : Test P Ω) ≤ T ↔ T.Can r :=
  ⟨fun h ↦ h (by simp), fun h _ m ↦ mem_singleton.mp m ▸ h⟩

@[simp] theorem exact_le {f : Ω → A} : exact d f ≤ T ↔ T.Determines d f :=
  singleton_le.trans can_exact

@[simp] theorem probe_le {p : P.Label} {f : Ω → P.Val p} :
    probe d p f ≤ T ↔ T.Can (.probe d p f) :=
  singleton_le

theorem Agree.eq {f : Ω → A} (h : T.Agree d a b) (l : exact d f ≤ T) :
    f a = f b :=
  exact_le.mp l h

theorem exact_mono {f : Ω → A} (h : d ≤ e) :
    (exact d f : Test P Ω) ≤ exact e f :=
  exact_le.mpr (fun _ _ a ↦ a h (by simp))

@[simp] theorem nonneg : 0 ≤ T := fun _ m ↦ (notMem_zero m).elim

@[simp] theorem fst_le : S ≤ S + T :=
  fun _ m ↦ can_of_mem (mem_add.mpr (.inl m))
@[simp] theorem snd_le : T ≤ S + T :=
  fun _ m ↦ can_of_mem (mem_add.mpr (.inr m))

@[simp] theorem add_le : S + T ≤ U ↔ S ≤ U ∧ T ≤ U :=
  ⟨fun h ↦ ⟨fst_le.trans h, snd_le.trans h⟩,
   fun h _ m ↦ (mem_add.mp m).elim (fun a ↦ h.1 a) (fun a ↦ h.2 a)⟩

instance : AddLeftMono (Test P Ω) :=
  ⟨fun _ _ _ h ↦ add_le.mpr ⟨fst_le, h.trans snd_le⟩⟩

theorem le_sum {s : Finset ι} {T : ι → Test P Ω} {i} (m : i ∈ s) :
    T i ≤ ∑ i ∈ s, T i :=
  fun _ h ↦ can_of_mem (mem_sum.mpr ⟨i, m, h⟩)

theorem le_total [Fintype ι] (T : ι → Test P Ω) (i : ι) :
    T i ≤ ∑ i, T i := le_sum (Finset.mem_univ i)

@[simp] theorem sum_le {s : Finset ι} {T : ι → Test P Ω} :
    (∑ i ∈ s, T i) ≤ U ↔ ∀ i ∈ s, T i ≤ U := by
  constructor
  · exact fun h _ m ↦ (le_sum m).trans h
  · intro h r m
    obtain ⟨i, a, b⟩ := mem_sum.mp m
    exact h i a b

theorem Agree.pull {f : X → Ω} {x y} (h : (T.pull f).Agree d x y) :
    T.Agree d (f x) (f y) :=
  fun _ l _ g m ↦ h l (f := g ∘ f) (mem_pull.mpr ⟨_, m, rfl⟩)

theorem Can.pull (f : X → Ω) (h : T.Can r) :
    (T.pull f).Can (r.pull f) := by
  induction h with
  | determined h => exact .determined (fun _ _ a ↦ h a.pull)
  | givenProbe k m => exact .givenProbe k (mem_pull.mpr ⟨_, m, rfl⟩)
  | @subProbe d p g g' _ _ i j =>
    exact Can.subProbe (f := g ∘ f) (g := g' ∘ f) i j

theorem pull_mono (h : S ≤ T) (f : X → Ω) : S.pull f ≤ T.pull f := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_pull.mp m
  exact (h n).pull f

theorem pull_le {f : X → Ω} {U : Test P X}
    (h : ∀ r ∈ T, U.Determines r.depth (r.fn ∘ f)) :
    T.pull f ≤ U := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_pull.mp m
  exact .determined (h s n)

theorem Bounded.pull_le (b : T.Bounded d) {f : X → Ω} {U : Test P X}
    (h : U.Determines d f) : T.pull f ≤ U :=
  Test.pull_le (fun r m _ _ a ↦ congrArg r.fn (h (a.mono (b r m))))

@[simp] theorem pull_const (x : Ω) (U : Test P X) :
    T.pull (fun _ ↦ x) ≤ U :=
  pull_le (fun _ _ _ _ _ ↦ rfl)

theorem Agree.retime {g} (hg : Monotone g) (h : (T.retime g).Agree (g d) a b) :
    T.Agree d a b :=
  fun _ l _ _ m ↦ h (hg l) (mem_retime.mpr ⟨_, m, rfl⟩)

theorem Can.retime {g} (hg : Monotone g) (h : T.Can r) :
    (T.retime g).Can (r.retime g) := by
  induction h with
  | determined h => exact .determined (fun _ _ a ↦ h (a.retime hg))
  | givenProbe k m => exact .givenProbe (hg k) (mem_retime.mpr ⟨_, m, rfl⟩)
  | subProbe _ _ i j => exact .subProbe i j

theorem retime_mono {g} (hg : Monotone g) (h : S ≤ T) : S.retime g ≤ T.retime g := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_retime.mp m
  exact (h n).retime hg

theorem retime_le_retime (T : Test P Ω) {f g} (l : f ≤ g) :
    T.retime f ≤ T.retime g := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_retime.mp m
  have h : s.retime g ∈ T.retime g := mem_retime.mpr ⟨_, n, rfl⟩
  exact (can_of_mem h).lower (r := s.retime g) (l s.depth)

theorem shift_mono (h : S ≤ T) (d) : S.shift d ≤ T.shift d :=
  retime_mono (fun _ _ k ↦ add_le_add_left k d) h

theorem le_shift (T : Test P Ω) (l : 0 ≤ d) : T ≤ T.shift d :=
  (T.retime_id.ge).trans (retime_le_retime T (fun _ ↦ le_add_of_nonneg_right l))

/-! Additive tests -/

variable [AddCommGroup Ω]

theorem Additive.retime (h : T.Additive) {g} (hg : Monotone g) :
    (T.retime g).Additive := by
  unfold Test.Additive
  simpa only [pull_retime, add_retime] using retime_mono hg h

theorem Additive.shift (h : T.Additive) (d) : (T.shift d).Additive :=
  h.retime (fun _ _ l ↦ add_le_add_left l d)

@[simp] theorem additive_zero : (0 : Test P Ω).Additive := by simp [Additive]

theorem Additive.sub (h : T.Additive) {f g : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) (hg : T.pull g ≤ U) :
    T.pull (f - g) ≤ U := by
  have l := pull_mono h (fun x ↦ (f x, g x))
  rw [pull_pull, add_pull, pull_pull, pull_pull] at l
  exact l.trans (add_le.mpr ⟨hf, hg⟩)

theorem Additive.neg (h : T.Additive) {f : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) : T.pull (-f) ≤ U := by
  rw [← zero_sub f]
  exact h.sub (pull_const 0 _) hf

theorem Additive.plus (h : T.Additive) {f g : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) (hg : T.pull g ≤ U) :
    T.pull (f + g) ≤ U := by
  rw [← sub_neg_eq_add]
  exact h.sub hf (h.neg hg)

theorem Additive.pull [AddCommGroup X] (h : T.Additive) (f : X →+ Ω) :
    (T.pull f).Additive := by
  have e : f ∘ (fun x : X × X ↦ x.1 - x.2) = (f ∘ Prod.fst) - (f ∘ Prod.snd) :=
    funext fun x ↦ map_sub f _ _
  rw [Test.Additive, pull_pull, pull_pull, pull_pull, e]
  exact h.sub fst_le snd_le

theorem Additive.add (h : S.Additive) (k : T.Additive) : (S + T).Additive := by
  rw [Test.Additive, add_pull, add_pull, add_pull, add_add_add_comm]
  exact add_le_add h k

theorem additive_sum {s : Finset ι} {T : ι → Test P Ω} (h : ∀ i ∈ s, (T i).Additive) :
    (∑ i ∈ s, T i).Additive :=
  Finset.sum_induction _ Additive (fun _ _ ↦ Additive.add) additive_zero h

@[simp] theorem additive_exact_id :
    (exact d id : Test P Ω).Additive := by
  rw [Additive, exact_pull, exact_pull, exact_pull, exact_le]
  intro a b h
  have u : a.1 = b.1 := h.eq (f := id ∘ Prod.fst) fst_le
  have v : a.2 = b.2 := h.eq (f := id ∘ Prod.snd) snd_le
  exact congrArg₂ (· - ·) u v

theorem additive_exact [AddCommGroup A] (d) (f : Ω →+ A) :
    (exact d f : Test P Ω).Additive :=
  (additive_exact_id (P := P) (d := d)).pull f

@[simp] theorem additive_probe_id {p : P.Label} : (probe d p id).Additive := by
  rw [Additive, probe_pull, probe_pull, probe_pull, probe_le]
  exact Can.subProbe (f := id ∘ Prod.fst) (g := id ∘ Prod.snd)
    (probe_le.mp fst_le) (probe_le.mp snd_le)

theorem additive_probe (d) (p : P.Label) (f : Ω →+ P.Val p) :
    (probe d p f).Additive :=
  (additive_probe_id (d := d) (p := p)).pull f

end Test
end OAI.NumberTheory.RankCircuits.Flow
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_Raw -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Flow

structure Flow where
  V : Type
  weight : V → ℝ
  ports : Option V → Flow.Ports
  Desk : Type 1
  Sym : Desk → Type
  [inh (d) : Nonempty (Sym d)]
  [fin (d) : Finite (Sym d)]
  ht : Desk → ℝ
  /-- Cost on arbitrary finite lists of desks.
  Use `Ctx.Q` for a bundled interface. -/
  cost (v : Option V) (I : Type) [Fintype I] (d : I → Desk) (Ω : Type)
    (symbols : Ω ≃ ∀ i, Sym (d i))
    (starts : I → ℝ) (t : Test (ports v) Ω) : ℝ

namespace Flow

instance (x : Flow) (i : x.Desk) : Nonempty (x.Sym i) := x.inh i
instance (x : Flow) (i : x.Desk) : Finite (x.Sym i) := x.fin i

structure Ctx (F : Flow) where
  I : Type
  [fintype : Fintype I]
  desk : I → F.Desk
  Ω : Type
  symbols : Ω ≃ ∀ i, F.Sym (desk i)

instance {F : Flow} (x : Ctx F) : Fintype x.I := x.fintype

variable {F : Flow}

namespace Ctx

variable (c c' : Ctx F)

instance : Nonempty c.Ω := c.symbols.nonempty_congr.mpr inferInstance
instance : Finite c.Ω := Finite.of_equiv _ c.symbols.symm

def sym (i : c.I) (x : c.Ω) : F.Sym (c.desk i) := c.symbols x i

def Q (v) (s : c.I → ℝ) (t : Test (F.ports v) c.Ω) : ℝ :=
  F.cost v c.I c.desk c.Ω c.symbols s t

def ent {A : Type} (f : c.Ω → A) : ℝ :=
  c.Q none 0 (.exact 1 f)

def height : ℝ := ∑ i, F.ht (c.desk i)

/-- The exact symbols each available free at the respective starts. -/
def reveals {P : Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

abbrev ofFamily {I : Type} [Fintype I] (d : I → F.Desk) : Ctx F where
  I := I
  desk := d
  Ω := ∀ i, F.Sym (d i)
  symbols := .refl _

abbrev single (d : F.Desk) : Ctx F where
  I := Unit
  desk := fun _ ↦ d
  Ω := F.Sym d
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

abbrev prod : Ctx F where
  I := c.I ⊕ c'.I
  desk := Sum.elim c.desk c'.desk
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i ↦ F.Sym (Sum.elim c.desk c'.desk i))).symm

abbrev pi {J : Type} [Fintype J] (d : J → Ctx F) : Ctx F where
  I := Σ j, (d j).I
  desk := fun i ↦ (d i.1).desk i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j ↦ (d j).symbols).trans
    (Equiv.piCurry (fun j i ↦ F.Sym ((d j).desk i))).symm

/-- Entropy of the former dominated by the latter, with arbitrary independent spectator. -/
def Dom {A : Type} (f : c.Ω → A) (c' : Ctx F) (g : c'.Ω → A) : Prop :=
  Set.range f ⊆ Set.range g ∧
  ∀ (z : Ctx F) {B : Type} (h : A → z.Ω → B),
    (c.prod z).ent (fun p ↦ h (f p.1) p.2) ≤
      (c'.prod z).ent (fun p ↦ h (g p.1) p.2)

end Ctx

def e (F : Flow) (d : F.Desk) : ℝ := (Ctx.single d).ent id

structure Packet (F : Flow) (A : Type) where
  desk : F.Desk
  signal : F.Sym desk → A
  inj : Function.Injective signal

/-- A finite selection of distinct places and their requested observation depths. -/
structure Request (F : Flow) where
  places : Finset F.V
  depth : F.V → ℝ
  ok : ∀ v ∈ places, 0 ≤ depth v

def Request.rebate (r : Request F) (c : Ctx F) {A : Type} (f : c.Ω → A) : ℝ :=
  ∑ v ∈ r.places, F.weight v *
    (r.depth v * c.ent f - c.Q (some v) 0 (.exact (r.depth v) f))

/-- The kernel and (possibly blocked) image guarantees of grading. -/
structure Grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) where
  I : Type
  [fintype : Fintype I]
  [inh : Nonempty I]
  k : Packet F (F.Sym d)
  y : Packet F (I → A)
  k_dom : (Ctx.single k.desk).Dom k.signal (Ctx.single d) id
  k_entropy : F.e k.desk = F.e d - (Ctx.single d).ent f
  k_trivial : (Ctx.single k.desk).ent (f ∘ k.signal) = 0
  y_dom : (Ctx.single y.desk).Dom y.signal
    (.ofFamily (fun _ : I ↦ d)) (fun w i ↦ f (w i))
  y_entropy : F.e y.desk = Fintype.card I * (Ctx.single d).ent f
  budget :
    F.ht k.desk + F.ht y.desk / (Fintype.card I : ℝ) + r.rebate (Ctx.single d) f ≤
    F.ht d + ε

instance {d : F.Desk} {A : Type} {f : F.Sym d → A} {r : Request F} {ε : ℝ} (x : Grade d f r ε) : Fintype x.I := x.fintype
instance {d : F.Desk} {A : Type} {f : F.Sym d → A} {r : Request F} {ε : ℝ} (x : Grade d f r ε) : Nonempty x.I := x.inh

class Laws (F : Flow) : Prop where
  weight_nonneg (v) : 0 ≤ F.weight v
  ht_nonneg (d) : 0 ≤ F.ht d

  empty (c : Ctx F) (v s) : c.Q v s 0 = 0

  /-- Monotonicity and free recovery. See `Test.Can`. -/
  mono (c : Ctx F) (v s) {t u} :
    t ≤ u + c.reveals s → c.Q v s t ≤ c.Q v s u

  prod (c c' : Ctx F) (v s s') (t : Test (F.ports v) c.Ω) (t' : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s') (t.pull Prod.fst + t'.pull Prod.snd) =
    c.Q v s t + c'.Q v s' t'

  /-- Symmetry under reindexing the contexts. -/
  reindex (c c' : Ctx F) (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
    (ha : ∀ i, c.desk i = c'.desk (a i))
    (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
    (v s') (t' : Test (F.ports v) c'.Ω) :
    c.Q v (s' ∘ a) (t'.pull b) = c'.Q v s' t'

  ready (c : Ctx F) (v) {s s'} (h : s ≤ s') (t) :
    c.Q v s (t + c.reveals s') =
    c.Q v s' t + ∑ i, (s' i - s i) * F.e (c.desk i)


  convex (c : Ctx F) (v) (s : ℝ → c.I → ℝ)
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (t u : Test (F.ports v) c.Ω) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c.Q v (s x) (t + u.shift x))

  aligned (c : Ctx F) (v) (d : ℝ) (hd : 0 ≤ d) {A : Type} (f : c.Ω → A) :
    c.Q v 0 (.exact d f) ≤ d * c.ent f

  size (c : Ctx F) {A : Type} (f : c.Ω → A) :
    c.ent f ≤ Real.log (Nat.card (Set.range f))

class Good (F : Flow) : Prop extends Laws F where
  fresh (A : Type) [Nonempty A] [Finite A] :
    ∃ p : Packet F A, Function.Surjective p.signal ∧
      F.ht p.desk = 0 ∧ F.e p.desk = Real.log (Nat.card A)

  pack (c : Ctx F) {A : Type} (f : c.Ω → A) :
    ∃ p : Packet F A, (Ctx.single p.desk).Dom p.signal c f ∧
      F.e p.desk = c.ent f ∧ F.ht p.desk ≤ c.height

  grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) (h : 0 < ε) :
    Nonempty (Grade d f r ε)

end Flow
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_Motion -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow


private theorem ray {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x y d : ℝ} (c : ℝ)
    (h : ∀ t, 1 ≤ t → f (x + t * (y - x)) ≤ c + t * d) :
    f y ≤ f x + d := by
  by_contra! k
  obtain ⟨t, ht⟩ := exists_gt (max 1 ((c - f x) / (f y - (f x + d))))
  obtain ⟨ht, hk⟩ := max_lt_iff.mp ht
  rw [div_lt_iff₀ (sub_pos.mpr k)] at hk
  have tp : 0 < t := zero_lt_one.trans ht
  have a : 0 ≤ (t - 1) / t := div_nonneg (sub_nonneg.mpr ht.le) tp.le
  have b : 0 ≤ 1 / t := by positivity
  have e := hf.2 (Set.mem_univ x) (Set.mem_univ (x + t * (y - x))) a b (by field_simp; ring)
  simp only [smul_eq_mul] at e
  rw [show (t - 1) / t * x + 1 / t * (x + t * (y - x)) = y by field_simp; ring] at e
  field_simp at e
  linarith [h t ht.le]

private theorem ray_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ)
    (h : ∀ z, f z ≤ c) (x y) : f x = f y := by
  have step (a b) : f b ≤ f a + 0 := ray hf c (fun _ _ ↦ by simpa using h _)
  exact le_antisymm (by simpa using step y x) (by simpa using step x y)

private theorem ray_flat {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ} (d : ℝ)
    (h : ∀ t, d ≤ t → f t = c) : c ≤ f 0 := by
  let y := max d 0
  have : f y ≤ f 0 + 0 := by
    refine ray hf c (fun t ht ↦ ?_)
    rw [zero_add, sub_zero, h, mul_zero, add_zero]
    exact (le_max_left d 0).trans (le_mul_of_one_le_left (le_max_right ..) ht)
  rwa [add_zero, h y (le_max_left ..)] at this

namespace Ctx

variable {F : Flow} {P : Ports} {A B : Type} {d : ℝ}
variable (c c' : Ctx F)

theorem exact_sym_le (s) (i) :
    Test.exact (s i) (c.sym i) ≤ (c.reveals s : Test P _) :=
  Test.le_total (fun j ↦ Test.exact (s j) (c.sym j)) i

/-- All identity information is available when all symbols have been revealed. -/
theorem exact_id_le_of_sym {t : Test P c.Ω}
    (h : ∀ i, Test.exact d (c.sym i) ≤ t) :
    Test.exact d id ≤ t :=
  Test.exact_le.mpr fun _ _ a ↦ c.symbols.injective (funext fun i ↦ a.eq (h i))

theorem exact_id_le_reveals {s} (h : ∀ i, d ≤ s i) :
    Test.exact d id ≤ (c.reveals s : Test P _) :=
  c.exact_id_le_of_sym fun i ↦ (Test.exact_mono (h i)).trans (c.exact_sym_le s i)

theorem le_reveals {s} (h : ∀ i, d ≤ s i) {t : Test P c.Ω} (b : t.Bounded d) :
    t ≤ c.reveals s := by
  simpa using b.pull_le (Test.exact_le.mp (c.exact_id_le_reveals h))

theorem reveals_mono {s s' : c.I → ℝ} (h : s ≤ s') :
    c.reveals s ≤ (c.reveals s' : Test P _) :=
  Test.sum_le.mpr fun i _ ↦ (Test.exact_mono (h i)).trans (c.exact_sym_le _ i)

theorem reveals_bounded {s} (h : ∀ i, s i ≤ d) :
    (c.reveals s : Test P _).Bounded d :=
  Test.bounded_sum.mpr fun i _ ↦ Test.bounded_exact.mpr (h i)

@[simp] theorem reveals_prod (s s') :
    ((c.prod c').reveals (Sum.elim s s') : Test P _) =
      (c.reveals s).pull Prod.fst + (c'.reveals s').pull Prod.snd := by
  rw [reveals, Fintype.sum_sum_type]
  rw [reveals, reveals, Test.sum_pull, Test.sum_pull]
  rfl

@[simp] theorem reveals_shift (s) (d) :
    ((c.reveals s).shift d : Test P _) = c.reveals (fun i ↦ s i + d) := by
  simp [reveals]

variable [Laws F] (v : Option F.V) (s : c.I → ℝ)

@[simp] theorem Q_zero : c.Q v s 0 = 0 := Laws.empty ..

theorem Q_mono {t u} (h : t ≤ u) : c.Q v s t ≤ c.Q v s u :=
  Laws.mono c v s (h.trans Test.fst_le)

theorem Q_nonneg (t) : 0 ≤ c.Q v s t :=
  (c.Q_zero v s).ge.trans (c.Q_mono v s Test.nonneg)

theorem Q_eq_zero {t} (h : t ≤ c.reveals s) : c.Q v s t = 0 :=
  le_antisymm ((Laws.mono c v s (h.trans Test.snd_le)).trans (c.Q_zero v s).le)
    (c.Q_nonneg ..)

theorem Q_add_eq {t u} (h : u ≤ t + c.reveals s) :
    c.Q v s (t + u) = c.Q v s t :=
  le_antisymm (Laws.mono c v s (Test.add_le.mpr ⟨Test.fst_le, h⟩))
    (c.Q_mono v s Test.fst_le)

theorem Q_reveals {s' : c.I → ℝ} (h : s ≤ s') :
    c.Q v s (c.reveals s') = ∑ i, (s' i - s i) * F.e (c.desk i) := by
  simpa using Laws.ready c v h 0

theorem Q_exact_inj (h : ∀ i, s i ≤ d) {f : c.Ω → A} (inj : Function.Injective f) :
    c.Q v s (.exact d f) = ∑ i, (d - s i) * F.e (c.desk i) := by
  rw [← c.Q_reveals v s (s' := fun _ ↦ d) h]
  refine le_antisymm (c.Q_mono v s ?_) (c.Q_mono v s ?_)
  · exact c.le_reveals (d := d) (fun _ ↦ le_rfl) (by simp)
  · exact Test.sum_le.mpr fun i _ ↦ Test.exact_le.mpr fun _ _ a ↦
      congrArg (c.sym i) (inj (a.eq le_rfl))

theorem Q_bound (h : ∀ i, s i ≤ d) {t} (b : t.Bounded d) :
    c.Q v s t ≤ ∑ i, (d - s i) * F.e (c.desk i) := by
  rw [← c.Q_reveals v s (s' := fun _ ↦ d) h]
  exact c.Q_mono v s (c.le_reveals (fun _ ↦ le_rfl) b)

/-- Invariance under common translation. -/
@[simp] theorem Q_shift (t) (x) :
    c.Q v (fun i ↦ s i + x) (t.shift x) = c.Q v s t := by
  obtain ⟨d, hd⟩ := (Set.finite_range s).bddAbove
  obtain ⟨e, he⟩ := t.exists_bounded
  let f x := c.Q v (fun i ↦ s i + x) (t.shift x)
  have cv : ConvexOn ℝ Set.univ f := by
    simpa [f] using Laws.convex c v (fun x i ↦ s i + x) (by simp) 0 t
  have bd (z) : f z ≤ ∑ i, (max d e - s i) * F.e (c.desk i) := by
    have hb i : s i + z ≤ max d e + z := add_le_add_left ((hd (Set.mem_range_self i)).trans (le_max_left ..)) _
    simpa using c.Q_bound v (fun i ↦ s i + z) hb ((he.mono (le_max_right d e)).shift z)
  simpa [f] using ray_const cv _ bd x 0

theorem Q_aligned (d) {x} (hx : 0 ≤ x) (f : c.Ω → A) :
    c.Q v (fun _ ↦ d) (.exact (d + x) f) ≤ x * c.ent f := by
  have h := Laws.aligned c v x hx f
  rw [← c.Q_shift _ _ _ d] at h
  simpa [add_comm] using h

/-! Growth -/

/-- Charging a subtest moved deeper at most the entropy of a signal that entails it. -/
theorem Q_growth {f : c.Ω → A} (t : Test (F.ports v) c.Ω)
    {u} (h : u ≤ Test.exact d f) {x : ℝ} (hx : 0 ≤ x) :
    c.Q v s (t + u.shift x) ≤ c.Q v s (t + u) + x * c.ent f := by
  obtain ⟨d₁, h₁⟩ := (Set.finite_range s).bddAbove
  obtain ⟨d₂, h₂⟩ := t.exists_bounded
  let e := max (max d d₁) d₂
  let s' : c.I → ℝ := fun _ ↦ e
  have hs : s ≤ s' := fun i ↦
    (h₁ (Set.mem_range_self i)).trans ((le_max_right ..).trans (le_max_left ..))
  have ht : t ≤ c.reveals s' :=
    c.le_reveals (fun _ ↦ le_max_right ..) h₂
  have hu := h.trans (Test.exact_mono (show d ≤ e from le_max_of_le_left (le_max_left ..)))
  let g z := c.Q v s (t + u.shift z)
  have cv : ConvexOn ℝ Set.univ g :=
    Laws.convex c v (fun _ ↦ s) (fun _ ↦ .inr (fun _ ↦ rfl)) t u
  suffices g x ≤ g 0 + x * c.ent f by simpa [g] using this
  refine ray cv (∑ i, (s' i - s i) * F.e (c.desk i)) (fun a ha ↦ ?_)
  rw [sub_zero, zero_add, add_comm, ← mul_assoc]

  refine le_trans ?_ (add_le_add_left (c.Q_aligned v e (mul_nonneg (by linarith) hx) f) _)
  rw [← Laws.ready c v hs]
  exact c.Q_mono v s (Test.add_le.mpr
    ⟨ht.trans Test.snd_le, (Test.shift_mono hu _).trans Test.fst_le⟩)

/-- Adding a request, given that a shallower version would be free. -/
theorem Q_add_le {f : c.Ω → A} (t : Test (F.ports v) c.Ω)
    {u} (h : u ≤ Test.exact d f) {x : ℝ} (hx : 0 ≤ x)
    (free : u.shift (-x) ≤ t + c.reveals s) :
    c.Q v s (t + u) ≤ c.Q v s t + x * c.ent f := by
  have l := Test.shift_mono h (-x)
  rw [Test.exact_shift] at l
  simpa [c.Q_add_eq v s free] using c.Q_growth v s t l hx

@[simp] theorem Q_prod_fst (s') (t : Test (F.ports v) c.Ω) :
    (c.prod c').Q v (Sum.elim s s') (t.pull Prod.fst) = c.Q v s t := by
  simpa using Laws.prod c c' v s s' t 0

@[simp] theorem Q_prod_snd (s') (u : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s') (u.pull Prod.snd) = c'.Q v s' u := by
  simpa using Laws.prod c c' v s s' 0 u

section
variable [AddCommGroup A] {t : Test (F.ports v) A}

theorem Q_pull_free (h : t.Additive) (f : c.Ω → A) (u) {g : c.Ω → A}
    (free : t.pull g ≤ c.reveals s) :
    c.Q v s (t.pull (f + g) + u) = c.Q v s (t.pull f + u) := by
  apply le_antisymm
  · exact Laws.mono c v s (Test.add_le.mpr
      ⟨h.plus (Test.fst_le.trans Test.fst_le) (free.trans Test.snd_le),
       Test.snd_le.trans Test.fst_le⟩)
  · refine Laws.mono c v s (Test.add_le.mpr ⟨?_, Test.snd_le.trans Test.fst_le⟩)
    conv => lhs; rw [← add_sub_cancel_right f g]
    exact h.sub (Test.fst_le.trans Test.fst_le) (free.trans Test.snd_le)

theorem Q_free_snd (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A)
    (b : t.Bounded d) (hs : ∀ i, d ≤ s' i) (u : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s')
      (t.pull (fun p ↦ f p.1 + g p.2) + u.pull Prod.snd) =
    c.Q v s (t.pull f) + c'.Q v s' u := by
  have l : t.pull g ≤ c'.reveals s' :=
    c'.le_reveals hs (Test.bounded_pull.mpr b)
  have l' : t.pull (g ∘ Prod.snd) ≤ (c.prod c').reveals (Sum.elim s s') := by
    rw [reveals_prod, ← Test.pull_pull]
    exact (Test.pull_mono l Prod.snd).trans Test.snd_le
  refine ((c.prod c').Q_pull_free v _ h (f ∘ Prod.fst) _ l').trans ?_
  rw [← Test.pull_pull, Laws.prod]

/-- Triangular lower bound on flow cost with independent lists of desks. -/
theorem Q_triangular (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A)
    (u : Test (F.ports v) c'.Ω) :
    c.Q v s (t.pull f) + c'.Q v s' u ≤
    (c.prod c').Q v (Sum.elim s s')
      (t.pull (fun p ↦ f p.1 + g p.2) + u.pull Prod.snd) := by
  let move x := Sum.elim s (fun i ↦ s' i + x)

  have cv := Laws.convex (c.prod c') v move (by rintro (_|_) <;> simp [move])
    (t.pull (fun p ↦ f p.1 + g p.2)) (u.pull Prod.snd)
  obtain ⟨d, b⟩ := t.exists_bounded
  obtain ⟨a, ha⟩ := (Set.finite_range s').bddBelow
  rw [show Sum.elim s s' = move 0 by simp [move], ← Test.shift_zero (u.pull Prod.snd)]
  refine ray_flat cv (d - a) (fun x hx ↦ ?_)
  rw [Test.pull_shift, c.Q_free_snd c' v s _ h f g b, c'.Q_shift]
  intro i
  have l : a ≤ s' i := ha (Set.mem_range_self i)
  linarith

theorem Q_delete (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A) :
    c.Q v s (t.pull f) ≤
    (c.prod c').Q v (Sum.elim s s') (t.pull (fun p ↦ f p.1 + g p.2)) := by
  simpa using c.Q_triangular c' v s s' h f g 0

end

/-! Entropy -/

theorem ent_nonneg (f : c.Ω → A) : 0 ≤ c.ent f := c.Q_nonneg ..

theorem ent_mono {f : c.Ω → A} {g : c.Ω → B}
    (h : ∀ ⦃x y⦄, g x = g y → f x = f y) :
    c.ent f ≤ c.ent g :=
  c.Q_mono _ _ (Test.exact_le.mpr (fun _ _ a ↦ h (a.eq le_rfl)))

theorem ent_comp_le (g : A → B) (f : c.Ω → A) : c.ent (g ∘ f) ≤ c.ent f :=
  c.ent_mono (fun _ _ ↦ congrArg g)

theorem ent_comp_eq {g : A → B} (h : Function.Injective g) (f : c.Ω → A) :
    c.ent (g ∘ f) = c.ent f :=
  le_antisymm (c.ent_comp_le g f) (c.ent_mono (fun _ _ e ↦ h e))

@[simp] theorem ent_const (x : A) : c.ent (fun _ ↦ x) = 0 :=
  c.Q_eq_zero _ _ (Test.exact_le.mpr (fun _ _ _ ↦ rfl))

theorem ent_inj {f : c.Ω → A} (h : Function.Injective f) :
    c.ent f = ∑ i, F.e (c.desk i) := by
  rw [ent, c.Q_exact_inj _ 0 (fun _ ↦ zero_le_one) h]
  simp

@[simp] theorem ent_id : c.ent id = ∑ i, F.e (c.desk i) := c.ent_inj Function.injective_id

theorem ent_le (f : c.Ω → A) : c.ent f ≤ ∑ i, F.e (c.desk i) :=
  (c.ent_comp_le f id).trans (c.ent_id.le)

theorem Q_pair (f : c.Ω → A) (g : c.Ω → B) (d) :
    c.Q v s (.exact d (fun x ↦ (f x, g x))) =
      c.Q v s (.exact d f + .exact d g) := by
  apply le_antisymm
  · exact c.Q_mono v s (Test.exact_le.mpr (fun _ _ a ↦ Prod.ext
      (a.eq Test.fst_le) (a.eq Test.snd_le)))
  · apply c.Q_mono
    exact Test.add_le.mpr
      ⟨Test.exact_le.mpr (fun _ _ a ↦ congrArg Prod.fst (a.eq le_rfl)),
       Test.exact_le.mpr (fun _ _ a ↦ congrArg Prod.snd (a.eq le_rfl))⟩

theorem ent_pair_le (f : c.Ω → A) (g : c.Ω → B) :
    c.ent (fun x ↦ (f x, g x)) ≤ c.ent f + c.ent g := by
  rw [ent, c.Q_pair, ← one_mul (c.ent g)]
  refine c.Q_add_le _ _ _ le_rfl zero_le_one ?_
  exact (c.le_reveals (d := 0) (fun _ ↦ le_rfl) (by simp)).trans Test.snd_le

omit [Laws F] in
theorem zero_prod : (0 : (c.prod c').I → ℝ) = Sum.elim (0 : c.I → ℝ) (0 : c'.I → ℝ) := by
  funext i; cases i <;> rfl

theorem ent_prod_fst (f : c.Ω → A) :
    (c.prod c').ent (fun p ↦ f p.1) = c.ent f := by
  rw [ent, zero_prod c c']
  exact c.Q_prod_fst c' none 0 0 (.exact 1 f)

theorem ent_prod_snd (g : c'.Ω → B) :
    (c.prod c').ent (fun p ↦ g p.2) = c'.ent g := by
  rw [ent, zero_prod c c']
  exact c.Q_prod_snd c' none 0 0 (.exact 1 g)

theorem ent_prod (f : c.Ω → A) (g : c'.Ω → B) :
    (c.prod c').ent (fun p ↦ (f p.1, g p.2)) = c.ent f + c'.ent g := by
  rw [ent, zero_prod c c', Q_pair]
  exact Laws.prod c c' none 0 0 (.exact 1 f) (.exact 1 g)

theorem ent_triangular [AddCommGroup A] (f : c.Ω → A) (g : c'.Ω → A) (u : c'.Ω → B) :
    c.ent f + c'.ent u ≤ (c.prod c').ent (fun p ↦ (f p.1 + g p.2, u p.2)) := by
  unfold ent
  rw [zero_prod c c', Q_pair]
  exact c.Q_triangular c' none 0 0 (Test.additive_exact_id (d := 1)) f g (.exact 1 u)

end Ctx

theorem Packet.ent {F : Flow} [Laws F] {A} (p : Packet F A) :
    (Ctx.single p.desk).ent p.signal = F.e p.desk :=
  (Ctx.single p.desk).ent_comp_eq p.inj id

theorem e_nonneg (F : Flow) [Laws F] (d : F.Desk) : 0 ≤ F.e d := (Ctx.single d).ent_nonneg id

end OAI.NumberTheory.RankCircuits.Flow
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_Deck -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

structure Var (F : Flow) (A : Type) where
  ctx : F.Ctx
  start : ctx.I → ℝ
  signal : ctx.Ω → A

variable {F : Flow} {A B C D : Type}


inductive Var.Rel : Var F A → Var F A → Prop
  | reindex {c c' : F.Ctx} {s s' f f'}
      (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
      (ha : ∀ i, c.desk i = c'.desk (a i))
      (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
      (hs : ∀ i, s i = s' (a i))
      (hf : ∀ x, f x = f' (b x)) : Rel ⟨c, s, f⟩ ⟨c', s', f'⟩
  | drop (c c' : F.Ctx) (s s') (f : c.Ω → A) :
      Rel ⟨c.prod c', Sum.elim s s', f ∘ Prod.fst⟩ ⟨c, s, f⟩

def Deck (F : Flow) (A : Type) := Quot (@Var.Rel F A)

namespace Deck

def mk (c : F.Ctx) (s : c.I → ℝ) (f : c.Ω → A) : Deck F A := Quot.mk _ ⟨c, s, f⟩


theorem induction {motive : Deck F A → Prop}
    (x : Deck F A) (mk : ∀ c s f, motive (mk c s f)) : motive x :=
  Quot.ind (fun _ ↦ mk ..) x

theorem exists_mk (x : Deck F A) : ∃ c s f, mk c s f = x := by
  induction x using induction
  exact ⟨_, _, _, rfl⟩

variable (c c' c'' : F.Ctx)

theorem reindex {s s'} {f : c.Ω → A} {f'}
    (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
    (ha : ∀ i, c.desk i = c'.desk (a i))
    (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
    (hs : ∀ i, s i = s' (a i))
    (hf : ∀ x, f x = f' (b x)) :
    mk c s f = mk c' s' f' :=
  Quot.sound (.reindex a b ha hb hs hf)

theorem swap (s s') (f : (c.prod c').Ω → A) :
    mk (c.prod c') (Sum.elim s s') f =
    mk (c'.prod c) (Sum.elim s' s) (fun p ↦ f (p.2, p.1)) :=
  reindex _ _ (Equiv.sumComm ..) (Equiv.prodComm ..)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) <;> rfl) (fun _ ↦ rfl)

theorem assoc (s s' s'') (f : (c.prod (c'.prod c'')).Ω → A) :
    mk ((c.prod c').prod c'') (Sum.elim (Sum.elim s s') s'')
        (fun p ↦ f (p.1.1, p.1.2, p.2)) =
    mk (c.prod (c'.prod c'')) (Sum.elim s (Sum.elim s' s'')) f :=
  reindex _ _ (Equiv.sumAssoc ..) (Equiv.prodAssoc ..)
    (by rintro ((_ | _)|_) <;> rfl) (by rintro ((_ | _)|_) _ <;> rfl)
    (by rintro ((_ | _)|_) <;> rfl) (fun _ ↦ rfl)

theorem fst (s s') (f : c.Ω → A) :
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.1) =
    mk c s f :=
  Quot.sound (.drop ..)

theorem snd (s s') (f : c'.Ω → A) :
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.2) =
    mk c' s' f := by
  rw [swap]
  exact fst c' c s' s f

/-! Operations -/

def push (x : Deck F A) (g : A → B) : Deck F B :=
  Quot.lift (fun v ↦ mk v.ctx v.start (g ∘ v.signal)) (by
    intro v w h
    cases h with
    | reindex a b ha hb hs hf =>
      exact reindex _ _ a b ha hb hs (fun x ↦ congrArg g (hf x))
    | drop d d' s s' f => exact fst d d' s s' (g ∘ f)) x

def retime (x : Deck F A) (h : ℝ → ℝ) : Deck F A :=
  Quot.lift (fun v ↦ mk v.ctx (h ∘ v.start) v.signal) (by
    intro v w e
    cases e with
    | reindex a b ha hb hs hf =>
      exact reindex _ _ a b ha hb (fun i ↦ congrArg h (hs i)) hf
    | drop d d' s s' f =>
      dsimp
      rw [show h ∘ Sum.elim s s' = Sum.elim (h ∘ s) (h ∘ s') by
        funext i; cases i <;> rfl]
      exact fst ..) x

def merge (g : A → B → C) (v : Var F A) (w : Var F B) :=
  mk (v.ctx.prod w.ctx) (Sum.elim v.start w.start)
    (fun p ↦ g (v.signal p.1) (w.signal p.2))

theorem merge_swap (g : A → B → C) (v : Var F A) (w : Var F B) :
    merge g v w = merge (fun y x ↦ g x y) w v := by
  rw [merge, swap]; rfl

theorem merge_congr (g : A → B → C) (v : Var F A) (w w' : Var F B)
    (h : w.Rel w') : merge g v w = merge g v w' := by
  unfold merge
  cases h with
  | reindex a b ha hb hs hf =>
    refine reindex _ _ ((Equiv.refl _).sumCongr a) ((Equiv.refl _).prodCongr b)
      (by rintro (_|i); exact rfl; exact ha i) ?_ ?_ ?_
    · rintro (_|i) p
      · rfl
      · exact hb i p.2
    · rintro (_|i)
      · rfl
      · exact hs i
    · exact fun p ↦ congrArg (g (v.signal p.1)) (hf p.2)
  | drop d d' s s' f =>
    dsimp
    rw [← assoc]
    exact fst (v.ctx.prod d) d' (Sum.elim v.start s) s'
      (fun p ↦ g (v.signal p.1) (f p.2))

def prod : Deck F A → Deck F B → Deck F (A × B) :=
  Quot.lift₂ (merge Prod.mk) (merge_congr _)
    (fun _ _ _ h ↦ (merge_swap ..).trans
      ((merge_congr _ _ _ _ h).trans (merge_swap ..).symm))

end Deck

abbrev Ctx.nil (F : Flow) : F.Ctx := Ctx.ofFamily (fun i : Empty ↦ nomatch i)

namespace Deck

def point (a : A) : Deck F A := mk (.nil F) 0 (fun _ ↦ a)

variable (c c' : F.Ctx) (s : c.I → ℝ) (s' : c'.I → ℝ)
variable (x : Deck F A) (y : Deck F B) (z : Deck F C)

theorem mk_const (a : A) : mk c s (fun _ ↦ a) = point a :=
  (fst c (.nil F) s 0 (fun _ ↦ a)).symm.trans (snd c (.nil F) s 0 (fun _ ↦ a))

theorem push_mk (f : c.Ω → A) (g : A → B) :
    (mk c s f).push g = mk c s (g ∘ f) := rfl

theorem retime_mk (f : c.Ω → A) (h) :
    (mk c s f).retime h = mk c (h ∘ s) f := rfl

theorem prod_mk (f : c.Ω → A) (g : c'.Ω → B) :
    (mk c s f).prod (mk c' s' g) =
      mk (c.prod c') (Sum.elim s s') (fun p ↦ (f p.1, g p.2)) := rfl

@[simp] theorem push_point (a : A) (g : A → B) :
    (point a : Deck F A).push g = point (g a) := rfl

@[simp] theorem push_id : x.push id = x := by induction x using induction; rfl
@[simp] theorem push_const (b : B) : x.push (fun _ ↦ b) = point b := by
  induction x using induction; exact mk_const ..

@[simp] theorem push_push (f : A → B) (g : B → C) :
    (x.push f).push g = x.push (g ∘ f) := by induction x using induction; rfl

@[simp] theorem prod_push (f : A → C) (g : B → D) :
    (x.push f).prod (y.push g) = (x.prod y).push (Prod.map f g) := by
  induction x using induction; induction y using induction; rfl

@[simp] theorem point_prod (a : A) :
    (point a).prod y = y.push (fun b ↦ (a, b)) := by
  induction y using induction with
  | mk d s f => exact snd (.nil F) d 0 s (fun p ↦ (a, f p))

@[simp] theorem prod_point (b : B) :
    x.prod (point b) = x.push (fun a ↦ (a, b)) := by
  induction x using induction with
  | mk d s f => exact fst d (.nil F) s 0 (fun p ↦ (f p, b))

@[simp] theorem push_fst : (x.prod y).push Prod.fst = x := by
  induction x using induction; induction y using induction
  exact fst ..

@[simp] theorem push_snd : (x.prod y).push Prod.snd = y := by
  induction x using induction; induction y using induction
  exact snd ..

theorem prod_comm : x.prod y = (y.prod x).push Prod.swap := by
  induction x using induction; induction y using induction
  rw [prod_mk, swap]
  rfl

theorem prod_assoc : (x.prod y).prod z =
    (x.prod (y.prod z)).push (fun p ↦ ((p.1, p.2.1), p.2.2)) := by
  induction x using induction; induction y using induction; induction z using induction
  rw [prod_mk, prod_mk, prod_mk, prod_mk, push_mk, ← assoc]

  rfl

@[simp] theorem retime_point (a : A) (h) :
    (point a : Deck F A).retime h = point a :=
  mk_const _ _ _

@[simp] theorem retime_id : x.retime id = x := by induction x using induction; rfl

@[simp] theorem retime_retime (g h) :
    (x.retime g).retime h = x.retime (h ∘ g) := by induction x using induction; rfl

@[simp] theorem retime_push (f : A → B) (h) :
    (x.push f).retime h = (x.retime h).push f := by induction x using induction; rfl

@[simp] theorem retime_prod (h) :
    (x.prod y).retime h = (x.retime h).prod (y.retime h) := by
  induction x using induction; induction y using induction
  rw [prod_mk, retime_mk, retime_mk, retime_mk, prod_mk]
  congr 1
  funext i; cases i <;> rfl

/-! Support -/

def support (x : Deck F A) : Set A :=
  Quot.lift (fun v ↦ Set.range v.signal) (by
    intro v w e
    cases e with
    | reindex a b ha hb hs hf =>
      dsimp
      rw [funext hf]
      exact b.surjective.range_comp _
    | drop d d' s s' f =>
      exact Prod.fst_surjective.range_comp f) x

@[simp] theorem support_mk (f : c.Ω → A) :
    (mk c s f).support = Set.range f := rfl

theorem support_finite : x.support.Finite := by
  induction x using induction
  exact Set.finite_range _

theorem support_nonempty : x.support.Nonempty := by
  induction x using induction
  exact Set.range_nonempty _

@[simp] theorem support_point (a : A) :
    (point a : Deck F A).support = {a} :=
  by rw [point, support_mk, Set.range_const]

@[simp] theorem support_push (f : A → B) :
    (x.push f).support = f '' x.support := by
  induction x using induction; simp [push_mk, Set.range_comp]

@[simp] theorem support_prod :
    (x.prod y).support = x.support ×ˢ y.support := by
  induction x using induction; induction y using induction
  rw [prod_mk, support_mk, support_mk, support_mk]
  ext ⟨a, b⟩
  exact ⟨by rintro ⟨⟨i, j⟩, h⟩; exact ⟨⟨i, congrArg Prod.fst h⟩, ⟨j, congrArg Prod.snd h⟩⟩,
    by rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩; exact ⟨(i, j), rfl⟩⟩

@[simp] theorem support_retime (h) : (x.retime h).support = x.support := by
  induction x using induction; rfl

theorem push_congr {f g : A → B} (h : x.support.EqOn f g) :
    x.push f = x.push g := by
  induction x using induction
  rw [push_mk, push_mk]
  exact congrArg _ (funext (fun i ↦ h (Set.mem_range_self i)))

/-! The convolution monoid -/

variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

instance : Zero (Deck F A) := ⟨point 0⟩
instance : Add (Deck F A) := ⟨fun x y ↦ (x.prod y).push (fun p ↦ p.1 + p.2)⟩

theorem zero_def : (0 : Deck F A) = point 0 := rfl
theorem add_def (x y : Deck F A) :
    x + y = (x.prod y).push (fun p ↦ p.1 + p.2) := rfl

theorem add_mk (f : c.Ω → A) (g : c'.Ω → A) :
    mk c s f + mk c' s' g =
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.1 + g p.2) := rfl

instance : AddCommMonoid (Deck F A) := {
  zero_add x := by
    rw [zero_def, add_def, point_prod, push_push]
    simp only [Function.comp_def, zero_add]
    exact x.push_id
  , add_zero x := by
    rw [zero_def, add_def, prod_point, push_push]
    simp only [Function.comp_def, add_zero]
    exact x.push_id
  , add_comm x y := by
    rw [add_def, add_def, x.prod_comm y, push_push]
    exact push_congr _ (fun _ _ ↦ add_comm ..)
  , add_assoc x y z := by
    induction x using induction; induction y using induction; induction z using induction
    rw [add_mk, add_mk, add_mk, add_mk, ← assoc]
    simp only [add_assoc]
  nsmul := nsmulRec
}

def map (x : Deck F A) (f : A →+ B) : Deck F B := x.push f

@[simp] theorem map_point (a : A) (f : A →+ B) :
    (point a : Deck F A).map f = point (f a) := rfl

theorem map_mk (f : c.Ω → A) (g : A →+ B) :
    (mk c s f).map g = mk c s (g ∘ f) := rfl

@[simp] theorem map_id : x.map (.id A) = x := x.push_id
@[simp] theorem map_bot : x.map (0 : A →+ B) = 0 := x.push_const 0

@[simp] theorem map_map (f : A →+ B) (g : B →+ C) :
    (x.map f).map g = x.map (g.comp f) := x.push_push f g

@[simp] theorem zero_map (f : A →+ B) : (0 : Deck F A).map f = 0 := by
  rw [zero_def, zero_def, map_point, map_zero]

@[simp] theorem add_map (x y : Deck F A) (f : A →+ B) :
    (x + y).map f = x.map f + y.map f := by
  unfold map
  rw [add_def, add_def, prod_push, push_push, push_push]
  exact push_congr _ (fun _ _ ↦ map_add ..)

def mapHom (F : Flow) (f : A →+ B) : Deck F A →+ Deck F B where
  toFun x := x.map f
  map_zero' := zero_map f
  map_add' x y := add_map x y f

@[simp] theorem nsmul_map (n : ℕ) (f : A →+ B) :
    (n • x).map f = n • x.map f :=
  map_nsmul (mapHom F f) n x

variable {ι : Type*}

@[simp] theorem sum_map (s : Finset ι) (x : ι → Deck F A) (f : A →+ B) :
    (∑ i ∈ s, x i).map f = ∑ i ∈ s, (x i).map f :=
  map_sum (mapHom F f) x s

theorem map_congr {f g : A →+ B} (h : x.support.EqOn f g) :
    x.map f = x.map g := x.push_congr h

@[simp] theorem map_fst : (x.prod y).map (.fst ..) = x := x.push_fst y
@[simp] theorem map_snd : (x.prod y).map (.snd ..) = y := x.push_snd y

@[simp] theorem map_prodMap [AddCommGroup D] (f : A →+ C) (g : B →+ D) :
    (x.prod y).map (f.prodMap g) = (x.map f).prod (y.map g) :=
  (x.prod_push y f g).symm

theorem prod_eq : x.prod y = x.map (.inl ..) + y.map (.inr ..) := by
  rw [add_def, ← map_prodMap, map, push_push]
  nth_rw 1 [← (x.prod y).push_id]
  apply push_congr
  intro p _
  simp

@[simp] theorem zero_prod : (0 : Deck F A).prod y = y.map (.inr ..) := by
  rw [prod_eq, zero_map, zero_add]

@[simp] theorem prod_zero : x.prod (0 : Deck F B) = x.map (.inl ..) := by
  rw [prod_eq, zero_map, add_zero]

theorem add_prod (x' : Deck F A) (y' : Deck F B) :
    (x + x').prod (y + y') = x.prod y + x'.prod y' := by
  simp only [prod_eq, add_map]
  rw [add_add_add_comm]

theorem nsmul_prod (n : ℕ) :
    n • (x.prod y) = (n • x).prod (n • y) := by
  rw [prod_eq, prod_eq, nsmul_map, nsmul_map, smul_add]

theorem sum_prod (s : Finset ι) (x : ι → Deck F A) (y : ι → Deck F B) :
    (∑ i ∈ s, x i).prod (∑ i ∈ s, y i) = ∑ i ∈ s, (x i).prod (y i) := by
  simp only [prod_eq, sum_map, Finset.sum_add_distrib]

@[simp] theorem retime_zero (h) : (0 : Deck F A).retime h = 0 := retime_point ..

@[simp] theorem retime_add (x y : Deck F A) (h) :
    (x + y).retime h = x.retime h + y.retime h := by simp [add_def]

@[simp] theorem retime_map (f : A →+ B) (h) :
    (x.map f).retime h = (x.retime h).map f := x.retime_push f h

@[simp] theorem retime_sum (s : Finset ι) (x : ι → Deck F A) (h) :
    (∑ i ∈ s, x i).retime h = ∑ i ∈ s, (x i).retime h :=
  map_sum (show Deck F A →+ Deck F A from
    ⟨⟨(·.retime h), retime_zero h⟩, fun _ _ ↦ retime_add ..⟩) x s

def flip : Deck F A := x.map (-AddMonoidHom.id _)

@[simp] theorem flip_flip : x.flip.flip = x := by
  rw [flip, flip, map_map]
  exact (x.map_congr (g := .id A) (fun a _ ↦ neg_neg a)).trans x.map_id

@[simp] theorem flip_zero : (0 : Deck F A).flip = 0 := zero_map _
@[simp] theorem flip_add (x y : Deck F A) : (x + y).flip = x.flip + y.flip := add_map ..

theorem map_opposite (f : A →+ B) : x.map (-f) = (x.map f).flip := by
  rw [flip, map_map]
  rfl

@[simp] theorem map_flip (f : A →+ B) : x.flip.map f = (x.map f).flip := by
  rw [← map_opposite, flip, map_map]
  exact x.map_congr (fun a _ ↦ map_neg f a)

@[simp] theorem flip_prod : (x.prod y).flip = x.flip.prod y.flip :=
  x.map_prodMap y (-AddMonoidHom.id A) (-AddMonoidHom.id B)

@[simp] theorem support_zero : (0 : Deck F A).support = {0} := support_point _

@[simp] theorem support_map (f : A →+ B) : (x.map f).support = f '' x.support :=
  x.support_push f

open scoped Pointwise in
@[simp] theorem support_add (x y : Deck F A) :
    (x + y).support = x.support + y.support := by
  rw [add_def, support_push, support_prod, Set.image_prod]
  rfl

end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_DPI -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Ctx

variable {F : Flow} [Laws F] {A B : Type}
variable (c y x : Ctx F) (v : Option F.V)
variable (s : c.I → ℝ) (r : x.I → ℝ) {w d : ℝ}

theorem ent_assoc (f : (c.prod (y.prod x)).Ω → A) :
    ((c.prod y).prod x).ent (fun p ↦ f (p.1.1, p.1.2, p.2)) =
    (c.prod (y.prod x)).ent f := by
  exact Laws.reindex ((c.prod y).prod x) (c.prod (y.prod x))
    (Equiv.sumAssoc ..) (Equiv.prodAssoc ..)
    (by rintro ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> intro <;> rfl) none 0 (.exact 1 f)

private theorem charge_sum (w) :
    (∑ i : (c.prod x).I, ((Sum.elim s r i + w) -
      Sum.elim s (fun j ↦ r j + w) i) * F.e ((c.prod x).desk i)) =
    w * c.ent id := by
  rw [Fintype.sum_sum_type, ent_id, Finset.mul_sum]
  simp

/-- The masked motion estimate underlying DPI. It only involves a comparison
of tests, exact signal costs, and the ready operation. -/
theorem Q_mask (hw : 0 ≤ w) {t m : Test (F.ports v) (c.prod x).Ω} {f : (c.prod x).Ω → A}
    (hf : t + m ≤ Test.exact d f)
    (decode : (c.prod x).reveals (Sum.elim s r) ≤ m + (x.reveals r).pull Prod.snd)
    (free : m ≤ (c.prod x).reveals (Sum.elim s r)) :
    (c.prod x).Q v (Sum.elim s r) t ≤
    (c.prod x).Q v (Sum.elim s (fun j ↦ r j + w)) t +
      w * ((c.prod x).ent f - c.ent id) := by
  let a := Sum.elim s r
  let b := Sum.elim s (fun j ↦ r j + w)
  have old : a ≤ b := by
    rintro (_|_)
    · exact le_rfl
    · exact le_add_of_nonneg_right hw
  have adv : b ≤ fun i ↦ a i + w := by
    rintro (_|_)
    · exact le_add_of_nonneg_right hw
    · exact le_rfl
  have step := Test.shift_mono decode w
  rw [reveals_shift, Test.add_shift, Test.pull_shift, reveals_shift] at step

  rw [mul_sub, ← add_sub_assoc, le_sub_iff_add_le]
  calc
    _ = (c.prod x).Q v b (t.shift w + (c.prod x).reveals (fun i ↦ a i + w)) := by
      rw [Laws.ready _ _ adv, Q_shift, ← charge_sum c x s r]
    _ ≤ (c.prod x).Q v b ((t + m).shift w) := by
      apply Laws.mono
      dsimp [b]
      rw [Test.add_shift, reveals_prod]
      exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,
        step.trans (add_le_add Test.snd_le Test.snd_le)⟩
    _ ≤ (c.prod x).Q v b (t + m) + w * (c.prod x).ent f := by
      simpa using (c.prod x).Q_growth v b 0 hf hw
    _ = _ := by
      rw [(c.prod x).Q_add_eq v b
        (free.trans (((c.prod x).reveals_mono old).trans Test.snd_le))]

variable [AddCommGroup A] [AddCommGroup B]

/-- DPI. An independent spectator list c, a target y with injective signal f and
common start d, and a source x starting no earlier. If adding a signal of x to
f costs little in entropy, then adding its contribution in an experiment costing
any additive test, to depth at most d+w, raises cost by at most w times this entropy
increase. -/
theorem Q_dpi {f : y.Ω → A} (inj : Function.Injective f)
    (g : x.Ω → A) (k : c.Ω → B) (l : A →+ B)
    {t : Test (F.ports v) B} (add : t.Additive)
    (hw : 0 ≤ w) (bound : t.Bounded (d + w)) (start : ∀ j, d ≤ r j) :
    ((c.prod y).prod x).Q v (Sum.elim (Sum.elim s (fun _ ↦ d)) r)
      (t.pull (fun p ↦ (k p.1.1 + l (f p.1.2)) + l (g p.2))) ≤
    (c.prod y).Q v (Sum.elim s (fun _ ↦ d))
      (t.pull (fun p ↦ k p.1 + l (f p.2))) +
      w * ((y.prod x).ent (fun p ↦ f p.1 + g p.2) - y.ent f) := by
  let b := c.prod y
  let a := b.prod x
  let sb := Sum.elim s (fun _ : y.I ↦ d)
  let mix (p : a.Ω) := f p.1.2 + g p.2
  let joint (p : a.Ω) := (p.1.1, mix p)
  let p₁ (p : a.Ω) := p.1.1
  let p₂ (p : a.Ω) := p.1.2

  let C : Test (F.ports v) a.Ω := (c.reveals s).pull p₁
  let Y : Test (F.ports v) a.Ω := (y.reveals (fun _ ↦ d)).pull p₂
  let X : Test (F.ports v) a.Ω := (x.reveals r).pull Prod.snd
  let mask := C + Test.exact d mix
  have rev : a.reveals (Sum.elim sb r) = C + Y + X := by
    unfold a b sb
    rw [reveals_prod, reveals_prod, Test.add_pull, Test.pull_pull, Test.pull_pull]
    rfl
  have knowX : Test.exact d Prod.snd ≤ X :=
    Test.pull_mono (x.exact_id_le_reveals start) Prod.snd
  have knowY : Test.exact d p₂ ≤ Y :=
    Test.pull_mono (y.exact_id_le_reveals (fun _ ↦ le_rfl)) p₂
  have decode : a.reveals (Sum.elim sb r) ≤ mask + X := by
    rw [rev]
    refine Test.add_le.mpr ⟨Test.add_le.mpr
      ⟨Test.fst_le.trans Test.fst_le, ?_⟩, Test.snd_le⟩
    apply (y.reveals_bounded (d := d) (fun _ ↦ le_rfl)).pull_le
    intro p q h
    have hx : p.2 = q.2 := h.eq (knowX.trans Test.snd_le)
    have hm : mix p = mix q := h.eq (Test.snd_le.trans Test.fst_le)
    unfold mix at hm
    rw [hx] at hm
    exact inj (add_right_cancel hm)
  have free : mask ≤ a.reveals (Sum.elim sb r) := by
    rw [rev]
    exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le, Test.exact_le.mpr fun _ _ h ↦

      congrArg₂ (· + ·)
        (congrArg f (h.eq ((knowY.trans Test.snd_le).trans Test.fst_le)))
        (congrArg g (h.eq (knowX.trans Test.snd_le)))⟩
  let h₀ (p : b.Ω) := k p.1 + l (f p.2)
  let T := t.pull (fun p : a.Ω ↦ h₀ p.1 + l (g p.2))
  obtain ⟨u, hu⟩ := (c.reveals (P := F.ports v) s).exists_bounded
  let e := max (d + w) u
  have read : T + mask ≤ Test.exact e joint := by
    refine Test.add_le.mpr ⟨?_, Test.add_le.mpr ⟨?_, ?_⟩⟩
    · apply (bound.mono (le_max_left ..)).pull_le
      intro p q h
      have hj := h.eq (f := joint) le_rfl
      change h₀ p.1 + l (g p.2) = h₀ q.1 + l (g q.2)
      simpa [joint, mix, h₀, add_assoc] using congrArg (fun z ↦ k z.1 + l z.2) hj
    · exact (hu.mono (le_max_right ..)).pull_le
        (fun _ _ h ↦ congrArg (fun p : c.Ω × A ↦ p.1) (h.eq (f := joint) le_rfl))
    · refine (Test.exact_mono (show d ≤ e from
        (le_add_of_nonneg_right hw).trans (le_max_left ..))).trans ?_
      exact Test.exact_le.mpr fun _ _ h ↦ congrArg Prod.snd (h.eq (f := joint) le_rfl)

  have ej : a.ent joint = c.ent id + (y.prod x).ent (fun p ↦ f p.1 + g p.2) :=
    (c.ent_assoc y x (fun p ↦ (p.1, f p.2.1 + g p.2.2))).trans
      (c.ent_prod (y.prod x) id (fun p ↦ f p.1 + g p.2))
  have eb : b.ent id = c.ent id + y.ent f := by
    rw [show y.ent f = y.ent id from y.ent_comp_eq inj id]
    exact c.ent_prod y id id
  have qt : a.Q v (Sum.elim sb (fun j ↦ r j + w)) T = b.Q v sb (t.pull h₀) := by
    have h := b.Q_free_snd x v sb (fun j ↦ r j + w) add h₀ (fun z ↦ l (g z))
      bound (fun j ↦ add_le_add_left (start j) _) 0
    rw [Test.zero_pull, add_zero, Q_zero, add_zero] at h
    exact h
  have step := b.Q_mask x v sb r hw read decode free
  rw [ej, eb, add_sub_add_left_eq_sub, qt] at step
  exact step

end OAI.NumberTheory.RankCircuits.Flow.Ctx
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_Rank -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Deck

variable {F : Flow} {A B C : Type}

/-- Cost in flow v of test t. -/
def rank (x : Deck F A) (v) (t : Test (F.ports v) A) : ℝ :=
  let p := Quot.out x
  p.ctx.Q v p.start (t.pull p.signal)

def ent (x : Deck F A) : ℝ :=
  (x.retime (fun _ ↦ 0)).rank none (.exact 1 id)

/-- A presentation from a common start and with an injective signal. -/
def FullAt (x : Deck F A) (d : ℝ) : Prop :=
  ∃ (c : F.Ctx) (f : c.Ω → A), Function.Injective f ∧ x = mk c (fun _ ↦ d) f

def StartsGE (x : Deck F A) (d : ℝ) : Prop :=
  ∃ (c : F.Ctx) (s : c.I → ℝ) (f : c.Ω → A), (∀ i, d ≤ s i) ∧ x = mk c s f

variable {d r : ℝ}

theorem FullAt.startsGE {x : Deck F A} (h : x.FullAt d) : x.StartsGE d := by
  obtain ⟨c, f, _, rfl⟩ := h
  exact ⟨c, _, f, fun _ ↦ le_rfl, rfl⟩

theorem FullAt.prod {x : Deck F A} {y : Deck F B} (h : x.FullAt d) (k : y.FullAt d) :
    (x.prod y).FullAt d := by
  obtain ⟨c, f, hi, rfl⟩ := h
  obtain ⟨c', g, ki, rfl⟩ := k
  refine ⟨c.prod c', (fun p ↦ (f p.1, g p.2)), ?_, ?_⟩
  · exact fun _ _ e ↦ Prod.ext (hi (congrArg Prod.fst e)) (ki (congrArg Prod.snd e))
  · rw [prod_mk]
    congr 1
    funext i; cases i <;> rfl

theorem FullAt.retime {x : Deck F A} (h : x.FullAt d) (g) :
    (x.retime g).FullAt (g d) := by
  obtain ⟨c, f, hi, rfl⟩ := h
  exact ⟨c, f, hi, rfl⟩

theorem StartsGE.mono {x : Deck F A} (h : x.StartsGE d) (l : r ≤ d) :
    x.StartsGE r := by
  obtain ⟨c, s, f, hi, rfl⟩ := h
  exact ⟨c, s, f, fun i ↦ l.trans (hi i), rfl⟩

theorem startsGE_reset (x : Deck F A) (d) :
    (x.retime (fun _ ↦ d)).StartsGE d := by
  induction x using induction with
  | mk c s f => exact ⟨c, (fun _ ↦ d), f, (fun _ ↦ le_rfl), rfl⟩

variable [Laws F] (x : Deck F A) (y : Deck F B) (v : Option F.V)

theorem rank_mk (c : F.Ctx) (s) (f : c.Ω → A) (t) :
    (mk c s f).rank v t = c.Q v s (t.pull f) := by
  let R : Var F A → ℝ := fun p ↦ p.ctx.Q v p.start (t.pull p.signal)
  have respect : ∀ a b, a.Rel b → R a = R b := by
    unfold R
    intro _ _ h
    cases h with
    | @reindex c c' s s' f f' i j hi hj hs hf =>
      dsimp
      rw [show s = s' ∘ i from funext hs, show f = f' ∘ j from funext hf, ← Test.pull_pull]
      exact Laws.reindex c c' i j hi hj v s' _
    | drop d d' s s' f =>
      dsimp
      rw [← Test.pull_pull, Ctx.Q_prod_fst]
  exact congrArg (Quot.lift R respect) (Quot.out_eq (mk c s f))

theorem ent_mk (c : F.Ctx) (s) (f : c.Ω → A) :
    (mk c s f).ent = c.ent f := by
  rw [ent, retime_mk, rank_mk]
  rfl

theorem rank_nonneg (t) : 0 ≤ x.rank v t := Ctx.Q_nonneg ..

@[simp] theorem rank_empty : x.rank v 0 = 0 := Ctx.Q_zero ..

theorem rank_mono {t u} (h : t ≤ u) : x.rank v t ≤ x.rank v u :=
  Ctx.Q_mono _ _ _ (Test.pull_mono h _)

@[simp] theorem rank_push (g : A → B) (t) :
    (x.push g).rank v t = x.rank v (t.pull g) := by
  induction x using induction; rw [push_mk, rank_mk, rank_mk, Test.pull_pull]

@[simp] theorem rank_point (a : A) (t) :
    (point a : Deck F A).rank v t = 0 := by
  rw [point, rank_mk]
  exact Ctx.Q_eq_zero _ _ _ (Test.pull_const ..)

theorem rank_shift (t) (d) :
    (x.retime (· + d)).rank v (t.shift d) = x.rank v t := by
  induction x using induction with
  | mk c s f =>
    rw [retime_mk, rank_mk, rank_mk, ← Test.pull_shift]
    exact c.Q_shift v s _ d

theorem rank_prod (t : Test (F.ports v) A) (u : Test (F.ports v) B) :
    (x.prod y).rank v (t.pull Prod.fst + u.pull Prod.snd) =
      x.rank v t + y.rank v u := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := y.exists_mk
  rw [prod_mk, rank_mk, rank_mk, rank_mk, ← Laws.prod]
  rw [Test.add_pull, Test.pull_pull, Test.pull_pull, Test.pull_pull, Test.pull_pull]
  rfl

theorem FullAt.rank_exact {x : Deck F A} (h : x.FullAt d) (l : d ≤ r) :
    x.rank v (.exact r id) = (r - d) * x.ent := by
  obtain ⟨c, f, hi, rfl⟩ := h
  rw [rank_mk, ent_mk, c.ent_inj hi, Finset.mul_sum]
  exact c.Q_exact_inj v (fun _ ↦ d) (fun _ ↦ l) hi

theorem StartsGE.rank_zero {x : Deck F A} (h : x.StartsGE d)
    {t : Test (F.ports v) A} (b : t.Bounded d) :
    x.rank v t = 0 := by
  obtain ⟨c, s, f, hi, rfl⟩ := h
  rw [rank_mk]
  exact c.Q_eq_zero _ _ (c.le_reveals hi (Test.bounded_pull.mpr b))

theorem StartsGE.rank_le {x : Deck F A} (h : x.StartsGE d)
    {t : Test (F.ports v) A} (l : d ≤ r) (b : t.Bounded r) :
    x.rank v t ≤ (r - d) * x.ent := by
  obtain ⟨c, s, f, hi, rfl⟩ := h
  rw [rank_mk, ent_mk]
  have b₁ : t.pull f ≤ Test.exact r f := b.pull_le (Test.exact_le.mp le_rfl)
  have b₂ : ((t.pull f).shift (-(r - d))).Bounded d := by
    simpa using (((Test.bounded_pull (f := f)).mpr b).shift (-(r - d)))
  simpa using c.Q_add_le v s 0 b₁ (sub_nonneg.mpr l)
    ((c.le_reveals hi b₂).trans Test.snd_le)

theorem ent_nonneg : 0 ≤ x.ent := rank_nonneg ..

theorem ent_le_log : x.ent ≤ Real.log (Nat.card x.support) := by
  induction x using induction
  rw [ent_mk, support_mk]
  exact Laws.size ..

omit [Laws F] in
@[simp] theorem ent_retime (g) : (x.retime g).ent = x.ent := by
  rw [ent, ent, retime_retime]; rfl

@[simp] theorem ent_point (a : A) : (point a : Deck F A).ent = 0 := by simp [ent]

theorem ent_push_le (f : A → B) : (x.push f).ent ≤ x.ent := by
  induction x using induction
  rw [push_mk, ent_mk, ent_mk]
  exact Ctx.ent_comp_le ..

theorem ent_push_eq {f : A → B} (h : Function.Injective f) : (x.push f).ent = x.ent := by
  induction x using induction
  rw [push_mk, ent_mk, ent_mk]
  exact Ctx.ent_comp_eq _ h _

@[simp] theorem ent_prod : (x.prod y).ent = x.ent + y.ent := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := y.exists_mk
  rw [prod_mk, ent_mk, ent_mk, ent_mk]
  exact c.ent_prod c' f g

theorem ent_pair_le (x : Deck F (A × B)) :
    x.ent ≤ (x.push Prod.fst).ent + (x.push Prod.snd).ent := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  rw [ent_mk, push_mk, push_mk, ent_mk, ent_mk]
  exact c.ent_pair_le (Prod.fst ∘ f) (Prod.snd ∘ f)

/-! Rank in abelian groups -/

variable [AddCommGroup A] [AddCommGroup B]

theorem rank_map (f : A →+ B) (t) :
    (x.map f).rank v t = x.rank v (t.pull f) :=
  x.rank_push v f t

@[simp] theorem rank_zero (t) : (0 : Deck F A).rank v t = 0 := rank_point ..

theorem rank_triangular (z : Deck F (A × B))
    {t : Test (F.ports v) A} (h : t.Additive) (u : Test (F.ports v) B) :
    x.rank v t + (z.map (.snd ..)).rank v u ≤
    (x.map (.inl ..) + z).rank v (t.pull Prod.fst + u.pull Prod.snd) := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := z.exists_mk
  rw [map_mk, map_mk, add_mk, rank_mk, rank_mk, rank_mk,
    Test.add_pull, Test.pull_pull, Test.pull_pull]
  have l := c.Q_triangular c' v s s' h f (Prod.fst ∘ g) (u.pull (Prod.snd ∘ g))
  rw [Test.pull_pull] at l
  simpa [Function.comp_def] using l

theorem rank_le_add (z : Deck F A) {t : Test (F.ports v) A} (h : t.Additive) :
    x.rank v t ≤ (x + z).rank v t := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := z.exists_mk
  rw [add_mk, rank_mk, rank_mk]
  exact c.Q_delete c' v s s' h f g

/-- Quantitative DPI, with spectator b. -/
theorem dpi (v : Option F.V) {y x : Deck F A} (hy : y.FullAt d) (hx : x.StartsGE d)
    (b : Deck F B) (f : A →+ B) {t : Test (F.ports v) B} (add : t.Additive)
    {w : ℝ} (hw : 0 ≤ w) (bound : t.Bounded (d + w)) :
    (b + y.map f + x.map f).rank v t ≤
      (b + y.map f).rank v t + w * ((y + x).ent - y.ent) := by
  obtain ⟨c, s, k, rfl⟩ := b.exists_mk
  obtain ⟨cy, i, hi, rfl⟩ := hy
  obtain ⟨cx, r, g, hr, rfl⟩ := hx
  simp only [map_mk, add_mk, rank_mk, ent_mk]
  exact c.Q_dpi cy cx v s r hi g k f add hw bound hr

theorem dpi' (v : Option F.V) {y x : Deck F A} (hy : y.FullAt d) (hx : x.StartsGE d)
    {t : Test (F.ports v) A} (add : t.Additive)
    {w : ℝ} (hw : 0 ≤ w) (bound : t.Bounded (d + w)) :
    x.rank v t ≤ y.rank v t + w * ((y + x).ent - y.ent) := by
  refine (x.rank_le_add v y add).trans ?_
  rw [add_comm x y]
  simpa using dpi v hy hx 0 (.id A) add hw bound

/-- Untimed fullness. -/
def Full (x : Deck F A) : Prop := (x.retime (fun _ ↦ 0)).FullAt 0

omit [Laws F] [AddCommGroup A] in
theorem FullAt.full {x : Deck F A} (h : x.FullAt d) : x.Full :=
  h.retime _

omit [Laws F] [AddCommGroup A] in
theorem Full.reset {x : Deck F A} (h : x.Full) (d) : (x.retime (fun _ ↦ d)).FullAt d := by
  have k := FullAt.retime h (fun _ ↦ d)
  rw [retime_retime] at k
  exact k

omit [Laws F] [AddCommGroup A] [AddCommGroup B] in
theorem Full.prod {x : Deck F A} {y : Deck F B} (h : x.Full) (k : y.Full) :
    (x.prod y).Full := by
  rw [Full, retime_prod]
  exact FullAt.prod h k

theorem Full.ent_dpi {y : Deck F A} (h : y.Full)
    (x : Deck F A) (b : Deck F B) (f : A →+ B) :
    (b + y.map f + x.map f).ent ≤
      (b + y.map f).ent + ((y + x).ent - y.ent) := by
  have l := dpi none h (x.startsGE_reset 0) (b.retime (fun _ ↦ 0)) f
    (Test.additive_exact_id (d := 1)) zero_le_one (by simp)
  rw [← retime_map, ← retime_map, ← retime_add, ← retime_add, one_mul,
    ← retime_add, ent_retime, ent_retime] at l
  exact l

/-! Entropy and convolution -/

theorem ent_map_le (f : A →+ B) : (x.map f).ent ≤ x.ent := x.ent_push_le f
theorem ent_map_eq {f : A →+ B} (h : Function.Injective f) : (x.map f).ent = x.ent :=
  x.ent_push_eq h

@[simp] theorem ent_zero : (0 : Deck F A).ent = 0 := ent_point _
@[simp] theorem ent_flip : x.flip.ent = x.ent :=
  x.ent_map_eq (f := -AddMonoidHom.id A) neg_injective

theorem ent_le_add (z : Deck F A) : x.ent ≤ (x + z).ent := by
  rw [ent, ent, retime_add]
  exact rank_le_add _ _ _ Test.additive_exact_id

theorem ent_le_add' (z : Deck F A) : z.ent ≤ (x + z).ent := by
  rw [add_comm]
  exact z.ent_le_add x

theorem ent_add_le (z : Deck F A) : (x + z).ent ≤ x.ent + z.ent :=
  ((x.prod z).ent_push_le (fun p ↦ p.1 + p.2)).trans (ent_prod ..).le

theorem ent_nsmul_le (n : ℕ) : (n • x).ent ≤ n * x.ent := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (ent_add_le ..).trans (add_le_add_left ih _)

theorem ent_fst_snd (z : Deck F (A × B)) :
    z.ent ≤ (z.map (.fst ..)).ent + (z.map (.snd ..)).ent :=
  z.ent_pair_le

theorem ent_triangular (z : Deck F (A × B)) :
    x.ent + (z.map (.snd ..)).ent ≤ (x.map (.inl ..) + z).ent := by
  obtain ⟨c, s, f, rfl⟩ := x.exists_mk
  obtain ⟨c', s', g, rfl⟩ := z.exists_mk
  rw [map_mk, map_mk, add_mk, ent_mk, ent_mk, ent_mk]
  simpa [Function.comp_def, Prod.add_def] using
    c.ent_triangular c' f (Prod.fst ∘ g) (Prod.snd ∘ g)

private theorem ent_shear (z : Deck F (A × B)) (f : A →+ B) :
    z.ent ≤ (z.map (.fst ..)).ent +
      (z.map (.snd .. - f.comp (.fst ..))).ent := by
  let g : A × B →+ A × B :=
    (AddMonoidHom.fst ..).prod (AddMonoidHom.snd .. - f.comp (.fst ..))
  have inj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    change (a, b - f a) = (c, d - f c) at h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    simp_all
  nth_rw 1 [← z.ent_map_eq inj]
  have l := (z.map g).ent_fst_snd
  rw [map_map, map_map] at l
  exact l

/-- Key mixed Ruzsa inequality, entropy of independent sum.
No fullness or grading. -/
theorem ruzsa_map (x z : Deck F A) (b : Deck F B) (f : A →+ B) :
    x.ent + (z.map f + b).ent ≤
      (x + z).ent + ((x.map f).flip + b).ent := by

  let i := AddMonoidHom.inl A B
  let j := AddMonoidHom.inr A B
  let k := (AddMonoidHom.id A).prod f
  let r := AddMonoidHom.snd A B - f.comp (.fst ..)
  let p := z.map k + b.map j
  have l := (x.ent_triangular p).trans ((x.map i + p).ent_shear f)
  have s : p.map (.snd ..) = z.map f + b := by
    unfold p
    rw [add_map, map_map, map_map]
    exact congrArg (z.map f + ·) b.map_id
  have h : (x.map i + p).map (.fst ..) = x + z := by
    unfold p
    rw [add_map, add_map, map_map, map_map, map_map]
    change x.map (.id A) + (z.map (.id A) + b.map 0) = _
    simp
  have hr : (x.map i + p).map r = (x.map f).flip + b := by
    unfold p
    rw [add_map, add_map, map_map, map_map, map_map]
    rw [show r.comp i = -f by ext; simp [r, i],
        show r.comp k = 0 by ext; simp [r, k],
        show r.comp j = .id B by ext; simp [r, j]]
    rw [map_opposite, map_bot, map_id, zero_add]
  rw [s, h, hr] at l
  exact l
theorem ent_change (x z : Deck F A) (f : A →+ B) :
    x.ent + (z.map f).ent ≤ (x + z).ent + (x.map f).ent := by
  simpa using ruzsa_map x z 0 f

theorem ruzsa (x z w : Deck F A) :
    x.ent + (z + w).ent ≤ (x + z).ent + (x.flip + w).ent := by
  simpa using ruzsa_map x z w (.id A)

/-- The entropy doubling defect. -/
def defect (x : Deck F A) : ℝ := (x + x).ent - x.ent

theorem defect_nonneg : 0 ≤ x.defect := sub_nonneg.mpr (x.ent_le_add x)
theorem defect_le : x.defect ≤ x.ent := sub_le_comm.mpr (by linarith [x.ent_add_le x])

theorem ent_add_flip : (x + x.flip).ent ≤ x.ent + 2 * x.defect := by
  have h := ruzsa x x x.flip
  rw [← flip_add, ent_flip] at h
  unfold defect
  linarith

@[simp] theorem defect_prod : (x.prod y).defect = x.defect + y.defect := by
  unfold defect
  rw [← add_prod, ent_prod, ent_prod]
  ring

omit [Laws F] in
theorem StartsGE.map {x : Deck F A} (h : x.StartsGE d) (f : A →+ B) :
    (x.map f).StartsGE d := by
  obtain ⟨c, s, g, hs, rfl⟩ := h
  exact ⟨c, s, f ∘ g, hs, rfl⟩

omit [Laws F] in
theorem prod_coprod [AddCommGroup C] (f : A →+ C) (g : B →+ C) :
    (x.prod y).map (f.coprod g) = x.map f + y.map g := by
  rw [prod_eq, add_map, map_map, map_map,
    AddMonoidHom.coprod_comp_inl, AddMonoidHom.coprod_comp_inr]

def antidiag (A : Type) [AddCommGroup A] : A →+ A × A :=
  (AddMonoidHom.id _).prod (-AddMonoidHom.id _)

omit [Laws F] in
theorem coprod_antidiag (f g : A →+ B) :
    (f.coprod g).comp (antidiag A) = f - g := by
  ext; simp [antidiag, sub_eq_add_neg]

theorem fusion_excess :
    ((x.prod x) + x.map (antidiag A)).ent - (x.prod x).ent ≤ 3 * x.defect := by
  have h := ((x.prod x) + x.map (antidiag A)).ent_fst_snd
  rw [add_map, map_fst, map_map, add_map, map_snd, map_map] at h
  change _ ≤ (x + x.map (.id A)).ent + (x + x.flip).ent at h
  rw [map_id] at h
  rw [ent_prod]
  linarith [x.ent_add_flip, show x.defect = (x + x).ent - x.ent from rfl]

/-- Fusion: a third copy through the difference of the first two arrows
is absorbed up to a defect toll, even for probe tests. -/
theorem FullAt.rank_fusion {x : Deck F A} (h : x.FullAt d) (b : Deck F B)
    (f g : A →+ B) {t : Test (F.ports v) B} (add : t.Additive)
    {w : ℝ} (hw : 0 ≤ w) (bound : t.Bounded (d + w)) :
    (b + (x.map f + x.map g) + x.map (f - g)).rank v t ≤
      (b + (x.map f + x.map g)).rank v t + w * (3 * x.defect) := by
  have l := dpi v (h.prod h) (h.startsGE.map (antidiag A)) b (f.coprod g) add hw bound
  rw [prod_coprod, map_map, coprod_antidiag] at l
  exact l.trans (add_le_add_right (mul_le_mul_of_nonneg_left x.fusion_excess hw) _)

end OAI.NumberTheory.RankCircuits.Flow.Deck
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_Pack -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {F : Flow} {A B : Type}

namespace Ctx

@[simp] theorem height_nil : (Ctx.nil F).height = 0 := by
  unfold height; exact Finset.sum_of_isEmpty _

@[simp] theorem height_single (d : F.Desk) : (Ctx.single d).height = F.ht d := by
  unfold height; rw [Fintype.sum_unique]

@[simp] theorem height_prod (c c' : F.Ctx) :
    (c.prod c').height = c.height + c'.height := by
  rw [height, Fintype.sum_sum_type]; rfl

end Ctx

namespace Deck

/-- An available height budget (not the final regularized height). -/
def Budget (x : Deck F A) (h : ℝ) : Prop :=
  ∃ (c : F.Ctx) (s : c.I → ℝ) (f : c.Ω → A), mk c s f = x ∧ c.height ≤ h

theorem budget_mk (c : F.Ctx) (s) (f : c.Ω → A) :
    (mk c s f).Budget c.height :=
  ⟨c, s, f, rfl, le_rfl⟩

theorem exists_budget (x : Deck F A) : ∃ h, x.Budget h := by
  induction x using induction; exact ⟨_, budget_mk ..⟩

theorem budget_point (a : A) : (point a : Deck F A).Budget 0 := by
  rw [point, ← Ctx.height_nil (F := F)]
  exact budget_mk ..

section
variable {x : Deck F A} {y : Deck F B} {h k : ℝ}

theorem Budget.nonneg [Laws F] (p : x.Budget h) : 0 ≤ h := by
  obtain ⟨_, _, _, _, l⟩ := p
  exact le_trans (Finset.sum_nonneg (fun _ _ ↦ Laws.ht_nonneg _)) l

theorem Budget.mono (p : x.Budget h) (l : h ≤ k) : x.Budget k := by
  obtain ⟨c, s, f, e, b⟩ := p
  exact ⟨c, s, f, e, b.trans l⟩

theorem Budget.push (p : x.Budget h) (g : A → B) : (x.push g).Budget h := by
  obtain ⟨c, s, f, rfl, l⟩ := p
  exact ⟨c, s, g ∘ f, rfl, l⟩

theorem Budget.prod (p : x.Budget h) (q : y.Budget k) :
    (x.prod y).Budget (h + k) := by
  obtain ⟨c, s, f, rfl, l⟩ := p
  obtain ⟨c', s', g, rfl, m⟩ := q
  rw [prod_mk]
  exact (budget_mk ..).mono (by rw [Ctx.height_prod]; exact add_le_add l m)

variable [AddCommGroup A] [AddCommGroup B]

theorem Budget.map (p : x.Budget h) (f : A →+ B) : (x.map f).Budget h :=
  p.push f

theorem budget_zero : (0 : Deck F A).Budget 0 := budget_point 0

theorem Budget.add {z : Deck F A} (p : x.Budget h) (q : z.Budget k) :
    (x + z).Budget (h + k) :=
  (p.prod q).push (fun a ↦ a.1 + a.2)

theorem budget_sum {ι : Type*} {s : Finset ι} {x : ι → Deck F A} {h : ι → ℝ}
    (p : ∀ i ∈ s, (x i).Budget (h i)) :
    (∑ i ∈ s, x i).Budget (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (budget_zero (F := F) (A := A))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (p i (Finset.mem_insert_self ..)).add
      (ih fun j hj ↦ p j (Finset.mem_insert_of_mem hj))

end

/-! Entropy preorder -/

variable [AddCommGroup A] [AddCommGroup B]

/-- A preorder testing entropy after mapping and adding any noise. -/
instance : LE (Deck F A) :=
  ⟨fun x y ↦ ∀ ⦃B : Type⦄ [AddCommGroup B] (f : A →+ B) (z : Deck F B),
     (x.map f + z).ent ≤ (y.map f + z).ent⟩

instance : Preorder (Deck F A) where
  le_refl _ := fun ⦃_⦄ [_] _ _ ↦ le_rfl
  le_trans _ _ _ h k := fun ⦃_⦄ [_] f z ↦ (h f z).trans (k f z)

theorem ent_mono {x y : Deck F A} (h : x ≤ y) : x.ent ≤ y.ent := by
  simpa using h (.id A) 0

theorem map_mono (f : A →+ B) {x y : Deck F A} (h : x ≤ y) :
    x.map f ≤ y.map f := by
  intro _ _ g z
  rw [map_map, map_map]
  exact h _ z

instance : AddLeftMono (Deck F A) := by
  constructor
  intro w x y h
  change w + x ≤ w + y
  rw [add_comm w, add_comm w]
  intro _ _ f z
  rw [add_map, add_map, add_assoc, add_assoc]
  exact h _ _

theorem prod_mono {x x' : Deck F A} {y y' : Deck F B} (h : x ≤ x') (k : y ≤ y') :
    x.prod y ≤ x'.prod y' := by
  rw [prod_eq, prod_eq]
  exact add_le_add (map_mono _ h) (map_mono _ k)

@[simp] theorem nonneg [Laws F] (x : Deck F A) : 0 ≤ x := by
  intro _ _ f z
  rw [zero_map, zero_add]
  exact ent_le_add' ..

theorem mk_le [Laws F] {c c' : F.Ctx} {f : c.Ω → A} {f' : c'.Ω → A}
    (h : c.Dom f c' f') (s s') :
    mk c s f ≤ mk c' s' f' := by
  intro _ _ g z
  obtain ⟨d, r, k, rfl⟩ := z.exists_mk
  rw [map_mk, map_mk, add_mk, add_mk, ent_mk, ent_mk]
  exact h.2 d (fun a b ↦ g a + k b)

end Deck

namespace Packet

variable (p : Packet F A)

/-- Deck from a packet, with start zero. -/
def deck : Deck F A := .mk (.single p.desk) 0 p.signal

theorem deck_fullAt : p.deck.FullAt 0 := ⟨_, _, p.inj, rfl⟩
theorem deck_full : p.deck.Full := p.deck_fullAt.full

theorem budget : p.deck.Budget (F.ht p.desk) := by
  rw [← Ctx.height_single]
  exact Deck.budget_mk ..

@[simp] theorem ent_deck [Laws F] : p.deck.ent = F.e p.desk := by
  rw [deck, Deck.ent_mk, p.ent]

@[simp] theorem support_deck : p.deck.support = Set.range p.signal := rfl

def map (f : A → B) (inj : Function.Injective f) : Packet F B :=
  ⟨p.desk, f ∘ p.signal, inj.comp p.inj⟩

@[simp] theorem deck_map (f : A → B) (inj : Function.Injective f) :
    (p.map f inj).deck = p.deck.push f := rfl

end Packet

namespace Deck

theorem fresh [Good F] {s : Set A} (hs : s.Finite) (ne : s.Nonempty) :
    ∃ p : Packet F A, p.deck.support = s ∧ F.ht p.desk = 0 ∧
      p.deck.ent = Real.log (Nat.card s) := by
  let := hs.fintype
  have : Nonempty s := ne.coe_sort
  obtain ⟨q, surj, ht, e⟩ := Good.fresh (F := F) s
  let p := q.map Subtype.val Subtype.val_injective
  refine ⟨p, ?_, ht, p.ent_deck.trans e⟩
  exact (surj.range_comp Subtype.val).trans Subtype.range_coe

variable [AddCommGroup A] [AddCommGroup B] [Good F]

theorem Budget.pack {x : Deck F A} {h : ℝ} (b : x.Budget h) :
    ∃ p : Packet F A, p.deck ≤ x ∧ p.deck.ent = x.ent ∧
      p.deck.support ⊆ x.support ∧ F.ht p.desk ≤ h := by
  obtain ⟨c, s, f, rfl, l⟩ := b
  obtain ⟨p, hp, e, m⟩ := Good.pack c f
  rw [ent_mk]
  exact ⟨p, mk_le hp _ _, p.ent_deck.trans e, hp.1, m.trans l⟩

theorem pack (x : Deck F A) :
    ∃ p : Packet F A, p.deck ≤ x ∧ p.deck.ent = x.ent ∧
      p.deck.support ⊆ x.support := by
  obtain ⟨_, b⟩ := x.exists_budget
  obtain ⟨p, h, e, s, -⟩ := b.pack
  exact ⟨p, h, e, s⟩

/-- An arbitrary-target version of `Full.ent_dpi`, paying one extra defect. -/
theorem ent_dpi (y x : Deck F A) (b : Deck F B) (f : A →+ B) :
    (b + y.map f + x.map f).ent ≤
      (b + y.map f).ent + ((y + x).ent - y.ent) + y.defect := by
  obtain ⟨p, h, e, -⟩ := y.pack
  let q := p.deck
  calc
    _ ≤ (b + q.map f + y.map f + x.map f).ent :=
      ent_mono (add_le_add_left (add_le_add_left (le_add_of_nonneg_right (nonneg _)) _) _)
    _ ≤ (b + q.map f + y.map f).ent + ((q + x).ent - q.ent) := by
      rw [add_right_comm b]
      exact p.deck_full.ent_dpi x _ f
    _ ≤ (b + q.map f).ent + ((q + y).ent - q.ent) + ((q + x).ent - q.ent) := add_le_add_left (p.deck_full.ent_dpi y b f) _
    _ ≤ _ := by
      rw [add_right_comm (b + q.map f).ent, show q.ent = y.ent from e]
      exact add_le_add (add_le_add
          (ent_mono (add_le_add_right (map_mono _ h) _))
          (sub_le_sub_right (ent_mono (add_le_add_left h _)) _))
        (sub_le_sub_right (ent_mono (add_le_add_left h _)) _)

theorem defect_map (x : Deck F A) (f : A →+ B) :
    (x.map f).defect ≤ 2 * x.defect := by
  have h := x.ent_dpi x 0 f
  rw [zero_add] at h
  unfold defect at *
  linarith

theorem ent_fusion (x : Deck F A) (b : Deck F B) (f g : A →+ B) :
    (b + (x.map f + x.map g) + x.map (f - g)).ent ≤
      (b + (x.map f + x.map g)).ent + 5 * x.defect := by
  have h := (x.prod x).ent_dpi (x.map (antidiag A)) b (f.coprod g)
  rw [prod_coprod, map_map, coprod_antidiag, defect_prod] at h
  exact h.trans (by linarith [x.fusion_excess])

end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_Pi -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Independent products of decks

See `Flow.Deck`. Arbitrary finite products, their interaction with rank,
entropy, domination, and the explicit presentations.
-/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {F : Flow} {I : Type} [Fintype I]

/-! Swapping one factor out of a context product. -/

namespace Ctx

section Exchange
variable (c : I → F.Ctx) [DecidableEq I] (i : I)

private def exchIndexFn : (pi c).I ⊕ (c i).I → (pi c).I ⊕ (c i).I
  | .inl ⟨j, k⟩ => if h : j = i then .inr (h ▸ k) else .inl ⟨j, k⟩
  | .inr k => .inl ⟨i, k⟩

private theorem exchIndex_inv : Function.Involutive (exchIndexFn c i) := by
  rintro (⟨j, k⟩ | k)
  · by_cases h : j = i
    · subst j; simp [exchIndexFn]
    · simp [exchIndexFn, h]
  · simp [exchIndexFn]

private def exchFn (p : (pi c).Ω × (c i).Ω) : (pi c).Ω × (c i).Ω :=
  (Function.update p.1 i p.2, p.1 i)

private theorem exch_inv : Function.Involutive (exchFn c i) := by
  intro p
  simp [exchFn]

/-- Trade an index for its fresh independent copy. -/
theorem exchange {A : Type} (s : ∀ i, (c i).I → ℝ) (f : (pi c).Ω → A) :
    Deck.mk ((pi c).prod (c i))
      (Sum.elim (fun k ↦ s k.1 k.2) (s i))
      (fun p ↦ f (Function.update p.1 i p.2)) =
    Deck.mk (pi c) (fun k ↦ s k.1 k.2) f := by
  let d := (pi c).prod (c i)
  let t : d.I → ℝ := Sum.elim (fun k ↦ s k.1 k.2) (s i)
  let a := (exchIndex_inv c i).toPerm _
  let b := (exch_inv c i).toPerm _
  have aligned k :
      d.desk k = d.desk (exchIndexFn c i k) ∧ t k = t (exchIndexFn c i k) ∧
      ∀ p, d.sym k p ≍ d.sym (exchIndexFn c i k) (b p) := by
    rcases k with (⟨j, k⟩ | k)
    · by_cases h : j = i
      · subst j
        rw [exchIndexFn, dite_eq_left rfl]
        exact ⟨rfl, rfl, fun _ ↦ .refl _⟩
      · rw [exchIndexFn, dite_eq_right h]
        refine ⟨rfl, rfl, fun p ↦ ?_⟩
        change (c j).sym k (p.1 j) ≍ (c j).sym k (Function.update p.1 i p.2 j)
        rw [Function.update_of_ne h]

    · refine ⟨rfl, rfl, fun p ↦ ?_⟩
      change (c i).sym k p.2 ≍ (c i).sym k (Function.update p.1 i p.2 i)
      rw [Function.update_self]
  refine Eq.trans ?_ (Deck.fst (pi c) (c i) (fun k ↦ s k.1 k.2) (s i) f)
  exact Deck.reindex d d a b (fun k ↦ (aligned k).1)
    (fun k p ↦ eq_of_heq ((cast_heq ..).trans ((aligned k).2.2 p)))
    (fun k ↦ (aligned k).2.1) (fun _ ↦ rfl)

end Exchange
variable (c : I → F.Ctx) (s : ∀ i, (c i).I → ℝ)

theorem deck_pi_sum {A : Type} [AddCommGroup A] (f : ∀ i, (c i).Ω → A) (u : Finset I) :
    Deck.mk (pi c) (fun k ↦ s k.1 k.2) (fun x ↦ ∑ i ∈ u, f i (x i)) =
    ∑ i ∈ u, Deck.mk (c i) (s i) (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Deck.mk_const, Deck.zero_def]
  | insert i u hi ih =>
    rw [← exchange c i s, Finset.sum_insert hi, add_comm, ← ih, Deck.add_mk]
    congr 1
    funext p
    rw [Finset.sum_insert hi, Function.update_self, add_comm]
    exact congrArg (· + f i p.2) (Finset.sum_congr rfl fun j m ↦
      congrArg (f j) (Function.update_of_ne (ne_of_mem_of_not_mem m hi) ..))

variable [Laws F] (v : Option F.V)

theorem Q_exchange [DecidableEq I] (i) (t : Test (F.ports v) (pi c).Ω) :
    ((pi c).prod (c i)).Q v (Sum.elim (fun k ↦ s k.1 k.2) (s i))
      (t.pull (fun p ↦ Function.update p.1 i p.2)) =
    (pi c).Q v (fun k ↦ s k.1 k.2) t := by
  simpa only [Deck.rank_mk, Test.pull_id] using!
    congrArg (fun x ↦ Deck.rank x v t) (exchange c i s id)


theorem Q_pi (t : ∀ i, Test (F.ports v) (c i).Ω) (u : Finset I) :
    (pi c).Q v (fun k ↦ s k.1 k.2) (∑ i ∈ u, (t i).pull (fun x ↦ x i)) =
    ∑ i ∈ u, (c i).Q v (s i) (t i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [← Q_exchange c s v i, Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    conv => rhs; rw [add_comm, ← Laws.prod]
    congr 1
    rw [Test.add_pull, add_comm, Test.sum_pull, Test.sum_pull, Test.pull_pull]
    congr 1
    · apply Finset.sum_congr rfl
      intro j m
      rw [Test.pull_pull, Test.pull_pull]
      exact congrArg _ (funext fun p ↦ Function.update_of_ne (ne_of_mem_of_not_mem m hi) ..)
    · simp [Function.comp_def]

end Ctx

namespace Test

variable {P : Ports} {A : I → Type}

def pi (t : ∀ i, Test P (A i)) : Test P (∀ i, A i) :=
  ∑ i, (t i).pull (fun x ↦ x i)

theorem exact_pi_le {B : I → Type} (d) (f : ∀ i, A i → B i) :
    (exact d (fun x i ↦ f i (x i)) : Test P _) ≤ pi (fun i ↦ exact d (f i)) :=
  exact_le.mpr (fun _ _ h ↦ funext fun i ↦
    h.eq (f := fun x ↦ f i (x i))
      (le_total (fun j ↦ (exact d (f j)).pull (fun x : ∀ i, A i ↦ x j)) i))

theorem pi_le_exact {B : I → Type} (d) (f : ∀ i, A i → B i) :
    (pi (fun i ↦ exact d (f i)) : Test P _) ≤ exact d (fun x i ↦ f i (x i)) :=
  sum_le.mpr (fun i _ ↦ exact_le.mpr (fun _ _ h ↦ congrFun (h.eq le_rfl) i))

end Test

namespace Deck

variable {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

def pi (x : ∀ i, Deck F (A i)) : Deck F (∀ i, A i) := by
  classical
  exact ∑ i, (x i).map (.single A i)

theorem pi_eq [inst : DecidableEq I] (x : ∀ i, Deck F (A i)) :
    pi x = ∑ i, (x i).map (.single A i) := by
  have e := Subsingleton.elim (Classical.typeDecidableEq I) inst
  unfold pi
  rw [← e]; rfl


variable (x : ∀ i, Deck F (A i))

theorem pi_mk (c : I → F.Ctx) (s : ∀ i, (c i).I → ℝ) (f : ∀ i, (c i).Ω → A i) :
    pi (fun i ↦ mk (c i) (s i) (f i)) =
    mk (.pi c) (fun k ↦ s k.1 k.2) (fun w i ↦ f i (w i)) := by
  classical
  rw [pi_eq]
  simp only [map_mk]
  rw [← Ctx.deck_pi_sum]
  congr 1
  funext w
  exact Finset.univ_sum_single (fun i ↦ f i (w i))

theorem pi_mono {x y : ∀ i, Deck F (A i)} (h : ∀ i, x i ≤ y i) :
    pi x ≤ pi y := by
  classical
  rw [pi_eq, pi_eq]
  exact Finset.sum_le_sum (fun i _ ↦ map_mono _ (h i))

theorem pi_add (y : ∀ i, Deck F (A i)) :
    pi (fun i ↦ x i + y i) = pi x + pi y := by
  classical
  simp only [pi_eq, add_map, Finset.sum_add_distrib]

theorem pi_nsmul (n : ℕ) :
    pi (fun i ↦ n • x i) = n • pi x := by
  classical
  simp only [pi_eq, nsmul_map, Finset.smul_sum]

@[simp] theorem retime_pi (h) :
    (pi x).retime h = pi (fun i ↦ (x i).retime h) := by
  classical
  simp [pi_eq]

theorem budget_pi {x : ∀ i, Deck F (A i)} {h : I → ℝ}
    (b : ∀ i, (x i).Budget (h i)) :
    (pi x).Budget (∑ i, h i) := by
  classical
  rw [pi_eq]
  exact budget_sum (fun i _ ↦ (b i).map _)

theorem fullAt_pi {x : ∀ i, Deck F (A i)} {d}
    (h : ∀ i, (x i).FullAt d) :
    (pi x).FullAt d := by
  choose c f inj eq using h
  rw [funext eq, pi_mk]
  refine ⟨_, _, ?_, rfl⟩
  exact fun _ _ e ↦ funext fun i ↦ inj i (congrFun e i)

theorem full_pi {x : ∀ i, Deck F (A i)} (h : ∀ i, (x i).Full) : (pi x).Full := by
  rw [Full, retime_pi]
  exact fullAt_pi h

@[simp] theorem map_eval (i : I) :
    (pi x).map (Pi.evalAddMonoidHom A i) = x i := by
  classical
  rw [pi_eq, sum_map, Finset.sum_eq_single i]
  · rw [map_map, show (Pi.evalAddMonoidHom A i).comp (.single A i) = .id _ by ext; simp,
        map_id]
  · intro j _ h
    rw [map_map, show (Pi.evalAddMonoidHom A i).comp (.single A j) = 0 by
      ext; simp [h.symm], map_bot]
  · simp


theorem push_pi (f : ∀ i, A i → B i) :
    (pi x).push (fun p i ↦ f i (p i)) = pi (fun i ↦ (x i).push (f i)) := by
  choose c s g eq using fun i ↦ (x i).exists_mk
  rw [← funext eq, pi_mk]
  simp only [push_mk, pi_mk]
  rfl

variable [Laws F]

theorem rank_pi (v) (t : ∀ i, Test (F.ports v) (A i)) :
    (pi x).rank v (.pi t) = ∑ i, (x i).rank v (t i) := by
  choose c s f eq using fun i ↦ (x i).exists_mk
  rw [← funext eq, pi_mk]
  simp only [rank_mk, Test.pi, Test.sum_pull, Test.pull_pull]
  have h := Ctx.Q_pi c s v (fun i ↦ (t i).pull (f i)) Finset.univ
  simp only [Test.pull_pull] at h
  exact h

theorem rank_pi_exact {C : I → Type} (v d) (f : ∀ i, A i → C i) :
    (pi x).rank v (.exact d (fun p i ↦ f i (p i))) =
      ∑ i, (x i).rank v (.exact d (f i)) := by
  rw [← rank_pi]
  exact le_antisymm (rank_mono _ _ (Test.exact_pi_le ..))
    (rank_mono _ _ (Test.pi_le_exact ..))

@[simp] theorem ent_pi : (pi x).ent = ∑ i, (x i).ent := by
  rw [ent, retime_pi]
  exact rank_pi_exact (fun i ↦ (x i).retime (fun _ ↦ 0)) none 1 (fun _ ↦ id)


@[simp] theorem defect_pi : (pi x).defect = ∑ i, (x i).defect := by
  unfold defect
  rw [← pi_add, ent_pi, ent_pi, Finset.sum_sub_distrib]

end Deck

/-! Independent powers -/

namespace Deck

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def block (x : Deck F A) (I : Type) [Fintype I] : Deck F (I → A) :=
  pi (fun _ ↦ x)

def rows (f : A →+ B) (I : Type) : (I → A) →+ (I → B) where
  toFun p i := f (p i)
  map_zero' := funext fun _ ↦ map_zero f
  map_add' _ _ := funext fun _ ↦ map_add f _ _

theorem rows_injective {f : A →+ B} (h : Function.Injective f) (I : Type) :
    Function.Injective (rows f I) :=
  fun _ _ e ↦ funext fun i ↦ h (congrFun e i)

variable (I) (x y : Deck F A)

theorem block_mono {x y : Deck F A} (h : x ≤ y) : x.block I ≤ y.block I :=
  pi_mono (fun _ ↦ h)

theorem Full.block {x : Deck F A} (h : x.Full) : (x.block I).Full :=
  full_pi (fun _ ↦ h)

theorem Budget.block {x : Deck F A} {h} (b : x.Budget h) :
    (x.block I).Budget (Fintype.card I * h) := by
  simpa using! budget_pi (fun _ : I ↦ b)

@[simp] theorem block_add : (x + y).block I = x.block I + y.block I :=
  pi_add ..

@[simp] theorem block_nsmul (n : ℕ) : (n • x).block I = n • x.block I :=
  pi_nsmul ..

@[simp] theorem map_rows (f : A →+ B) :
    (x.block I).map (rows f I) = (x.map f).block I :=
  push_pi (fun _ ↦ x) (fun _ : I ↦ ⇑f)

@[simp] theorem block_flip : x.flip.block I = (x.block I).flip :=
  (map_rows I x (-AddMonoidHom.id A)).symm

@[simp] theorem retime_block (g) :
    (x.block I).retime g = (x.retime g).block I := retime_pi ..

@[simp] theorem ent_block [Laws F] :
    (x.block I).ent = Fintype.card I * x.ent := by simp [block]

@[simp] theorem defect_block [Laws F] :
    (x.block I).defect = Fintype.card I * x.defect := by simp [block]

theorem rank_block_exact [Laws F] (v d) (f : A →+ B) :
    (x.block I).rank v (.exact d (rows f I)) =
      Fintype.card I * x.rank v (.exact d f) := by
  simpa using! rank_pi_exact (fun _ ↦ x) v d (fun _ : I ↦ ⇑f)

theorem block_prod_map (z : Deck F B) :
    ∃ f : ((I → A) × (I → B)) →+ (I → A × B),
      Function.Injective f ∧
      ((x.block I).prod (z.block I)).map f = (x.prod z).block I := by
  let f := (rows (.inl A B) I).coprod (rows (.inr A B) I)
  refine ⟨f, ?_, ?_⟩
  · have eval p i : f p i = (p.1 i, p.2 i) := by simp [f, rows]
    intro p q h
    have k i := congrFun h i
    simp only [eval, Prod.mk.injEq] at k
    exact Prod.ext (funext fun i ↦ (k i).1) (funext fun i ↦ (k i).2)
  · rw [prod_coprod, map_rows, map_rows, prod_eq, block_add]

theorem block_transpose (J : Type) [Fintype J] :
    ∃ f : (I → J → A) →+ (J → I → A),
      Function.Injective f ∧
      ((x.block J).block I).map f = (x.block I).block J := by
  classical
  let f : (I → J → A) →+ (J → I → A) := ⟨⟨fun p j i ↦ p i j, rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨f, ?_, ?_⟩
  · exact fun _ _ h ↦ funext fun i ↦ funext fun j ↦ congrFun (congrFun h j) i
  · simp only [block, pi_eq, sum_map, map_map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun i _ ↦ ?_))

    apply x.map_congr
    intro a _
    funext j' i'
    change (Pi.single i (Pi.single j a) : I → J → A) i' j' =
      (Pi.single j (Pi.single i a) : J → I → A) j' i'
    by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Stitch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! A sublinear recoverability predicate on Flow.Test.
For price interpolation, it allows first combining depths additively row by row,
then recovering any readings from the combined rows. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P Q : Ports} {Ω X : Type}

/-- Stitch the two input tests `A` (possibly with probes) and `B` (used for
exact recovery only) to read the output test, adding depths of readings. -/
inductive Stitch (A : Test P Ω) (B : Test Q Ω) : Test P Ω → Prop
  | give {band : Band P} {f : Ω → band.Val} (d e) :
      A.Can ⟨d, band, f⟩ → Test.exact e f ≤ B → Stitch A B {⟨d+e, band, f⟩}
  | zero : Stitch A B 0
  | add {T U} : Stitch A B T → Stitch A B U → Stitch A B (T + U)
  | down {T U} : Stitch A B T → U ≤ T → Stitch A B U
namespace Stitch

variable {A : Test P Ω} {B : Test Q Ω} {T : Test P Ω}

theorem up {A' B'} (h : Stitch A B T) (a : A ≤ A') (b : B ≤ B') :
    Stitch A' B' T := by
  induction h with
  | give d e l r => exact .give d e (l.of_le a) (r.trans b)
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | down _ l i => exact i.down l

theorem pull (h : Stitch A B T) (f : X → Ω) :
    Stitch (A.pull f) (B.pull f) (T.pull f) := by
  induction h with
  | @give k g d e l r => exact give (band := k) (f := g ∘ f) d e (l.pull f) (pull_mono r f)
  | zero => exact .zero
  | add _ _ i j => rw [add_pull]; exact i.add j
  | down _ l i => exact i.down (pull_mono l _)

/-- Shift all depths. -/
theorem shift (h : Stitch A B T) (d e) :
    Stitch (A.shift d) (B.shift e) (T.shift (d + e)) := by
  induction h with
  | @give k g a b l r =>
    change Stitch _ _ {⟨a+b+(d+e), k, g⟩}
    rw [add_add_add_comm]
    exact give (a+d) (b+e) (l.retime (g := (·+d)) fun _ _ h ↦ add_le_add_left h _) (shift_mono r e)
  | zero => exact .zero
  | add _ _ i j => rw [add_shift]; exact i.add j
  | down _ l i => exact i.down (shift_mono l _)

theorem tap {f : Ω → X} (d e : ℝ) {s}
    (l : exact d f ≤ A) (r : exact e f ≤ B) (le : s ≤ d + e) :
    Stitch A B (exact s f) :=
  (give (band := .exact X) d e (singleton_le.mp l) r).down (exact_mono le)

theorem sum {ι : Type*} {F : ι → Test P Ω} {s : Finset ι}
    (h : ∀ i ∈ s, Stitch A B (F i)) : Stitch A B (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Stitch.add) zero h

theorem of_mem (h : ∀ r ∈ T, Stitch A B {r}) : Stitch A B T := by
  induction T using Test.induction with
  | zero => exact .zero
  | step r T ih => exact (h r (by simp)).add (ih fun _ m ↦ h _ (mem_add.mpr (.inr m)))

/-- Use left unchanged when exact row information available at 0 on right. -/
theorem left (l : T ≤ A) (r : ∀ t ∈ T, exact 0 t.fn ≤ B) : Stitch A B T := by
  refine of_mem fun t m ↦ ?_
  simpa only [add_zero] using give (band := t.band) t.depth 0 (l m) (r t m)

theorem carry (T : Test P X) (f : Ω → X) (d e : ℝ)
    (l : (T.pull f).shift d ≤ A) (r : exact e f ≤ B) :
    Stitch A B ((T.pull f).shift (d + e)) := by
  refine of_mem ?_
  intro _ m₀
  obtain ⟨_, m₁, rfl⟩ := mem_retime.mp m₀
  obtain ⟨t, m, rfl⟩ := mem_pull.mp m₁
  change Stitch _ _ {⟨t.depth+(d+e), t.band, t.fn ∘ f⟩}
  rw [← add_assoc]
  exact give _ _ (l (mem_retime.mpr ⟨_, mem_pull.mpr ⟨_, m, rfl⟩, rfl⟩))
    (exact_le.mpr fun _ _ h ↦ congrArg t.fn (h.eq r))

theorem keep (T : Test P X) (f : Ω → X) (l : T.pull f ≤ A) (r : exact 0 f ≤ B) :
    Stitch A B (T.pull f) := by
  simpa using carry T f 0 0 ((shift_zero _).le.trans l) r

end Stitch
end OAI.NumberTheory.RankCircuits.Flow.Test
end
end
end

/- OAI_NumberTheory_EllipticRank_Gems_Catalog -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

universe u v

/-- An unordered list on a finite small index type. -/
structure SlotList (W : Type u) where
  I : Type
  [fintype : Fintype I]
  slot : I → W

instance {W : Type u} (x : SlotList W) : Fintype x.I := x.fintype
variable {W : Type u} {W' : Type v}

namespace SlotList

abbrev ofFamily {I : Type} [Fintype I] (s : I → W) : SlotList W := { I := I, slot := s }
abbrev map (f : W → W') (l : SlotList W) := ofFamily fun i => f (l.slot i)
abbrev single (w : W) := ofFamily fun _ : Unit => w
abbrev prod (l l' : SlotList W) := ofFamily (Sum.elim l.slot l'.slot)
abbrev pi {ι : Type} [Fintype ι] (l : ι → SlotList W) :=
  ofFamily fun s : Σ i, (l i).I => (l s.1).slot s.2
abbrev Val (l : SlotList W) (α : W → Type) := ∀ i, α (l.slot i)

end SlotList

/-- A list with joint symbol carrier. -/
structure Ctx (α : W → Type) extends SlotList W where
  Ω : Type
  symbols : Ω ≃ ∀ i, α (slot i)

variable {α : W → Type} {β : W' → Type}

abbrev SlotList.ctx (l : SlotList W) (α : W → Type) : Ctx α :=
  ⟨l, l.Val α, .refl _⟩

/-- The places and probe types. `none` is the cold mode. -/
structure Clock where
  V : Type
  [fintype : Fintype V]
  wt : V → ℝ
  hot : V → OAI.NumberTheory.RankCircuits.Flow.Ports

/-- As in OAI.NumberTheory.RankCircuits.DeskTheory.plain in the seed. -/
abbrev Clock.dry : OAI.NumberTheory.RankCircuits.Flow.Ports where
  Label := PEmpty
  Val := fun _ => Unit

abbrev Clock.ports (K : Clock) : Option K.V → OAI.NumberTheory.RankCircuits.Flow.Ports
  | none => Clock.dry
  | some v => K.hot v

instance (x : Clock) : Fintype x.V := x.fintype

namespace Ctx

def sym (c : Ctx α) (i : c.I) (x : c.Ω) : α (c.slot i) := c.symbols x i

/-- Read all symbols at their respective starts. -/
def reveals (c : Ctx α) {P : OAI.NumberTheory.RankCircuits.Flow.Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

instance (c : Ctx α) [∀ w, Finite (α w)] : Finite c.Ω := .of_equiv _ c.symbols.symm
instance (c : Ctx α) [∀ w, Nonempty (α w)] : Nonempty c.Ω := c.symbols.nonempty_congr.mpr inferInstance

abbrev ofFamily (α : W → Type) {I : Type} [Fintype I] (f : I → W) : Ctx α where
  I := I
  slot := f
  Ω := ∀ i, α (f i)
  symbols := .refl _

abbrev single (α : W → Type) (s : W) : Ctx α where
  I := Unit
  slot := fun _ => s
  Ω := α s
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

abbrev prod (c c' : Ctx α) : Ctx α where
  I := c.I ⊕ c'.I
  slot := Sum.elim c.slot c'.slot
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i => α (Sum.elim c.slot c'.slot i))).symm

abbrev pi {J : Type} [Fintype J] (d : J → Ctx α) : Ctx α where
  I := Σ j, (d j).I
  slot := fun i => (d i.1).slot i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j => (d j).symbols).trans
    (Equiv.piCurry (fun j i => α ((d j).slot i))).symm

@[simp] theorem single_sym (s : W) (i : Unit) (x) : (single α s).sym i x = x := rfl
@[simp] theorem ofFamily_sym {I : Type} [Fintype I] (f : I → W) (i) (x) :
    (ofFamily α f).sym i x = x i := rfl
@[simp] theorem prod_sym_inl (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inl i) x = c.sym i x.1 := rfl
@[simp] theorem prod_sym_inr (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inr i) x = c'.sym i x.2 := rfl
@[simp] theorem pi_sym {J : Type} [Fintype J] (d : J → Ctx α) (s) (x) :
    (pi d).sym s x = (d s.1).sym s.2 (x s.1) := rfl

end Ctx

/-- Context, mode (`none` for cold), starts, test. For pricing, the test is on
top of the reveals at starts. -/
structure Query (α : W → Type) (K : Clock) where
  c : Ctx α
  v : Option K.V
  s : c.I → ℝ
  t : Test (K.ports v) c.Ω

/-- Pressure table on unrestricted queries. No assumptions about behavior. -/
abbrev Db (α : W → Type) (K : Clock) := Query α K → ℝ

namespace Db

variable {K : Clock}

/-- Price of one exact read at depth one; starts zero; cold. -/
def ent (p : Db α K) (c : Ctx α) {A : Type} (f : c.Ω → A) : ℝ :=
  p ⟨c, none, 0, Test.exact 1 f⟩

def rate (p : Db α K) (s : W) : ℝ := p.ent (.single α s) id

end Db

/-- A symbol-renaming map. Useful to inject primitives into the
tokenized catalog or transport the latter to positions. -/
structure Rename (α : W → Type) (β : W' → Type) where
  slot : W → W'
  alphabet : ∀ s, α s ≃ β (slot s)

abbrev Rename.ctx (r : Rename α β) (c : Ctx α) : Ctx β where
  I := c.I
  slot := fun i => r.slot (c.slot i)
  Ω := c.Ω
  symbols := c.symbols.trans (Equiv.piCongrRight fun i => r.alphabet (c.slot i))

abbrev Rename.query (r : Rename α β) {K : Clock} (q : Query α K) : Query β K :=
  ⟨r.ctx q.c, q.v, q.s, q.t⟩

/-- The abstract symbol repertoires. Keys carry cell-colored linear structure;
auxiliary sources need not. -/
structure Catalog (g : Grid) where
  Key : Type u
  shape : Key → Shape g
  Aux : Type v
  auxSym : Aux → Type
  [finite (a) : Finite (auxSym a)]
  [nonempty (a) : Nonempty (auxSym a)]

instance {g : Grid} (x : Catalog.{u,v} g) (i : x.Aux) : Finite (x.auxSym i) := x.finite i
instance {g : Grid} (x : Catalog.{u,v} g) (i : x.Aux) : Nonempty (x.auxSym i) := x.nonempty i

variable {g : Grid}

namespace Catalog

inductive Slot (C : Catalog g)
  | key (k : C.Key)
  | aux (a : C.Aux)


def Sym (C : Catalog g) : C.Slot → Type
  | .key k => (C.shape k).Label
  | .aux a => C.auxSym a

instance (C : Catalog g) (s : C.Slot) : Finite (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

instance (C : Catalog g) (s : C.Slot) : Nonempty (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

end Catalog

namespace SlotList

variable (C : Catalog g) (l : SlotList C.Key)

/-- Bundle a lot of keys into one shape. -/
abbrev bundle : Shape g := Shape.pi (fun i => C.shape (l.slot i))

@[simp] theorem vol_bundle :
    (l.bundle C).vol = ∑ i, (C.shape (l.slot i)).vol := by
  rw [bundle, Shape.vol_pi, finsum_eq_sum_of_fintype]

/-- Lot of keys, as a context. -/
abbrev lot : Ctx C.Sym where
  toSlotList := l.map Catalog.Slot.key
  Ω := (l.bundle C).Label
  symbols := {
    toFun x i r := x r i
    invFun x r i := x i r
    left_inv _ := rfl
    right_inv _ := rfl
  }

@[simp] theorem lot_sym (x : (l.bundle C).Label) (i : l.I) (r) :
    (l.lot C).sym i x r = x r i := rfl

end SlotList
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Gems_Laws -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W : Type*} {α : W → Type} {K : Clock}

/-- Reindexings, as in OAI.NumberTheory.RankCircuits.Flow.Raw. -/
structure Ctx.Reindex (c d : Ctx α) where
  a : c.I ≃ d.I
  b : c.Ω ≃ d.Ω
  ha : ∀ i, c.slot i = d.slot (a i)
  hb : ∀ i x, cast (congrArg α (ha i)) (c.sym i x) = d.sym (a i) (b x)

namespace Db

/-- Exact symmetry and monotonicity. -/
structure Invariant (p : Db α K) : Prop where
  mono (c) (v) {s s' t t'} :
    c.reveals s + t ≤ c.reveals s' + t' → p ⟨c, v, s, t⟩ ≤ p ⟨c, v, s', t'⟩
  reindex {c d} (r : Ctx.Reindex c d) (v s t) :
    p ⟨c, v, s ∘ r.a, t.pull r.b⟩ = p ⟨d, v, s, t⟩

/-- Zero at zero-time empty-test block; stitching with a cold block;
homogeneity in cold mode. -/
structure LocalCore (p : Db α K) (c : Ctx α) : Prop where
  zero (v) : p ⟨c, v, 0, 0⟩ = 0
  stitch {v s u r t a b} :
    (c.reveals u + a).Stitch (c.reveals r + b) (c.reveals s + t) →
    p ⟨c, v, s, t⟩ ≤ p ⟨c, v, u, a⟩ + p ⟨c, none, r, b⟩
  scale (k : ℝ) (hk : 0 ≤ k) (s : c.I → ℝ) (t : Test Clock.dry c.Ω) :
    p ⟨c, none, k • s, t.retime (k * ·)⟩ = k * p ⟨c, none, s, t⟩

/-- Also approximate rate estimate for an empty-test block. -/
structure Local (p : Db α K) (c : Ctx α) (err : ℝ) : Prop extends LocalCore p c where
  upper {s} (h : ∀ i, |s i| ≤ (1 : ℝ)) :
    p ⟨c, none, s, 0⟩ ≤ (∑ i, s i * p.rate (c.slot i)) + err

end Db
end OAI.NumberTheory.EllipticRank.Gems
end
end
end
