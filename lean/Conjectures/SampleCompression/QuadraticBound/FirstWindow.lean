import Conjectures.SampleCompression.QuadraticBound.Cross

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.FirstWindow

open Finset SampleCompression.Potential SampleCompression.Transfer
open scoped Classical

variable {A I : Type*} [Fintype A] [Fintype I] [LinearOrder I]

inductive Reason where
  | saturated
  | exceptional
  | live
  deriving DecidableEq

inductive Tag where
  | satL
  | satR
  | excL
  | excR
  | outlier
  | rest
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.satL, .satR, .excL, .excR, .outlier, .rest}
  complete t := by cases t <;> simp

theorem tag_sum (f : Tag → ℝ) : (∑ c, f c) =
    f .satL + f .satR + f .excL + f .excR + f .outlier + f .rest := by
  rw [show (univ : Finset Tag) = {.satL, .satR, .excL, .excR, .outlier, .rest} from rfl]
  simp
  ring

structure Path (I A : Type*) [Fintype A] where
  before : I → Law A
  after : I → Law A
  final : Law A
  time : A → I
  why : A → Reason

def Path.mark (p : Path I A) (i : I) (x : A) : Bool :=
  decide (2 * (p.before i).prob x < (p.after i).prob x ∨
    2 * (p.after i).prob x < (p.before i).prob x)

def earlier (p q : Path I A) (x : A) : I := min (p.time x) (q.time x)

def classify (p q : Path I A) (i : I) (x : A) : Tag :=
  if p.mark i x ∨ q.mark i x then .outlier
  else if p.time x = i ∧ p.why x = .saturated then .satL
  else if p.time x = i ∧ p.why x = .exceptional then .excL
  else if q.time x = i ∧ q.why x = .saturated then .satR
  else if q.time x = i ∧ q.why x = .exceptional then .excR
  else .rest

def bucket (p q : Path I A) (i : I) (c : Tag) : Finset A :=
  (univ.filter fun x => earlier p q x = i).filter fun x => classify p q i x = c

omit [Fintype I] in
theorem mem_bucket {p q : Path I A} {i : I} {c : Tag} {x : A} :
    x ∈ bucket p q i c ↔ earlier p q x = i ∧ classify p q i x = c := by
  simp [bucket]

def onSet (p : Law A) (s : Finset A) := ∑ x ∈ s, p.prob x

def flagged (p : Path I A) (i : I) : Finset A := univ.filter (fun x => p.mark i x)

def exceptional (p : Path I A) : Finset A := univ.filter (fun x => p.why x = .exceptional)

structure Valid (p : Path I A) (k : I) (r : I → A → ℝ) (u : A → ℝ)
    (b η e : ℝ) : Prop where
  reached : ∀ x, p.time x ≤ k
  alive : ∀ x, p.why x = .live → p.time x = k
  frozen : ∀ x, p.final.prob x = (p.after (p.time x)).prob x
  reference : ∀ i x, i ≤ p.time x →
    (p.before i).prob x ≤ 2 * r i x ∧ r i x ≤ 2 * (p.before i).prob x
  range : ∀ x, 0 ≤ u x ∧ u x ≤ b
  sat : ∀ x, p.why x = .saturated → u x = b
  startMarks : ∀ i, onSet (p.before i) (flagged p i) ≤ η
  endMarks : ∀ i, onSet (p.after i) (flagged p i) ≤ η
  exceptionalMass : onSet p.final (exceptional p) ≤ e

def Future (p q : Path I A) (δ : ℝ) : Prop :=
  ∀ i c, c ≠ .rest →
    |onSet p.final (bucket p q i c) - onSet (p.after i) (bucket p q i c)| ≤ δ ∧
    |onSet q.final (bucket p q i c) - onSet (q.after i) (bucket p q i c)| ≤ δ

section Lists

variable {B : Type*}

private theorem sum_list (l : List B) (f : B → ℝ) :
    total l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [total, ih]

omit [Fintype A] in
private theorem attach_sum (s : Finset A) (f : A → B) (g : B → ℝ) :
    total (s.toList.map f) g = ∑ x ∈ s, g (f x) := by
  rw [sum_list, List.map_map, ← List.sum_toFinset _ s.nodup_toList, s.toList_toFinset]
  rfl

private theorem append_sum (s t : List B) (g : B → ℝ) :
    total (s ++ t) g = total s g + total t g := by
  simp only [sum_list, List.map_append, List.sum_append]

private theorem flat_sum (ws : List (Window ℝ)) (g : Atom ℝ → ℝ) :
    total (population ws) g = total ws (fun w => total w.atoms g) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [show population (w :: ws) = w.atoms ++ population ws from rfl, append_sum, ih]
    rfl

end Lists

variable (p q : Path I A) (u v : A → ℝ)

def pack (x : A) : Atom ℝ :=
  ⟨(p.after (earlier p q x)).prob x, (q.after (earlier p q x)).prob x,
    p.final.prob x, q.final.prob x, u x, v x, u x, v x, 0, 0, 0, 0⟩

def win (i : I) : Window ℝ :=
  let f := pack p q u v
  { sat₁ := (bucket p q i .satL).toList.map f
    sat₂ := (bucket p q i .satR).toList.map (Atom.swap ∘ f)
    exc₁ := (bucket p q i .excL).toList.map f
    exc₂ := (bucket p q i .excR).toList.map (Atom.swap ∘ f)
    out := (bucket p q i .outlier).toList.map f
    rest := (bucket p q i .rest).toList.map f }

def windows := (univ : Finset I).toList.map (win p q u v)

omit [Fintype I] in
theorem win_total (i : I) (g : Atom ℝ → ℝ) :
    total (win p q u v i).atoms g =
      ∑ c, ∑ x ∈ bucket p q i c, g (pack p q u v x) := by
  have rev : (Atom.swap : Atom ℝ → Atom ℝ) ∘ (Atom.swap ∘ pack p q u v) =
      pack p q u v := rfl
  simp only [win, Window.atoms, append_sum, List.map_map, rev, attach_sum, tag_sum]

theorem path_total (g : Atom ℝ → ℝ) :
    total (population (windows p q u v)) g = ∑ x, g (pack p q u v x) := by
  rw [flat_sum, windows, attach_sum]
  simp only [win_total, bucket, sum_fiberwise]

section Local

omit [Fintype I]

variable {p q u v} {k i : I} {r : I → A → ℝ} {b η e δ : ℝ}
variable {x : A} {c : Tag}

theorem clean (hx : x ∈ bucket p q i c) (hc : c ≠ .outlier) :
    p.mark i x = false ∧ q.mark i x = false := by
  have h := (mem_bucket.mp hx).2
  cases hl : p.mark i x <;> cases hr : q.mark i x <;> simp_all [classify]

theorem exits (hx : x ∈ bucket p q i .outlier) :
    p.mark i x = true ∨ q.mark i x = true := by
  have he := (mem_bucket.mp hx).2
  unfold classify at he
  split at he
  · assumption
  · split at he <;> try contradiction
    split at he <;> try contradiction
    split at he <;> try contradiction
    split at he <;> contradiction

theorem which (hx : x ∈ bucket p q i c) :
    match c with
    | .satL => p.time x = i ∧ p.why x = .saturated
    | .satR => q.time x = i ∧ q.why x = .saturated
    | .excL => p.time x = i ∧ p.why x = .exceptional
    | .excR => q.time x = i ∧ q.why x = .exceptional
    | .outlier => True
    | .rest => (p.time x = i → p.why x = .live) ∧ (q.time x = i → q.why x = .live) := by
  have he := (mem_bucket.mp hx).2
  unfold classify at he
  split at he
  · subst c
    trivial
  split at he
  · subst c
    assumption
  split at he
  · subst c
    assumption
  split at he
  · subst c
    assumption
  split at he
  · subst c
    assumption
  subst c
  constructor
  · intro ht
    cases hw : p.why x <;> simp_all
  · intro ht
    cases hw : q.why x <;> simp_all

theorem rest_time (hp : Valid p k r u b η e) (hq : Valid q k r v b η e)
    (hx : x ∈ bucket p q i .rest) : p.time x = i ∧ q.time x = i := by
  have h : (p.time x = i → p.why x = .live) ∧ (q.time x = i → q.why x = .live) := which hx
  have ht := (mem_bucket.mp hx).1
  unfold earlier at ht
  rcases le_total (p.time x) (q.time x) with hl | hr
  · rw [min_eq_left hl] at ht
    exact ⟨ht, (le_antisymm ((hq.reached x).trans_eq (hp.alive x (h.1 ht)).symm) hl).trans ht⟩
  · rw [min_eq_right hr] at ht
    exact ⟨(le_antisymm ((hp.reached x).trans_eq (hq.alive x (h.2 ht)).symm) hr).trans ht, ht⟩

def observe (p q : Path I A) (u v : A → ℝ) (i : I) (x : A) : Observation ℝ :=
  ⟨pack p q u v x, (p.before i).prob x, (q.before i).prob x, p.mark i x, q.mark i x⟩

omit [LinearOrder I] in
theorem unmarked {s : Path I A} (h : s.mark i x = false) :
    (s.after i).prob x ≤ 2 * (s.before i).prob x ∧
      (s.before i).prob x ≤ 2 * (s.after i).prob x := by
  simpa [Path.mark, not_or] using h

theorem observe_valid (hp : Valid p k r u b η e) (hq : Valid q k r v b η e)
    (hx : x ∈ bucket p q i c) : Observation.Valid 4 (observe p q u v i x) := by
  have ht := (mem_bucket.mp hx).1
  have hl := hp.reference i x (ht.symm.le.trans (min_le_left _ _))
  have hr := hq.reference i x (ht.symm.le.trans (min_le_right _ _))
  refine ⟨(p.before i).nonneg x, (q.before i).nonneg x, ?_, ?_, ?_, ?_⟩
  · simp only [observe]
    linarith only [hl.1, hr.2]
  · simp only [observe]
    linarith only [hr.1, hl.2]
  · simp only [observe, pack, ht]
    exact fun h => unmarked h
  · simp only [observe, pack, ht]
    exact fun h => unmarked h

theorem compare (hp : Valid p k r u b η e) (hq : Valid q k r v b η e)
    (hx : x ∈ bucket p q i c) (hc : c ≠ .outlier) :
    (pack p q u v x).w₁ ≤ 16 * (pack p q u v x).w₂ ∧
    (pack p q u v x).w₂ ≤ 16 * (pack p q u v x).w₁ := by
  have h := clean hx hc
  have cmp := Observation.comparable (by norm_num : (0 : ℝ) ≤ 4)
    (observe_valid hp hq hx) h.1 h.2
  norm_num only [show (4 : ℝ) * 4 = 16 by norm_num] at cmp
  exact cmp

theorem pack_clip (hp : Valid p k r u b η e) (hq : Valid q k r v b η e)
    (x : A) : Clipped b (pack p q u v x) :=
  ⟨p.final.nonneg x, q.final.nonneg x, (hp.range x).1, (hq.range x).1,
    (hp.range x).2, (hq.range x).2, le_rfl, le_rfl⟩

private theorem restrict_marks (s : Finset A) (f : A → Bool) (l : Law A)
    (h : onSet l (univ.filter fun x => f x) ≤ η) :
    (∑ x ∈ s, if f x then l.prob x else 0) ≤ η := by
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => l.nonneg x)).trans h
  exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

theorem discarded (hp : Valid p k r u b η e) (hq : Valid q k r v b η e) (i : I) :
    total (win p q u v i).out Atom.w₁ + total (win p q u v i).out Atom.w₂ ≤ 18 * η := by
  let B := bucket p q i .outlier
  let os := B.toList.map (observe p q u v i)
  have valid : ∀ o ∈ os, Observation.Valid 4 o := by
    simp only [os, List.forall_mem_map, mem_toList]
    exact fun _ hx => observe_valid hp hq hx
  have out : ∀ o ∈ os, o.bad₁ = true ∨ o.bad₂ = true := by
    simp only [os, List.forall_mem_map, mem_toList]
    exact fun _ hx => exits hx
  have eq : (win p q u v i).out = os.map Observation.atom := by
    unfold os
    rw [ List.map_map]
    rfl
  rw [eq, show (18 : ℝ) = 2 + 4 * 4 by norm_num]
  apply Observation.union_mass (by norm_num) valid out
  · unfold os
    rw [ attach_sum]
    exact restrict_marks B _ _ (hp.startMarks i)
  · unfold os
    rw [ attach_sum]
    exact restrict_marks B _ _ (hq.startMarks i)
  · unfold os
    rw [ attach_sum]
    apply le_trans (le_of_eq ?_) (restrict_marks B _ _ (hp.endMarks i))
    refine sum_congr rfl fun x hx => ?_
    simp only [Observation.end₁, observe, pack, (mem_bucket.mp hx).1]
  · unfold os
    rw [ attach_sum]
    apply le_trans (le_of_eq ?_) (restrict_marks B _ _ (hq.endMarks i))
    refine sum_congr rfl fun x hx => ?_
    simp only [Observation.end₂, observe, pack, (mem_bucket.mp hx).1]

private theorem fixed_left (hp : Valid p k r u b η e) (hx : x ∈ bucket p q i c)
    (ht : p.time x = i) : p.final.prob x = (p.after (earlier p q x)).prob x := by
  rw [hp.frozen x, ht, (mem_bucket.mp hx).1]

private theorem fixed_right (hq : Valid q k r v b η e) (hx : x ∈ bucket p q i c)
    (ht : q.time x = i) : q.final.prob x = (q.after (earlier p q x)).prob x := by
  rw [hq.frozen x, ht, (mem_bucket.mp hx).1]

private theorem shifted (p q : Path I A) (i : I) (c : Tag) (f : I → Law A) :
    (∑ x ∈ bucket p q i c, (f (earlier p q x)).prob x) = onSet (f i) (bucket p q i c) := by
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_bucket.mp hx).1]

theorem window_valid (hp : Valid p k r u b η e) (hq : Valid q k r v b η e)
    (future : Future p q δ) (i : I) :
    Window.Valid 16 b δ (18 * η) (win p q u v i) := by
  have clip (x : A) : Clipped b (pack p q u v x) := pack_clip hp hq x
  have flip (x : A) : Clipped b (pack p q u v x).swap :=
    ⟨(clip x).p₂, (clip x).p₁, (clip x).u₂, (clip x).u₁,
      (clip x).cap₂, (clip x).cap₁, (clip x).raw₂, (clip x).raw₁⟩
  have low {a b : ℝ} (h : |a - b| ≤ δ) : b ≤ a + δ := by
    linarith only [(abs_le.mp h).1]
  have high {a b : ℝ} (h : |a - b| ≤ δ) : a ≤ b + δ := by
    linarith only [(abs_le.mp h).2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [win, List.forall_mem_map, mem_toList, attach_sum]
    · exact fun x _ => clip x
    · exact fun _ hx => fixed_left hp hx (which hx).1
    · exact fun x hx => hp.sat x (which hx).2
    · exact fun _ hx => (compare hp hq hx (by decide)).1
    · simp only [pack, shifted]
      exact low (future i .satL (by decide)).2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [win, List.forall_mem_map, mem_toList, attach_sum, Function.comp_apply]
    · exact fun x _ => flip x
    · exact fun _ hx => fixed_right hq hx (which hx).1
    · exact fun x hx => hq.sat x (which hx).2
    · exact fun _ hx => (compare hp hq hx (by decide)).2
    · simp only [Atom.swap, pack, shifted]
      exact low (future i .satR (by decide)).1
  · refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp only [win, List.forall_mem_map, mem_toList, attach_sum]
    · exact fun x _ => clip x
    · exact fun _ hx => fixed_left hp hx (which hx).1
    · exact fun _ hx => (compare hp hq hx (by decide)).2
    · simp only [pack, shifted]
      exact high (future i .excL (by decide)).2
  · refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp only [win, List.forall_mem_map, mem_toList, attach_sum, Function.comp_apply]
    · exact fun x _ => flip x
    · exact fun _ hx => fixed_right hq hx (which hx).1
    · exact fun _ hx => (compare hp hq hx (by decide)).1
    · simp only [Atom.swap, pack, shifted]
      exact high (future i .excR (by decide)).1
  · refine ⟨?_, discarded hp hq i, ?_, ?_⟩
    all_goals simp only [win, List.forall_mem_map, mem_toList, attach_sum, pack, shifted]
    · exact fun x _ => clip x
    · exact high (future i .outlier (by decide)).1
    · exact high (future i .outlier (by decide)).2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [win, List.forall_mem_map, mem_toList]
    · exact fun x _ => clip x
    · exact fun _ hx => fixed_left hp hx (rest_time hp hq hx).1
    · exact fun _ hx => fixed_right hq hx (rest_time hp hq hx).2
    · exact fun _ hx => (compare hp hq hx (by decide)).1
    · exact fun _ hx => (compare hp hq hx (by decide)).2

end Local

section Complete

variable {p q u v} {k : I} {r : I → A → ℝ} {b η e δ : ℝ}

private theorem once (p q s : Path I A) (c : Tag)
    (h : ∀ i x, x ∈ bucket p q i c → s.why x = .exceptional) :
    (∑ i, ∑ x ∈ bucket p q i c, s.final.prob x) ≤ onSet s.final (exceptional s) := by
  unfold onSet
  rw [← sum_fiberwise (exceptional s) (earlier p q) s.final.prob]
  refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg ?_
    (fun x _ _ => s.final.nonneg x)
  exact fun x hx => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h i x hx⟩,
    (mem_bucket.mp hx).1⟩

theorem exceptional_total (hp : Valid p k r u b η e) (hq : Valid q k r v b η e) :
    total (windows p q u v) Window.abnormal ≤ 2 * e := by
  have hl := once p q p .excL (fun _ _ hx => (which hx).2)
  have hr := once p q q .excR (fun _ _ hx => (which hx).2)
  simp only [windows, Window.abnormal, win, attach_sum, Function.comp_apply,
    Atom.swap, pack, sum_add_distrib]
  rw [two_mul]
  exact add_le_add (hl.trans hp.exceptionalMass) (hr.trans hq.exceptionalMass)

theorem payment (hp : Valid p k r u b η e) (hq : Valid q k r v b η e)
    (future : Future p q δ) (hb : 0 ≤ b) :
    (∑ x, p.final.prob x * u x) + (∑ x, q.final.prob x * v x) ≤
    17 * ((∑ x, q.final.prob x * u x) + (∑ x, p.final.prob x * v x)) +
      b * ((Fintype.card I : ℝ) * (36 * δ + 18 * η) + 34 * e) := by
  have hvalid : ∀ w ∈ windows p q u v, Window.Valid 16 b δ (18 * η) w := by
    simp only [windows, List.forall_mem_map, mem_toList]
    exact fun i _ => window_valid hp hq future i
  have pay := grouped_payment (by norm_num : (0 : ℝ) ≤ 16) hb hvalid
  rw [path_total, path_total] at pay
  have len : (windows p q u v).length = Fintype.card I := by simp [windows]
  simp only [own, cross, pack, sum_add_distrib, allowance, len] at pay
  linarith only [pay, mul_le_mul_of_nonneg_left (exceptional_total hp hq) hb]

end Complete

end SampleCompression.FirstWindow
