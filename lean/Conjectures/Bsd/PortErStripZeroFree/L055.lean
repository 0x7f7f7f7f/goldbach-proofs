import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L033
import Conjectures.Bsd.PortErStripZeroFree.L047
import Conjectures.Bsd.PortErStripZeroFree.L049

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- PlanarCrossing/PlanarityCertificate/SpanningTreeTour.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

structure Mark where
  depth : ℕ
  up : Bool
  time : ℕ
  height : ℕ
  seen : ℕ

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d d' : Port (ℕ ⊕ E)} {v : List (Port (ℕ ⊕ E))}
variable {μ : Port (ℕ ⊕ E) → Mark}

structure TreeAt (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop where
  same : ∀ d ∈ v, ∀ d' ∈ v, (μ d).depth = (μ d').depth
  root : leg 0 ∈ v → (μ (leg 0)).depth = 0
  near : ∀ d ∈ v, Edged d → (μ d).depth ≤ (μ (mate d)).depth + 1
  up : ∀ d ∈ v, (μ d).up ↔ v.find? (fun d => decide (Edged d ∧ (μ (mate d)).depth < (μ d).depth)) = some d
  ex : leg 0 ∈ v ∨ ∃ d ∈ v, (μ d).up

def Branch (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ ((μ d).up ∨ (μ (mate d)).up)

def Chord (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ ¬ Branch μ d

def cross (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := if Branch μ d then mate d else d

def after (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := nx G (cross μ d)

@[simp] lemma branch_mate : Branch μ (mate d) ↔ Branch μ d := by simp [Branch, or_comm]
@[simp] lemma chord_mate : Chord μ (mate d) ↔ Chord μ d := by simp [Chord]
@[simp] lemma cross_cross : cross μ (cross μ d) = d := by by_cases h : Branch μ d <;> simp [cross, h]
lemma after_cross : after G μ (cross μ d) = nx G d := by simp [after]

lemma map_cross (h : ∀ d, Edged d → (allPorts G).count (mate d) = (allPorts G).count d) :
    (allPorts G).map (cross μ) = allPorts G := by
  ext d
  conv_lhs => rw [← cross_cross (μ := μ) (d := d)]
  rw [Multiset.count_map_eq_count' _ _ (Function.Involutive.injective fun _ => cross_cross), cross]
  split_ifs with hb
  exacts [h d hb.1, rfl]

namespace Simple

variable (S : Simple b G)
include S

lemma map_after (μ) : (allPorts G).map (after G μ) = allPorts G := by
  rw [show after G μ = nx G ∘ cross μ from rfl, ← Multiset.map_map, map_cross, S.map_nx]
  intro d he
  have : mate d ∈ allPorts G ↔ d ∈ allPorts G := ⟨fun h => by simpa using S.mate_mem h he, (S.mate_mem · he)⟩
  simp only [Multiset.count_eq_of_nodup S.nodup, this]

lemma cross_mem (hd : d ∈ allPorts G) : cross μ d ∈ allPorts G := by
  unfold cross; split_ifs with h
  exacts [S.mate_mem hd h.1, hd]

lemma after_mem (hd : d ∈ allPorts G) : after G μ d ∈ allPorts G := by
  rw [← S.map_after μ]; exact Multiset.mem_map_of_mem _ hd

lemma after_surj (μ) (hd : d ∈ allPorts G) : ∃ d' ∈ allPorts G, after G μ d' = d := by
  rwa [← S.map_after μ, Multiset.mem_map] at hd

lemma after_inj (hd : d ∈ allPorts G) (hd' : d' ∈ allPorts G) (h : after G μ d = after G μ d') : d = d' :=
  Multiset.inj_on_of_nodup_map (by rw [S.map_after μ]; exact S.nodup) _ hd _ hd' h

end Simple

structure Tree (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop extends Simple b G where
  test : ∀ v ∈ G, TreeAt μ v

namespace Tree

variable (T : Tree b G μ)
include T

lemma of_up (hd : d ∈ allPorts G) (h : (μ d).up) : Edged d ∧ (μ (mate d)).depth < (μ d).depth := by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  simpa using List.find?_some (((T.test v hv).up d hd).1 h)

lemma descend {p : Port (ℕ ⊕ E) → Prop} (h0 : p (leg 0)) (h1 : ∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, p d → p d')
    (h2 : ∀ d ∈ allPorts G, (μ d).up → p (mate d) → p d) : ∀ d ∈ allPorts G, p d := by
  intro d
  induction hn : (μ d).depth using Nat.strong_induction_on generalizing d with | _ n ih =>
  intro hd
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  obtain h | ⟨c, hc, hu⟩ := (T.test v hv).ex
  · exact h1 v hv _ h _ hd h0
  · have hc' := mem_ports hv hc
    obtain ⟨he, hl⟩ := T.of_up hc' hu
    rw [(T.test v hv).same c hc d hd, hn] at hl
    exact h1 v hv _ hc _ hd (h2 c hc' hu (ih _ hl _ rfl (T.mate_mem hc' he)))

lemma linked : Linked G := by
  refine ⟨fun v hv h => by simpa [h] using (T.test v hv).ex, fun c hc d hd d' hd' h => ?_⟩
  have := T.descend (p := fun d => c d.1 ↔ c (.inl 0)) Iff.rfl
    (fun v hv d hd d' hd' h => Iff.trans ⟨hc v hv d' hd' d hd, hc v hv d hd d' hd'⟩ h) fun _ _ _ h => h
  exact (this d' hd').2 ((this d hd).1 h)

lemma acyclic (g : Port (ℕ ⊕ E) → ZMod 2) (h0 : ∀ d ∈ allPorts G, ¬ Branch μ d → g d = 0)
    (h1 : ∀ d, Branch μ d → g (mate d) = g d) (h2 : ∀ v ∈ G, (v.map g).sum = 0) : ∀ d ∈ allPorts G, g d = 0 := by
  by_contra! hne
  obtain ⟨d, hd, hmax⟩ := ((allPorts G).toFinset.filter (g · ≠ 0)).exists_max_image (fun d => (μ d).depth)
    (by obtain ⟨d, h⟩ := hne; exact ⟨d, by simpa using h⟩)
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hd hmax
  obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd.1
  have up (c) (hc : c ∈ v) (hg : g c ≠ 0) : (μ c).up := by
    have hc' := mem_ports hv hc
    have hb : Branch μ c := by_contra fun h => hg (h0 c hc' h)
    refine hb.2.resolve_right fun hu => ?_
    have a := (T.of_up (T.mate_mem hc' hb.1) hu).2
    have := hmax _ ⟨T.mate_mem hc' hb.1, by rwa [h1 c hb]⟩
    rw [mate_mate, (T.test v hv).same c hc d hdv] at a
    omega
  refine hd.2 ?_
  rw [← h2 v hv, ← List.sum_toFinset _ (T.vertex_nodup hv), Finset.sum_eq_single_of_mem d (by simpa)]
  intro c hc hne
  by_contra hg
  rw [List.mem_toFinset] at hc
  exact hne (Option.some.inj ((((T.test v hv).up c hc).1 (up c hc hg)).symm.trans
    (((T.test v hv).up d hdv).1 (up d hdv hd.2))))

lemma reach : ∀ d ∈ allPorts G, ∃ k, (after G μ)^[k] (leg 0) = d := by
  let O := (allPorts G).toFinset.filter fun d => ∃ k, (after G μ)^[k] (leg 0) = d
  have hO (d) : d ∈ O ↔ d ∈ allPorts G ∧ ∃ k, (after G μ)^[k] (leg 0) = d := by simp [O]
  clear_value O
  have fwd (d) (h : d ∈ O) : after G μ d ∈ O := by
    obtain ⟨h, k, rfl⟩ := (hO _).1 h
    exact (hO _).2 ⟨T.after_mem h, k + 1, Function.iterate_succ_apply' ..⟩
  have inv (d) (hd : d ∈ allPorts G) : nx G d ∈ O ↔ cross μ d ∈ O := by
    rw [← after_cross (μ := μ)]
    refine ⟨fun h => ?_, fwd _⟩
    obtain ⟨c, hc, e⟩ := Finset.surjOn_of_injOn_of_card_le (s := O) (t := O) (after G μ) fwd
      (fun a ha c hc => T.after_inj ((hO _).1 ha).1 ((hO _).1 hc).1) le_rfl h
    rwa [← T.after_inj ((hO _).1 hc).1 (T.cross_mem hd) e]
  let χ (d) : ZMod 2 := if d ∈ O then 1 else 0
  have hχ := T.acyclic (fun d => χ d + χ (cross μ d)) (fun d _ h => by simp [cross, h, CharTwo.add_self_eq_zero])
    (fun d h => by simp [cross, h, add_comm]) fun v hv => by
      rw [← T.sum_nx hv χ]
      exact congrArg _ (List.map_congr_left fun d hd => by simp only [χ, inv d (mem_ports hv hd)])
  have same (d) (hd : d ∈ allPorts G) : cross μ d ∈ O ↔ d ∈ O := by
    have := hχ d hd
    by_cases h : d ∈ O <;> by_cases h' : cross μ d ∈ O <;> simp [χ, h, h'] at this ⊢
  refine fun d hd => ((hO d).1 (T.descend (p := (· ∈ O)) ((hO _).2 ⟨T.root_mem, 0, rfl⟩) ?_ ?_ d hd)).2
  · exact fun v hv d hd d' hd' => T.around (p := (· ∈ O)) hv
      (fun d hd h => (inv d (mem_ports hv hd)).2 ((same d (mem_ports hv hd)).2 h)) hd hd'
  · intro d hd hu h
    rwa [← same d hd, cross, ite_eq_left ⟨(T.of_up hd hu).1, .inl hu⟩]

end Tree

structure Tour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop extends Tree b G μ where
  time_root : (μ (leg 0)).time = 0
  time_after : ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → (μ (after G μ d)).time = (μ d).time + 1

namespace Tour

variable (T : Tour b G μ)
include T

lemma walk {p : Port (ℕ ⊕ E) → Prop} (h0 : p (leg 0))
    (h1 : ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → p d → p (after G μ d)) : ∀ d ∈ allPorts G, p d := by
  intro d
  induction hn : (μ d).time using Nat.strong_induction_on generalizing d with | _ n ih =>
  intro hd
  by_cases h : d = leg 0
  · rwa [h]
  obtain ⟨c, hc, rfl⟩ := T.after_surj μ hd
  exact h1 c hc h (ih _ (by rw [← hn, T.time_after c hc h]; omega) _ rfl hc)

lemma time_inj (hd : d ∈ allPorts G) (hd' : d' ∈ allPorts G) (h : (μ d).time = (μ d').time) : d = d' := by
  have := T.walk (p := fun d => (after G μ)^[(μ d).time] (leg 0) = d) (by simp [T.time_root])
    fun d hd h ih => by rw [T.time_after d hd h, Function.iterate_succ_apply', ih]
  rw [← this d hd, h, this d' hd']

lemma time_last (hd : d ∈ allPorts G) (h : after G μ d = leg 0) : ∀ c ∈ allPorts G, (μ c).time ≤ (μ d).time := by
  refine T.walk (by simp [T.time_root]) fun c hc hn ih => ?_
  rw [T.time_after c hc hn]
  exact lt_of_le_of_ne ih fun e => hn (by rwa [T.time_inj hc hd e])

lemma time_mate (hd : d ∈ allPorts G) (he : Edged d) : (μ (mate d)).time ≠ (μ d).time :=
  fun h => mate_ne d (T.time_inj (T.mate_mem hd he) hd h)

end Tour

end GaussianFoundations.Seed.PlanarityCertificateLabels
end
end

-- PlanarCrossing/PlanarityCertificate/Nested.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d c : Port (ℕ ⊕ E)} {μ : Port (ℕ ⊕ E) → Mark} {t l : ℕ}

def opened (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset (Port (ℕ ⊕ E)) :=
  (allPorts G).toFinset.filter fun d => Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time

def passed (b : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset ℕ := (range b).filter fun l => (μ (leg l)).time < t

def rise (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : ℤ :=
  if Chord μ d then if (μ d).time < (μ (mate d)).time then 1 else -1 else 0

lemma mem_opened : d ∈ opened G μ t ↔ d ∈ allPorts G ∧ Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time := by
  simp [opened]

lemma mem_passed : l ∈ passed b μ t ↔ l < b ∧ (μ (leg l)).time < t := by simp [passed]

@[simp] lemma opened_zero : opened G μ 0 = ∅ := by simp [opened]
@[simp] lemma passed_zero : passed b μ 0 = ∅ := by simp [passed]

structure Nested (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop where
  chord : ∀ d ∈ allPorts G, Chord μ d → (μ d).time < (μ (mate d)).time →
    opened G μ (μ (mate d)).time = insert d (opened G μ (μ d).time)
  closed : ∀ l < b, opened G μ (μ (leg l)).time = ∅
  order : ∀ l < b, passed b μ (μ (leg l)).time = range l

def colour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (g : ℕ ⊕ E → ZMod 2) (d : Port (ℕ ⊕ E)) : ZMod 2 :=
  ∑ c ∈ opened G μ (μ d).time, g c.1 + ∑ l ∈ passed b μ (μ d).time, g (.inl l)

lemma planarityCertificate_lemma2 (n : ℕ) : outerVertex (E := E) (List.range (n + 1)) = (.inl n, false) :: outerVertex (List.range n) := by
  simp [outerVertex, List.range_succ]

lemma planarityCertificate_lemma3 (f : ℕ ⊕ E → ZMod 2) (n : ℕ) :
    ((outerVertex (E := E) (List.range n)).map fun d => f d.1).sum = ∑ l ∈ range n, f (.inl l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planarityCertificate_lemma2, List.map_cons, List.sum_cons, ih, sum_range_succ, add_comm]

namespace Tour

variable (T : Tour b G μ)
include T

lemma mem_opened_succ (hd : d ∈ allPorts G) (h : Chord μ c → c ≠ d ∧ c ≠ mate d) :
    c ∈ opened G μ ((μ d).time + 1) ↔ c ∈ opened G μ (μ d).time := by
  simp only [mem_opened]
  refine and_congr_right fun hc => and_congr_right fun hh => ?_
  have h1 := mt (T.time_inj hc hd) (h hh).1
  have h2 := mt (T.time_inj (T.mate_mem hc hh.1) hd) fun e => (h hh).2 (by simp [← e])
  omega

lemma opened_after (hd : d ∈ allPorts G) : opened G μ (μ (after G μ d)).time = opened G μ ((μ d).time + 1) := by
  by_cases h : after G μ d = leg 0
  · rw [h, T.time_root, opened_zero, eq_comm, eq_empty_iff_forall_notMem]
    intro c hc
    rw [mem_opened] at hc
    have := T.time_last hd h _ (T.mate_mem hc.1 hc.2.1.1)
    omega
  · rw [T.time_after d hd h]

lemma sum_opened_after {A : Type} [AddCommGroup A] (g : ℕ ⊕ E → A) (hd : d ∈ allPorts G) :
    ∑ c ∈ opened G μ (μ (after G μ d)).time, g c.1 = ∑ c ∈ opened G μ (μ d).time, g c.1 + rise μ d • g d.1 := by
  rw [T.opened_after hd, rise]
  split_ifs with hc hl
  · have : opened G μ ((μ d).time + 1) = insert d (opened G μ (μ d).time) := by
      ext c
      by_cases h1 : c = d
      · simp [h1, mem_opened, hd, hc, hl]
      by_cases h2 : c = mate d
      · simp [h2, mem_opened, mate_ne, hl.not_gt]
      simp [h1, T.mem_opened_succ hd fun _ => ⟨h1, h2⟩]
    rw [this, sum_insert (by simp [mem_opened]), one_smul, add_comm]
  · have hl : (μ (mate d)).time < (μ d).time := by have := T.time_mate hd hc.1; omega
    have : opened G μ (μ d).time = insert (mate d) (opened G μ ((μ d).time + 1)) := by
      ext c
      by_cases h2 : c = mate d
      · simp [h2, mem_opened, T.mate_mem hd hc.1, hc, hl]
      by_cases h1 : c = d
      · simp [h1, mem_opened, (mate_ne d).symm, hl.not_gt]
      simp [h2, T.mem_opened_succ hd fun _ => ⟨h1, h2⟩]
    rw [this, sum_insert (by simp [mem_opened])]; simp
  · rw [zero_smul, add_zero]
    refine sum_congr (ext fun c => T.mem_opened_succ hd fun h => ?_) fun _ _ => rfl
    constructor <;> rintro rfl <;> simp [hc] at h

lemma passed_after {α : Type} (F : Finset ℕ → α) (hF : F (range b) = F ∅) (hd : d ∈ allPorts G) :
    F (passed b μ (μ (after G μ d)).time) = F (passed b μ ((μ d).time + 1)) := by
  by_cases h : after G μ d = leg 0
  · rw [h, T.time_root, passed_zero, ← hF, passed, filter_true_of_mem]
    exact fun l hl => Nat.lt_succ_of_le (T.time_last hd h _ (T.leg_mem.2 ⟨rfl, mem_range.1 hl⟩))
  · rw [T.time_after d hd h]

lemma mem_passed_succ (hd : d ∈ allPorts G) (h : leg l ≠ d) :
    l ∈ passed b μ ((μ d).time + 1) ↔ l ∈ passed b μ (μ d).time := by
  simp only [mem_passed]
  refine and_congr_right fun hl => ?_
  have := mt (T.time_inj (d := leg l) (T.leg_mem.2 ⟨rfl, hl⟩) hd) h
  omega

lemma passed_edged (hd : d ∈ allPorts G) (he : Edged d) : passed b μ ((μ d).time + 1) = passed b μ (μ d).time :=
  ext fun l => T.mem_passed_succ hd (by rintro rfl; simp at he)

lemma passed_leg (hl : l < b) : passed b μ ((μ (leg l)).time + 1) = insert l (passed b μ (μ (leg l)).time) := by
  ext k
  by_cases h : k = l
  · simp [h, mem_passed, hl]
  · simp [h, T.mem_passed_succ (l := k) (d := leg l) (T.leg_mem.2 ⟨rfl, hl⟩) (by simpa)]

lemma colour_after {g : ℕ ⊕ E → ZMod 2} (hg : ∑ l ∈ range b, g (.inl l) = 0) (hd : d ∈ allPorts G) :
    colour b G μ g (after G μ d) = colour b G μ g d + if Branch μ d then 0 else g d.1 := by
  rw [colour, colour, T.sum_opened_after g hd, T.passed_after (fun s => ∑ l ∈ s, g (.inl l)) (by simpa) hd]
  by_cases he : Edged d
  · rw [T.passed_edged hd he]
    by_cases hb : Branch μ d <;> simp [rise, Chord, he, hb, add_right_comm]
  · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
    rw [T.passed_leg hl, sum_insert (by simp [mem_passed])]
    simp [rise, Chord, Branch]; ring

lemma planarityCertificate_lemma1 {g : ℕ ⊕ E → ZMod 2} (hg : ∑ l ∈ range b, g (.inl l) = 0) (hd : d ∈ allPorts G) :
    colour b G μ g (nx G d) = if Branch μ d then colour b G μ g (mate d) else colour b G μ g d + g d.1 := by
  rw [← after_cross (μ := μ), T.colour_after hg (T.cross_mem hd)]
  by_cases hb : Branch μ d <;> simp [cross, hb]

theorem plane_of_nested (N : Nested b G μ) (f) (hf : IsCycle (outerVertex (List.range b) ::ₘ G) f) :
    IsBoundary (outerVertex (List.range b) ::ₘ G) f := by
  have hg : ∑ l ∈ range b, f (.inl l) = 0 := by rw [← planarityCertificate_lemma3]; exact hf.even _ (Multiset.mem_cons_self ..)
  obtain ⟨φ, h1, h2⟩ : ∃ φ : Port (ℕ ⊕ E) → ZMod 2, (∀ d ∈ allPorts G, φ d = colour b G μ f d) ∧
      ∀ l, φ (.inl l, false) = colour b G μ f (leg l) + f (.inl l) :=
    ⟨fun d => if d ∈ allPorts G then colour b G μ f d else colour b G μ f (mate d) + f d.1, fun d h => ite_eq_left h,
      fun l => ite_eq_right (by simp [T.leg_mem])⟩
  have h3 (d) (hd : d ∈ allPorts G) (hb : ¬ Branch μ d) : φ (mate d) = φ d + f d.1 := by
    rw [h1 d hd]
    by_cases he : Edged d
    · have key (d) (hd : d ∈ allPorts G) (hc : Chord μ d) (hl : (μ d).time < (μ (mate d)).time) :
          colour b G μ f (mate d) = colour b G μ f d + f d.1 := by
        have : passed b μ (μ (mate d)).time = passed b μ (μ d).time := by
          refine filter_congr fun l h => ?_
          rw [mem_range] at h
          have a : d ∉ opened G μ (μ (leg l)).time := by simp [N.closed l h]
          have := mt (T.time_inj (d := leg l) (T.leg_mem.2 ⟨rfl, h⟩) hd) (by rintro rfl; simp [Chord] at hc)
          simp only [mem_opened, hd, hc, true_and] at a
          omega
        rw [colour, colour, this, N.chord d hd hc hl, sum_insert (by simp [mem_opened])]; ring
      rw [h1 _ (T.mate_mem hd he)]
      obtain h | h := (T.time_mate hd he).lt_or_gt
      · have := key _ (T.mate_mem hd he) (chord_mate.2 ⟨he, hb⟩) (by simpa)
        simp only [mate_mate, mate_fst] at this
        rw [this, CharTwo.add_cancel_right]
      · exact key d hd ⟨he, hb⟩ h
    · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
      exact h2 l
  have h4 (d) (hd : d ∈ allPorts G) : φ (nx G d) = φ (mate d) := by
    rw [h1 _ (after_cross (μ := μ) ▸ T.after_mem (T.cross_mem hd)), T.planarityCertificate_lemma1 hg hd]
    split_ifs with hb
    · rw [h1 _ (T.mate_mem hd hb.1)]
    · rw [h3 d hd hb, h1 d hd]
  have h5 := T.acyclic (fun d => f d.1 + (φ d + φ (mate d)))
    (fun d hd hb => by rw [h3 d hd hb, CharTwo.add_cancel_left, CharTwo.add_self_eq_zero])
    (fun d _ => by simp [add_comm]) fun v hv => by
      rw [List.sum_map_add, hf.even v (Multiset.mem_cons_of_mem hv), zero_add, ← T.sum_nx hv φ]
      exact congrArg _ (List.map_congr_left fun d hd => by rw [h4 d (mem_ports hv hd)])
  simp only [CharTwo.add_eq_zero] at h5
  refine ⟨φ, fun d hd => ?_, Multiset.forall_mem_cons.2 ⟨⟨0, ?_⟩,
    fun v hv => (T.turns_iff hv).2 fun d hd => h4 d (mem_ports hv hd)⟩⟩
  · rw [allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · obtain ⟨l, hl, rfl⟩ := mem_outerVertex.1 hd
      rw [add_comm]; exact h5 (leg l) (T.leg_mem.2 ⟨rfl, by simpa using hl⟩)
    · exact h5 d hd
  · suffices ∀ n ≤ b, Turns φ (∑ l ∈ range n, f (.inl l)) (outerVertex (List.range n)) 0 by simpa [hg] using this b le_rfl
    intro n hn
    induction n with
    | zero => exact rfl
    | succ n ih =>
      have e : colour b G μ f (leg n) = ∑ l ∈ range n, f (.inl l) := by simp [colour, N.closed n hn, N.order n hn]
      rw [planarityCertificate_lemma2]
      refine ⟨by rw [h2, e, sum_range_succ], ?_⟩
      change Turns φ (φ (leg n)) _ _
      rw [h1 _ (T.leg_mem.2 ⟨rfl, hn⟩), e]; exact ih (by omega)

lemma colour_of_plane (hp : ∀ f, IsCycle (outerVertex (List.range b) ::ₘ G) f → IsBoundary (outerVertex (List.range b) ::ₘ G) f)
    (g : ℕ ⊕ E → ZMod 2) (hg : ∑ l ∈ range b, g (.inl l) = 0) :
    (∀ d ∈ allPorts G, Chord μ d → colour b G μ g (mate d) = colour b G μ g d + g d.1) ∧
      ∀ l < b, colour b G μ g (leg l) = ∑ k ∈ range l, g (.inl k) := by
  have tr (d) (hd : d ∈ allPorts G) : (d.1, true) ∈ allPorts G := by
    obtain ⟨l | e, _ | _⟩ := d
    exacts [by simp [T.leg_mem] at hd, hd, T.mate_mem hd (by simp), hd]
  obtain ⟨f, f0, f1⟩ : ∃ f : ℕ ⊕ E → ZMod 2, (∀ e, (e, true) ∉ allPorts G → f e = 0) ∧ ∀ d ∈ allPorts G,
      f d.1 = if Branch μ d then colour b G μ g d + colour b G μ g (mate d) else g d.1 := by
    refine ⟨fun e => if (e, true) ∈ allPorts G then
      if Branch μ (e, true) then colour b G μ g (e, true) + colour b G μ g (e, false) else g e else 0,
      fun e h => ite_eq_right h, fun d hd => (ite_eq_left (tr d hd)).trans ?_⟩
    obtain ⟨e, _ | _⟩ := d
    · exact if_congr (branch_mate (d := (e, false))) (add_comm ..) rfl
    · rfl
  have f2 (l) (hl : l < b) : f (.inl l) = g (.inl l) := by simpa [Branch] using f1 (leg l) (T.leg_mem.2 ⟨rfl, hl⟩)
  have hf : IsCycle (outerVertex (List.range b) ::ₘ G) f := by
    refine ⟨Multiset.forall_mem_cons.2 ⟨?_, fun v hv => ?_⟩, fun d hd => f0 _ fun h => hd ?_⟩
    · rw [planarityCertificate_lemma3, ← hg]; exact sum_congr rfl fun l hl => f2 l (mem_range.1 hl)
    · rw [← T.sum_nx hv (colour b G μ g)]
      refine congrArg _ (List.map_congr_left fun d hd => ?_)
      rw [f1 d (mem_ports hv hd), T.planarityCertificate_lemma1 hg (mem_ports hv hd)]
      split_ifs
      exacts [rfl, (CharTwo.add_cancel_left ..).symm]
    · rw [allPorts_cons, Multiset.mem_add]
      obtain ⟨l | e, _ | _⟩ := d
      exacts [.inl (mem_outerVertex.2 ⟨l, List.mem_range.2 (T.leg_mem.1 h).2, rfl⟩), .inr h, .inr (T.mate_mem h (by simp)), .inr h]
  obtain ⟨φ, h1, h2⟩ := hp f hf
  obtain ⟨⟨a, h3⟩, h2⟩ := Multiset.forall_mem_cons.1 h2
  have h1 (d) (hd : d ∈ allPorts G) (hb : ¬ Branch μ d) : φ (mate d) = φ d + g d.1 := by
    have := h1 d (by simp [hd])
    rw [f1 d hd, ite_eq_right hb] at this
    rw [this, CharTwo.add_cancel_left]
  have h4 : ∀ d ∈ allPorts G, colour b G μ g d = φ d - φ (leg 0) := by
    refine T.walk (by simp [colour, T.time_root]) fun d hd _ ih => ?_
    obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (T.cross_mem (μ := μ) hd)
    rw [T.colour_after hg hd, ih, after, (T.turns_iff hv).1 (h2 v hv) _ hc, cross]
    split_ifs with hb
    · simp
    · rw [h1 d hd hb]; ring
  have h5 (n) : ∀ a c, Turns φ a (outerVertex (List.range n)) c → ∀ l, l + 1 < n → φ (leg (l + 1)) = φ (mate (leg l)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a c h l hl
      rw [planarityCertificate_lemma2] at h
      obtain hl | rfl := Nat.lt_succ_iff_lt_or_eq.1 hl
      · exact ih _ _ h.2 l hl
      · rw [planarityCertificate_lemma2] at h; exact h.2.1.symm
  refine ⟨fun d hd hc => ?_, fun l hl => ?_⟩
  · rw [h4 d hd, h4 _ (T.mate_mem hd hc.1), h1 d hd hc.2]; ring
  · rw [h4 (leg l) (T.leg_mem.2 ⟨rfl, hl⟩)]
    induction l with
    | zero => simp
    | succ l ih =>
      rw [h5 b _ _ h3 l hl, h1 (leg l) (T.leg_mem.2 ⟨rfl, by omega⟩) (by simp [Branch]), sum_range_succ, ← ih (by omega)]
      ring

theorem nested_of_plane (hp : ∀ f, IsCycle (outerVertex (List.range b) ::ₘ G) f → IsBoundary (outerVertex (List.range b) ::ₘ G) f) :
    Nested b G μ := by
  have one (c t) (hc : c ∈ opened G μ t) :
      (∀ d ∈ allPorts G, Chord μ d → d.1 ≠ c.1 → (c ∈ opened G μ (μ (mate d)).time ↔ c ∈ opened G μ (μ d).time)) ∧
      ∀ l < b, c ∉ opened G μ (μ (leg l)).time := by
    rw [mem_opened] at hc
    have hl (l) : Sum.inl l ≠ c.1 := fun e => by simpa [Edged, ← e] using hc.2.1.1
    have e (d) : colour b G μ (fun e => if e = c.1 then 1 else 0) d = if c ∈ opened G μ (μ d).time then 1 else 0 := by
      simp only [colour, hl, ite_false, sum_const_zero, add_zero]
      rw [← sum_ite_eq' _ c fun _ => (1 : ZMod 2)]
      refine sum_congr rfl fun a ha => if_congr ⟨fun h => (eq_or_mate h).resolve_right ?_, fun h => h ▸ rfl⟩ rfl rfl
      rintro rfl
      rw [mem_opened, mate_mate] at ha; omega
    obtain ⟨h1, h2⟩ := T.colour_of_plane hp (fun e => if e = c.1 then 1 else 0) (by simp [hl])
    simp only [e] at h1 h2
    refine ⟨fun d hd hh hne => ?_, fun l h => by simpa [hl] using h2 l h⟩
    have := h1 d hd hh
    rw [ite_eq_right hne, add_zero] at this
    by_cases p : c ∈ opened G μ (μ d).time <;> simpa [p] using this
  have closed (l) (hl : l < b) : opened G μ (μ (leg l)).time = ∅ :=
    eq_empty_of_forall_notMem fun c hc => (one c _ hc).2 l hl hc
  refine ⟨fun d hd hh hl => ext fun c => ?_, closed, fun l hl => ext fun k => ?_⟩
  · by_cases h : c = d
    · simp [h, mem_opened, hd, hh, hl]
    have (t) (hc : c ∈ opened G μ t) := (one c t hc).1 d hd hh fun e => by
      obtain rfl := (eq_or_mate e.symm).resolve_left h
      rw [mem_opened, mate_mate] at hc; omega
    simp only [mem_insert, h, false_or]
    exact ⟨fun h => (this _ h).1 h, fun h => (this _ h).2 h⟩
  obtain rfl | l0 := eq_or_ne l 0
  · simp [T.time_root]
  have z : 0 ∈ passed b μ (μ (leg l)).time := by
    have := mt (T.time_inj (d := leg l) (T.leg_mem.2 ⟨rfl, hl⟩) T.root_mem) (by simpa)
    rw [mem_passed]; rw [T.time_root] at *; omega
  obtain rfl | k0 := eq_or_ne k 0
  · simp [z]; omega
  by_cases hk : k < b
  · have := (T.colour_of_plane hp (fun e => (if e = .inl k then 1 else 0) - if e = .inl 0 then 1 else 0)
      (by simp [hk, T.pos])).2 l hl
    simp [colour, closed l hl, z, Nat.pos_of_ne_zero l0] at this
    by_cases p : k < l <;> simpa [p] using this
  · simp [mem_passed, hk]; omega

end Tour

end GaussianFoundations.Seed.PlanarityCertificateLabels
end
end

-- PlanarCrossing/PlanarityCertificate/SimpleGraphs.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b B : ℕ} {G : Net (ℕ ⊕ E)} {μ μ' : Port (ℕ ⊕ E) → Mark}

private theorem mark_coordinates {a b : Mark} (h1 : a.depth = b.depth) (h2 : a.up = b.up)
    (h3 : a.time = b.time) (h4 : a.height = b.height) (h5 : a.seen = b.seen) : a = b := by
  cases a; cases b; simp_all

structure Step (b : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (d d' : Port (ℕ ⊕ E)) : Prop where
  time : d' ≠ leg 0 → (μ d').time = (μ d).time + 1
  height : ((μ d').height : ℤ) = (μ d).height + rise μ d
  seen : (μ d').seen = if Edged d then (μ d).seen else ((μ d).seen + 1) % b

def Mark.Small (b B : ℕ) (m : Mark) : Prop := m.depth < B ∧ m.time < B ∧ m.height < B ∧ m.seen < b

structure Passes (b B : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop where
  tree : TreeAt μ v
  step : ∀ p ∈ corners v, Step b μ (cross μ p.1) p.2
  legs : ∀ l s, (.inl l, s) ∈ v →
    s = true ∧ l < b ∧ (μ (leg l)).seen = l ∧ (μ (leg l)).height = 0 ∧ (l = 0 → (μ (leg l)).time = 0)
  chord : ∀ d ∈ v, Chord μ d → (μ d).time < (μ (mate d)).time → (μ (mate d)).height = (μ d).height + 1
  small : ∀ d ∈ v, (μ d).Small b B ∧ (Edged d → (μ (mate d)).Small b B)

namespace Simple

variable (S : Simple b G) (h : ∀ v ∈ G, Passes b B μ v)
include S h

lemma step {d} (hd : d ∈ allPorts G) : Step b μ d (after G μ d) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (S.cross_mem (μ := μ) hd)
  simpa [after] using (S.forall_corners hv).1 (h v hv).step _ hc

lemma at_leg {l} (hl : l < b) : (μ (leg l)).seen = l ∧ (μ (leg l)).height = 0 ∧ (l = 0 → (μ (leg l)).time = 0) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (S.leg_mem.2 ⟨rfl, hl⟩)
  exact ((h v hv).legs _ _ hc).2.2

lemma tour : Tour b G μ := ⟨⟨S, fun v hv => (h v hv).tree⟩, (S.at_leg h S.pos).2.2 rfl, fun _ hd => (S.step h hd).time⟩

theorem nested : Nested b G μ := by
  have T := S.tour h
  have hh : ∀ d ∈ allPorts G, (μ d).height = (opened G μ (μ d).time).card := by
    refine T.walk (by simp [T.time_root, (S.at_leg h S.pos).2.1]) fun d hd _ ih => ?_
    have := T.sum_opened_after (fun _ => (1 : ℤ)) hd
    simp only [sum_const, nsmul_eq_mul, smul_eq_mul, mul_one] at this
    have := (S.step h hd).height
    omega
  have key (l k) (hl : l < b) (h1 : passed b μ (μ (leg l)).time = range k) (h2 : (μ (leg l)).seen = k % b) : k = l := by
    have : l ∉ range k := by simp [← h1, mem_passed]
    rw [mem_range] at this
    rw [(S.at_leg h hl).1, Nat.mod_eq_of_lt (by omega)] at h2
    exact h2.symm
  have hs : ∀ d ∈ allPorts G, ∃ k, passed b μ (μ d).time = range k ∧ (μ d).seen = k % b := by
    refine T.walk ⟨0, by simp [T.time_root, (S.at_leg h S.pos).1]⟩ fun d hd hn ⟨k, h1, h2⟩ => ?_
    rw [T.time_after d hd hn, (S.step h hd).seen]
    split_ifs with he
    · exact ⟨k, by rwa [T.passed_edged hd he], h2⟩
    · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
      obtain rfl := key l k hl h1 h2
      exact ⟨k + 1, by rw [T.passed_leg hl, h1, range_add_one], by rw [(S.at_leg h hl).1]⟩
  refine ⟨fun d => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · induction d using (measure fun d => (μ d).time).wf.induction with | _ d ih =>
    intro hd hc hl
    refine (eq_of_subset_of_card_le (insert_subset (mem_opened.2 ⟨hd, hc, hl, le_rfl⟩) fun c h => ?_) ?_).symm
    · obtain ⟨c1, c2, c3, c4⟩ := mem_opened.1 h
      have a : d ∉ opened G μ (μ (mate c)).time := by
        rw [ih c c3 c1 c2 (by omega), mem_insert, mem_opened]
        rintro (rfl | h) <;> omega
      have := mt (T.time_inj hd (T.mate_mem c1 c2.1)) (by rintro rfl; rw [mate_mate] at hl; omega)
      simp only [mem_opened, hd, hc, true_and] at a
      exact mem_opened.2 ⟨c1, c2, by omega, by omega⟩
    · obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
      rw [card_insert_of_notMem (by simp [mem_opened]), ← hh d hd, ← hh _ (T.mate_mem hd hc.1),
        (h v hv).chord d hdv hc hl]
  · rw [← card_eq_zero, ← hh (leg l) (S.leg_mem.2 ⟨rfl, hl⟩), (S.at_leg h hl).2.1]
  · obtain ⟨k, h1, h2⟩ := hs (leg l) (S.leg_mem.2 ⟨rfl, hl⟩)
    rwa [key l k hl h1 h2] at h1

end Simple

lemma Tree.depth_le (T : Tree b G μ) (T' : Tree b G μ') : ∀ d ∈ allPorts G, (μ' d).depth ≤ (μ d).depth := by
  refine T.descend ?_ (fun v hv d hd d' hd' h => ?_) fun d hd hu h => ?_
  · obtain ⟨v, hv, hd⟩ := mem_allPorts.1 T.root_mem
    simp [(T'.test v hv).root hd]
  · rwa [(T.test v hv).same d' hd' d hd, (T'.test v hv).same d' hd' d hd]
  · obtain ⟨he, hl⟩ := T.of_up hd hu
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    have := (T'.test v hv).near d hd he
    omega

lemma find_congr {α : Type} {p q : α → Bool} {v : List α} (h : ∀ a ∈ v, p a = q a) : v.find? p = v.find? q := by
  rw [← List.head?_filter, ← List.head?_filter, List.filter_congr h]

theorem Simple.unique (S : Simple b G) (h : ∀ v ∈ G, Passes b B μ v) (h' : ∀ v ∈ G, Passes b B μ' v) :
    ∀ d ∈ allPorts G, μ' d = μ d := by
  have T := S.tour h
  have T' := S.tour h'
  have e1 (d) (hd : d ∈ allPorts G) : (μ' d).depth = (μ d).depth :=
    (T.depth_le T'.toTree d hd).antisymm (T'.depth_le T.toTree d hd)
  have e2 (d) (hd : d ∈ allPorts G) : (μ' d).up = (μ d).up := by
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    rw [Bool.eq_iff_iff, (T.test v hv).up d hd, (T'.test v hv).up d hd]
    refine Eq.congr_left (find_congr fun c hc => decide_eq_decide.2 (and_congr_right fun he => ?_))
    rw [e1 c (mem_ports hv hc), e1 _ (S.mate_mem (mem_ports hv hc) he)]
  have eb (d) (hd : d ∈ allPorts G) : Branch μ' d ↔ Branch μ d :=
    and_congr_right fun he => by rw [e2 d hd, e2 _ (S.mate_mem hd he)]
  have st (d) (hd : d ∈ allPorts G) : Step b μ' d (after G μ d) := by
    simpa only [after, cross, eb d hd] using S.step h' hd
  have e3 : ∀ d ∈ allPorts G, (μ' d).time = (μ d).time :=
    T.walk (by rw [T.time_root, T'.time_root]) fun d hd hn ih => by rw [(st d hd).time hn, T.time_after d hd hn, ih]
  have er (d) (hd : d ∈ allPorts G) : rise μ' d = rise μ d := by
    by_cases he : Edged d
    · simp only [rise, show Chord μ' d ↔ Chord μ d from and_congr_right' (eb d hd).not, e3 d hd, e3 _ (S.mate_mem hd he)]
    · simp [rise, Chord, he]
  have e4 : ∀ d ∈ allPorts G, (μ' d).height = (μ d).height ∧ (μ' d).seen = (μ d).seen := by
    refine T.walk (by simp [S.at_leg h S.pos, S.at_leg h' S.pos]) fun d hd _ ih => ⟨?_, ?_⟩
    · zify; rw [(st d hd).height, (S.step h hd).height, er d hd, ih.1]
    · rw [(st d hd).seen, (S.step h hd).seen, ih.2]
  exact fun d hd => mark_coordinates (e1 d hd) (e2 d hd) (e3 d hd) (e4 d hd).1 (e4 d hd).2

def Joined (G : Net (ℕ ⊕ E)) : ℕ → List (Port (ℕ ⊕ E)) → Prop
  | 0, v => leg 0 ∈ v
  | k + 1, v => ∃ d ∈ v, Edged d ∧ Joined G k (vx G (mate d))

lemma Simple.exists_tree (S : Simple b G) (hl : Linked G) : ∃ μ, Tree b G μ := by
  have key (d) (hd : d ∈ allPorts G) (h : ∃ c ∈ allPorts G, c.1 = d.1 ∧ ∃ k, Joined G k (vx G c)) :
      ∃ k, Joined G k (vx G d) := by
    obtain ⟨c, hc, e, k, h⟩ := h
    obtain rfl | rfl := eq_or_mate e
    exacts [⟨k, h⟩, ⟨k + 1, d, (vx_mem_and_mem_vx hd).2, S.edged_of_mate hd hc, h⟩]
  have all (d) (hd : d ∈ allPorts G) : ∃ k, Joined G k (vx G d) := by
    refine key d hd (hl.spread (fun e => ∃ c ∈ allPorts G, c.1 = e ∧ ∃ k, Joined G k (vx G c))
      (fun v hv d hd d' hd' h => ⟨d', mem_ports hv hd', rfl, ?_⟩) _ S.root_mem d hd
      ⟨_, S.root_mem, rfl, 0, (vx_mem_and_mem_vx S.root_mem).2⟩)
    rw [S.vertexOf_eq₂ hv hd', ← S.vertexOf_eq₂ hv hd]; exact key d (mem_ports hv hd) h
  obtain ⟨δ, δ1, δ2⟩ : ∃ δ : List (Port (ℕ ⊕ E)) → ℕ, (∀ d ∈ allPorts G, Joined G (δ (vx G d)) (vx G d)) ∧
      ∀ v k, Joined G k v → δ v ≤ k :=
    ⟨fun v => sInf {k | Joined G k v}, fun d hd => Nat.sInf_mem (s := {k | Joined G k (vx G d)}) (all d hd), fun _ _ h => Nat.sInf_le h⟩
  refine ⟨fun d => ⟨δ (vx G d), (vx G d).find? (fun d => decide (Edged d ∧ δ (vx G (mate d)) < δ (vx G d))) = some d,
    0, 0, 0⟩, S, fun v hv => ⟨fun d hd d' hd' => ?_, fun h => ?_, fun d hd he => ?_, fun d hd => ?_, ?_⟩⟩ <;> dsimp only
  · rw [S.vertexOf_eq₂ hv hd, S.vertexOf_eq₂ hv hd']
  · rw [S.vertexOf_eq₂ hv h]; exact Nat.le_zero.1 (δ2 v 0 h)
  · rw [S.vertexOf_eq₂ hv hd]; exact δ2 v _ ⟨d, hd, he, δ1 _ (S.mate_mem (mem_ports hv hd) he)⟩
  · rw [decide_eq_true_iff, S.vertexOf_eq₂ hv hd]
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (hl.ne v hv)
  have := δ1 d (mem_ports hv hd)
  rw [S.vertexOf_eq₂ hv hd] at this
  cases e : δ v with
  | zero => rw [e] at this; exact .inl this
  | succ k =>
    rw [e] at this
    obtain ⟨c, hc, he, h⟩ := this
    have : (v.find? fun d => decide (Edged d ∧ δ (vx G (mate d)) < δ (vx G d))).isSome :=
      List.find?_isSome.2 ⟨c, hc, decide_eq_true ⟨he, by rw [S.vertexOf_eq₂ hv hc, e]; exact Nat.lt_succ_of_le (δ2 _ _ h)⟩⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 this
    have hcv := List.mem_of_find?_eq_some hc
    exact .inr ⟨c, hcv, by rwa [decide_eq_true_iff, S.vertexOf_eq₂ hv hcv]⟩

lemma Tree.exists_tour (T : Tree b G μ) : ∃ μ, Tour b G μ := by
  obtain ⟨τ, τ1, τ2⟩ : ∃ τ : Port (ℕ ⊕ E) → ℕ, (∀ d ∈ allPorts G, (after G μ)^[τ d] (leg 0) = d) ∧
      ∀ d k, (after G μ)^[k] (leg 0) = d → τ d ≤ k :=
    ⟨fun d => sInf {k | (after G μ)^[k] (leg 0) = d}, fun d hd => Nat.sInf_mem (s := {k | (after G μ)^[k] (leg 0) = d}) (T.reach d hd), fun _ _ h => Nat.sInf_le h⟩
  have mem (k) : (after G μ)^[k] (leg 0) ∈ allPorts G := by
    induction k with
    | zero => exact T.root_mem
    | succ k ih => rw [Function.iterate_succ_apply']; exact T.after_mem ih
  refine ⟨fun d => {μ d with time := τ d}, ⟨T.toSimple, fun v hv => have t := T.test v hv; ⟨t.1, t.2, t.3, t.4, t.5⟩⟩,
    Nat.le_zero.1 (τ2 _ 0 rfl), fun d hd (hn : after G μ d ≠ leg 0) => show τ (after G μ d) = τ d + 1 from ?_⟩
  refine (τ2 _ _ (by rw [Function.iterate_succ_apply', τ1 d hd])).antisymm ?_
  have := τ1 _ (T.after_mem (μ := μ) hd)
  cases e : τ (after G μ d) with
  | zero => rw [e] at this; exact absurd this.symm hn
  | succ k =>
    rw [e, Function.iterate_succ_apply'] at this
    exact Nat.succ_le_succ (τ2 _ _ (T.after_inj (mem k) hd this))

lemma lt_card_of_descent {α : Type} {s : Multiset α} (a : α → ℕ) (h : ∀ d ∈ s, a d ≠ 0 → ∃ c ∈ s, a d = a c + 1)
    {d} (hd : d ∈ s) : a d < s.card := by
  have (n : ℕ) : ∀ d ∈ s, a d = n → Multiset.range (n + 1) ⊆ s.map a := by
    induction n with
    | zero => exact fun d hd e => by simpa using ⟨d, hd, e⟩
    | succ n ih =>
      intro d hd e
      obtain ⟨c, hc, e'⟩ := h d hd (by omega)
      rw [Multiset.range_succ]
      exact Multiset.cons_subset.2 ⟨Multiset.mem_map.2 ⟨d, hd, e⟩, ih c hc (by omega)⟩
  simpa using Multiset.card_le_card ((Multiset.le_iff_subset (Multiset.nodup_range _)).2 (this _ d hd rfl))

theorem exists_certificate (hb : 0 < b) (D : IsDisc (List.range b) G) (hB : (allPorts G).card < B) :
    ∃ μ, ∀ v ∈ G, Passes b B μ v := by
  obtain ⟨μ, T⟩ := ((Simple.of_paired hb D.paired D.nodup D.legs).exists_tree D.linked).choose_spec.exists_tour
  have N := T.nested_of_plane D.plane
  let ν (d) : Mark := {μ d with height := (opened G μ (μ d).time).card, seen := (passed b μ (μ d).time).card % b}
  have small (d) (hd : d ∈ allPorts G) : (ν d).Small b B := by
    refine ⟨(lt_card_of_descent (fun d => (μ d).depth) (fun d hd h => ?_) hd).trans hB,
      (lt_card_of_descent (fun d => (μ d).time) (fun d hd h => ?_) hd).trans hB,
      ((card_filter_le _ _).trans (Multiset.toFinset_card_le _)).trans_lt hB, Nat.mod_lt _ hb⟩
    · obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
      have t := T.test v hv
      obtain r | ⟨c, hc, hu⟩ := t.ex
      · exact absurd ((t.same d hd _ r).trans (t.root r)) h
      obtain ⟨he, hl⟩ := T.of_up (mem_ports hv hc) hu
      have := t.near c hc he
      exact ⟨_, T.mate_mem (mem_ports hv hc) he, by rw [t.same d hd c hc]; omega⟩
    · obtain ⟨c, hc, rfl⟩ := T.after_surj μ hd
      exact ⟨c, hc, T.time_after c hc fun e => h (by rw [e, T.time_root])⟩
  have step (d) (hd : d ∈ allPorts G) : Step b ν d (after G μ d) := by
    refine ⟨T.time_after d hd, ?_, (T.passed_after (fun s => s.card % b) (by simp) hd).trans ?_⟩
    · rw [show rise ν d = rise μ d from rfl]
      simpa [ν] using T.sum_opened_after (fun _ => (1 : ℤ)) hd
    split_ifs with he
    · rw [T.passed_edged hd he]
    · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
      rw [T.passed_leg hl, card_insert_of_notMem (by simp [mem_passed])]; simp [ν]
  refine ⟨ν, fun v hv => ⟨have t := T.test v hv; ⟨t.1, t.2, t.3, t.4, t.5⟩, (T.forall_corners hv).2 fun d hd => ?_,
    fun l s h => ?_, fun d hd hc hl => ?_,
    fun d hd => ⟨small d (mem_ports hv hd), fun he => small _ (T.mate_mem (mem_ports hv hd) he)⟩⟩⟩
  · have := step _ (T.cross_mem (μ := μ) (mem_ports hv hd))
    rwa [after_cross] at this
  · obtain ⟨rfl, hl⟩ := T.leg_mem.1 (mem_ports hv h)
    exact ⟨rfl, hl, by simp [ν, N.order l hl, Nat.mod_eq_of_lt hl], by simp [ν, N.closed l hl], fun e => e ▸ T.time_root⟩
  · simp only [ν]
    rw [N.chord d (mem_ports hv hd) hc hl, card_insert_of_notMem (by simp [mem_opened])]

end GaussianFoundations.Seed.PlanarityCertificateLabels
end
end

-- PlanarCrossing/PlanarityCertificate/Soundness.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E E' : Type} {b B : ℕ} {G : Net (ℕ ⊕ E)} {μ : Port (ℕ ⊕ E) → Mark} {v : List (Port (ℕ ⊕ E))} {ls : List ℕ}

def relabel (f : E → E') (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E') := (d.1.map id f, d.2)

@[simp] lemma edged_relabel {f : E → E'} {d} : Edged (relabel f d) ↔ Edged d := by
  obtain ⟨l | e, s⟩ := d <;> simp [relabel]

@[simp] lemma relabel_eq_leg {f : E → E'} {d l s} : relabel f d = (.inl l, s) ↔ d = (.inl l, s) := by
  obtain ⟨l | e, s⟩ := d <;> simp [relabel]

@[simp] lemma mate_relabel {f : E → E'} {d} : mate (relabel f d) = relabel f (mate d) := rfl

lemma passes_relabel (f : E → E') {μ' : Port (ℕ ⊕ E') → Mark}
    (inj : ∀ d ∈ v, ∀ c ∈ v, relabel f d = relabel f c → d = c) (h : ∀ d, d ∈ v ∨ Edged d → μ' (relabel f d) = μ d) :
    Passes b B μ' (v.map (relabel f)) ↔ Passes b B μ v := by
  have h1 (d) (hd : d ∈ v) := h d (.inl hd)
  have h2 (d) (he : Edged d) := h d (.inr he)
  have hl (l s) : (.inl l, s) ∈ v.map (relabel f) ↔ (.inl l, s) ∈ v := by
    simp only [List.mem_map, relabel_eq_leg, exists_eq_right]
  have h3 (l) (hd : leg l ∈ v) : μ' (leg l) = μ (leg l) := h1 _ hd
  have hb (d) : Branch μ' (relabel f d) ↔ Branch μ d := by by_cases he : Edged d <;> simp [Branch, he, h2]
  have hc (d) : Chord μ' (relabel f d) ↔ Chord μ d := by simp [Chord, hb]
  have hx (d) : cross μ' (relabel f d) = relabel f (cross μ d) := by by_cases h : Branch μ d <;> simp [cross, hb, h]
  have hr (d) : rise μ' (relabel f d) = rise μ d := by
    by_cases h : Chord μ d
    · simp [rise, hc, h, h2, h.1]
    · simp [rise, hc, h]
  have hf (d) (hd : d ∈ v) : (v.map (relabel f)).find? (fun d => decide (Edged d ∧ (μ' (mate d)).depth < (μ' d).depth)) =
      some (relabel f d) ↔ v.find? (fun d => decide (Edged d ∧ (μ (mate d)).depth < (μ d).depth)) = some d := by
    rw [List.find?_map, find_congr (q := fun d => decide (Edged d ∧ (μ (mate d)).depth < (μ d).depth))
      fun c _ => by by_cases he : Edged c <;> simp [he, h2], Option.map_eq_some_iff]
    exact ⟨fun ⟨c, hc, e⟩ => by rwa [← inj c (List.mem_of_find?_eq_some hc) d hd e], fun h => ⟨d, h, rfl⟩⟩
  have hs : (∀ p ∈ corners (v.map (relabel f)), Step b μ' (cross μ' p.1) p.2) ↔
      ∀ p ∈ corners v, Step b μ (cross μ p.1) p.2 := by
    rw [corners, ← List.map_rotate, List.zip_map, List.forall_mem_map]
    refine forall₂_congr fun p hp => ?_
    obtain ⟨p1, p2⟩ := mem_of_corner hp
    have := h (cross μ p.1) (by unfold cross; split_ifs with h; exacts [.inr h.1, .inl p1])
    constructor <;> rintro ⟨a1, a2, a3⟩ <;> constructor <;>
      simp only [Prod.map_fst, Prod.map_snd, hx, hr, this, h1 _ p2, edged_relabel, ne_eq, relabel_eq_leg] at a1 a2 a3 ⊢ <;>
      assumption
  have mm {d} (hd : d ∈ v) : relabel f d ∈ v.map (relabel f) := List.mem_map_of_mem hd
  constructor <;> rintro ⟨⟨t1, t2, t3, t4, t5⟩, s, l, c, m⟩
  · refine ⟨⟨fun d hd c hc => ?_, fun h => ?_, fun d hd he => ?_, fun d hd => ?_, t5.imp (hl _ _).1 ?_⟩, hs.1 s,
      fun k s h => ?_, fun d hd h => ?_, fun d hd => ⟨?_, fun he => ?_⟩⟩
    · rw [← h1 d hd, ← h1 c hc, t1 _ (mm hd) _ (mm hc)]
    · rw [← h3 _ h, t2 ((hl _ _).2 h)]
    · simpa [he, h2] using t3 _ (mm hd)
    · rw [← h1 d hd, t4 _ (mm hd), hf d hd]
    · rintro ⟨_, h, hu⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨d, hd, h1 d hd ▸ hu⟩
    · obtain ⟨rfl, a⟩ := l k s ((hl _ _).2 h); exact ⟨rfl, h3 k h ▸ a⟩
    · simpa [h.1, h2] using c _ (mm hd) ((hc d).2 h)
    · exact h1 d hd ▸ (m _ (mm hd)).1
    · simpa [he, h2] using (m _ (mm hd)).2
  · refine ⟨⟨List.forall_mem_map.2 fun d hd => List.forall_mem_map.2 fun c hc => ?_, fun h => ?_,
      List.forall_mem_map.2 fun d hd he => ?_, List.forall_mem_map.2 fun d hd => ?_,
      t5.imp (hl _ _).2 fun ⟨d, hd, hu⟩ => ⟨_, mm hd, (h1 d hd).symm ▸ hu⟩⟩, hs.2 s, fun k s h => ?_,
      List.forall_mem_map.2 fun d hd h => ?_, List.forall_mem_map.2 fun d hd => ⟨?_, fun he => ?_⟩⟩
    · rw [h1 d hd, h1 c hc, t1 _ hd _ hc]
    · rw [hl] at h; rw [h3 _ h, t2 h]
    · rw [edged_relabel] at he; simpa [he, h2] using t3 _ hd
    · rw [h1 d hd, t4 _ hd, hf d hd]
    · rw [hl] at h; obtain ⟨rfl, a⟩ := l k s h; exact ⟨rfl, (h3 k h).symm ▸ a⟩
    · rw [hc] at h; simpa [h.1, h2] using c _ hd h
    · exact (h1 d hd).symm ▸ (m _ hd).1
    · rw [edged_relabel] at he; simpa [he, h2] using (m _ hd).2

def Locally (b B : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop :=
  ∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ Passes b B ν v

lemma Locally.legs (h : Locally b B μ v) {l s} (hd : (.inl l, s) ∈ v) : s = true ∧ l < b :=
  (h.choose_spec.2.legs l s hd).imp_right And.left

lemma no_false_leg (h : ∀ v ∈ G, Locally b B μ v) (l : ℕ) : (.inl l, false) ∉ allPorts G := fun hd => by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  simpa using (h v hv).legs hd

def allCorners (G : Net (ℕ ⊕ E)) : Multiset (Port (ℕ ⊕ E) × Port (ℕ ⊕ E)) := G.bind fun v => .ofList (corners v)

lemma allCorners_fst : (allCorners G).map Prod.fst = allPorts G := by
  simp [allCorners, allPorts, Multiset.map_bind, corners, List.map_fst_zip]

lemma allCorners_snd : (allCorners G).map Prod.snd = allPorts G := by
  rw [allCorners, Multiset.map_bind]
  exact Multiset.bind_congr fun v _ => by simpa [corners, List.map_snd_zip] using v.rotate_perm 1

theorem tight (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex ls ::ₘ G)) (h0 : ls.count 0 = 1) :
    ls.Perm (List.range b) := by
  let S (g : ℕ → ℕ) (d : Port (ℕ ⊕ E)) : ℕ := d.1.elim g fun _ => (μ d).seen
  have e1 : (allPorts G).map (S id) = (allPorts G).map (S fun l => (l + 1) % b) := by
    conv_rhs => rw [← map_cross (μ := μ) fun _ => count_mate hp, ← allCorners_fst]
    rw [← allCorners_snd]
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun p hp => ?_
    obtain ⟨v, hv, hp⟩ := Multiset.mem_bind.1 hp
    obtain ⟨ν, e, P⟩ := h v hv
    obtain ⟨p1, p2⟩ := mem_of_corner hp
    have key (g d) (hd : d ∈ v ∨ Edged d) : S g d = if Edged d then (ν d).seen else g (ν d).seen := by
      obtain ⟨l | a, s⟩ := d
      · obtain ⟨rfl, -, a, -⟩ := P.legs l s (by simpa using hd); simp [S, a]
      · simp [S, e]
    have hb : Branch μ p.1 ↔ Branch ν p.1 := and_congr_right fun he => by rw [e _ he, e (mate _) he]
    have hx : cross μ p.1 = cross ν p.1 := by simp only [cross, hb]
    simp only [Function.comp]
    rw [key _ _ (.inl p2), id, ite_self, hx, (P.step p hp).seen, key]
    unfold cross; split_ifs with h; exacts [.inr h.1, .inl p1]
  have e2 : (allPorts G).filter (¬ Edged ·) = (ls : Multiset ℕ).map leg := by
    ext ⟨l | e, s⟩
    · rw [Multiset.count_filter_of_pos (by simp)]
      cases s
      · rw [Multiset.count_eq_zero.2 (no_false_leg h l), Multiset.count_eq_zero.2 (by simp)]
      · rw [count_leg hp (no_false_leg h), Multiset.count_map_eq_count' leg _ fun _ _ => by simp, Multiset.coe_count]
    · rw [Multiset.count_filter_of_neg (by simp), Multiset.count_eq_zero.2 (by simp)]
  have e3 (g) : (allPorts G).map (S g) = ((allPorts G).filter Edged).map (fun d => (μ d).seen) + (ls : Multiset ℕ).map g := by
    conv_lhs => rw [← Multiset.filter_add_not Edged (allPorts G)]
    rw [Multiset.map_add, e2, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl ?_
    rintro ⟨l | e, s⟩ <;> simp [S]
  rw [e3, e3, add_right_inj, Multiset.map_id] at e1
  have lt (l) (hl : l ∈ ls) : l < b := by
    rw [← List.count_pos_iff, ← count_leg hp (no_false_leg h), Multiset.count_pos] at hl
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hl
    exact ((h v hv).legs hd).2
  refine List.perm_iff_count.2 fun l => ?_
  rw [List.count_range]
  split_ifs with hl
  · induction l with
    | zero => exact h0
    | succ l ih =>
      rw [← Multiset.coe_count, e1, Multiset.count_map]
      conv_rhs => rw [← ih (by omega), ← Multiset.coe_count, Multiset.count_eq_card_filter_eq]
      refine congrArg _ (Multiset.filter_congr fun k hk => ?_)
      obtain a | a : k + 1 < b ∨ k + 1 = b := by have := lt k hk; omega
      · rw [Nat.mod_eq_of_lt a]; omega
      · rw [a, Nat.mod_self]; omega
  · exact List.count_eq_zero.2 (mt (lt l) hl)

lemma glue (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    ∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ ∀ v ∈ G, Passes b B ν v := by
  have hl := no_false_leg h
  have : Nonempty Mark := ⟨μ (leg 0)⟩
  choose! ν e P using h
  refine ⟨fun d => if Edged d then μ d else ν (vx G d) d, fun d h => ite_eq_left h, fun v hv => ?_⟩
  have r : relabel (id : E → E) = id := by funext d; simp [relabel]
  refine (passes_relabel id (μ' := ν v) (by rw [r]; exact fun _ _ _ _ h => h) fun d hd => ?_).1 (by simpa [r] using P v hv)
  rw [r, id]
  split_ifs with he
  · exact e v hv d he
  have hd := hd.resolve_right he
  have w := vx_mem_and_mem_vx (mem_ports hv hd)
  rw [vertex_unique ?_ hv w.1 hd w.2]
  obtain ⟨l | a, s⟩ := d
  · cases s
    · simp [hl]
    · rw [count_leg hp hl]; exact List.nodup_iff_count_le_one.1 List.nodup_range l
  · simp at he

theorem times_nodup (h : ∀ v ∈ G, Passes b B μ v) (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    ((allPorts G).map fun d => (μ d).time).Nodup := by
  have key (p) (hp : p ∈ allCorners G) : (μ p.2).time = if p.2 = leg 0 then 0 else (μ (cross μ p.1)).time + 1 := by
    obtain ⟨v, hv, hp⟩ := Multiset.mem_bind.1 hp
    split_ifs with e
    · rw [e]; exact ((h v hv).legs 0 true (e ▸ (mem_of_corner hp).2 : leg 0 ∈ v)).2.2.2.2 rfl
    · exact ((h v hv).step p hp).time e
  have mono {α β : Type} [DecidableEq α] [DecidableEq β] (f : _ → α) (g : _ → β) (a c)
      (h : ∀ p ∈ allCorners G, a = f p → c = g p) : ((allCorners G).map f).count a ≤ ((allCorners G).map g).count c := by
    rw [Multiset.count_map, Multiset.count_map]
    exact Multiset.card_le_card (Multiset.le_filter.2 ⟨Multiset.filter_le _ _,
      fun p hp => h p (Multiset.mem_filter.1 hp).1 (Multiset.mem_filter.1 hp).2⟩)
  refine Multiset.nodup_iff_count_le_one.2 fun t => ?_
  induction t with
  | zero =>
    refine le_trans ?_ (List.nodup_iff_count_le_one.1 (List.nodup_range (n := b)) 0)
    rw [← count_leg hp (no_false_leg fun v hv => ⟨μ, fun _ _ => rfl, h v hv⟩), ← allCorners_snd, Multiset.map_map]
    refine mono _ _ _ _ fun p hp e => by_contra fun n => ?_
    simp [key p hp, Ne.symm n] at e
  | succ t ih =>
    refine le_trans ?_ ih
    conv_rhs => rw [← map_cross (μ := μ) fun _ => count_mate hp, ← allCorners_fst]
    rw [← allCorners_snd]
    simp only [Multiset.map_map]
    refine mono _ _ _ _ fun p hp => ?_
    simp only [Function.comp, key p hp]
    split_ifs <;> simp

theorem sound (hb : 0 < b) (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    G.card ≤ B ∧ IsDisc (List.range b) G := by
  obtain ⟨ν, -, P⟩ := glue h hp
  have n := times_nodup P hp
  have S := Simple.of_paired hb hp (n.of_map _) (no_false_leg h)
  have T := S.tour P
  refine ⟨?_, hp, S.nodup, no_false_leg h, T.linked, T.plane_of_nested (S.nested P)⟩
  calc G.card = (G.map fun _ => 1).sum := by simp
    _ ≤ (allPorts G).card := by
      rw [allPorts, Multiset.card_bind]
      exact Multiset.sum_map_le_sum_map _ _ fun v hv => List.length_pos_iff.2 (T.linked.ne v hv)
    _ ≤ B := by
      have : (allPorts G).map (fun d => (ν d).time) ⊆ Multiset.range B := fun t ht => by
        obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 ht
        obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
        exact Multiset.mem_range.2 ((P v hv).small d hd).1.2.1
      simpa using Multiset.card_le_card ((Multiset.le_iff_subset n).2 this)

end GaussianFoundations.Seed.PlanarityCertificateLabels
end
end

-- PlanarCrossing/PlanarityCertificate/Main.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

abbrev Label := Bool → Mark

def markOf (m : ℕ → Bool → Mark) (d : Port (ℕ ⊕ Label)) : Mark := d.1.elim m id d.2

def Valid (b B : ℕ) (v : List (Port (ℕ ⊕ Label))) : Prop :=
  v.Nodup ∧ v.length ≤ 3 ∧ Locally b B (markOf fun _ _ => ⟨0, false, 0, 0, 0⟩) v

lemma exists_valid {b B Y : ℕ} (hb : b ≤ Y) (hB : B ≤ Y) (hY : 2 ≤ Y) :
    ∃ N : Finset (List (Port (ℕ ⊕ Label))), N.card ≤ Y ^ 38 ∧ ∀ v, v ∈ N ↔ Valid b B v := by
  let mk (c : Fin Y × Bool × Fin Y × Fin Y × Fin Y) : Mark := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
  have hmk (m : Mark) (h : m.Small b B) : ∃ c, mk c = m :=
    ⟨(⟨_, h.1.trans_le hB⟩, m.up, ⟨_, h.2.1.trans_le hB⟩, ⟨_, h.2.2.1.trans_le hB⟩, ⟨_, h.2.2.2.trans_le hb⟩), rfl⟩
  obtain ⟨C, _, _, pt, hC, hpt⟩ : ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) (pt : C → Port (ℕ ⊕ Label)),
      Fintype.card C ≤ Y ^ 12 ∧ ∀ v, Valid b B v → ∀ d ∈ v, ∃ c, pt c = d := by
    refine ⟨(Fin Y ⊕ (Bool → Fin Y × Bool × Fin Y × Fin Y × Fin Y)) × Bool, inferInstance, ⟨.inl ⟨0, by omega⟩, true⟩,
      fun c => (c.1.map Fin.val (mk ∘ ·), c.2), ?_, ?_⟩
    · calc _ = (Y ^ 1 + (2 * Y ^ 4) ^ 2) * 2 := by simp; ring
        _ ≤ (Y ^ 10 + (Y * Y ^ 4) ^ 2) * Y := by gcongr <;> omega
        _ = 2 * Y ^ 11 := by ring
        _ ≤ Y * Y ^ 11 := by gcongr
        _ = _ := by ring
    · rintro v ⟨-, -, ν, e, P⟩ ⟨l | a, s⟩ hd
      · exact ⟨(.inl ⟨l, (P.legs l s hd).2.1.trans_le hb⟩, s), rfl⟩
      have (t : Bool) : (a t).Small b B := by
        have := P.small _ hd
        simp only [mate_mk, edged_inr, e, markOf, Sum.elim_inr, id, true_implies] at this
        cases s <;> cases t <;> first | exact this.1 | exact this.2
      choose c hc using fun t => hmk _ (this t)
      exact ⟨(.inr c, s), by simp [Function.comp_def, hc]⟩
  refine ⟨(Finset.univ.image fun c : Fin 4 × (Fin 3 → C) => (List.ofFn (pt ∘ c.2)).take c.1).filter (Valid b B), ?_,
    fun v => Finset.mem_filter.trans (and_iff_right_of_imp fun h => ?_)⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    calc _ = 2 ^ 2 * Fintype.card C ^ 3 := by simp
      _ ≤ Y ^ 2 * (Y ^ 12) ^ 3 := by gcongr
      _ = _ := by ring
  · choose! c hc using hpt v h
    have hl := h.2.1
    refine Finset.mem_image.2 ⟨(⟨v.length, by omega⟩, fun i => c (v.getD i (leg 0))), Finset.mem_univ _,
      List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]
    simp [h2, hc]

end PlanarityCertificateLabels

open PlanarityCertificateLabels in
theorem labelledPlaneGraphStatement_holds : LabelledPlaneGraphStatement := by
  refine ⟨76, fun b M hb => ?_⟩
  have hY := Nat.le_self_pow two_ne_zero (M + b + 1)
  obtain ⟨N, hc, hN⟩ := exists_valid (b := b) (B := 4 * M) (Y := (M + b + 1) ^ 2) (by omega) (by nlinarith) (by omega)
  have loc {G : Net (ℕ ⊕ Label)} (h : ∀ v ∈ G, v ∈ N) (v) (hv : v ∈ G) := ((hN v).1 (h v hv)).2.2
  refine ⟨Label, N, by rwa [← pow_mul] at hc, fun v hv => ?_, fun G h hp => ?_, fun ls G h hp => tight (loc h) hp,
    fun E G D hM h3 => ?_⟩
  · exact ⟨((hN v).1 hv).2.1, fun l h => by simpa using ((hN v).1 hv).2.2.legs h⟩
  · exact (sound hb (loc h) hp).imp_left fun h => by omega
  have S := Simple.of_paired hb D.paired D.nodup D.legs
  obtain ⟨μ, P⟩ := exists_certificate (B := 4 * M) hb D (by
    have := Multiset.card_pos_iff_exists_mem.2 ⟨_, S.root_mem⟩
    have : (allPorts G).card ≤ G.card * 3 := by
      simpa [allPorts, Function.comp_def] using Multiset.sum_map_le_sum_map List.length (fun _ => 3) h3
    omega)
  let f (e : E) : Label := fun s => μ (.inr e, s)
  have hf (d) : markOf (fun l s => μ (.inl l, s)) (relabel f d) = μ d := by obtain ⟨l | e, s⟩ := d <;> rfl
  refine ⟨f, fun v hv => ?_, fun f' h' v hv => ?_⟩
  · have inj (d) (hd : d ∈ v) (c) (hc : c ∈ v) (e : relabel f d = relabel f c) : d = c :=
      (S.tour P).time_inj (mem_ports hv hd) (mem_ports hv hc) (by rw [← hf, e, hf])
    refine (hN _).2 ⟨(S.vertex_nodup hv).map_on inj, by simpa [rename] using h3 v hv, _, ?_,
      (passes_relabel f inj fun d _ => hf d).2 (P v hv)⟩
    rintro ⟨l | e, s⟩ <;> simp [markOf]
  · obtain ⟨ν, e, P'⟩ := glue (b := b) (B := 4 * M) (μ := fun d => markOf (fun _ _ => ⟨0, false, 0, 0, 0⟩) (relabel f' d))
      (fun v hv => by
        obtain ⟨n, -, ν, e, P⟩ := (hN _).1 (h' v hv)
        exact ⟨fun d => ν (relabel f' d), fun d h => e _ (edged_relabel.2 h),
          (passes_relabel f' (fun d hd c hc => List.inj_on_of_nodup_map n hd hc) fun _ _ => rfl).1 P⟩) D.paired
    refine List.map_congr_left ?_
    rintro ⟨l | a, s⟩ hd
    · rfl
    have (t : Bool) : f' a t = f a t := by
      refine (e (.inr a, t) (by simp)).symm.trans (S.unique P P' _ ?_)
      have h1 := mem_ports hv hd
      have h2 := S.mate_mem h1 (by simp)
      cases s <;> cases t <;> assumption
    simp [funext this]

end GaussianFoundations.Seed
end
end

-- PlanarCrossing/Trees/PatchesWiringsGrids.lean
section
open Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {X : Type} {p b d m : ℕ} {W : Multiset (Sym2 (Fin p))}

lemma deg_wires_iff_card_le {I : Type} [Fintype I] (ends : I → Sym2 (Fin p)) : Deg (wiringEdgeMultiset ends) d ↔ ∀ a, #{i | a ∈ ends i} ≤ d := by
  simp only [Deg, wiringEdgeMultiset, Multiset.map_map, card_filter]; rfl

lemma Deg.card_le (h : Deg W d) : W.card ≤ p * d := by
  classical
  obtain ⟨I, _, ends, rfl⟩ := exists_wiringEdgeMultiset_eq W
  rw [card_wires_eq_card]
  refine le_trans (card_le_card fun i _ => ?_) ((card_biUnion_le_card_mul univ _ d fun a _ => (deg_wires_iff_card_le _).1 h a).trans
    (by simp))
  simpa using ⟨_, Sym2.out_fst_mem (ends i)⟩

lemma isNetworkOnWiring_of_isPatch {n Q ℓ : ℕ} {F : List ℕ → ℕ} (h : IsPatch (2 ^ n) Q ℓ F) (hp : Q ≤ p) :
    ∃ (W : _) (T : (Fin p → ℕ) → ℤ), IsNetworkOnWiring 0 W T ∧ Deg W (10 * n) ∧
      ∀ ys, Below (2 ^ n) ℓ ys → T (fun a => ys.getD a 0) = F ys := by
  classical
  obtain ⟨q, nb, ok, hQ, hc, hs, hF⟩ := h
  let e : Fin ℓ ⊕ Fin q ↪ Fin p := finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (hQ.trans hp))
  have he (i) : (e (.inl i)).1 = i := rfl
  clear_value e
  have g : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
  let J := {w : (Fin ℓ ⊕ Fin q) × (Fin ℓ ⊕ Fin q) // w.2 ∈ insert w.1 (nb w.1)}
  let val (z : J × Fin n → Bool) (w : J) := g fun i => z (w, i)
  let own (z a) := val z ⟨(a, a), mem_insert_self ..⟩
  refine ⟨_, _, Tabled.wired (ends := fun i : J × Fin n => s(e i.1.1.1, e i.1.1.2)) rfl (tabled_card e
    (fun a x z => (∀ c h, val z ⟨(a, c), h⟩ = own z a) ∧ (a.isLeft → (own z a).1 = x) ∧
      ∀ c h, c ∈ nb a → ok a c (own z a) (val z ⟨(c, a), h⟩)) fun a x z z' hz => ?_), (deg_wires_iff_card_le _).2 fun a => ?_,
    fun ys hy => ?_⟩
  · have h1 (c h) : val z ⟨(a, c), h⟩ = val z' ⟨(a, c), h⟩ := congrArg g (funext fun i => hz _ (by simp))
    have h2 (c h) : val z ⟨(c, a), h⟩ = val z' ⟨(c, a), h⟩ := congrArg g (funext fun i => hz _ (by simp))
    simp only [own, h1, h2]; exact id
  · by_cases ha : ∃ c, a = e c
    · obtain ⟨a, rfl⟩ := ha
      refine (card_le_card_of_injOn (t := ({a} ×ˢ insert a (nb a) ∪ insert a (nb a) ×ˢ {a}) ×ˢ (univ : Finset (Fin n)))
        (Prod.map Subtype.val id) ?_ (Subtype.val_injective.prodMap Function.injective_id).injOn).trans ?_
      · rintro ⟨⟨⟨u, v⟩, h⟩, i⟩ h'
        have := hs u v
        simp only [mem_coe, mem_filter, mem_product, mem_union, mem_insert, mem_singleton, mem_univ, Prod.map_apply,
          Sym2.mem_iff, e.apply_eq_iff_eq] at h h' ⊢
        grind
      · rw [card_product, card_fin]
        refine Nat.mul_le_mul_right _ ((card_union_le _ _).trans ?_)
        simp only [card_product, card_singleton]
        linarith [card_insert_le a (nb a), hc a]
    · simp [not_exists.1 ha]
  · rw [hF ys hy]
    refine congrArg Nat.cast (Eq.symm ?_)
    have lt (ζ : Fin q → Fin (2 ^ n)) (a : Fin ℓ ⊕ Fin q) : assign ys ζ a < 2 ^ n := by
      rcases a with a | a
      · exact hy.2 _ (by simp [assign, hy.1])
      · exact (ζ a).2
    choose A hA using fun ζ a => (⟨⟨_, lt ζ a⟩, rfl⟩ : ∃ y : Fin (2 ^ n), y.1 = assign ys ζ a)
    refine Nat.card_eq_of_bijective (fun ζ => ⟨fun i => g.symm (A ζ.1 i.1.1.1) i.2, fun a => ⟨fun _ _ => rfl, ?_,
      fun c _ h => by simpa [own, val, hA] using ζ.2 a c h⟩⟩) ⟨fun ζ ζ' h => ?_, ?_⟩
    · rcases a with a | a <;> simp [own, val, assign, he, hA]
    · ext a
      simpa [own, val, assign, hA] using congrArg (fun z => (own z.1 (.inr a)).1) h
    · rintro ⟨z, hz⟩
      have key (a) : assign ys (fun a => own z (.inr a)) a = own z a := by
        rcases a with a | a
        · simp only [(hz (.inl a)).2.1 rfl, he]; rfl
        · rfl
      refine ⟨⟨fun a => own z (.inr a), fun a c h => ?_⟩, Subtype.ext (funext fun ⟨⟨⟨a, c⟩, h⟩, i⟩ => ?_)⟩
      · have h' := mem_insert_of_mem (b := c) (hs a c h)
        rw [key, key, ← (hz c).1 a h']; exact (hz a).2.2 c h' h
      · simp only [Fin.ext ((hA _ a).trans (key a)), ← (hz a).1 c h]; simp [val]

open Classical in
def IsConstraintNetwork (m b : ℕ) (W : Multiset (Sym2 (Fin p))) (T : (Fin p → X) → ℤ) : Prop :=
  ∃ (f : Fin p → X → Fin m → ℕ) (rel : Fin p → Fin p → Fin m → Fin m → Prop), (∀ a x y, f a x y ≤ 2 ^ b) ∧
    (∀ a c, s(a, c) ∉ W → ∀ y y', rel a c y y') ∧
    ∀ x, T x = (∑ y : Fin p → Fin m, if ∀ a c, a < c → rel a c (y a) (y c) then ∏ a, f a (x a) (y a) else 0 : ℕ)

lemma IsNetworkOnWiring.isConstraintNetwork_of_network {T : (Fin p → X) → ℤ} (h : IsNetworkOnWiring b W T) (hW : Deg W d) : IsConstraintNetwork (2 ^ d) b W T := by
  obtain ⟨I, _, _, ends, rfl, t, hb, hd, hT⟩ := h
  have emb (a) : ({i // a ∈ ends i} → Bool) ↪ Fin (2 ^ d) := (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_subtype] using Nat.pow_le_pow_right two_pos ((deg_wires_iff_card_le _).1 hW a))).some
  let enc (a) (z : I → Bool) := emb a fun i => z i
  have henc (a z z') : enc a z = enc a z' ↔ ∀ i, a ∈ ends i → z i = z' i := by simp [enc, funext_iff]
  have hf (a x z) : Function.extend (enc a) (t a x) 0 (enc a z) = t a x z :=
    Function.FactorsThrough.extend_apply (fun z z' h => hd _ _ _ _ ((henc ..).1 h)) _ _
  refine ⟨fun a x => Function.extend (enc a) (t a x) 0,
    fun a c y y' => ∀ z z', enc a z = y → enc c z' = y' → ∀ i, ends i = s(a, c) → z i = z' i, fun a x y => ?_,
    fun a c h _ _ _ _ _ _ i hi => (h (by simpa [wiringEdgeMultiset] using ⟨i, hi⟩)).elim, fun x => ?_⟩
  · by_cases h : ∃ z, enc a z = y
    · obtain ⟨z, rfl⟩ := h; exact (hf ..).trans_le (hb ..)
    · exact (Function.extend_apply' _ _ _ h).trans_le (Nat.zero_le _)
  rw [hT]
  simp only [← Nat.cast_prod, ← Nat.cast_sum]
  refine congrArg _ (Fintype.sum_of_injective (fun z a => enc a z)
    (fun z z' h => funext fun i => (henc ..).1 (congrFun h _) i (Sym2.out_fst_mem _)) _ _ (fun y hy => ?_) fun z => ?_)
  · refine ite_eq_right_iff.2 fun hrel => by_contra fun h0 => hy ?_
    have ex (a) : ∃ z, enc a z = y a := by_contra fun h => h0 (prod_eq_zero (mem_univ a) (Function.extend_apply' _ _ _ h))
    choose z hz using ex
    refine ⟨fun i => z (ends i).out.1 i, funext fun a => ((henc a (fun i => z (ends i).out.1 i) _).2 fun i hi => ?_).trans (hz a)⟩
    rcases lt_trichotomy (ends i).out.1 a with h | h | h
    · exact hrel _ _ h _ _ (hz _) (hz _) i ((Sym2.mem_and_mem_iff h.ne).1 ⟨Sym2.out_fst_mem _, hi⟩)
    · rw [h]
    · exact (hrel _ _ h _ _ (hz _) (hz _) i ((Sym2.mem_and_mem_iff h.ne).1 ⟨hi, Sym2.out_fst_mem _⟩)).symm
  · simp only [hf]
    refine (ite_eq_left fun a c _ u v hu hv i hi => ?_).symm
    rw [(henc ..).1 hu i (by simp [hi]), (henc ..).1 hv i (by simp [hi])]

def Expanded (m₀ m ℓ k s b : ℕ) (T : (Fin p → ℕ) → ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ν : ι → ℕ) (N : ι → List ℕ → ℕ), Fintype.card ι = s ∧
    (∀ i, ν i ≤ b ∧ Plane m k ℓ (N i)) ∧ ∀ ys, Below m₀ ℓ ys → T (fun a => ys.getD a 0) = (∑ i, 2 ^ ν i * N i ys : ℕ)

lemma IsConstraintNetwork.grid (grid : GridClaim) {ℓ : ℕ} {T : (Fin p → ℕ) → ℤ} (h : IsConstraintNetwork m b W T) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    Expanded m (m ^ 4) ℓ (4 * (ℓ + p + 1) * (p * p + 1)) ((b + 1) ^ p) (b * p) T := by
  classical
  obtain ⟨f, rel, hb, -, hT⟩ := h
  have : NeZero ℓ := ⟨by omega⟩
  let test (δ : Fin p → Fin (b + 1)) (c : Fin p × Fin p) (v : Fin ℓ ⊕ Fin p → ℕ) : Prop :=
    ∀ y y' : Fin m, v (.inr c.1) = y → v (.inr c.2) = y' → (c.1 < c.2 → rel c.1 c.2 y y') ∧
      (f c.1 (if c.1.1 < ℓ then v (.inl (Fin.ofNat ℓ c.1)) else 0) y).testBit (δ c.1)
  choose N hN eN using fun δ => grid m ℓ p (p * p) 3 (fun c => test δ (finProdFinEquiv.symm c)) hm hℓ fun c => by
    generalize finProdFinEquiv.symm c = c
    exact ⟨{.inr c.1, .inr c.2, .inl (Fin.ofNat ℓ c.1)}, card_le_three, fun v v' h => by
      simp only [test, h (.inr c.1) (by simp), h (.inr c.2) (by simp), h (.inl (Fin.ofNat ℓ c.1)) (by simp)]⟩
  refine ⟨Fin p → Fin (b + 1), inferInstance, fun δ => ∑ a, (δ a).1, N, by simp, fun δ =>
    ⟨(sum_le_card_nsmul _ _ b fun a _ => Fin.is_le _).trans (by simp [mul_comm]), hN δ⟩, fun ys hy => ?_⟩
  have leg (y : Fin p → Fin m) (a : Fin p) : (if a.1 < ℓ then assign ys y (.inl (Fin.ofNat ℓ a)) else 0) = ys.getD a 0 := by
    split_ifs with h
    · simp only [assign, Sum.elim_inl, Fin.val_ofNat, Nat.mod_eq_of_lt h]
    · rw [List.getD_eq_default]; rw [hy.1]; omega
  have key (δ) (y : Fin p → Fin m) : (∀ c, test δ (finProdFinEquiv.symm c) (assign ys y)) ↔
      (∀ a c, a < c → rel a c (y a) (y c)) ∧ ∀ a : Fin p, (f a (ys.getD a 0) (y a)).testBit (δ a) := by
    rw [finProdFinEquiv.symm.forall_congr_right (q := fun c => test δ c (assign ys y))]
    simp only [test, leg]
    simp only [assign, Sum.elim_inr, Fin.val_inj, Prod.forall]
    exact ⟨fun h => ⟨fun a c => (h a c _ _ rfl rfl).1, fun a => (h a a _ _ rfl rfl).2⟩,
      by rintro h a c _ _ rfl rfl; exact ⟨h.1 a c, h.2 a⟩⟩
  rw [hT]
  refine congrArg _ ?_
  simp only [eN _ ys hy, key, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [← prod_congr rfl fun a _ => sum_digits (hb ..), Fintype.prod_sum]
    refine sum_congr rfl fun δ _ => ?_
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, and_iff_right h, Bool.toNat, Bool.cond_eq_ite, Fintype.prod_boole]
    congr
  · simp only [h]; simp

end GaussianFoundations.Seed.Trees
end
end

-- PlanarCrossing/Trees/PlanarNetworks.lean
section
open Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {p m : ℕ}

def marg (s : Finset (Fin p)) (Φ : (Fin p → Fin m) → ℕ) (y : Fin p → Fin m) : ℕ :=
  ∑ y' with ∀ a ∉ s, y' a = y a, Φ y'

lemma marginal_eq_mul {s : Finset (Fin p)} {Φ Ψ : (Fin p → Fin m) → ℕ} {y : Fin p → Fin m} {c : ℕ}
    (h : ∀ y', (∀ a ∉ s, y' a = y a) → Φ y' = c * Ψ y') : marg s Φ y = c * marg s Ψ y := by
  rw [marg, marg, mul_sum]; exact sum_congr rfl fun y' hy => h y' (mem_filter.1 hy).2

lemma marginal_union₂ {s t : Finset (Fin p)} (h : Disjoint s t) (Φ : (Fin p → Fin m) → ℕ) (y) :
    marg (s ∪ t) Φ y = marg s (marg t Φ) y := by
  rw [disjoint_left] at h
  unfold marg
  rw [← sum_fiberwise_of_maps_to (g := fun y' a => if a ∈ s then y' a else y a) (t := {y' | ∀ a ∉ s, y' a = y a})
    (by simp +contextual)]
  refine sum_congr rfl fun u hu => sum_congr (ext fun v => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_union, funext_iff, ← forall_and] at hu ⊢
  exact forall_congr' fun a => by have := hu a; have := @h a; grind

lemma marginal_insert {s : Finset (Fin p)} {a : Fin p} (h : a ∉ s) (Φ : (Fin p → Fin m) → ℕ) (y) :
    marg (insert a s) Φ y = ∑ c, marg s Φ (Function.update y a c) := by
  rw [insert_eq, marginal_union₂ (by simpa), marg, ← sum_image (Function.update_injective y a).injOn]
  exact sum_congr (ext fun v => by simp [Function.update_eq_iff, eq_comm (a := y _)]) fun _ _ => rfl

variable {β : Type} [Fintype β] {B b : ℕ}

lemma Bough.leaf (enc : β → ℕ) (ℓ a : ℕ) (g : ℕ → β → ℕ) (hg : ∀ x s, g x s ≤ 2 ^ b) :
    Bough B b ([a].filter (· < ℓ)) fun x => g (if a < ℓ then enc (x a) else 0) := by
  classical
  by_cases h : a < ℓ
  · rw [List.filter_cons_of_pos (by simpa)]
    exact .inr ⟨fun s c => g (enc c) s, _, fun _ _ => hg .., .leaf, by simp [h]⟩
  · exact .inl ⟨by simp [h], g 0, hg 0, by simp [h]⟩

lemma Bough.cap {b' : ℕ} {vs : List ℕ} {G : (ℕ → β) → β → ℕ} (h : Bough B b vs G) (hv : vs ≠ []) (g : β → ℕ)
    (hg : ∀ s, g s ≤ 2 ^ b') (hB : Fintype.card β * (2 ^ b' * 2 ^ b) ≤ 2 ^ B) :
    ∃ F, Tree B vs.length F ∧ ∀ x, F (vs.map x) = ∑ s, g s * G x s := by
  obtain ⟨M, G₀, hM, h, e⟩ := h.resolve_left fun h => hv h.1
  obtain ⟨F, hF, eF⟩ := h 0 0 (fun ys => ys.head?.elim 0 fun c => ∑ s, g s * M s c)
    (.cap fun c => (sum_le_card_nsmul _ _ _ fun s _ => Nat.mul_le_mul (hg s) (hM s c)).trans hB)
  refine ⟨F, by simpa using hF, fun x => ?_⟩
  have := eF [] (vs.map x) [] rfl (by simp) rfl
  simp only [List.nil_append, List.append_nil, List.head?_cons, Option.elim_some] at this
  simp only [this, e, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

lemma Flat.apex {W : Multiset (Sym2 (Fin p))} (h : Flat W) {i j : Fin p} (hij : i.1 + 1 < j) :
    ∃ k, i < k ∧ k < j ∧ ∀ a c, i ≤ a → a < k → k < c → c ≤ j → s(a, c) ∈ W → a = i ∧ c = j := by
  obtain ⟨k, hk, hmax⟩ := exists_max_image {k | i < k ∧ k < j ∧ (k.1 = i + 1 ∨ s(i, k) ∈ W)} id
    ⟨⟨i + 1, by omega⟩, mem_filter.2 ⟨mem_univ _, Nat.lt_succ_self _, hij, .inl rfl⟩⟩
  simp only [mem_filter, mem_univ, true_and, id] at hk hmax
  refine ⟨k, hk.1, hk.2.1, fun a c h1 h2 h3 h4 hW => ?_⟩
  obtain rfl | h1 := h1.eq_or_lt
  · exact ⟨rfl, by_contra fun h => (hmax c ⟨by omega, by omega, .inr hW⟩).not_gt h3⟩
  · exact (h i a k c h1 h2 h3 (hk.2.2.resolve_left (by omega)) hW).elim

open Classical in
def arc (f : Fin p → Fin m → ℕ) (rel : Fin p → Fin p → Fin m → Fin m → Prop) (i j : Fin p) (y : Fin p → Fin m) : ℕ :=
  if ∀ a c, i ≤ a → a < c → c ≤ j → rel a c (y a) (y c) then ∏ a ∈ Ico i j, f a (y a) else 0

lemma arc_congr (f : Fin p → Fin m → ℕ) (rel) {i j : Fin p} {y y' : Fin p → Fin m} (h : ∀ a, i ≤ a → a ≤ j → y a = y' a) :
    arc f rel i j y = arc f rel i j y' := by
  classical
  refine if_congr (forall₅_congr fun a c _ _ _ => ?_) (prod_congr rfl fun a ha => ?_) rfl
  · rw [h a, h c] <;> omega
  · rw [mem_Ico] at ha; rw [h a] <;> omega

lemma Flat.bough {W : Multiset (Sym2 (Fin p))} (hW : Flat W) {f : Fin p → ℕ → Fin m → ℕ} {rel} {n : ℕ} (ℓ : ℕ)
    (enc : Fin m × Fin m → ℕ) (hb : ∀ a x y, f a x y ≤ 2 ^ b) (hrel : ∀ a c, s(a, c) ∉ W → ∀ y y' : Fin m, rel a c y y')
    (hn : m ^ 4 ≤ 2 ^ n) (d : ℕ) (i j : Fin p) (hd : 0 < d) (hij : j.1 = i + d) :
    ∃ b' G, b' + n = d * (b + n) ∧ Bough (p * (b + n)) b' ((List.range' i d).filter (· < ℓ)) G ∧ ∀ x y,
      marg (Ioo i j) (arc (fun a => f a (if a.1 < ℓ then enc (x a) else 0)) rel i j) y = G x (y i, y j) := by
  classical
  induction d using Nat.strong_induction_on generalizing i j with | _ d ih =>
  obtain rfl | hd := (Nat.succ_le_of_lt hd).eq_or_lt
  · refine ⟨b, _, by simp, .leaf enc ℓ i (fun x s => if rel i j s.1 s.2 then f i x s.1 else 0)
      fun x s => by split <;> simp [hb], fun x y => ?_⟩
    have e1 : Ioo i j = ∅ := by ext; simp; omega
    have e2 : Ico i j = {i} := by ext; simp; omega
    simp only [e1, marg, notMem_empty, not_false_eq_true, forall_const, ← funext_iff, filter_eq', mem_univ, ite_true,
      sum_singleton, arc, e2, prod_singleton]
    refine if_congr ⟨fun h => h i j le_rfl (by omega) le_rfl, fun h a c _ _ _ => ?_⟩ rfl rfl
    rwa [show a = i by omega, show c = j by omega]
  obtain ⟨k, hik, hkj, hk⟩ := hW.apex (i := i) (j := j) (by omega)
  obtain ⟨d₁, d₂, rfl, hd₁⟩ : ∃ d₁ d₂, d = d₁ + d₂ ∧ k.1 = i + d₁ := ⟨k.1 - i, j.1 - k, by omega, by omega⟩
  obtain ⟨b₁, G₁, hb₁, h₁, e₁⟩ := ih d₁ (by omega) i k (by omega) hd₁
  obtain ⟨b₂, G₂, hb₂, h₂, e₂⟩ := ih d₂ (by omega) k j (by omega) (by omega)
  have := h₁.node (n := n) h₂ (fun a a' s => if a' = (a.2, s.2) ∧ a.1 = s.1 ∧ rel i j s.1 s.2 then 1 else 0)
    (fun _ _ _ => by split <;> simp) (by simp; linarith)
    (by linarith [Nat.mul_le_mul_right (b + n) (show d₁ + d₂ ≤ p by omega), n.zero_le])
  rw [← List.filter_append, hd₁, List.range'_append_1] at this
  refine ⟨_, _, by linarith, this, fun x y => ?_⟩
  specialize e₁ x; specialize e₂ x
  generalize (fun a : Fin p => f a (if a.1 < ℓ then enc (x a) else 0)) = g at e₁ e₂ ⊢
  have factor (y) : arc g rel i j y = (if rel i j (y i) (y j) then 1 else 0) * arc g rel i k y * arc g rel k j y := by
    simp only [arc, ite_zero_mul_ite_zero, one_mul]
    refine if_congr ⟨fun h => ⟨⟨?_, fun a c _ _ _ => ?_⟩, fun a c _ _ _ => ?_⟩, fun h a c h1 h2 h3 => ?_⟩ ?_ rfl
    iterate 3 apply h <;> omega
    · obtain h4 | h4 := le_or_gt c k; exact h.1.2 a c h1 h2 h4
      obtain h5 | h5 := le_or_gt k a; exact h.2 a c h5 h2 h3
      by_cases h6 : s(a, c) ∈ W
      · obtain ⟨rfl, rfl⟩ := hk a c h1 h5 h4 h3 h6; exact h.1.1
      · exact hrel a c h6 _ _
    · rw [← prod_union (Ico_disjoint_Ico_consecutive ..), Ico_union_Ico_eq_Ico hik.le hkj.le]
  have inner (y) : marg (Ioo i k) (marg (Ioo k j) (arc g rel i j)) y =
      (if rel i j (y i) (y j) then 1 else 0) * G₂ x (y k, y j) * G₁ x (y i, y k) := by
    rw [← e₁]
    refine marginal_eq_mul fun u hu => ?_
    rw [← hu i (by simp), ← hu k (by simp), ← hu j (by simp; omega), mul_right_comm, ← e₂]
    refine marginal_eq_mul fun v hv => ?_
    rw [factor, hv i (by simp; omega), hv j (by simp), arc_congr g rel fun a _ _ => hv a (by simp; omega)]
  rw [show Ioo i j = insert k (Ioo i k ∪ Ioo k j) by ext; simp only [mem_insert, mem_union, mem_Ioo]; omega,
    marginal_insert (by simp)]
  simp only [marginal_union₂ (show Disjoint (Ioo i k) (Ioo k j) by simp [disjoint_left]; omega), inner, Function.update_self,
    Function.update_of_ne hik.ne, Function.update_of_ne hkj.ne']
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp [ite_and, mul_comm]

theorem IsConstraintNetwork.tree {W : Multiset (Sym2 (Fin (p + 2)))} {T : (Fin (p + 2) → ℕ) → ℤ} {ℓ n : ℕ} (h : IsConstraintNetwork m b W T)
    (hW : Flat W) (hm : 1 ≤ m) (hn : m ^ 4 ≤ 2 ^ n) (hℓ : 1 ≤ ℓ) (hp : ℓ ≤ p) :
    Expanded m (m * m) ℓ ℓ (((p + 2) * (b + n) + 1) ^ ℓ) ((p + 2) * (b + n) * ℓ) T := by
  classical
  obtain ⟨f, rel, hb, hrel, hT⟩ := h
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b', G, hb', hG, eG⟩ := hW.bough ℓ (fun s => (finProdFinEquiv s).1) hb hrel hn (p + 1) 0 (.last _) (by omega) (by simp)
  have legs : (List.range' (0 : Fin (p + 2)).1 (p + 1)).filter (· < ℓ) = List.range ℓ := by
    have := List.Ico.filter_lt 0 (p + 1) ℓ
    rwa [min_eq_right (by omega), List.Ico.zero_bot ℓ] at this
  rw [legs] at hG
  obtain ⟨F, hF, eF⟩ := hG.cap (by simp; omega) (fun s => f (.last _) 0 s.2) (fun _ => hb ..) <| by
    rw [Fintype.card_prod, Fintype.card_fin, ← sq]
    grw [Nat.pow_le_pow_right hm (show 2 ≤ 4 by omega), hn]
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by linarith [n.zero_le])
  rw [List.length_range] at hF
  let dec (c : ℕ) : Fin m × Fin m := finProdFinEquiv.symm (Fin.ofNat _ c)
  obtain ⟨ι, _, ν, N, hc, hN, eN⟩ := hF.digits (m := m * m) dec fun g => by
    rw [sum_range, ← finProdFinEquiv.symm.sum_comp]; simp only [dec, Fin.ofNat_val_eq_self]
  refine ⟨ι, _, ν, N, hc, hN, fun ys hy => ?_⟩
  specialize eG fun a => dec (ys.getD a 0)
  have leg (a : ℕ) : (if a < ℓ then (finProdFinEquiv (dec (ys.getD a 0))).1 else 0) = ys.getD a 0 := by
    split_ifs with h
    · simp only [dec, Equiv.apply_symm_apply, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt ((hy.2 _ (by simp [hy.1, h])).trans_le (Nat.le_mul_self m))
    · rw [List.getD_eq_default]; rw [hy.1]; omega
  simp only [leg] at eG
  rw [hT, ← eN ys hy.1, show ys.map dec = (List.range ℓ).map fun a => dec (ys.getD a 0) from
    List.ext_getElem (by simp [hy.1]) (by simp +contextual), eF, Fintype.sum_prod_type]
  refine congrArg _ ?_
  have all (Φ : (Fin (p + 2) → Fin m) → ℕ) : ∑ y, Φ y = marg (insert 0 (insert (.last _) (Ioo 0 (.last _)))) Φ 0 := by
    rw [eq_univ_of_forall (s := insert _ _) fun a => by simp only [mem_insert, mem_Ioo]; grind]; simp [marg]
  rw [all, marginal_insert (by simp)]
  refine sum_congr rfl fun u _ => ?_
  rw [marginal_insert (by simp)]
  refine sum_congr rfl fun v _ => ?_
  have := eG (Function.update (Function.update 0 0 u) (.last _) v)
  rw [Function.update_of_ne Fin.last_pos.ne, Function.update_self, Function.update_self] at this
  rw [← this]
  refine marginal_eq_mul fun y hy' => ?_
  rw [arc, mul_ite, mul_zero]
  refine if_congr (by simp [Fin.le_last]) ?_ rfl
  rw [show (univ : Finset (Fin (p + 2))) = insert (.last _) (Ico 0 (.last _)) by ext; simp [Fin.le_last],
    prod_insert (by simp), hy' _ (by simp), Function.update_self, List.getD_eq_default _ _ (by simp [hy.1]; omega)]

end GaussianFoundations.Seed.Trees
end
end

-- PlanarCrossing/Trees/Main.lean
section
open Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Trees
end GaussianFoundations.Seed.Trees
section
open GaussianFoundations GaussianFoundations.Seed GaussianFoundations.Seed.Trees

def GaussianFoundations.Seed.Trees.terms (n ℓ K D : ℕ) : Set ({ys // Below (2 ^ n) ℓ ys} → ℤ) :=
  {T | ∃ (neg error : Bool) (ν k : ℕ) (N : _), Plane (2 ^ (40 * n)) k ℓ N ∧
    (if error then k ≤ K ∧ ν ≤ (K + 3) * n else k ≤ ℓ ∧ ν ≤ (K + D) * n) ∧ ∀ ys, T ys = (-1) ^ neg.toNat * 2 ^ ν * N ys.1}

lemma GaussianFoundations.Seed.Trees.neg_mem_terms {n ℓ K D T} (h : T ∈ terms n ℓ K D) : -T ∈ terms n ℓ K D := by
  obtain ⟨neg, error, ν, k, N, h1, h2, h3⟩ := h
  exact ⟨!neg, error, ν, k, N, h1, h2, fun ys => by cases neg <;> simp [h3]⟩

def GaussianFoundations.Seed.Trees.onLegs (p n ℓ : ℕ) : ((Fin p → ℕ) → ℤ) →+ {ys // Below (2 ^ n) ℓ ys} → ℤ :=
  .mk' (fun T ys => T fun a => ys.1.getD a 0) fun _ _ => rfl

lemma GaussianFoundations.Seed.Trees.Expanded.isSumOfAtMost_terms_smul {p m₀ m ℓ k s b n K D r : ℕ} {T : (Fin p → ℕ) → ℤ} (h : Expanded m₀ m ℓ k s b T) (h0 : 2 ^ n ≤ m₀)
    (h1 : m₀ ≤ m) (h2 : m ≤ 2 ^ (40 * n)) {c : ℤ} (hc : |c| ≤ (2 ^ r : ℕ)) (error : Bool)
    (hk : if error then k ≤ K ∧ b + r ≤ (K + 3) * n else k ≤ ℓ ∧ b + r ≤ (K + D) * n) :
    IsSumOfAtMost (terms n ℓ K D) (s * (r + 1)) (onLegs p n ℓ (c • T)) := by
  obtain ⟨ι, _, ν, N, rfl, hN, hT⟩ := h
  obtain ⟨neg, a, rfl⟩ : ∃ (neg : Bool) (a : ℕ), c = (-1) ^ neg.toNat * a := by
    obtain ⟨a, h | h⟩ := c.eq_nat_or_neg
    exacts [⟨false, a, by simpa⟩, ⟨true, a, by simpa⟩]
  replace hc : a ≤ 2 ^ r := by rw [abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast] at hc; exact_mod_cast hc
  convert IsSumOfAtMost.sum (u := univ) (s := 1) (S := terms n ℓ K D) (f := fun (i : ι × Fin (r + 1)) ys =>
    (a.testBit i.2).toNat * ((-1) ^ neg.toNat * 2 ^ (ν i.1 + i.2) * N i.1 ys.1)) (fun i _ => ?_) using 1
  · simp
  · ext ys
    change _ * T _ = _
    conv_lhs => rw [hT _ (ys.2.mono h0), ← sum_digits hc]
    push_cast
    simp only [Finset.sum_apply, Fintype.sum_prod_type, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · cases a.testBit i.2
    · simp only [Bool.toNat_false, Nat.cast_zero, zero_mul]; exact .zero
    obtain ⟨G, hG, eG⟩ := (hN i.1).2.exists_widen h2
    refine .of_mem ⟨neg, error, ν i.1 + i.2, k, G, hG, ?_, fun ys => by simp [eG _ (ys.2.mono (h0.trans h1))]⟩
    have := (hN i.1).1
    split_ifs at hk ⊢ <;> omega

lemma GaussianFoundations.Seed.Trees.eventually_poly_le (c e : ℕ) : ∀ᶠ n : ℕ in atTop, (c * n + 1) ^ e ≤ 2 ^ n := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (2 * e) one_lt_two).eventuallyLE,
    eventually_gt_atTop c] with n h hn
  have : n ^ (2 * e) ≤ 2 ^ n := by simp at h; exact_mod_cast h
  rw [pow_mul] at this
  exact (Nat.pow_le_pow_left (by nlinarith) e).trans this

lemma GaussianFoundations.Seed.Trees.few_terms_onLegs (Q c : ℕ) : ∃ K, ∀ D, ∀ᶠ n in atTop, ∀ ℓ k, 1 ≤ ℓ → ℓ ≤ Q → k ≤ n →
    ∀ T ∈ pieces (Q + 2) ℕ (c * n) (10 * n) (2 ^ (D * n)) (2 ^ (3 * k)), IsSumOfAtMost (terms n ℓ K D) (2 ^ n) (onLegs _ n ℓ T) := by
  obtain ⟨K, hK, hK'⟩ := exists_ge_ge ((Q + 2) * (c + 40) * (Q + 1)) (4 * (Q + (Q + 2) + 1) * ((Q + 2) * (Q + 2) + 1))
  refine ⟨K, fun D => ?_⟩
  filter_upwards [eventually_poly_le (K + D + 3) (Q + 2 + 1)] with n hn
  rw [pow_succ _ (Q + 2)] at hn
  rintro ℓ k hℓ hQ hk _ ⟨a, W, N, hN, hW, rfl, h⟩
  have h0 : 2 ^ n ≤ 2 ^ (10 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have h4 : (2 ^ (10 * n)) ^ 4 ≤ 2 ^ (40 * n) := le_of_eq (by ring)
  have b1 : (Q + 2) * (c * n + 40 * n) * ℓ ≤ K * n := by grw [← hK, hQ.trans Q.le_succ]; exact le_of_eq (by simp; ring)
  have b2 : (Q + 2) * (c * n + 40 * n) ≤ K * n := (Nat.le_mul_of_pos_right _ hℓ).trans b1
  have b3 : c * n * (Q + 2) ≤ K * n := le_trans (by rw [mul_comm]; gcongr; omega) b2
  have b4 : c * n ≤ K * n := (Nat.le_mul_of_pos_right _ (by omega)).trans b3
  rw [add_mul, add_mul] at hn
  rcases h with ⟨hflat, ha⟩ | ha
  · refine (((hN.isConstraintNetwork_of_network hW).tree hflat Nat.one_le_two_pow h4 hℓ hQ).isSumOfAtMost_terms_smul h0 (Nat.le_mul_self _) ?_ ha false
      (by rw [ite_eq_right (by simp), add_mul K]; omega)).le (le_trans (Nat.mul_le_mul
      (pow_le_pow (by omega) (by omega) (by omega)) (by omega)) hn)
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · exact (((hN.isConstraintNetwork_of_network hW).grid gridClaim Nat.one_le_two_pow hℓ).isSumOfAtMost_terms_smul h0 (Nat.le_self_pow (by omega) _) h4 ha true
      (by rw [ite_eq_left (by simp), add_mul K]; exact ⟨by grw [hQ, hK'], by omega⟩)).le
      (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)) hn)

lemma GaussianFoundations.Seed.Trees.few_terms_smul_sub (H : CrossingBuilt) (Q : ℕ) : ∃ K, ∀ D, ∀ᶠ n in atTop, ∀ ℓ F, 1 ≤ ℓ → IsPatch (2 ^ n) Q ℓ F →
    ∃ T, (∀ ys, T ys = (F ys.1 : ℤ)) ∧ IsSumOfAtMost (terms n ℓ K D) (2 ^ (3 * n)) T ∧
      ∀ μ : ℤ, ∃ Y, IsSumOfAtMost (terms n ℓ K D) (2 ^ (3 * n)) (μ • T - (2 ^ (D * n) : ℕ) • Y) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (Q + 2) ^ 2 + 4 := ⟨_, rfl⟩
  have hA0 : 0 < A := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = 40 * A * (Q + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := few_terms_onLegs Q (t + 1)
  refine ⟨K, fun D => ?_⟩
  filter_upwards [hK D, (Nat.tendsto_div_const_atTop hA0.ne').eventually
    ((uncross H t (D * (2 * A))).and (eventually_ge_atTop 1))] with n hn ⟨⟨s, hs, hU⟩, hk⟩ ℓ F hℓ hF
  have k1 : n ≤ 2 * A * (n / A) := by nlinarith [Nat.lt_mul_div_succ n hA0]
  have k2 := Nat.mul_div_le n A
  have k3 := Nat.div_le_self n A
  generalize n / A = k at *
  specialize hn ℓ k hℓ (by obtain ⟨_, _, _, h, _⟩ := hF; omega) k3
  obtain ⟨W, T, hT, hW, eT⟩ := isNetworkOnWiring_of_isPatch hF (Nat.le_add_right Q 2)
  refine ⟨onLegs _ n ℓ T, fun ys => eT _ ys.2, (hn T ⟨1, W, T, hT.le (Nat.zero_le _), hW, by simp,
    .inr (by exact_mod_cast Nat.one_le_two_pow)⟩).le (Nat.pow_le_pow_right two_pos (by omega)), fun μ => ?_⟩
  have pot : (W.map len).sum ≤ t * k := by
    refine (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun e _ => len_le e)).trans ?_
    rw [Multiset.card_map, smul_eq_mul, ht]
    grw [hW.card_le, k1]
    exact le_of_eq (by ring)
  obtain ⟨R, hR, _, ⟨Y, rfl⟩, e⟩ := (all_moves (B := (t + 1) * n) (hU (2 ^ (D * n)) (by positivity)
    (by rw [mul_assoc]; gcongr)) (by positivity) (t + 1) hT hW (by linarith) (by simpa) μ).strip
  refine ⟨onLegs _ n ℓ Y, ?_⟩
  rw [← map_zsmul, ← map_nsmul, ← map_sub, e, nsmulAddMonoidHom_apply, add_sub_cancel_right]
  refine (hR.bind _ hn).le ?_
  rw [← hA, show 3 * n = n + n + n by ring, pow_add 2, pow_add 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hs.trans (Nat.pow_le_pow_right two_pos k3)) (Nat.pow_le_pow_right two_pos k2))

lemma GaussianFoundations.Seed.Trees.exists_digits_few {M : Type} [AddCommGroup M] {S : Set M} {s L : ℕ} {T : M} (hS : ∀ a ∈ S, -a ∈ S) (hL : L ≠ 0)
    (h1 : IsSumOfAtMost S s T) (h : ∀ μ : ℤ, ∃ Y, IsSumOfAtMost S s (μ • T - (2 ^ L : ℕ) • Y)) :
    ∃ Z : Fin L → M, T = ∑ j, (2 ^ j.1 : ℕ) • Z j ∧ ∀ j, IsSumOfAtMost S (s + s + s) ((2 ^ L : ℕ) • Z j) := by
  have ex (j) : ∃ Y, IsSumOfAtMost S s ((2 ^ (L - j) : ℕ) • T - (2 ^ L : ℕ) • Y) ∧ (j = 0 → Y = T) ∧ (j = L → Y = 0) := by
    by_cases h0 : j = 0
    · exact ⟨T, by simpa [h0] using IsSumOfAtMost.zero, fun _ => rfl, by omega⟩
    by_cases h0' : j = L
    · exact ⟨0, by simpa [h0'], by omega, fun _ => rfl⟩
    obtain ⟨Y, hY⟩ := h (2 ^ (L - j) : ℕ)
    exact ⟨Y, by rwa [natCast_zsmul] at hY, by omega, by omega⟩
  choose Y hY e0 eL using ex
  refine ⟨fun j => Y j - 2 • Y (j + 1), ?_, fun j => ?_⟩
  · simp only [smul_sub, smul_smul, ← pow_succ]
    rw [← sum_range fun j => (2 ^ j : ℕ) • Y j - (2 ^ (j + 1) : ℕ) • Y (j + 1), sum_range_sub' fun j => (2 ^ j : ℕ) • Y j]
    simp [e0 0 rfl, eL L rfl]
  · convert ((hY (j + 1)).add (hY (j + 1))).add ((hY j).map negAddMonoidHom hS) using 1
    rw [show L - j = L - (j + 1) + 1 by omega, negAddMonoidHom_apply]
    module

lemma GaussianFoundations.Seed.Trees.IsSumOfAtMost.exists_fin {M : Type} [AddCommMonoid M] {S : Set M} {s : ℕ} {T : M} (h : IsSumOfAtMost S s T) :
    ∃ c ≤ s, ∃ f : Fin c → M, (∀ i, f i ∈ S) ∧ ∑ i, f i = T := by
  obtain ⟨⟨l⟩, h1, h2, rfl⟩ := h
  exact ⟨l.length, h1, fun i => l[i.1], fun i => h2 _ (List.getElem_mem _), by simp⟩

theorem GaussianFoundations.Seed.treesClaim : TreesClaim := by
  refine fun H => ⟨40, by omega, fun Q => ?_⟩
  obtain ⟨K, hK⟩ := few_terms_smul_sub H Q
  refine ⟨K, fun B => ⟨K + 3 + B, ?_⟩⟩
  filter_upwards [hK (K + 3 + B), eventually_ge_atTop 1, eventually_poly_le (3 * (K + 3 + B)) 1] with n hn hn1 hn2 ℓ F hℓ hF
  obtain ⟨T, eT, h1, h2⟩ := hn ℓ F hℓ hF
  obtain ⟨Z, rfl, hZ⟩ := exists_digits_few (fun _ => neg_mem_terms) (by positivity) h1 h2
  choose c hc f hf ef using fun j => (hZ j).exists_fin
  choose neg error ν k N hN hν eN using hf
  let τ (i : Σ j, Fin (c j)) : Term :=
    ⟨i.1, ν i.1 i.2 - ((K + 3 + B) * n : ℕ), neg i.1 i.2, error i.1 i.2, k i.1 i.2, N i.1 i.2⟩
  have e := (Fintype.equivFin (Σ j, Fin (c j))).symm
  refine ⟨_, fun i => τ (e i), ?_, fun i => ?_, fun ys hy => ?_⟩
  · simp only [Fintype.card_sigma, Fintype.card_fin]
    refine (sum_le_card_nsmul _ _ _ fun j _ => hc j).trans
      (le_trans ?_ (Nat.pow_le_pow_right two_pos (show n + 3 * n ≤ _ by omega)))
    rw [card_fin, smul_eq_mul, pow_add]
    linarith [Nat.mul_le_mul_right (2 ^ (3 * n)) hn2, Nat.zero_le (2 ^ (3 * n))]
  · dsimp only
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective i
    simp only [e.apply_symm_apply]
    refine ⟨hN j i, j.2.le, by simp only [τ]; push_cast; omega, ?_⟩
    have := hν j i
    simp only [τ]
    split_ifs at this ⊢ <;> exact ⟨by omega, by push_cast; linarith [Int.ofNat_le.2 this.2]⟩
  have digit (j) : ∑ i, (τ ⟨j, i⟩).value ys = Z j ⟨ys, hy⟩ := by
    have := congrArg (Int.cast (R := ℝ)) (congrFun (ef j) ⟨ys, hy⟩)
    simp only [Finset.sum_apply, eN, Pi.smul_apply, nsmul_eq_mul] at this
    simp only [Term.value, τ, zpow_sub₀ (two_ne_zero' ℝ), zpow_natCast, ← mul_div_assoc, div_mul_eq_mul_div, ← sum_div]
    push_cast at this
    rw [this]; simp
  refine ⟨?_, fun j₀ => ⟨∑ j, if j.1 = j₀ then Z j ⟨ys, hy⟩ else 0, ?_⟩⟩
  · rw [e.sum_comp fun i => 2 ^ (τ i).j * (τ i).value ys, Fintype.sum_sigma, ← Int.cast_natCast, ← eT ⟨ys, hy⟩,
      Finset.sum_apply, Int.cast_sum]
    refine sum_congr rfl fun j _ => Eq.trans ?_ (mul_sum _ (fun i => (τ ⟨j, i⟩).value ys) (2 ^ j.1))
    simp [digit]
  · rw [sum_filter, e.sum_comp fun i => if (τ i).j = j₀ then (τ i).value ys else 0, Fintype.sum_sigma, Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    change ∑ i, (if j.1 = j₀ then (τ ⟨j, i⟩).value ys else 0) = _
    split_ifs <;> simp [digit]

end
end
end

-- PlanarCrossing/Surface/Main.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Surface

variable {W W' L E : Type}

lemma turns_map {φ : Port W → ZMod 2} {ψ : Port W' → ZMod 2} (g : Port W → Port W') (c : ZMod 2) {v a b}
    (H : ∀ d ∈ v, ψ (g d) = φ d + c ∧ ψ (mate (g d)) = φ (mate d) + c) (hv : Turns φ a v b) :
    Turns ψ (a + c) (v.map g) (b + c) := by
  induction v generalizing a with
  | nil => exact congrArg (· + c) hv
  | cons d v ih =>
    rw [List.forall_mem_cons] at H
    exact ⟨by rw [H.1.1, hv.1], H.1.2 ▸ ih H.2 hv.2⟩

lemma sum_paired {G : Net W} (hG : Paired G) (f : W → ZMod 2) : ((allPorts G).map fun d => f d.1).sum = 0 := by
  let g : Port W → ZMod 2 := fun d => if d.2 then f d.1 else 0
  have : (fun d : Port W => f d.1) = fun d => g d + (g ∘ mate) d := by
    ext ⟨e, s⟩; cases s <;> simp [g]
  rw [this, Multiset.sum_map_add, ← Multiset.map_map, hG, CharTwo.add_self_eq_zero]

lemma exists_colours {b : ℕ} {leg : ℕ → L} {G : Net (L ⊕ E)} (hG : IsDisc ((List.range b).map leg) G)
    (f : L ⊕ E → ZMod 2) (hf : ∀ v ∈ G, (v.map fun d => f d.1).sum = 0) :
    ∃ φ : Port (L ⊕ E) → ZMod 2, (∀ d ∈ allPorts G, f d.1 = φ d + φ (mate d)) ∧ (∀ v ∈ G, ∃ a, Turns φ a v a) ∧
      ∀ k < b, φ (.inl (leg k), true) = ∑ j ∈ range k, f (.inl (leg j)) ∧
        φ (.inl (leg k), false) = ∑ j ∈ range (k + 1), f (.inl (leg j)) := by
  set G' := outerVertex ((List.range b).map leg) ::ₘ G with hG'
  have hm {d} (hd : d ∈ allPorts G') (s) : (d.1, s) ∈ allPorts G' := by
    have : mate d ∈ allPorts G' := hG.paired ▸ Multiset.mem_map_of_mem _ hd
    obtain ⟨e, s'⟩ := d
    cases s <;> cases s' <;> assumption
  let f' (e) := if (e, true) ∈ allPorts G' then f e else 0
  have hf' {d} (hd : d ∈ allPorts G') : f' d.1 = f d.1 := ite_eq_left (hm hd _)
  obtain ⟨φ, h1, h2⟩ := hG.plane f' ⟨fun v hv => by
    rw [List.map_congr_left fun d hd => hf' (mem_allPorts.2 ⟨v, hv, hd⟩)]
    rcases Multiset.mem_cons.1 hv with rfl | hv
    · have := sum_paired hG.paired f
      rw [allPorts_cons, Multiset.map_add, Multiset.sum_add, allPorts, Multiset.map_bind, Multiset.sum_bind] at this
      simp only [Multiset.map_coe, Multiset.sum_coe] at this
      rwa [Multiset.sum_eq_zero (s := G.map _) (Multiset.forall_mem_map_iff.2 hf), add_zero] at this
    · exact hf v hv, fun d hd => ite_eq_right fun e => hd (hm (d := (d.1, true)) e d.2)⟩
  replace h1 (d hd) := (hf' hd).symm.trans (h1 d hd)
  have hleg (k) (hk : k < b) : φ (.inl (leg k), false) = φ (.inl (leg k), true) + f (.inl (leg k)) := by
    have := h1 (.inl (leg k), false) (by rw [hG']; simp [outerVertex]; exact .inl ⟨k, hk, rfl⟩)
    simp only [mate_mk, Bool.not_false] at this
    grind
  obtain ⟨c, hc⟩ := h2 _ (Multiset.mem_cons_self _ _)
  have key (n) (hn : n ≤ b) (a) (ha : Turns φ a (outerVertex ((List.range n).map leg)) c) :
      a + c = ∑ j ∈ range n, f (.inl (leg j)) ∧
        ∀ k < n, φ (.inl (leg k), true) + c = ∑ j ∈ range k, f (.inl (leg j)) := by
    induction n generalizing a with
    | zero => obtain rfl : a = c := ha; simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [show outerVertex ((List.range (n + 1)).map leg) = (.inl (leg n), false) :: outerVertex (E := E) ((List.range n).map leg) by
        simp [outerVertex, List.range_succ]] at ha
      obtain ⟨e, ih⟩ := ih (by omega) _ ha.2
      refine ⟨?_, Nat.forall_lt_succ_right.2 ⟨ih, e⟩⟩
      rw [← ha.1, hleg n hn, sum_range_succ, ← e]; exact add_right_comm ..
  refine ⟨fun d => φ d + c, fun d hd => ?_, fun v hv => ?_, fun k hk => ?_⟩
  · rw [h1 d (by simp [hG', hd]), add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  · obtain ⟨a, ha⟩ := h2 v (Multiset.mem_cons_of_mem hv)
    exact ⟨a + c, by simpa using turns_map (ψ := fun d => φ d + c) id c (by simp) ha⟩
  · have := (key b le_rfl c hc).2 k hk
    exact ⟨this, by rw [sum_range_succ, ← this]; simp only [hleg k hk]; exact add_right_comm ..⟩

variable {P : CountedTileSet} {h w M : ℕ} {x : ℕ → ℕ} {R : Multiset (P.Placed h w)}

theorem handles (hP : ∀ y, P.Good (legWords (numLegs h w) y) M) {y} (hy : (y, part R) ∈ P.fillings h w x) :
    Handles (2 ^ h * h) (R.map CountedTileSet.Placed.ports) := by
  let word (i : Fin (2 ^ h)) (k) := (gp (E := P.Edge) h w i (.inl (k, (nodeBits x y i k).toNat), true)).1
  let S (i k) : (_ → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ j ∈ range k, LinearMap.proj (word i j)
  have hS (i k f) : S i k f = ∑ j ∈ range k, f (word i j) := by simp [S]
  let Λ (q : Fin (2 ^ h) × Fin h) := S (neighbour q.1 q.2) (pos h w q.2 0) - S q.1 (pos h w q.2 (2 * w))
  refine ⟨LinearMap.pi fun n => Λ (finProdFinEquiv.symm n), fun f hf h0 => ?_⟩
  have hrib (i) {r} (hr : r < h) (p) (hp : p ≤ w) :
      S (neighbour i r) (pos h w r p) f = S i (pos h w r (2 * w - p)) f := by
    induction p with
    | zero =>
      have := congrFun h0 (finProdFinEquiv (i, ⟨r, hr⟩))
      rw [LinearMap.pi_apply, Equiv.symm_apply_apply] at this
      exact sub_eq_zero.1 this
    | succ p ih =>
      have e : word (neighbour i r) (pos h w r p) = word i (pos h w r (2 * w - 1 - p)) := by
        simp only [word, gp_same_node hp, gp_other_node hp, nodeBits_pos_eq_setting hr hp, nodeBits_other hr hp]
      specialize ih (by omega)
      rw [hS, hS] at ih ⊢
      rw [show pos h w r (p + 1) = pos h w r p + 1 from rfl, sum_range_succ, ih, e,
        show pos h w r (2 * w - p) = pos h w r (2 * w - 1 - p) + 1 by unfold pos; omega, sum_range_succ,
        CharTwo.add_cancel_right, show 2 * w - (p + 1) = 2 * w - 1 - p by omega]
  have side (i) (d : Port ((ℕ × ℕ) ⊕ P.Edge)) : (gp h w i (d.1, true)).1 = (gp h w i d).1 := by
    obtain ⟨_ | _, _⟩ := d <;> rfl
  have (i : Fin (2 ^ h)) := exists_colours (hP _ _ (hy i)).2 (fun e => f (gp h w i (e, true)).1) <| by
    simp only [part, Multiset.forall_mem_map_iff, Multiset.mem_filter, side]
    rintro t ⟨ht, rfl⟩
    have := hf.even _ (Multiset.mem_map_of_mem _ ht)
    rwa [CountedTileSet.Placed.ports, globalPorts_eq, List.map_map] at this
  choose φ h1 h2 h3 using this
  replace h3 (i k) (hk : k < numLegs h w) : φ i (.inl (k, (nodeBits x y i k).toNat), true) = S i k f ∧
      φ i (.inl (k, (nodeBits x y i k).toNat), false) = S i (k + 1) f := by rw [hS, hS]; exact h3 i k hk
  let ψ : Port ((ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × P.Edge)) → ZMod 2 := fun d =>
    d.1.elim (fun l => φ (Fin.ofNat _ l.1) (.inl l.2, d.2))
      (Sum.elim (fun l => φ (Fin.ofNat _ l.1) (.inl l.2, d.2)) fun l => φ (Fin.ofNat _ l.1) (.inr l.2, d.2))
  have hψ {t} (ht : t ∈ R) {d} (hd : d ∈ P.ports t.2.1) :
      ψ (gp h w t.1 d) = φ t.1 d ∧ ψ (mate (gp h w t.1 d)) = φ t.1 (mate d) := by
    rcases ok_of_mem_ports t hd with ⟨e, s⟩ | ⟨k, β, hk⟩ | ⟨r, p, β, hr, hp⟩ | ⟨r, p, β, hr, hp⟩
    · simp [ψ]
    · simp [ψ, gp_input_leg hk]
    · simp [ψ, gp_same_node hp]
    obtain ⟨-, hk, rfl⟩ := (leg_mem (hy t.1)).1 (mem_near.2 ⟨t, ht, rfl, hd⟩)
    have a := h3 t.1 _ hk
    have b := h3 (neighbour t.1 r) _ (pos_lt hr (by omega : p < 2 * w))
    rw [nodeBits_other hr hp] at a
    rw [nodeBits_pos_eq_setting hr hp] at b
    simp [ψ, gp_other_node hp, nodeBits_other hr hp, a, b]
    refine ⟨(hrib _ hr (p + 1) hp).trans ?_, (hrib _ hr p hp.le).trans ?_⟩ <;>
      exact congrArg (S t.1 · f) (by unfold pos; omega)
  refine ⟨ψ, fun d hd => ?_, Multiset.forall_mem_map_iff.2 fun t ht => ?_⟩
  · obtain ⟨_, hv, hd⟩ := mem_allPorts.1 hd
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hv
    rw [CountedTileSet.Placed.ports, globalPorts_eq] at hd
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    rw [(hψ ht hd').1, (hψ ht hd').2, ← side]
    exact h1 _ _ (mem_near.2 ⟨t, ht, rfl, hd'⟩)
  · obtain ⟨a, ha⟩ := h2 t.1 (P.ports t.2.1)
      (Multiset.mem_map_of_mem _ (Multiset.mem_map.2 ⟨t, Multiset.mem_filter.2 ⟨ht, rfl⟩, rfl⟩))
    exact ⟨_, turns_map (gp h w t.1) 0 (fun d hd => by simpa only [add_zero] using hψ ht hd) ha⟩

end Surface

open Surface in
theorem surfaceClaim : SurfaceClaim := by
  intro P h w M x hh hP hT
  refine ⟨value_eq hh hT, fun R hR => ?_⟩
  obtain ⟨y, hy⟩ := exists_setting hh hT hR
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun d => ?_, handles hP hy, fun R' _ hR' => ?_, fun V hV h0 => ?_⟩
  · by_cases hd : d ∈ whole R
    · obtain ⟨i, d, ok, rfl⟩ := mem_whole hd
      rw [count_gp R i ok]
      exact Multiset.nodup_iff_count_le_one.1 (hP _ _ (hy i)).2.nodup d
    · rw [Multiset.count_eq_zero_of_notMem hd]; omega
  ·
    have (n : ℕ) : R + n • R' ∈ P.surfaces h w x := by
      induction n with
      | zero => simpa using hR
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc]
        show Paired _
        rw [Multiset.map_add, ← Multiset.cons_add, Paired, allPorts_add, Multiset.map_add, ih, hR']
    obtain ⟨y, hy⟩ := exists_setting hh hT (this (2 ^ h * M + 1))
    have := sum_le_sum (s := univ) fun i _ => (hP _ _ (hy i)).1
    simp only [sum_card_part, Multiset.card_add, Multiset.card_nsmul, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at this
    by_contra e
    nlinarith [Nat.mul_le_mul_left (2 ^ h * M + 1) (Multiset.card_pos.2 e)]
  · rw [← sum_card_part]; exact hV x _ hy (by rwa [sum_tally])

end GaussianFoundations.Seed
end
end

-- PlanarCrossing/UniversalSystem/Description.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

open Surface

variable {h w : ℕ} {E : Type}

lemma exists_digits {q : ℕ} (hq : 0 < q) (n : ℕ) (c : ℕ → ℕ) : ∃ z < q ^ n, ∀ j < n, z / q ^ j % q = c j % q := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    obtain ⟨z, hz, H⟩ := ih fun j => c (j + 1)
    have a := Nat.mod_lt (c 0) hq
    refine ⟨c 0 % q + q * z, by rw [pow_succ']; nlinarith, Nat.forall_lt_succ_left.2 ⟨by simp, fun j hj => ?_⟩⟩
    rw [pow_succ', ← Nat.div_div_eq_div_mul, cons_div _ a, H j hj]

lemma exists_fields (hh : 25 ≤ h) (F : ℕ → ℕ → ℕ → ℕ) :
    ∃ x, ∀ i < 2 ^ h, ∀ c < 8, ∀ j < h, field h (input h x i) c j = F i c j % 2 ^ (3 * h) := by
  choose x hx H using fun i => exists_digits (Nat.two_pow_pos (3 * h)) (8 * h) fun n => F i (n % 8) (n / 8)
  refine ⟨x, fun i hi c hc j hj => ?_⟩
  have : i + 2 ^ h * x i < 2 ^ h ^ 3 := calc
    _ < 2 ^ h * (x i + 1) := by linarith
    _ ≤ 2 ^ h * (2 ^ (3 * h)) ^ (8 * h) := Nat.mul_le_mul_left _ (hx i)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (h * h) hh])
  rw [field, input, Nat.mod_eq_of_lt this, pow_add, ← Nat.div_div_eq_div_mul, cons_div _ hi, pow_mul 2 (3 * h),
    H _ _ (by omega)]
  congr 2 <;> omega

def enc (h : ℕ) (name : E → ℕ) : (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E) → ℕ
  | .inl (i, k, y) => i + 2 ^ h * (3 * (2 * k + y))
  | .inr (.inl (i, k, y)) => i + 2 ^ h * (3 * (2 * k + y) + 1)
  | .inr (.inr (i, e)) => i + 2 ^ h * (3 * name e + 2)

def Dom (h : ℕ) (used : Set E) : (ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E) → Prop
  | .inl (i, k, y) => i < 2 ^ h ∧ k < 2 ^ h ∧ y < 2
  | .inr (.inl (i, k, y)) => i < 2 ^ h ∧ k < 2 ^ h ∧ y < 2
  | .inr (.inr (i, e)) => i < 2 ^ h ∧ e ∈ used

lemma enc_injOn_dom {name : E → ℕ} {used} (hn : Set.InjOn name used) : Set.InjOn (enc h name) {z | Dom h used z} := by
  have k {i j a b : ℕ} (hi : i < 2 ^ h) (hj : j < 2 ^ h) (e : i + 2 ^ h * a = j + 2 ^ h * b) : i = j ∧ a = b :=
    ⟨by rw [← cons_mod a hi, e, cons_mod _ hj], by rw [← cons_div a hi, e, cons_div _ hj]⟩
  rintro (⟨i, p, y⟩ | ⟨i, p, y⟩ | ⟨i, a⟩) ⟨hi, ha⟩ (⟨j, q, z⟩ | ⟨j, q, z⟩ | ⟨j, b⟩) ⟨hj, hb⟩ e <;>
    obtain ⟨rfl, e'⟩ := k hi hj e <;> simp <;> first | omega | exact hn ha hb (by omega)

lemma encoding_lt_two_pow (hh : 25 ≤ h) {name : E → ℕ} {used z} (hn : ∀ e, name e ≤ 3 * 2 ^ h) (hz : Dom h used z) :
    enc h name z < 2 ^ (3 * h) := by
  have : 2 ^ 4 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
  have k {i a : ℕ} (hi : i < 2 ^ h) (ha : a < 2 ^ 4 * 2 ^ h) : i + 2 ^ h * a < 2 ^ (3 * h) := calc
    _ < 2 ^ h * (a + 1) := by linarith
    _ ≤ 2 ^ h * (2 ^ h * 2 ^ h) := Nat.mul_le_mul_left _ (ha.trans_le (Nat.mul_le_mul_right _ this))
    _ = _ := by ring
  rcases z with ⟨i, p, y⟩ | ⟨i, p, y⟩ | ⟨i, a⟩ <;> obtain ⟨hi, hz⟩ := hz <;> refine k hi ?_
  exacts [by omega, by omega, by have := hn a; omega]

lemma shift_enc_gp (name : E → ℕ) {i} (hi : i < 2 ^ h) (d) :
    (shift h i (enc h name (gp h w 0 d).1), (gp h w 0 d).2) = Prod.map (enc h name) id (gp h w i d) := by
  have k (z) : shift h i (2 ^ h * z) = i + 2 ^ h * z := by simp [shift, Nat.mod_eq_of_lt hi]
  have k' (a z) : shift h i (a % 2 ^ h + 2 ^ h * z) = (i + a) % 2 ^ h + 2 ^ h * z := by
    rw [shift, cons_div _ (Nat.mod_lt _ (Nat.two_pow_pos h))]; simp [← add_assoc]
  obtain ⟨⟨p, y⟩ | e, s⟩ := d
  · simp only [gp, globalPorts, List.map_cons, List.head_cons]
    split_ifs <;> simp [enc, k, k']
  · simp [enc, k]

def used (P : CountedTileSet) : Set P.Edge := {e | ∃ t s, (.inr e, s) ∈ P.ports t}

variable {P : CountedTileSet}

lemma exists_name {b r} (hP : P.Fits b r h) : ∃ name : P.Edge → ℕ, Set.InjOn name (used P) ∧ ∀ e, name e ≤ 3 * 2 ^ h := by
  let s := univ.biUnion fun t => ((P.ports t).map Prod.fst).toFinset
  have hs : #s ≤ Fintype.card P.Tile * 3 :=
    card_biUnion_le_card_mul _ _ _ fun t _ => (List.toFinset_card_le _).trans (by simpa using hP.deg t)
  have hm {e} (he : e ∈ used P) : .inr e ∈ s := by
    obtain ⟨t, _, he⟩ := he
    exact mem_biUnion.2 ⟨t, mem_univ _, List.mem_toFinset.2 (List.mem_map_of_mem he)⟩
  refine ⟨fun e => if he : .inr e ∈ s then s.equivFin ⟨_, he⟩ else 0, fun a ha b hb e => ?_, fun e => ?_⟩
  · simpa [hm ha, hm hb, Fin.val_inj] using e
  · have := hP.card
    dsimp only; split_ifs <;> omega

lemma dom_gp (hb : numLegs h w ≤ 2 ^ h) (t : P.Placed h w) (i : Fin (2 ^ h)) {d} (hd : d ∈ P.ports t.2.1) :
    Dom h (used P) (gp h w i d).1 := by
  rcases ok_of_mem_ports t hd with ⟨e, s⟩ | ⟨k, y, hk⟩ | ⟨r, p, y, hr, hp⟩ | ⟨r, p, y, hr, hp⟩
  · exact ⟨i.2, _, _, hd⟩
  · rw [gp_input_leg hk]; exact ⟨i.2, (lt_numLegs hk).trans_le hb, (t.2.2 _ _ _ hd).2⟩
  · rw [gp_same_node hp]; exact ⟨i.2, (pos_lt hr (by omega)).trans_le hb, (t.2.2 _ _ _ hd).2⟩
  · rw [gp_other_node hp]; exact ⟨Fin.is_lt _, (pos_lt hr (by omega)).trans_le hb, (t.2.2 _ _ _ hd).2⟩

lemma exists_table {T : Type} (hh : 25 ≤ h) (idx : T ↪ Fin (2 ^ h)) (ports : T → List (Port ℕ)) (count : T → Counter)
    (start : Counter) (hp : ∀ t, (ports t).length ≤ 3 ∧ ∀ d ∈ ports t, d.1 < 2 ^ (3 * h))
    (hc : ∀ t j, |count t j| ≤ 2 ^ h ∧ (h ≤ j → count t j = 0))
    (hs : ∀ j, |start j| ≤ 2 ^ h ∧ (h ≤ j → start j = 0)) :
    ∃ x, (∀ i < 2 ^ h, counters h (input h x i) 5 = start ∧ (field h (input h x i) 0 0 = 1 ↔ ∃ t, (idx t).1 = i)) ∧
      ∀ t, counters h (input h x (idx t)) 3 = count t ∧
        ∀ i < 2 ^ h, tilePorts h (input h x (idx t)) i = (ports t).map fun d => (shift h i d.1, d.2) := by
  have inj : Function.Injective fun t => (idx t).1 := Fin.val_injective.comp idx.injective
  obtain ⟨v, hv⟩ : ∃ v : ℕ → List (Port ℕ), ∀ t, v (idx t) = ports t := ⟨_, inj.extend_apply ports default⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ → Counter, ∀ t, n (idx t) = count t := ⟨_, inj.extend_apply count 0⟩
  obtain ⟨x, H⟩ := exists_fields hh fun i c j =>
    [if j = 0 then if ∃ t, (idx t).1 = i then 1 else 0 else (v i).length, ((v i).getD j default).1,
      ((v i).getD j default).2.toNat, (n i j).toNat, (-n i j).toNat, (start j).toNat, (-start j).toNat].getD c 0
  have big := room (h := h) (by omega)
  have four : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
  have cnt {u c} {a : Counter} (ha : ∀ j, |a j| ≤ 2 ^ h ∧ (h ≤ j → a j = 0))
      (h1 : ∀ j < h, field h u c j = (a j).toNat % 2 ^ (3 * h))
      (h2 : ∀ j < h, field h u (c + 1) j = (-a j).toNat % 2 ^ (3 * h)) : counters h u c = a := by
    ext j
    have : |a j| ≤ (2 ^ h : ℕ) := by exact_mod_cast (ha j).1
    rw [abs_le] at this
    rw [counters]; split_ifs with hj
    · rw [h1 j hj, h2 j hj, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] <;> generalize 2 ^ h = J at this big <;> omega
    · exact ((ha j).2 (by omega)).symm
  refine ⟨x, fun i hi => ⟨cnt hs (H i hi 5 (by omega)) (H i hi 6 (by omega)), ?_⟩, fun t => ?_⟩
  · rw [H i hi 0 (by omega) 0 (by omega), List.getD_cons_zero, ite_eq_left rfl]
    split_ifs with e <;> rw [Nat.mod_eq_of_lt (by omega)] <;> simp [e]
  replace H := H _ (idx t).2
  rw [hv, hn] at H
  refine ⟨cnt (hc t) (H 3 (by omega)) (H 4 (by omega)), fun i hi => ?_⟩
  have h3 := (hp t).1
  have : tileDeg h (input h x (idx t)) i = (ports t).length := by
    rw [tileDeg, ite_eq_left hi, H 0 (by omega) 1 (by omega), List.getD_cons_zero, ite_eq_right one_ne_zero,
      Nat.mod_eq_of_lt] <;> omega
  refine List.ext_getElem (by simp [tilePorts, this]) fun j _ hj => ?_
  replace hj : j < (ports t).length := by simpa using hj
  have a := Nat.mod_eq_of_lt ((hp t).2 _ (List.getElem_mem hj))
  have b (s : Bool) : s.toNat % 2 ^ (3 * h) = s.toNat := Nat.mod_eq_of_lt (s.toNat_lt.trans (by omega))
  simp [tilePorts, H 1 (by omega) j (by omega), H 2 (by omega) j (by omega), hj, a, b]

lemma exists_uses (hh : 25 ≤ h) (hb : numLegs h w ≤ 2 ^ h) (hP : P.Fits (numLegs h w) h h) {name : P.Edge → ℕ}
    (hn : ∀ e, name e ≤ 3 * 2 ^ h) : ∃ (x : _) (U : Uses h x (P.Placed h w)),
    (∀ i ∈ range (2 ^ h), counters h (input h x i) 5 = P.start) ∧ ∀ t, counters h (U.e t).1 3 = P.count t.2.1 ∧
      tilePorts h (U.e t).1 (U.e t).2 = t.ports.map (Prod.map (enc h name) id) := by
  obtain ⟨idx⟩ : Nonempty ({t : P.Tile // ∀ k y s, (.inl (k, y), s) ∈ P.ports t → k < numLegs h w ∧ y < 2} ↪
      Fin (2 ^ h)) :=
    Function.Embedding.nonempty_of_card_le ((Fintype.card_subtype_le _).trans (by simpa using hP.card))
  obtain ⟨x, h1, h2⟩ := exists_table hh idx
    (fun t => (P.ports t.1).map fun d => (enc h name (gp h w 0 d).1, (gp h w 0 d).2)) (fun t => P.count t.1) P.start
    (fun t => ⟨by simpa using hP.deg t.1, List.forall_mem_map.2 fun d hd =>
      encoding_lt_two_pow hh hn (dom_gp hb (0, t) ⟨0, Nat.two_pow_pos h⟩ hd)⟩)
    (fun t j => ⟨hP.count_le _ _, hP.count_zero _ _⟩) fun j => ⟨hP.start_le _, hP.start_zero _⟩
  refine ⟨x, ⟨by omega, ⟨fun t => (input h x (idx t.2), t.1), fun s t e => ?_⟩, fun ⟨u, i⟩ => ⟨?_, ?_⟩⟩,
    fun i hi => (h1 i (mem_range.1 hi)).1, fun t => ⟨(h2 t.2).1, ((h2 t.2).2 _ t.1.2).trans ?_⟩⟩
  · obtain ⟨e, e'⟩ := Prod.mk.inj e
    refine Prod.ext (Fin.ext e') (idx.injective (Fin.ext ?_))
    rw [← input_mod (x := x) (idx s.2).2, e, input_mod (idx t.2).2]
  · rintro ⟨t, ⟨⟩⟩
    exact ⟨mem_image_of_mem _ (mem_range.2 (idx t.2).2), t.1.2, (h1 _ (idx t.2).2).2.2 ⟨_, rfl⟩⟩
  · rintro ⟨hu, hi, e⟩
    obtain ⟨j, hj, (rfl : _ = u)⟩ := mem_image.1 hu
    obtain ⟨t, rfl⟩ := (h1 j (mem_range.1 hj)).2.1 e
    exact ⟨(⟨i, hi⟩, t), rfl⟩
  · rw [CountedTileSet.Placed.ports, globalPorts_eq, List.map_map, List.map_map]
    exact List.map_congr_left fun d _ => shift_enc_gp name t.1.2 d

lemma sum_flux_nodePorts_input (name : E → ℕ) (x f) : ∑ i ∈ range (2 ^ h), flux f (nodePorts h (input h x i)) =
    flux (fun z => f (enc h name z)) (outerVertex (inputLegs h x)) := by
  have k (n) (g : ℕ → ℤ) : ((List.range n).map g).sum = ∑ i ∈ range n, g i := rfl
  simp only [flux, outerVertex, List.map_reverse, List.sum_reverse, inputLegs, List.flatMap, List.map_flatten,
    List.sum_flatten, List.map_map, nodePorts, k, Function.comp_apply]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  rw [inputWord, input_mod (mem_range.1 hi), Nat.toNat_testBit]; rfl

theorem exists_input {V} (hh : 25 ≤ h) (hb : numLegs h w ≤ 2 ^ h) (hP : P.Fits (numLegs h w) h h) (hV : P.Size h w V) :
    ∃ x, (∀ R ∈ (system h).runs h x, #R ≤ 2 ^ h * (V + 1)) ∧ (system h).value h x = P.value h w x := by
  obtain ⟨name, inj, hn⟩ := exists_name hP
  obtain ⟨x, U, h1, h2⟩ := exists_uses hh hb hP hn
  obtain ⟨val, surf⟩ := surfaceClaim P h w _ x (by omega) hP.good hP.tight
  have tally (X) : (system h).systemCounterSum h x (U.run X) = P.frameTotalCount X.val := by
    rw [U.tally_run, sum_congr rfl h1, sum_const, card_range, sum_congr rfl fun t _ => (h2 t).1]; rfl
  have fit (X) : U.Fit X ↔ X.val ∈ P.surfaces h w x := by
    have : U.Fit X ↔ ∀ f : ℕ → ℤ,
        ((outerVertex (inputLegs h x) ::ₘ X.val.map CountedTileSet.Placed.ports).map (flux fun z => f (enc h name z))).sum = 0 := by
      simp only [Uses.Fit, sum_flux_nodePorts_input name, (h2 _).2, flux_map_eq_flux_comp, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_map, sum_map_val, Function.comp_apply]
    refine this.trans (.trans ⟨fun H f => ?_, fun H f => H _⟩ paired_iff_sum_flux_eq_zero.symm)
    rw [← H fun n => f (Function.invFunOn (enc h name) {z | Dom h (used P) z} n)]
    refine congrArg _ (Multiset.map_congr rfl fun v hv => congrArg List.sum (List.map_congr_left fun d hd => ?_))
    suffices Dom h (used P) d.1 by simp only [(enc_injOn_dom (h := h) inj).leftInvOn_invFunOn this]
    rcases Multiset.mem_cons.1 hv with rfl | hv
    · obtain ⟨⟨i, k, y⟩, hl, rfl⟩ := List.mem_map.1 hd
      obtain ⟨hi, hk, rfl⟩ := mem_inputLegs.1 (List.mem_reverse.1 hl)
      exact ⟨hi, (lt_numLegs hk).trans_le hb, Bool.toNat_lt _⟩
    · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hv
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
      exact dom_gp hb t t.1 hd'
  refine ⟨x, fun R hR => ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := U.exists_run hR
    rw [U.run_mem, tally, fit] at hR
    exact (U.card_run X).trans (Nat.add_le_add_right ((surf _ hR.2).2.2.2 V hV hR.1) _)
  · rw [U.value_eq, val]
    refine finsum_mem_eq_of_bijOn Finset.val ⟨fun X => (fit X).1, val_injective.injOn, fun R hR => ?_⟩
      fun X _ => by rw [tally]
    refine ⟨⟨R, Multiset.nodup_iff_ne_cons_cons.2 ?_⟩, (fit _).2 hR, rfl⟩
    rintro t R rfl
    obtain ⟨nd, -, closed, -⟩ := surf _ hR
    rcases e : t.ports with _ | ⟨d, v⟩
    · simpa using closed {t} (by simp) (by simp [Paired, allPorts, e])
    · rw [Multiset.map_cons, Multiset.map_cons, allPorts_cons, allPorts_cons, e, Multiset.nodup_add] at nd
      exact Multiset.disjoint_left.1 nd.2.2 (Multiset.mem_coe.2 List.mem_cons_self) (by simp)

end GaussianFoundations.Seed.Universal
end
end

-- PlanarCrossing/UniversalSystem/Main.lean
section
open Filter Finset

namespace GaussianFoundations.Seed.Universal

open Circ

structure Par where
  (h n : ℕ)
  hn : 2 ≤ n

variable {h : ℕ}

lemma field_lt (u c j) : field h u c j < 2 ^ (3 * h) := Nat.mod_lt _ (by positivity)

lemma cons_lt {a b m n : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ n) : a + 2 ^ m * b < 2 ^ (m + n) := by
  rw [pow_add]; nlinarith

lemma word_lt (hh : 25 ≤ h) {z : ℕ} (hz : z < 2 ^ (3 * h + h ^ 3)) : 2 * z + 1 < 2 ^ h ^ 4 := by
  have : 2 ^ (3 * h + h ^ 3 + 1) ≤ 2 ^ h ^ 4 := Nat.pow_le_pow_right two_pos <| by
    linarith [Nat.mul_le_mul_left (h ^ 3) hh, Nat.le_self_pow three_ne_zero h]
  rw [pow_succ 2] at this; omega

lemma link_lt (hh : 25 ≤ h) {u n} (hu : u < 2 ^ h ^ 3) (hn : n ≤ 2 ^ h + 1) : link h u n < 2 ^ h ^ 4 :=
  Nat.lt_of_succ_lt (word_lt hh (cons_lt (hn.trans_lt (room (by omega))) hu))

theorem system_fits : ∀ᶠ K in atTop, ∀ h n V, 25 ≤ h → 2 ≤ n → h ^ 4 ≤ V → (system h).Fits h n K V := by
  let F (S : GaloisData) : Fin 12 → ℕ → ℕ → ℕ → ℕ :=
    ![fun a _ _ => (S.valid a).toNat, fun a _ _ => S.key a,
      fun a _ _ => S.item.deg a, fun a j _ => S.item.word a j, fun a j _ => (S.item.side a j).toNat,
      fun a j _ => S.item.plus a j, fun a j _ => S.item.minus a j,
      fun a _ _ => S.node.deg a, fun a j _ => S.node.word a j, fun a j _ => (S.node.side a j).toNat,
      fun a j _ => S.node.plus a j, fun a j _ => S.node.minus a j]
  have : ∀ i, ∀ (Ω : Type) [Ctx Ω] (P : Ω → Par) (a b c : Ω → ℕ), IsPar Par.h Par.n P → Easy a → Easy b → Easy c →
      Easy fun ω => F (system (P ω).h) i (a ω) (b ω) (c ω) := by
    simp only [F, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
    and_intros <;> intro Ω _ P a b c hP ha hb hc <;>
      dsimp +instances only [system, field, nodeOf, prevOf, rowOf, link, shift, tileDeg, inputWord] <;> (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
  filter_upwards [eventually_ge_atTop 4,
    eventually_all.2 fun i => eventually_fast Par.h Par.n Par.hn (fun p => F (system p.h) i) (this i)]
    with K hK H h n V hh hn hV
  let p : Par := ⟨h, n, hn⟩
  have h4 : 25 * h ^ 3 ≤ h ^ 4 := by linarith [Nat.mul_le_mul_left (h ^ 3) hh]
  have h3 := Nat.le_self_pow three_ne_zero h
  have up {z a b : ℕ} (hz : z < 2 ^ a) (e : a ≤ b) : z < 2 ^ b := hz.trans_le (Nat.pow_le_pow_right two_pos e)
  have fl (u c j) : field h u c j < 2 ^ h ^ 2 := up (field_lt ..) (by linarith [Nat.mul_le_mul_left h hh])
  refine ⟨H 0 p, H 1 p, ⟨H 2 p, H 3 p, H 4 p, H 5 p, H 6 p, fun a _ => ?_, fun a ha j _ => ?_, fun a _ j _ => ?_⟩,
    ⟨H 7 p, H 8 p, H 9 p, H 10 p, H 11 p, fun _ _ => ?_, fun u hu j hj => ?_, fun _ _ _ _ => ⟨fl .., fl ..⟩⟩, fun a ha => ?_⟩ <;>
    dsimp only [system]
  · unfold tileDeg; split_ifs <;> omega
  · rw [valid_iff] at ha
    split_ifs
    iterate 2 exact link_lt hh ha.1 (by omega)
    exact word_lt hh (up (cons_lt (Nat.mod_lt _ (by positivity)) ((Nat.div_le_self ..).trans_lt (field_lt ..))) (by omega))
  · split_ifs <;> simp [fl]
  · omega
  · split_ifs
    iterate 2 exact link_lt hh hu (by simp)
    replace hj : j < h ^ 3 + 2 := hj
    refine word_lt hh (up (cons_lt (n := h ^ 3 + 3) (Nat.mod_lt _ (by positivity)) ?_) (by omega))
    have := (h ^ 3).lt_two_pow_self
    rw [pow_add]; omega
  · have : item h (rowOf h a) (prevOf h a) (nodeOf h a) < 2 ^ h ^ 4 :=
      up (cons_lt (Nat.mod_lt _ (by positivity)) (cons_lt (Nat.mod_lt _ (by positivity)) (valid_iff.1 ha).1)) (by omega)
    rw [item_rowOf_prevOf_nodeOf] at this
    exact ⟨up this (Nat.pow_le_pow_right (by omega) hK), this⟩

end Universal

open Universal in
theorem universalClaim : UniversalClaim := by
  obtain ⟨K, hK⟩ := system_fits.exists
  refine ⟨4, fun B => ⟨K, ?_⟩⟩
  have poly : ∀ᶠ h : ℕ in atTop, h ^ (B + 4) ≤ 2 ^ h := by
    filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (B + 4) one_lt_two).bound one_pos] with h e
    simp at e; exact_mod_cast e
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < 16)).eventually (poly.and (eventually_ge_atTop 25)),
    eventually_ge_atTop 1] with t ⟨poly, hh⟩ ht h w e hw
  rw [← e] at poly hh; clear e
  have hB : 1 ≤ h ^ B := Nat.one_le_pow _ _ (by omega)
  have mono {a b : ℕ} (e : a < b) : 25 * h ^ a ≤ h ^ b :=
    (Nat.mul_le_mul_right _ hh).trans (pow_succ' h a ▸ Nat.pow_le_pow_right (by omega) e)
  refine ⟨system h, hK h _ _ hh (Nat.pow_le_pow_right two_pos ht) (Nat.pow_le_pow_right (by omega) (by omega)),
    fun P hP hV => ?_⟩
  obtain ⟨x, hx, e⟩ := exists_input hh (by
    unfold numLegs
    linarith [@mono 3 (B + 4) (by omega), @mono (B + 1) (B + 4) (by omega), Nat.mul_le_mul_left h hw, pow_succ h B,
      Nat.zero_le (2 ^ h)]) hP hV
  refine ⟨x, fun R hR => ⟨Set.injOn_id _, ?_⟩, e⟩
  calc _ ≤ #R • 6 := sum_le_card_nsmul _ _ _ fun a _ => by dsimp only [system, tileDeg]; split_ifs <;> omega
    _ ≤ 2 ^ h * (h ^ B + 1) * 6 := Nat.mul_le_mul_right _ (hx R hR)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by have := @mono B (B + 4) (by omega); omega)

end GaussianFoundations.Seed
end

-- CurveSquare/ThinBoxes/LetterSubstitution.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Thin
open Lin.Sub Sheaf Places Graphs MeasureTheory Set
open scoped ENNReal

def expNegMul (θ : ℝ) (e : ℝ≥0∞) : ℝ := if e = ∞ then 0 else Real.exp (-(θ * e.toReal))

variable {θ ε C K a r : ℝ}

theorem zero_le_damp (θ e) : 0 ≤ expNegMul θ e := by unfold expNegMul; positivity

theorem damp_le_one_of_pos (h : 0 < θ) (e) : expNegMul θ e ≤ 1 := by
  unfold expNegMul; split
  exacts [zero_le_one, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))]

theorem integrable_damp_of_pos (h : 0 < θ) (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] : Integrable (expNegMul θ) ν :=
  .of_mem_Icc 0 1 (Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)).aemeasurable
    (.of_forall fun e => ⟨zero_le_damp θ e, damp_le_one_of_pos h e⟩)

theorem integral_damp_le_add_div (h : 0 < θ) {ν : Measure ℝ≥0∞} [IsFiniteMeasure ν] (l : ∀ b ≥ 0, ν.real (Iic (.ofReal b)) ≤ r + C * b) :
    ∫ e, expNegMul θ e ∂ν ≤ r + C / θ := by
  have i := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).const_mul (C / θ)
  rw [(integrable_damp_of_pos h ν).integral_eq_integral_Ioc_meas_le (.of_forall (zero_le_damp θ)) (.of_forall (damp_le_one_of_pos h))]
  refine (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg) ((intervalIntegrable_const (c := r)).sub i).1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u m => ?_)).trans_eq ?_
  · have p : 0 ≤ -Real.log u / θ := div_nonneg (neg_nonneg.2 (Real.log_nonpos m.1.le m.2)) h.le
    refine le_trans ?_ ((l _ p).trans_eq (by ring))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro e d
    change u ≤ expNegMul θ e at d
    unfold expNegMul at d; split_ifs at d with n
    · exact absurd m.1 d.not_gt
    · rw [mem_Iic, ENNReal.le_ofReal_iff_toReal_le n p, le_div_iff₀ h]; linarith [(Real.log_le_iff_le_exp m.1).2 d]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub intervalIntegrable_const i]; simp

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {F F' G G' : L.Sheaf ι} {I : L.Sheaf Unit} {B Y : L.Sub Unit}
  {v : L.Place} {S : Set Site}

def rise (F G : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := lenTo (F ⊔ G) v a - lenTo G v a

theorem rise_of_le (h : F ≤ G) : rise F G v a = 0 := by simp [rise, h]

theorem rise_sup (F F' G : L.Sheaf ι) (v a) : rise (F ⊔ F') G v a = rise F (F' ⊔ G) v a + rise F' G v a := by simp [rise, sup_assoc]

theorem rise_mono (h : F ≤ F') (h' : G' ≤ G) : rise F G v a ≤ rise F' G' v a := by
  have := lenTo_sup_sub_le h' F' v a
  rw [sup_comm G, sup_comm G'] at this
  unfold rise; linarith [lenTo_mono (sup_le_sup_right h G) v (le_refl a)]

theorem integrable_lower (F : L.Sheaf ι) (v a) (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] :
    Integrable (fun e => lenTo F v (ENNReal.ofReal a - e).toReal) ν :=
  .of_mem_Icc 0 _ (by (have mathRule0 := @Measurable.lenTo; fun_prop)) (.of_forall fun _ =>
    ⟨lenTo_nonneg .., monotone_lenTo F v (ENNReal.toReal_mono ENNReal.ofReal_ne_top tsub_le_self)⟩)

theorem lenTo_smul (h : Sheaf.Apart I F) (p : 0 ≤ a) : lenTo (I • F) v a = ∫ e, lenTo F v (ENNReal.ofReal a - e).toReal ∂law I v := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (by simp) (integral_nonneg fun _ => by simp), ofReal_lenTo _ _ p, law_smul h,
    Measure.lintegral_conv (by fun_prop), ofReal_integral_eq_lintegral_ofReal (integrable_lower ..) (.of_forall fun _ => by simp)]
  refine lintegral_congr fun e => ?_
  rw [ofReal_lenTo _ _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simp)]
  simp only [tsub_add_eq_tsub_tsub]

theorem rise_sheaf_smul (o : On S Y) (b : Bdl Y) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G) (v a) : rise (sheaf Y • F) G v a = rk Y * rise F G v a := by
  have A {F : L.Sheaf ι} (h : Lies Sᶜ F) := Lies.apart_compl (lies_sheaf o) h
  have s := (Lies _).sup hF hG
  have e : sheaf Y • F ⊔ G = G ⊔ (F ⊔ G) ⊓ (sheaf Y).pow ι := by
    rw [← sheaf_smul (A s), (A hF).smul_sup (A hG)]; have := smul_le_self (sheaf Y) G; order
  simp only [rise, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), ← integral_const_mul]
  congr 1; ext x
  rw [e, tail_sup_inf (lies_sheaf o) hG s le_sup_right, tail_sheaf, sheafCorank_unit, sat_sheaf b]; ring

def Within (v : L.Place) (θ K : ℝ) (F G : L.Sheaf ι) : Prop := ∀ a ≥ 0, rise F G v a ≤ K * (a * Real.exp (θ * a))

def cost (v : L.Place) (θ : ℝ) (B Y : L.Sub Unit) : ℝ := ∫ e, expNegMul θ e ∂law (sheaf B ⊔ sheaf Y) v - rk Y

theorem law_Iic (b : Bdl B) (b' : Bdl Y) (a) : (law (sheaf B ⊔ sheaf Y) v).real (Iic (.ofReal a)) = rk Y + excessAtDepth B Y v a := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, excAt_eq b b', law_real_univ, tail]; ring

theorem cost_weightedExcess_le (b : Bdl B) (b' : Bdl Y) (h : 0 < θ) (l : ∀ a ≥ 0, excessAtDepth B Y v a ≤ ε + C * a) : cost v θ B Y ≤ ε + C / θ := by
  have := integral_damp_le_add_div (r := rk Y + ε) (C := C) h fun a p => (law_Iic (v := v) b b' a).trans_le (by linarith [l a p])
  unfold cost; linarith

theorem Within.letter (w : Within v θ K F G) (hθ : 0 < θ) (hK : 0 ≤ K) (o : On S B) (o' : On S Y) (b : Bdl B) (b' : Bdl Y) (hF : Lies Sᶜ F)
    (hG : Lies Sᶜ G) : Within v θ (cost v θ B Y * K) (sheaf B • F) (sheaf Y • F ⊔ G) := by
  intro a p
  have e := rise_sup (sheaf B • F) (sheaf Y • F) G v a
  rw [rise_sheaf_smul o' b' hF hG, ← (Lies.apart_compl (lies_sheaf o) hF).sup_smul (Lies.apart_compl (lies_sheaf o') hF)] at e
  have A {F : L.Sheaf ι} (h : Lies Sᶜ F) := Lies.apart_compl ((Lies _).sup (lies_sheaf o) (lies_sheaf o')) h
  have atom := law_Iic (v := v) b b' 0
  unfold cost
  generalize sheaf B ⊔ sheaf Y = I at *
  let f (e : ℝ≥0∞) := rise F G v (ENNReal.ofReal a - e).toReal
  have i : Integrable f (law I v) := (integrable_lower ..).sub (integrable_lower ..)
  have j := (integrable_damp_of_pos hθ (law I v)).const_mul (K * (a * Real.exp (θ * a)))
  have conv : rise (I • F) G v a ≤ ∫ e, f e ∂law I v := (rise_mono le_rfl (smul_le_self I G)).trans_eq <| by
    rw [rise, ← (A hF).smul_sup (A hG), lenTo_smul (A hG) p, lenTo_smul (A ((Lies _).sup hF hG)) p]
    exact (integral_sub (integrable_lower ..) (integrable_lower ..)).symm
  have le e : 0 ≤ K * (a * Real.exp (θ * a)) * expNegMul θ e - f e := by
    refine sub_nonneg.2 ((w _ ENNReal.toReal_nonneg).trans ?_)
    obtain l | l := le_total (ENNReal.ofReal a) e
    · have := zero_le_damp θ e
      simp only [tsub_eq_zero_of_le l, ENNReal.toReal_zero, zero_mul, mul_zero]; positivity
    rw [expNegMul, if_neg (ne_top_of_le_ne_top (by simp) l), ENNReal.toReal_sub_of_le l (by simp), ENNReal.toReal_ofReal p, mul_assoc, mul_assoc,
      ← Real.exp_add]
    gcongr <;> linarith [e.toReal_nonneg]
  have := mul_meas_ge_le_integral_of_nonneg (.of_forall le) (j.sub i) (K * (a * Real.exp (θ * a)) * expNegMul θ 0 - f 0)
  replace := (mul_le_mul_of_nonneg_left (((le_add_of_nonneg_right (excAt_nonneg ..)).trans atom.ge).trans
    (measureReal_mono fun e m => by obtain rfl : e = 0 := (by simpa using m); exact le_refl (α := ℝ) _)) (le 0)).trans this
  rw [integral_sub j i, integral_const_mul, show expNegMul θ 0 = 1 by simp [expNegMul], show f 0 = rise F G v a by simp [f, p]] at this
  linarith

end GaussianFoundations.Rules.Thin
end
end

