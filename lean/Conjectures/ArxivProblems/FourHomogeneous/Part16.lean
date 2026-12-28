import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part11
import Conjectures.ArxivProblems.FourHomogeneous.Part13

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- BoardTwin -/
section
namespace Chroma.Board

/-- The edges in order are ac, ad, af, be, an additional be, bf, cd, cf, de.
The ports at each vertex are listed in edge order. -/
def twin : Board := packed 6 698602414941315343364962183074647636904198 0
def twinIndex : ℕ := 2161170366643932770832
def twinBad : List ℕ := [69892,70404]

theorem twin_index : twin.IndexOK twinIndex 9 := by unfold IndexOK; decide +kernel

-- Verified rows
theorem split_twin : ∀ x ∈ twinBad, (twin.withCode twinIndex x).SplitAll := by
  exact splitTable_sound
    [(69892,[(2,4538956530504722),(8,4538887776400402),(14,4682382667334662),(22,4538887809987644)]),
     (70404,[(2,4538956530504722),(8,4538887776400402),(9,13689285230054436),(14,4682382667334662),
      (22,4538887809987644)])]
    (by decide +kernel)

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem soft_twin (h : Among R twin twinIndex twinBad)
    (hl : G.Linked 2) (hs : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : G.SoftAll :=
  h.softAll hl hs hj split_twin

end Chroma.Board
end

/- BoardSoftTable -/
section
namespace Chroma.Board

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem soft_four (h : Among R tetra tetraIndex fourShort)
    (hl : G.Linked 2) (hs : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : G.SoftAll :=
  h.softAll hl hs hj split_four

theorem soft_rung (h : Among R prism prismIndex rung)
    (hl : G.Linked 2) (hs : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : G.SoftAll :=
  h.softAll hl hs hj split_rung

theorem soft_two (h : Among R tetra tetraIndex twoShort)
    (hl : G.Linked 2) (hs : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : G.SoftAll :=
  h.softAll hl hs hj split_two

end Chroma.Board
end

/- MarkClass -/
section
namespace Chroma.Frame
open Finset Board
variable {V : Type} [DecidableEq V]

def OddRing (G : Frame V) : Prop := ∃ l, G.Circle l ∧ l.toFinset = G.verts ∧ Odd l.length

def Special {G : Frame V} (R : G.Routes) : Prop :=
  R.Theta ∨ Among R tetra tetraIndex fourShort ∨ Among R prism prismIndex rung ∨
    Among R twin twinIndex twinBad

def Listed (G : Frame V) : Prop :=
  G.OddRing ∨ ∃ R : G.Routes, Special R ∨ Among R tetra tetraIndex twoShort

def KC (G : Frame V) : Prop :=
  G.Linked 2 → 3 ≤ G.verts.card → G.P3 → 0 < G.holes → ¬ G.Filled → G.Listed

end Chroma.Frame
end

/- BoardHoles -/
section
/-! Counting the interior vertices of the routes. Each non-joint lies on
exactly two oriented routes, which are reversals of one another. -/
namespace Chroma.Board
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {v p : ℕ → V} {P : Board} {idx x k : ℕ}

namespace Chart
variable (h : P.Chart R v p)
include h

private theorem arm_ports {a u w : V} {s : List V} (q : G.Arm u w s) (ha : a ∈ s) :
    ((range (3*P.size)).filter fun j => a ∈ R.path (v (j/3)) (p j)).card = 2 := by
  obtain ⟨k,hk,hu,hh,hw,hb,_⟩ := h.arm_index q
  have he : ((range (3*P.size)).filter fun j => a ∈ R.path (v (j/3)) (p j)) =
      {k,P.mate k} := by
    ext j
    rw [mem_filter,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hj,hj'⟩
      have hv := h.joint (i := j/3) (by omega)
      have hp := h.port_mem hj
      rcases q.overlap (R.arm hv hp) ha hj' with ⟨eu,ew,es⟩ | ⟨eu,ew,es⟩
      · left
        apply h.port_inj hj hk (hu.trans eu).symm
        rw [hh,es,ew,R.head hv hp]
      · right
        apply h.port_inj hj (h.bound k hk) (hw.trans ew).symm
        rw [hb,es,List.reverse_reverse,eu,R.head hv hp]
    · have hk' : a ∈ R.path (v (k/3)) (p k) := by rw [hu,hh,(R.of_arm q).2]; exact ha
      rintro (rfl|rfl)
      · exact ⟨hk,hk'⟩
      · exact ⟨h.bound k hk,by rw [h.path_mate hk]; exact List.mem_reverse.mpr hk'⟩
  rw [he,card_pair]
  exact fun eq => h.mate_ne hk (congrArg (fun i => i/3) eq.symm)

private theorem ports_at (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    {a : V} (ha : a ∈ G.verts) :
    2 * (3 - (G.nb a).card) =
      ((range (3*P.size)).filter fun k => a ∈ R.path (v (k/3)) (p k)).card := by
  rcases Frame.joint_or_arm hl hn hj ha with hj' | ⟨u,w,s,q,hs⟩
  · rw [Frame.mem_joints.mp hj',Nat.sub_self,mul_zero,eq_comm,card_eq_zero,filter_eq_empty_iff]
    intro k hk he
    replace hk := mem_range.mp hk
    have hd := (R.arm (h.joint (by omega)) (h.port_mem hk)).degree he
    rw [Frame.mem_joints.mp hj'] at hd
    contradiction
  · rw [h.arm_ports q hs,q.degree hs]

theorem holes (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) :
    2 * G.holes = ∑ k ∈ range (3*P.size), P.span k := by
  rw [Frame.holes,mul_sum]
  calc
    _ = ∑ a ∈ G.verts, ∑ k ∈ range (3*P.size),
        if a ∈ R.path (v (k/3)) (p k) then 1 else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [h.ports_at hl hn hj ha,← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      replace hk := mem_range.mp hk
      have q := R.arm (h.joint (by omega)) (h.port_mem hk)
      have he : (G.verts.filter fun a => a ∈ R.path (v (k/3)) (p k)) =
          (R.path (v (k/3)) (p k)).toFinset := by
        ext a
        rw [mem_filter,List.mem_toFinset,and_iff_right_of_imp q.in_verts]
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one,he,List.toFinset_card_of_nodup q.nodup]
      exact h.width k hk

theorem span_ne_zero (hk : k < 3*P.size) : P.span k ≠ 0 ↔ p k ∉ G.joints := by
  have hv := h.joint (i := k/3) (by omega)
  have hp := h.port_mem hk
  have q := R.arm hv hp
  have he := R.head hv hp
  rw [← h.width k hk,Frame.Routes.width]
  cases ht : R.path (v (k/3)) (p k) with
  | nil =>
    rw [ht,List.headD_nil] at he
    rw [List.length_nil,← he]
    exact iff_of_false (fun e => e rfl) (fun e => e q.right_joint)
  | cons a t =>
    rw [ht,List.headD_cons] at he
    rw [ht] at q
    rw [List.length_cons,← he,Frame.mem_joints,q.degree (List.mem_cons_self ..)]
    omega

theorem boundary :
    G.boundary G.joints = ((range (3*P.size)).filter fun k => P.span k ≠ 0).card := by
  have he : G.boundary G.joints = (G.joints.sigma (fun a => G.nb a \ G.joints)).card := by
    rw [G.boundary_eq,card_sigma,sum_eq_zero
      (fun a ha => by rw [Frame.mem_joints.mp ha,Nat.sub_self]),add_zero]
    rfl
  rw [he,eq_comm]
  apply card_bij (fun k _ => ⟨v (k/3),p k⟩)
  · intro k hk
    obtain ⟨hk,hw⟩ := mem_filter.mp hk
    replace hk := mem_range.mp hk
    exact mem_sigma.mpr ⟨h.joint (by omega),mem_sdiff.mpr ⟨h.port_mem hk,(h.span_ne_zero hk).mp hw⟩⟩
  · intro k hk l hl hkl
    exact h.port_inj (mem_range.mp (mem_filter.mp hk).1) (mem_range.mp (mem_filter.mp hl).1)
      (congrArg Sigma.fst hkl) (congrArg (fun z : Σ _ : V, V => z.2) hkl)
  · rintro ⟨u,a⟩ hu
    obtain ⟨hu,ha⟩ := mem_sigma.mp hu
    obtain ⟨ha,hj⟩ := mem_sdiff.mp ha
    obtain ⟨k,hk,hu',ha'⟩ := h.port_exists hu ha
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,(h.span_ne_zero hk).mpr
      (by rw [ha']; exact hj)⟩,by rw [hu',ha']⟩

theorem holes_of_word (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hw : P.HasWord idx x) (hs : ∀ k < 3*P.size, bitPair x (dataIx idx k) ≤ 1) :
    2 * G.holes = ∑ k ∈ range (3*P.size), bitPair x (dataIx idx k) := by
  rw [h.holes hl hn hj]
  refine sum_congr rfl fun k hk => ?_
  replace hk := mem_range.mp hk
  have h₁ := hs k hk
  have h₂ := hw k hk
  unfold armRep at h₂
  split at h₂ <;> omega

theorem le_holes_of_word (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hw : P.HasWord idx x) :
    (∑ k ∈ range (3*P.size), bitPair x (dataIx idx k)) ≤ 2 * G.holes := by
  rw [h.holes hl hn hj]
  refine sum_le_sum fun k hk => ?_
  rw [← hw k (mem_range.mp hk)]
  unfold armRep
  split <;> omega

theorem boundary_of_word (hw : P.HasWord idx x) :
    G.boundary G.joints =
      ((range (3*P.size)).filter fun k => bitPair x (dataIx idx k) ≠ 0).card := by
  rw [h.boundary]
  congr 1
  refine filter_congr fun k hk => ?_
  rw [← hw k (mem_range.mp hk)]
  unfold armRep
  split <;> omega

theorem not_p3_of_boundary_two (hb : G.boundary G.joints = 2) : ¬ G.P3 := by
  intro hp
  have hpos : 0 < ((range (3*P.size)).filter fun k => P.span k ≠ 0).card := by
    rw [← h.boundary,hb]
    decide
  obtain ⟨k,hk⟩ := card_pos.mp hpos
  obtain ⟨hk,hw⟩ := mem_filter.mp hk
  replace hk := mem_range.mp hk
  have ht : G.joints ⊂ G.verts :=
    ⟨filter_subset _ _,fun e => (h.span_ne_zero hk).mp hw (e (G.sub (h.port_mem hk)))⟩
  have := hp _ ht ⟨v (k/3),h.joint (by omega)⟩
  omega

end Chart

private theorem InstanceOf.short_count {m : ℕ} (h : InstanceOf R P idx x)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (ht : (∀ k < 3*P.size, bitPair x (dataIx idx k) ≤ 1) ∧
      (∑ k ∈ range (3*P.size), bitPair x (dataIx idx k)) = 2*m) : G.holes = m := by
  obtain ⟨w,⟨v,p,h⟩,hw⟩ := h
  have he := (h.holes_of_word hl hn hj hw ht.1).trans ht.2
  omega

private theorem Among.short_count {m : ℕ} {xs : List ℕ} (h : Among R P idx xs)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (ht : ∀ x ∈ xs, (∀ k < 3*P.size, bitPair x (dataIx idx k) ≤ 1) ∧
      (∑ k ∈ range (3*P.size), bitPair x (dataIx idx k)) = 2*m) : G.holes = m := by
  obtain ⟨x,hx,h⟩ := h
  exact h.short_count hl hn hj (ht x hx)

private theorem Among.min_count {m : ℕ} {xs : List ℕ} (h : Among R P idx xs)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (ht : ∀ x ∈ xs, 2*m ≤ ∑ k ∈ range (3*P.size), bitPair x (dataIx idx k)) :
    m ≤ G.holes := by
  obtain ⟨x,hx,w,⟨v,p,h⟩,hw⟩ := h
  have he := (ht x hx).trans (h.le_holes_of_word hl hn hj hw)
  omega

theorem holes_zero (h : InstanceOf R tetra tetraIndex 0)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : G.holes = 0 :=
  h.short_count hl hn hj (by decide +kernel)

theorem holes_two (h : Among R tetra tetraIndex twoShort)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : G.holes = 2 :=
  h.short_count hl hn hj (by decide +kernel)

theorem holes_four (h : Among R tetra tetraIndex fourShort)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : G.holes = 4 :=
  h.short_count hl hn hj (by decide +kernel)

theorem holes_rung (h : Among R prism prismIndex rung)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : 3 ≤ G.holes :=
  h.min_count hl hn hj (by decide +kernel)

theorem holes_twin (h : Among R twin twinIndex twinBad)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : 4 ≤ G.holes :=
  h.min_count hl hn hj (by decide +kernel)

theorem monoSide_not_p3 (h : Among R prism prismIndex monoSide) : ¬ G.P3 := by
  have ht : ∀ x ∈ monoSide,
      ((range (3*prism.size)).filter fun k => bitPair x (dataIx prismIndex k) ≠ 0).card = 2 :=
    by decide +kernel
  obtain ⟨x,hx,w,⟨v,p,h⟩,hw⟩ := h
  exact h.not_p3_of_boundary_two ((h.boundary_of_word hw).trans (ht x hx))

end Chroma.Board
end

/- BoardMarked -/
section
/-! Choose the lower of the two port indices on each arm. This halves all
sums of functions of the arm length, including the number of marked arms. -/
namespace Chroma
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

namespace Board.Chart
variable {v p : ℕ → V} {P : Board} (h : P.Chart R v p)
include h

theorem sum_ports (f : ℕ → ℕ) :
    (∑ k ∈ range (3*P.size), f (P.span k)) =
      2 * ∑ k ∈ (range (3*P.size)).filter (fun i => i < P.mate i), f (P.span k) := by
  let S := range (3*P.size)
  let p₁ := fun i => i < P.mate i
  have backward {k : ℕ} (hk : k < 3*P.size) (ho : ¬p₁ k) : P.mate k < k := by
    have hn : P.mate k ≠ k := fun e => h.mate_ne hk (congrArg (fun j => j/3) e)
    exact lt_of_le_of_ne (not_lt.mp ho) hn
  have he : (∑ k ∈ S.filter p₁, f (P.span k)) =
      ∑ k ∈ S.filter (fun k => ¬p₁ k), f (P.span k) := by
    apply sum_bij (fun k _ => P.mate k)
    · intro k hk
      obtain ⟨hk,ho⟩ := mem_filter.mp hk
      replace hk := mem_range.mp hk
      refine mem_filter.mpr ⟨mem_range.mpr (h.bound k hk),?_⟩
      change ¬ P.mate k < P.mate (P.mate k)
      rw [h.mate_mate hk]
      exact not_lt.mpr (le_of_lt ho)
    · intro k hk j hj e
      have ek := h.mate_mate (mem_range.mp (mem_filter.mp hk).1)
      have ej := h.mate_mate (mem_range.mp (mem_filter.mp hj).1)
      exact ek.symm.trans ((congrArg P.mate e).trans ej)
    · intro k hk
      obtain ⟨hk,ho⟩ := mem_filter.mp hk
      replace hk := mem_range.mp hk
      refine ⟨P.mate k,mem_filter.mpr ⟨mem_range.mpr (h.bound k hk),?_⟩,h.mate_mate hk⟩
      change P.mate k < P.mate (P.mate k)
      rw [h.mate_mate hk]
      exact backward hk ho
    · intro k hk
      exact congrArg f (h.span_mate (mem_range.mp (mem_filter.mp hk).1)).symm
  have ht := sum_filter_add_sum_filter_not S p₁ (fun k => f (P.span k))
  rw [← he,← two_mul] at ht
  exact ht.symm

theorem boundary_twice :
    G.boundary G.joints =
      2 * ((range (3*P.size)).filter fun k => k < P.mate k ∧ P.span k ≠ 0).card := by
  have ht := h.sum_ports (fun n => if n ≠ 0 then 1 else 0)
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_filter] at ht
  exact h.boundary.trans ht

theorem holes_once (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) :
    G.holes = ∑ k ∈ (range (3*P.size)).filter (fun i => i < P.mate i), P.span k := by
  have he := (h.holes hl hn hj).trans (h.sum_ports (fun n => n))
  omega

theorem even_joints : Even G.joints.card := by
  have he := h.sum_ports (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at he
  rw [Nat.even_iff,← h.size_eq]
  omega

theorem two_marked_arms (hp : G.P3) (hpos : 0 < G.holes) (hj : G.joints.Nonempty) :
    2 ≤ ((range (3*P.size)).filter fun k => k < P.mate k ∧ P.span k ≠ 0).card := by
  have ht : G.joints ⊂ G.verts := by
    refine ⟨filter_subset _ _,fun e => ?_⟩
    have he : G.holes = 0 := sum_eq_zero (fun x hx => by rw [Frame.mem_joints.mp (e hx),Nat.sub_self])
    omega
  have hb := hp _ ht hj
  rw [h.boundary_twice] at hb
  omega

theorem even_holes (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (he : ∀ k < 3*P.size, P.span k % 2 = 0) :
    G.boundary G.joints ≤ G.holes ∧ Even G.holes := by
  have half (k : ℕ) (hk : k < 3*P.size) :
      P.span k = P.span k / 2 + P.span k / 2 := by have := he k hk; omega
  constructor
  · have ht : (∑ k ∈ range (3*P.size), if P.span k ≠ 0 then 2 else 0) ≤
        ∑ k ∈ range (3*P.size), P.span k := by
      refine sum_le_sum fun k hk => ?_
      have := half k (mem_range.mp hk)
      split <;> omega
    rw [← sum_filter,sum_const,smul_eq_mul,← h.boundary,← h.holes hl hn hj] at ht
    omega
  · rw [h.holes_once hl hn hj]
    refine ⟨∑ k ∈ (range (3*P.size)).filter (fun i => i < P.mate i), P.span k / 2,?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun k hk => half k (mem_range.mp (mem_filter.mp hk).1))

end Board.Chart

namespace Frame

theorem Linked.card_eq_holes_add_joints (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) :
    G.verts.card = G.holes + G.joints.card := by
  calc
    G.verts.card = ∑ _ ∈ G.verts, (1 : ℕ) := by simp
    _ = ∑ x ∈ G.verts, ((3 - (G.nb x).card) + if (G.nb x).card = 3 then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have hmin : 2 ≤ (G.nb x).card := by
        rw [← G.cross_single]
        refine hl _ ⟨singleton_subset_iff.mpr hx,fun e => ?_⟩ (singleton_nonempty x)
        have := card_le_card e
        rw [card_singleton] at this
        omega
      have := G.bound x
      split <;> omega
    _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]; rfl

omit [DecidableEq V] in
private theorem joint_three (hj : G.joints.Nonempty) : 3 ≤ G.verts.card := by
  obtain ⟨x,hx⟩ := hj
  exact (mem_joints.mp hx).symm.le.trans (card_le_card (G.nb_sub x))

theorem Linked.even_joints (hl : G.Linked 2) : Even G.joints.card := by
  rcases G.joints.eq_empty_or_nonempty with he | hj
  · rw [he,card_empty]
    exact Even.zero
  obtain ⟨R⟩ := has_routes hl (joint_three hj)
  obtain ⟨P,v,p,h⟩ := Board.has_chart R hj
  exact h.even_joints

theorem Linked.marked_boundary (hl : G.Linked 2) (hp : G.P3) (hpos : 0 < G.holes)
    (hj : G.joints.Nonempty) : 4 ≤ G.boundary G.joints := by
  obtain ⟨R⟩ := has_routes hl (joint_three hj)
  obtain ⟨P,v,p,h⟩ := Board.has_chart R hj
  rw [h.boundary_twice]
  have := h.two_marked_arms hp hpos hj
  omega

theorem Routes.theta_boundary (R : G.Routes) (ht : R.Theta) : G.boundary G.joints = 4 := by
  obtain ⟨x,y,hxy,hj⟩ := card_eq_two.mp ht.1
  have hem := (R.theta_out ht hj).1
  have hx : G.nb x ∩ {x,y} = {y} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.2.resolve_left (G.ne h.1).symm,by rintro rfl; exact ⟨hem,.inr rfl⟩⟩
  have hy : G.nb y ∩ {x,y} = {x} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.2.resolve_right (G.ne h.1).symm,by rintro rfl; exact ⟨G.symm hem,.inl rfl⟩⟩
  rw [boundary,hj,sum_pair hxy,hx,hy,card_singleton,card_singleton]

theorem Routes.theta_holes (R : G.Routes) (ht : R.Theta) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) : 4 ≤ G.holes ∧ Even G.holes := by
  have hj := card_pos.mp (show 0 < G.joints.card by rw [ht.1]; decide)
  obtain ⟨P,v,p,h⟩ := Board.has_chart R hj
  rw [← R.theta_boundary ht]
  apply h.even_holes hl hn hj
  intro k hk
  rw [← h.width k hk]
  exact R.theta_even ht (R.arm (h.joint (by omega)) (h.port_mem hk))

end Frame
end Chroma
end

/- KCBase -/
section
namespace Chroma.Frame
open Finset Board
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem board_joint_count {P : Board} {idx : ℕ} {xs : List ℕ} (he : Among R P idx xs) :
    G.joints.card = P.size := by
  obtain ⟨_,_,w,⟨v,p,h⟩,_⟩ := he
  exact h.size_eq.symm

theorem Special.soft (he : Special R) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) :
    G.SoftAll := by
  rcases he with ht|ht|ht|ht
  · exact R.theta_softAll hl hn ht
  · exact soft_four ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))
  · exact soft_rung ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))
  · exact soft_twin ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))

theorem Listed.live (h : G.Listed) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) : G.LiveAll := by
  rcases h with ⟨_,p,hv,_⟩|⟨r,hr|hr⟩
  · exact p.liveAll_any hv
  · exact fun x hx dx => (hr.soft hl hn x hx dx).live
  · have hj : G.joints.Nonempty := card_pos.mp (by rw [board_joint_count hr]; decide)
    exact fun x hx dx => (soft_two hr hl hn hj x hx dx).live

theorem KC.live (kc : G.KC) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hp : G.P3) (hh : 0 < G.holes) : G.LiveAll := by
  by_cases h : G.Filled
  · exact fun x hx dx => (h.softAll x hx dx).live
  exact (kc hl hn hp hh h).live hl hn

theorem Special.bound (he : Special R) : G.joints.card ≤ 6 := by
  rcases he with ht|ht|ht|ht
  · rw [ht.1]; decide
  all_goals rw [board_joint_count ht]; decide

theorem Listed.bound (h : G.Listed) : G.joints.card ≤ 6 := by
  rcases h with ⟨l,p,hl,_⟩|⟨R,ht|ht⟩
  · have e : G.joints = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hm := (mem_filter.mp hx).1
      rw [← hl,List.mem_toFinset] at hm
      have hf := p.degree hm
      rw [mem_joints.mp hx] at hf
      contradiction
    rw [e, card_empty]; decide
  · exact ht.bound
  · rw [board_joint_count ht];decide

theorem Listed.of_no_joints (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints = ∅) (hb : ¬ G.Filled) : G.Listed := by
  obtain ⟨l,p,hc⟩ := circle_of_no_joints hl hn hj
  exact .inl ⟨l,p,hc,Nat.not_even_iff_odd.mp (fun e => hb (p.filled_of_even hc e))⟩

theorem Listed.of_two_joints (R : G.Routes) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints.card = 2) (hb : ¬ G.Filled) : G.Listed := by
  have ht : R.Theta := by
    by_contra he
    exact hb ((R.filled_iff_not_theta hl hn hj).mpr he)
  exact .inr ⟨R,.inl (.inl ht)⟩

theorem Listed.of_four_joints (R : G.Routes) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints.card = 4) (hR : R.Simple) (hh : 0 < G.holes)
    (hb : ¬ G.Filled) : G.Listed := by
  rcases tetra_cases R (tetra_obstruction R hR hj hl hn hb) with h|h|h
  · have := holes_zero h hl hn (card_pos.mp (by omega))
    omega
  · exact .inr ⟨R,.inr h⟩
  · exact .inr ⟨R,.inl (.inr (.inl h))⟩

theorem Listed.of_six_joints (R : G.Routes) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hj : G.joints.card = 6) (hR : R.Simple) (hp : G.P3)
    (hb : ¬ G.Filled) : G.Listed := by
  rcases prism_cases R (six_obstruction R hR hj hl hn hb) with h|h
  · exact (monoSide_not_p3 h hp).elim
  · exact .inr ⟨R,.inl (.inr (.inr (.inl h)))⟩

end Chroma.Frame
end

/- KCMinor -/
section
namespace Chroma.Frame
open Finset Board
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem Listed.of_two_marks (h : G.Listed) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hh : G.holes = 2) : G.Has sixBrace := by
  have hj : G.joints.Nonempty := card_pos.mp (by have := hl.card_eq_holes_add_joints hn; omega)
  rcases h with ⟨l,p,he,_⟩|⟨r,hs|hb⟩
  · obtain ⟨x,hx⟩ := hj
    have hm : x ∈ l := List.mem_toFinset.mp (he.symm ▸ (mem_filter.mp hx).1)
    have hw := p.degree hm
    rw [mem_joints.mp hx] at hw
    contradiction
  · rcases hs with ht|ht|ht|ht
    · have := (r.theta_holes ht hl hn).1
      omega
    · have := holes_four ht hl hn hj
      omega
    · have := holes_rung ht hl hn hj
      omega
    · have := holes_twin ht hl hn hj
      omega
  · exact brace_of_two hb hl hn

theorem twoMark_of_kc (kc : ∀ G : Frame V, G.KC) : TwoMark V := by
  intro H hn hl hp hh
  by_cases hb : H.Filled
  · exact .inl hb
  exact .inr ((kc H hl hn hp (by omega) hb).of_two_marks hl hn hh)

/-- At most six branch vertices and no cut separating them by two routes. -/
theorem KC.small (r : G.Routes) (st : r.Stable 3) (hc : G.joints.card ≤ 6) :
    G.KC := by
  intro hl hn hp hh hb
  rcases G.joints.eq_empty_or_nonempty with e|hj
  · exact Listed.of_no_joints hl hn e hb
  rcases r.two_or_simple st hj with ht | ⟨h4,hs⟩
  · exact Listed.of_two_joints r hl hn ht hb
  obtain ⟨m,hm⟩ := hl.even_joints
  by_cases eq : G.joints.card = 4
  · exact Listed.of_four_joints r hl hn eq hs hh hb
  exact Listed.of_six_joints r hl hn (by omega) hs hp hb

/-- A tight set of boundary two in a bridgeless marked frame cannot contain
any mark. Every exit of its skeleton is already a real edge of the cut. -/
theorem Routes.boundary_three (r : G.Routes) (hl : G.Linked 2) (st : r.Stable 3)
    {S : Finset V} (hs : S ⊆ G.verts) (hne : S.Nonempty) (hj : ¬ G.joints ⊆ S) :
    3 ≤ G.boundary S := by
  have hc := hl S ⟨hs,fun hh => hj (filter_subset _ _ |>.trans hh)⟩ hne
  by_contra hb
  rw [G.boundary_eq] at hb
  have h0 : ∑ x ∈ S, (3 - (G.nb x).card) = 0 := by omega
  have hsj : S ⊆ G.joints := by
    intro x hx
    have he := sum_eq_zero_iff_of_nonneg (fun y _ => Nat.zero_le (3 - (G.nb y).card)) |>.mp h0
    have := he x hx
    have := G.bound x
    exact mem_joints.mpr (by omega)
  have bound : r.crossing S ≤ G.cross S := by
    apply sum_le_sum
    intro x hx
    apply card_le_card
    intro a ha
    obtain ⟨ha,hout⟩ := mem_filter.mp ha
    refine mem_sdiff.mpr ⟨ha, fun hin => hout ?_⟩
    have he := r.head (hsj hx) ha
    cases hp : r.path x a with
    | nil =>
      rw [hp,List.headD_nil] at he
      exact he.symm ▸ hin
    | cons b t =>
      rw [hp,List.headD_cons] at he
      have hv := (r.arm (hsj hx) ha).degree (a := a) (by rw [hp, he]; simp)
      rw [mem_joints.mp (hsj hin)] at hv
      contradiction
  have := st S ⟨hsj,hj⟩ hne
  omega

end Chroma.Frame
end

/- KCShade -/
section
/-! Passing the induction hypothesis to parts of the marked frame. -/
namespace Chroma.Frame
open Finset Board

variable {V : Type} [DecidableEq V] {G : Frame V} {S T U : Finset V}

def Below (G : Frame V) : Prop :=
  ∀ H : Frame V, H.verts.card < G.verts.card → H.KC

structure Shade (G : Frame V) : Prop where
  boundary : ∀ S ⊆ G.verts, S.Nonempty → 3 ≤ G.boundary S
  classify : ∀ S ⊆ G.verts, (G.restrict S).KC

theorem Shade.p3 (p : G.Shade) : G.P3 :=
  fun S hs => p.boundary S hs.1

theorem Shade.holes (p : G.Shade) (hne : G.verts.Nonempty) : 3 ≤ G.holes :=
  G.boundary_verts ▸ p.boundary _ (Subset.refl _) hne

theorem Shade.kc (p : G.Shade) : G.KC := by
  simpa only [restrict_self] using p.classify _ (Subset.refl _)

theorem Shade.restrict (p : G.Shade) (hs : S ⊆ G.verts) : (G.restrict S).Shade := by
  constructor <;> intro U hu <;> rw [G.restrict_verts hs] at hu
  · rw [G.boundary_restrict hu]
    exact p.boundary U (hu.trans hs)
  · rw [G.restrict_restrict hu]
    exact p.classify U (hu.trans hs)

theorem Below.shade (kc : G.Below) (hs : S ⊂ G.verts)
    (hp : ∀ T ⊆ S, T.Nonempty → 3 ≤ G.boundary T) : (G.restrict S).Shade := by
  constructor <;> intro U hu <;> rw [G.restrict_verts hs.1] at hu
  · rw [G.boundary_restrict hu]
    exact hp U hu
  · rw [G.restrict_restrict hu]
    apply kc
    rw [G.restrict_verts (hu.trans hs.1)]
    exact lt_of_le_of_lt (card_le_card hu) (card_lt_card hs)

theorem Below.proper (kc : G.Below) (p : G.P3) (hs : S ⊂ G.verts) :
    (G.restrict S).Shade :=
  kc.shade hs fun T ht => p T ⟨ht.trans hs.1, fun h => hs.2 (h.trans ht)⟩

theorem Below.missing (kc : G.Below) (r : G.Routes) (hl : G.Linked 2)
    (st : r.Stable 3) (hs : S ⊆ G.verts) (hj : ¬ G.joints ⊆ S) :
    (G.restrict S).Shade := by
  have h : S ⊂ G.verts := ⟨hs,fun e => hj ((filter_subset _ _).trans e)⟩
  exact kc.shade h fun _ ht hn => r.boundary_three hl st (ht.trans hs) hn
    (fun e => hj (e.trans ht))

theorem Below.residue (kc : G.Below) (r : G.Routes) (hl : G.Linked 2)
    (st : r.Stable 3) (hs : S ⊆ G.joints) (hne : S.Nonempty) :
    (G.restrict (G.verts \ r.zone S)).Shade := by
  apply kc.missing r hl st sdiff_subset
  obtain ⟨v,hv⟩ := hne
  exact fun e => (mem_sdiff.mp (e (hs hv))).2 (r.zone_in hv)

theorem Linked.three_of_two (h : G.Linked 2) (hs : 1 < G.verts.card) :
    3 ≤ G.verts.card := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < G.verts.card by omega)
  have hl := h.degree hs hv
  have hb := card_lt_card (show G.nb v ⊂ G.verts from
    ⟨G.nb_sub v,fun he => G.loop _ (he hv)⟩)
  omega

theorem Block.three (ht : G.Block T) (hc : 1 < T.card) :
    3 ≤ (G.restrict T).verts.card :=
  ht.2.2.1.three_of_two (by rwa [G.restrict_verts ht.2.1])

theorem Shade.live (p : G.Shade) : G.BlocksLive := by
  intro T ht
  by_cases hh : T.card = 1
  · exact (ht.softAll_of_one hh).liveAll
  have hn := ht.three (by have := card_pos.mpr ht.1; omega)
  have hp := p.restrict ht.2.1
  have hm := hp.holes (by rw [G.restrict_verts ht.2.1]; exact ht.1)
  exact hp.kc.live ht.2.2.1 hn hp.p3 (by omega)

theorem Shade.bad_block (p : G.Shade) (hl : G.Linked 1) (hb : ¬ G.Filled)
    (ht : G.Block T) (hc : 1 < T.card) : (G.restrict T).Listed := by
  have hp := p.restrict ht.2.1
  have hm := hp.holes (by rw [G.restrict_verts ht.2.1]; exact ht.1)
  exact hp.kc ht.2.2.1 (ht.three hc) hp.p3 (by omega) fun hf =>
    hb (hl.filled_of_block p.live ht hf)

theorem Shade.nonring (p : G.Shade) (hl : G.Linked 1) (hb : ¬ G.Filled)
    (ht : G.Block T) (hr : ¬ (G.restrict T).OddRing) : (G.restrict T).SoftAll := by
  by_cases hh : T.card = 1
  · exact ht.softAll_of_one hh
  have hc : 1 < T.card := by have := card_pos.mpr ht.1; omega
  obtain ⟨r,h|h⟩ := (p.bad_block hl hb ht hc).resolve_left hr
  · exact h.soft ht.2.2.1 (ht.three hc)
  · exact soft_two h ht.2.2.1 (ht.three hc)
      (card_pos.mp (by rw [board_joint_count h]; decide))

theorem Shade.odd_neighbor (p : G.Shade) (hl : G.Linked 1) (hb : ¬ G.Filled)
    (ht : G.Block T) (hu : G.Block U) (hne : T ≠ U) {x y : V}
    (hx : x ∈ T) (hy : y ∈ U) (he : y ∈ G.nb x) (hr : ¬ (G.restrict T).OddRing) :
    (G.restrict U).OddRing := by
  by_contra hn
  exact hb (hl.filled_of_adj_soft p.live ht hu hne hx hy he
    (p.nonring hl hb ht hr) (p.nonring hl hb hu hn))

end Chroma.Frame
end

/- KCInduct -/
section
/-! Simultaneous induction on the number of vertices.
Large skeletons use the stronger assertion with no boundary assumption. -/
namespace Chroma.Frame
open Finset Board
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

structure BadMark (G : Frame V) : Prop where
  linked : G.Linked 2
  size : 3 ≤ G.verts.card
  marked : 0 < G.holes
  bad : ¬ G.Filled

structure LargeBad (R : G.Routes) : Prop extends G.BadMark where
  stable : R.Stable 3
  many : 8 ≤ G.joints.card

def BelowLarge (G : Frame V) : Prop :=
  ∀ H : Frame V, H.verts.card < G.verts.card → ∀ r : H.Routes, ¬ LargeBad r

structure CutBad (R : G.Routes) : Prop extends G.BadMark where
  p3 : G.P3
  absent : ¬ G.Listed
  cut : ¬ R.Stable 3

theorem LargeBad.simple (h : LargeBad R) : R.Simple :=
  R.simple_of_stable h.stable (by have := h.many; omega)

theorem LargeBad.cubic (h : LargeBad R) : R.core.Cubic := R.core_cubic h.simple

theorem LargeBad.triple (h : LargeBad R) : R.core.Linked 3 :=
  (R.stable_iff h.simple).mp h.stable

theorem CutBad.pair (h : CutBad R) :
    ∃ S x y a b, R.TwoCut S x y a b := by
  have neg := h.cut
  unfold Routes.Stable at neg
  push Not at neg
  obtain ⟨S,hs,hn,hc⟩ := neg
  have h2 := R.stable h.linked
  have he : R.crossing S = 2 := by have := h2 S hs hn; omega
  obtain ⟨x,y,a,b,hx,hy,ha,hb,hd,he',hu,hv⟩ := R.crossing_two h2 hs.1 he
  exact ⟨S,x,y,a,b,hs.1,he,hx,hy,ha,hb,hd,he',hu,hv⟩

theorem kc_or_failure (G : Frame V) (h : ¬ G.KC) (r : G.Routes) :
    CutBad r ∨ LargeBad r := by
  unfold KC at h
  push Not at h
  obtain ⟨hl,hn,hp,hm,hb,he⟩ := h
  by_cases st : r.Stable 3
  · right
    refine ⟨⟨hl,hn,hm,hb⟩,st,?_⟩
    have hs : ¬ G.joints.card ≤ 6 :=
      fun hs => he (KC.small r st hs hl hn hp hm hb)
    obtain ⟨k,hk⟩ := hl.even_joints
    omega
  · exact .inl ⟨⟨hl,hn,hm,hb⟩,hp,he,st⟩

def CutStep (V : Type) [DecidableEq V] : Prop :=
  ∀ (G : Frame V) (r : G.Routes), G.Below → G.BelowLarge → ¬ CutBad r

def LargeStep (V : Type) [DecidableEq V] : Prop :=
  ∀ (G : Frame V) (r : G.Routes), G.Below → G.BelowLarge → ¬ LargeBad r

theorem kc_induct (cs : CutStep V) (ls : LargeStep V) (H : Frame V) :
    H.KC ∧ ∀ r : H.Routes, ¬ LargeBad r := by
  suffices ∀ n : ℕ, ∀ G : Frame V, G.verts.card = n →
      G.KC ∧ ∀ r : G.Routes, ¬ LargeBad r from this _ H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G he
    have kc : G.Below := fun U hu => (ih _ (he ▸ hu : U.verts.card < n) U rfl).1
    have lg : G.BelowLarge := fun U hu => (ih _ (he ▸ hu : U.verts.card < n) U rfl).2
    refine ⟨?_,fun r => ls G r kc lg⟩
    by_contra hn
    have h := hn
    unfold KC at h
    push Not at h
    obtain ⟨hl,hs,_⟩ := h
    obtain ⟨r⟩ := has_routes hl hs
    exact (kc_or_failure G hn r).elim (cs G r kc lg) (ls G r kc lg)

theorem twoMark_induct (cs : CutStep V) (ls : LargeStep V) : TwoMark V :=
  twoMark_of_kc fun H => (kc_induct cs ls H).1

end Chroma.Frame
end

/- TopRoot -/
section
/-! A vertex of degree two can be given the top hue exactly when its
deletion is colourable with marks. This property survives attachment
of live branches at other vertices. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x : V} {T : Finset V}

def TopRoot (G : Frame V) (x : V) : Prop :=
  ∃ c t, t ≠ topHue ∧ c x = topHue ∧ G.Rooted c x t

def TopRootAll (G : Frame V) : Prop := ∀ x ∈ G.verts, (G.nb x).card = 2 → G.TopRoot x

theorem TopRoot.degree (h : G.TopRoot x) : (G.nb x).card = 2 := by
  obtain ⟨c,t,_,hc,_,hf,_⟩ := h
  by_contra he
  rw [Front,ite_eq_right he] at hf
  exact hf.2.1 hc

theorem TopRoot.retarget (h : G.TopRoot x) {t : Hue} (ht : t ≠ topHue) :
    ∃ c, G.Rooted c x t ∧ c x = topHue := by
  obtain ⟨c,s,hs,hc,hr⟩ := h
  exact hr.retarget hs ht ht (iff_of_true hc rfl)

theorem topRoot_of_proper {c : V → Hue} (hp : G.Proper c) (ht : c x = topHue)
    (ha : ∀ u ∈ G.verts, u ≠ x → G.Local c u) (hd : (G.nb x).card = 2) :
    G.TopRoot x := by
  have hv : G.Valid c := by
    refine ⟨hp, fun u hu he => ?_⟩
    have h := ha u hu (by rintro rfl; omega)
    rwa [Local,ite_eq_left he] at h
  obtain ⟨t,ht',he⟩ := exists_allow hv x
  exact ⟨c,t,fun e => ht' (ht.trans e.symm),ht,hp,
    ⟨ht',by rw [ite_eq_left hd]; exact he hd⟩,ha⟩

variable [DecidableEq V]

theorem TopRoot.filled_erase (h : G.TopRoot x) : (G.restrict (G.verts.erase x)).Filled := by
  obtain ⟨c,_,_,ht,hp,_,ha⟩ := h
  refine ⟨c,fun _ _ he => hp (G.restrict_mem.mp he).2.1,fun v hv => ?_⟩
  obtain ⟨hvg,hvs⟩ := mem_inter.mp hv
  have hl := ha v hvg (mem_erase.mp hvs).1
  have heq : (G.restrict (G.verts.erase x)).nb v = (G.nb v).erase x := by
    ext w
    rw [G.restrict_mem,mem_erase,mem_erase,mem_erase]
    exact ⟨fun h => ⟨h.2.2.1,h.2.1⟩,fun h => ⟨mem_erase.mp hvs,h.2,h.1,G.sub h.2⟩⟩
  rw [heq]
  by_cases he : x ∈ G.nb v
  · have hd : ((G.nb v).erase x).card ≠ 3 := by
      rw [card_erase_of_mem he]
      have := G.bound v
      omega
    have hw : insert topHue (((G.nb v).erase x).image c) = (G.nb v).image c := by
      rw [← ht,← image_insert,insert_erase he]
    rw [ite_eq_right hd,hw]
    refine ⟨by rw [← ht]; exact hp he,?_⟩
    rw [Local,← hw,insert_idem] at hl
    rw [← hw]
    split at hl
    · exact hl
    · exact hl.2
  · rw [erase_eq_of_notMem he]
    exact hl

theorem topRoot_iff_filled_erase (hd : (G.nb x).card = 2) :
    G.TopRoot x ↔ (G.restrict (G.verts.erase x)).Filled := by
  refine ⟨TopRoot.filled_erase,fun h => ?_⟩
  obtain ⟨c,ht,hp,ha⟩ := filled_erase_top h
  rw [G.restrict_self] at hp ha
  exact topRoot_of_proper hp ht ha hd

theorem topRoot_iff_restrict_erase (hs : T ⊆ G.verts)
    (hd : ((G.restrict T).nb x).card = 2) :
    (G.restrict T).TopRoot x ↔ (G.restrict (T.erase x)).Filled := by
  rw [topRoot_iff_filled_erase hd,G.restrict_verts hs,G.restrict_restrict (erase_subset _ _)]

theorem Linked.topRoot_of_block (hl : G.Linked 1) (hp : G.BlocksLive) (ht : G.Block T)
    (hx : x ∈ T) (hd : (G.nb x).card ≤ 2) (hr : (G.restrict T).TopRoot x) :
    G.TopRoot x := by
  obtain ⟨a,t,hf,he,ha⟩ := hr
  obtain ⟨c,s,hs,hc,hg⟩ := hl.extend_rooted hp ht hx hd hf ha
  exact ⟨c,s,hs,(hc x hx).trans he,hg⟩

theorem OddRing.topRoot (ho : G.OddRing) (hx : x ∈ G.verts) : G.TopRoot x := by
  obtain ⟨_,p,hc,hodd⟩ := ho
  obtain ⟨c,hx',hr⟩ := p.rooted_top hc hodd hx
  exact ⟨c,0,by decide,hx',hr⟩

theorem Linked.filled_erase_of_odd_block (hl : G.Linked 1) (hp : G.BlocksLive)
    (ht : G.Block T) (hx : x ∈ T) (hd : (G.nb x).card ≤ 2) (ho : (G.restrict T).OddRing) :
    (G.restrict (G.verts.erase x)).Filled :=
  (hl.topRoot_of_block hp ht hx hd (ho.topRoot (mem_inter.mpr ⟨ht.2.1 hx,hx⟩))).filled_erase

end Chroma.Frame
end

/- BoardSpan -/
section
/-! Short representatives of arm lengths have the same parity as the
actual lengths. At most four holes force the small prism and twin
obstructions to use these representatives exactly. -/
namespace Chroma
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

namespace Board
variable {P : Board} {idx x : ℕ} {v p : ℕ → V}

def codeSum (P : Board) (idx x : ℕ) : ℕ :=
  ∑ k ∈ (range (3*P.size)).filter (fun i => i < P.mate i), bitPair x (dataIx idx k)

namespace Chart
variable (h : P.Chart R v p)
include h

theorem short_of_two (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hp : G.P3) (hh : G.holes = 2) {k : ℕ} (hk : k < 3*P.size) : P.span k ≤ 1 := by
  have hj : G.joints.Nonempty := ⟨v (k/3),h.joint (by omega)⟩
  have hb := hl.marked_boundary hp (by omega) hj
  by_contra! he
  have ht : (∑ k ∈ range (3*P.size), if P.span k ≠ 0 then 1 else 0) <
      ∑ k ∈ range (3*P.size), P.span k := by
    refine sum_lt_sum (fun j _ => by split <;> omega) ⟨k,mem_range.mpr hk,?_⟩
    split <;> omega
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← h.boundary,← h.holes hl hn hj] at ht
  omega

theorem holes_expand (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hw : P.HasWord idx x) :
    G.holes = P.codeSum idx x + 2 *
      ∑ k ∈ (range (3*P.size)).filter (fun i => i < P.mate i),
        (P.span k - armRep (P.span k)) / 2 := by
  rw [h.holes_once hl hn hj,codeSum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← hw k (mem_range.mp (mem_filter.mp hk).1)]
  unfold armRep
  split <;> omega

theorem exact_of_four (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hw : P.HasWord idx x) (hmin : 3 ≤ P.codeSum idx x) (hh : G.holes ≤ 4) :
    ∀ k < 3*P.size, P.span k = bitPair x (dataIx idx k) := by
  have he := h.holes_expand hl hn hj hw
  let t := fun k => (P.span k - armRep (P.span k)) / 2
  have orient (k : ℕ) (hk : k < 3*P.size) (ho : k < P.mate k) : P.span k = armRep (P.span k) := by
    have ht : t k ≤ ∑ j ∈ (range (3*P.size)).filter (fun i => i < P.mate i), t j :=
      single_le_sum (fun i _ => Nat.zero_le (t i)) (mem_filter.mpr ⟨mem_range.mpr hk,ho⟩)
    have hz : (P.span k - armRep (P.span k)) / 2 = 0 := by
      unfold t at ht
      omega
    unfold armRep at hz ⊢
    split at hz <;> split <;> omega
  intro k hk
  rw [← hw k hk]
  rcases lt_trichotomy k (P.mate k) with ho|ho|ho
  · exact orient k hk ho
  · exact (h.mate_ne hk (congrArg (fun i => i/3) ho.symm)).elim
  · rw [← h.span_mate hk]
    exact orient _ (h.bound k hk) (by rw [h.mate_mate hk]; exact ho)

end Chart

theorem InstanceOf.code_bound (h : InstanceOf R P idx x)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) :
    ∃ t : ℕ, G.holes = P.codeSum idx x + 2*t := by
  obtain ⟨w,⟨v,p,h⟩,hw⟩ := h
  exact ⟨_,h.holes_expand hl hn hj hw⟩

theorem InstanceOf.exact_of_four (h : InstanceOf R P idx x)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hmin : 3 ≤ P.codeSum idx x) (hh : G.holes ≤ 4) : (P.withCode idx x).Occurs R := by
  obtain ⟨w,⟨v,p,h⟩,hw⟩ := h
  exact ⟨v,p,h.verts,h.inj,h.row,h.bound,h.dst,h.back,fun k hk =>
    (h.width k hk).trans (h.exact_of_four hl hn hj hw hmin hh k hk)⟩

theorem rung_code (x : ℕ) (hx : x ∈ rung) : prism.codeSum prismIndex x = 3 :=
  (by decide +kernel : ∀ x ∈ rung, prism.codeSum prismIndex x = 3) x hx

theorem twin_code (x : ℕ) (hx : x ∈ twinBad) :
    twin.codeSum twinIndex x = 4 ∧ x = 69892 ∨ twin.codeSum twinIndex x = 6 :=
  (by decide +kernel : ∀ x ∈ twinBad,
    twin.codeSum twinIndex x = 4 ∧ x = 69892 ∨ twin.codeSum twinIndex x = 6) x hx

theorem holes_rung_odd (h : Among R prism prismIndex rung) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : Odd G.holes := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨t,ht⟩ := h.code_bound hl hn hj
  rw [rung_code x hx] at ht
  exact Nat.odd_iff.mpr (by omega)

theorem holes_twin_even (h : Among R twin twinIndex twinBad) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) : Even G.holes := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨t,ht⟩ := h.code_bound hl hn hj
  rw [Nat.even_iff]
  rcases twin_code x hx with ⟨he,_⟩|he <;> omega

theorem rung_of_four (h : Among R prism prismIndex rung) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) (hh : G.holes ≤ 4) :
    G.holes = 3 ∧ ∃ x ∈ rung, (prism.withCode prismIndex x).Occurs R := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨t,ht⟩ := h.code_bound hl hn hj
  have he := rung_code x hx
  exact ⟨by omega,x,hx,h.exact_of_four hl hn hj he.symm.le hh⟩

theorem twin_of_four (h : Among R twin twinIndex twinBad) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty) (hh : G.holes ≤ 4) :
    G.holes = 4 ∧ (twin.withCode twinIndex 69892).Occurs R := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨t,ht⟩ := h.code_bound hl hn hj
  rcases twin_code x hx with ⟨he,rfl⟩|he
  · exact ⟨by omega,h.exact_of_four hl hn hj (by omega) hh⟩
  · omega

end Board

theorem Frame.Arm.short_of_two {x y : V} {l : List V} (q : G.Arm x y l)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hp : G.P3) (hh : G.holes = 2) :
    l.length ≤ 1 := by
  obtain ⟨R⟩ := Frame.has_routes hl hn
  obtain ⟨P,v,p,h⟩ := Board.has_chart R ⟨x,q.left_joint⟩
  obtain ⟨k,hk,_,_,_,_,hs⟩ := h.arm_index q
  exact hs ▸ h.short_of_two hl hn hp hh hk

end Chroma
end

/- TopArm -/
section
/-! The two halves of a marked arm share a common root with any
prescribed colour. At the root only properness is retained. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x y v : V} {l m : List V}
  {f : V → Hue} {r : V → V → Hue} {a b d : Hue}

def PortAssignment (G : Frame V) (v : V) (P : Hue → Prop) : Prop :=
  ∃ c, G.Proper c ∧ P (c v) ∧ ∀ z ∈ G.verts, z ≠ v → G.Local c z

theorem PortAssignment.topRoot (h : G.PortAssignment v (fun a => a = topHue))
    (hd : (G.nb v).card = 2) : G.TopRoot v := by
  obtain ⟨_,hp,ht,ha⟩ := h
  exact topRoot_of_proper hp ht ha hd

theorem PortAssignment.soft (h : G.PortAssignment v (fun a => a ≠ topHue))
    (hd : (G.nb v).card ≤ 2) : G.Soft v := by
  obtain ⟨_,hp,ht,ha⟩ := h
  exact soft_of_proper hp ht ha hd

private theorem portHeadMem (l : List V) (v : V) : l.headD v = v ∨ l.headD v ∈ l := by
  cases l with
  | nil => exact .inl rfl
  | cons _ _ => exact .inr (List.mem_cons_self ..)

variable [DecidableEq V]

theorem Arm.realize_open (p : G.Arm x y (l ++ v :: m))
    (hL : ArmFit l.length (f x) (r x (l.headD v)) a b)
    (hR : ArmFit m.length a d (f y) (r y (m.reverse.headD v))) :
    ∃ k : V → Hue, (∀ z, z ∉ l ++ v :: m → k z = f z) ∧
      k (l.headD v) = r x (l.headD v) ∧ k (m.reverse.headD v) = r y (m.reverse.headD v) ∧
      k v = a ∧ ∀ z ∈ l ++ v :: m, (∀ w ∈ G.nb z, k z ≠ k w) ∧
        (z ≠ v → G.Local k z) := by
  obtain ⟨pL,nb,_,pR⟩ := p.line.split_at
  obtain ⟨hxl,hxv,hxm⟩ := by
    simpa only [List.mem_append,List.mem_cons,not_or] using p.left_notMem
  obtain ⟨hyl,hyv,_⟩ := by
    simpa only [List.mem_append,List.mem_cons,not_or] using p.right_notMem
  have hs := List.nodup_append.mp p.nodup
  have hvm := (List.nodup_cons.mp hs.2.1).1
  have hvl : v ∉ l := fun hv => hs.2.2 v hv v (List.mem_cons_self ..) rfl
  have hlm (z : V) (hz : z ∈ l) : z ∉ m :=
    fun e => hs.2.2 z hz z (List.mem_cons_of_mem _ e) rfl
  have ndL : (x :: (l ++ [v])).Nodup := by
    rw [List.nodup_cons,List.nodup_append]
    exact ⟨by simp [hxl,hxv],hs.1,by simp,fun z hz w e h => hvl (h.trans (List.mem_singleton.mp e) ▸ hz)⟩
  have ndR : (v :: (m ++ [y])).Nodup := by
    have h := (List.nodup_cons.mp p.2.2.1).2
    rw [List.append_assoc,List.cons_append] at h
    exact (List.nodup_append.mp h).2.1
  let c := Function.update f v a
  have hcx : c x = f x := Function.update_of_ne hxv _ _
  have hcy : c y = f y := Function.update_of_ne hyv _ _
  have hcv : c v = a := Function.update_self _ _ _
  have fitL : ArmFit l.length (c x) (r x (l.headD v)) (c v) b := by
    rw [hcx,hcv]
    exact hL
  obtain ⟨g,hg,gl,gb,gi⟩ := pL.realize ndL fitL
  have gv := (hg v hvl).trans hcv
  have gy := (hg y hyl).trans hcy
  have fitR : ArmFit m.length (g v) d (g y) (r y (m.reverse.headD v)) := by
    rw [gv,gy]
    exact hR
  obtain ⟨k,hk,kd,kr,ki⟩ := pR.realize ndR fitR
  have kv := (hk v hvm).trans gv
  have hke (z : V) (hz : z = v ∨ z ∈ l) : k z = g z := by
    rcases hz with rfl | hz
    · exact hk _ hvm
    · exact hk _ (hlm _ hz)
  have hi := gi.congr_line pL (hk x hxm) (hk v hvm) (fun z hz => hk z (hlm z hz))
  refine ⟨k,?_,(hke _ (portHeadMem l v)).trans gl,kr,kv,?_⟩
  · intro z hz
    simp only [List.mem_append,List.mem_cons,not_or] at hz
    rw [hk z hz.2.2,hg z hz.1]
    exact Function.update_of_ne hz.2.1 _ _
  · intro z hz
    by_cases e : z = v
    · subst z
      refine ⟨?_,fun h => (h rfl).elim⟩
      intro w hw
      rw [nb,mem_insert,mem_singleton] at hw
      rw [kv]
      rcases hw with rfl | rfl
      · have he : l.reverse.headD x ∉ m := by
          rcases portHeadMem l.reverse x with e | e
          · rw [e]; exact hxm
          · exact hlm _ (List.mem_reverse.mp e)
        rw [hk _ he,gb]
        exact hL.2.1
      · rw [kd]
        exact hR.1
    have h : (∀ w ∈ G.nb z, k z ≠ k w) ∧ k z ≠ topHue ∧
        (insert topHue ((G.nb z).image k)).card = 2 := by
      rcases List.mem_append.mp hz with h | h
      · exact hi z h
      · exact ki z ((List.mem_cons.mp h).resolve_left e)
    refine ⟨h.1,fun _ => ?_⟩
    rw [Local,p.degree hz,ite_eq_right (by decide : 2 ≠ 3)]
    exact h.2

theorem Arm.port_of_split {P : Hue → Prop} (p : G.Arm x y (l ++ v :: m))
    (hl : G.Linked 2) (hs : 3 ≤ G.verts.card)
    (hj : ∀ z ∈ G.joints, ((G.nb z).image (r z)).card = 2)
    (hf : ∀ ⦃u w : V⦄ ⦃s : List V⦄, G.Arm u w s → v ∉ s →
      ArmFit s.length (f u) (r u (s.headD w)) (f w) (r w (s.reverse.headD u)))
    (ha : P a)
    (hL : ArmFit l.length (f x) (r x (l.headD v)) a b)
    (hR : ArmFit m.length a d (f y) (r y (m.reverse.headD v))) :
    G.PortAssignment v P := by
  have hv : v ∈ l ++ v :: m := List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨g,hg,haway⟩ := paint_away v hf
  have fitL := hL
  have fitR := hR
  rw [← hg x p.left_joint] at fitL
  rw [← hg y p.right_joint] at fitR
  obtain ⟨k,hk,kL,kR,kv,ki⟩ := p.realize_open fitL fitR
  have kj (z : V) (hz : z ∈ G.joints) : k z = g z := by
    apply hk z
    intro he
    have := p.degree he
    have := (mem_filter.mp hz).2
    omega
  have ordinary {u w : V} {s : List V} (q : G.Arm u w s) (he : v ∉ s) :
      G.ArmPaint r k u w s := by
    apply (haway q he).congr q (kj u q.left_joint) (kj w q.right_joint)
    intro z hz
    apply hk z
    intro hz'
    rcases q.overlap p hz hz' with ⟨_,_,e⟩ | ⟨_,_,e⟩
    · exact he (e.symm ▸ hv)
    · exact he (e.symm ▸ List.mem_reverse.mpr hv)
  have exit (z : V) (hz : z ∈ G.joints) (t : V) (ht : t ∈ G.nb z) :
      k t = r z t ∧ k z ≠ k t := by
    obtain ⟨w,s,q,rfl⟩ := arm_of_exit hl hs (mem_filter.mp hz).2 ht
    rw [kj z hz,hg z hz]
    by_cases he : v ∈ s
    · rcases q.overlap p he hv with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩
      · rw [e,splitArm_head,kL]
        exact ⟨rfl,hL.1⟩
      · rw [e,splitArm_last,kR]
        exact ⟨rfl,hR.2.1⟩
    · rw [(ordinary q he).1]
      exact ⟨rfl,(hf q he).1⟩
  have inside (z : V) (hz : z ∈ G.verts) (he : z ∉ G.joints) :
      (∀ t ∈ G.nb z, k z ≠ k t) ∧ (z ≠ v → G.Local k z) := by
    by_cases hm : z ∈ l ++ v :: m
    · exact ki z hm
    obtain ⟨u,w,s,q,hz'⟩ := (joint_or_arm hl hs ⟨x,p.left_joint⟩ hz).resolve_left he
    have hvs : v ∉ s := by
      intro e
      rcases q.overlap p e hv with ⟨_,_,h⟩ | ⟨_,_,h⟩
      · exact hm (h ▸ hz')
      · rw [h] at hz'
        exact hm (List.mem_reverse.mp hz')
    have hi := (ordinary q hvs).2.2 z hz'
    refine ⟨hi.1,fun _ => ?_⟩
    rw [Local,q.degree hz',ite_eq_right (by decide : 2 ≠ 3)]
    exact hi.2
  refine ⟨k,?_,by rw [kv]; exact ha,?_⟩
  · intro z t ht
    by_cases hz : z ∈ G.joints
    · exact (exit z hz t ht).2
    · exact (inside z (G.src ht) hz).1 t ht
  · intro z hz hne
    by_cases he : z ∈ G.joints
    · rw [Local,ite_eq_left (mem_filter.mp he).2,image_congr (fun t ht => (exit z he t ht).1)]
      exact hj z he
    · exact (inside z hz he).2 hne

end Chroma.Frame
end

/- RungRecover -/
section
namespace Chroma
open Finset

/-- One subdivision on ab and two, in order, from c to f. The joints
are a,b,c on the upper triangle and d,e,f below. -/
def nineRung : Table :=
  [[3,4],[2,5],[1,8],[0,5,6],[0,5,7],[1,3,4],[3,7,8],[4,6,8],[2,6,7]]

namespace Board
open ShortLift

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {P : Board} {v p : ℕ → V} {i k : ℕ} {s : Table}

namespace PairLift

/-- On a doubly subdivided edge, the two ports name distinct vertices. -/
def port (P : Board) (k : ℕ) : ℕ :=
  if P.span k = 0 then 2*(P.mate k/3)
  else if P.span k = 1 then 2*min k (P.mate k)+1 else 2*k+1

def usable (P : Board) (i : ℕ) : Prop :=
  if i % 2 = 0 then i/2 < P.size
  else i/2 < 3*P.size ∧ (P.span (i/2) = 1 ∨ P.span (i/2) = 2)

def neighbors (P : Board) (i : ℕ) : Finset ℕ :=
  let k := i/2
  if i % 2 = 0 then {port P (3*k),port P (3*k+1),port P (3*k+2)}
  else if P.span k = 1 then {2*(k/3),2*(P.mate k/3)} else {2*(k/3),2*P.mate k+1}

variable (h : P.Chart R v p)
include h

theorem port_eq (hk : k < 3*P.size) : readAt v p (port P k) = p k := by
  unfold port
  split
  next hw =>
    have hp : R.path (v (k/3)) (p k) = [] :=
      List.length_eq_zero_iff.mp ((h.width k hk).trans hw)
    have he := R.head (h.joint (i := k/3) (by omega)) (h.port_mem hk)
    rw [hp,h.dst k hk] at he
    rw [read_joint]
    exact he
  next =>
    split
    next hw =>
      rw [read_mid]
      rcases le_total k (P.mate k) with hn|hn
      · rw [min_eq_left hn]
      rw [min_eq_right hn]
      exact (single h hk hw).1
    next => exact read_mid _ _ _

theorem double (hk : k < 3*P.size) (hw : P.span k = 2) :
    G.nb (p k) = {v (k/3),p (P.mate k)} := by
  have hj := h.joint (i := k/3) (by omega)
  have hp := h.port_mem hk
  have ht : (R.path (v (k/3)) (p k)).length = 2 := (h.width k hk).trans hw
  have hp' : ∃ a b, R.path (v (k/3)) (p k) = [a,b] := by
    cases he : R.path (v (k/3)) (p k) with
    | nil => rw [he] at ht; contradiction
    | cons a l =>
      rw [he,List.length_cons] at ht
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
      exact ⟨a,b,rfl⟩
  obtain ⟨a,b,ha⟩ := hp'
  have he := R.head hj hp
  rw [ha,List.headD_cons] at he
  subst a
  have hb := h.back k hk
  rw [Frame.Routes.back,ha] at hb
  have hm := (R.arm hj hp).line
  rw [ha,Frame.Line] at hm
  rw [← hb]
  exact hm.2.1

theorem read_ok (hi : usable P i) :
    readAt v p i ∈ G.verts ∧ G.nb (readAt v p i) = (neighbors P i).image (readAt v p) := by
  unfold usable at hi
  dsimp only [readAt,neighbors]
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he] at hi
    rw [ite_eq_left he,ite_eq_left he]
    refine ⟨(mem_filter.mp (h.joint hi)).1,?_⟩
    rw [h.row _ hi,image_insert,image_insert,image_singleton,
      port_eq h (by omega),port_eq h (by omega),port_eq h (by omega)]
  · rw [ite_eq_right he] at hi
    rw [ite_eq_right he,ite_eq_right he]
    refine ⟨G.sub (h.port_mem hi.1),?_⟩
    rcases hi with ⟨hk,hw|hw⟩
    · rw [ite_eq_left hw,(single h hk hw).2.1,image_insert,image_singleton,read_joint,read_joint]
    · rw [ite_eq_right (by omega : P.span (i/2) ≠ 1),double h hk hw,image_insert,
        image_singleton,read_joint,read_mid]

omit h

def Witness (P : Board) (s : Table) (a : List ℕ) : Prop :=
  let t := fun i : ℕ => a[i]?.getD 0
  ∀ i < s.length, usable P (t i) ∧ neighbors P (t i) = (typed s i).image t

instance (P : Board) (s : Table) (a : List ℕ) : Decidable (Witness P s a) := by
  unfold Witness usable
  infer_instance

theorem has (ho : P.Occurs R) (hl : G.Linked 2) (hn : G.verts.card = s.length)
    (hs : 0 < s.length) (hf : WellFormed s) (hc : ∃ a, Witness P s a) : G.Has s := by
  obtain ⟨v,p,ch⟩ := ho
  obtain ⟨a,ha⟩ := hc
  let t := fun i : ℕ => a[i]?.getD 0
  let f := readAt v p ∘ t
  have hnb (i : ℕ) (hi : i < s.length) : G.nb (f i) = (typed s i).image f := by
    change G.nb (readAt v p (t i)) = _
    rw [(read_ok ch (ha i hi).1).2,(ha i hi).2,image_image]
  let S := (range s.length).image f
  have hS : S ⊆ G.verts := by
    intro y hy
    obtain ⟨i,he,rfl⟩ := mem_image.mp hy
    exact (read_ok ch (ha _ (mem_range.mp he)).1).1
  have hz : G.cross S = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨i,he,rfl⟩ := mem_image.mp hy
    have hu := mem_range.mp he
    rw [hnb _ hu,sdiff_eq_empty_iff_subset.mpr (image_mono f (hf i hu)),card_empty]
  have hv : G.verts = (range s.length).image f := by
    apply Subset.antisymm _ hS
    by_contra he
    have := hl S ⟨hS,he⟩ ⟨f 0,mem_image_of_mem f (mem_range.mpr hs)⟩
    omega
  exact ⟨f,hv,card_image_iff.mp (by rw [← hv,hn,card_range]),hnb⟩

end PairLift

theorem nine_of_rung (h : Among R prism prismIndex rung) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) (hb : G.holes ≤ 4) : G.Has nineRung := by
  have hj : G.joints.Nonempty := by
    obtain ⟨_,_,_,⟨v,p,ch⟩,_⟩ := h
    exact ⟨v 0,ch.joint (show 0 < 6 by decide)⟩
  obtain ⟨hs,x,hx,ho⟩ := rung_of_four h hl hn hj hb
  have hv : G.verts.card = nineRung.length := by
    obtain ⟨v,p,ch⟩ := ho
    rw [hl.card_eq_holes_add_joints hn,hs,← ch.size_eq]
    rfl
  apply PairLift.has ho hl hv (by decide) (by unfold WellFormed; decide +kernel)
  simp only [rung,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[9,5,19,2,4,0,8,10,6],by decide +kernel⟩
  · exact ⟨[3,11,25,0,4,2,6,10,8],by decide +kernel⟩
  · exact ⟨[1,17,31,0,2,4,6,8,10],by decide +kernel⟩
  · exact ⟨[21,31,17,6,8,10,0,2,4],by decide +kernel⟩
  · exact ⟨[23,25,11,6,10,8,0,4,2],by decide +kernel⟩
  · exact ⟨[29,19,5,8,10,6,2,4,0],by decide +kernel⟩

end Board
end Chroma
end

/- TopChart -/
section
/-! Transfer checked assignments at a port to the actual graph. -/
namespace Chroma.Board
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {v p : ℕ → V} {P : Board} {idx x k l m : ℕ} {z : V} {btop : Bool}

theorem HasWord.port_lift (hw : P.HasWord idx x)
    (hs : (P.withCode idx x).PortSolved btop k (armRep l) (armRep m)) :
    P.PortSolved btop k l m := by
  obtain ⟨f,r,a,b,d,hr,he,ha,hL,hR⟩ := hs
  refine ⟨f,r,a,b,d,hr,?_,ha,armFit_rep.mp hL,armFit_rep.mp hR⟩
  intro j hj h₁ h₂
  apply armFit_rep.mp
  rw [hw j hj]
  exact he j hj h₁ h₂

namespace Chart
variable (h : P.Chart R v p)
include h

/-- Realize a split assignment for a specified internal point. -/
theorem port_of_split {L M : List V} (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hk : k < 3*P.size) (ht : R.path (v (k/3)) (p k) = L ++ z :: M)
    (hs : P.PortSolved btop k L.length M.length) : G.PortAssignment z (portHue btop) := by
  obtain ⟨f,r,a,b,d,hr,he,ha,hL,hR⟩ := hs
  let F := f ∘ Function.invFunOn v (↑(range P.size) : Set ℕ)
  let W := Function.invFunOn (fun j => (v (j/3),p j)) (↑(range (3*P.size)) : Set ℕ)
  let Q := fun u t => r (W (u,t))
  have hF : ∀ i < P.size, F (v i) = f i :=
    fun _ hi => congrArg f (h.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have hQ : ∀ j < 3*P.size, Q (v (j/3)) (p j) = r j :=
    fun _ hj => congrArg r (h.exits_inj.leftInvOn_invFunOn (mem_range.mpr hj))
  have hx := h.joint (i := k/3) (by omega)
  have q := R.arm hx (h.port_mem hk)
  have qL := R.head hx (h.port_mem hk)
  have qR := h.back k hk
  rw [ht,h.dst k hk] at q
  rw [ht,Frame.splitArm_head] at qL
  rw [Frame.Routes.back,ht,Frame.splitArm_last] at qR
  refine q.port_of_split (f := F) (r := Q) (a := a) (b := b) (d := d) hl hn ?_ ?_ ha ?_ ?_
  · intro u hu
    rw [← h.verts] at hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    replace hi := mem_range.mp hi
    have e (j : ℕ) (hj : j < 3) : Q (v i) (p (3*i+j)) = r (3*i+j) := by
      have t := hQ (3*i+j) (by omega)
      rwa [show (3*i+j)/3 = i by omega] at t
    rw [h.row i hi,image_insert,image_insert,image_singleton,e 1 (by decide),e 2 (by decide),
      show Q (v i) (p (3*i)) = r (3*i) from e 0 (by decide)]
    exact hr i hi
  · intro u w s g hz
    obtain ⟨j,hj,hu,hp,hw,hb,hs⟩ := h.arm_index g
    have haway : z ∉ R.path (v (j/3)) (p j) := by rw [hu,hp,(R.of_arm g).2]; exact hz
    have hhere : z ∈ R.path (v (k/3)) (p k) := by rw [ht]; simp
    have h₁ : j ≠ k := fun eq => haway (eq.symm ▸ hhere)
    have h₂ : j ≠ P.mate k := by
      intro eq
      rw [eq,h.path_mate hk] at haway
      exact haway (List.mem_reverse.mpr hhere)
    have hj' := h.bound j hj
    have t := he j hj h₁ h₂
    rw [← hF (j/3) (by omega),← hQ j hj,← hF (P.mate j/3) (by omega),← hQ _ hj',
      hu,hp,hw,hb,hs] at t
    exact t
  · rw [qL,hF _ (by omega),hQ k hk]
    exact hL
  · have hk' := h.bound k hk
    rw [qR,hF _ (by omega),hQ _ hk']
    exact hR

theorem port_of_word (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hw : P.HasWord idx x) (hs : (P.withCode idx x).PortAll btop)
    (hk : k < 3*P.size) (hz : z ∈ R.path (v (k/3)) (p k)) : G.PortAssignment z (portHue btop) := by
  have oriented (j : ℕ) (hj : j < 3*P.size) (ho : j < P.mate j)
      (he : z ∈ R.path (v (j/3)) (p j)) : G.PortAssignment z (portHue btop) := by
    obtain ⟨L,M,ht⟩ := List.append_of_mem he
    have eq : P.span j = L.length + 1 + M.length := by
      rw [← h.width j hj,Frame.Routes.width,ht,List.length_append,List.length_cons]
      omega
    have hh : armRep (armRep L.length + 1 + armRep M.length) = (P.withCode idx x).span j := by
      rw [split_rep,← eq,hw j hj]
      rfl
    exact h.port_of_split hl hn hj ht
      (hw.port_lift (hs j hj ho _ (armRep_lt _) _ (armRep_lt _) hh))
  rcases lt_trichotomy k (P.mate k) with he|he|he
  · exact oriented k hk he hz
  · exact (h.mate_ne hk (congrArg (fun j => j/3) he.symm)).elim
  · refine oriented (P.mate k) (h.bound k hk) ?_ ?_
    · rw [h.mate_mate hk]
      exact he
    · rw [h.path_mate hk]
      exact List.mem_reverse.mpr hz

theorem portAll_of_word (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hw : P.HasWord idx x) (hs : (P.withCode idx x).PortAll btop) :
    ∀ z ∈ G.verts, (G.nb z).card ≤ 2 → G.PortAssignment z (portHue btop) := by
  intro z hz hd
  have hne : z ∉ G.joints := fun he => by have := Frame.mem_joints.mp he; omega
  obtain ⟨u,w,s,q,hz'⟩ := (Frame.joint_or_arm hl hn hj hz).resolve_left hne
  obtain ⟨k,hk,hu,ha⟩ := h.port_exists q.left_joint q.head_mem
  apply h.port_of_word hl hn hw hs hk
  rw [hu,ha,(R.of_arm q).2]
  exact hz'


end Chart

theorem Among.portAll {xs : List ℕ} (h : Among R P idx xs)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hs : ∀ x ∈ xs, (P.withCode idx x).PortAll btop) :
    ∀ z ∈ G.verts, (G.nb z).card ≤ 2 → G.PortAssignment z (portHue btop) := by
  obtain ⟨x,hx,w,⟨v,p,h⟩,hw⟩ := h
  exact h.portAll_of_word hl hn hj hw (hs x hx)

theorem Among.topRootAll {xs : List ℕ} (h : Among R P idx xs)
    (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) (hj : G.joints.Nonempty)
    (hs : ∀ x ∈ xs, (P.withCode idx x).PortAll true) : G.TopRootAll := by
  intro z hz hd
  exact Frame.PortAssignment.topRoot (h.portAll hl hn hj hs z hz hd.le) hd

end Chroma.Board
end

/- TopTable -/
section
/-! Certificates for the top-coloured ports of the special boards. -/
namespace Chroma.Board

theorem top_four : ∀ x ∈ fourShort, (tetra.withCode tetraIndex x).PortAll true := by
  exact portTable_sound
    [(340,[(8,1773292238099),(16,4073253510419),(32,203148243207),(40,4262496308487)]),
     (1105,[(0,2577842058515),(16,215183793171),(32,151356978195),(64,4312173643527)]),
     (1285,[(0,2238816465171),(8,553613800467),(40,827811175443),(64,3365130212115)])]
    (by decide +kernel)

theorem top_rung : ∀ x ∈ rung, (prism.withCode prismIndex x).PortAll true := by
  exact portTable_sound
    [(96,[(18,1572344725640451),(21,10651777138922779),(23,1572344721446171),(22,1572344721446147),
      (32,4928405700232403)]),
     (516,[(8,1572352168957715),(42,1290868265193751),(45,2514640547815691),(47,1290867996758283),
      (46,1290867996758295)]),
     (2049,[(0,1643774438481171),(66,10432768263099415),(69,16643067890426891),(71,10432751083230219),
      (70,10432751083230231)]),
     (6144,[(66,5821429079496455),(69,12125694085867779),(71,11562744132446467),(70,11562744132446491),
      (80,10968458093631783)]),
     (16896,[(42,12194156197027079),(45,2918125475797251),(47,2913727429286147),(46,2913727429286183),
      (88,17477566393014535)]),
     (65568,[(18,850838339046675),(21,10858987430091031),(23,10858918710614295),(22,10858918710614307),
      (112,17720850520553747)])]
    (by decide +kernel)

theorem top_two : ∀ x ∈ twoShort, (tetra.withCode tetraIndex x).PortAll true := by
  exact portTable_sound
    [(5,[(0,3317314624515),(8,1155177657363)]),
     (17,[(0,1220699501571),(16,3522375719955)]),
     (20,[(8,403466105091),(16,3785155153155)]),
     (65,[(0,3320403729411),(32,1164973454355)]),
     (68,[(8,1429971678483),(32,341396697351)]),
     (257,[(0,1426329449475),(40,4141379492883)]),
     (272,[(16,3526385474835),(40,4197197286663)]),
     (320,[(32,1164151371031),(40,4141161389335)]),
     (1028,[(8,1399906906371),(64,4188941325075)]),
     (1040,[(16,1602240122115),(64,4256385730311)]),
     (1088,[(32,288783349015),(64,4174982682391)]),
     (1280,[(40,829942930711),(64,3363032536855)])]
    (by decide +kernel)

theorem top_twin : ∀ x ∈ twinBad, (twin.withCode twinIndex x).PortAll true := by
  exact portTable_sound
    [(69892,[(8,4521450450441235),(32,4556497482118163),(56,4593618783814663),(88,17134055109496579)]),
     (70404,[(8,4521450450441235),(34,4538905296073747),(39,4538887709291559),(36,4556479895335955),
      (38,4538887709291539),(56,4593618783814663),(88,17134055109496579)])]
    (by decide +kernel)

end Chroma.Board
end

/- ThetaTop -/
section
/-! At the distinguished port of a theta use the top hue. Starting
from either joint, alternate hue two with the joint hue up to the port.
The remaining arms alternate the two joint hues. -/
namespace Chroma.Frame.Routes
open Finset

private def thetaExit (n : ℕ) : Hue := if n = 0 then topHue else 2

private theorem thetaCut (n : ℕ) :
    (∃ b, ArmFit n 1 (thetaExit n) topHue b) ∧
    (∃ d, ArmFit n topHue d 0 (thetaExit n)) := by
  by_cases hz : n = 0
  · subst n
    exact ⟨⟨1,by decide⟩,⟨0,by decide⟩⟩
  unfold thetaExit
  rw [ite_eq_right hz]
  by_cases h : n % 2 = 0
  · exact ⟨⟨1,ArmFit.extend_even (by decide) (by omega) h⟩,
      ⟨0,ArmFit.extend_even (by decide) (by omega) h⟩⟩
  exact ⟨⟨2,ArmFit.extend_odd (by decide) (by omega)⟩,
    ⟨2,ArmFit.extend_odd (by decide) (by omega)⟩⟩

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)

private theorem other_exit {u a : V} (hu : u ∈ G.joints) (ha : a ∈ G.nb u) :
    ∃ w ∈ G.nb u, w ≠ a := by
  have h : 0 < ((G.nb u).erase a).card := by
    rw [card_erase_of_mem ha,mem_joints.mp hu]
    decide
  obtain ⟨w,hw⟩ := card_pos.mp h
  exact ⟨w,(mem_erase.mp hw).2,(mem_erase.mp hw).1⟩

theorem theta_topRootAll (hl : G.Linked 2) (hs : 3 ≤ G.verts.card) (ht : R.Theta) :
    G.TopRootAll := by
  intro v hv hd
  have hn : G.joints.Nonempty := card_pos.mp (by rw [ht.1]; decide)
  have hne : v ∉ G.joints := fun e => by have := mem_joints.mp e; omega
  obtain ⟨x,y,s,p,hv'⟩ := (joint_or_arm hl hs hn hv).resolve_left hne
  obtain ⟨l,m,rfl⟩ := List.append_of_mem hv'
  have hj := R.theta_pair ht p
  have hu := p.head_mem
  have hw := p.reverse.head_mem
  rw [splitArm_head] at hu
  rw [splitArm_last] at hw
  let f : V → Hue := fun z => if z = x then 1 else 0
  let r : V → V → Hue := fun z t => if z = x then
    (if t = l.headD v then thetaExit l.length else 0) else
    (if t = m.reverse.headD v then thetaExit m.length else 1)
  have fx : f x = 1 := ite_eq_left rfl
  have fy : f y = 0 := ite_eq_right p.ne.symm
  have rx (t : V) : r x t = (if t = l.headD v then thetaExit l.length else 0) :=
    ite_eq_left rfl
  have ry (t : V) : r y t = (if t = m.reverse.headD v then thetaExit m.length else 1) :=
    ite_eq_right p.ne.symm
  have side {s : List V} (q : G.Arm x y s) (he : v ∉ s) :
      ArmFit s.length (f x) (r x (s.headD y)) (f y) (r y (s.reverse.headD x)) := by
    have hL : s.headD y ≠ l.headD v := by
      intro h
      have eq := (q.unique p (h.trans (splitArm_head l m v y).symm)).2
      exact he (eq.symm ▸ hv')
    have hR : s.reverse.headD x ≠ m.reverse.headD v := by
      intro h
      have eq := (q.reverse.unique p.reverse (h.trans (splitArm_last l m v x).symm)).2
      exact he (List.mem_reverse.mp (eq.symm ▸ List.mem_reverse.mpr hv'))
    rw [fx,fy,rx,ry,ite_eq_right hL,ite_eq_right hR]
    by_cases hz : s.length = 0
    · rw [hz]; decide
    exact ArmFit.extend_even (by decide) (by omega) (R.theta_even ht q)
  obtain ⟨b,hb⟩ := (thetaCut l.length).1
  obtain ⟨d,hd'⟩ := (thetaCut m.length).2
  apply PortAssignment.topRoot _ hd
  refine p.port_of_split (f := f) (r := r) (a := topHue) (b := b) (d := d)
    hl hs ?_ ?_ rfl ?_ ?_
  · intro z hz
    rw [hj,mem_insert,mem_singleton] at hz
    rcases hz with h | h <;> subst z
    · rw [image_congr (fun t _ => rx t)]
      exact pair_sight _ ⟨_,hu,rfl⟩ (other_exit p.left_joint hu)
        (by unfold thetaExit; split <;> decide)
    · rw [image_congr (fun t _ => ry t)]
      exact pair_sight _ ⟨_,hw,rfl⟩ (other_exit p.right_joint hw)
        (by unfold thetaExit; split <;> decide)
  · intro u w s q he
    rcases pair_sides hj q with ⟨h,k⟩ | ⟨h,k⟩ <;> subst u <;> subst w
    · exact side q he
    · have hq := (side q.reverse (fun e => he (List.mem_reverse.mp e))).symm
      rw [List.length_reverse,List.reverse_reverse] at hq
      exact hq
  · rw [fx,rx,ite_eq_left rfl]
    exact hb
  · rw [fy,ry,ite_eq_left rfl]
    exact hd'

end Chroma.Frame.Routes
end

/- TwinRecover -/
section
namespace Chroma
open Finset

/-- In order, the four holes on ad, cd, de, be, then the six joints a to f. -/
def tenTwin : Table :=
  [[4,7],[6,7],[7,8],[5,8],[0,6,9],[3,8,9],[1,4,9],[0,1,2],[2,3,5],[4,5,6]]

namespace Board
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem twin_of_short (h : InstanceOf R twin twinIndex 69892) (hl : G.Linked 2) :
    G.Has tenTwin := by
  apply ShortLift.has h hl (by decide) (by unfold WellFormed; decide +kernel)
  exact ⟨[3,15,23,9,0,2,4,6,8,10],by decide +kernel⟩

theorem quad_of_twin (h : Among R twin twinIndex twinBad) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) (hb : G.holes < 6) : G.Has tenTwin := by
  obtain ⟨x,hx,hi⟩ := h
  rw [twinBad,List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact twin_of_short hi hl
  obtain ⟨w,⟨v,p,ch⟩,hw⟩ := hi
  have hj : G.joints.Nonempty := ⟨v 0,ch.joint (show 0 < 6 by decide)⟩
  have he := ch.le_holes_of_word hl hn hj hw
  have hs : (∑ k ∈ range (3*twin.size), bitPair 70404 (dataIx twinIndex k)) = 12 :=
    by decide +kernel
  change (∑ k ∈ range (3*twin.size), bitPair 70404 (dataIx twinIndex k)) ≤ 2*G.holes at he
  omega

end Board
end Chroma
end

/- FrontPair -/
section
/-! Two independent ports of top hue, or a top port and a finite port.
Permutations of the finite colours preserve a prescribed state. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x y : V} {c : V → Hue} {s t u : Hue}

def BothTop (G : Frame V) (x y : V) : Prop :=
  ∀ s t : Hue, s ≠ topHue → t ≠ topHue →
    ∃ c, G.BiRooted c x y s t ∧ c x = topHue ∧ c y = topHue

def TopSoft (G : Frame V) (x y : V) : Prop :=
  ∀ s t u : Hue, s ≠ topHue → t ≠ topHue → u ≠ topHue → u ≠ t →
    ∃ c, G.BiRooted c x y s t ∧ c x = topHue ∧ c y = u

private theorem at_top_two (hv : G.Valid c) (hc : c x = topHue) (hd : (G.nb x).card = 2) :
    ∃ a b : Hue, a ≠ b ∧ a ≠ topHue ∧ b ≠ topHue ∧ G.Front c x a ∧ G.Front c x b := by
  obtain ⟨a,b,hab,ha,hb⟩ := two_allow hv x
  exact ⟨a,b,hab,fun e => ha.1 (hc.trans e.symm),fun e => hb.1 (hc.trans e.symm),
    ⟨ha.1,by rw [ite_eq_left hd]; exact ha.2 hd⟩,⟨hb.1,by rw [ite_eq_left hd]; exact hb.2 hd⟩⟩

/-- A prescribed finite port colour and a different finite colour at
another marked vertex can be imposed simultaneously. -/
theorem TopRoot.with_finite (hr : G.TopRoot x) (hy : y ∈ G.verts) (hne : y ≠ x)
    (hd : (G.nb y).card ≤ 2) (hs : s ≠ topHue) (ht : t ≠ topHue) (hst : s ≠ t) :
    ∃ c, G.Rooted c x s ∧ c x = topHue ∧ c y = t := by
  have hx := hr.degree
  obtain ⟨c,_,_,hc,hp,_,ha⟩ := hr
  have hcy := ((ha y hy hne).front_top hd).1
  have hv : G.Valid c := by
    refine ⟨hp, fun z hz he => ?_⟩
    have h := ha z hz (by rintro rfl; omega)
    rwa [Local,ite_eq_left he] at h
  obtain ⟨a,b,hab,ha',hb',fa,fb⟩ := at_top_two hv hc hx
  obtain ⟨u,hu,huy,hf⟩ : ∃ u, u ≠ topHue ∧ u ≠ c y ∧ G.Front c x u := by
    by_cases he : a = c y
    · exact ⟨b,hb',fun e => hab (he.trans e.symm),fb⟩
    · exact ⟨a,ha',he,fa⟩
  obtain ⟨e,he,hu',hy'⟩ := move_finite_pair hu hcy hs ht huy hst
  have h : G.Rooted c x u := ⟨hp,hf,ha⟩
  exact ⟨e ∘ c,hu' ▸ h.permute e he,by rw [Function.comp_apply,hc,he],hy'⟩

private theorem two_overlap : ∀ a b u v : Hue, a ≠ b → u ≠ v →
    a ≠ topHue → b ≠ topHue → u ≠ topHue → v ≠ topHue →
    a = u ∨ a = v ∨ b = u ∨ b = v := by decide +kernel

theorem bothTop_of_proper (hp : G.Proper c) (hc : c x = topHue) (hd : c y = topHue)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2)
    (hr : ∀ z ∈ G.verts, z ≠ x → z ≠ y → G.Local c z) : G.BothTop x y := by
  have hv : G.Valid c := by
    refine ⟨hp, fun z hz he => ?_⟩
    have h := hr z hz (by rintro rfl; omega) (by rintro rfl; omega)
    rwa [Local,ite_eq_left he] at h
  obtain ⟨a,b,hab,ha,hb,fa,fb⟩ := at_top_two hv hc hx
  obtain ⟨u,v,huv,hu,hv',fu,fv⟩ := at_top_two hv hd hy
  intro s t hs ht
  have use (i j : Hue) (fi : G.Front c x i) (fj : G.Front c y j)
      (e : Equiv.Perm Hue) (he : e topHue = topHue) (hi : e i = s) (hj : e j = t) :
      ∃ f, G.BiRooted f x y s t ∧ f x = topHue ∧ f y = topHue := by
    have h : G.BiRooted c x y i j := ⟨hp,fi,fj,hr⟩
    have h' := h.permute e he
    rw [hi,hj] at h'
    exact ⟨e ∘ c,h',by rw [Function.comp_apply,hc,he],by rw [Function.comp_apply,hd,he]⟩
  by_cases he : s = t
  · obtain ⟨i,hi,fi,gi⟩ : ∃ i, i ≠ topHue ∧ G.Front c x i ∧ G.Front c y i := by
      rcases two_overlap a b u v hab huv ha hb hu hv' with h|h|h|h
      · exact ⟨a,ha,fa,h.symm ▸ fu⟩
      · exact ⟨a,ha,fa,h.symm ▸ fv⟩
      · exact ⟨b,hb,fb,h.symm ▸ fu⟩
      · exact ⟨b,hb,fb,h.symm ▸ fv⟩
    exact use i i fi gi (Equiv.swap i s) (Equiv.swap_apply_of_ne_of_ne hi.symm hs.symm)
      (Equiv.swap_apply_left _ _) ((Equiv.swap_apply_left _ _).trans he)
  obtain ⟨i,hi,hiu,fi⟩ : ∃ i, i ≠ topHue ∧ i ≠ u ∧ G.Front c x i := by
    by_cases h : a = u
    · exact ⟨b,hb,fun e => hab (h.trans e.symm),fb⟩
    · exact ⟨a,ha,h,fa⟩
  obtain ⟨e,he',hi',hu'⟩ := move_finite_pair hi hu hs ht hiu he
  exact use i u fi fu e he' hi' hu'

end Chroma.Frame
end

/- SmallMarks -/
section
namespace Chroma
open Finset Board

def threeRing : Table := [[1,2],[0,2],[0,1]]

/-- The joints 4,5 are adjacent. Each remaining arm contains two marks. -/
def sixTheta : Table := [[1,4],[0,5],[3,4],[2,5],[0,2,5],[1,3,4]]

namespace Frame

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {x y a b : V} {l : List V}

theorem Circle.holes_len (p : G.Circle l) (hv : l.toFinset = G.verts) :
    G.holes = l.length := by
  have hd (x : V) (hx : x ∈ l.toFinset) : 3 - (G.nb x).card = 1 := by
    rw [p.degree (List.mem_toFinset.mp hx)]
  rw [holes,← hv,sum_congr rfl hd,sum_const,smul_eq_mul,mul_one,List.toFinset_card_of_nodup p.nodup]

theorem OddRing.holes_odd (h : G.OddRing) : Odd G.holes := by
  obtain ⟨l,p,hv,ho⟩ := h
  rw [p.holes_len hv]
  exact ho

theorem OddRing.of_three (h : G.OddRing) (hh : G.holes = 3) : G.Has threeRing := by
  obtain ⟨l,p,hv,_⟩ := h
  have hc := (p.holes_len hv).symm.trans hh
  have hn : G.verts.card = 3 := by
    rw [← hv,List.toFinset_card_of_nodup p.nodup,hc]
  obtain ⟨x,a,t,rfl,_,_,hp,hx⟩ := p
  simp only [List.length_cons] at hc
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
  rw [Line,Line] at hp
  let f := fun i : ℕ => ([x,a,b][i]?).getD x
  have he : G.verts = (range threeRing.length).image f := by
    rw [← hv,show range threeRing.length = {0,1,2} by decide,
      image_insert,image_insert,image_singleton,List.toFinset_cons,List.toFinset_cons,
      List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
    rfl
  refine ⟨f,he,card_image_iff.mp (by rw [← he,hn,card_range]; rfl),?_⟩
  intro i hi
  change i < 3 at hi
  interval_cases i
  · rw [show typed threeRing 0 = {1,2} by decide,image_insert,image_singleton]
    exact hx
  · rw [show typed threeRing 1 = {0,2} by decide,image_insert,image_singleton]
    exact hp.2.1
  · rw [show typed threeRing 2 = {0,1} by decide,image_insert,image_singleton]
    exact hp.2.2.2.2.1.trans (pair_comm _ _)

private def thetaBoard (m n : ℕ) : Board :=
  ⟨2,fun i => ([3,4,5,0,1,2][i]?).getD 0,fun i => ([0,m,n,0,m,n][i]?).getD 0⟩

private theorem theta_occurs (ht : R.Theta) (hj : G.joints = {x,y})
    (hx : G.nb x = {y,a,b}) : (thetaBoard (R.width x a) (R.width x b)).Occurs R := by
  have hy : y ∈ G.nb x := by rw [hx]; simp
  have ha : a ∈ G.nb x := by rw [hx]; simp
  have hb : b ∈ G.nb x := by rw [hx]; simp
  have hj' := hj.trans (pair_comm _ _)
  have hy' := G.symm hy
  have hz := (R.pair_zero hj hy).mpr rfl
  have hz' := (R.pair_zero hj' hy').mpr rfl
  have hb₀ : R.back x y = x := by rw [Routes.back,List.length_eq_zero_iff.mp hz]; rfl
  have hb₁ : R.back y x = y := by rw [Routes.back,List.length_eq_zero_iff.mp hz']; rfl
  have hye : G.nb y = {x,R.back x a,R.back x b} := by
    rw [← R.pair_back_image hj',hx,image_insert,image_insert,image_singleton,hb₀]
  obtain ⟨ha',ea,wa⟩ := R.pair_back hj ha
  obtain ⟨hb',eb,wb⟩ := R.pair_back hj hb
  let v := fun i : ℕ => if i = 0 then x else y
  let p := fun i : ℕ => ([y,a,b,x,R.back x a,R.back x b][i]?).getD x
  have hv : (range 2).image v = G.joints := by
    rw [show range 2 = {0,1} by decide,image_insert,image_singleton,hj]
    rfl
  have hi : Set.InjOn v (↑(range 2) : Set ℕ) := card_image_iff.mp (by rw [hv,ht.1,card_range])
  refine ⟨v,p,hv,hi,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact hx
    · exact hye
  · change ∀ k < 6, ([3,4,5,0,1,2][k]?).getD 0 < 6
    decide
  · intro k hk
    change k < 6 at hk
    interval_cases k <;> simp [thetaBoard,v,p]
    · exact R.pair_dst (x := x) (y := y) (a := y) hj hy
    · exact R.pair_dst (x := x) (y := y) (a := a) hj ha
    · exact R.pair_dst (x := x) (y := y) (a := b) hj hb
    · exact R.pair_dst (x := y) (y := x) (a := x) hj' hy'
    · exact R.pair_dst (x := y) (y := x) (a := R.back x a) hj' ha'
    · exact R.pair_dst (x := y) (y := x) (a := R.back x b) hj' hb'
  · intro k hk
    change k < 6 at hk
    interval_cases k
    · exact hb₀
    · rfl
    · rfl
    · exact hb₁
    · exact ea
    · exact eb
  · intro k hk
    change k < 6 at hk
    interval_cases k
    · exact hz
    · rfl
    · rfl
    · exact hz'
    · exact wa
    · exact wb

theorem six_of_theta (ht : R.Theta) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hh : G.holes = 4) : G.Has sixTheta := by
  obtain ⟨x,y,_,hj⟩ := card_eq_two.mp ht.1
  obtain ⟨hy,he⟩ := R.theta_out ht hj
  have hx : x ∈ G.joints := by rw [hj]; simp
  have hc : ((G.nb x).erase y).card = 2 := by rw [card_erase_of_mem hy,mem_joints.mp hx]
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp hc
  have ha : a ∈ (G.nb x).erase y := by rw [hab]; simp
  have hb : b ∈ (G.nb x).erase y := by rw [hab]; simp
  have hw (z : V) (hz : z ∈ (G.nb x).erase y) : 2 ≤ R.width x z := by
    obtain ⟨hz,h⟩ := mem_erase.mp hz
    have h0 := (R.pair_zero hj h).not.mpr hz
    have := Nat.even_iff.mp (he _ h)
    omega
  have ho := theta_occurs ht hj (show G.nb x = {y,a,b} by rw [← hab,insert_erase hy])
  have hsum : 2*G.holes = ∑ k ∈ range 6, (thetaBoard (R.width x a) (R.width x b)).span k := by
    obtain ⟨v,p,ch⟩ := ho
    exact ch.holes hl hn ⟨x,hx⟩
  simp only [sum_range_succ,sum_range_zero] at hsum
  change 2*G.holes = 0+0+R.width x a+R.width x b+0+R.width x a+R.width x b at hsum
  have := hw a ha
  have := hw b hb
  rw [show R.width x a = 2 by omega,show R.width x b = 2 by omega] at ho
  have hv : G.verts.card = sixTheta.length := by
    rw [hl.card_eq_holes_add_joints hn,hh,ht.1]
    rfl
  apply PairLift.has ho hl hv (by decide) (by unfold WellFormed; decide +kernel)
  exact ⟨[3,9,5,11,0,2],by decide +kernel⟩

theorem Listed.of_three_marks (h : G.Listed) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hh : G.holes = 3) : G.Has threeRing ∨ G.Has nineRung := by
  rcases h with hs|⟨R,(ht|ht|ht|ht)|ht⟩
  · exact .inl (hs.of_three hh)
  · have := (R.theta_holes ht hl hn).1
    omega
  · have := holes_four ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))
    omega
  · exact .inr (nine_of_rung ht hl hn (by omega))
  · have := holes_twin ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))
    omega
  · have := holes_two ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))
    omega

theorem Listed.of_four_marks (h : G.Listed) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card)
    (hh : G.holes = 4) : G.Has sixTheta ∨ G.Has eightQuad ∨ G.Has tenTwin := by
  rcases h with hs|⟨R,(ht|ht|ht|ht)|ht⟩
  · have := Nat.odd_iff.mp hs.holes_odd
    omega
  · exact .inl (six_of_theta ht hl hn hh)
  · exact .inr (.inl (quad_of_four ht hl hn))
  · have := Nat.odd_iff.mp (holes_rung_odd ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide)))
    omega
  · exact .inr (.inr (quad_of_twin ht hl hn (by omega)))
  · have := holes_two ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))
    omega

end Frame
end Chroma
end

/- TopBlocks -/
section
/-! In a connected uncolourable marked frame whose blocks are classified,
deleting a marked vertex succeeds exactly outside singleton blocks. -/
namespace Chroma.Frame
open Finset Board

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T : Finset V} {x y : V}

theorem Special.topRootAll (h : Special R) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) :
    G.TopRootAll := by
  rcases h with ht|ht|ht|ht
  · exact R.theta_topRootAll hl hn ht
  · exact ht.topRootAll hl hn (card_pos.mp (by rw [board_joint_count ht]; decide)) top_four
  · exact ht.topRootAll hl hn (card_pos.mp (by rw [board_joint_count ht]; decide)) top_rung
  · exact ht.topRootAll hl hn (card_pos.mp (by rw [board_joint_count ht]; decide)) top_twin

theorem Listed.topRootAll (h : G.Listed) (hl : G.Linked 2) (hn : 3 ≤ G.verts.card) :
    G.TopRootAll := by
  rcases h with ho|⟨r,hs|ht⟩
  · exact fun _ hx _ => ho.topRoot hx
  · exact hs.topRootAll hl hn
  · exact ht.topRootAll hl hn (card_pos.mp (by rw [board_joint_count ht]; decide)) top_two

theorem Shade.topRoot_of_block (p : G.Shade) (hl : G.Linked 1) (hb : ¬ G.Filled)
    (ht : G.Block T) (hc : 1 < T.card) (hx : x ∈ T) (hd : (G.nb x).card ≤ 2) :
    G.TopRoot x := by
  have hm : x ∈ (G.restrict T).verts := mem_inter.mpr ⟨ht.2.1 hx,hx⟩
  have hn := ht.three hc
  have h₂ := ht.2.2.1
  have he : ((G.restrict T).nb x).card = 2 :=
    Nat.le_antisymm ((card_le_card (G.restrict_sub T x)).trans hd) (h₂.degree (by omega) hm)
  exact hl.topRoot_of_block p.live ht hx hd ((p.bad_block hl hb ht hc).topRootAll h₂ hn x hm he)

theorem Shade.filled_erase_of_block (p : G.Shade) (hl : G.Linked 1) (hb : ¬ G.Filled)
    (ht : G.Block T) (hc : 1 < T.card) (hx : x ∈ T) (hd : (G.nb x).card ≤ 2) :
    (G.restrict (G.verts.erase x)).Filled :=
  (p.topRoot_of_block hl hb ht hc hx hd).filled_erase

theorem Shade.singleton_of_bad_erase (p : G.Shade) (hl : G.Linked 1) (hb : ¬ G.Filled)
    (hx : x ∈ G.verts) (hd : (G.nb x).card ≤ 2)
    (he : ¬ (G.restrict (G.verts.erase x)).Filled) : G.Block {x} := by
  obtain ⟨T,⟨ht,hm⟩,_⟩ := G.unique_block hx
  have hc : ¬ 1 < T.card := fun h => he (p.filled_erase_of_block hl hb ht h hm hd)
  have := card_pos.mpr ht.1
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  obtain rfl := mem_singleton.mp hm
  exact ht

/-- Deleting the far endpoint of a bridge isolates the near shore. -/
theorem Bridge.filled_of_filled_erase (h : G.Bridge S x y)
    (hf : (G.restrict (G.verts.erase y)).Filled) : (G.restrict S).Filled := by
  have hs : S ⊆ G.verts.erase y := fun u hu => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp h.dst).2 (e ▸ hu),h.sub hu⟩
  have hn (u : V) (hu : u ∈ S) :
      (G.restrict S).nb u = (G.restrict (G.verts.erase y)).nb u := by
    ext w
    rw [G.restrict_mem,G.restrict_mem]
    refine ⟨fun he => ⟨hs hu,he.2.1,hs he.2.2⟩,fun he => ⟨hu,he.2.1,?_⟩⟩
    by_contra hw
    exact (mem_erase.mp he.2.2).1 (h.only hu hw he.2.1).2
  obtain ⟨c,hp,ha⟩ := hf
  refine ⟨c,?_,?_⟩
  · intro u w he
    have hu := (G.restrict_mem.mp he).1
    exact hp (hn u hu ▸ he)
  · intro u hu
    rw [hn u (mem_inter.mp hu).2]
    exact ha u (mem_inter.mpr ⟨(mem_inter.mp hu).1,hs (mem_inter.mp hu).2⟩)

theorem Shade.filled_erase_iff (p : G.Shade) (hl : G.Linked 1) (hb : ¬ G.Filled)
    (hd : (G.nb x).card = 2) :
    (G.restrict (G.verts.erase x)).Filled ↔ ¬ G.Block {x} := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.nb x).card by omega)
  constructor
  · intro hf ht
    obtain ⟨S,h⟩ := hl.bridge_of_exit ht (mem_singleton_self x) hy
      (fun e => G.ne hy (mem_singleton.mp e).symm)
    exact h.swap.not_filled hl p.live hb (h.swap.filled_of_filled_erase hf)
  · exact fun hn => by_contra fun he => hn (p.singleton_of_bad_erase hl hb (G.src hy) hd.le he)

end Chroma.Frame
end

/- RestoreFront -/
section
/-! Restore one port as a vertex of top hue while keeping the other
port open. This also covers adjacent ports. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V} {c : V → Hue} {t : Hue}

theorem minus_port (G : Frame V) (he : y ∈ G.nb x) : ((G.minus x).nb y).card ≤ 2 := by
  rw [G.minus_nb (G.ne he).symm,card_erase_of_mem (G.symm he)]
  have := G.bound y
  omega

theorem Rooted.restore_top (h : (G.minus x).Rooted c y t) (hne : x ≠ y)
    (hy : (G.nb y).card = 2) :
    ∃ d, d x = topHue ∧ (∀ u, u ≠ x → d u = c u) ∧ G.Proper d ∧ G.Front d y t ∧
      ∀ z ∈ G.verts, z ≠ x → z ≠ y → G.Local d z := by
  let d := Function.update c x topHue
  have dx : d x = topHue := Function.update_self _ _ _
  have da (u : V) (hu : u ≠ x) : d u = c u := Function.update_of_ne hu _ _
  have same (u : V) : ((G.minus x).nb u).image d = ((G.minus x).nb u).image c :=
    image_congr fun z hz => da z (minus_mem.mp hz).2.2
  have near {u : V} (he : x ∈ G.nb u) :
      (G.nb u).image d = insert topHue (((G.minus x).nb u).image c) := by
    have eq : G.nb u = insert x ((G.minus x).nb u) := by
      rw [G.minus_nb (G.ne he),insert_erase he]
    rw [eq,image_insert,dx,same]
  have touch {u : V} (he : x ∈ G.nb u) : c u ≠ topHue := by
    by_cases hu : u = y
    · subst u
      have hf := h.2.1.2
      rw [G.minus_nb hne.symm,card_erase_of_mem he,hy,ite_eq_right (by decide : 2-1 ≠ 2)] at hf
      exact hf.1
    have hm : u ∈ (G.minus x).verts := by
      rw [G.minus_verts]
      exact mem_erase.mpr ⟨G.ne he,G.src he⟩
    exact ((h.2.2 _ hm hu).front_top (G.minus_port (G.symm he))).1
  refine ⟨d,dx,da,?_,?_,?_⟩
  · intro u v he
    by_cases hu : u = x
    · subst u
      rw [dx,da v (G.ne he).symm]
      exact (touch (G.symm he)).symm
    by_cases hv : v = x
    · subst v
      rw [dx,da u hu]
      exact touch he
    rw [da u hu,da v hv]
    exact h.1 (minus_mem.mpr ⟨hu,he,hv⟩)
  · rw [Front,da y hne.symm,ite_eq_left hy]
    refine ⟨h.2.1.1,?_⟩
    have hf := h.2.1.2
    by_cases he : x ∈ G.nb y
    · have hd : ((G.minus x).nb y).card ≠ 2 := by
        rw [G.minus_nb hne.symm,card_erase_of_mem he,hy]; decide
      rw [ite_eq_right hd] at hf
      rw [near he]
      exact hf.2
    · have eq : (G.minus x).nb y = G.nb y := by
        rw [G.minus_nb hne.symm,erase_eq_of_notMem he]
      rw [ite_eq_left (eq ▸ hy)] at hf
      rw [← eq,same]
      exact hf
  · intro z hz hzx hzy
    have hl := h.2.2 z (by rw [G.minus_verts]; exact mem_erase.mpr ⟨hzx,hz⟩) hzy
    by_cases he : x ∈ G.nb z
    · have hm := G.minus_port (G.symm he)
      have hd : ((G.minus x).nb z).card ≠ 3 := by omega
      rw [Local,ite_eq_right hd] at hl
      rw [Local,near he,insert_idem,da z hzx]
      split
      · exact hl.2
      · exact hl
    · have eq : (G.minus x).nb z = G.nb z := by
        rw [G.minus_nb hzx,erase_eq_of_notMem he]
      rw [Local,← eq,same,da z hzx]
      exact hl

theorem bothTop_of_minus (h : (G.minus x).TopRoot y) (hne : x ≠ y)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2) : G.BothTop x y := by
  obtain ⟨c,t,_,hc,hr⟩ := h
  obtain ⟨d,dx,da,hp,_,hl⟩ := hr.restore_top hne hy
  exact bothTop_of_proper hp dx ((da y hne.symm).trans hc) hx hy hl

end Chroma.Frame
end

/- BridgePort -/
section
/-! A bridgeless graph with one degree-two vertex deleted has one of
its two former neighbours on each shore of every bridge. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T W : Finset V} {x y z : V}
  {a b : V → Hue} {u v : Hue}

/-- The distinguished set contains one marked vertex on each branch. -/
structure BranchMarks (G : Frame V) (W : Finset V) (y : V) : Prop where
  degree : ∀ q ∈ W, (G.nb q).card ≤ 2
  one : ∀ S z, G.Bridge S z y → ∃ q ∈ S, q ∈ W ∧ ∀ r ∈ S, r ∈ W → r = q

theorem BranchMarks.restrict (p : G.BranchMarks W y) (h : G.Bridge S y z) :
    (G.restrict S).BranchMarks W y :=
  ⟨fun q hq => (card_le_card (G.restrict_sub S q)).trans (p.degree q hq),
    fun T w ht => p.one T w (h.lift_left ht (mem_sdiff.mp ht.dst).2)⟩

theorem Linked.neighbor_in_bridge (hl : G.Linked 2) (h : (G.minus x).Bridge S y z) :
    ∃ q ∈ S, q ∈ G.nb x := by
  by_contra hn
  have hs : S ⊂ G.verts :=
    ⟨h.sub.trans inter_subset_left,
      fun e => (mem_sdiff.mp h.dst).2 (e (mem_inter.mp (mem_sdiff.mp h.dst).1).1)⟩
  have hc := hl _ hs ⟨y,h.src⟩
  have eq : G.cross S = (G.minus x).cross S := by
    refine sum_congr rfl ?_
    intro q hq
    have hq' : q ≠ x := (mem_erase.mp (mem_inter.mp (h.sub hq)).2).1
    have he : x ∉ G.nb q := fun e => hn ⟨q,hq,G.symm e⟩
    rw [G.minus_nb hq',erase_eq_of_notMem he]
  rw [eq,h.cross_eq_one] at hc
  contradiction

theorem Linked.branchMarks_minus (hl : G.Linked 2) (hd : (G.nb x).card = 2) (y : V) :
    (G.minus x).BranchMarks (G.nb x) y := by
  refine ⟨fun _ he => G.minus_port he,?_⟩
  intro S z h
  obtain ⟨q,hq,hq'⟩ := hl.neighbor_in_bridge h
  obtain ⟨w,hw,hw'⟩ := hl.neighbor_in_bridge h.swap
  have hws := (mem_sdiff.mp hw).2
  have hne : q ≠ w := fun e => hws (e ▸ hq)
  have heq : ({q,w} : Finset V) = G.nb x := eq_of_subset_of_card_le
    (insert_subset hq' (singleton_subset_iff.mpr hw')) (by rw [card_pair hne,hd])
  refine ⟨q,hq,hq',fun r hr he => ?_⟩
  rw [← heq,mem_insert,mem_singleton] at he
  exact he.resolve_right (fun e => hws (e ▸ hr))

/-- When the near endpoint is a singleton block and the whole graph is
bad, its far branch must send the top hue. -/
theorem Bridge.topRoot_of_singleton (h : G.Bridge S y z) (hl : G.Linked 1)
    (hp : G.BlocksLive) (hb : ¬ G.Filled) (ht : G.Block {y}) :
    (G.restrict (G.verts \ S)).TopRoot z := by
  have hm : (G.restrict {y}).Soft y := ht.softAll_of_one (card_singleton _) y
    (by rw [G.restrict_verts ht.2.1]; exact mem_singleton_self _)
    ((card_le_card ((G.restrict {y}).nb_sub y)).trans
      (by rw [G.restrict_verts ht.2.1,card_singleton]; decide))
  have hs := h.soft_of_block hl hp ht (mem_singleton_self _) hm
  obtain ⟨c,t,hf,hr⟩ := h.swap.live_of_blocks hl hp
  refine ⟨c,t,hf,?_,hr⟩
  by_contra hc
  exact hb (h.soft_soft hs ⟨c,t,hf,hc,hr⟩)

theorem Bridge.branch_colors (h : G.Bridge S y z) (hl : G.Linked 1)
    (hp : G.BlocksLive) (hb : ¬ G.Filled) (ht : G.Block {y}) (p : G.BranchMarks W y)
    (hu : u ≠ topHue) (hv : v ≠ topHue) (hne : u ≠ v) :
    ∃ c, (G.restrict (G.verts \ S)).Rooted c z u ∧ c z = topHue ∧
      ∀ q ∈ G.verts \ S, q ∈ W → c q = v := by
  have hr := h.topRoot_of_singleton hl hp hb ht
  obtain ⟨q,hq,hq',he⟩ := p.one _ z h.swap
  have hd := p.degree q hq'
  have hne' : q ≠ z := by
    rintro rfl
    have := h.swap.nb_card
    have := hr.degree
    omega
  obtain ⟨c,hc,hz,hv'⟩ := hr.with_finite (mem_inter.mpr ⟨(mem_sdiff.mp hq).1,hq⟩) hne'
    ((card_le_card (G.restrict_sub _ _)).trans hd) hu hv hne
  refine ⟨c,hc,hz,fun r hr hr' => ?_⟩
  rw [he r hr hr',hv']

end Chroma.Frame
end

/- KCLow -/
section
namespace Chroma.Frame
open Finset Board
variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V}

def ThreeFault (G : Frame V) : Prop :=
  G.verts.card = 1 ∨ G.Has threeRing ∨ G.Has nineRung

def FourFault (G : Frame V) : Prop :=
  G.Has sixTheta ∨ G.Has eightQuad ∨ G.Has tenTwin ∨
    ∃ S x y, G.Bridge S x y ∧ (G.restrict S).ThreeFault ∧ (G.restrict (G.verts \ S)).ThreeFault

theorem ThreeFault.size (h : G.ThreeFault) :
    G.verts.card = 1 ∨ G.verts.card = 3 ∨ G.verts.card = 9 := by
  rcases h with h|h|h
  · exact Or.inl h
  · exact .inr (.inl h.verts_card)
  · exact .inr (.inr h.verts_card)

theorem FourFault.size (h : G.FourFault) :
    G.verts.card ∈ ({2,4,6,8,10,12,18} : Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  rcases h with he|he|he|⟨S,x,y,he,hi,hj⟩
  · exact .inr (.inr (.inl he.verts_card))
  · exact .inr (.inr (.inr (.inl he.verts_card)))
  · exact .inr (.inr (.inr (.inr (.inl he.verts_card))))
  have h := hi.size
  have k := hj.size
  rw [G.restrict_verts he.sub] at h
  rw [G.restrict_verts sdiff_subset] at k
  have := card_sdiff_add_card_eq_card he.sub
  omega

theorem Shade.three (p : G.Shade) (hh : G.holes = 3) (hb : ¬ G.Filled) :
    G.ThreeFault := by
  have hl := p.p3.linked_two hh.le
  by_cases hc : G.verts.card = 1
  · exact .inl hc
  have ht := G.mass_holes
  have hn := hl.three_of_two (by omega)
  exact .inr ((p.kc hl hn p.p3 (by omega) hb).of_three_marks hl hn hh)

theorem Shade.four (p : G.Shade) (hl : G.Linked 1) (hh : G.holes = 4) (hb : ¬ G.Filled) :
    G.FourFault := by
  rcases p.p3.split_of_four hl hh.le with h | ⟨S,x,y,h,_,e,f⟩
  · have ht := G.mass_holes
    have hn := h.three_of_two (by omega)
    rcases (p.kc h hn p.p3 (by omega) hb).of_four_marks h hn hh with ha|ha|ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
  · refine .inr (.inr (.inr ⟨S,x,y,h,?_,?_⟩))
    · exact (p.restrict h.sub).three ((G.holes_restrict h.sub).trans e) (h.not_filled hl p.live hb)
    · exact (p.restrict h.swap.sub).three ((G.holes_restrict h.swap.sub).trans f)
        (h.swap.not_filled hl p.live hb)

theorem Linked.p3_of_three (h : G.Linked 3) : G.P3 :=
  fun S hs hn => (h S hs hn).trans (G.cross_le_boundary _)

theorem Linked.three_shore (h : G.Linked 3) (kc : G.Below) (hc : G.Cubic)
    (hs : S ⊂ G.verts) (he : G.cross S = 3) :
    (G.restrict S).Filled ∨ (G.restrict S).ThreeFault := by
  by_cases hb : (G.restrict S).Filled
  · exact .inl hb
  exact .inr ((kc.proper h.p3_of_three hs).three
    (by rw [G.holes_restrict hs.1,hc.boundary hs.1,he]) hb)

theorem Linked.four_shore (h : G.Linked 3) (kc : G.Below) (hc : G.Cubic)
    (hs : S ⊂ G.verts) (he : G.cross S = 4) :
    (G.restrict S).Filled ∨ (G.restrict S).FourFault := by
  by_cases hb : (G.restrict S).Filled
  · exact .inl hb
  exact .inr ((kc.proper h.p3_of_three hs).four (h.restrict_small_cross hs.1 (by omega))
    (by rw [G.holes_restrict hs.1,hc.boundary hs.1,he]) hb)

end Chroma.Frame
end

/- SinglePort -/
section
/-! Prescribe the colour of a singleton block, and one common other
finite colour at all the distinguished vertices in its branches. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {W : Finset V} {y : V}
  {c : V → Hue} {u v t : Hue}

omit [DecidableEq V] in
theorem front_of_top_neighbors (hc : c y ≠ topHue) (ht : t ≠ topHue) (hne : c y ≠ t)
    (ha : ∀ q ∈ G.nb y, c q = topHue) : G.Front c y t := by
  have le : (G.nb y).image c ⊆ {topHue} := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    exact mem_singleton.mpr (ha q hq)
  refine ⟨hne,?_⟩
  split
  · rename_i hd
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (G.nb y).card by omega)
    have he : (G.nb y).image c = {topHue} := Subset.antisymm le (singleton_subset_iff.mpr
      (mem_image.mpr ⟨q,hq,ha q hq⟩))
    rw [he,card_pair ht]
  · have he : insert topHue ((G.nb y).image c) = {topHue} :=
      Subset.antisymm (insert_subset (mem_singleton_self _) le)
        (singleton_subset_iff.mpr (mem_insert_self _ _))
    exact ⟨hc,by rw [he,card_pair ht]⟩

theorem Linked.uniform_branches (hl : G.Linked 1) (ht : G.Block {y})
    (hp : G.BlocksLive) (hb : ¬ G.Filled) (p : G.BranchMarks W y)
    (hu : u ≠ topHue) (hv : v ≠ topHue) (hne : u ≠ v) :
    ∃ c, G.Proper c ∧ c y = u ∧ (∀ q ∈ G.nb y, c q = topHue) ∧
      (∀ w ∈ G.verts, w ≠ y → G.Local c w) ∧
      ∀ q ∈ G.verts, q ∈ W → q ≠ y → c q = v := by
  let P := fun H : Frame V => H.BlocksLive → ¬ H.Filled → H.BranchMarks W y →
    ∃ c, H.Proper c ∧ c y = u ∧ (∀ q ∈ H.nb y, c q = topHue) ∧
      (∀ w ∈ H.verts, w ≠ y → H.Local c w) ∧
      ∀ q ∈ H.verts, q ∈ W → q ≠ y → c q = v
  suffices P G from this hp hb p
  refine hl.block_induction ht (P := P) ?_ ?_
  · intro _ _ _
    have he (q : V) (hq : q ∈ (G.restrict {y}).verts) : q = y :=
      mem_singleton.mp (mem_inter.mp hq).2
    refine ⟨fun _ => u,?_,rfl,?_,fun w hw hn => (hn (he w hw)).elim,
      fun w hw _ hn => (hn (he w hw)).elim⟩
    · intro z w h
      obtain ⟨hz,hw,hw'⟩ := G.restrict_mem.mp h
      exact (G.ne hw ((mem_singleton.mp hz).trans (mem_singleton.mp hw').symm)).elim
    · intro q hq
      exact ((G.restrict {y}).ne hq (he q ((G.restrict {y}).sub hq)).symm).elim
  · intro H hh ht S z w h hz _ ih hp hb p
    have he := mem_singleton.mp hz
    subst z
    obtain ⟨a,ha,hay,han,har,haw⟩ := ih (hp.restrict h) (h.not_filled hh hp hb) (p.restrict h)
    obtain ⟨b,hb',hbw,hbr⟩ := h.branch_colors hh hp hb ht p hu hv hne
    rw [← hay] at hb'
    obtain ⟨c,lc,rc,hc,hr⟩ := h.attach_open ha har hb'
    refine ⟨c,hc,(lc y h.src).trans hay,?_,hr,?_⟩
    · intro q hq
      rw [h.nb_eq,mem_insert] at hq
      rcases hq with rfl|hq
      · exact (rc q h.dst).trans hbw
      · exact (lc q (H.restrict_mem.mp hq).2.2).trans (han q hq)
    · intro q hq hqW hqy
      by_cases hs : q ∈ S
      · exact (lc q hs).trans (haw q (mem_inter.mpr ⟨hq,hs⟩) hqW hqy)
      · have hq' := mem_sdiff.mpr ⟨hq,hs⟩
        exact (rc q hq').trans (hbr q hq' hqW)

theorem Linked.singleton_rooted (hl : G.Linked 1) (ht : G.Block {y})
    (hp : G.BlocksLive) (hb : ¬ G.Filled) (p : G.BranchMarks W y)
    (hu : u ≠ topHue) (hv : v ≠ topHue) (hne : u ≠ v) (hf : t ≠ topHue) (he : u ≠ t) :
    ∃ c, G.Rooted c y t ∧ c y = u ∧ ∀ q ∈ G.verts, q ∈ W → q ≠ y → c q = v := by
  obtain ⟨c,hc,hy,hn,hr,hw⟩ := hl.uniform_branches ht hp hb p hu hv hne
  exact ⟨c,⟨hc,front_of_top_neighbors (hy ▸ hu) hf (hy ▸ he) hn,hr⟩,hy,hw⟩

end Chroma.Frame
end

/- CutStates -/
section
/-! A bridgeless shore with a bad port deletion realizes one of two
complete families of boundary states. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V}

private theorem choice_for_pair : ∀ s u : Hue, s ≠ topHue → u ≠ topHue →
    ∃ a b : Hue, a ≠ topHue ∧ u ≠ a ∧ ({s,u,a} : Finset Hue).card = 2 ∧
      b ≠ topHue ∧ u ≠ b ∧ s ≠ b := by decide +kernel

/-- If the remaining port is a singleton block, the branches send the
same finite colour towards the restored port. With a direct edge one
branch is replaced by the other port itself. -/
theorem Linked.topSoft_of_minus (hl : G.Linked 2) (hm : (G.minus x).Linked 1)
    (hp : (G.minus x).BlocksLive) (hb : ¬ (G.minus x).Filled)
    (ht : (G.minus x).Block {y}) (hne : x ≠ y)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2) : G.TopSoft x y := by
  intro s t u hs hf hu he
  obtain ⟨a,b,ha,hua,hsa,hb',hub,hsb⟩ := choice_for_pair s u hs hu
  let v := if y ∈ G.nb x then a else b
  have hv : v ≠ topHue := by unfold v; split <;> assumption
  have huv : u ≠ v := by unfold v; split <;> assumption
  obtain ⟨c,hr,hcy,hw⟩ :=
    hm.singleton_rooted ht hp hb (hl.branchMarks_minus hx y) hu hv huv hf he
  obtain ⟨d,dx,da,hd,hy',hl'⟩ := hr.restore_top hne hy
  have dy := (da y hne.symm).trans hcy
  have hq (q : V) (hq : q ∈ G.nb x) (hn : q ≠ y) : d q = v := by
    rw [da q (G.ne hq).symm]
    exact hw q (by rw [G.minus_verts]; exact mem_erase.mpr ⟨(G.ne hq).symm,G.sub hq⟩) hq hn
  refine ⟨d,⟨hd,⟨by rw [dx]; exact hs.symm,?_⟩,hy',hl'⟩,dx,dy⟩
  rw [ite_eq_left hx]
  by_cases hyx : y ∈ G.nb x
  · obtain ⟨q,hq'⟩ := card_eq_one.mp (show ((G.nb x).erase y).card = 1 by
      rw [card_erase_of_mem hyx,hx])
    have hqm := mem_erase.mp (show q ∈ (G.nb x).erase y by rw [hq']; simp)
    have eq : G.nb x = {y,q} := by rw [← hq',insert_erase hyx]
    rw [eq,image_insert,image_singleton,dy,hq q hqm.2 hqm.1,show v = a from ite_eq_left hyx]
    exact hsa
  · have hvb : v = b := ite_eq_right hyx
    have hh (q : V) (h : q ∈ G.nb x) : d q = b :=
      (hq q h (fun e => hyx (e ▸ h))).trans hvb
    obtain ⟨q,r,_,eq⟩ := card_eq_two.mp hx
    rw [eq,image_insert,image_singleton,hh q (by rw [eq]; simp),hh r (by rw [eq]; simp),
      insert_eq_of_mem (mem_singleton_self b),card_pair hsb]

theorem Shade.pair_states (p : (G.minus x).Shade) (hl : G.Linked 2)
    (hm : (G.minus x).Linked 1) (hb : ¬ (G.minus x).Filled) (hne : x ≠ y)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2) :
    G.BothTop x y ∨ G.TopSoft x y := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (G.nb y).card by omega)
  have hy' : y ∈ (G.minus x).verts := by
    rw [G.minus_verts]
    exact mem_erase.mpr ⟨hne.symm,G.src hq⟩
  obtain ⟨T,⟨ht,hyT⟩,_⟩ := (G.minus x).unique_block hy'
  by_cases h : 1 < T.card
  · have hd : ((G.minus x).nb y).card ≤ 2 :=
      (card_le_card (G.restrict_sub _ _)).trans hy.le
    exact .inl (bothTop_of_minus (p.topRoot_of_block hm hb ht h hyT hd) hne hx hy)
  · have := card_pos.mpr ht.1
    obtain ⟨w,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain rfl := mem_singleton.mp hyT
    exact .inr (hl.topSoft_of_minus hm p.live hb ht hne hx hy)

end Chroma.Frame
end

/- RouteMinShore -/
section
/-! A two-arm cut can be chosen so that the uncolourable deletion lies
on a bridgeless shore. Only its end block at the deleted joint is needed. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T : Finset V} {x y a b u v : V}

/-- A subframe of minimum degree two contains both ends of every
arm whose interior it meets. Here we follow the arm back to its start. -/
private theorem line_start_mem {l : List V} (p : G.Line y x l)
    (hd : ∀ w ∈ T, 2 ≤ ((G.restrict T).nb w).card) (hv : v ∈ l) (ht : v ∈ T) :
    x ∈ T := by
  induction l generalizing x with
  | nil => simp at hv
  | cons w l ih =>
    have hw : w ∈ T := (List.mem_cons.mp hv).elim (fun e => e ▸ ht)
      (ih p.2.2.2)
    have he := eq_of_subset_of_card_le (G.restrict_sub T w)
      ((p.degree (List.mem_cons_self ..)).le.trans (hd w hw))
    exact (G.restrict_mem.mp (show x ∈ (G.restrict T).nb w by
      rw [he]; exact G.symm p.1)).2.2

/-- If a set of minimum degree two inside a zone has two exits, it
already contains the full zone on its own joints. Indeed, any extra
vertices in that zone could have no edges leaving the zone. -/
theorem Routes.zone_eq_of_two (R : G.Routes) (hl : G.Linked 2)
    (hs : S ⊂ G.joints) (ht : T ⊆ R.zone S) (hn : (T ∩ S).Nonempty)
    (hd : ∀ w ∈ T, 2 ≤ ((G.restrict T).nb w).card) (hc : G.cross T = 2) :
    R.zone (T ∩ S) = T := by
  have hD : T ∩ S ⊂ G.joints :=
    ⟨inter_subset_right.trans hs.1,fun h => hs.2 (h.trans inter_subset_right)⟩
  have hU := R.zone_ssub hD
  have hsub : T ⊆ R.zone (T ∩ S) := by
    intro w hw
    rcases R.zone_mem.mp (ht hw) with h | ⟨i,hi,c,hc,hj,h⟩
    · exact R.zone_in (mem_inter.mpr ⟨hw,h⟩)
    have p := R.arm (hs.1 hi) hc
    exact R.zone_mem.mpr (.inr ⟨i,mem_inter.mpr ⟨line_start_mem p.line hd h hw,hi⟩,c,hc,
      mem_inter.mpr ⟨line_start_mem p.reverse.line hd (List.mem_reverse.mpr h) hw,hj⟩,h⟩)
  refine Subset.antisymm ?_ hsub
  by_contra hn'
  obtain ⟨w,hw,hwt⟩ := not_subset.mp hn'
  let A := R.zone (T ∩ S)
  have hex : (G.restrict A).cross T = G.cross (A \ T) := by
    rw [← (G.restrict A).cross_compl (show T ⊆ (G.restrict A).verts by
      rw [G.restrict_verts hU.1]; exact hsub),G.restrict_verts hU.1]
    refine sum_congr rfl ?_
    intro z hz
    obtain ⟨hz,he⟩ := mem_sdiff.mp hz
    rw [G.restrict_nb hz,inter_eq_left.mpr
      (R.zone_inside hD.1 hz (fun h => he (mem_inter.mp h).1))]
  have h₁ : 2 ≤ G.cross A := hl _ hU (hn.mono R.zone_in)
  have h₂ : 2 ≤ G.cross (A \ T) :=
    hl _ ⟨sdiff_subset.trans hU.1,fun h => hU.2 (h.trans sdiff_subset)⟩
      ⟨w,mem_sdiff.mpr ⟨hw,hwt⟩⟩
  have he : G.cross T + G.cross (A \ T) = 2 * (G.restrict A).cross T + G.cross A :=
    G.cross_partition hU.1 hsub
  omega

private theorem bridge_erase_left (he : G.Bridge T u v) (hx : x ∈ T) (hu : u ≠ x) :
    (G.restrict (G.verts.erase x)).Bridge (T.erase x) u v := by
  have hs : T.erase x ⊆ G.verts.erase x :=
    fun _ hw => mem_erase.mpr ⟨(mem_erase.mp hw).1,he.sub (mem_erase.mp hw).2⟩
  have hv := (mem_sdiff.mp he.dst).2
  have hv' := mem_erase.mpr ⟨show v ≠ x from fun e => hv (e.symm ▸ hx),G.sub he.edge⟩
  refine ⟨by rw [G.restrict_verts (erase_subset _ _)]; exact hs,
    mem_erase.mpr ⟨hu,he.src⟩,mem_sdiff.mpr ⟨mem_inter.mpr ⟨G.sub he.edge,hv'⟩,
      fun h => hv (mem_erase.mp h).2⟩,
    G.restrict_mem.mpr ⟨mem_erase.mpr ⟨hu,he.sub he.src⟩,he.edge,hv'⟩,?_⟩
  intro i j hi hj hadj
  obtain ⟨_,hadj,hj'⟩ := G.restrict_mem.mp hadj
  exact he.only (mem_erase.mp hi).2
    (fun h => hj (mem_erase.mpr ⟨(mem_erase.mp hj').1,h⟩)) hadj

namespace Routes.TwoCut

variable (h : R.TwoCut S x y a b)
include h

private theorem leaf_hits (hl : G.Linked 2) (ht : (G.restrict (R.zone S)).Block T)
    (hc : (G.restrict (R.zone S)).cross T = 1) : x ∈ T ∨ y ∈ T := by
  have ht' : T ⊆ R.zone S := ht.2.1.trans inter_subset_right
  have hh := hl T ⟨ht'.trans (R.zone_sub h.sub),fun he => h.first_out
    (ht' (he (G.sub h.first)))⟩ ht.1
  by_contra! hn
  have he : (G.restrict (R.zone S)).cross T = G.cross T := by
    refine sum_congr rfl ?_
    intro w hw
    by_cases hs : w ∈ S
    · rw [h.off_nb hs (fun e => hn.1 (e ▸ hw)) (fun e => hn.2 (e ▸ hw))]
    rw [G.restrict_nb (ht' hw),inter_eq_left.mpr (R.zone_inside h.sub (ht' hw) hs)]
  omega

/-- Both leaves of the shore must meet an exit. Since there are only
two exits, there is a leaf block containing the specified first joint. -/
theorem leaf_at_port (hl : G.Linked 2) (hn : ¬ (G.restrict (R.zone S)).Linked 2) :
    ∃ T u v, (G.restrict (R.zone S)).Block T ∧
      (G.restrict (R.zone S)).Bridge T u v ∧ x ∈ T := by
  obtain ⟨T,U,ht,hu,hne,hc,hd⟩ := (h.linked hl).two_leaves hn
  by_cases hx : x ∈ T
  · obtain ⟨u,v,he⟩ := ht.leaf_iff.mp hc
    exact ⟨T,u,v,ht,he,hx⟩
  have hy := (h.leaf_hits hl ht hc).resolve_left hx
  obtain ⟨u,v,he⟩ := hu.leaf_iff.mp hd
  exact ⟨U,u,v,hu,he,(h.leaf_hits hl hu hd).resolve_right
    (fun hy' => hne (ht.eq_of_mem hu hy hy'))⟩

/-- Keep the first exit fixed and move the second exit to the end
block at the first. Its bridge survives deletion of the first joint,
so a colouring on the shorter side would extend to the full deletion. -/
theorem short_shore (hl : G.Linked 2)
    (hp : (G.restrict ((R.zone S).erase x)).BlocksLive)
    (hb : ¬ (G.restrict ((R.zone S).erase x)).Filled) :
    ∃ D z c, R.TwoCut D x z a c ∧ (G.restrict (R.zone D)).Linked 2 ∧
      ¬ (G.restrict ((R.zone D).erase x)).Filled := by
  by_cases hn : (G.restrict (R.zone S)).Linked 2
  · exact ⟨S,y,b,h,hn,hb⟩
  obtain ⟨T,u,v,ht,he,hx⟩ := h.leaf_at_port hl hn
  have hS : S ⊂ G.joints :=
    ⟨h.sub,fun h' => h.out₁ (h' (R.dst_joint (h.sub h.left) h.first))⟩
  have hX := R.zone_ssub hS
  have hT : T ⊆ R.zone S := he.sub.trans inter_subset_right
  have hv := mem_sdiff.mp he.dst
  have htc : G.cross T = 2 := by
    have h₁ := hl _ ⟨hT.trans hX.1,fun e => hX.2 (e.trans hT)⟩ ht.1
    have h₂ := hl (R.zone S \ T) ⟨sdiff_subset.trans hX.1,
      fun e => hX.2 (e.trans sdiff_subset)⟩
      ⟨v,mem_sdiff.mpr ⟨(mem_inter.mp hv.1).2,hv.2⟩⟩
    have hs := G.cross_partition hX.1 hT
    rw [he.cross_eq_one,h.cross] at hs
    omega
  have htl : (G.restrict T).Linked 2 := by
    rw [← G.restrict_restrict hT]
    exact ht.2.2.1
  have hd : ∀ w ∈ T, 2 ≤ ((G.restrict T).nb w).card := by
    have htG := hT.trans hX.1
    have hsize : 2 ≤ T.card := by
      by_contra! hs
      have ht1 := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
        (by rw [card_singleton]; omega)
      rw [← ht1,G.cross_single,mem_joints.mp (h.sub h.left)] at htc
      contradiction
    exact fun w hw => htl.degree (by rwa [G.restrict_verts htG])
      (by rwa [G.restrict_verts htG])
  have hu : u ≠ x := by
    rintro rfl
    have hdeg := he.nb_card
    rw [h.port_card,G.restrict_restrict hT] at hdeg
    have := hd u hx
    omega
  have he' := bridge_erase_left he hx hu
  rw [G.restrict_verts hX.1,G.restrict_restrict (erase_subset _ _)] at he'
  have hb' := he'.not_filled (h.erase_linked hl) hp hb
  rw [G.restrict_restrict (show T.erase x ⊆ (R.zone S).erase x from fun _ hw =>
    mem_erase.mpr ⟨(mem_erase.mp hw).1,hT (mem_erase.mp hw).2⟩)] at hb'
  have hxD : x ∈ T ∩ S := mem_inter.mpr ⟨hx,h.left⟩
  have hzone := R.zone_eq_of_two hl hS hT ⟨x,hxD⟩ hd htc
  have hD : T ∩ S ⊆ G.joints := inter_subset_right.trans h.sub
  have hcount : R.crossing (T ∩ S) = 2 := by rw [← R.zone_cross hD,hzone,htc]
  obtain ⟨p,q,c,d,hp',hq',hc',hd',ho₁,ho₂,hsrc,hdst⟩ := R.crossing_two (R.stable hl) hD hcount
  have hr : R.TwoCut (T ∩ S) p q c d :=
    ⟨hD,hcount,hp',hq',hc',hd',ho₁,ho₂,hsrc,hdst⟩
  have hcut : ∃ z c, R.TwoCut (T ∩ S) x z a c := by
    rcases hr.only hxD h.first (fun e => h.out₁ (mem_inter.mp e).2) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,hr⟩
    · exact ⟨_,_,hr.swap⟩
  obtain ⟨z,c,hc⟩ := hcut
  exact ⟨_,z,c,hc,by rwa [hzone],by rwa [hzone]⟩

end Routes.TwoCut

theorem CutBad.min_shore (h : CutBad R) (kc : G.Below) :
    ∃ S x y a b, R.TwoCut S x y a b ∧ (G.restrict (R.zone S)).Linked 2 ∧
      ¬ (G.restrict ((R.zone S).erase x)).Filled := by
  obtain ⟨U,p,q,c,d,hu,hb⟩ : ∃ S x y a b, R.TwoCut S x y a b ∧
      ¬ (G.restrict ((R.zone S).erase x)).Filled := by
    obtain ⟨S,x,y,a,b,he⟩ := h.pair
    by_cases hf : (G.restrict ((R.zone S).erase x)).Filled
    · exact ⟨_,_,_,_,_,he.reverse.swap,fun hz => h.bad (he.filled h.linked h.size hf hz)⟩
    exact ⟨_,_,_,_,_,he,hf⟩
  have hs : (R.zone U).erase p ⊂ G.verts :=
    ⟨(erase_subset _ _).trans (R.zone_sub hu.sub),fun e => notMem_erase _ _
      (e (G.src hu.first))⟩
  obtain ⟨D,z,f,hc⟩ := hu.short_shore h.linked (kc.proper h.p3 hs).live hb
  exact ⟨D,p,z,c,f,hc⟩

end Chroma.Frame
end

/- MinusBridge -/
section
/-! A degree-two port whose deletion leaves a connected graph belongs
to a nonsingleton block. If a bridge separates two such ports, the two
deletions cannot both be bad. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V} {x y u v : V}

theorem Bridge.port_disconnect (h : G.Bridge S x y) (hd : (G.nb x).card = 2) :
    ¬ (G.minus x).Linked 1 := by
  intro hl
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((G.nb x).erase y).card by
    rw [card_erase_of_mem h.edge,hd]; decide)
  obtain ⟨hwy,hxw⟩ := mem_erase.mp hw
  have hws : w ∈ S := by
    by_contra hn
    exact hwy (h.only h.src hn hxw).2
  have hs : G.verts \ S ⊂ (G.minus x).verts := by
    rw [G.minus_verts]
    refine ⟨fun z hz => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hz).2 (e.symm ▸ h.src),
      (mem_sdiff.mp hz).1⟩,?_⟩
    exact fun e => (mem_sdiff.mp (e (mem_erase.mpr ⟨(G.ne hxw).symm,G.sub hxw⟩))).2 hws
  obtain ⟨p,hp,q,hq,hn⟩ := hl.exists_exit hs ⟨y,h.dst⟩
  obtain ⟨_,he,hqx⟩ := minus_mem.mp hq
  exact hqx (h.swap.only hp hn he).2

theorem Linked.block_at_port (hl : G.Linked 1) (hm : (G.minus x).Linked 1)
    (hd : (G.nb x).card = 2) : ∃ T, G.Block T ∧ x ∈ T ∧ 1 < T.card := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.nb x).card by omega)
  obtain ⟨T,⟨ht,hx⟩,_⟩ := G.unique_block (G.src hy)
  refine ⟨T,ht,hx,?_⟩
  by_contra hn
  have := card_pos.mpr ht.1
  obtain ⟨w,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  obtain rfl := mem_singleton.mp hx
  obtain ⟨S,h⟩ := hl.bridge_of_exit ht (mem_singleton_self x) hy
    (fun e => G.ne hy (mem_singleton.mp e).symm)
  exact h.port_disconnect hd hm

theorem Shade.good_minus_of_bad (p : G.Shade) (hl : G.Linked 1)
    (hm : (G.minus x).Linked 1) (hb : ¬ G.Filled) (hd : (G.nb x).card = 2) :
    (G.minus x).Filled := by
  obtain ⟨T,ht,hx,hc⟩ := hl.block_at_port hm hd
  exact p.filled_erase_of_block hl hb ht hc hx hd.le

theorem Bridge.minus_right (h : G.Bridge S u v) (hy : y ∉ S) (hv : v ≠ y) :
    (G.minus y).Bridge S u v := by
  have hs : S ⊆ (G.minus y).verts := by
    rw [G.minus_verts]
    exact fun z hz => mem_erase.mpr ⟨fun e => hy (e ▸ hz),h.sub hz⟩
  have hvs := (mem_sdiff.mp h.dst).2
  refine ⟨hs,h.src,mem_sdiff.mpr ⟨?_,hvs⟩,
    minus_mem.mpr ⟨fun e => hy (e ▸ h.src),h.edge,hv⟩,?_⟩
  · rw [G.minus_verts]
    exact mem_erase.mpr ⟨hv,G.sub h.edge⟩
  · exact fun _ _ ha hb he => h.only ha hb (minus_mem.mp he).2.1

theorem Bridge.minus_left (h : G.Bridge S u v) (hx : x ∈ S) (hu : u ≠ x) :
    (G.minus x).Bridge (S.erase x) u v := by
  have he := (h.swap.minus_right (fun e => (mem_sdiff.mp e).2 hx) hu).swap
  have eq : (G.minus x).verts \ (G.verts \ S) = S.erase x := by
    rw [G.minus_verts]
    ext w
    simp only [mem_sdiff,mem_erase]
    exact ⟨fun h' => ⟨h'.1.1,by_contra fun e => h'.2 ⟨h'.1.2,e⟩⟩,
      fun h' => ⟨⟨h'.1,h.sub h'.2⟩,fun e => e.2 h'.2⟩⟩
  rwa [eq] at he

theorem Shade.topRoot_after_bridge (p : G.Shade) (hl : G.Linked 1)
    (hmx : (G.minus x).Linked 1) (hmy : (G.minus y).Linked 1)
    (hd : (G.nb y).card = 2) (h : G.Bridge S u v) (hx : x ∈ S) (hy : y ∉ S)
    (hb : ¬ (G.minus x).Filled) : (G.minus x).TopRoot y := by
  obtain ⟨T,ht,hyT,hc⟩ := hl.block_at_port hmy hd
  have hT := h.swap.block_subset ht hyT (mem_sdiff.mpr ⟨ht.2.1 hyT,hy⟩)
  have hs : T ⊆ G.verts.erase x := fun w hw => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp (hT hw)).2 (e.symm ▸ hx),ht.2.1 hw⟩
  exact (p.restrict (erase_subset x _)).topRoot_of_block hmx hb (ht.restrict hs) hc hyT
    ((card_le_card (G.restrict_sub _ _)).trans hd.le)

theorem Shade.separating_bridge (p : G.Shade) (hl : G.Linked 1)
    (hmx : (G.minus x).Linked 1) (hmy : (G.minus y).Linked 1)
    (dx : (G.nb x).card = 2) (dy : (G.nb y).card = 2) (h : G.Bridge S u v)
    (hx : x ∈ S) (hy : y ∉ S) : (G.minus x).Filled ∨ (G.minus y).Filled := by
  by_contra! hn
  have hu : u ≠ x := by rintro rfl; exact h.port_disconnect dx hmx
  have hv : v ≠ y := by rintro rfl; exact h.swap.port_disconnect dy hmy
  have hb := (h.minus_right hy hv).not_filled hmy (p.restrict (erase_subset y _)).live hn.2
  have hs : S ⊆ G.verts.erase y := fun z hz =>
    mem_erase.mpr ⟨fun e => hy (e ▸ hz),h.sub hz⟩
  rw [minus,G.restrict_restrict hs] at hb
  obtain ⟨T,ht,hxT,hc⟩ := hl.block_at_port hmx dx
  have hh := (p.restrict h.sub).filled_erase_of_block (h.left_linked hl) hb
    (ht.restrict (h.block_subset ht hxT hx)) hc hxT
    ((card_le_card (G.restrict_sub S x)).trans dx.le)
  rw [G.restrict_verts h.sub,G.restrict_restrict (erase_subset _ _)] at hh
  have hb' := (h.minus_left hx hu).not_filled hmx (p.restrict (erase_subset x _)).live hn.1
  have hs' : S.erase x ⊆ G.verts.erase x := fun z hz =>
    mem_erase.mpr ⟨(mem_erase.mp hz).1,h.sub (mem_erase.mp hz).2⟩
  rw [minus,G.restrict_restrict hs'] at hb'
  exact hb' hh

end Chroma.Frame
end

/- PairArms -/
section
/-! A marked port can cross an arm either to a top vertex or to a
finite vertex. In each case the far end sees a finite hue. -/
namespace Chroma
open Finset

theorem arm_alternate {a b : Hue} (ha : a ≠ topHue) (hb : b ≠ topHue)
    (hne : a ≠ b) (n : ℕ) :
    ∃ t u, t ≠ topHue ∧ u ≠ topHue ∧ ArmFit n a b u t ∧
      (n ≠ 0 → ArmFit n a b topHue t) := by
  by_cases hz : n = 0
  · subst n
    exact ⟨a,b,ha,hb,armFit_zero.mpr ⟨hne,rfl,rfl⟩,fun h => (h rfl).elim⟩
  by_cases he : n % 2 = 0
  · exact ⟨a,b,ha,hb,
      (armFit_even (Nat.pos_of_ne_zero hz) he).mpr ⟨hne,hne.symm,hb,ha,hne.symm,.inl rfl,.inl rfl⟩,
      fun _ => (armFit_even (Nat.pos_of_ne_zero hz) he).mpr
        ⟨hne,ha.symm,hb,ha,hne.symm,.inl rfl,.inr rfl⟩⟩
  have ho : n % 2 = 1 := by omega
  refine ⟨b,a,hb,ha,ArmFit.extend_odd ?_ ho,fun _ => ArmFit.extend_odd ?_ ho⟩
  · refine armFit_one.mpr ⟨hne,hne,hb,hb,rfl,?_⟩
    rw [insert_eq_of_mem (mem_singleton_self a),card_pair ha.symm]
  · refine armFit_one.mpr ⟨hne,hb.symm,hb,hb,rfl,?_⟩
    rw [pair_comm a topHue,insert_idem,card_pair ha.symm]

namespace Frame

variable {V : Type} {G H : Frame V} {c : V → Hue} {x y z w : V}

theorem Marked.arms (h : H.Marked c) (hd : (H.nb z).card = 2) (n : ℕ) :
    (∃ p s, H.Front c z p ∧ s ≠ topHue ∧ ArmFit n (c z) p topHue s) ∧
    (∃ p s u, H.Front c z p ∧ s ≠ topHue ∧ u ≠ topHue ∧ ArmFit n (c z) p u s) := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (H.nb z).card by omega)
  have hl : H.Local c z := h.2 _ (H.src hq)
  have ht := hl.front_top hd.le
  obtain ⟨p,hp,hf⟩ := h.1.front_finite ht.1 hd.le
  obtain ⟨s,u,hs,hu,ha,hb⟩ := arm_alternate ht.1 hp hf.1 n
  refine ⟨?_,⟨p,s,u,hf,hs,hu,ha⟩⟩
  by_cases he : n = 0
  · subst n
    exact ⟨topHue,c z,ht,ht.1,armFit_zero.mpr ⟨ht.1,rfl,rfl⟩⟩
  · exact ⟨p,s,hf,hs,hb he⟩

theorem pair_against_filled (h : G.BothTop x y ∨ G.TopSoft x y) (hf : H.Filled)
    (hz : (H.nb z).card = 2) (hw : (H.nb w).card = 2) (m n : ℕ) :
    ∃ c d s t p q, G.BiRooted c x y s t ∧ H.BiRooted d z w p q ∧
      ArmFit m (c x) s (d z) p ∧ ArmFit n (c y) t (d w) q := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨p,s,fp,hs,hm⟩ := (hd.arms hz m).1
  have side (q : Hue) (fq : H.Front d w q) : H.BiRooted d z w p q :=
    ⟨hd.1,fp,fq,fun u hu _ _ => hd.2 u hu⟩
  rcases h with ht|ht
  · obtain ⟨q,t,fq,ht',hn⟩ := (hd.arms hw n).1
    obtain ⟨c,hc,hx,hy⟩ := ht s t hs ht'
    exact ⟨c,d,s,t,p,q,hc,side q fq,by rw [hx]; exact hm.symm,by rw [hy]; exact hn.symm⟩
  · obtain ⟨q,t,u,fq,ht',hu,hn⟩ := (hd.arms hw n).2
    obtain ⟨c,hc,hx,hy⟩ := ht s t u hs ht' hu hn.2.1
    exact ⟨c,d,s,t,p,q,hc,side q fq,by rw [hx]; exact hm.symm,by rw [hy]; exact hn.symm⟩

end Frame
end Chroma
end

/- OtherBad -/
section
/-! A bad deletion on a bridgeless shore forces the opposite shore to
be uncolourable, without any constraint on the two arm lengths. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b : V}

theorem Routes.TwoCut.minus_eq (hc : R.TwoCut S x y a b) :
    (G.restrict (R.zone S)).minus x = G.restrict ((R.zone S).erase x) := by
  rw [minus,G.restrict_verts (R.zone_sub hc.sub),G.restrict_restrict (erase_subset _ _)]

theorem CutBad.shore_states (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
    (hl : (G.restrict (R.zone S)).Linked 2) (he : ¬ (G.restrict ((R.zone S).erase x)).Filled) :
    (G.restrict (R.zone S)).BothTop x y ∨ (G.restrict (R.zone S)).TopSoft x y := by
  have hs : (R.zone S).erase x ⊂ G.verts :=
    ⟨(erase_subset _ _).trans (R.zone_sub hc.sub),
      fun e => notMem_erase _ _ (e (G.src hc.first))⟩
  refine Shade.pair_states ?_ hl ?_ ?_ hc.src_ne hc.port_card hc.swap.port_card
  · rw [hc.minus_eq]
    exact kc.proper h.p3 hs
  · rw [hc.minus_eq]
    exact hc.erase_linked h.linked
  · rwa [hc.minus_eq]

theorem CutBad.other_bad (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
    (hl : (G.restrict (R.zone S)).Linked 2) (he : ¬ (G.restrict ((R.zone S).erase x)).Filled) :
    ¬ (G.restrict (R.zone (G.joints \ S))).Filled := by
  intro hf
  obtain ⟨_,_,_,_,_,_,hx,hz,hm,hn⟩ := pair_against_filled (h.shore_states kc hc hl he)
    hf hc.reverse.port_card hc.reverse.swap.port_card (R.width x a) (R.width y b)
  exact h.bad (hc.glue h.linked h.size hx hz hm hn)

end Chroma.Frame
end

/- ShoreOpposite -/
section
/-! At any two-arm cut, exactly one shore is colourable.
Each port deletion reverses colourability, and the colourable shore
contains no bridge. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T : Finset V} {x y a b u v : V}

namespace Routes.TwoCut
variable (hc : R.TwoCut S x y a b)
include hc

theorem shore_ssub : R.zone S ⊂ G.verts :=
  ⟨R.zone_sub hc.sub,fun e => hc.first_out (e (G.sub hc.first))⟩

theorem minus_connected (hl : G.Linked 2) :
    ((G.restrict (R.zone S)).minus x).Linked 1 := by
  rw [hc.minus_eq]
  exact hc.erase_linked hl

theorem other_out (hl : G.Linked 2) (ht : (G.restrict (R.zone S)).Bridge T u v)
    (hx : x ∈ T) : y ∉ T := by
  intro hy
  let U := (G.restrict (R.zone S)).verts \ T
  have hU : U ⊆ R.zone S := ht.swap.sub.trans inter_subset_right
  have hs : U ⊂ G.verts := ⟨hU.trans hc.shore_ssub.1,fun e => hc.shore_ssub.2 (e.trans hU)⟩
  have hh := hl U hs ⟨v,ht.dst⟩
  have eq : (G.restrict (R.zone S)).cross U = G.cross U := by
    refine sum_congr rfl ?_
    intro i hi
    by_cases hm : i ∈ S
    · rw [hc.off_nb hm (fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hx))
        (fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hy))]
    · rw [G.restrict_nb (hU hi),inter_eq_left.mpr (R.zone_inside hc.sub (hU hi) hm)]
  rw [← eq] at hh
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hh.trans ht.swap.cross_eq_one.le)

theorem first_leaf (hl : G.Linked 2) (hn : ¬ (G.restrict (R.zone S)).Linked 2) :
    ∃ T u v, (G.restrict (R.zone S)).Block T ∧ (G.restrict (R.zone S)).Bridge T u v ∧
      x ∈ T ∧ y ∉ T := by
  obtain ⟨T,u,v,ht,he,hx⟩ := hc.leaf_at_port hl hn
  exact ⟨T,u,v,ht,he,hx,hc.other_out hl he hx⟩

end Routes.TwoCut

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
include h kc hc

theorem shade_of_cut : (G.restrict (R.zone S)).Shade :=
  kc.proper h.p3 hc.shore_ssub

theorem good_erase_of_bad (hb : ¬ (G.restrict (R.zone S)).Filled) :
    (G.restrict ((R.zone S).erase x)).Filled := by
  rw [← hc.minus_eq]
  exact (h.shade_of_cut kc hc).good_minus_of_bad (hc.linked h.linked)
    (hc.minus_connected h.linked) hb hc.port_card

theorem bad_erase_of_other_bad (hb : ¬ (G.restrict (R.zone (G.joints \ S))).Filled) :
    ¬ (G.restrict ((R.zone S).erase x)).Filled :=
  fun hf => h.bad (hc.filled h.linked h.size hf (h.good_erase_of_bad kc hc.reverse.swap hb))

/-- A bridge separates the two ports, so one deletion leaves the other
port in a nonsingleton block. The resulting pair of top hues forces
the far side to be bad, which would make both deletions bad. -/
theorem linked_of_bad_erase (he : ¬ (G.restrict ((R.zone S).erase x)).Filled) :
    (G.restrict (R.zone S)).Linked 2 := by
  by_contra hn
  obtain ⟨T,u,v,_,ht,hx,hy⟩ := hc.first_leaf h.linked hn
  have p := h.shade_of_cut kc hc
  have hl := hc.linked h.linked
  have hmx := hc.minus_connected h.linked
  have hmy := hc.swap.minus_connected h.linked
  have he' : ¬ ((G.restrict (R.zone S)).minus x).Filled := by rwa [hc.minus_eq]
  have hy' := p.topRoot_after_bridge hl hmx hmy hc.swap.port_card ht hx hy he'
  have hx' := bothTop_of_minus hy' hc.src_ne hc.port_card hc.swap.port_card
  have hz : ¬ (G.restrict (R.zone (G.joints \ S))).Filled := by
    intro hf
    obtain ⟨_,_,_,_,_,_,cx,cz,hm,hs⟩ := pair_against_filled (.inl hx') hf
      hc.reverse.port_card hc.reverse.swap.port_card (R.width x a) (R.width y b)
    exact h.bad (hc.glue h.linked h.size cx cz hm hs)
  have hem := (p.separating_bridge hl hmx hmy hc.port_card hc.swap.port_card ht hx hy).resolve_left he'
  rw [hc.swap.minus_eq] at hem
  exact h.bad_erase_of_other_bad kc hc.swap hz hem

theorem other_bad_any (he : ¬ (G.restrict ((R.zone S).erase x)).Filled) :
    ¬ (G.restrict (R.zone (G.joints \ S))).Filled :=
  h.other_bad kc hc (h.linked_of_bad_erase kc hc he) he

theorem other_bad_iff :
    ¬ (G.restrict (R.zone (G.joints \ S))).Filled ↔ ¬ (G.restrict ((R.zone S).erase x)).Filled :=
  ⟨h.bad_erase_of_other_bad kc hc,h.other_bad_any kc hc⟩

theorem good_iff_bad_erase :
    (G.restrict (R.zone S)).Filled ↔ ¬ (G.restrict ((R.zone S).erase x)).Filled := by
  constructor
  · intro hf he
    have hz : ¬ (G.restrict ((R.zone (G.joints \ S)).erase (R.dst y b))).Filled :=
      fun he' => h.bad (hc.filled h.linked h.size he he')
    have hb := h.other_bad_any kc hc.reverse.swap hz
    rw [Finset.sdiff_sdiff_eq_self hc.sub] at hb
    exact hb hf
  · exact fun he => by_contra fun hb => he (h.good_erase_of_bad kc hc hb)

theorem good_iff_other_bad :
    (G.restrict (R.zone S)).Filled ↔ ¬ (G.restrict (R.zone (G.joints \ S))).Filled :=
  (h.good_iff_bad_erase kc hc).trans (h.other_bad_iff kc hc).symm

theorem linked_of_good (hf : (G.restrict (R.zone S)).Filled) :
    (G.restrict (R.zone S)).Linked 2 :=
  h.linked_of_bad_erase kc hc ((h.good_iff_bad_erase kc hc).mp hf)

end CutBad
end Chroma.Frame
end
