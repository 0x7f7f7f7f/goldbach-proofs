import Conjectures.SampleCompression.QuadraticBound.RateMachine
import Conjectures.SampleCompression.QuadraticBound.QueryWalk

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PhysicalMachine

open Potential SegmentBudget SharedSegment GlobalStep QueryBatch GlobalQueries
  QueryControl QueryWalk Driving UniformDriving
open WalkHistory (land)
open PublicTree (elapsed elapsed_le)
open RateMachine (tail run_tail)

variable {n m j lag : ℕ} {Z Y : Type} {H : Z → Type} [∀ c, Fintype (H c)]
  {g : Z → Base n} {C : ℝ} {s : States n H}

section Levels

variable {J : Type} [Fintype J] [DecidableEq J]

def level : {m : ℕ} → {s : States n H} →
    Walk g J H C m s → Word n m → ℕ → States n H
  | _, s, .stop, _, _ => s
  | _, s, .node _ _ _, _, 0 => s
  | _, _, .node _ a e, p, j+1 =>
    if (p 0).2 then level (a (p 0).1) (tail p) j
    else level (e (p 0).1) (tail p) j

theorem level_zero (T : Walk g J H C m s) (p : Word n m) : level T p 0 = s := by
  cases T <;> rfl

theorem level_stopped (T : Walk g J H C m s) (p : Word n m) (hj : elapsed T p ≤ j) :
    level T p j = land T p := by
  induction T generalizing j with
  | stop => rfl
  | node F a e ha he =>
    rw [elapsed] at hj
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hj)
    | succ j =>
      rw [level,land]
      split
      · rename_i hp
        rw [ite_eq_left hp] at hj
        exact ha _ (tail p) (Nat.le_of_succ_le_succ hj)
      · rename_i hp
        rw [ite_eq_right hp] at hj
        exact he _ (tail p) (Nat.le_of_succ_le_succ hj)

theorem level_final (T : Walk g J H C m s) (p : Word n m) : level T p m = land T p :=
  level_stopped T p (elapsed_le T p)

theorem level_past (hn : 0 < n) (T : Walk g J H C m s) (p : Word n m)
    {k : ℕ} (h : j ≤ k) : level T (past hn k p) j = level T p j := by
  induction T generalizing j k with
  | stop => rfl
  | @node m s F a e ha he =>
    cases j with
    | zero => rfl
    | succ j =>
      cases k with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ k =>
        have first : past hn (k+1) p 0 = p 0 := by simp [past]
        have rest : tail (past hn (k+1) p) = past hn k (tail p) := by
          funext i
          simp [tail,past]
        rw [level,first,rest,level]
        split
        · exact ha _ _ (Nat.le_of_succ_le_succ h)
        · exact he _ _ (Nat.le_of_succ_le_succ h)

end Levels

variable [Fintype Z] [DecidableEq (Space n H)] {w : Law Z} {a b B θ : ℝ}
  {T : QueryWalk.Tree g C m s}

inductive Program (g : Z → Base n) (H : Z → Type) [∀ c, Fintype (H c)]
    [DecidableEq (Space n H)] (C : ℝ) (Y : Type) (b B : ℝ) :
    {m : ℕ} → {s : States n H} → QueryWalk.Tree g C m s → Type
  | stop {m : ℕ} {s : States n H} :
      Program g H C Y b B (Walk.stop (m := m) (s := s))
  | node {m : ℕ} {s : States n H}
      (F : Frames g Unit C s) (v : Frontier (Space n H) Y)
      (good : ∀ c, FrozenBudget.Good (install F v c) b B)
      {plus : ∀ i, QueryWalk.Tree g C m (moveAll (install F v) i true)}
      {minus : ∀ i, QueryWalk.Tree g C m (moveAll (install F v) i false)}
      (left : ∀ i, Program g H C Y b B (plus i))
      (right : ∀ i, Program g H C Y b B (minus i)) :
      Program g H C Y b B (.node (install F v) plus minus)

structure Cursor (g : Z → Base n) (H : Z → Type) [∀ c, Fintype (H c)]
    [DecidableEq (Space n H)] (C : ℝ) (Y : Type) (b B : ℝ) where
  depth : ℕ
  cells : States n H
  tree : QueryWalk.Tree g C depth cells
  program : Program g H C Y b B tree

namespace Cursor

def step : Cursor g H C Y b B → Coin n → Cursor g H C Y b B
  | ⟨m,s,_,.stop⟩, _ => ⟨m,s,_,.stop⟩
  | ⟨_,_,_,.node _ _ _ left _⟩, (i,true) => ⟨_,_,_,left i⟩
  | ⟨_,_,_,.node _ _ _ _ right⟩, (i,false) => ⟨_,_,_,right i⟩

def tick (w : Law Z) (hw : ∀ c, 0 < w.prob c) (hB : 0 < B) :
    Cursor g H C Y b B → Tick n (Space n H) B
  | ⟨_,s,_,.stop⟩ => Tick.idle hB.le (mix w s)
  | ⟨_,_,_,.node F v good _ _⟩ => physical w F v hw good hB

theorem now (w : Law Z) (hw : ∀ c, 0 < w.prob c) (hB : 0 < B)
    (x : Cursor g H C Y b B) : (tick w hw hB x).now = mix w x.cells := by
  obtain ⟨m,s,T,P⟩ := x
  cases P <;> rfl

theorem correct (w : Law Z) (hw : ∀ c, 0 < w.prob c) (hB : 0 < B)
    (x : Cursor g H C Y b B) (ω : Coin n) :
    (tick w hw hB (step x ω)).now = (tick w hw hB x).next ω := by
  rw [now]
  obtain ⟨m,s,T,P⟩ := x
  obtain ⟨i,side⟩ := ω
  cases P <;> cases side <;> rfl

end Cursor

theorem run_cells (hn : 0 < n) (A : Program g H C Y b B T) (p : Word n m) (j : ℕ) :
    (run hn Cursor.step (Cursor.mk m s T A) p j).cells = level T p j := by
  induction A generalizing j with
  | @stop m s =>
    have h (k : ℕ) :
        run hn Cursor.step (Cursor.mk (g := g) (H := H) (C := C) (Y := Y)
          (b := b) (B := B) m s .stop .stop) p k = ⟨m,s,.stop,.stop⟩ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [run, ih]; rfl
    rw [h]
    rfl
  | @node m s F v good plus minus left right hl hr =>
    cases j with
    | zero => rfl
    | succ j =>
      erw [run_tail,level.eq_3]
      cases h : p 0 with
      | mk i side =>
        cases side
        · exact hr i (tail p) j
        · exact hl i (tail p) j

variable [DecidableEq Z] {K : Kernels n H} {P : Fronts n H}
  {u : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}

theorem certified (sched : Guided g C w K rank read a b θ B P u lag T)
    (r : Ready w g s K P read a b θ u) : Nonempty (Program g H C Y b B T) := by
  induction sched with
  | stop => exact ⟨.stop⟩
  | @node m lag j s P u v F plus minus batch rates sizes common remaining delay _ _ left right =>
    have rv := r.settled batch
    have hg (c : Z) : FrozenBudget.Good (install F v c) b B :=
      ⟨sizes c,K c,(rv.control F rates sizes c).guards⟩
    exact ⟨.node F v hg
      (fun i => Classical.choice (left i (Ready.move F i true rv)))
      (fun i => Classical.choice (right i (Ready.move F i false rv)))⟩

variable (hB : 0 < B) (sched : Guided g C w K rank read a b θ B P u lag T)
  (r : Ready w g s K P read a b θ u)

def machine : Machine n (Space n H) B where
  State := Cursor g H C Y b B
  start := ⟨m,s,T,Classical.choice (certified sched r)⟩
  next := Cursor.step
  tick := Cursor.tick w r.parent hB
  correct := Cursor.correct w r.parent hB

theorem initial : (machine hB sched r).initial = mix w s :=
  Cursor.now w r.parent hB (machine hB sched r).start

theorem initial_positive : Cross.positive (machine hB sched r).initial := by
  rw [initial]
  exact r.supported

theorem atTime (hn : 0 < n) (p : Word n m) (j : ℕ) :
    (machine hB sched r).atTime hn p j = mix w (level T p j) := by
  unfold Machine.atTime machine
  rw [Cursor.now, run_cells]

theorem stopped (hn : 0 < n) (p : Word n m) (hj : elapsed T p ≤ j) :
    (machine hB sched r).atTime hn p j = mix w (land T p) := by
  rw [atTime, level_stopped T p hj]

theorem final (hn : 0 < n) (p : Word n m) :
    (machine hB sched r).atTime hn p m = mix w (land T p) :=
  stopped hB sched r hn p (elapsed_le T p)

end SampleCompression.PhysicalMachine
end
