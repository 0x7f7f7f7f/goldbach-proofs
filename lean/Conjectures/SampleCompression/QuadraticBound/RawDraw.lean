import Conjectures.SampleCompression.QuadraticBound.PublicLanding

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree
open Finset Finish Potential Prefix Compactness Reduction Teaching RecordCount
open Return (Rows source old signed)
open PublicReset (posterior)
open LiveState
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {N d n m : ℕ}
    {z : Rows q → Z} {Y : Rows q → Mask N} {C t R : ℝ}
    {W : Type} [Fintype W]

local instance (priority := 1900) symbolDecForDraw {i j : ℕ} {u : ℝ} : DecidableEq (Symbol i j u) := instDecidableEqSymbol

inductive Admitted (x : LiveState S q z d n m N C) (t : ℝ) (P : Law (Rows q))
    (r : ℕ) (ok : Prop) : Symbol d N t → Prop where
  | finish (b : Base d N) (e : Option (Extra d N t))
      (terminal : ok → r = x.rem) : Admitted x t P r ok (some (b,e))
  | ordinary (b : Base d N)
      (duration : 1 ≤ 2*t^880*((r:ℝ)*tick d N)) : Admitted x t P r ok (some (b,none))
  | transfer (b : Base d N) (e : Extra d N t) (F : Finset ↥S)
      (gain : t^290 ≤ C*TraceEntropy.cond P (fun i => (z i,old q x.E i)) (old q F))
      (width : (F.card:ℝ)*(d*logD d) ≤ 2*t^290*m) :
      Admitted x t P r ok (some (b,some e))

structure Report (x : LiveState S q z d n m N C) (t : ℝ) (p : Law W) where
  send : W → Symbol d N t
  Q : W → Law (Rows q)
  elapsed : W → ℕ
  rate : W → Fin N → ℝ
  success : W → Prop
  grid : ∀ w, SurvivorSet.Grid d (Return.survivors N m n) (rate w)
  spent : ∀ w, elapsed w ≤ x.rem
  visible : ∀ w v, send w = send v →
    elapsed w = elapsed v ∧ rate w = rate v ∧ success w = success v
  pos : ∀ w i, 0 < (Q w).prob i
  same : ∀ w, push (Q w).prob z = push x.Q.prob z
  pair : ∀ w, push (Q w).prob (fun i => (z i,old q x.E i)) =
    push x.Q.prob (fun i => (z i,old q x.E i))
  allowed : ∀ w, Admitted x t (posterior p send Q (send w)) (elapsed w) (success w) (send w)

namespace Report
variable {x : LiveState S q z d n m N C} {p : Law W} (e : Report x t p)

omit [Fintype Z] in
theorem sent (w : W) : e.send w ≠ none ∧ used (e.send w) = 1 := by
  have hh := e.allowed w
  generalize e.send w = a at hh ⊢
  cases hh <;> exact ⟨by simp,rfl⟩

omit [Fintype Z] in
private theorem empty (P : Law (Rows q)) (x : LiveState S q z d n m N C) :
    TraceEntropy.cond P (fun i => (z i,old q x.E i)) (old q (∅ : Finset ↥S)) = 0 := by
  apply sub_eq_zero.mpr
  apply TraceEntropy.obs_eq
  · intro i j h
    exact (Prod.mk.inj h).1
  · intro i j h
    exact Prod.ext h ((Return.old_iff (∅ : Finset ↥S) i j).mpr (by simp))

variable (live : x.ok) (left : 0 < x.rem)

omit [Fintype Z] in
private theorem getLanding (w : W) (hlast : x.last = false) :
    ∃ y : Landing p e.send e.Q x (e.send w) t (e.send w),
      y.left = x.rem - e.elapsed w ∧ y.rate = e.rate w ∧ y.success = e.success w := by
  have h := e.allowed w
  generalize e.send w = a at h ⊢
  have dur : ((x.rem:ℝ) - ((x.rem - e.elapsed w:ℕ):ℝ))*tick d N =
      (e.elapsed w:ℝ)*tick d N := by rw [Nat.cast_sub (e.spent w), sub_sub_cancel]
  have hp : 0 ≤ (e.elapsed w:ℝ)*tick d N := by unfold tick; positivity
  cases h with
  | finish b v done =>
    refine ⟨⟨∅, 0, _, _, true, _,e.grid w,by simp,Nat.sub_le _ _,fun _ hs => ?_,
      e.pos,e.same,e.pair,?_⟩,rfl,rfl,rfl⟩
    · exact Nat.sub_eq_zero_of_le (done hs).ge
    · rw [empty,dur,hlast]
      simp only [if_true,Bool.false_eq_true,if_false,sub_zero]
      exact .last b v hp
  | ordinary b slow =>
    refine ⟨⟨∅, 0, _, _, false, _,e.grid w,by simp,Nat.sub_le _ _,by simp,
      e.pos,e.same,e.pair,?_⟩,rfl,rfl,rfl⟩
    rw [empty,dur,hlast,sub_self]
    exact .normal b slow
  | transfer b v F g cost =>
    refine ⟨⟨F, F.card, _, _, false, _,e.grid w,le_rfl,Nat.sub_le _ _,by simp,
      e.pos,e.same,e.pair,?_⟩,rfl,rfl,rfl⟩
    rw [dur,hlast,sub_self]
    exact .transfer b v hp g cost

variable (sc : Scale C d (logD d) t R m N)
  (hm : m ≤ n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)
  (hv : Menu.VCAtMost H d)

structure Reply (a : Symbol d N t) (u : LiveState S q z d n m N C) (j : ℕ) : Prop where
  mean : u.Q = posterior p e.send e.Q a
  more : x.E ⊆ u.E
  count : u.E.card ≤ x.E.card+j
  slot : Slot C d (logD d) (t^290) (t^880) m a
    ((2-u.rem*tick d N) - (2-x.rem*tick d N))
    (TraceEntropy.cond u.Q z (old q u.E) - TraceEntropy.cond x.Q z (old q x.E)) j
    ((if u.last then (1:ℝ) else 0)-(if x.last then 1 else 0))
  path : ∀ w, e.send w = a → u.rem = x.rem - e.elapsed w ∧ u.rate = e.rate w ∧
    u.ok = e.success w

include sc hm hn hv live left in
theorem replies : ∃ (g : Symbol d N t → LiveState S q z d n m N C)
    (j : Symbol d N t → ℕ), ∀ a, a ∈ Set.range e.send → e.Reply a (g a) (j a) := by
  have init : x.last = false := Bool.eq_false_iff.mpr (fun eq =>
    left.ne' (x.last_done eq live))
  have choose (a : Symbol d N t) :
      ∃ (u : LiveState S q z d n m N C) (j : ℕ), a ∈ Set.range e.send → e.Reply a u j := by
    by_cases ha : a ∈ Set.range e.send
    · obtain ⟨w,rfl⟩ := ha
      obtain ⟨y,rem,rate,ok⟩ := e.getLanding w init
      refine ⟨y.state sc hm hn hv, y.j, fun _ => ⟨rfl,subset_union_left,?_,?_,?_⟩⟩
      · exact (card_union_le x.E y.F).trans (Nat.add_le_add_left y.count _)
      · have h := y.account
        rw [show ((x.rem:ℝ)-y.left)*tick d N =
          (2-y.left*tick d N)-(2-x.rem*tick d N) by ring] at h
        exact h
      · intro i hi
        obtain ⟨h₁,h₂,h₃⟩ := e.visible w i hi.symm
        rw [← h₁,← h₂,← h₃]
        exact ⟨rem,rate,ok⟩
    · exact ⟨x,0,fun h => (ha h).elim⟩
  choose g j r using choose
  exact ⟨g,j,r⟩

omit [Fintype Z] in
private theorem supported {V : Type} [DecidableEq V] {s : W → V} {a : V}
    (h : 0 < push p.prob s a) : a ∈ Set.range s := by
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨w,by by_contra h'; exact hw (ite_eq_right h')⟩

def interior (w : W) : ∀ i, 0 < e.rate w i ∧ e.rate w i < 1 :=
  (e.grid w).positive (by linarith only [sc.t6,sc.td])

def value (Y : Rows q → Mask N) (w : W) :=
  ObservedReset.valOf (e.Q w) z Y x.E (e.interior sc w)

structure Estimates (Y : Rows q → Mask N) (sc : Scale C d (logD d) t R m N) : Prop where
  moment : History.Bound p.prob
    (fun w j => signed (S := S) (e.Q w) j - signed x.Q j)
    (fun w => variance C d (logD d) m / 2 * tick d N * e.elapsed w)
    (gamma d (logD d))
  drift : ObservedReset.valOf x.Q z Y x.E
      (x.grid.positive (by linarith only [sc.t6,sc.td])) - fee C d (logD d) t N ≤
    ∑ w, p.prob w * e.value sc Y w
  failure : (∑ w, if e.success w then 0 else p.prob w) ≤ 1/(d:ℝ)^6
  visits : Visits d e.success (fun w => x.rem - e.elapsed w) e.rate x.rem x.rate p

include live left hv in
theorem draw (h : e.Estimates Y sc) :
    Nonempty ((chart S q z sc hm hn).Draw Y t x) := by
  obtain ⟨g,j,r⟩ := e.replies live left sc hm hn hv
  have cert (w : W) := (r (e.send w) ⟨w,rfl⟩).path w rfl
  have rem (w : W) : (g (e.send w)).rem = x.rem - e.elapsed w := (cert w).1
  have rate (w : W) : (g (e.send w)).rate = e.rate w := (cert w).2.1
  have status (w : W) : (g (e.send w)).ok = e.success w := (cert w).2.2
  let c := chart S q z sc hm hn
  refine ⟨{
    Ω := W
    law := p
    send := e.send
    Q := e.Q
    next := g
    add := j
    positive := e.pos
    same := e.same
    mean := fun a ha => (r a (supported ha)).mean
    more := fun a ha => (r a (supported ha)).more
    charge := fun a ha => (r a (supported ha)).count
    moment := ?_
    drift := ?_
    failure := ?_
    check := fun a ha => (r a (supported ha)).slot
    stop := ?_
    done := fun _ _ he => (left.ne' he).elim
    absorb := fun _ _ _ => live
    visits := fun _ => ?_ }⟩
  · have eq : (fun w => variance C d (logD d) m / 2 *
          (c.time (g (e.send w)) - c.time x)) =
        (fun w => variance C d (logD d) m / 2 * tick d N * e.elapsed w) := by
      funext w
      change _ * ((2 - (g (e.send w)).rem * tick d N) - (2 - x.rem * tick d N)) = _
      rw [rem, Nat.cast_sub (e.spent w)]
      ring
    rw [eq]
    exact h.moment
  · have eq (w : W) : ObservedReset.valOf (e.Q w) z Y x.E (c.valid (g (e.send w))) =
        e.value sc Y w := by
      have aux : ∀ (v : Fin N → ℝ) (ok : ∀ i, 0 < v i ∧ v i < 1),
          v = e.rate w → ObservedReset.valOf (e.Q w) z Y x.E ok = e.value sc Y w := by
        intro v ok he
        subst v
        rfl
      exact aux _ _ (rate w)
    have code (w : W) := (e.sent w).2
    simp only [code,one_mul,mul_sub,sum_sub_distrib,← sum_mul,p.total]
    refine sub_le_comm.mp (h.drift.trans (le_of_eq ?_))
    exact sum_congr rfl fun w _ => congrArg (p.prob w * ·) (eq w).symm
  · apply le_trans _ h.failure
    refine sum_le_sum fun w _ => ?_
    change (if decide (x.ok ∧ ¬ (g (e.send w)).ok) then _ else _) ≤ _
    simp [live,status]
  · intro h
    obtain ⟨w,hw⟩ := supported h
    exact ((e.sent w).1 hw).elim
  · have ok : c.ok ∘ g ∘ e.send = e.success := funext status
    have rt : c.rate ∘ g ∘ e.send = e.rate := funext rate
    have rm : c.rem ∘ g ∘ e.send = fun w => x.rem - e.elapsed w := funext rem
    rw [ok,rt,rm]
    exact h.visits

end Report
end SampleCompression.PublicTree
end
