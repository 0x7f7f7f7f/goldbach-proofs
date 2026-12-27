import Conjectures.SampleCompression.QuadraticBound.PublicSteps
import Conjectures.SampleCompression.QuadraticBound.ReturnHistory
import Conjectures.SampleCompression.QuadraticBound.SurvivorSet

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree

open Real Finset RecordCount Finish Kernel SurvivorSet
open SampleCompression.MenuSeed SampleCompression.Compactness
open SampleCompression.Potential SampleCompression.Prefix
open SampleCompression.Teaching SampleCompression.Teaching.Prediction
open SampleCompression.Reduction (logD)
open Return (Rows source signed Histories old)
open scoped Classical

abbrev Base (d N : ℕ) := Common d N
abbrev Extra (d N : ℕ) (t : ℝ) := Skeleton d N (windows t (tick d N))

variable {S A B V : Type} [Fintype A] [Fintype B] {K : Kernel S A B} {s : S}
    {d N n m : ℕ} {C L t R : ℝ}

def risk (d : ℕ) (b : ℝ) (ok : S → Prop) (rem : S → ℕ) (rate : S → Fin N → ℝ)
    (x : S) : ℝ :=
  if ok x then bound d b (rem x) (rate x) else 0

structure Stream (r : TreeProcess K s V d C L t m N) (b : ℝ) where
  ok : S → Prop
  rem : S → ℕ
  rate : S → Fin N → ℝ
  init : ok s
  clock : rem s = 2*N*d^40
  rates : rate s = start N b
  good : ∀ x a, 0 < K.prob x a → ok x → r.failed x a = false → ok (K.next x a)
  idle : ∀ x, 0 < K.prob x none → ok (K.next x none) → rem (K.next x none) = 0
  stays : ∀ x a, 0 < K.prob x a → (ok x → rem x = 0) →
    ok (K.next x a) → rem (K.next x a) = 0
  compare : ∀ x, (∑ a, K.prob x a * risk d b ok rem rate (K.next x a)) ≤
    risk d b ok rem rate x

namespace Stream

variable {r : TreeProcess K s V d C L t m N} {b : ℝ} (u : Stream r b)

def retained (x : S) := keep d (u.rate x)

def count (w : K.Leaf s (d^3)) := width (u.retained (state w (d^3)))

lemma complete (h : Scale C d L t R m N) (w : K.Leaf s (d^3))
    (hw : ∀ j, r.steps.failed w j = false) :
    u.ok (state w (d^3)) ∧ u.rem (state w (d^3)) = 0 := by
  have ok := r.success u.ok u.init u.good w hw
  exact ⟨ok, r.stopped h (fun x => u.ok x → u.rem x = 0) u.idle u.stays w ok⟩

theorem tail (h : Scale C d L t R m N) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)
    (hN : t^1003 ≤ (N:ℝ)) (hb : 0 < b) (share : (N:ℝ)*m ≤ b*n) :
    (∑ w, if (∀ j, r.steps.failed w j = false) ∧ b < (u.count w : ℝ)
      then r.steps.p w else 0) ≤ 1/(d:ℝ)^3 := by
  have hd : 2 ≤ (d:ℝ) := by linarith only [h.t6,h.td]
  have hz : 2*(N:ℝ)*(d:ℝ)^40 ≤ ((2*N*d^40 : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hi : risk d b u.ok u.rem u.rate s ≤ 1/(d:ℝ)^3 := by
    rw [risk, ite_eq_left u.init, u.clock, u.rates]
    exact (initial_bound hd hb (Nat.cast_pos.mp h.np) hz).trans (tail_small h hn hN hb share)
  apply le_trans _ ((K.supermartingale s _ u.compare (d^3)).trans hi)
  apply sum_le_sum
  intro w _
  split
  · rename_i hw
    obtain ⟨ok,ending⟩ := u.complete h w hw.1
    have ht : b < (width (keep d (u.rate (state w (d^3)))):ℝ) := hw.2
    rw [risk,ite_eq_left ok,ending,bound_zero,excess,ite_eq_left ht,mul_one]
    exact le_rfl
  · apply mul_nonneg w.property.le
    unfold risk
    split
    · exact bound_nonneg _ _ _ _
    · exact le_rfl

end Stream

section Return

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {sample : Sample X}
    {q : Law ↥H} {Z : Type} [DecidableEq Z]

structure Bridge (sample : Sample X) (q : Law ↥H)
    (z : Rows q → Z) (Y : Rows q → Mask N)
    {K : Kernel S (Base d N) (Extra d N t)} {s : S}
    (r : TreeProcess K s (↥sample × Bool) d C (logD d) t m N)
    (u : Stream r (Return.survivors N m n)) where
  Q : S → Law (Rows q)
  columns : S → Finset ↥sample
  empty : columns s = ∅
  first : Q s = source q
  score : ∀ x, r.test x = signed (Q x)
  fixed : ∀ x a, 0 < K.prob x a →
    push (Q (K.next x a)).prob z = push (Q x).prob z
  charge : ∀ x a, 0 < K.prob x a →
    (columns (K.next x a)).card ≤ (columns x).card + r.added x a
  root : TraceEntropy.cond (source q) z Y -
    C*d*log (exp 1*((N:ℝ)/Return.survivors N m n)) ≤ r.potential s
  upper : ∀ x, r.potential x ≤ C*d*logD d
  entropy : 0 ≤ TraceEntropy.cond (source q) z Y ∧
    TraceEntropy.cond (source q) z Y ≤ C*d*logD d
  endpoint : ∀ x, u.ok x → u.rem x = 0 →
    r.potential x ≤ TraceEntropy.cond (Q x) z
      (fun h => (old q (columns x) h, RootEdges.read Y (u.retained x) h)) +
        (N:ℝ)/(d:ℝ)^6

namespace Bridge

variable {z : Rows q → Z} {Y : Rows q → Mask N}
    {K : Kernel S (Base d N) (Extra d N t)} {s : S}
    {r : TreeProcess K s (↥sample × Bool) d C (logD d) t m N}
    {u : Stream r (Return.survivors N m n)}
    (e : Bridge sample q z Y r u)

lemma score_eq (w : K.Leaf s (d^3)) :
    r.steps.score (d^3) w = signed (e.Q (state w (d^3))) := by
  funext x
  change r.test (state w (d^3)) x - r.test s x = _
  rw [e.score,e.score,e.first]
  simp [signed]

lemma preserves (w : K.Leaf s (d^3)) :
    push (e.Q (state w (d^3))).prob z = push (source q).prob z :=
  invariant w (fun x => push (e.Q x).prob z = push (source q).prob z)
    (by simp only [e.first]) (fun x a ha hx => (e.fixed x a ha).trans hx) _ le_rfl

def histories (h : Scale C d (logD d) t R m N) (hN : t^1003 ≤ (N:ℝ))
    (hn : 0 < n) (size : (n:ℝ) ≤ C*(d:ℝ)^2*R) :
    Histories sample q z Y d n m C R t := by
  let b := Return.survivors N m n
  have hb : 0 < (b:ℝ) :=
    rounded_positive (Nat.cast_pos.mp h.np) (Nat.cast_pos.mp h.mp) hn
  have share : (N:ℝ)*m ≤ (b:ℝ)*n := rounded_share hn
  let run := assemble h r.steps u.count (u.tail h size hN hb share)
    (fun _ => e.root) (fun _ => e.upper _) e.entropy size hb share
  let Q := fun w : K.Leaf s (d^3) => e.Q (state w (d^3))
  have he : r.steps.score (d^3) = (fun w => signed (S := sample) (Q w)) := funext e.score_eq
  let exp' : Experiment (K.Leaf s (d^3)) (Base d N) (Extra d N t) (↥sample × Bool)
      d C (logD d) t R m N n b (TraceEntropy.cond (source q) z Y)
      (fun w => signed (Q w)) := {run with mgf := he ▸ run.mgf}
  refine ⟨K.Leaf s (d^3), Base d N, Extra d N t, Q, exp', ?_⟩
  intro w _ hw
  obtain ⟨ok,last⟩ := u.complete h w hw.1
  refine ⟨e.columns (state w (d^3)),u.retained (state w (d^3)),e.preserves w,?_,le_rfl,
    e.endpoint _ ok last⟩
  exact r.width (fun x => (e.columns x).card) (by simp only [e.empty,card_empty]) e.charge w

end Bridge
end Return

end SampleCompression.PublicTree
end
